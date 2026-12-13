import OMAStatements.S_mo_363142
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Proof of `mo-363142`: Honda–Tate Weil `q`-Polynomials and Prescribing Roots of `L`-Functions

First-principles proof of all three parts:
1. Multiplicative closure of Weil `q`-polynomials and exact constant-term identity `P(0) = q^g`
   via polynomial identity over the infinite field `ℂ`.
2. Real-root parity obstruction (`Even m_+ ∧ Even m_-`) by splitting `P_ℂ.roots` into
   upper/lower half-plane conjugate pairs `R_pos` / `R_neg = R_pos.map conj` and real roots
   `±√q`, plus equal multiplicity of `±√q` for non-square `q` via even/odd decomposition and
   irrationality of `√q`.
3. Explicit constructions `(T² - 2mT + m²)^k₁ (T² + mT + m²)^k₂` (for `q = m²`) and
   `(T² - q)^(2k₁) (T⁴ + qT² + q²)^k₂` (for general `q ≥ 1`) with exact root multiplicities at
   `√q` and `√q · exp(2πi/3)`, plus the Galois pairing obstruction `(X⁴ + qX² + q²) ∣ P` when `q`
   is non-square.
-/

namespace OMA.P_mo_363142

open OMA.S_mo_363142

private noncomputable abbrev mapC (P : Polynomial ℤ) : Polynomial ℂ :=
  P.map (Int.castRingHom ℂ)

private lemma mapC_mul (P Q : Polynomial ℤ) : mapC (P * Q) = mapC P * mapC Q :=
  Polynomial.map_mul _

private lemma mapC_pow (P : Polynomial ℤ) (k : ℕ) : mapC (P ^ k) = (mapC P) ^ k :=
  Polynomial.map_pow _ _

private lemma rootMultiplicity_X_sub_C_of_ne {a b : ℂ} (h : a ≠ b) :
    (Polynomial.X - Polynomial.C b).rootMultiplicity a = 0 := by
  apply Polynomial.rootMultiplicity_eq_zero
  rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact sub_ne_zero.mpr h

private noncomputable def zeta3 : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / 3)

/-! ### Part 0: Properties of `ζ₃ = exp(2πi/3)` and `√q` -/

private lemma zeta3_re : zeta3.re = -(1 / 2 : ℝ) := by
  have h1 : 2 * Real.pi * Complex.I / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [zeta3, h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero]
  have h2 : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [h2, Real.cos_pi_sub, Real.cos_pi_div_three]
  ring

private lemma zeta3_im : zeta3.im = Real.sqrt 3 / 2 := by
  have h1 : 2 * Real.pi * Complex.I / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [zeta3, h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
  have h2 : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [h2, Real.sin_pi_sub, Real.sin_pi_div_three]

private lemma zeta3_add_conj : zeta3 + starRingEnd ℂ zeta3 = -1 := by
  apply Complex.ext
  · simp only [Complex.add_re, Complex.conj_re, Complex.neg_re, Complex.one_re, zeta3_re]
    ring
  · simp only [Complex.add_im, Complex.conj_im, Complex.neg_im, Complex.one_im, neg_zero]
    ring

private lemma zeta3_mul_conj : zeta3 * starRingEnd ℂ zeta3 = 1 := by
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.one_re,
      zeta3_re, zeta3_im]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_im]
    ring

private lemma zeta3_sq_add_zeta3_add_one : zeta3 ^ 2 + zeta3 + 1 = 0 := by
  apply Complex.ext
  · simp only [pow_two, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re,
      zeta3_re, zeta3_im]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  · simp only [pow_two, Complex.add_im, Complex.mul_im, Complex.one_im, Complex.zero_im,
      zeta3_re, zeta3_im]
    ring

private lemma zeta3_im_pos : 0 < zeta3.im := by
  rw [zeta3_im]
  exact div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)

private lemma zeta3_ne_conj : zeta3 ≠ starRingEnd ℂ zeta3 := by
  intro h
  have him := congrArg Complex.im h
  simp only [Complex.conj_im] at him
  linarith [zeta3_im_pos]

private lemma norm_sq_eq_mul_conj (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma sq_sqrt_nat_cast (q : ℕ) : (((Real.sqrt q : ℝ) : ℂ)) ^ 2 = (q : ℂ) := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg q)]
  simp

private lemma irrational_sqrt_linear {q : ℕ} (hns : ∀ m : ℕ, m ^ 2 ≠ q)
    {a b : ℤ} (h : (a : ℝ) + Real.sqrt q * (b : ℝ) = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst hb
    simp only [Int.cast_zero, mul_zero, add_zero] at h
    exact ⟨Int.cast_eq_zero.mp h, rfl⟩
  · exfalso
    have hsq : (a : ℝ) ^ 2 = (q : ℝ) * (b : ℝ) ^ 2 := by
      have ha : (a : ℝ) = -(Real.sqrt q * (b : ℝ)) := eq_neg_of_add_eq_zero_left h
      rw [ha, neg_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg q)]
    have hsqZ : a ^ 2 = (q : ℤ) * b ^ 2 := by exact_mod_cast hsq
    have hsqN : a.natAbs ^ 2 = q * b.natAbs ^ 2 := by
      zify
      simpa [sq_abs] using hsqZ
    have hbpos : 0 < b.natAbs := Int.natAbs_pos.mpr hb
    let d := Nat.gcd a.natAbs b.natAbs
    have hdpos : 0 < d := Nat.gcd_pos_of_pos_right a.natAbs hbpos
    let a' := a.natAbs / d
    let b' := b.natAbs / d
    have ha_eq : a.natAbs = d * a' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
    have hb_eq : b.natAbs = d * b' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
    have hcop : Nat.Coprime a' b' := Nat.coprime_div_gcd_div_gcd hdpos
    have hrel : a' ^ 2 = q * b' ^ 2 := by
      have h1 : d ^ 2 * a' ^ 2 = d ^ 2 * (q * b' ^ 2) := by
        calc d ^ 2 * a' ^ 2 = (d * a') ^ 2 := by ring
          _ = a.natAbs ^ 2 := by rw [← ha_eq]
          _ = q * b.natAbs ^ 2 := hsqN
          _ = q * (d * b') ^ 2 := by rw [hb_eq]
          _ = d ^ 2 * (q * b' ^ 2) := by ring
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hdpos 2) h1
    have hdvd : b' ∣ a' ^ 2 := ⟨q * b', by rw [hrel]; ring⟩
    have hb'1 : b' = 1 := by
      have hcop2 : Nat.Coprime (a' ^ 2) b' := hcop.pow_left 2
      have h1 : b' ∣ 1 := by
        rw [← hcop2.gcd_eq_one]
        exact Nat.dvd_gcd hdvd dvd_rfl
      exact Nat.eq_one_of_dvd_one h1
    rw [hb'1, one_pow, mul_one] at hrel
    exact hns a' hrel

/-! ### Part 1: Multiplicative closure and constant term `P(0) = q^g` -/

private lemma weilQPoly_mul {q g₁ g₂ : ℕ} {P₁ P₂ : Polynomial ℤ}
    (h1 : IsWeilQPoly q g₁ P₁) (h2 : IsWeilQPoly q g₂ P₂) :
    IsWeilQPoly q (g₁ + g₂) (P₁ * P₂) := by
  rcases h1 with ⟨hm1, hd1, hrh1, hfe1⟩
  rcases h2 with ⟨hm2, hd2, hrh2, hfe2⟩
  refine ⟨hm1.mul hm2, ?_, ?_, ?_⟩
  · rw [Polynomial.natDegree_mul hm1.ne_zero hm2.ne_zero, hd1, hd2]; ring
  · intro α hα
    rw [Polynomial.map_mul, Polynomial.eval_mul, mul_eq_zero] at hα
    rcases hα with h | h
    · exact hrh1 α h
    · exact hrh2 α h
  · intro z hz
    rw [Polynomial.map_mul, Polynomial.eval_mul, Polynomial.eval_mul]
    have h1z := hfe1 z hz
    have h2z := hfe2 z hz
    calc z ^ (2 * (g₁ + g₂)) * ((mapC P₁).eval ((q : ℂ) / z) * (mapC P₂).eval ((q : ℂ) / z))
        = (z ^ (2 * g₁) * (mapC P₁).eval ((q : ℂ) / z)) *
            (z ^ (2 * g₂) * (mapC P₂).eval ((q : ℂ) / z)) := by
              rw [mul_add, pow_add]; ring
      _ = ((q : ℂ) ^ g₁ * (mapC P₁).eval z) * ((q : ℂ) ^ g₂ * (mapC P₂).eval z) := by
            rw [h1z, h2z]
      _ = (q : ℂ) ^ (g₁ + g₂) * ((mapC P₁).eval z * (mapC P₂).eval z) := by
            rw [pow_add]; ring

private lemma weilQPoly_eval_zero {q g : ℕ} (hq : 1 ≤ q) {P : Polynomial ℤ}
    (hP : IsWeilQPoly q g P) : P.eval 0 = (q : ℤ) ^ g := by
  rcases hP with ⟨hm, hd, _, hfe⟩
  let PC : Polynomial ℂ := mapC P
  have hPC_deg : PC.natDegree = 2 * g := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hd]
  have hPC_mon : PC.Monic := hm.map (Int.castRingHom ℂ)
  let Q : Polynomial ℂ :=
    ∑ j ∈ Finset.range (2 * g + 1),
      Polynomial.C (PC.coeff j * (q : ℂ) ^ j) * Polynomial.X ^ (2 * g - j)
  have hQ_eval : ∀ z : ℂ, z ≠ 0 → Q.eval z = z ^ (2 * g) * PC.eval ((q : ℂ) / z) := by
    intro z hz
    rw [Polynomial.eval_finsetSum]
    conv_rhs => rw [PC.as_sum_range_C_mul_X_pow, hPC_deg, Polynomial.eval_finsetSum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hjle : j ≤ 2 * g := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [div_pow]
    have hsplit : z ^ (2 * g) = z ^ (2 * g - j) * z ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hjle]
    rw [hsplit]
    have hzj : z ^ j ≠ 0 := pow_ne_zero j hz
    field_simp [hzj]
  have hpoly_eq : Q = Polynomial.C ((q : ℂ) ^ g) * PC := by
    by_contra hne
    have hsub : Q - Polynomial.C ((q : ℂ) ^ g) * PC ≠ 0 := sub_ne_zero.mpr hne
    have hfin : ((Q - Polynomial.C ((q : ℂ) ^ g) * PC).roots.toFinset : Set ℂ).Finite :=
      Finset.finite_toSet _
    have hinf : (Set.univ \ {(0 : ℂ)}).Infinite :=
      Set.infinite_univ.sdiff (Set.finite_singleton 0)
    rcases (hinf.sdiff hfin).nonempty with ⟨z, ⟨⟨_, hz0⟩, hznr⟩⟩
    have hz0' : z ≠ 0 := by simpa using hz0
    apply hznr
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hsub, Polynomial.IsRoot,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hQ_eval z hz0', hfe z hz0',
      sub_self]
  have h0 := congrArg (Polynomial.eval 0) hpoly_eq
  have hQ0 : Q.eval 0 = (q : ℂ) ^ (2 * g) := by
    rw [Polynomial.eval_finsetSum, Finset.sum_eq_single (2 * g)]
    · simp only [Polynomial.eval_C, Nat.sub_self, pow_zero, mul_one]
      have hlead : PC.coeff (2 * g) = 1 := by
        rw [← hPC_deg]; exact hPC_mon.leadingCoeff
      rw [hlead, one_mul]
    · intro j hj hne
      have hjlt : j < 2 * g := by
        have := Finset.mem_range.mp hj; omega
      have hpos : 0 < 2 * g - j := by omega
      simp [Polynomial.eval_mul, Polynomial.eval_pow, zero_pow (Nat.ne_of_gt hpos)]
    · intro h; exact False.elim (h (Finset.mem_range.mpr (Nat.lt_succ_self _)))
  rw [hQ0, Polynomial.eval_mul, Polynomial.eval_C] at h0
  have hqg0 : (q : ℂ) ^ g ≠ 0 := pow_ne_zero g (Nat.cast_ne_zero.mpr (by omega))
  have hPC0 : PC.eval 0 = (q : ℂ) ^ g := by
    apply mul_left_cancel₀ hqg0
    rw [← h0, ← pow_add, two_mul]
  have hcast : ((P.eval 0 : ℤ) : ℂ) = ((q : ℤ) ^ g : ℂ) := by
    have hev : PC.eval 0 = ((P.eval 0 : ℤ) : ℂ) := by
      simp [PC, mapC]
    rw [← hev, hPC0]
    push_cast; rfl
  exact_mod_cast hcast

/-! ### Part 2: Real-root parity obstruction and non-square `±√q` pairing -/

private lemma rootMultiplicity_conj_mapC (P : Polynomial ℤ) (α : ℂ) :
    (mapC P).rootMultiplicity (starRingEnd ℂ α) = (mapC P).rootMultiplicity α := by
  have hmap : (mapC P).map (starRingEnd ℂ) = mapC P := by
    rw [mapC, Polynomial.map_map]
    congr 1
    ext n
    simp
  have hle : ∀ (Q : Polynomial ℂ) (β : ℂ),
      Q.map (starRingEnd ℂ) = Q → Q.rootMultiplicity β ≤ Q.rootMultiplicity (starRingEnd ℂ β) := by
    intro Q β hQ
    by_cases hQ0 : Q = 0
    · simp [hQ0]
    · rw [Polynomial.le_rootMultiplicity_iff hQ0]
      have hdvd : (Polynomial.X - Polynomial.C β) ^ Q.rootMultiplicity β ∣ Q :=
        Polynomial.pow_rootMultiplicity_dvd Q β
      rcases hdvd with ⟨R, hR⟩
      refine ⟨R.map (starRingEnd ℂ), ?_⟩
      have h1 := congrArg (Polynomial.map (starRingEnd ℂ)) hR
      rw [hQ, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_C] at h1
      exact h1
  apply le_antisymm
  · have := hle (mapC P) (starRingEnd ℂ α) hmap
    simpa using this
  · exact hle (mapC P) α hmap

private lemma weilQPoly_even_sqrt_mult {q g : ℕ} (hq : 1 ≤ q) {P : Polynomial ℤ}
    (hP : IsWeilQPoly q g P) :
    Even ((mapC P).rootMultiplicity ((Real.sqrt q : ℝ) : ℂ)) ∧
    Even ((mapC P).rootMultiplicity (-((Real.sqrt q : ℝ) : ℂ))) := by
  classical
  have h0 : P.eval 0 = (q : ℤ) ^ g := weilQPoly_eval_zero hq hP
  rcases hP with ⟨hm, hd, hrh, _⟩
  let PC : Polynomial ℂ := mapC P
  have hPC_mon : PC.Monic := hm.map (Int.castRingHom ℂ)
  have hPC_ne : PC ≠ 0 := hPC_mon.ne_zero
  have hPC_deg : PC.natDegree = 2 * g := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hd]
  have hsplits : PC.Splits := IsAlgClosed.splits PC
  have hcard : PC.roots.card = 2 * g := by
    rw [Polynomial.splits_iff_card_roots.mp hsplits, hPC_deg]
  have hprod_poly : (PC.roots.map (fun α => Polynomial.X - Polynomial.C α)).prod = PC :=
    Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hPC_mon
      (Polynomial.splits_iff_card_roots.mp hsplits)
  have hroots_prod : PC.roots.prod = (q : ℂ) ^ g := by
    have hev0 := congrArg (Polynomial.eval 0) hprod_poly
    rw [Polynomial.eval_multiset_prod, Multiset.map_map] at hev0
    have hmap0 : (PC.roots.map (Polynomial.eval 0 ∘ fun α => Polynomial.X - Polynomial.C α)).prod =
        (-1 : ℂ) ^ PC.roots.card * PC.roots.prod := by
      have hneg : (PC.roots.map (Polynomial.eval 0 ∘ fun α => Polynomial.X - Polynomial.C α)) =
          PC.roots.map (fun α => (-1 : ℂ) * α) := by
        congr 1; ext α; simp
      rw [hneg, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
        Multiset.map_id']
    rw [hmap0, hcard, pow_mul, neg_one_sq, one_pow, one_mul] at hev0
    have hPC0 : PC.eval 0 = (q : ℂ) ^ g := by
      have : PC.eval 0 = ((P.eval 0 : ℤ) : ℂ) := by
        simp [PC, mapC]
      rw [this, h0]; push_cast; rfl
    rw [hev0, hPC0]
  let Rpos : Multiset ℂ := PC.roots.filter (fun α => 0 < α.im)
  let Rneg : Multiset ℂ := PC.roots.filter (fun α => α.im < 0)
  let Rreal : Multiset ℂ := PC.roots.filter (fun α => α.im = 0)
  have hsplit : PC.roots = Rreal + (Rpos + Rneg) := by
    ext α
    simp only [Multiset.count_add, Rreal, Rpos, Rneg, Multiset.count_filter]
    rcases lt_trichotomy α.im 0 with hlt | heq | hgt
    · have h1 : ¬ (α.im = 0) := ne_of_lt hlt
      have h2 : ¬ (0 < α.im) := not_lt_of_gt hlt
      simp [hlt, h1, h2]
    · simp [heq]
    · have h1 : ¬ (α.im = 0) := ne_of_gt hgt
      have h2 : ¬ (α.im < 0) := not_lt_of_gt hgt
      simp [hgt, h1, h2]
  have hRneg_eq : Rneg = Rpos.map (starRingEnd ℂ) := by
    ext α
    rw [Multiset.count_map]
    simp only [Rneg, Rpos, Multiset.count_filter]
    have hfilt : (PC.roots.filter (fun β => 0 < β.im)).filter (fun β => α = starRingEnd ℂ β) =
        Multiset.replicate (if α.im < 0 then PC.roots.count (starRingEnd ℂ α) else 0)
          (starRingEnd ℂ α) := by
      ext β
      rw [Multiset.count_filter, Multiset.count_filter, Multiset.count_replicate]
      by_cases hβα : starRingEnd ℂ α = β
      · subst hβα
        simp
      · have hne : ¬ (α = starRingEnd ℂ β) := by
          intro h; apply hβα; rw [h]; simp
        simp [hne, hβα]
    rw [hfilt, Multiset.card_replicate]
    by_cases hlt : α.im < 0
    · simp only [hlt, ↓reduceIte]
      rw [Polynomial.count_roots, Polynomial.count_roots, rootMultiplicity_conj_mapC]
    · simp [hlt]
  let k : ℕ := Rpos.card
  have hnonreal_card : (Rpos + Rneg).card = 2 * k := by
    rw [Multiset.card_add, hRneg_eq, Multiset.card_map, two_mul]
  have hnonreal_prod : (Rpos + Rneg).prod = (q : ℂ) ^ k := by
    rw [Multiset.prod_add, hRneg_eq]
    have hpair : ∀ (M : Multiset ℂ), (∀ α ∈ M, α * starRingEnd ℂ α = (q : ℂ)) →
        M.prod * (M.map (starRingEnd ℂ)).prod = (q : ℂ) ^ M.card := by
      intro M hM
      induction M using Multiset.induction_on with
      | empty => simp
      | cons a M ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, Multiset.card_cons,
          pow_succ']
        have ha := hM a (Multiset.mem_cons_self a M)
        have hM' : ∀ α ∈ M, α * starRingEnd ℂ α = (q : ℂ) :=
          fun α hα => hM α (Multiset.mem_cons_of_mem hα)
        calc a * M.prod * (starRingEnd ℂ a * (M.map (starRingEnd ℂ)).prod)
            = (a * starRingEnd ℂ a) * (M.prod * (M.map (starRingEnd ℂ)).prod) := by ring
          _ = (q : ℂ) * (q : ℂ) ^ M.card := by rw [ha, ih hM']
    apply hpair Rpos
    intro α hα
    have hroot : α ∈ PC.roots := (Multiset.mem_filter.mp hα).1
    have hev : PC.eval α = 0 := (Polynomial.mem_roots hPC_ne).mp hroot
    rw [← norm_sq_eq_mul_conj, hrh α hev]
    simp
  let s : ℂ := ((Real.sqrt q : ℝ) : ℂ)
  have hs_ne : s ≠ -s := by
    intro h
    have hre := congrArg Complex.re h
    simp only [s, Complex.ofReal_re, Complex.neg_re] at hre
    have hpos : 0 < Real.sqrt q := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < q))
    linarith
  let mp : ℕ := PC.rootMultiplicity s
  let mm : ℕ := PC.rootMultiplicity (-s)
  have hRreal_eq : Rreal = Multiset.replicate mp s + Multiset.replicate mm (-s) := by
    ext α
    rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
    simp only [Rreal, Multiset.count_filter]
    by_cases h1 : s = α
    · subst h1
      have him : s.im = 0 := by simp [s]
      simp [him, hs_ne.symm, mp, Polynomial.count_roots]
    · by_cases h2 : -s = α
      · subst h2
        have him : (-s).im = 0 := by simp [s]
        simp [him, hs_ne, mm, Polynomial.count_roots]
      · simp only [h1, h2, ↓reduceIte, add_zero]
        by_cases him : α.im = 0
        · simp only [him, ↓reduceIte]
          by_contra hcnt
          have hmem : α ∈ PC.roots := Multiset.count_pos.mp (Nat.pos_of_ne_zero hcnt)
          have hev : PC.eval α = 0 := (Polynomial.mem_roots hPC_ne).mp hmem
          have hnorm := hrh α hev
          have hre2 : α.re ^ 2 = (q : ℝ) := by
            have hnsq : ‖α‖ ^ 2 = α.re ^ 2 + α.im ^ 2 := by
              rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
            rw [hnsq, him, zero_pow (by norm_num), add_zero] at hnorm
            exact hnorm
          have hsq : α.re ^ 2 = (Real.sqrt q) ^ 2 := by
            rw [hre2, Real.sq_sqrt (Nat.cast_nonneg q)]
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hr | hr
          · apply h1; apply Complex.ext <;> simp [s, hr, him]
          · apply h2; apply Complex.ext <;> simp [s, hr, him]
        · simp [him]
  have hcard_eq : mp + mm + 2 * k = 2 * g := by
    have h1 := congrArg Multiset.card hsplit
    rw [hcard, Multiset.card_add, hRreal_eq, Multiset.card_add, Multiset.card_replicate,
      Multiset.card_replicate, hnonreal_card] at h1
    exact h1.symm
  have hprod_real : Rreal.prod = (-1 : ℂ) ^ mm * (q : ℂ) ^ (g - k) := by
    rw [hRreal_eq, Multiset.prod_add, Multiset.prod_replicate, Multiset.prod_replicate]
    have hneg : (-s) ^ mm = (-1 : ℂ) ^ mm * s ^ mm := by
      rw [← mul_pow, neg_one_mul]
    rw [hneg]
    have hsum : mp + mm = 2 * (g - k) := by omega
    calc s ^ mp * ((-1 : ℂ) ^ mm * s ^ mm)
        = (-1 : ℂ) ^ mm * s ^ (mp + mm) := by rw [pow_add]; ring
      _ = (-1 : ℂ) ^ mm * (s ^ 2) ^ (g - k) := by rw [hsum, pow_mul]
      _ = (-1 : ℂ) ^ mm * (q : ℂ) ^ (g - k) := by rw [sq_sqrt_nat_cast]
  have hprod_all : (-1 : ℂ) ^ mm * (q : ℂ) ^ g = (q : ℂ) ^ g := by
    have h1 := congrArg Multiset.prod hsplit
    rw [hroots_prod, Multiset.prod_add, hprod_real, hnonreal_prod] at h1
    have hgk : g - k + k = g := by omega
    calc (-1 : ℂ) ^ mm * (q : ℂ) ^ g
        = (-1 : ℂ) ^ mm * (q : ℂ) ^ (g - k) * (q : ℂ) ^ k := by
            rw [mul_assoc, ← pow_add, hgk]
      _ = (q : ℂ) ^ g := h1.symm
  have hqg0 : (q : ℂ) ^ g ≠ 0 := pow_ne_zero g (Nat.cast_ne_zero.mpr (by omega))
  have hsign : (-1 : ℂ) ^ mm = 1 := by
    apply mul_right_cancel₀ hqg0
    simpa using hprod_all
  have hmm_even : Even mm := by
    rcases Nat.even_or_odd mm with he | ⟨t, ht⟩
    · exact he
    · exfalso
      rw [ht, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul] at hsign
      have hre := congrArg Complex.re hsign
      norm_num at hre
  have hmp_even : Even mp := by
    rcases hmm_even with ⟨t, ht⟩
    refine ⟨g - k - t, ?_⟩
    omega
  exact ⟨hmp_even, hmm_even⟩

private lemma poly_even_odd_decomp (P : Polynomial ℤ) :
    ∃ A B : Polynomial ℤ,
      P = A.comp (Polynomial.X ^ 2) + Polynomial.X * B.comp (Polynomial.X ^ 2) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rcases hp with ⟨A1, B1, rfl⟩
    rcases hq with ⟨A2, B2, rfl⟩
    refine ⟨A1 + A2, B1 + B2, ?_⟩
    simp only [Polynomial.add_comp]
    ring
  | monomial n a =>
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · refine ⟨Polynomial.monomial k a, 0, ?_⟩
      simp only [Polynomial.zero_comp, mul_zero, add_zero, Polynomial.monomial_comp,
        ← pow_mul, two_mul]
      rw [Polynomial.C_mul_X_pow_eq_monomial]
    · refine ⟨0, Polynomial.monomial k a, ?_⟩
      simp only [Polynomial.zero_comp, zero_add, Polynomial.monomial_comp, ← pow_mul]
      rw [← Polynomial.C_mul_X_pow_eq_monomial, pow_succ']
      ring

private lemma nonsquare_sqrt_mult_eq {q : ℕ} (hns : ∀ m : ℕ, m ^ 2 ≠ q) :
    ∀ P : Polynomial ℤ,
      (mapC P).rootMultiplicity ((Real.sqrt q : ℝ) : ℂ) =
        (mapC P).rootMultiplicity (-((Real.sqrt q : ℝ) : ℂ)) := by
  intro P
  induction hn : P.natDegree using Nat.strong_induction_on generalizing P with
  | h d ih =>
    by_cases hP0 : P = 0
    · simp [hP0, mapC]
    · let s : ℂ := ((Real.sqrt q : ℝ) : ℂ)
      have hqpos : 1 ≤ q := by
        by_contra h0
        have hq0 : q = 0 := by omega
        exact hns 0 (by simp [hq0])
      have hs_ne : s ≠ -s := by
        intro h
        have hre := congrArg Complex.re h
        simp only [s, Complex.ofReal_re, Complex.neg_re] at hre
        have hpos : 0 < Real.sqrt q := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < q))
        linarith
      have hdvd_iff : ∀ σ : ℂ, (σ = s ∨ σ = -s) → (mapC P).eval σ = 0 →
          (Polynomial.X ^ 2 - Polynomial.C (q : ℤ)) ∣ P := by
        intro σ hσ hev
        rcases poly_even_odd_decomp P with ⟨A, B, hPeq⟩
        have hσ2 : σ ^ 2 = (q : ℂ) := by
          rcases hσ with rfl | rfl
          · exact sq_sqrt_nat_cast q
          · rw [neg_sq]; exact sq_sqrt_nat_cast q
        have hval : ((A.eval (q : ℤ) : ℤ) : ℂ) + σ * ((B.eval (q : ℤ) : ℤ) : ℂ) = 0 := by
          have h1 := congrArg (fun Q => (mapC Q).eval σ) hPeq
          rw [hev] at h1
          simp only [mapC, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_comp,
            Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul,
            Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X, hσ2] at h1
          have hA : (A.map (Int.castRingHom ℂ)).eval (q : ℂ) = ((A.eval (q : ℤ) : ℤ) : ℂ) := by
            simp
          have hB : (B.map (Int.castRingHom ℂ)).eval (q : ℂ) = ((B.eval (q : ℤ) : ℤ) : ℂ) := by
            simp
          rw [hA, hB] at h1
          exact h1.symm
        have hAB : A.eval (q : ℤ) = 0 ∧ B.eval (q : ℤ) = 0 := by
          rcases hσ with rfl | rfl
          · have hre := congrArg Complex.re hval
            simp only [s, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              Complex.intCast_re, Complex.intCast_im, mul_zero, sub_zero, Complex.zero_re] at hre
            exact irrational_sqrt_linear hns hre
          · have hre := congrArg Complex.re hval
            simp only [s, Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
              Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
              neg_zero, mul_zero, sub_zero, Complex.zero_re] at hre
            have hre' : ((A.eval (q : ℤ) : ℤ) : ℝ) + Real.sqrt q * ((-B.eval (q : ℤ) : ℤ) : ℝ) = 0 := by
              push_cast; linarith
            rcases irrational_sqrt_linear hns hre' with ⟨hA0, hB0⟩
            exact ⟨hA0, neg_eq_zero.mp hB0⟩
        rcases Polynomial.dvd_iff_isRoot.mpr hAB.1 with ⟨A', hA'⟩
        rcases Polynomial.dvd_iff_isRoot.mpr hAB.2 with ⟨B', hB'⟩
        refine ⟨A'.comp (Polynomial.X ^ 2) + Polynomial.X * B'.comp (Polynomial.X ^ 2), ?_⟩
        rw [hPeq, hA', hB', Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.sub_comp,
          Polynomial.X_comp, Polynomial.C_comp]
        ring
      by_cases h1 : (mapC P).eval s = 0
      · rcases hdvd_iff s (Or.inl rfl) h1 with ⟨Q, hPQ⟩
        have hQ0 : Q ≠ 0 := by intro h; apply hP0; rw [hPQ, h, mul_zero]
        have hFmon : (Polynomial.X ^ 2 - Polynomial.C (q : ℤ)).Monic :=
          Polynomial.monic_X_pow_sub_C (q : ℤ) (by norm_num)
        have hFdeg : (Polynomial.X ^ 2 - Polynomial.C (q : ℤ)).natDegree = 2 :=
          Polynomial.natDegree_X_pow_sub_C
        have hQdeg : Q.natDegree < d := by
          rw [← hn, hPQ, Polynomial.natDegree_mul hFmon.ne_zero hQ0, hFdeg]
          omega
        have hPC_eq : mapC P = (Polynomial.X - Polynomial.C s) * (Polynomial.X - Polynomial.C (-s)) * mapC Q := by
          rw [hPQ, mapC_mul]
          congr 1
          simp only [mapC, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
          simp only [eq_intCast, Int.cast_natCast]
          have hsq : (Polynomial.C s : Polynomial ℂ) ^ 2 = Polynomial.C (q : ℂ) := by
            rw [← map_pow, sq_sqrt_nat_cast]
          rw [map_neg, ← hsq]
          ring
        have hQ_ne : mapC Q ≠ 0 := by
          intro h; apply hQ0
          exact Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective (by simpa [mapC] using h)
        have hlin1 : (Polynomial.X - Polynomial.C s) ≠ 0 := Polynomial.X_sub_C_ne_zero s
        have hlin2 : (Polynomial.X - Polynomial.C (-s)) ≠ 0 := Polynomial.X_sub_C_ne_zero (-s)
        have hrm_p : (mapC P).rootMultiplicity s = 1 + (mapC Q).rootMultiplicity s := by
          rw [hPC_eq, Polynomial.rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hlin1 hlin2) hQ_ne),
            Polynomial.rootMultiplicity_mul (mul_ne_zero hlin1 hlin2),
            Polynomial.rootMultiplicity_X_sub_C_self,
            rootMultiplicity_X_sub_C_of_ne hs_ne, add_zero]
        have hrm_m : (mapC P).rootMultiplicity (-s) = 1 + (mapC Q).rootMultiplicity (-s) := by
          rw [hPC_eq, Polynomial.rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hlin1 hlin2) hQ_ne),
            Polynomial.rootMultiplicity_mul (mul_ne_zero hlin1 hlin2),
            rootMultiplicity_X_sub_C_of_ne hs_ne.symm,
            Polynomial.rootMultiplicity_X_sub_C_self, zero_add]
        rw [hrm_p, hrm_m, ih Q.natDegree hQdeg Q rfl]
      · by_cases h2 : (mapC P).eval (-s) = 0
        · exfalso
          rcases hdvd_iff (-s) (Or.inr rfl) h2 with ⟨Q, hPQ⟩
          apply h1
          rw [hPQ, mapC_mul, Polynomial.eval_mul]
          simp only [mapC, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
            Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
            Polynomial.eval_C]
          simp only [eq_intCast, Int.cast_natCast, s, sq_sqrt_nat_cast, sub_self, zero_mul]
        · rw [Polynomial.rootMultiplicity_eq_zero h1, Polynomial.rootMultiplicity_eq_zero h2]

/-! ### Part 3: Prescribing `√q` and `√q · exp(2πi/3)` and non-square `ζ₃` pairing -/

private lemma weilQPoly_sq_factor (m : ℕ) :
    IsWeilQPoly (m ^ 2) 1 (Polynomial.X ^ 2 - Polynomial.C (2 * m : ℤ) * Polynomial.X + Polynomial.C ((m ^ 2 : ℕ) : ℤ)) := by
  let P : Polynomial ℤ :=
    Polynomial.X ^ 2 - Polynomial.C (2 * m : ℤ) * Polynomial.X + Polynomial.C ((m ^ 2 : ℕ) : ℤ)
  have hPeq : P = (Polynomial.X - Polynomial.C (m : ℤ)) ^ 2 := by
    simp only [P, sub_sq, map_mul, map_ofNat, Nat.cast_pow, map_pow]
    ring
  have hmon : P.Monic := by
    rw [hPeq]; exact (Polynomial.monic_X_sub_C (m : ℤ)).pow 2
  have hdeg : P.natDegree = 2 * 1 := by
    rw [hPeq, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]
  dsimp only [P] at hPeq
  refine ⟨hmon, hdeg, ?_, ?_⟩
  · intro α hα
    rw [hPeq, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      pow_eq_zero_iff (by norm_num), sub_eq_zero] at hα
    rw [hα]
    simp
  · intro z hz
    rw [hPeq, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    simp only [eq_intCast, Int.cast_natCast, Nat.cast_pow]
    field_simp [hz]
    ring

private lemma weilQPoly_zeta3_sq_factor (m : ℕ) :
    IsWeilQPoly (m ^ 2) 1 (Polynomial.X ^ 2 + Polynomial.C (m : ℤ) * Polynomial.X + Polynomial.C ((m ^ 2 : ℕ) : ℤ)) := by
  let P : Polynomial ℤ :=
    Polynomial.X ^ 2 + Polynomial.C (m : ℤ) * Polynomial.X + Polynomial.C ((m ^ 2 : ℕ) : ℤ)
  have hmon : P.Monic := by
    have hlt : (Polynomial.C (m : ℤ) * Polynomial.X + Polynomial.C ((m ^ 2 : ℕ) : ℤ)).degree <
        (Polynomial.X ^ 2 : Polynomial ℤ).degree := by
      rw [Polynomial.degree_X_pow]
      apply lt_of_le_of_lt (Polynomial.degree_add_le _ _)
      rw [max_lt_iff]
      constructor
      · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_le _) (by norm_num)
      · exact lt_of_le_of_lt Polynomial.degree_C_le (by norm_num)
    rw [show P = Polynomial.X ^ 2 + (Polynomial.C (m : ℤ) * Polynomial.X + Polynomial.C ((m ^ 2 : ℕ) : ℤ)) by
      simp only [P, add_assoc]]
    exact (Polynomial.monic_X_pow 2).add_of_left hlt
  have hdeg : P.natDegree = 2 * 1 := by
    have hlt : (Polynomial.C (m : ℤ) * Polynomial.X + Polynomial.C ((m ^ 2 : ℕ) : ℤ)).natDegree <
        (Polynomial.X ^ 2 : Polynomial ℤ).natDegree := by
      rw [Polynomial.natDegree_X_pow]
      apply lt_of_le_of_lt (Polynomial.natDegree_add_le _ _)
      rw [max_lt_iff]
      constructor
      · exact lt_of_le_of_lt (show (Polynomial.C (m : ℤ) * Polynomial.X).natDegree ≤ 1 from le_trans Polynomial.natDegree_mul_le (by simp)) (by norm_num)
      · simp
    rw [show P = Polynomial.X ^ 2 + (Polynomial.C (m : ℤ) * Polynomial.X + Polynomial.C ((m ^ 2 : ℕ) : ℤ)) by
      simp only [P, add_assoc]]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hfac : mapC P = (Polynomial.X - Polynomial.C ((m : ℂ) * zeta3)) *
      (Polynomial.X - Polynomial.C ((m : ℂ) * starRingEnd ℂ zeta3)) := by
    have hc1 : Polynomial.C ((m : ℂ) * zeta3) + Polynomial.C ((m : ℂ) * starRingEnd ℂ zeta3) =
        -Polynomial.C (m : ℂ) := by
      rw [← map_add, ← mul_add, zeta3_add_conj, mul_neg_one, map_neg]
    have hc2 : Polynomial.C ((m : ℂ) * zeta3) * Polynomial.C ((m : ℂ) * starRingEnd ℂ zeta3) =
        Polynomial.C ((m : ℂ) ^ 2) := by
      rw [← map_mul]
      congr 1
      calc (m : ℂ) * zeta3 * ((m : ℂ) * starRingEnd ℂ zeta3)
          = (m : ℂ) ^ 2 * (zeta3 * starRingEnd ℂ zeta3) := by ring
        _ = (m : ℂ) ^ 2 := by rw [zeta3_mul_conj, mul_one]
    simp only [mapC, P, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C]
    simp only [eq_intCast, Nat.cast_pow, Int.cast_pow, Int.cast_natCast]
    calc Polynomial.X ^ 2 + Polynomial.C (m : ℂ) * Polynomial.X + Polynomial.C ((m : ℂ) ^ 2)
        = Polynomial.X ^ 2 - Polynomial.X * (-Polynomial.C (m : ℂ)) + Polynomial.C ((m : ℂ) ^ 2) := by ring
      _ = Polynomial.X ^ 2 -
            Polynomial.X * (Polynomial.C ((m : ℂ) * zeta3) + Polynomial.C ((m : ℂ) * starRingEnd ℂ zeta3)) +
            Polynomial.C ((m : ℂ) * zeta3) * Polynomial.C ((m : ℂ) * starRingEnd ℂ zeta3) := by
          rw [hc1, hc2]
      _ = (Polynomial.X - Polynomial.C ((m : ℂ) * zeta3)) *
            (Polynomial.X - Polynomial.C ((m : ℂ) * starRingEnd ℂ zeta3)) := by ring
  refine ⟨hmon, hdeg, ?_, ?_⟩
  · intro α hα
    change (mapC P).eval α = 0 at hα
    rw [hfac, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_C, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hα
    have hnormz : ‖zeta3‖ ^ 2 = 1 := by
      have h1 : ‖zeta3‖ ^ 2 = zeta3.re ^ 2 + zeta3.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [h1, zeta3_re, zeta3_im]
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith
    rcases hα with rfl | rfl
    · rw [norm_mul, mul_pow, hnormz, mul_one, Complex.norm_natCast]; push_cast; rfl
    · rw [norm_mul, mul_pow, Complex.norm_conj, hnormz, mul_one, Complex.norm_natCast]; push_cast; rfl
  · intro z hz
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    simp only [eq_intCast, Nat.cast_pow, Int.cast_pow, Int.cast_natCast]
    field_simp [hz]
    ring

private lemma weilQPoly_pow {q g : ℕ} {P : Polynomial ℤ} (hP : IsWeilQPoly q g P) (k : ℕ) :
    IsWeilQPoly q (k * g) (P ^ k) := by
  induction k with
  | zero =>
    refine ⟨Polynomial.monic_one, by simp, ?_, ?_⟩
    · intro α hα; simp at hα
    · intro z _; simp
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact weilQPoly_mul ih hP

private lemma prescribe_square_q (m k₁ k₂ : ℕ) (hm : 1 ≤ m) :
    ∃ P : Polynomial ℤ,
      IsWeilQPoly (m ^ 2) (k₁ + k₂) P ∧
      (mapC P).rootMultiplicity (m : ℂ) = 2 * k₁ ∧
      (mapC P).rootMultiplicity ((m : ℂ) * zeta3) = k₂ ∧
      (mapC P).rootMultiplicity (-(m : ℂ)) = 0 := by
  let P1 : Polynomial ℤ :=
    Polynomial.X ^ 2 - Polynomial.C (2 * m : ℤ) * Polynomial.X + Polynomial.C ((m ^ 2 : ℕ) : ℤ)
  let P2 : Polynomial ℤ :=
    Polynomial.X ^ 2 + Polynomial.C (m : ℤ) * Polynomial.X + Polynomial.C ((m ^ 2 : ℕ) : ℤ)
  have h1 := weilQPoly_pow (weilQPoly_sq_factor m) k₁
  have h2 := weilQPoly_pow (weilQPoly_zeta3_sq_factor m) k₂
  rw [mul_one] at h1 h2
  have hP := weilQPoly_mul h1 h2
  have hP1_eq : mapC P1 = (Polynomial.X - Polynomial.C (m : ℂ)) ^ 2 := by
    simp only [mapC, P1, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    simp only [eq_intCast, Nat.cast_pow, Int.cast_natCast,
      map_mul, map_ofNat, map_pow]
    ring
  have hne1 : mapC (P1 ^ k₁) ≠ 0 := (h1.1.map (Int.castRingHom ℂ)).ne_zero
  have hne2 : mapC (P2 ^ k₂) ≠ 0 := (h2.1.map (Int.castRingHom ℂ)).ne_zero
  have hmne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨P1 ^ k₁ * P2 ^ k₂, hP, ?_, ?_, ?_⟩
  · have hP2_m : (mapC P2).eval (m : ℂ) ≠ 0 := by
      simp only [mapC, P2, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      simp only [eq_intCast, Nat.cast_pow, Int.cast_pow, Int.cast_natCast]
      have h3m : (m : ℂ) ^ 2 + (m : ℂ) * (m : ℂ) + (m : ℂ) ^ 2 = 3 * (m : ℂ) ^ 2 := by ring
      rw [h3m]
      exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hmne)
    rw [mapC_mul, Polynomial.rootMultiplicity_mul (mul_ne_zero hne1 hne2),
      mapC_pow, hP1_eq, ← pow_mul, Polynomial.rootMultiplicity_X_sub_C_pow,
      Polynomial.rootMultiplicity_eq_zero (by rw [Polynomial.IsRoot, mapC_pow, Polynomial.eval_pow]; exact pow_ne_zero k₂ hP2_m),
      add_zero, mul_comm]
  · have hP1_z : (mapC P1).eval ((m : ℂ) * zeta3) ≠ 0 := by
      rw [hP1_eq, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      apply pow_ne_zero 2
      intro h0
      have hz1 : zeta3 = 1 := by
        apply mul_left_cancel₀ hmne
        rw [mul_one]; exact sub_eq_zero.mp h0
      have him := congrArg Complex.im hz1
      simp [zeta3_im] at him
    have hP2_fac : mapC P2 = (Polynomial.X - Polynomial.C ((m : ℂ) * zeta3)) *
        (Polynomial.X - Polynomial.C ((m : ℂ) * starRingEnd ℂ zeta3)) := by
      have hc1 : Polynomial.C ((m : ℂ) * zeta3) + Polynomial.C ((m : ℂ) * starRingEnd ℂ zeta3) =
          -Polynomial.C (m : ℂ) := by
        rw [← map_add, ← mul_add, zeta3_add_conj, mul_neg_one, map_neg]
      have hc2 : Polynomial.C ((m : ℂ) * zeta3) * Polynomial.C ((m : ℂ) * starRingEnd ℂ zeta3) =
          Polynomial.C ((m : ℂ) ^ 2) := by
        rw [← map_mul]; congr 1
        calc (m : ℂ) * zeta3 * ((m : ℂ) * starRingEnd ℂ zeta3)
            = (m : ℂ) ^ 2 * (zeta3 * starRingEnd ℂ zeta3) := by ring
          _ = (m : ℂ) ^ 2 := by rw [zeta3_mul_conj, mul_one]
      simp only [mapC, P2, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_C]
      simp only [eq_intCast, Nat.cast_pow, Int.cast_pow, Int.cast_natCast]
      calc Polynomial.X ^ 2 + Polynomial.C (m : ℂ) * Polynomial.X + Polynomial.C ((m : ℂ) ^ 2)
          = Polynomial.X ^ 2 - Polynomial.X * (-Polynomial.C (m : ℂ)) + Polynomial.C ((m : ℂ) ^ 2) := by ring
        _ = Polynomial.X ^ 2 -
              Polynomial.X * (Polynomial.C ((m : ℂ) * zeta3) + Polynomial.C ((m : ℂ) * starRingEnd ℂ zeta3)) +
              Polynomial.C ((m : ℂ) * zeta3) * Polynomial.C ((m : ℂ) * starRingEnd ℂ zeta3) := by
            rw [hc1, hc2]
        _ = (Polynomial.X - Polynomial.C ((m : ℂ) * zeta3)) *
              (Polynomial.X - Polynomial.C ((m : ℂ) * starRingEnd ℂ zeta3)) := by ring
    have hlin1 : (Polynomial.X - Polynomial.C ((m : ℂ) * zeta3)) ^ k₂ ≠ 0 :=
      pow_ne_zero k₂ (Polynomial.X_sub_C_ne_zero _)
    have hlin2 : (Polynomial.X - Polynomial.C ((m : ℂ) * starRingEnd ℂ zeta3)) ^ k₂ ≠ 0 :=
      pow_ne_zero k₂ (Polynomial.X_sub_C_ne_zero _)
    have hne_conj : (m : ℂ) * zeta3 ≠ (m : ℂ) * starRingEnd ℂ zeta3 :=
      fun h => zeta3_ne_conj (mul_left_cancel₀ hmne h)
    rw [mapC_mul, Polynomial.rootMultiplicity_mul (mul_ne_zero hne1 hne2),
      Polynomial.rootMultiplicity_eq_zero (by rw [Polynomial.IsRoot, mapC_pow, Polynomial.eval_pow]; exact pow_ne_zero k₁ hP1_z),
      zero_add, mapC_pow, hP2_fac, mul_pow,
      Polynomial.rootMultiplicity_mul (mul_ne_zero hlin1 hlin2),
      Polynomial.rootMultiplicity_X_sub_C_pow,
      Polynomial.rootMultiplicity_eq_zero (by
        rw [Polynomial.IsRoot, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        exact pow_ne_zero k₂ (sub_ne_zero.mpr hne_conj)),
      add_zero]
  · apply Polynomial.rootMultiplicity_eq_zero
    rw [Polynomial.IsRoot, mapC_mul, Polynomial.eval_mul, mapC_pow, mapC_pow, Polynomial.eval_pow, Polynomial.eval_pow]
    have hP1_nm : (mapC P1).eval (-(m : ℂ)) ≠ 0 := by
      rw [hP1_eq, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      apply pow_ne_zero 2
      have h2m : -(m : ℂ) - (m : ℂ) = (-2 : ℂ) * (m : ℂ) := by ring
      rw [h2m]; exact mul_ne_zero (by norm_num) hmne
    have hP2_nm : (mapC P2).eval (-(m : ℂ)) ≠ 0 := by
      simp only [mapC, P2, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      simp only [eq_intCast, Nat.cast_pow, Int.cast_pow, Int.cast_natCast]
      have h1m : (-(m : ℂ)) ^ 2 + (m : ℂ) * -(m : ℂ) + (m : ℂ) ^ 2 = (m : ℂ) ^ 2 := by ring
      rw [h1m]; exact pow_ne_zero 2 hmne
    exact mul_ne_zero (pow_ne_zero k₁ hP1_nm) (pow_ne_zero k₂ hP2_nm)

private lemma weilQPoly_general_real_factor (q : ℕ) :
    IsWeilQPoly q 2 ((Polynomial.X ^ 2 - Polynomial.C (q : ℤ)) ^ 2) := by
  have hFmon : (Polynomial.X ^ 2 - Polynomial.C (q : ℤ)).Monic :=
    Polynomial.monic_X_pow_sub_C (q : ℤ) (by norm_num)
  have hFdeg : (Polynomial.X ^ 2 - Polynomial.C (q : ℤ)).natDegree = 2 :=
    Polynomial.natDegree_X_pow_sub_C
  refine ⟨hFmon.pow 2, by rw [Polynomial.natDegree_pow, hFdeg], ?_, ?_⟩
  · intro α hα
    rw [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, pow_eq_zero_iff (by norm_num), sub_eq_zero] at hα
    have hn := congrArg norm hα
    rw [norm_pow] at hn
    simpa [Complex.norm_natCast] using hn
  · intro z hz
    rw [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    simp only [eq_intCast, Int.cast_natCast]
    field_simp [hz]
    ring

private lemma weilQPoly_general_zeta3_factor (q : ℕ) :
    IsWeilQPoly q 2 (Polynomial.X ^ 4 + Polynomial.C (q : ℤ) * Polynomial.X ^ 2 + Polynomial.C ((q : ℤ) ^ 2)) := by
  let Q : Polynomial ℤ :=
    Polynomial.X ^ 4 + Polynomial.C (q : ℤ) * Polynomial.X ^ 2 + Polynomial.C ((q : ℤ) ^ 2)
  have hlt : (Polynomial.C (q : ℤ) * Polynomial.X ^ 2 + Polynomial.C ((q : ℤ) ^ 2)).degree <
      (Polynomial.X ^ 4 : Polynomial ℤ).degree := by
    rw [Polynomial.degree_X_pow]
    apply lt_of_le_of_lt (Polynomial.degree_add_le _ _)
    rw [max_lt_iff]
    constructor
    · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) (by norm_num)
    · exact lt_of_le_of_lt Polynomial.degree_C_le (by norm_num)
  have hQadd : Q = Polynomial.X ^ 4 + (Polynomial.C (q : ℤ) * Polynomial.X ^ 2 + Polynomial.C ((q : ℤ) ^ 2)) := by
    simp only [Q, add_assoc]
  have hmon : Q.Monic := by
    rw [hQadd]; exact (Polynomial.monic_X_pow 4).add_of_left hlt
  have hdeg : Q.natDegree = 2 * 2 := by
    have hlt' : (Polynomial.C (q : ℤ) * Polynomial.X ^ 2 + Polynomial.C ((q : ℤ) ^ 2)).natDegree <
        (Polynomial.X ^ 4 : Polynomial ℤ).natDegree := by
      rw [Polynomial.natDegree_X_pow]
      apply lt_of_le_of_lt (Polynomial.natDegree_add_le _ _)
      rw [max_lt_iff]
      constructor
      · exact lt_of_le_of_lt (show (Polynomial.C (q : ℤ) * Polynomial.X ^ 2).natDegree ≤ 2 from le_trans Polynomial.natDegree_mul_le (by simp)) (by norm_num)
      · simp
    rw [hQadd, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt', Polynomial.natDegree_X_pow]
  refine ⟨hmon, hdeg, ?_, ?_⟩
  · intro α hα
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C] at hα
    simp only [eq_intCast, Int.cast_pow, Int.cast_natCast] at hα
    have hcube : (α ^ 2) ^ 3 = (q : ℂ) ^ 3 := by
      have hdiff : (α ^ 2 - (q : ℂ)) * (α ^ 4 + (q : ℂ) * α ^ 2 + (q : ℂ) ^ 2) =
          (α ^ 2) ^ 3 - (q : ℂ) ^ 3 := by ring
      rw [hα, mul_zero] at hdiff
      exact sub_eq_zero.mp hdiff.symm
    have hn := congrArg norm hcube
    rw [norm_pow, norm_pow, norm_pow, Complex.norm_natCast] at hn
    exact (pow_left_inj₀ (sq_nonneg _) (Nat.cast_nonneg q) (by norm_num)).mp hn
  · intro z hz
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]
    simp only [eq_intCast, Int.cast_pow, Int.cast_natCast]
    field_simp [hz]
    ring

private lemma prescribe_general_q (q k₁ k₂ : ℕ) (hq : 1 ≤ q) :
    ∃ P : Polynomial ℤ,
      IsWeilQPoly q (2 * k₁ + 2 * k₂) P ∧
      (mapC P).rootMultiplicity ((Real.sqrt q : ℝ) : ℂ) = 2 * k₁ ∧
      (mapC P).rootMultiplicity (((Real.sqrt q : ℝ) : ℂ) * zeta3) = k₂ := by
  let P1 : Polynomial ℤ := (Polynomial.X ^ 2 - Polynomial.C (q : ℤ)) ^ 2
  let P2 : Polynomial ℤ :=
    Polynomial.X ^ 4 + Polynomial.C (q : ℤ) * Polynomial.X ^ 2 + Polynomial.C ((q : ℤ) ^ 2)
  have h1 := weilQPoly_pow (weilQPoly_general_real_factor q) k₁
  have h2 := weilQPoly_pow (weilQPoly_general_zeta3_factor q) k₂
  rw [mul_comm k₁ 2] at h1
  rw [mul_comm k₂ 2] at h2
  have hP := weilQPoly_mul h1 h2
  let s : ℂ := ((Real.sqrt q : ℝ) : ℂ)
  have hs_ne0 : s ≠ 0 := by
    simp only [s, ne_eq, Complex.ofReal_eq_zero]
    exact ne_of_gt (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < q)))
  have hs_ne : s ≠ -s := by
    intro h; apply hs_ne0
    have h2s : (2 : ℂ) * s = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2s).resolve_left (by norm_num)
  have hP1_fac : mapC P1 = ((Polynomial.X - Polynomial.C s) * (Polynomial.X - Polynomial.C (-s))) ^ 2 := by
    simp only [mapC, P1, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    simp only [eq_intCast, Int.cast_natCast]
    congr 1
    have hsq : (Polynomial.C s : Polynomial ℂ) ^ 2 = Polynomial.C (q : ℂ) := by
      rw [← map_pow, sq_sqrt_nat_cast]
    rw [map_neg, ← hsq]
    ring
  have hne1 : mapC (P1 ^ k₁) ≠ 0 := (h1.1.map (Int.castRingHom ℂ)).ne_zero
  have hne2 : mapC (P2 ^ k₂) ≠ 0 := (h2.1.map (Int.castRingHom ℂ)).ne_zero
  refine ⟨P1 ^ k₁ * P2 ^ k₂, hP, ?_, ?_⟩
  · have hP2_s : (mapC P2).eval s ≠ 0 := by
      simp only [mapC, P2, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      simp only [eq_intCast, Int.cast_pow, Int.cast_natCast]
      have h4 : s ^ 4 = (q : ℂ) ^ 2 := by
        calc s ^ 4 = (s ^ 2) ^ 2 := by ring
          _ = (q : ℂ) ^ 2 := by rw [sq_sqrt_nat_cast]
      rw [h4, sq_sqrt_nat_cast]
      have h3q : (q : ℂ) ^ 2 + (q : ℂ) * (q : ℂ) + (q : ℂ) ^ 2 = 3 * (q : ℂ) ^ 2 := by ring
      rw [h3q]
      exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega)))
    have ha : (Polynomial.X - Polynomial.C s) ^ (2 * k₁) ≠ 0 :=
      pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
    have hb : (Polynomial.X - Polynomial.C (-s)) ^ (2 * k₁) ≠ 0 :=
      pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
    rw [mapC_mul, Polynomial.rootMultiplicity_mul (mul_ne_zero hne1 hne2),
      mapC_pow, hP1_fac, ← pow_mul, mul_pow,
      Polynomial.rootMultiplicity_mul (mul_ne_zero ha hb),
      Polynomial.rootMultiplicity_X_sub_C_pow,
      Polynomial.rootMultiplicity_eq_zero (by
        rw [Polynomial.IsRoot, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        exact pow_ne_zero _ (sub_ne_zero.mpr hs_ne)),
      add_zero,
      Polynomial.rootMultiplicity_eq_zero (by rw [Polynomial.IsRoot, mapC_pow, Polynomial.eval_pow]; exact pow_ne_zero k₂ hP2_s),
      add_zero]
  · have hP1_sz : (mapC P1).eval (s * zeta3) ≠ 0 := by
      simp only [mapC, P1, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_C, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C]
      simp only [eq_intCast, Int.cast_natCast]
      apply pow_ne_zero 2
      rw [mul_pow, sq_sqrt_nat_cast]
      intro h0
      have hz2 : zeta3 ^ 2 = 1 := by
        apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (by omega) : (q : ℂ) ≠ 0)
        rw [mul_one]; exact sub_eq_zero.mp h0
      have hz1 : zeta3 = -2 := by linear_combination zeta3_sq_add_zeta3_add_one - hz2
      have him := congrArg Complex.im hz1
      simp [zeta3_im] at him
    have hP2_fac : mapC P2 =
        (Polynomial.X - Polynomial.C (s * zeta3)) *
        ((Polynomial.X - Polynomial.C (s * starRingEnd ℂ zeta3)) *
         (Polynomial.X - Polynomial.C (-(s * zeta3))) *
         (Polynomial.X - Polynomial.C (-(s * starRingEnd ℂ zeta3)))) := by
      have hq1 : (Polynomial.X - Polynomial.C (s * zeta3)) *
          (Polynomial.X - Polynomial.C (s * starRingEnd ℂ zeta3)) =
          Polynomial.X ^ 2 + Polynomial.C s * Polynomial.X + Polynomial.C (q : ℂ) := by
        have hc1 : Polynomial.C (s * zeta3) + Polynomial.C (s * starRingEnd ℂ zeta3) = -Polynomial.C s := by
          rw [← map_add, ← mul_add, zeta3_add_conj, mul_neg_one, map_neg]
        have hc2 : Polynomial.C (s * zeta3) * Polynomial.C (s * starRingEnd ℂ zeta3) = Polynomial.C (q : ℂ) := by
          rw [← map_mul]; congr 1
          calc s * zeta3 * (s * starRingEnd ℂ zeta3)
              = s ^ 2 * (zeta3 * starRingEnd ℂ zeta3) := by ring
            _ = (q : ℂ) := by rw [zeta3_mul_conj, mul_one, sq_sqrt_nat_cast]
        calc (Polynomial.X - Polynomial.C (s * zeta3)) * (Polynomial.X - Polynomial.C (s * starRingEnd ℂ zeta3))
            = Polynomial.X ^ 2 -
                Polynomial.X * (Polynomial.C (s * zeta3) + Polynomial.C (s * starRingEnd ℂ zeta3)) +
                Polynomial.C (s * zeta3) * Polynomial.C (s * starRingEnd ℂ zeta3) := by ring
          _ = Polynomial.X ^ 2 - Polynomial.X * (-Polynomial.C s) + Polynomial.C (q : ℂ) := by rw [hc1, hc2]
          _ = Polynomial.X ^ 2 + Polynomial.C s * Polynomial.X + Polynomial.C (q : ℂ) := by ring
      have hq2 : (Polynomial.X - Polynomial.C (-(s * zeta3))) *
          (Polynomial.X - Polynomial.C (-(s * starRingEnd ℂ zeta3))) =
          Polynomial.X ^ 2 - Polynomial.C s * Polynomial.X + Polynomial.C (q : ℂ) := by
        have hc1 : Polynomial.C (-(s * zeta3)) + Polynomial.C (-(s * starRingEnd ℂ zeta3)) = Polynomial.C s := by
          rw [← map_add, ← neg_add, ← mul_add, zeta3_add_conj, mul_neg_one, neg_neg]
        have hc2 : Polynomial.C (-(s * zeta3)) * Polynomial.C (-(s * starRingEnd ℂ zeta3)) = Polynomial.C (q : ℂ) := by
          rw [← map_mul]; congr 1
          calc -(s * zeta3) * -(s * starRingEnd ℂ zeta3)
              = s ^ 2 * (zeta3 * starRingEnd ℂ zeta3) := by ring
            _ = (q : ℂ) := by rw [zeta3_mul_conj, mul_one, sq_sqrt_nat_cast]
        calc (Polynomial.X - Polynomial.C (-(s * zeta3))) * (Polynomial.X - Polynomial.C (-(s * starRingEnd ℂ zeta3)))
            = Polynomial.X ^ 2 -
                Polynomial.X * (Polynomial.C (-(s * zeta3)) + Polynomial.C (-(s * starRingEnd ℂ zeta3))) +
                Polynomial.C (-(s * zeta3)) * Polynomial.C (-(s * starRingEnd ℂ zeta3)) := by ring
          _ = Polynomial.X ^ 2 - Polynomial.X * Polynomial.C s + Polynomial.C (q : ℂ) := by rw [hc1, hc2]
          _ = Polynomial.X ^ 2 - Polynomial.C s * Polynomial.X + Polynomial.C (q : ℂ) := by ring
      have hCsq : (Polynomial.C s : Polynomial ℂ) ^ 2 = Polynomial.C (q : ℂ) := by
        rw [← map_pow, sq_sqrt_nat_cast]
      have hmul : (Polynomial.X ^ 2 + Polynomial.C s * Polynomial.X + Polynomial.C (q : ℂ)) *
          (Polynomial.X ^ 2 - Polynomial.C s * Polynomial.X + Polynomial.C (q : ℂ)) = mapC P2 := by
        simp only [mapC, P2, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
          Polynomial.map_X, Polynomial.map_C]
        simp only [eq_intCast, Int.cast_natCast, map_pow]
        calc (Polynomial.X ^ 2 + Polynomial.C s * Polynomial.X + Polynomial.C (q : ℂ)) *
              (Polynomial.X ^ 2 - Polynomial.C s * Polynomial.X + Polynomial.C (q : ℂ))
            = Polynomial.X ^ 4 + (2 * Polynomial.C (q : ℂ) - (Polynomial.C s) ^ 2) * Polynomial.X ^ 2 +
                Polynomial.C (q : ℂ) ^ 2 := by ring
          _ = Polynomial.X ^ 4 + Polynomial.C (q : ℂ) * Polynomial.X ^ 2 + Polynomial.C (q : ℂ) ^ 2 := by
              rw [hCsq]; ring
      calc mapC P2
          = (Polynomial.X ^ 2 + Polynomial.C s * Polynomial.X + Polynomial.C (q : ℂ)) *
              (Polynomial.X ^ 2 - Polynomial.C s * Polynomial.X + Polynomial.C (q : ℂ)) := hmul.symm
        _ = ((Polynomial.X - Polynomial.C (s * zeta3)) *
              (Polynomial.X - Polynomial.C (s * starRingEnd ℂ zeta3))) *
            ((Polynomial.X - Polynomial.C (-(s * zeta3))) *
              (Polynomial.X - Polynomial.C (-(s * starRingEnd ℂ zeta3)))) := by rw [hq1, hq2]
        _ = (Polynomial.X - Polynomial.C (s * zeta3)) *
            ((Polynomial.X - Polynomial.C (s * starRingEnd ℂ zeta3)) *
             (Polynomial.X - Polynomial.C (-(s * zeta3))) *
             (Polynomial.X - Polynomial.C (-(s * starRingEnd ℂ zeta3)))) := by ring
    let R3 : Polynomial ℂ :=
      (Polynomial.X - Polynomial.C (s * starRingEnd ℂ zeta3)) *
      (Polynomial.X - Polynomial.C (-(s * zeta3))) *
      (Polynomial.X - Polynomial.C (-(s * starRingEnd ℂ zeta3)))
    have hR3_ne : R3.eval (s * zeta3) ≠ 0 := by
      simp only [R3, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
      · exact sub_ne_zero.mpr (fun h => zeta3_ne_conj (mul_left_cancel₀ hs_ne0 h))
      · refine sub_ne_zero.mpr (fun h => ?_)
        have hz0 : zeta3 = 0 := by
          have h2z : (2 : ℂ) * zeta3 = 0 := by
            have := mul_left_cancel₀ hs_ne0 (show s * zeta3 = s * (-zeta3) by simpa using h)
            linear_combination this
          exact (mul_eq_zero.mp h2z).resolve_left (by norm_num)
        have him := congrArg Complex.im hz0
        simp only [Complex.zero_im] at him
        linarith [zeta3_im_pos]
      · refine sub_ne_zero.mpr (fun h => ?_)
        have hre := congrArg Complex.re (mul_left_cancel₀ hs_ne0 (show s * zeta3 = s * (-starRingEnd ℂ zeta3) by simpa using h))
        simp only [Complex.neg_re, Complex.conj_re, zeta3_re] at hre
        norm_num at hre
    have ha : (Polynomial.X - Polynomial.C (s * zeta3)) ^ k₂ ≠ 0 :=
      pow_ne_zero k₂ (Polynomial.X_sub_C_ne_zero _)
    have hb : R3 ^ k₂ ≠ 0 := by
      intro h0
      have := congrArg (Polynomial.eval (s * zeta3)) h0
      rw [Polynomial.eval_pow, Polynomial.eval_zero] at this
      exact pow_ne_zero k₂ hR3_ne this
    rw [mapC_mul, Polynomial.rootMultiplicity_mul (mul_ne_zero hne1 hne2),
      Polynomial.rootMultiplicity_eq_zero (by rw [Polynomial.IsRoot, mapC_pow, Polynomial.eval_pow]; exact pow_ne_zero k₁ hP1_sz),
      zero_add, mapC_pow, hP2_fac, mul_pow,
      Polynomial.rootMultiplicity_mul (mul_ne_zero ha hb),
      Polynomial.rootMultiplicity_X_sub_C_pow,
      Polynomial.rootMultiplicity_eq_zero (by rw [Polynomial.IsRoot, Polynomial.eval_pow]; exact pow_ne_zero k₂ hR3_ne),
      add_zero]

private lemma nonsquare_zeta3_mult_eq {q : ℕ} (hq : 1 ≤ q) (hns : ∀ m : ℕ, m ^ 2 ≠ q) :
    ∀ P : Polynomial ℤ,
      (mapC P).rootMultiplicity (((Real.sqrt q : ℝ) : ℂ) * zeta3) =
        (mapC P).rootMultiplicity (-(((Real.sqrt q : ℝ) : ℂ) * zeta3)) := by
  intro P
  induction hn : P.natDegree using Nat.strong_induction_on generalizing P with
  | h d ih =>
    by_cases hP0 : P = 0
    · simp [hP0, mapC]
    · let s : ℂ := ((Real.sqrt q : ℝ) : ℂ)
      let α : ℂ := s * zeta3
      have hs_ne0 : s ≠ 0 := by
        simp only [s, ne_eq, Complex.ofReal_eq_zero]
        exact ne_of_gt (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < q)))
      have hα_ne : α ≠ -α := by
        intro h
        have h2a : (2 : ℂ) * α = 0 := by linear_combination h
        have hα0 : α = 0 := (mul_eq_zero.mp h2a).resolve_left (by norm_num)
        have hz0 : zeta3 = 0 := (mul_eq_zero.mp hα0).resolve_left hs_ne0
        have him := congrArg Complex.im hz0
        simp only [Complex.zero_im] at him
        linarith [zeta3_im_pos]
      let M2 : Polynomial ℤ :=
        Polynomial.X ^ 2 + Polynomial.C (q : ℤ) * Polynomial.X + Polynomial.C ((q : ℤ) ^ 2)
      have hM2_mon : M2.Monic := by
        have hlt : (Polynomial.C (q : ℤ) * Polynomial.X + Polynomial.C ((q : ℤ) ^ 2)).degree <
            (Polynomial.X ^ 2 : Polynomial ℤ).degree := by
          rw [Polynomial.degree_X_pow]
          apply lt_of_le_of_lt (Polynomial.degree_add_le _ _)
          rw [max_lt_iff]
          exact ⟨lt_of_le_of_lt (Polynomial.degree_C_mul_X_le _) (by norm_num),
            lt_of_le_of_lt Polynomial.degree_C_le (by norm_num)⟩
        rw [show M2 = Polynomial.X ^ 2 + (Polynomial.C (q : ℤ) * Polynomial.X + Polynomial.C ((q : ℤ) ^ 2)) by
          simp only [M2, add_assoc]]
        exact (Polynomial.monic_X_pow 2).add_of_left hlt
      have hM2_deg : M2.natDegree = 2 := by
        have hlt : (Polynomial.C (q : ℤ) * Polynomial.X + Polynomial.C ((q : ℤ) ^ 2)).natDegree <
            (Polynomial.X ^ 2 : Polynomial ℤ).natDegree := by
          rw [Polynomial.natDegree_X_pow]
          apply lt_of_le_of_lt (Polynomial.natDegree_add_le _ _)
          rw [max_lt_iff]
          exact ⟨lt_of_le_of_lt (show (Polynomial.C (q : ℤ) * Polynomial.X).natDegree ≤ 1 from le_trans Polynomial.natDegree_mul_le (by simp)) (by norm_num), by simp⟩
        rw [show M2 = Polynomial.X ^ 2 + (Polynomial.C (q : ℤ) * Polynomial.X + Polynomial.C ((q : ℤ) ^ 2)) by
          simp only [M2, add_assoc]]
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
      have hM2_root : (mapC M2).eval ((q : ℂ) * zeta3 ^ 2) = 0 := by
        simp only [mapC, M2, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
          Polynomial.map_X, Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
        simp only [eq_intCast, Int.cast_pow, Int.cast_natCast]
        have h3 : zeta3 ^ 3 = 1 := by
          linear_combination (zeta3 - 1) * zeta3_sq_add_zeta3_add_one
        calc ((q : ℂ) * zeta3 ^ 2) ^ 2 + (q : ℂ) * ((q : ℂ) * zeta3 ^ 2) + (q : ℂ) ^ 2
            = (q : ℂ) ^ 2 * (zeta3 * zeta3 ^ 3 + zeta3 ^ 2 + 1) := by ring
          _ = (q : ℂ) ^ 2 * (zeta3 ^ 2 + zeta3 + 1) := by rw [h3]; ring
          _ = 0 := by rw [zeta3_sq_add_zeta3_add_one, mul_zero]
      have hM4_eq : M2.comp (Polynomial.X ^ 2) =
          Polynomial.X ^ 4 + Polynomial.C (q : ℤ) * Polynomial.X ^ 2 + Polynomial.C ((q : ℤ) ^ 2) := by
        simp only [M2, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp,
          Polynomial.X_comp, Polynomial.C_comp]
        ring
      have hdvd_iff : ∀ σ : ℂ, (σ = α ∨ σ = -α) → (mapC P).eval σ = 0 →
          M2.comp (Polynomial.X ^ 2) ∣ P := by
        intro σ hσ hev
        rcases poly_even_odd_decomp P with ⟨A, B, hPeq⟩
        let rA := A %ₘ M2
        let rB := B %ₘ M2
        have hrA_deg : rA.degree < 2 := by
          have := Polynomial.degree_modByMonic_lt A hM2_mon
          rwa [Polynomial.degree_eq_natDegree hM2_mon.ne_zero, hM2_deg] at this
        have hrB_deg : rB.degree < 2 := by
          have := Polynomial.degree_modByMonic_lt B hM2_mon
          rwa [Polynomial.degree_eq_natDegree hM2_mon.ne_zero, hM2_deg] at this
        have hrA_eq : rA = Polynomial.C (rA.coeff 0) + Polynomial.C (rA.coeff 1) * Polynomial.X := by
          ext n
          rcases n with _ | _ | n
          · simp
          · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]; simp
          · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
              Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_add]
            exact Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hrA_deg (by norm_cast; omega))
        have hrB_eq : rB = Polynomial.C (rB.coeff 0) + Polynomial.C (rB.coeff 1) * Polynomial.X := by
          ext n
          rcases n with _ | _ | n
          · simp
          · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]; simp
          · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
              Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_add]
            exact Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hrB_deg (by norm_cast; omega))
        have hσ2 : σ ^ 2 = (q : ℂ) * zeta3 ^ 2 := by
          rcases hσ with rfl | rfl
          · simp only [α, s, mul_pow, sq_sqrt_nat_cast]
          · simp only [α, s, neg_sq, mul_pow, sq_sqrt_nat_cast]
        have hA_eval : (mapC A).eval ((q : ℂ) * zeta3 ^ 2) = (mapC rA).eval ((q : ℂ) * zeta3 ^ 2) := by
          have hdiv := (Polynomial.modByMonic_add_div A M2).symm
          have h1 := congrArg (fun Q => (mapC Q).eval ((q : ℂ) * zeta3 ^ 2)) hdiv
          simp only [mapC, Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add,
            Polynomial.eval_mul] at h1
          rw [show (M2.map (Int.castRingHom ℂ)).eval ((q : ℂ) * zeta3 ^ 2) = 0 from hM2_root,
            zero_mul, add_zero] at h1
          exact h1
        have hB_eval : (mapC B).eval ((q : ℂ) * zeta3 ^ 2) = (mapC rB).eval ((q : ℂ) * zeta3 ^ 2) := by
          have hdiv := (Polynomial.modByMonic_add_div B M2).symm
          have h1 := congrArg (fun Q => (mapC Q).eval ((q : ℂ) * zeta3 ^ 2)) hdiv
          simp only [mapC, Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add,
            Polynomial.eval_mul] at h1
          rw [show (M2.map (Int.castRingHom ℂ)).eval ((q : ℂ) * zeta3 ^ 2) = 0 from hM2_root,
            zero_mul, add_zero] at h1
          exact h1
        have hrem_zero : (mapC rA).eval ((q : ℂ) * zeta3 ^ 2) +
            σ * (mapC rB).eval ((q : ℂ) * zeta3 ^ 2) = 0 := by
          have h1 := congrArg (fun Q => (mapC Q).eval σ) hPeq
          rw [hev] at h1
          simp only [mapC, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_comp,
            Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul,
            Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X, hσ2] at h1
          rw [show (A.map (Int.castRingHom ℂ)).eval ((q : ℂ) * zeta3 ^ 2) =
                (mapC rA).eval ((q : ℂ) * zeta3 ^ 2) from hA_eval,
              show (B.map (Int.castRingHom ℂ)).eval ((q : ℂ) * zeta3 ^ 2) =
                (mapC rB).eval ((q : ℂ) * zeta3 ^ 2) from hB_eval] at h1
          exact h1.symm
        let a0 : ℤ := rA.coeff 0
        let a1 : ℤ := rA.coeff 1
        let b0 : ℤ := rB.coeff 0
        let b1 : ℤ := rB.coeff 1
        have hrA_val : (mapC rA).eval ((q : ℂ) * zeta3 ^ 2) =
            ((a0 - q * a1 : ℤ) : ℂ) + ((-(q * a1) : ℤ) : ℂ) * zeta3 := by
          conv_lhs => rw [hrA_eq]
          simp only [mapC, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
            Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
          simp only [eq_intCast, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_natCast]
          have hz2 : zeta3 ^ 2 = -1 - zeta3 := by linear_combination zeta3_sq_add_zeta3_add_one
          rw [hz2]; ring
        have hrB_val : zeta3 * (mapC rB).eval ((q : ℂ) * zeta3 ^ 2) =
            ((q * b1 : ℤ) : ℂ) + ((b0 : ℤ) : ℂ) * zeta3 := by
          conv_lhs => rw [hrB_eq]
          simp only [mapC, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
            Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
          simp only [eq_intCast, Int.cast_mul, Int.cast_natCast]
          have hz3 : zeta3 ^ 3 = 1 := by
            linear_combination (zeta3 - 1) * zeta3_sq_add_zeta3_add_one
          calc zeta3 * ((b0 : ℂ) + (b1 : ℂ) * ((q : ℂ) * zeta3 ^ 2))
              = (q : ℂ) * (b1 : ℂ) * zeta3 ^ 3 + (b0 : ℂ) * zeta3 := by ring
            _ = (q : ℂ) * (b1 : ℂ) + (b0 : ℂ) * zeta3 := by rw [hz3, mul_one]
        have hzero4 : a0 = 0 ∧ a1 = 0 ∧ b0 = 0 ∧ b1 = 0 := by
          rcases hσ with rfl | rfl
          · have hcomb : ((a0 - q * a1 : ℤ) : ℂ) + ((-(q * a1) : ℤ) : ℂ) * zeta3 +
                s * (((q * b1 : ℤ) : ℂ) + ((b0 : ℤ) : ℂ) * zeta3) = 0 := by
              rw [← hrA_val, ← hrB_val, ← mul_assoc]
              exact hrem_zero
            have him := congrArg Complex.im hcomb
            simp only [s, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero, zero_add,
              Complex.zero_im] at him
            have him' : (((-(q * a1) : ℤ) : ℝ) + Real.sqrt q * ((b0 : ℤ) : ℝ)) * zeta3.im = 0 := by
              linarith
            have him0 : ((-(q * a1) : ℤ) : ℝ) + Real.sqrt q * ((b0 : ℤ) : ℝ) = 0 :=
              (mul_eq_zero.mp him').resolve_right (ne_of_gt zeta3_im_pos)
            rcases irrational_sqrt_linear hns him0 with ⟨hqa1, hb0⟩
            have ha1 : a1 = 0 := by
              have hqZ : (q : ℤ) ≠ 0 := by omega
              exact (mul_eq_zero.mp (neg_eq_zero.mp hqa1)).resolve_left hqZ
            have hre := congrArg Complex.re hcomb
            simp only [s, ha1, hb0, mul_zero, sub_zero, neg_zero, Int.cast_zero, zero_mul,
              add_zero, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              Complex.intCast_re, Complex.intCast_im, sub_zero, Complex.zero_re] at hre
            rcases irrational_sqrt_linear hns hre with ⟨ha0, hqb1⟩
            have hb1 : b1 = 0 := by
              have hqZ : (q : ℤ) ≠ 0 := by omega
              exact (mul_eq_zero.mp hqb1).resolve_left hqZ
            exact ⟨ha0, ha1, hb0, hb1⟩
          · have hcomb : ((a0 - q * a1 : ℤ) : ℂ) + ((-(q * a1) : ℤ) : ℂ) * zeta3 -
                s * (((q * b1 : ℤ) : ℂ) + ((b0 : ℤ) : ℂ) * zeta3) = 0 := by
              rw [← hrA_val, ← hrB_val, ← mul_assoc]
              have : (mapC rA).eval ((q : ℂ) * zeta3 ^ 2) +
                  -(s * zeta3) * (mapC rB).eval ((q : ℂ) * zeta3 ^ 2) =
                  (mapC rA).eval ((q : ℂ) * zeta3 ^ 2) -
                  s * zeta3 * (mapC rB).eval ((q : ℂ) * zeta3 ^ 2) := by ring
              rw [← this]; exact hrem_zero
            have him := congrArg Complex.im hcomb
            simp only [s, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
              add_zero, zero_add, Complex.zero_im] at him
            have him' : (((-(q * a1) : ℤ) : ℝ) + Real.sqrt q * ((-b0 : ℤ) : ℝ)) * zeta3.im = 0 := by
              push_cast at him ⊢; linarith
            have him0 : ((-(q * a1) : ℤ) : ℝ) + Real.sqrt q * ((-b0 : ℤ) : ℝ) = 0 :=
              (mul_eq_zero.mp him').resolve_right (ne_of_gt zeta3_im_pos)
            rcases irrational_sqrt_linear hns him0 with ⟨hqa1, hnb0⟩
            have hb0 : b0 = 0 := neg_eq_zero.mp hnb0
            have ha1 : a1 = 0 := by
              have hqZ : (q : ℤ) ≠ 0 := by omega
              exact (mul_eq_zero.mp (neg_eq_zero.mp hqa1)).resolve_left hqZ
            have hre := congrArg Complex.re hcomb
            simp only [s, ha1, hb0, mul_zero, sub_zero, neg_zero, Int.cast_zero, zero_mul,
              add_zero, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im, Complex.zero_re] at hre
            have hre' : (a0 : ℝ) + Real.sqrt q * ((-(q * b1) : ℤ) : ℝ) = 0 := by
              push_cast at hre ⊢; linarith
            rcases irrational_sqrt_linear hns hre' with ⟨ha0, hnqb1⟩
            have hb1 : b1 = 0 := by
              have hqZ : (q : ℤ) ≠ 0 := by omega
              exact (mul_eq_zero.mp (neg_eq_zero.mp hnqb1)).resolve_left hqZ
            exact ⟨ha0, ha1, hb0, hb1⟩
        have hrA0 : rA = 0 := by rw [hrA_eq]; simp [a0, a1, hzero4.1, hzero4.2.1]
        have hrB0 : rB = 0 := by rw [hrB_eq]; simp [b0, b1, hzero4.2.2.1, hzero4.2.2.2]
        have hAdvd : M2 ∣ A := by
          have hdiv := Polynomial.modByMonic_add_div A M2
          rw [show A %ₘ M2 = 0 from hrA0, zero_add] at hdiv
          exact ⟨A /ₘ M2, hdiv.symm⟩
        have hBdvd : M2 ∣ B := by
          have hdiv := Polynomial.modByMonic_add_div B M2
          rw [show B %ₘ M2 = 0 from hrB0, zero_add] at hdiv
          exact ⟨B /ₘ M2, hdiv.symm⟩
        rcases hAdvd with ⟨A', hA'⟩
        rcases hBdvd with ⟨B', hB'⟩
        refine ⟨A'.comp (Polynomial.X ^ 2) + Polynomial.X * B'.comp (Polynomial.X ^ 2), ?_⟩
        rw [hPeq, hA', hB', Polynomial.mul_comp, Polynomial.mul_comp]
        ring
      by_cases h1 : (mapC P).eval α = 0
      · rcases hdvd_iff α (Or.inl rfl) h1 with ⟨Q, hPQ⟩
        have hQ0 : Q ≠ 0 := by intro h; apply hP0; rw [hPQ, h, mul_zero]
        have hM4_weil := weilQPoly_general_zeta3_factor q
        rw [← hM4_eq] at hM4_weil
        have hQdeg : Q.natDegree < d := by
          rw [← hn, hPQ, Polynomial.natDegree_mul hM4_weil.1.ne_zero hQ0, hM4_weil.2.1]
          omega
        have hM4_fac : mapC (M2.comp (Polynomial.X ^ 2)) =
            (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C (-α)) *
            ((Polynomial.X - Polynomial.C (s * starRingEnd ℂ zeta3)) *
             (Polynomial.X - Polynomial.C (-(s * starRingEnd ℂ zeta3)))) := by
          rw [hM4_eq]
          have hq1 : (Polynomial.X - Polynomial.C α) *
              (Polynomial.X - Polynomial.C (s * starRingEnd ℂ zeta3)) =
              Polynomial.X ^ 2 + Polynomial.C s * Polynomial.X + Polynomial.C (q : ℂ) := by
            have hc1 : Polynomial.C α + Polynomial.C (s * starRingEnd ℂ zeta3) = -Polynomial.C s := by
              rw [← map_add]; simp only [α, ← mul_add, zeta3_add_conj, mul_neg_one, map_neg]
            have hc2 : Polynomial.C α * Polynomial.C (s * starRingEnd ℂ zeta3) = Polynomial.C (q : ℂ) := by
              rw [← map_mul]; congr 1
              calc α * (s * starRingEnd ℂ zeta3) = s ^ 2 * (zeta3 * starRingEnd ℂ zeta3) := by
                    simp only [α]; ring
                _ = (q : ℂ) := by rw [zeta3_mul_conj, mul_one, sq_sqrt_nat_cast]
            calc (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C (s * starRingEnd ℂ zeta3))
                = Polynomial.X ^ 2 -
                    Polynomial.X * (Polynomial.C α + Polynomial.C (s * starRingEnd ℂ zeta3)) +
                    Polynomial.C α * Polynomial.C (s * starRingEnd ℂ zeta3) := by ring
              _ = Polynomial.X ^ 2 - Polynomial.X * (-Polynomial.C s) + Polynomial.C (q : ℂ) := by
                  rw [hc1, hc2]
              _ = Polynomial.X ^ 2 + Polynomial.C s * Polynomial.X + Polynomial.C (q : ℂ) := by ring
          have hq2 : (Polynomial.X - Polynomial.C (-α)) *
              (Polynomial.X - Polynomial.C (-(s * starRingEnd ℂ zeta3))) =
              Polynomial.X ^ 2 - Polynomial.C s * Polynomial.X + Polynomial.C (q : ℂ) := by
            have hc1 : Polynomial.C (-α) + Polynomial.C (-(s * starRingEnd ℂ zeta3)) = Polynomial.C s := by
              rw [← map_add]; simp only [α, ← neg_add, ← mul_add, zeta3_add_conj, mul_neg_one, neg_neg]
            have hc2 : Polynomial.C (-α) * Polynomial.C (-(s * starRingEnd ℂ zeta3)) = Polynomial.C (q : ℂ) := by
              rw [← map_mul]; congr 1
              calc (-α) * -(s * starRingEnd ℂ zeta3) = s ^ 2 * (zeta3 * starRingEnd ℂ zeta3) := by
                    simp only [α]; ring
                _ = (q : ℂ) := by rw [zeta3_mul_conj, mul_one, sq_sqrt_nat_cast]
            calc (Polynomial.X - Polynomial.C (-α)) * (Polynomial.X - Polynomial.C (-(s * starRingEnd ℂ zeta3)))
                = Polynomial.X ^ 2 -
                    Polynomial.X * (Polynomial.C (-α) + Polynomial.C (-(s * starRingEnd ℂ zeta3))) +
                    Polynomial.C (-α) * Polynomial.C (-(s * starRingEnd ℂ zeta3)) := by ring
              _ = Polynomial.X ^ 2 - Polynomial.X * Polynomial.C s + Polynomial.C (q : ℂ) := by
                  rw [hc1, hc2]
              _ = Polynomial.X ^ 2 - Polynomial.C s * Polynomial.X + Polynomial.C (q : ℂ) := by ring
          have hCsq : (Polynomial.C s : Polynomial ℂ) ^ 2 = Polynomial.C (q : ℂ) := by
            rw [← map_pow, sq_sqrt_nat_cast]
          simp only [mapC, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
            Polynomial.map_X, Polynomial.map_C]
          simp only [eq_intCast, Int.cast_natCast, map_pow]
          have hmul : (Polynomial.X ^ 2 + Polynomial.C s * Polynomial.X + Polynomial.C (q : ℂ)) *
              (Polynomial.X ^ 2 - Polynomial.C s * Polynomial.X + Polynomial.C (q : ℂ)) =
              Polynomial.X ^ 4 + Polynomial.C (q : ℂ) * Polynomial.X ^ 2 + Polynomial.C (q : ℂ) ^ 2 := by
            calc (Polynomial.X ^ 2 + Polynomial.C s * Polynomial.X + Polynomial.C (q : ℂ)) *
                  (Polynomial.X ^ 2 - Polynomial.C s * Polynomial.X + Polynomial.C (q : ℂ))
                = Polynomial.X ^ 4 + (2 * Polynomial.C (q : ℂ) - (Polynomial.C s) ^ 2) * Polynomial.X ^ 2 +
                    Polynomial.C (q : ℂ) ^ 2 := by ring
              _ = Polynomial.X ^ 4 + Polynomial.C (q : ℂ) * Polynomial.X ^ 2 + Polynomial.C (q : ℂ) ^ 2 := by
                  rw [hCsq]; ring
          rw [← hmul, ← hq1, ← hq2]; ring
        let R2 : Polynomial ℂ :=
          (Polynomial.X - Polynomial.C (s * starRingEnd ℂ zeta3)) *
          (Polynomial.X - Polynomial.C (-(s * starRingEnd ℂ zeta3)))
        have hR2_p : R2.eval α ≠ 0 := by
          simp only [R2, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
          refine mul_ne_zero ?_ ?_
          · exact sub_ne_zero.mpr (fun h => zeta3_ne_conj (mul_left_cancel₀ hs_ne0 h))
          · refine sub_ne_zero.mpr (fun h => ?_)
            have hre := congrArg Complex.re (mul_left_cancel₀ hs_ne0 (show s * zeta3 = s * (-starRingEnd ℂ zeta3) by simpa [α] using h))
            simp only [Complex.neg_re, Complex.conj_re, zeta3_re] at hre
            norm_num at hre
        have hR2_m : R2.eval (-α) ≠ 0 := by
          simp only [R2, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
          refine mul_ne_zero ?_ ?_
          · refine sub_ne_zero.mpr (fun h => ?_)
            have hre := congrArg Complex.re (mul_left_cancel₀ hs_ne0 (show s * (-zeta3) = s * starRingEnd ℂ zeta3 by simpa [α] using h))
            simp only [Complex.neg_re, Complex.conj_re, zeta3_re] at hre
            norm_num at hre
          · exact sub_ne_zero.mpr (fun h => zeta3_ne_conj (mul_left_cancel₀ hs_ne0 (neg_inj.mp h)))
        have hQ_ne : mapC Q ≠ 0 := by
          intro h; apply hQ0
          exact Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective (by simpa [mapC] using h)
        have hM4_ne : mapC (M2.comp (Polynomial.X ^ 2)) ≠ 0 :=
          (hM4_weil.1.map (Int.castRingHom ℂ)).ne_zero
        have hR2_ne : R2 ≠ 0 := fun h => hR2_p (by simp [h])
        have hlin1 : Polynomial.X - Polynomial.C α ≠ 0 := Polynomial.X_sub_C_ne_zero _
        have hlin2 : Polynomial.X - Polynomial.C (-α) ≠ 0 := Polynomial.X_sub_C_ne_zero _
        have hrm_p : (mapC P).rootMultiplicity α = 1 + (mapC Q).rootMultiplicity α := by
          rw [hPQ, mapC_mul, Polynomial.rootMultiplicity_mul (mul_ne_zero hM4_ne hQ_ne),
            hM4_fac, Polynomial.rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hlin1 hlin2) hR2_ne),
            Polynomial.rootMultiplicity_mul (mul_ne_zero hlin1 hlin2),
            Polynomial.rootMultiplicity_X_sub_C_self,
            rootMultiplicity_X_sub_C_of_ne hα_ne,
            Polynomial.rootMultiplicity_eq_zero hR2_p, add_zero, add_zero]
        have hrm_m : (mapC P).rootMultiplicity (-α) = 1 + (mapC Q).rootMultiplicity (-α) := by
          rw [hPQ, mapC_mul, Polynomial.rootMultiplicity_mul (mul_ne_zero hM4_ne hQ_ne),
            hM4_fac, Polynomial.rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hlin1 hlin2) hR2_ne),
            Polynomial.rootMultiplicity_mul (mul_ne_zero hlin1 hlin2),
            rootMultiplicity_X_sub_C_of_ne hα_ne.symm,
            Polynomial.rootMultiplicity_X_sub_C_self,
            Polynomial.rootMultiplicity_eq_zero hR2_m, zero_add, add_zero]
        rw [hrm_p, hrm_m, ih Q.natDegree hQdeg Q rfl]
      · by_cases h2 : (mapC P).eval (-α) = 0
        · exfalso
          rcases hdvd_iff (-α) (Or.inr rfl) h2 with ⟨Q, hPQ⟩
          apply h1
          rw [hPQ, mapC_mul, Polynomial.eval_mul]
          simp only [mapC, Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X,
            Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X]
          have hα2 : α ^ 2 = (q : ℂ) * zeta3 ^ 2 := by simp only [α, s, mul_pow, sq_sqrt_nat_cast]
          rw [hα2, show (M2.map (Int.castRingHom ℂ)).eval ((q : ℂ) * zeta3 ^ 2) = 0 from hM2_root,
            zero_mul]
        · rw [Polynomial.rootMultiplicity_eq_zero h1, Polynomial.rootMultiplicity_eq_zero h2]

end OMA.P_mo_363142

theorem OMA.solution : type_of% @OMA.S_mo_363142.main := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro q g₁ g₂ P₁ P₂ h1 h2
    exact OMA.P_mo_363142.weilQPoly_mul h1 h2
  · intro q g hq P hP
    exact OMA.P_mo_363142.weilQPoly_eval_zero hq hP
  · intro q g hq P hP
    exact OMA.P_mo_363142.weilQPoly_even_sqrt_mult hq hP
  · intro q hns P
    exact OMA.P_mo_363142.nonsquare_sqrt_mult_eq hns P
  · intro m k₁ k₂ hm
    exact OMA.P_mo_363142.prescribe_square_q m k₁ k₂ hm
  · intro q k₁ k₂ hq
    exact OMA.P_mo_363142.prescribe_general_q q k₁ k₂ hq
  · intro q hq hns P
    exact OMA.P_mo_363142.nonsquare_zeta3_mult_eq hq hns P
