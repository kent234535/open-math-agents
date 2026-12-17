import OMAStatements.S_mo_408182
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial

/-!
# Proof of MathOverflow 408182: Can components vanish without a trace?

Source: https://mathoverflow.net/questions/408182
-/

namespace OMA.P_mo_408182

open OMA.S_mo_408182 MvPolynomial

/-! ### Part 1: No component can vanish without a nilpotent trace over a DVR -/

section NoVanishingWithoutTrace

private theorem no_vanishing_without_trace
    (R A : Type 0) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Algebra R A] [Module.Flat R A]
    (π : R) (hπ : Irreducible π) (hπm : algebraMap R A π ∈ IsLocalRing.maximalIdeal A)
    (hred : IsReduced (A ⧸ Ideal.span {algebraMap R A π}))
    (hq_ex : ∃ q : Ideal A, q.IsPrime ∧ Ideal.span {algebraMap R A π} ≤ q ∧
      q < IsLocalRing.maximalIdeal A) :
    ¬ ∃ p ∈ minimalPrimes A, (p ⊔ Ideal.span {algebraMap R A π}).radical =
      IsLocalRing.maximalIdeal A := by
  set aπ : A := algebraMap R A π
  set I : Ideal A := Ideal.span {aπ}
  set m : Ideal A := IsLocalRing.maximalIdeal A
  have haπ_reg : ∀ x : A, aπ * x = 0 → x = 0 := by
    have hπ_mem : π ∈ nonZeroDivisors R := mem_nonZeroDivisors_of_ne_zero hπ.ne_zero
    have hreg : IsSMulRegular A π := Module.Flat.isSMulRegular_of_nonZeroDivisors hπ_mem
    intro x hx
    apply hreg
    dsimp only
    rw [smul_zero, Algebra.smul_def]
    exact hx
  have haπ_pow_reg : ∀ k : ℕ, ∀ x : A, aπ ^ k * x = 0 → x = 0 := by
    intro k
    induction k with
    | zero => intro x hx; simpa using hx
    | succ k ih =>
      intro x hx
      apply ih
      apply haπ_reg
      rw [← mul_assoc, ← pow_succ']
      exact hx
  have hI_rad : I.radical = I := by
    apply le_antisymm _ Ideal.le_radical
    intro z hz
    rcases hz with ⟨n, hn⟩
    have hnil : IsNilpotent (Ideal.Quotient.mk I z) :=
      ⟨n, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact hn⟩
    have hzero : Ideal.Quotient.mk I z = 0 := IsReduced.eq_zero _ hnil
    exact Ideal.Quotient.eq_zero_iff_mem.mp hzero
  have hmin_fin : I.minimalPrimes.Finite := by
    have hfinQ : (minimalPrimes (A ⧸ I)).Finite :=
      minimalPrimes.finite_of_isNoetherianRing (A ⧸ I)
    rw [Ideal.minimalPrimes_eq_comap]
    exact hfinQ.image _
  rcases hq_ex with ⟨q, hq_prime, hIq, hqm⟩
  have hm_not_le : ∀ r ∈ I.minimalPrimes, ¬ m ≤ r := by
    intro r hr hmr
    have hr_le_m : r ≤ m := IsLocalRing.le_maximalIdeal hr.1.1.ne_top
    have hrm : r = m := le_antisymm hr_le_m hmr
    subst hrm
    exact hqm.not_ge (hr.2 ⟨hq_prime, hIq⟩ hqm.le)
  have hx_ex : ∃ x ∈ m, ∀ r ∈ I.minimalPrimes, x ∉ r := by
    by_contra hno
    push Not at hno
    have hsub : (m : Set A) ⊆ ⋃ r ∈ hmin_fin.toFinset, (r : Set A) := by
      intro x hx
      rcases hno x hx with ⟨r, hr, hxr⟩
      exact Set.mem_biUnion (hmin_fin.mem_toFinset.mpr hr) hxr
    have hprime_all : ∀ r ∈ hmin_fin.toFinset, r.IsPrime := fun r hr =>
      (hmin_fin.mem_toFinset.mp hr).1.1
    by_cases hne : hmin_fin.toFinset.Nonempty
    · obtain ⟨r₀, hr₀⟩ := hne
      have hex : ∃ r ∈ hmin_fin.toFinset, m ≤ r :=
        (Ideal.subset_union_prime r₀ r₀ (fun r hr _ _ => hprime_all r hr)).mp hsub
      rcases hex with ⟨r, hr, hmr⟩
      exact hm_not_le r (hmin_fin.mem_toFinset.mp hr) hmr
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne] at hsub
      have hm_zero : (0 : A) ∈ m := m.zero_mem
      have := hsub hm_zero
      simp at this
  rcases hx_ex with ⟨x, hxm, hx_avoid⟩
  have hx_reg_mod : ∀ y : A, x * y ∈ I → y ∈ I := by
    intro y hxy
    rw [← hI_rad, ← Ideal.sInf_minimalPrimes, Ideal.mem_sInf]
    intro r hr
    have hxyr : x * y ∈ r := hr.1.2 hxy
    exact (hr.1.1.mem_or_mem hxyr).resolve_left (hx_avoid r hr)
  have hx_pow_reg_mod : ∀ n : ℕ, ∀ y : A, x ^ n * y ∈ I → y ∈ I := by
    intro n
    induction n with
    | zero => intro y hy; simpa using hy
    | succ n ih =>
      intro y hy
      apply ih
      apply hx_reg_mod
      rw [← mul_assoc, ← pow_succ']
      exact hy
  rintro ⟨p, hp_min, hp_rad⟩
  have hp_assoc : IsAssociatedPrime p A := by
    have hann : Module.annihilator A A = ⊥ := by
      ext a
      simp only [Module.mem_annihilator, Submodule.mem_bot, smul_eq_mul]
      exact ⟨fun h => by simpa using h 1, fun h y => by simp [h]⟩
    have hp' : p ∈ (Module.annihilator A A).minimalPrimes := by
      rw [hann]
      exact hp_min
    exact Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes A A hp'
  rw [isAssociatedPrime_iff] at hp_assoc
  rcases hp_assoc with ⟨hp_prime, s, hp_eq⟩
  have hs_ne : s ≠ 0 := by
    intro hs0
    apply hp_prime.ne_top
    rw [hp_eq, hs0]
    ext a
    simp [Submodule.mem_colon_singleton]
  have hp_ann : ∀ u ∈ p, u * s = 0 := by
    intro u hu
    rw [hp_eq, Submodule.mem_colon_singleton] at hu
    simpa [smul_eq_mul] using hu
  have hxm' : x ∈ (p ⊔ I).radical := hp_rad.symm ▸ hxm
  rcases hxm' with ⟨n, hxn⟩
  rcases Submodule.mem_sup.mp hxn with ⟨u, hup, w, hwI, huw⟩
  have hs_div : ∀ k : ℕ, ∃ t : A, s = aπ ^ k * t := by
    intro k
    induction k with
    | zero => exact ⟨s, by simp⟩
    | succ k ih =>
      rcases ih with ⟨t, hst⟩
      have hut : u * t = 0 := by
        apply haπ_pow_reg k
        calc
          aπ ^ k * (u * t) = u * (aπ ^ k * t) := by ring
          _ = u * s := by rw [← hst]
          _ = 0 := hp_ann u hup
      have hxnt : x ^ n * t ∈ I := by
        rw [← huw, add_mul, hut, zero_add]
        exact I.mul_mem_right t hwI
      have htI : t ∈ I := hx_pow_reg_mod n t hxnt
      rcases Ideal.mem_span_singleton.mp htI with ⟨t', htt'⟩
      refine ⟨t', ?_⟩
      rw [hst, htt', pow_succ]
      ring
  have hs_inf : s ∈ ⨅ k : ℕ, m ^ k := by
    rw [Ideal.mem_iInf]
    intro k
    rcases hs_div k with ⟨t, hst⟩
    rw [hst]
    exact Ideal.mul_mem_right t _ (Ideal.pow_mem_pow hπm k)
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing m Ideal.IsPrime.ne_top'] at hs_inf
  exact hs_ne hs_inf

end NoVanishingWithoutTrace

/-! ### Part 2: Explicit flat families in `H_{2t+2, 3}` over any field `k` -/

section HilbertSchemeFamilies

private inductive BasisIdx : Type
  | w (e : ℕ)
  | xw (a e : ℕ)
  | yw (b e : ℕ)
  | zw (e : ℕ)
  deriving DecidableEq

private def basisDeg : BasisIdx → ℕ
  | .w e => e
  | .xw a e => a + 1 + e
  | .yw b e => b + 1 + e
  | .zw e => e + 1

private noncomputable def basisMon {R : Type*} [CommRing R] :
    BasisIdx → MvPolynomial (Fin 4) R
  | .w e => X 3 ^ e
  | .xw a e => X 0 ^ (a + 1) * X 3 ^ e
  | .yw b e => X 1 ^ (b + 1) * X 3 ^ e
  | .zw e => X 2 * X 3 ^ e

private lemma basisMon_isHomogeneous {R : Type*} [CommRing R] (b : BasisIdx) :
    (basisMon (R := R) b).IsHomogeneous (basisDeg b) := by
  cases b with
  | w e =>
    simpa [basisMon, basisDeg] using (isHomogeneous_X R (3 : Fin 4)).pow e
  | xw a e =>
    simpa [basisMon, basisDeg] using
      ((isHomogeneous_X R (0 : Fin 4)).pow (a + 1)).mul ((isHomogeneous_X R (3 : Fin 4)).pow e)
  | yw b e =>
    simpa [basisMon, basisDeg] using
      ((isHomogeneous_X R (1 : Fin 4)).pow (b + 1)).mul ((isHomogeneous_X R (3 : Fin 4)).pow e)
  | zw e =>
    have h := (isHomogeneous_X R (2 : Fin 4)).mul ((isHomogeneous_X R (3 : Fin 4)).pow e)
    simpa [basisMon, basisDeg, add_comm] using h

private noncomputable def emb {R : Type*} [CommRing R] :
    (BasisIdx →₀ R) →ₗ[R] MvPolynomial (Fin 4) R :=
  Finsupp.lsum R (fun b => LinearMap.toSpanSingleton R (MvPolynomial (Fin 4) R) (basisMon b))

private lemma emb_single {R : Type*} [CommRing R] (b : BasisIdx) (c : R) :
    emb (Finsupp.single b c) = c • basisMon b := by
  simp [emb]

private noncomputable def nf1Mon {R : Type*} [CommRing R] (t : R) (m : Fin 4 →₀ ℕ) :
    BasisIdx →₀ R :=
  if m 1 > 0 then
    if m 0 = 0 ∧ m 2 = 0 then Finsupp.single (.yw (m 1 - 1) (m 3)) 1
    else 0
  else if m 0 > 0 then
    Finsupp.single (.xw (m 0 - 1) (m 3 + m 2)) (t ^ m 2)
  else if m 2 > 0 then
    Finsupp.single (.zw (m 3 + m 2 - 1)) (t ^ (m 2 - 1))
  else
    Finsupp.single (.w (m 3)) 1

private noncomputable def nf2Mon {R : Type*} [CommRing R] (t : R) (m : Fin 4 →₀ ℕ) :
    BasisIdx →₀ R :=
  if m 1 > 0 then
    if m 0 = 0 ∧ m 2 = 0 then Finsupp.single (.yw (m 1 - 1) (m 3)) 1
    else 0
  else if m 0 > 0 then
    if m 2 = 0 then Finsupp.single (.xw (m 0 - 1) (m 3)) 1
    else 0
  else if m 2 > 0 then
    Finsupp.single (.zw (m 3 + m 2 - 1)) (t ^ (m 2 - 1))
  else
    Finsupp.single (.w (m 3)) 1

private noncomputable def nf1 {R : Type*} [CommRing R] (t : R) :
    MvPolynomial (Fin 4) R →ₗ[R] (BasisIdx →₀ R) where
  toFun f := f.support.sum fun m => f.coeff m • nf1Mon t m
  map_add' f g := by
    classical
    have h1 : (f + g).support.sum (fun m => (f + g).coeff m • nf1Mon t m) =
        (f.support ∪ g.support).sum (fun m => (f + g).coeff m • nf1Mon t m) := by
      refine Finset.sum_subset MvPolynomial.support_add fun m _ hm => ?_
      rw [MvPolynomial.notMem_support_iff.mp hm, zero_smul]
    have h2 : f.support.sum (fun m => f.coeff m • nf1Mon t m) =
        (f.support ∪ g.support).sum (fun m => f.coeff m • nf1Mon t m) := by
      refine Finset.sum_subset Finset.subset_union_left fun m _ hm => ?_
      rw [MvPolynomial.notMem_support_iff.mp hm, zero_smul]
    have h3 : g.support.sum (fun m => g.coeff m • nf1Mon t m) =
        (f.support ∪ g.support).sum (fun m => g.coeff m • nf1Mon t m) := by
      refine Finset.sum_subset Finset.subset_union_right fun m _ hm => ?_
      rw [MvPolynomial.notMem_support_iff.mp hm, zero_smul]
    rw [h1, h2, h3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.coeff_add, add_smul]
  map_smul' r f := by
    have h1 : (r • f).support.sum (fun m => (r • f).coeff m • nf1Mon t m) =
        f.support.sum (fun m => (r • f).coeff m • nf1Mon t m) := by
      refine Finset.sum_subset MvPolynomial.support_smul fun m _ hm => ?_
      rw [MvPolynomial.notMem_support_iff.mp hm, zero_smul]
    rw [h1, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.coeff_smul, smul_assoc]; rfl

private noncomputable def nf2 {R : Type*} [CommRing R] (t : R) :
    MvPolynomial (Fin 4) R →ₗ[R] (BasisIdx →₀ R) where
  toFun f := f.support.sum fun m => f.coeff m • nf2Mon t m
  map_add' f g := by
    classical
    have h1 : (f + g).support.sum (fun m => (f + g).coeff m • nf2Mon t m) =
        (f.support ∪ g.support).sum (fun m => (f + g).coeff m • nf2Mon t m) := by
      refine Finset.sum_subset MvPolynomial.support_add fun m _ hm => ?_
      rw [MvPolynomial.notMem_support_iff.mp hm, zero_smul]
    have h2 : f.support.sum (fun m => f.coeff m • nf2Mon t m) =
        (f.support ∪ g.support).sum (fun m => f.coeff m • nf2Mon t m) := by
      refine Finset.sum_subset Finset.subset_union_left fun m _ hm => ?_
      rw [MvPolynomial.notMem_support_iff.mp hm, zero_smul]
    have h3 : g.support.sum (fun m => g.coeff m • nf2Mon t m) =
        (f.support ∪ g.support).sum (fun m => g.coeff m • nf2Mon t m) := by
      refine Finset.sum_subset Finset.subset_union_right fun m _ hm => ?_
      rw [MvPolynomial.notMem_support_iff.mp hm, zero_smul]
    rw [h1, h2, h3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.coeff_add, add_smul]
  map_smul' r f := by
    have h1 : (r • f).support.sum (fun m => (r • f).coeff m • nf2Mon t m) =
        f.support.sum (fun m => (r • f).coeff m • nf2Mon t m) := by
      refine Finset.sum_subset MvPolynomial.support_smul fun m _ hm => ?_
      rw [MvPolynomial.notMem_support_iff.mp hm, zero_smul]
    rw [h1, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.coeff_smul, smul_assoc]; rfl

private lemma nf1_monomial {R : Type*} [CommRing R] (t : R) (m : Fin 4 →₀ ℕ) (c : R) :
    nf1 t (monomial m c) = c • nf1Mon t m := by
  classical
  change (monomial m c).support.sum (fun m' => (monomial m c).coeff m' • nf1Mon t m') =
    c • nf1Mon t m
  by_cases hc : c = 0
  · subst hc; simp
  · rw [MvPolynomial.support_monomial, if_neg hc, Finset.sum_singleton, MvPolynomial.coeff_monomial,
      if_pos rfl]

private lemma nf2_monomial {R : Type*} [CommRing R] (t : R) (m : Fin 4 →₀ ℕ) (c : R) :
    nf2 t (monomial m c) = c • nf2Mon t m := by
  classical
  change (monomial m c).support.sum (fun m' => (monomial m c).coeff m' • nf2Mon t m') =
    c • nf2Mon t m
  by_cases hc : c = 0
  · subst hc; simp
  · rw [MvPolynomial.support_monomial, if_neg hc, Finset.sum_singleton, MvPolynomial.coeff_monomial,
      if_pos rfl]

private lemma nf1Mon_mul_gen1 {R : Type*} [CommRing R] (t : R) (m : Fin 4 →₀ ℕ) :
    nf1 t (monomial m 1 * (X 0 * X 1)) = 0 := by
  have h : monomial m (1 : R) * (X 0 * X 1) =
      monomial (m + Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
    simp [X, monomial_mul, add_assoc]
  rw [h, nf1_monomial, one_smul]
  simp [nf1Mon]

private lemma nf1Mon_mul_gen2 {R : Type*} [CommRing R] (t : R) (m : Fin 4 →₀ ℕ) :
    nf1 t (monomial m 1 * (X 0 * X 2 - C t * (X 0 * X 3))) = 0 := by
  have h1 : monomial m (1 : R) * (X 0 * X 2) =
      monomial (m + Finsupp.single 0 1 + Finsupp.single 2 1) 1 := by
    simp [X, monomial_mul, add_assoc]
  have h2 : monomial m (1 : R) * (C t * (X 0 * X 3)) =
      monomial (m + Finsupp.single 0 1 + Finsupp.single 3 1) t := by
    simp [X, C_eq_smul_one, monomial_mul, smul_monomial, add_assoc]
  rw [mul_sub, map_sub, h1, h2, nf1_monomial, nf1_monomial, one_smul]
  simp only [nf1Mon, Finsupp.add_apply, Finsupp.single_apply]
  by_cases h1y : m 1 > 0
  · simp [h1y]
  · simp [h1y, Finsupp.smul_single, add_comm, add_left_comm]
    rw [add_comm 1 (m 2), pow_succ', sub_self]

private lemma nf1Mon_mul_gen3 {R : Type*} [CommRing R] (t : R) (m : Fin 4 →₀ ℕ) :
    nf1 t (monomial m 1 * (X 1 * X 2)) = 0 := by
  have h : monomial m (1 : R) * (X 1 * X 2) =
      monomial (m + Finsupp.single 1 1 + Finsupp.single 2 1) 1 := by
    simp [X, monomial_mul, add_assoc]
  rw [h, nf1_monomial, one_smul]
  simp [nf1Mon]

private lemma nf1Mon_mul_gen4 {R : Type*} [CommRing R] (t : R) (m : Fin 4 →₀ ℕ) :
    nf1 t (monomial m 1 * (X 2 ^ 2 - C t * (X 2 * X 3))) = 0 := by
  have h1 : monomial m (1 : R) * (X 2 ^ 2) =
      monomial (m + Finsupp.single 2 2) 1 := by
    rw [X, monomial_pow, monomial_mul, one_mul, one_pow]
    simp
  have h2 : monomial m (1 : R) * (C t * (X 2 * X 3)) =
      monomial (m + Finsupp.single 2 1 + Finsupp.single 3 1) t := by
    simp [X, C_eq_smul_one, monomial_mul, smul_monomial, add_assoc]
  rw [mul_sub, map_sub, h1, h2, nf1_monomial, nf1_monomial, one_smul]
  simp only [nf1Mon, Finsupp.add_apply, Finsupp.single_apply]
  by_cases h1y : m 1 > 0
  · simp [h1y]
  · by_cases h1x : m 0 > 0
    · simp [h1y, h1x, Finsupp.smul_single, pow_succ',
        show m 3 + (m 2 + 2) = m 3 + 1 + (m 2 + 1) by omega]
    · simp [h1y, h1x, Finsupp.smul_single, pow_succ',
        show m 3 + (m 2 + 2) - 1 = m 3 + 1 + (m 2 + 1) - 1 by omega,
        show m 2 + 2 - 1 = m 2 + 1 by omega]

private lemma nf1_eq_zero_of_mem {R : Type*} [CommRing R] (t : R)
    {f : MvPolynomial (Fin 4) R} (hf : f ∈ familyIdeal₁ t) : nf1 t f = 0 := by
  have hgen : ∀ g ∈ ({X 0 * X 1, X 0 * X 2 - C t * (X 0 * X 3), X 1 * X 2,
      X 2 ^ 2 - C t * (X 2 * X 3)} : Set (MvPolynomial (Fin 4) R)),
      ∀ p : MvPolynomial (Fin 4) R, nf1 t (p * g) = 0 := by
    intro g hg p
    refine p.induction_on' ?_ ?_
    · intro m c
      have hmc : monomial m c = c • monomial m 1 := by simp [smul_monomial]
      rw [hmc, smul_mul_assoc, map_smul]
      rcases hg with rfl | rfl | rfl | rfl
      · rw [nf1Mon_mul_gen1, smul_zero]
      · rw [nf1Mon_mul_gen2, smul_zero]
      · rw [nf1Mon_mul_gen3, smul_zero]
      · rw [nf1Mon_mul_gen4, smul_zero]
    · intro p q hp hq
      rw [add_mul, map_add, hp, hq, add_zero]
  have hle : familyIdeal₁ t ≤
      { carrier := {f | ∀ p, nf1 t (p * f) = 0}
        add_mem' := fun ha hb p => by rw [mul_add, map_add, ha, hb, add_zero]
        zero_mem' := fun p => by simp
        smul_mem' := fun c _ hf p => by
          rw [smul_eq_mul, ← mul_assoc]
          exact hf (p * c) } := by
    rw [familyIdeal₁, Ideal.span_le]
    intro g hg
    exact hgen g hg
  simpa using hle hf 1

private lemma nf2Mon_mul_gen1 {R : Type*} [CommRing R] (t : R) (m : Fin 4 →₀ ℕ) :
    nf2 t (monomial m 1 * (X 0 * X 1)) = 0 := by
  have h : monomial m (1 : R) * (X 0 * X 1) =
      monomial (m + Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
    simp [X, monomial_mul, add_assoc]
  rw [h, nf2_monomial, one_smul]
  simp [nf2Mon]

private lemma nf2Mon_mul_gen2 {R : Type*} [CommRing R] (t : R) (m : Fin 4 →₀ ℕ) :
    nf2 t (monomial m 1 * (X 0 * X 2)) = 0 := by
  have h : monomial m (1 : R) * (X 0 * X 2) =
      monomial (m + Finsupp.single 0 1 + Finsupp.single 2 1) 1 := by
    simp [X, monomial_mul, add_assoc]
  rw [h, nf2_monomial, one_smul]
  simp [nf2Mon]

private lemma nf2Mon_mul_gen3 {R : Type*} [CommRing R] (t : R) (m : Fin 4 →₀ ℕ) :
    nf2 t (monomial m 1 * (X 1 * X 2)) = 0 := by
  have h : monomial m (1 : R) * (X 1 * X 2) =
      monomial (m + Finsupp.single 1 1 + Finsupp.single 2 1) 1 := by
    simp [X, monomial_mul, add_assoc]
  rw [h, nf2_monomial, one_smul]
  simp [nf2Mon]

private lemma nf2Mon_mul_gen4 {R : Type*} [CommRing R] (t : R) (m : Fin 4 →₀ ℕ) :
    nf2 t (monomial m 1 * (X 2 ^ 2 - C t * (X 2 * X 3))) = 0 := by
  have h1 : monomial m (1 : R) * (X 2 ^ 2) =
      monomial (m + Finsupp.single 2 2) 1 := by
    rw [X, monomial_pow, monomial_mul, one_mul, one_pow]
    simp
  have h2 : monomial m (1 : R) * (C t * (X 2 * X 3)) =
      monomial (m + Finsupp.single 2 1 + Finsupp.single 3 1) t := by
    simp [X, C_eq_smul_one, monomial_mul, smul_monomial, add_assoc]
  rw [mul_sub, map_sub, h1, h2, nf2_monomial, nf2_monomial, one_smul]
  simp only [nf2Mon, Finsupp.add_apply, Finsupp.single_apply]
  by_cases h1y : m 1 > 0
  · simp [h1y]
  · by_cases h1x : m 0 > 0
    · simp [h1y, h1x]
    · simp [h1y, h1x, Finsupp.smul_single, pow_succ',
        show m 3 + (m 2 + 2) - 1 = m 3 + 1 + (m 2 + 1) - 1 by omega,
        show m 2 + 2 - 1 = m 2 + 1 by omega]

private lemma nf2_eq_zero_of_mem {R : Type*} [CommRing R] (t : R)
    {f : MvPolynomial (Fin 4) R} (hf : f ∈ familyIdeal₂ t) : nf2 t f = 0 := by
  have hgen : ∀ g ∈ ({X 0 * X 1, X 0 * X 2, X 1 * X 2,
      X 2 ^ 2 - C t * (X 2 * X 3)} : Set (MvPolynomial (Fin 4) R)),
      ∀ p : MvPolynomial (Fin 4) R, nf2 t (p * g) = 0 := by
    intro g hg p
    refine p.induction_on' ?_ ?_
    · intro m c
      have hmc : monomial m c = c • monomial m 1 := by simp [smul_monomial]
      rw [hmc, smul_mul_assoc, map_smul]
      rcases hg with rfl | rfl | rfl | rfl
      · rw [nf2Mon_mul_gen1, smul_zero]
      · rw [nf2Mon_mul_gen2, smul_zero]
      · rw [nf2Mon_mul_gen3, smul_zero]
      · rw [nf2Mon_mul_gen4, smul_zero]
    · intro p q hp hq
      rw [add_mul, map_add, hp, hq, add_zero]
  have hle : familyIdeal₂ t ≤
      { carrier := {f | ∀ p, nf2 t (p * f) = 0}
        add_mem' := fun ha hb p => by rw [mul_add, map_add, ha, hb, add_zero]
        zero_mem' := fun p => by simp
        smul_mem' := fun c _ hf p => by
          rw [smul_eq_mul, ← mul_assoc]
          exact hf (p * c) } := by
    rw [familyIdeal₂, Ideal.span_le]
    intro g hg
    exact hgen g hg
  simpa using hle hf 1

private lemma nf1_basisMon {R : Type*} [CommRing R] (t : R) (b : BasisIdx) :
    nf1 t (basisMon b) = Finsupp.single b 1 := by
  cases b with
  | w e =>
    have h : (X 3 : MvPolynomial (Fin 4) R) ^ e = monomial (Finsupp.single 3 e) 1 := by
      simp [X, monomial_pow]
    rw [basisMon, h, nf1_monomial, one_smul]
    simp [nf1Mon]
  | xw a e =>
    have h : (X 0 : MvPolynomial (Fin 4) R) ^ (a + 1) * X 3 ^ e =
        monomial (Finsupp.single 0 (a + 1) + Finsupp.single 3 e) 1 := by
      simp [X, monomial_pow, monomial_mul]
    rw [basisMon, h, nf1_monomial, one_smul]
    simp [nf1Mon]
  | yw b e =>
    have h : (X 1 : MvPolynomial (Fin 4) R) ^ (b + 1) * X 3 ^ e =
        monomial (Finsupp.single 1 (b + 1) + Finsupp.single 3 e) 1 := by
      simp [X, monomial_pow, monomial_mul]
    rw [basisMon, h, nf1_monomial, one_smul]
    simp [nf1Mon]
  | zw e =>
    have h : (X 2 : MvPolynomial (Fin 4) R) * X 3 ^ e =
        monomial (Finsupp.single 2 1 + Finsupp.single 3 e) 1 := by
      simp [X, monomial_pow, monomial_mul]
    rw [basisMon, h, nf1_monomial, one_smul]
    simp [nf1Mon]

private lemma nf2_basisMon {R : Type*} [CommRing R] (t : R) (b : BasisIdx) :
    nf2 t (basisMon b) = Finsupp.single b 1 := by
  cases b with
  | w e =>
    have h : (X 3 : MvPolynomial (Fin 4) R) ^ e = monomial (Finsupp.single 3 e) 1 := by
      simp [X, monomial_pow]
    rw [basisMon, h, nf2_monomial, one_smul]
    simp [nf2Mon]
  | xw a e =>
    have h : (X 0 : MvPolynomial (Fin 4) R) ^ (a + 1) * X 3 ^ e =
        monomial (Finsupp.single 0 (a + 1) + Finsupp.single 3 e) 1 := by
      simp [X, monomial_pow, monomial_mul]
    rw [basisMon, h, nf2_monomial, one_smul]
    simp [nf2Mon]
  | yw b e =>
    have h : (X 1 : MvPolynomial (Fin 4) R) ^ (b + 1) * X 3 ^ e =
        monomial (Finsupp.single 1 (b + 1) + Finsupp.single 3 e) 1 := by
      simp [X, monomial_pow, monomial_mul]
    rw [basisMon, h, nf2_monomial, one_smul]
    simp [nf2Mon]
  | zw e =>
    have h : (X 2 : MvPolynomial (Fin 4) R) * X 3 ^ e =
        monomial (Finsupp.single 2 1 + Finsupp.single 3 e) 1 := by
      simp [X, monomial_pow, monomial_mul]
    rw [basisMon, h, nf2_monomial, one_smul]
    simp [nf2Mon]

private lemma monomial_eq_prod {R : Type*} [CommRing R] (m : Fin 4 →₀ ℕ) :
    monomial m (1 : R) = X 0 ^ m 0 * X 1 ^ m 1 * X 2 ^ m 2 * X 3 ^ m 3 := by
  rw [monomial_eq, map_one, one_mul, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _
    (by simp)]
  simp [Fin.prod_univ_four, mul_assoc]

private lemma sub_emb_nf1_mem {R : Type*} [CommRing R] (t : R) (f : MvPolynomial (Fin 4) R) :
    f - emb (nf1 t f) ∈ familyIdeal₁ t := by
  set I := familyIdeal₁ t
  set mkQ : MvPolynomial (Fin 4) R →ₐ[R] MvPolynomial (Fin 4) R ⧸ I := Ideal.Quotient.mkₐ R I
  have hxy : (X 0 : MvPolynomial (Fin 4) R) * X 1 ∈ I := Ideal.subset_span (by simp)
  have hxz : (X 0 : MvPolynomial (Fin 4) R) * X 2 - C t * (X 0 * X 3) ∈ I :=
    Ideal.subset_span (by simp)
  have hyz : (X 1 : MvPolynomial (Fin 4) R) * X 2 ∈ I := Ideal.subset_span (by simp)
  have hzz : (X 2 : MvPolynomial (Fin 4) R) ^ 2 - C t * (X 2 * X 3) ∈ I :=
    Ideal.subset_span (by simp)
  have hq : ∀ p q : MvPolynomial (Fin 4) R, p - q ∈ I ↔ mkQ p = mkQ q := fun p q => by
    simp only [mkQ, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq]
  rw [hq]
  refine f.induction_on' ?_ ?_
  · intro m c
    have hmc : monomial m c = c • monomial m 1 := by simp [smul_monomial]
    rw [hmc, map_smul, map_smul, map_smul, map_smul]
    congr 1
    rw [nf1_monomial, one_smul, monomial_eq_prod]
    have hxy0 : mkQ (X 0) * mkQ (X 1) = 0 := by
      rw [← map_mul, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]; exact hxy
    have hyz0 : mkQ (X 1) * mkQ (X 2) = 0 := by
      rw [← map_mul, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]; exact hyz
    have hxz0 : mkQ (X 0) * mkQ (X 2) = mkQ (C t) * (mkQ (X 0) * mkQ (X 3)) := by
      rw [← map_mul, ← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub,
        Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact hxz
    have hzz0 : mkQ (X 2) ^ 2 = mkQ (C t) * (mkQ (X 2) * mkQ (X 3)) := by
      rw [← map_pow, ← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub,
        Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact hzz
    have hxz_pow : ∀ k : ℕ, mkQ (X 0) * mkQ (X 2) ^ k =
        mkQ (C t) ^ k * (mkQ (X 0) * mkQ (X 3) ^ k) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        calc
          mkQ (X 0) * mkQ (X 2) ^ (k + 1)
            = (mkQ (X 0) * mkQ (X 2)) * mkQ (X 2) ^ k := by ring
          _ = mkQ (C t) * mkQ (X 3) * (mkQ (X 0) * mkQ (X 2) ^ k) := by
              rw [hxz0]; ring
          _ = mkQ (C t) ^ (k + 1) * (mkQ (X 0) * mkQ (X 3) ^ (k + 1)) := by
              rw [ih]; ring
    have hz_pow : ∀ k : ℕ, mkQ (X 2) ^ (k + 1) =
        mkQ (C t) ^ k * (mkQ (X 2) * mkQ (X 3) ^ k) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        calc
          mkQ (X 2) ^ (k + 2)
            = mkQ (X 2) ^ 2 * mkQ (X 2) ^ k := by ring
          _ = mkQ (C t) * mkQ (X 3) * mkQ (X 2) ^ (k + 1) := by
              rw [hzz0]; ring
          _ = mkQ (C t) ^ (k + 1) * (mkQ (X 2) * mkQ (X 3) ^ (k + 1)) := by
              rw [ih]; ring
    simp only [nf1Mon]
    by_cases h1 : m 1 > 0
    · rw [if_pos h1]
      obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp h1)
      rw [Nat.succ_eq_add_one] at hb
      by_cases h02 : m 0 = 0 ∧ m 2 = 0
      · rw [if_pos h02, emb_single, one_smul, basisMon, h02.1, h02.2, hb]
        simp
      · rw [if_neg h02, LinearMap.map_zero, map_zero mkQ]
        have hne : m 0 ≠ 0 ∨ m 2 ≠ 0 := by tauto
        rcases hne with h0 | h2
        · obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero h0
          rw [Nat.succ_eq_add_one] at ha
          rw [ha, hb]
          simp only [map_mul, map_pow, pow_succ]
          calc
            _ = (mkQ (X 0) * mkQ (X 1)) *
                (mkQ (X 0) ^ a * mkQ (X 1) ^ b * mkQ (X 2) ^ m 2 * mkQ (X 3) ^ m 3) := by ring
            _ = 0 := by rw [hxy0, zero_mul]
        · obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero h2
          rw [Nat.succ_eq_add_one] at hc
          rw [hb, hc]
          simp only [map_mul, map_pow, pow_succ]
          calc
            _ = (mkQ (X 1) * mkQ (X 2)) *
                (mkQ (X 0) ^ m 0 * mkQ (X 1) ^ b * mkQ (X 2) ^ c * mkQ (X 3) ^ m 3) := by ring
            _ = 0 := by rw [hyz0, zero_mul]
    · rw [if_neg h1]
      have hm1 : m 1 = 0 := Nat.eq_zero_of_not_pos h1
      by_cases h0 : m 0 > 0
      · rw [if_pos h0, emb_single, basisMon]
        obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp h0)
        rw [Nat.succ_eq_add_one] at ha
        rw [hm1, ha, Nat.add_sub_cancel]
        simp only [map_mul, map_pow, pow_zero, mul_one, Algebra.smul_def]
        calc
          mkQ (X 0) ^ (a + 1) * mkQ (X 2) ^ m 2 * mkQ (X 3) ^ m 3
            = mkQ (X 0) ^ a * (mkQ (X 0) * mkQ (X 2) ^ m 2) * mkQ (X 3) ^ m 3 := by ring
          _ = mkQ (C t) ^ m 2 * (mkQ (X 0) ^ (a + 1) * mkQ (X 3) ^ (m 3 + m 2)) := by
              rw [hxz_pow]; ring
          _ = _ := by rw [MvPolynomial.C_eq_algebraMap]
      · rw [if_neg h0]
        have hm0 : m 0 = 0 := Nat.eq_zero_of_not_pos h0
        by_cases h2 : m 2 > 0
        · rw [if_pos h2, emb_single, basisMon]
          obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp h2)
          rw [Nat.succ_eq_add_one] at hc
          rw [hm0, hm1, hc, Nat.add_sub_cancel, show m 3 + (c + 1) - 1 = m 3 + c by omega]
          simp only [map_mul, map_pow, pow_zero, one_mul, Algebra.smul_def]
          calc
            mkQ (X 2) ^ (c + 1) * mkQ (X 3) ^ m 3
              = mkQ (C t) ^ c * (mkQ (X 2) * mkQ (X 3) ^ (m 3 + c)) := by
                rw [hz_pow]; ring
            _ = _ := by rw [MvPolynomial.C_eq_algebraMap]
        · rw [if_neg h2, emb_single, one_smul, basisMon]
          have hm2 : m 2 = 0 := Nat.eq_zero_of_not_pos h2
          rw [hm0, hm1, hm2]
          simp
  · intro p q hp hq
    rw [map_add, map_add, map_add, map_add, hp, hq]

private lemma sub_emb_nf2_mem {R : Type*} [CommRing R] (t : R) (f : MvPolynomial (Fin 4) R) :
    f - emb (nf2 t f) ∈ familyIdeal₂ t := by
  set I := familyIdeal₂ t
  set mkQ : MvPolynomial (Fin 4) R →ₐ[R] MvPolynomial (Fin 4) R ⧸ I := Ideal.Quotient.mkₐ R I
  have hxy : (X 0 : MvPolynomial (Fin 4) R) * X 1 ∈ I := Ideal.subset_span (by simp)
  have hxz : (X 0 : MvPolynomial (Fin 4) R) * X 2 ∈ I := Ideal.subset_span (by simp)
  have hyz : (X 1 : MvPolynomial (Fin 4) R) * X 2 ∈ I := Ideal.subset_span (by simp)
  have hzz : (X 2 : MvPolynomial (Fin 4) R) ^ 2 - C t * (X 2 * X 3) ∈ I :=
    Ideal.subset_span (by simp)
  have hq : ∀ p q : MvPolynomial (Fin 4) R, p - q ∈ I ↔ mkQ p = mkQ q := fun p q => by
    simp only [mkQ, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq]
  rw [hq]
  refine f.induction_on' ?_ ?_
  · intro m c
    have hmc : monomial m c = c • monomial m 1 := by simp [smul_monomial]
    rw [hmc, map_smul, map_smul, map_smul, map_smul]
    congr 1
    rw [nf2_monomial, one_smul, monomial_eq_prod]
    have hxy0 : mkQ (X 0) * mkQ (X 1) = 0 := by
      rw [← map_mul, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]; exact hxy
    have hxz0 : mkQ (X 0) * mkQ (X 2) = 0 := by
      rw [← map_mul, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]; exact hxz
    have hyz0 : mkQ (X 1) * mkQ (X 2) = 0 := by
      rw [← map_mul, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]; exact hyz
    have hzz0 : mkQ (X 2) ^ 2 = mkQ (C t) * (mkQ (X 2) * mkQ (X 3)) := by
      rw [← map_pow, ← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub,
        Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact hzz
    have hz_pow : ∀ k : ℕ, mkQ (X 2) ^ (k + 1) =
        mkQ (C t) ^ k * (mkQ (X 2) * mkQ (X 3) ^ k) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        calc
          mkQ (X 2) ^ (k + 2)
            = mkQ (X 2) ^ 2 * mkQ (X 2) ^ k := by ring
          _ = mkQ (C t) * mkQ (X 3) * mkQ (X 2) ^ (k + 1) := by
              rw [hzz0]; ring
          _ = mkQ (C t) ^ (k + 1) * (mkQ (X 2) * mkQ (X 3) ^ (k + 1)) := by
              rw [ih]; ring
    simp only [nf2Mon]
    by_cases h1 : m 1 > 0
    · rw [if_pos h1]
      obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp h1)
      rw [Nat.succ_eq_add_one] at hb
      by_cases h02 : m 0 = 0 ∧ m 2 = 0
      · rw [if_pos h02, emb_single, one_smul, basisMon, h02.1, h02.2, hb]
        simp
      · rw [if_neg h02, LinearMap.map_zero, map_zero mkQ]
        have hne : m 0 ≠ 0 ∨ m 2 ≠ 0 := by tauto
        rcases hne with h0 | h2
        · obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero h0
          rw [Nat.succ_eq_add_one] at ha
          rw [ha, hb]
          simp only [map_mul, map_pow, pow_succ]
          calc
            _ = (mkQ (X 0) * mkQ (X 1)) *
                (mkQ (X 0) ^ a * mkQ (X 1) ^ b * mkQ (X 2) ^ m 2 * mkQ (X 3) ^ m 3) := by ring
            _ = 0 := by rw [hxy0, zero_mul]
        · obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero h2
          rw [Nat.succ_eq_add_one] at hc
          rw [hb, hc]
          simp only [map_mul, map_pow, pow_succ]
          calc
            _ = (mkQ (X 1) * mkQ (X 2)) *
                (mkQ (X 0) ^ m 0 * mkQ (X 1) ^ b * mkQ (X 2) ^ c * mkQ (X 3) ^ m 3) := by ring
            _ = 0 := by rw [hyz0, zero_mul]
    · rw [if_neg h1]
      have hm1 : m 1 = 0 := Nat.eq_zero_of_not_pos h1
      by_cases h0 : m 0 > 0
      · rw [if_pos h0]
        obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp h0)
        rw [Nat.succ_eq_add_one] at ha
        by_cases h2 : m 2 = 0
        · rw [if_pos h2, emb_single, one_smul, basisMon, hm1, ha, h2, Nat.add_sub_cancel]
          simp
        · rw [if_neg h2, LinearMap.map_zero, map_zero mkQ]
          obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero h2
          rw [Nat.succ_eq_add_one] at hc
          rw [ha, hc]
          simp only [map_mul, map_pow, pow_succ]
          calc
            _ = (mkQ (X 0) * mkQ (X 2)) *
                (mkQ (X 0) ^ a * mkQ (X 1) ^ m 1 * mkQ (X 2) ^ c * mkQ (X 3) ^ m 3) := by ring
            _ = 0 := by rw [hxz0, zero_mul]
      · rw [if_neg h0]
        have hm0 : m 0 = 0 := Nat.eq_zero_of_not_pos h0
        by_cases h2 : m 2 > 0
        · rw [if_pos h2, emb_single, basisMon]
          obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp h2)
          rw [Nat.succ_eq_add_one] at hc
          rw [hm0, hm1, hc, Nat.add_sub_cancel, show m 3 + (c + 1) - 1 = m 3 + c by omega]
          simp only [map_mul, map_pow, pow_zero, one_mul, Algebra.smul_def]
          calc
            mkQ (X 2) ^ (c + 1) * mkQ (X 3) ^ m 3
              = mkQ (C t) ^ c * (mkQ (X 2) * mkQ (X 3) ^ (m 3 + c)) := by
                rw [hz_pow]; ring
            _ = _ := by rw [MvPolynomial.C_eq_algebraMap]
        · rw [if_neg h2, emb_single, one_smul, basisMon]
          have hm2 : m 2 = 0 := Nat.eq_zero_of_not_pos h2
          rw [hm0, hm1, hm2]
          simp
  · intro p q hp hq
    rw [map_add, map_add, map_add, map_add, hp, hq]

private noncomputable def equiv1 {R : Type*} [CommRing R] (t : R) :
    (MvPolynomial (Fin 4) R ⧸ familyIdeal₁ t) ≃ₗ[R] (BasisIdx →₀ R) :=
  LinearEquiv.ofLinearMap
    (Submodule.liftQ ((familyIdeal₁ t).restrictScalars R) (nf1 t) fun f hf => by
      simp [nf1_eq_zero_of_mem t hf])
    ((Ideal.Quotient.mkₐ R (familyIdeal₁ t)).toLinearMap.comp emb)
    (by
      apply Finsupp.lhom_ext'
      intro b
      apply LinearMap.ext_ring
      change nf1 t (emb (Finsupp.single b 1)) = Finsupp.single b 1
      rw [emb_single, one_smul]
      exact nf1_basisMon t b)
    (by
      apply LinearMap.ext
      intro q
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
      change Ideal.Quotient.mk (familyIdeal₁ t) (emb (nf1 t f)) =
        Ideal.Quotient.mk (familyIdeal₁ t) f
      symm
      rw [Ideal.Quotient.eq]
      exact sub_emb_nf1_mem t f)

private noncomputable def equiv2 {R : Type*} [CommRing R] (t : R) :
    (MvPolynomial (Fin 4) R ⧸ familyIdeal₂ t) ≃ₗ[R] (BasisIdx →₀ R) :=
  LinearEquiv.ofLinearMap
    (Submodule.liftQ ((familyIdeal₂ t).restrictScalars R) (nf2 t) fun f hf => by
      simp [nf2_eq_zero_of_mem t hf])
    ((Ideal.Quotient.mkₐ R (familyIdeal₂ t)).toLinearMap.comp emb)
    (by
      apply Finsupp.lhom_ext'
      intro b
      apply LinearMap.ext_ring
      change nf2 t (emb (Finsupp.single b 1)) = Finsupp.single b 1
      rw [emb_single, one_smul]
      exact nf2_basisMon t b)
    (by
      apply LinearMap.ext
      intro q
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
      change Ideal.Quotient.mk (familyIdeal₂ t) (emb (nf2 t f)) =
        Ideal.Quotient.mk (familyIdeal₂ t) f
      symm
      rw [Ideal.Quotient.eq]
      exact sub_emb_nf2_mem t f)

private lemma nf1Mon_support_deg {R : Type*} [CommRing R] (t : R) (m : Fin 4 →₀ ℕ) (d : ℕ)
    (hm : m.sum (fun _ k => k) = d) (b : BasisIdx) (hb : b ∈ (nf1Mon t m).support) :
    basisDeg b = d := by
  have hsum : m 0 + m 1 + m 2 + m 3 = d := by
    rw [← hm, Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (by simp)]
    simp [Fin.sum_univ_four, add_assoc]
  simp only [nf1Mon] at hb
  split_ifs at hb with h1 h02 h0 h2
  · rw [Finsupp.mem_support_iff] at hb
    by_cases heq : b = .yw (m 1 - 1) (m 3)
    · subst heq; simp [basisDeg]; omega
    · simp [Finsupp.single_eq_of_ne heq] at hb
  · simp at hb
  · rw [Finsupp.mem_support_iff] at hb
    by_cases heq : b = .xw (m 0 - 1) (m 3 + m 2)
    · subst heq; simp [basisDeg]; omega
    · simp [Finsupp.single_eq_of_ne heq] at hb
  · rw [Finsupp.mem_support_iff] at hb
    by_cases heq : b = .zw (m 3 + m 2 - 1)
    · subst heq; simp [basisDeg]; omega
    · simp [Finsupp.single_eq_of_ne heq] at hb
  · rw [Finsupp.mem_support_iff] at hb
    by_cases heq : b = .w (m 3)
    · subst heq; simp [basisDeg]; omega
    · simp [Finsupp.single_eq_of_ne heq] at hb

private lemma nf2Mon_support_deg {R : Type*} [CommRing R] (t : R) (m : Fin 4 →₀ ℕ) (d : ℕ)
    (hm : m.sum (fun _ k => k) = d) (b : BasisIdx) (hb : b ∈ (nf2Mon t m).support) :
    basisDeg b = d := by
  have hsum : m 0 + m 1 + m 2 + m 3 = d := by
    rw [← hm, Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (by simp)]
    simp [Fin.sum_univ_four, add_assoc]
  simp only [nf2Mon] at hb
  split_ifs at hb with h1 h02 h0 h0z h2
  · rw [Finsupp.mem_support_iff] at hb
    by_cases heq : b = .yw (m 1 - 1) (m 3)
    · subst heq; simp [basisDeg]; omega
    · simp [Finsupp.single_eq_of_ne heq] at hb
  · simp at hb
  · rw [Finsupp.mem_support_iff] at hb
    by_cases heq : b = .xw (m 0 - 1) (m 3)
    · subst heq; simp [basisDeg]; omega
    · simp [Finsupp.single_eq_of_ne heq] at hb
  · simp at hb
  · rw [Finsupp.mem_support_iff] at hb
    by_cases heq : b = .zw (m 3 + m 2 - 1)
    · subst heq; simp [basisDeg]; omega
    · simp [Finsupp.single_eq_of_ne heq] at hb
  · rw [Finsupp.mem_support_iff] at hb
    by_cases heq : b = .w (m 3)
    · subst heq; simp [basisDeg]; omega
    · simp [Finsupp.single_eq_of_ne heq] at hb

private def sliceEquiv (d : ℕ) (hd : 1 ≤ d) :
    Fin (2 * d + 2) ≃ {b : BasisIdx // basisDeg b = d} where
  toFun i :=
    if h0 : i.1 = 0 then ⟨.w d, rfl⟩
    else if h1 : i.1 ≤ d then ⟨.xw (i.1 - 1) (d - i.1), by simp [basisDeg]; omega⟩
    else if h2 : i.1 ≤ 2 * d then ⟨.yw (i.1 - d - 1) (2 * d - i.1), by simp [basisDeg]; omega⟩
    else ⟨.zw (d - 1), by simp [basisDeg]; omega⟩
  invFun b :=
    match b with
    | ⟨.w e, he⟩ => ⟨0, by omega⟩
    | ⟨.xw a e, he⟩ => ⟨a + 1, by simp [basisDeg] at he; omega⟩
    | ⟨.yw b e, he⟩ => ⟨d + b + 1, by simp [basisDeg] at he; omega⟩
    | ⟨.zw e, he⟩ => ⟨2 * d + 1, by omega⟩
  left_inv i := by
    ext
    dsimp only
    split_ifs with h0 h1 h2 <;> simp <;> omega
  right_inv b := by
    rcases b with ⟨b, hb⟩
    cases b with
    | w e =>
      simp only [basisDeg] at hb
      subst hb; simp
    | xw a e =>
      simp only [basisDeg] at hb
      have h2 : a + 1 ≤ d := by omega
      apply Subtype.ext
      simp only [h2, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.add_sub_cancel]
      congr 1
      omega
    | yw b e =>
      simp only [basisDeg] at hb
      have h2 : ¬ d + b + 1 ≤ d := by omega
      have h3 : d + b + 1 ≤ 2 * d := by omega
      apply Subtype.ext
      simp only [h2, h3, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
      congr 1 <;> omega
    | zw e =>
      simp only [basisDeg] at hb
      have h2 : ¬ 2 * d + 1 ≤ d := by omega
      have h3 : ¬ 2 * d + 1 ≤ 2 * d := by omega
      apply Subtype.ext
      simp only [h2, h3, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
      congr 1
      omega

private noncomputable def homSliceEquiv1 {R : Type*} [CommRing R] (t : R) (d : ℕ) (hd : 1 ≤ d) :
    homSlice (familyIdeal₁ t) d ≃ₗ[R] (Fin (2 * d + 2) → R) := by
  let S : Set BasisIdx := {b | basisDeg b = d}
  have hmap : Submodule.map (equiv1 t).toLinearMap (homSlice (familyIdeal₁ t) d) =
      Finsupp.supported R R S := by
    apply le_antisymm
    · rintro g ⟨y, ⟨f, hf, rfl⟩, rfl⟩
      rw [Finsupp.mem_supported]
      intro b hb
      change b ∈ (f.support.sum fun m => f.coeff m • nf1Mon t m).support at hb
      have hmem := Finsupp.support_finsetSum hb
      rw [Finset.mem_biUnion] at hmem
      rcases hmem with ⟨m, hm_supp, hb_m⟩
      have hm_deg : m.sum (fun _ k => k) = d := by
        simpa [Finsupp.weight_apply, smul_eq_mul, mul_one] using
          hf (MvPolynomial.mem_support_iff.mp hm_supp)
      have hb_m' : b ∈ (nf1Mon t m).support := Finsupp.support_smul hb_m
      exact nf1Mon_support_deg t m d hm_deg b hb_m'
    · intro g hg
      rw [Finsupp.mem_supported] at hg
      refine ⟨(equiv1 t).symm g, ?_, (equiv1 t).apply_symm_apply g⟩
      refine ⟨emb g, ?_, rfl⟩
      change (emb g).IsHomogeneous d
      rw [emb, Finsupp.lsum_apply]
      refine Submodule.sum_mem (homogeneousSubmodule (Fin 4) R d) fun b hb => ?_
      have hbd : basisDeg b = d := hg hb
      simpa [hbd] using (homogeneousSubmodule (Fin 4) R d).smul_mem (g b)
        (hbd ▸ basisMon_isHomogeneous (R := R) b)
  let e1 : homSlice (familyIdeal₁ t) d ≃ₗ[R] Finsupp.supported R R S :=
    (equiv1 t).submoduleMap (homSlice (familyIdeal₁ t) d) ≪≫ₗ LinearEquiv.ofEq _ _ hmap
  let e2 : Finsupp.supported R R S ≃ₗ[R] (S →₀ R) := Finsupp.supportedEquivFinsupp S
  let e3 : (S →₀ R) ≃ₗ[R] (Fin (2 * d + 2) →₀ R) :=
    Finsupp.domLCongr (sliceEquiv d hd).symm
  let e4 : (Fin (2 * d + 2) →₀ R) ≃ₗ[R] (Fin (2 * d + 2) → R) :=
    Finsupp.linearEquivFunOnFinite R R (Fin (2 * d + 2))
  exact e1 ≪≫ₗ e2 ≪≫ₗ e3 ≪≫ₗ e4

private noncomputable def homSliceEquiv2 {R : Type*} [CommRing R] (t : R) (d : ℕ) (hd : 1 ≤ d) :
    homSlice (familyIdeal₂ t) d ≃ₗ[R] (Fin (2 * d + 2) → R) := by
  let S : Set BasisIdx := {b | basisDeg b = d}
  have hmap : Submodule.map (equiv2 t).toLinearMap (homSlice (familyIdeal₂ t) d) =
      Finsupp.supported R R S := by
    apply le_antisymm
    · rintro g ⟨y, ⟨f, hf, rfl⟩, rfl⟩
      rw [Finsupp.mem_supported]
      intro b hb
      change b ∈ (f.support.sum fun m => f.coeff m • nf2Mon t m).support at hb
      have hmem := Finsupp.support_finsetSum hb
      rw [Finset.mem_biUnion] at hmem
      rcases hmem with ⟨m, hm_supp, hb_m⟩
      have hm_deg : m.sum (fun _ k => k) = d := by
        simpa [Finsupp.weight_apply, smul_eq_mul, mul_one] using
          hf (MvPolynomial.mem_support_iff.mp hm_supp)
      have hb_m' : b ∈ (nf2Mon t m).support := Finsupp.support_smul hb_m
      exact nf2Mon_support_deg t m d hm_deg b hb_m'
    · intro g hg
      rw [Finsupp.mem_supported] at hg
      refine ⟨(equiv2 t).symm g, ?_, (equiv2 t).apply_symm_apply g⟩
      refine ⟨emb g, ?_, rfl⟩
      change (emb g).IsHomogeneous d
      rw [emb, Finsupp.lsum_apply]
      refine Submodule.sum_mem (homogeneousSubmodule (Fin 4) R d) fun b hb => ?_
      have hbd : basisDeg b = d := hg hb
      simpa [hbd] using (homogeneousSubmodule (Fin 4) R d).smul_mem (g b)
        (hbd ▸ basisMon_isHomogeneous (R := R) b)
  let e1 : homSlice (familyIdeal₂ t) d ≃ₗ[R] Finsupp.supported R R S :=
    (equiv2 t).submoduleMap (homSlice (familyIdeal₂ t) d) ≪≫ₗ LinearEquiv.ofEq _ _ hmap
  let e2 : Finsupp.supported R R S ≃ₗ[R] (S →₀ R) := Finsupp.supportedEquivFinsupp S
  let e3 : (S →₀ R) ≃ₗ[R] (Fin (2 * d + 2) →₀ R) :=
    Finsupp.domLCongr (sliceEquiv d hd).symm
  let e4 : (Fin (2 * d + 2) →₀ R) ≃ₗ[R] (Fin (2 * d + 2) → R) :=
    Finsupp.linearEquivFunOnFinite R R (Fin (2 * d + 2))
  exact e1 ≪≫ₗ e2 ≪≫ₗ e3 ≪≫ₗ e4

/-! ### Prime decompositions and Krull dimensions of the `t = 1` fibers -/

private noncomputable def evXZ (k : Type 0) [Field k] :
    MvPolynomial (Fin 4) k →+* MvPolynomial (Fin 2) k :=
  eval₂Hom C ![0, X 0, 0, X 1]

private noncomputable def evYZW (k : Type 0) [Field k] :
    MvPolynomial (Fin 4) k →+* MvPolynomial (Fin 2) k :=
  eval₂Hom C ![X 0, 0, X 1, X 1]

private noncomputable def evYZ (k : Type 0) [Field k] :
    MvPolynomial (Fin 4) k →+* MvPolynomial (Fin 2) k :=
  eval₂Hom C ![X 0, 0, 0, X 1]

private noncomputable def evXYZW (k : Type 0) [Field k] :
    MvPolynomial (Fin 4) k →+* Polynomial k :=
  eval₂Hom Polynomial.C ![0, 0, Polynomial.X, Polynomial.X]

private lemma evXZ_surj (k : Type 0) [Field k] : Function.Surjective (evXZ k) := by
  let sec : MvPolynomial (Fin 2) k →+* MvPolynomial (Fin 4) k := eval₂Hom C ![X 1, X 3]
  intro g
  refine ⟨sec g, ?_⟩
  have hcomp : (evXZ k).comp sec = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [evXZ, sec]
    · intro i; fin_cases i <;> simp [evXZ, sec]
  exact RingHom.congr_fun hcomp g

private lemma evYZW_surj (k : Type 0) [Field k] : Function.Surjective (evYZW k) := by
  let sec : MvPolynomial (Fin 2) k →+* MvPolynomial (Fin 4) k := eval₂Hom C ![X 0, X 3]
  intro g
  refine ⟨sec g, ?_⟩
  have hcomp : (evYZW k).comp sec = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [evYZW, sec]
    · intro i; fin_cases i <;> simp [evYZW, sec]
  exact RingHom.congr_fun hcomp g

private lemma evXYZW_surj (k : Type 0) [Field k] : Function.Surjective (evXYZW k) := by
  let sec : Polynomial k →+* MvPolynomial (Fin 4) k := Polynomial.eval₂RingHom C (X 3)
  intro g
  refine ⟨sec g, ?_⟩
  have hcomp : (evXYZW k).comp sec = RingHom.id _ := by
    apply Polynomial.ringHom_ext'
    · ext c; simp [evXYZW, sec]
    · simp [evXYZW, sec]
  exact RingHom.congr_fun hcomp g

private lemma krullDim_ker_evXZ (k : Type 0) [Field k] :
    ringKrullDim (MvPolynomial (Fin 4) k ⧸ RingHom.ker (evXZ k)) = 2 := by
  rw [ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective (evXZ_surj k)),
    MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  simp

private lemma krullDim_ker_evYZW (k : Type 0) [Field k] :
    ringKrullDim (MvPolynomial (Fin 4) k ⧸ RingHom.ker (evYZW k)) = 2 := by
  rw [ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective (evYZW_surj k)),
    MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  simp

private lemma krullDim_ker_evXYZW (k : Type 0) [Field k] :
    ringKrullDim (MvPolynomial (Fin 4) k ⧸ RingHom.ker (evXYZW k)) = 1 := by
  rw [ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective (evXYZW_surj k)),
    Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  simp

private lemma X_pow_eq_monomial' {R : Type*} [CommRing R] {σ : Type*} (i : σ) (n : ℕ) :
    (X i : MvPolynomial σ R) ^ n = monomial (Finsupp.single i n) 1 := by
  simp [X, monomial_pow]

private lemma evXZ_emb_eq_zero (k : Type 0) [Field k] (g : BasisIdx →₀ k)
    (hg : evXZ k (emb g) = 0) :
    (∀ e, g (.w e) = 0) ∧ (∀ b e, g (.yw b e) = 0) := by
  have heval : evXZ k (emb g) =
      ∑ idx ∈ g.support, g idx • evXZ k (basisMon idx) := by
    rw [emb, Finsupp.lsum_apply, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun idx _ => ?_
    simp [evXZ, Algebra.smul_def]
  rw [heval] at hg
  constructor
  · intro e
    have hcoeff := congrArg (MvPolynomial.coeff (Finsupp.single 1 e)) hg
    rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum] at hcoeff
    have hterm : ∀ idx ∈ g.support,
        MvPolynomial.coeff (Finsupp.single 1 e) (g idx • evXZ k (basisMon idx)) =
          if idx = .w e then g (.w e) else 0 := by
      intro idx _
      cases idx with
      | w e' =>
        have h : evXZ k (basisMon (R := k) (.w e')) = monomial (Finsupp.single 1 e') 1 := by
          simp only [basisMon, map_pow, evXZ, eval₂Hom_X', Matrix.cons_val]
          exact X_pow_eq_monomial' 1 e'
        rw [h, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial]
        by_cases heq : e' = e
        · subst heq; simp
        · have hne : Finsupp.single (1 : Fin 2) e' ≠ Finsupp.single 1 e := fun h1 =>
            heq (by simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 1) h1)
          rw [if_neg hne, smul_zero, if_neg (fun h2 => heq (BasisIdx.w.inj h2))]
      | xw a e' =>
        have h : evXZ k (basisMon (R := k) (.xw a e')) = 0 := by
          simp [evXZ, basisMon]
        simp [h]
      | yw b e' =>
        have h : evXZ k (basisMon (R := k) (.yw b e')) =
            monomial (Finsupp.single 0 (b + 1) + Finsupp.single 1 e') 1 := by
          simp only [basisMon, map_mul, map_pow, evXZ, eval₂Hom_X', Matrix.cons_val]
          rw [X_pow_eq_monomial', X_pow_eq_monomial', monomial_mul, one_mul]
        rw [h, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial]
        have hne : Finsupp.single (0 : Fin 2) (b + 1) + Finsupp.single 1 e' ≠
            Finsupp.single 1 e := fun heq => by
          have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
          simp at h0
        rw [if_neg hne, smul_zero, if_neg (by simp)]
      | zw e' =>
        have h : evXZ k (basisMon (R := k) (.zw e')) = 0 := by
          simp [evXZ, basisMon]
        simp [h]
    rw [Finset.sum_congr rfl hterm] at hcoeff
    by_cases hmem : BasisIdx.w e ∈ g.support
    · simpa [hmem] using hcoeff
    · exact Finsupp.notMem_support_iff.mp hmem
  · intro b e
    have hcoeff := congrArg (MvPolynomial.coeff (Finsupp.single 0 (b + 1) + Finsupp.single 1 e)) hg
    rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum] at hcoeff
    have hterm : ∀ idx ∈ g.support,
        MvPolynomial.coeff (Finsupp.single 0 (b + 1) + Finsupp.single 1 e)
          (g idx • evXZ k (basisMon idx)) =
          if idx = .yw b e then g (.yw b e) else 0 := by
      intro idx _
      cases idx with
      | w e' =>
        have h : evXZ k (basisMon (R := k) (.w e')) = monomial (Finsupp.single 1 e') 1 := by
          simp only [basisMon, map_pow, evXZ, eval₂Hom_X', Matrix.cons_val]
          exact X_pow_eq_monomial' 1 e'
        rw [h, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial]
        have hne : Finsupp.single (1 : Fin 2) e' ≠
            Finsupp.single 0 (b + 1) + Finsupp.single 1 e := fun heq => by
          have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
          simp at h0
        rw [if_neg hne, smul_zero, if_neg (by simp)]
      | xw a e' =>
        have h : evXZ k (basisMon (R := k) (.xw a e')) = 0 := by simp [evXZ, basisMon]
        simp [h]
      | yw b' e' =>
        have h : evXZ k (basisMon (R := k) (.yw b' e')) =
            monomial (Finsupp.single 0 (b' + 1) + Finsupp.single 1 e') 1 := by
          simp only [basisMon, map_mul, map_pow, evXZ, eval₂Hom_X', Matrix.cons_val]
          rw [X_pow_eq_monomial', X_pow_eq_monomial', monomial_mul, one_mul]
        rw [h, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial]
        by_cases heq : b' = b ∧ e' = e
        · rcases heq with ⟨rfl, rfl⟩; simp
        · have hne : Finsupp.single (0 : Fin 2) (b' + 1) + Finsupp.single 1 e' ≠
              Finsupp.single 0 (b + 1) + Finsupp.single 1 e := fun h1 => by
            have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h1
            have h1' := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h1
            simp at h0 h1'
            exact heq ⟨h0, h1'⟩
          rw [if_neg hne, smul_zero, if_neg (fun h2 => heq (BasisIdx.yw.inj h2))]
      | zw e' =>
        have h : evXZ k (basisMon (R := k) (.zw e')) = 0 := by simp [evXZ, basisMon]
        simp [h]
    rw [Finset.sum_congr rfl hterm] at hcoeff
    by_cases hmem : BasisIdx.yw b e ∈ g.support
    · simpa [hmem] using hcoeff
    · exact Finsupp.notMem_support_iff.mp hmem

private lemma evYZW_emb_eq_zero (k : Type 0) [Field k] (g : BasisIdx →₀ k)
    (hw : ∀ e, g (.w e) = 0) (hyw : ∀ b e, g (.yw b e) = 0)
    (hg : evYZW k (emb g) = 0) :
    (∀ a e, g (.xw a e) = 0) ∧ (∀ e, g (.zw e) = 0) := by
  have heval : evYZW k (emb g) =
      ∑ idx ∈ g.support, g idx • evYZW k (basisMon idx) := by
    rw [emb, Finsupp.lsum_apply, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun idx _ => ?_
    simp [evYZW, Algebra.smul_def]
  rw [heval] at hg
  constructor
  · intro a e
    have hcoeff := congrArg (MvPolynomial.coeff (Finsupp.single 0 (a + 1) + Finsupp.single 1 e)) hg
    rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum] at hcoeff
    have hterm : ∀ idx ∈ g.support,
        MvPolynomial.coeff (Finsupp.single 0 (a + 1) + Finsupp.single 1 e)
          (g idx • evYZW k (basisMon idx)) =
          if idx = .xw a e then g (.xw a e) else 0 := by
      intro idx _
      cases idx with
      | w e' => simp [hw e']
      | yw b' e' => simp [hyw b' e']
      | xw a' e' =>
        have h : evYZW k (basisMon (R := k) (.xw a' e')) =
            monomial (Finsupp.single 0 (a' + 1) + Finsupp.single 1 e') 1 := by
          simp only [basisMon, map_mul, map_pow, evYZW, eval₂Hom_X', Matrix.cons_val]
          rw [X_pow_eq_monomial', X_pow_eq_monomial', monomial_mul, one_mul]
        rw [h, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial]
        by_cases heq : a' = a ∧ e' = e
        · rcases heq with ⟨rfl, rfl⟩; simp
        · have hne : Finsupp.single (0 : Fin 2) (a' + 1) + Finsupp.single 1 e' ≠
              Finsupp.single 0 (a + 1) + Finsupp.single 1 e := fun h1 => by
            have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h1
            have h1' := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h1
            simp at h0 h1'
            exact heq ⟨h0, h1'⟩
          rw [if_neg hne, smul_zero, if_neg (fun h2 => heq (BasisIdx.xw.inj h2))]
      | zw e' =>
        have h : evYZW k (basisMon (R := k) (.zw e')) =
            monomial (Finsupp.single 1 (e' + 1)) 1 := by
          simp only [basisMon, map_mul, map_pow, evYZW, eval₂Hom_X', Matrix.cons_val]
          rw [← pow_succ', X_pow_eq_monomial']
        rw [h, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial]
        have hne : Finsupp.single (1 : Fin 2) (e' + 1) ≠
            Finsupp.single 0 (a + 1) + Finsupp.single 1 e := fun heq => by
          have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
          simp at h0
        rw [if_neg hne, smul_zero, if_neg (by simp)]
    rw [Finset.sum_congr rfl hterm] at hcoeff
    by_cases hmem : BasisIdx.xw a e ∈ g.support
    · simpa [hmem] using hcoeff
    · exact Finsupp.notMem_support_iff.mp hmem
  · intro e
    have hcoeff := congrArg (MvPolynomial.coeff (Finsupp.single 1 (e + 1))) hg
    rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum] at hcoeff
    have hterm : ∀ idx ∈ g.support,
        MvPolynomial.coeff (Finsupp.single 1 (e + 1)) (g idx • evYZW k (basisMon idx)) =
          if idx = .zw e then g (.zw e) else 0 := by
      intro idx _
      cases idx with
      | w e' => simp [hw e']
      | yw b' e' => simp [hyw b' e']
      | xw a' e' =>
        have h : evYZW k (basisMon (R := k) (.xw a' e')) =
            monomial (Finsupp.single 0 (a' + 1) + Finsupp.single 1 e') 1 := by
          simp only [basisMon, map_mul, map_pow, evYZW, eval₂Hom_X', Matrix.cons_val]
          rw [X_pow_eq_monomial', X_pow_eq_monomial', monomial_mul, one_mul]
        rw [h, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial]
        have hne : Finsupp.single (0 : Fin 2) (a' + 1) + Finsupp.single 1 e' ≠
            Finsupp.single 1 (e + 1) := fun heq => by
          have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
          simp at h0
        rw [if_neg hne, smul_zero, if_neg (by simp)]
      | zw e' =>
        have h : evYZW k (basisMon (R := k) (.zw e')) =
            monomial (Finsupp.single 1 (e' + 1)) 1 := by
          simp only [basisMon, map_mul, map_pow, evYZW, eval₂Hom_X', Matrix.cons_val]
          rw [← pow_succ', X_pow_eq_monomial']
        rw [h, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial]
        by_cases heq : e' = e
        · subst heq; simp
        · have hne : Finsupp.single (1 : Fin 2) (e' + 1) ≠ Finsupp.single 1 (e + 1) := fun h1 =>
            heq (by simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 1) h1)
          rw [if_neg hne, smul_zero, if_neg (fun h2 => heq (BasisIdx.zw.inj h2))]
    rw [Finset.sum_congr rfl hterm] at hcoeff
    by_cases hmem : BasisIdx.zw e ∈ g.support
    · simpa [hmem] using hcoeff
    · exact Finsupp.notMem_support_iff.mp hmem

private lemma evYZ_emb_eq_zero (k : Type 0) [Field k] (g : BasisIdx →₀ k)
    (hw : ∀ e, g (.w e) = 0) (hyw : ∀ b e, g (.yw b e) = 0)
    (hg : evYZ k (emb g) = 0) :
    ∀ a e, g (.xw a e) = 0 := by
  have heval : evYZ k (emb g) =
      ∑ idx ∈ g.support, g idx • evYZ k (basisMon idx) := by
    rw [emb, Finsupp.lsum_apply, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun idx _ => ?_
    simp [evYZ, Algebra.smul_def]
  rw [heval] at hg
  intro a e
  have hcoeff := congrArg (MvPolynomial.coeff (Finsupp.single 0 (a + 1) + Finsupp.single 1 e)) hg
  rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum] at hcoeff
  have hterm : ∀ idx ∈ g.support,
      MvPolynomial.coeff (Finsupp.single 0 (a + 1) + Finsupp.single 1 e)
        (g idx • evYZ k (basisMon idx)) =
        if idx = .xw a e then g (.xw a e) else 0 := by
    intro idx _
    cases idx with
    | w e' => simp [hw e']
    | yw b' e' => simp [hyw b' e']
    | zw e' =>
      have h : evYZ k (basisMon (R := k) (.zw e')) = 0 := by simp [evYZ, basisMon]
      simp [h]
    | xw a' e' =>
      have h : evYZ k (basisMon (R := k) (.xw a' e')) =
          monomial (Finsupp.single 0 (a' + 1) + Finsupp.single 1 e') 1 := by
        simp only [basisMon, map_mul, map_pow, evYZ, eval₂Hom_X', Matrix.cons_val]
        rw [X_pow_eq_monomial', X_pow_eq_monomial', monomial_mul, one_mul]
      rw [h, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial]
      by_cases heq : a' = a ∧ e' = e
      · rcases heq with ⟨rfl, rfl⟩; simp
      · have hne : Finsupp.single (0 : Fin 2) (a' + 1) + Finsupp.single 1 e' ≠
            Finsupp.single 0 (a + 1) + Finsupp.single 1 e := fun h1 => by
          have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h1
          have h1' := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h1
          simp at h0 h1'
          exact heq ⟨h0, h1'⟩
        rw [if_neg hne, smul_zero, if_neg (fun h2 => heq (BasisIdx.xw.inj h2))]
  rw [Finset.sum_congr rfl hterm] at hcoeff
  by_cases hmem : BasisIdx.xw a e ∈ g.support
  · simpa [hmem] using hcoeff
  · exact Finsupp.notMem_support_iff.mp hmem

private lemma evXYZW_emb_eq_zero (k : Type 0) [Field k] (g : BasisIdx →₀ k)
    (hw : ∀ e, g (.w e) = 0) (hyw : ∀ b e, g (.yw b e) = 0) (hxw : ∀ a e, g (.xw a e) = 0)
    (hg : evXYZW k (emb g) = 0) :
    ∀ e, g (.zw e) = 0 := by
  have heval : evXYZW k (emb g) =
      ∑ idx ∈ g.support, g idx • evXYZW k (basisMon idx) := by
    rw [emb, Finsupp.lsum_apply, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun idx _ => ?_
    simp [evXYZW, Polynomial.smul_eq_C_mul]
  rw [heval] at hg
  intro e
  have hcoeff := congrArg (fun p : Polynomial k => p.coeff (e + 1)) hg
  rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hcoeff
  have hterm : ∀ idx ∈ g.support,
      (g idx • evXYZW k (basisMon idx)).coeff (e + 1) =
        if idx = .zw e then g (.zw e) else 0 := by
    intro idx _
    cases idx with
    | w e' => simp [hw e']
    | yw b' e' => simp [hyw b' e']
    | xw a' e' => simp [hxw a' e']
    | zw e' =>
      have h : evXYZW k (basisMon (R := k) (.zw e')) = Polynomial.X ^ (e' + 1) := by
        simp [evXYZW, basisMon, pow_succ']
      rw [h, Polynomial.coeff_smul, Polynomial.coeff_X_pow]
      by_cases heq : e' = e
      · subst heq; simp
      · have hne : e + 1 ≠ e' + 1 := fun h1 => heq (Nat.succ.inj h1).symm
        rw [if_neg hne, smul_zero, if_neg (fun h2 => heq (BasisIdx.zw.inj h2))]
  rw [Finset.sum_congr rfl hterm] at hcoeff
  by_cases hmem : BasisIdx.zw e ∈ g.support
  · simpa [hmem] using hcoeff
  · exact Finsupp.notMem_support_iff.mp hmem

private lemma familyIdeal1_one_eq (k : Type 0) [Field k] :
    familyIdeal₁ (1 : k) = RingHom.ker (evXZ k) ⊓ RingHom.ker (evYZW k) := by
  have hle : familyIdeal₁ (1 : k) ≤ RingHom.ker (evXZ k) ⊓ RingHom.ker (evYZW k) := by
    rw [familyIdeal₁, Ideal.span_le]
    rintro g (rfl | rfl | rfl | rfl) <;> (simp [RingHom.mem_ker, evXZ, evYZW]; try ring)
  apply le_antisymm hle
  intro f ⟨hf1, hf2⟩
  have hsub := sub_emb_nf1_mem (1 : k) f
  have hsub1 : evXZ k (f - emb (nf1 1 f)) = 0 := (hle hsub).1
  have hsub2 : evYZW k (f - emb (nf1 1 f)) = 0 := (hle hsub).2
  rw [map_sub, RingHom.mem_ker.mp hf1, zero_sub, neg_eq_zero] at hsub1
  rw [map_sub, RingHom.mem_ker.mp hf2, zero_sub, neg_eq_zero] at hsub2
  have ⟨hw, hyw⟩ := evXZ_emb_eq_zero k (nf1 1 f) hsub1
  have ⟨hxw, hzw⟩ := evYZW_emb_eq_zero k (nf1 1 f) hw hyw hsub2
  have hzero : nf1 1 f = 0 := by
    ext idx
    cases idx with
    | w e => exact hw e
    | xw a e => exact hxw a e
    | yw b e => exact hyw b e
    | zw e => exact hzw e
  rw [hzero, map_zero, sub_zero] at hsub
  exact hsub

private lemma familyIdeal2_one_eq (k : Type 0) [Field k] :
    familyIdeal₂ (1 : k) = RingHom.ker (evXZ k) ⊓ RingHom.ker (evYZ k) ⊓ RingHom.ker (evXYZW k) := by
  have hle : familyIdeal₂ (1 : k) ≤
      RingHom.ker (evXZ k) ⊓ RingHom.ker (evYZ k) ⊓ RingHom.ker (evXYZW k) := by
    rw [familyIdeal₂, Ideal.span_le]
    rintro g (rfl | rfl | rfl | rfl) <;> (simp [RingHom.mem_ker, evXZ, evYZ, evXYZW]; try ring)
  apply le_antisymm hle
  intro f ⟨⟨hf1, hf2⟩, hf3⟩
  have hsub := sub_emb_nf2_mem (1 : k) f
  have hsub1 : evXZ k (f - emb (nf2 1 f)) = 0 := (hle hsub).1.1
  have hsub2 : evYZ k (f - emb (nf2 1 f)) = 0 := (hle hsub).1.2
  have hsub3 : evXYZW k (f - emb (nf2 1 f)) = 0 := (hle hsub).2
  rw [map_sub, RingHom.mem_ker.mp hf1, zero_sub, neg_eq_zero] at hsub1
  rw [map_sub, RingHom.mem_ker.mp hf2, zero_sub, neg_eq_zero] at hsub2
  rw [map_sub, RingHom.mem_ker.mp hf3, zero_sub, neg_eq_zero] at hsub3
  have ⟨hw, hyw⟩ := evXZ_emb_eq_zero k (nf2 1 f) hsub1
  have hxw := evYZ_emb_eq_zero k (nf2 1 f) hw hyw hsub2
  have hzw := evXYZW_emb_eq_zero k (nf2 1 f) hw hyw hxw hsub3
  have hzero : nf2 1 f = 0 := by
    ext idx
    cases idx with
    | w e => exact hw e
    | xw a e => exact hxw a e
    | yw b e => exact hyw b e
    | zw e => exact hzw e
  rw [hzero, map_zero, sub_zero] at hsub
  exact hsub

private theorem hilbert_scheme_families (k : Type 0) [Field k] :
    Module.Flat (Polynomial k)
      (MvPolynomial (Fin 4) (Polynomial k) ⧸ familyIdeal₁ Polynomial.X) ∧
    Module.Flat (Polynomial k)
      (MvPolynomial (Fin 4) (Polynomial k) ⧸ familyIdeal₂ Polynomial.X) ∧
    (∀ d : ℕ, 1 ≤ d →
      Nonempty (homSlice (familyIdeal₁ (Polynomial.X : Polynomial k)) d ≃ₗ[Polynomial k]
        (Fin (2 * d + 2) → Polynomial k)) ∧
      Nonempty (homSlice (familyIdeal₂ (Polynomial.X : Polynomial k)) d ≃ₗ[Polynomial k]
        (Fin (2 * d + 2) → Polynomial k))) ∧
    familyIdeal₁ (0 : k) = familyIdeal₂ (0 : k) ∧
    ¬ IsReduced (MvPolynomial (Fin 4) k ⧸ familyIdeal₁ (0 : k)) ∧
    IsReduced (MvPolynomial (Fin 4) k ⧸ familyIdeal₁ (1 : k)) ∧
    (∀ p ∈ (familyIdeal₁ (1 : k)).minimalPrimes,
      ringKrullDim (MvPolynomial (Fin 4) k ⧸ p) = 2) ∧
    (∃ p₁ ∈ (familyIdeal₂ (1 : k)).minimalPrimes,
      ∃ p₂ ∈ (familyIdeal₂ (1 : k)).minimalPrimes,
        ringKrullDim (MvPolynomial (Fin 4) k ⧸ p₁) = 2 ∧
        ringKrullDim (MvPolynomial (Fin 4) k ⧸ p₂) = 1) := by
  have hflat1 : Module.Flat (Polynomial k)
      (MvPolynomial (Fin 4) (Polynomial k) ⧸ familyIdeal₁ Polynomial.X) := by
    have : Module.Free (Polynomial k)
        (MvPolynomial (Fin 4) (Polynomial k) ⧸ familyIdeal₁ Polynomial.X) :=
      Module.Free.of_equiv (equiv1 (Polynomial.X : Polynomial k)).symm
    infer_instance
  have hflat2 : Module.Flat (Polynomial k)
      (MvPolynomial (Fin 4) (Polynomial k) ⧸ familyIdeal₂ Polynomial.X) := by
    have : Module.Free (Polynomial k)
        (MvPolynomial (Fin 4) (Polynomial k) ⧸ familyIdeal₂ Polynomial.X) :=
      Module.Free.of_equiv (equiv2 (Polynomial.X : Polynomial k)).symm
    infer_instance
  have hslices : ∀ d : ℕ, 1 ≤ d →
      Nonempty (homSlice (familyIdeal₁ (Polynomial.X : Polynomial k)) d ≃ₗ[Polynomial k]
        (Fin (2 * d + 2) → Polynomial k)) ∧
      Nonempty (homSlice (familyIdeal₂ (Polynomial.X : Polynomial k)) d ≃ₗ[Polynomial k]
        (Fin (2 * d + 2) → Polynomial k)) := fun d hd =>
    ⟨⟨homSliceEquiv1 (Polynomial.X : Polynomial k) d hd⟩,
      ⟨homSliceEquiv2 (Polynomial.X : Polynomial k) d hd⟩⟩
  have hzero_eq : familyIdeal₁ (0 : k) = familyIdeal₂ (0 : k) := by
    simp [familyIdeal₁, familyIdeal₂]
  have hnot_red : ¬ IsReduced (MvPolynomial (Fin 4) k ⧸ familyIdeal₁ (0 : k)) := by
    intro hred
    have hz2 : (X 2 : MvPolynomial (Fin 4) k) ^ 2 ∈ familyIdeal₁ (0 : k) := by
      have hmem : (X 2 : MvPolynomial (Fin 4) k) ^ 2 - C (0 : k) * (X 2 * X 3) ∈
          familyIdeal₁ (0 : k) := Ideal.subset_span (by simp)
      simpa using hmem
    have hnil : IsNilpotent (Ideal.Quotient.mk (familyIdeal₁ (0 : k)) (X 2)) :=
      ⟨2, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact hz2⟩
    have hz0 : (X 2 : MvPolynomial (Fin 4) k) ∈ familyIdeal₁ (0 : k) :=
      Ideal.Quotient.eq_zero_iff_mem.mp (IsReduced.eq_zero _ hnil)
    have hnf := nf1_eq_zero_of_mem (0 : k) hz0
    have hnf2 : nf1 (0 : k) (X 2) = Finsupp.single (.zw 0) 1 := by
      simpa [basisMon] using nf1_basisMon (0 : k) (.zw 0)
    rw [hnf2] at hnf
    have h10 : (1 : k) = 0 := by
      simpa using congrArg (fun f : BasisIdx →₀ k => f (.zw 0)) hnf
    exact one_ne_zero h10
  have hprimeXZ : (RingHom.ker (evXZ k)).IsPrime := RingHom.ker_isPrime (evXZ k)
  have hprimeYZW : (RingHom.ker (evYZW k)).IsPrime := RingHom.ker_isPrime (evYZW k)
  have hprimeYZ : (RingHom.ker (evYZ k)).IsPrime := RingHom.ker_isPrime (evYZ k)
  have hprimeXYZW : (RingHom.ker (evXYZW k)).IsPrime := RingHom.ker_isPrime (evXYZW k)
  have hred1 : IsReduced (MvPolynomial (Fin 4) k ⧸ familyIdeal₁ (1 : k)) := by
    rw [isReduced_iff]
    intro x ⟨n, hn⟩
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, familyIdeal1_one_eq] at hn
    rw [Ideal.Quotient.eq_zero_iff_mem, familyIdeal1_one_eq]
    exact ⟨hprimeXZ.mem_of_pow_mem n hn.1, hprimeYZW.mem_of_pow_mem n hn.2⟩
  have hequidim1 : ∀ p ∈ (familyIdeal₁ (1 : k)).minimalPrimes,
      ringKrullDim (MvPolynomial (Fin 4) k ⧸ p) = 2 := by
    intro p hp
    have hle : RingHom.ker (evXZ k) ⊓ RingHom.ker (evYZW k) ≤ p := by
      rw [← familyIdeal1_one_eq]
      exact hp.1.2
    rcases hp.1.1.inf_le.mp hle with h1 | h2
    · have hp_eq : p = RingHom.ker (evXZ k) :=
        le_antisymm (hp.2 ⟨hprimeXZ, by rw [familyIdeal1_one_eq]; exact inf_le_left⟩ h1) h1
      rw [hp_eq]
      exact krullDim_ker_evXZ k
    · have hp_eq : p = RingHom.ker (evYZW k) :=
        le_antisymm (hp.2 ⟨hprimeYZW, by rw [familyIdeal1_one_eq]; exact inf_le_right⟩ h2) h2
      rw [hp_eq]
      exact krullDim_ker_evYZW k
  have hnonequidim2 : ∃ p₁ ∈ (familyIdeal₂ (1 : k)).minimalPrimes,
      ∃ p₂ ∈ (familyIdeal₂ (1 : k)).minimalPrimes,
        ringKrullDim (MvPolynomial (Fin 4) k ⧸ p₁) = 2 ∧
        ringKrullDim (MvPolynomial (Fin 4) k ⧸ p₂) = 1 := by
    refine ⟨RingHom.ker (evXZ k), ?_, RingHom.ker (evXYZW k), ?_,
      krullDim_ker_evXZ k, krullDim_ker_evXYZW k⟩
    · refine ⟨⟨hprimeXZ, by rw [familyIdeal2_one_eq]; exact le_trans inf_le_left inf_le_left⟩, ?_⟩
      intro q ⟨hq_prime, hq_le⟩ hq_sub
      rw [familyIdeal2_one_eq] at hq_le
      rcases hq_prime.inf_le.mp hq_le with h12 | h3
      · rcases hq_prime.inf_le.mp h12 with h1 | h2
        · exact h1
        · exfalso
          have hx1 : (X 1 : MvPolynomial (Fin 4) k) ∈ RingHom.ker (evYZ k) := by
            simp [RingHom.mem_ker, evYZ]
          have hx1' : (X 1 : MvPolynomial (Fin 4) k) ∈ RingHom.ker (evXZ k) := hq_sub (h2 hx1)
          simp [RingHom.mem_ker, evXZ] at hx1'
      · exfalso
        have hx1 : (X 1 : MvPolynomial (Fin 4) k) ∈ RingHom.ker (evXYZW k) := by
          simp [RingHom.mem_ker, evXYZW]
        have hx1' : (X 1 : MvPolynomial (Fin 4) k) ∈ RingHom.ker (evXZ k) := hq_sub (h3 hx1)
        simp [RingHom.mem_ker, evXZ] at hx1'
    · refine ⟨⟨hprimeXYZW, by rw [familyIdeal2_one_eq]; exact inf_le_right⟩, ?_⟩
      intro q ⟨hq_prime, hq_le⟩ hq_sub
      rw [familyIdeal2_one_eq] at hq_le
      rcases hq_prime.inf_le.mp hq_le with h12 | h3
      · rcases hq_prime.inf_le.mp h12 with h1 | h2
        · exfalso
          have hx2 : (X 2 : MvPolynomial (Fin 4) k) ∈ RingHom.ker (evXZ k) := by
            simp [RingHom.mem_ker, evXZ]
          have hx2' : (X 2 : MvPolynomial (Fin 4) k) ∈ RingHom.ker (evXYZW k) := hq_sub (h1 hx2)
          simp [RingHom.mem_ker, evXYZW] at hx2'
        · exfalso
          have hx2 : (X 2 : MvPolynomial (Fin 4) k) ∈ RingHom.ker (evYZ k) := by
            simp [RingHom.mem_ker, evYZ]
          have hx2' : (X 2 : MvPolynomial (Fin 4) k) ∈ RingHom.ker (evXYZW k) := hq_sub (h2 hx2)
          simp [RingHom.mem_ker, evXYZW] at hx2'
      · exact h3
  exact ⟨hflat1, hflat2, hslices, hzero_eq, hnot_red, hred1, hequidim1, hnonequidim2⟩

end HilbertSchemeFamilies

end OMA.P_mo_408182

theorem OMA.solution : type_of% @OMA.S_mo_408182.main :=
  ⟨OMA.P_mo_408182.no_vanishing_without_trace, OMA.P_mo_408182.hilbert_scheme_families⟩
