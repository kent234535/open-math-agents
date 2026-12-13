import OMAStatements.S_mo_375294
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Proof of `mo-375294`: Alexander–Hirschowitz Theorem and `ℙʳ/G` Quotient 1-Point Variation

First-principles proof of all four parts:
1. Euler's homogeneous function identity and explicit 1-point jet surjectivity on `ℙʳ`.
2. Quadratic defect family (`d = 2, 2 ≤ n ≤ r`) via explicit monomial independence and
   binomial defect identity, plus the three sporadic quartic exceptions `(2,4,5)`, `(3,4,9)`,
   `(4,4,14)` via squared quadrics `Q²` from dimension-counting kernel existence.
3. General 1-point jet surjectivity on `ℙʳ/G` for all `d ≥ 2|G| - 1` at any free projective
   `G`-orbit via explicit 2-coordinate separating functionals, squared orbit-isolating
   polynomials, and Reynolds averaging, plus orbit propagation via the multivariate chain rule.
4. Orbifold fixed-point obstruction for `ℤ/2ℤ` acting by `diag(1, -1, -1)` on `ℙ²`.
-/

namespace OMA.P_mo_375294

open OMA.S_mo_375294

/-! ### Core helpers: linear forms, Euler identity, and linear substitution chain rule -/

private noncomputable def linForm {k : Type*} [CommSemiring k] {r : ℕ}
    (c : Fin (r + 1) → k) : MvPolynomial (Fin (r + 1)) k :=
  ∑ i : Fin (r + 1), MvPolynomial.C (c i) * MvPolynomial.X i

private lemma linForm_mem_homog1 {k : Type*} [CommSemiring k] {r : ℕ}
    (c : Fin (r + 1) → k) :
    linForm c ∈ MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k 1 := by
  apply Submodule.sum_mem
  intro i _
  have hx : (MvPolynomial.X i : MvPolynomial (Fin (r + 1)) k).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X k i
  exact hx.C_mul (c i)

private lemma eval_linForm {k : Type*} [CommSemiring k] {r : ℕ}
    (p c : Fin (r + 1) → k) :
    MvPolynomial.eval p (linForm c) = ∑ i : Fin (r + 1), c i * p i := by
  simp [linForm]

private lemma pderiv_linForm {k : Type*} [CommSemiring k] {r : ℕ}
    (c : Fin (r + 1) → k) (i : Fin (r + 1)) :
    MvPolynomial.pderiv i (linForm c) = MvPolynomial.C (c i) := by
  simp [linForm, map_sum, MvPolynomial.pderiv_X, Pi.single_apply]

private lemma homog_mul {k : Type*} [CommSemiring k] {r d1 d2 : ℕ}
    {f g : MvPolynomial (Fin (r + 1)) k}
    (hf : f ∈ MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k d1)
    (hg : g ∈ MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k d2) :
    f * g ∈ MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k (d1 + d2) :=
  MvPolynomial.IsHomogeneous.mul hf hg

private lemma homog_pow {k : Type*} [CommSemiring k] {r d m : ℕ}
    {f : MvPolynomial (Fin (r + 1)) k}
    (hf : f ∈ MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k d) :
    f ^ m ∈ MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k (d * m) :=
  MvPolynomial.IsHomogeneous.pow hf m

private lemma homog_C_mul {k : Type*} [CommSemiring k] {r d : ℕ}
    (a : k) {f : MvPolynomial (Fin (r + 1)) k}
    (hf : f ∈ MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k d) :
    MvPolynomial.C a * f ∈ MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k d :=
  MvPolynomial.IsHomogeneous.C_mul hf a

private lemma eval_pderiv_mul {k : Type*} [CommSemiring k] {r : ℕ}
    (p : Fin (r + 1) → k) (i : Fin (r + 1)) (f g : MvPolynomial (Fin (r + 1)) k) :
    MvPolynomial.eval p (MvPolynomial.pderiv i (f * g)) =
      MvPolynomial.eval p f * MvPolynomial.eval p (MvPolynomial.pderiv i g) +
        MvPolynomial.eval p g * MvPolynomial.eval p (MvPolynomial.pderiv i f) := by
  rw [Derivation.leibniz]
  simp only [smul_eq_mul, map_add, map_mul]

private lemma eval_pderiv_pow {k : Type*} [CommSemiring k] {r : ℕ}
    (p : Fin (r + 1) → k) (i : Fin (r + 1)) (f : MvPolynomial (Fin (r + 1)) k) (m : ℕ) :
    MvPolynomial.eval p (MvPolynomial.pderiv i (f ^ m)) =
      (m : k) * MvPolynomial.eval p f ^ (m - 1) * MvPolynomial.eval p (MvPolynomial.pderiv i f) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, eval_pderiv_mul, ih]
    cases n with
    | zero => simp
    | succ t =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_pow]
      rw [pow_succ]
      ring

private lemma euler_X_pow {k : Type*} [CommSemiring k] {r : ℕ}
    (j : Fin (r + 1)) (m : ℕ) :
    ∑ i : Fin (r + 1), MvPolynomial.X i * MvPolynomial.pderiv i ((MvPolynomial.X j : MvPolynomial (Fin (r + 1)) k) ^ m) =
      MvPolynomial.C (m : k) * MvPolynomial.X j ^ m := by
  induction m with
  | zero => simp
  | succ n ih =>
    have hstep : ∀ i : Fin (r + 1),
        MvPolynomial.X i * MvPolynomial.pderiv i ((MvPolynomial.X j : MvPolynomial (Fin (r + 1)) k) ^ (n + 1)) =
          MvPolynomial.X j * (MvPolynomial.X i * MvPolynomial.pderiv i (MvPolynomial.X j ^ n)) +
            MvPolynomial.X i * MvPolynomial.pderiv i (MvPolynomial.X j) * MvPolynomial.X j ^ n := by
      intro i
      rw [pow_succ', Derivation.leibniz]
      simp only [smul_eq_mul]
      ring
    simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum, ih]
    have hxj : ∑ i : Fin (r + 1),
        MvPolynomial.X i * MvPolynomial.pderiv i (MvPolynomial.X j : MvPolynomial (Fin (r + 1)) k) *
          MvPolynomial.X j ^ n = MvPolynomial.X j * MvPolynomial.X j ^ n := by
      rw [Finset.sum_eq_single j]
      · simp [MvPolynomial.pderiv_X]
      · intro b _ hbj
        simp [MvPolynomial.pderiv_X, hbj.symm]
      · intro h; exact False.elim (h (Finset.mem_univ j))
    rw [hxj, pow_succ', Nat.cast_add, Nat.cast_one, map_add, map_one]
    ring

private lemma euler_prod_X_pow {k : Type*} [CommSemiring k] {r : ℕ}
    (s : Fin (r + 1) →₀ ℕ) (S : Finset (Fin (r + 1))) :
    ∑ i : Fin (r + 1), MvPolynomial.X i * MvPolynomial.pderiv i
        (∏ j ∈ S, (MvPolynomial.X j : MvPolynomial (Fin (r + 1)) k) ^ (s j)) =
      MvPolynomial.C ((∑ j ∈ S, s j : ℕ) : k) *
        ∏ j ∈ S, (MvPolynomial.X j : MvPolynomial (Fin (r + 1)) k) ^ (s j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hstep : ∀ i : Fin (r + 1),
        MvPolynomial.X i * MvPolynomial.pderiv i
            ((MvPolynomial.X a : MvPolynomial (Fin (r + 1)) k) ^ (s a) *
              ∏ j ∈ S, MvPolynomial.X j ^ (s j)) =
          (MvPolynomial.X a ^ (s a)) *
            (MvPolynomial.X i * MvPolynomial.pderiv i (∏ j ∈ S, MvPolynomial.X j ^ (s j))) +
          (MvPolynomial.X i * MvPolynomial.pderiv i (MvPolynomial.X a ^ (s a))) *
            (∏ j ∈ S, MvPolynomial.X j ^ (s j)) := by
      intro i
      rw [Derivation.leibniz]
      simp only [smul_eq_mul]
      ring
    simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ih, euler_X_pow]
    rw [Nat.cast_add, map_add]
    ring

private lemma euler_identity {k : Type*} [CommSemiring k] {r d : ℕ}
    {f : MvPolynomial (Fin (r + 1)) k}
    (hf : f ∈ MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k d) :
    ∑ i : Fin (r + 1), MvPolynomial.X i * MvPolynomial.pderiv i f =
      MvPolynomial.C (d : k) * f := by
  classical
  conv_lhs => rw [f.as_sum]
  conv_rhs => rw [f.as_sum]
  simp_rw [map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s hs
  have hdeg : ∑ j : Fin (r + 1), s j = d := by
    have h1 := hf (MvPolynomial.mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h1
  have hmon : MvPolynomial.monomial s (f.coeff s) =
      MvPolynomial.C (f.coeff s) * ∏ j : Fin (r + 1), MvPolynomial.X j ^ (s j) := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rw [hmon]
  simp_rw [MvPolynomial.pderiv_C_mul]
  have hpull : ∑ i : Fin (r + 1),
      MvPolynomial.X i * (MvPolynomial.C (f.coeff s) *
        MvPolynomial.pderiv i (∏ j : Fin (r + 1), MvPolynomial.X j ^ (s j))) =
      MvPolynomial.C (f.coeff s) * ∑ i : Fin (r + 1),
        MvPolynomial.X i * MvPolynomial.pderiv i (∏ j : Fin (r + 1), MvPolynomial.X j ^ (s j)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hpull, euler_prod_X_pow, hdeg]
  ring

private lemma eval_linAct {k : Type*} [CommSemiring k] {r : ℕ}
    (M : Matrix (Fin (r + 1)) (Fin (r + 1)) k)
    (p : Fin (r + 1) → k) (f : MvPolynomial (Fin (r + 1)) k) :
    MvPolynomial.eval p (linAct M f) = MvPolynomial.eval (M.mulVec p) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [linAct]
  | add f g hf hg =>
    simp only [linAct, map_add] at hf hg ⊢
    rw [hf, hg]
  | mul_X f i hf =>
    simp only [linAct, map_mul, MvPolynomial.aeval_X, map_sum, MvPolynomial.eval_C,
      MvPolynomial.eval_X] at hf ⊢
    rw [hf]
    simp [Matrix.mulVec, dotProduct]

private lemma linAct_mul {k : Type*} [CommSemiring k] {r : ℕ}
    (M N : Matrix (Fin (r + 1)) (Fin (r + 1)) k) (f : MvPolynomial (Fin (r + 1)) k) :
    linAct N (linAct M f) = linAct (M * N) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [linAct]
  | add f g hf hg =>
    simp only [linAct, map_add] at hf hg ⊢
    rw [hf, hg]
  | mul_X f i hf =>
    simp only [linAct, map_mul, MvPolynomial.aeval_X, map_sum, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq] at hf ⊢
    rw [hf]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    simp only [Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring

private lemma linAct_one {k : Type*} [CommSemiring k] {r : ℕ}
    (f : MvPolynomial (Fin (r + 1)) k) :
    linAct (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) k) f = f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [linAct]
  | add f g hf hg =>
    simp only [linAct, map_add] at hf hg ⊢
    rw [hf, hg]
  | mul_X f i hf =>
    simp only [linAct, map_mul, MvPolynomial.aeval_X] at hf ⊢
    rw [hf]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Matrix.one_apply_ne (Ne.symm hji)]
    · intro h; exact False.elim (h (Finset.mem_univ i))

private lemma linAct_mem_homog {k : Type*} [CommSemiring k] {r d : ℕ}
    (M : Matrix (Fin (r + 1)) (Fin (r + 1)) k)
    {f : MvPolynomial (Fin (r + 1)) k}
    (hf : f ∈ MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k d) :
    linAct M f ∈ MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k d := by
  classical
  rw [f.as_sum, linAct, map_sum]
  apply Submodule.sum_mem
  intro s hs
  have hdeg : ∑ j : Fin (r + 1), s j = d := by
    have h1 := hf (MvPolynomial.mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h1
  have hmon : MvPolynomial.monomial s (f.coeff s) =
      MvPolynomial.C (f.coeff s) * ∏ j : Fin (r + 1), MvPolynomial.X j ^ (s j) := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rw [hmon, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, map_prod]
  apply homog_C_mul
  have hprod : ∀ S : Finset (Fin (r + 1)),
      (∏ j ∈ S, MvPolynomial.aeval (fun i => ∑ l : Fin (r + 1),
          MvPolynomial.C (M i l) * MvPolynomial.X l)
        ((MvPolynomial.X j : MvPolynomial (Fin (r + 1)) k) ^ (s j))) ∈
      MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k (∑ j ∈ S, s j) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      exact MvPolynomial.isHomogeneous_one (Fin (r + 1)) k
    | insert a S ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, map_pow, MvPolynomial.aeval_X]
      have hlin : (∑ l : Fin (r + 1), MvPolynomial.C (M a l) * MvPolynomial.X l) ∈
          MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k 1 := linForm_mem_homog1 (M a)
      have hpow := homog_pow (m := s a) hlin
      rw [one_mul] at hpow
      exact homog_mul hpow ih
  rw [← hdeg]
  exact hprod Finset.univ

private lemma pderiv_linAct {k : Type*} [CommSemiring k] {r : ℕ}
    (M : Matrix (Fin (r + 1)) (Fin (r + 1)) k)
    (i : Fin (r + 1)) (f : MvPolynomial (Fin (r + 1)) k) :
    MvPolynomial.pderiv i (linAct M f) =
      ∑ j : Fin (r + 1), MvPolynomial.C (M j i) * linAct M (MvPolynomial.pderiv j f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [linAct]
  | add f g hf hg =>
    simp only [linAct, map_add] at hf hg ⊢
    rw [hf, hg, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  | mul_X f a hf =>
    have hlinX : linAct M (MvPolynomial.X a) = linForm (M a) := by simp [linAct, linForm]
    have hpX : MvPolynomial.pderiv i (linAct M (MvPolynomial.X a)) = MvPolynomial.C (M a i) := by
      rw [hlinX, pderiv_linForm]
    have hprod : linAct M (f * MvPolynomial.X a) = linAct M f * linAct M (MvPolynomial.X a) :=
      map_mul _ _ _
    rw [hprod, Derivation.leibniz, hf, hpX]
    simp only [smul_eq_mul]
    have hmul : ∀ j : Fin (r + 1),
        linAct M (MvPolynomial.pderiv j (f * MvPolynomial.X a)) =
          linAct M f * linAct M (MvPolynomial.pderiv j (MvPolynomial.X a)) +
            linAct M (MvPolynomial.X a) * linAct M (MvPolynomial.pderiv j f) := by
      intro j
      rw [Derivation.leibniz]
      simp only [smul_eq_mul, linAct, map_add, map_mul]
    simp_rw [hmul, mul_add, Finset.sum_add_distrib]
    have hfirst : ∑ j : Fin (r + 1),
        MvPolynomial.C (M j i) * (linAct M f * linAct M (MvPolynomial.pderiv j (MvPolynomial.X a))) =
        linAct M f * MvPolynomial.C (M a i) := by
      rw [Finset.sum_eq_single a]
      · simp [MvPolynomial.pderiv_X, linAct, mul_comm]
      · intro j _ hja
        simp [MvPolynomial.pderiv_X, hja.symm, linAct]
      · intro h; exact False.elim (h (Finset.mem_univ a))
    rw [hfirst, Finset.mul_sum]
    have hsecond : ∑ j : Fin (r + 1),
        linAct M (MvPolynomial.X a) * (MvPolynomial.C (M j i) * linAct M (MvPolynomial.pderiv j f)) =
        ∑ j : Fin (r + 1),
        MvPolynomial.C (M j i) * (linAct M (MvPolynomial.X a) * linAct M (MvPolynomial.pderiv j f)) := by
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hsecond]

/-! ### Part 1: 1-point non-defectivity on `ℙʳ` -/

private lemma one_point_proj {k : Type*} [Field k] (r d : ℕ) (p : Fin (r + 1) → k)
    (hd1 : 1 ≤ d) (hdk : (d : k) ≠ 0) (hp : p ≠ 0) :
    (∀ v : Fin (r + 1) → k,
      ∃ f ∈ MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k d,
        ∀ i : Fin (r + 1), MvPolynomial.eval p (MvPolynomial.pderiv i f) = v i) ∧
    (∀ f ∈ MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k d,
      (∀ i : Fin (r + 1), MvPolynomial.eval p (MvPolynomial.pderiv i f) = 0) →
        MvPolynomial.eval p f = 0) := by
  constructor
  · intro v
    have hex : ∃ i₀ : Fin (r + 1), p i₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hp (funext h)
    rcases hex with ⟨i₀, hi₀⟩
    let l0 : MvPolynomial (Fin (r + 1)) k := MvPolynomial.C (p i₀)⁻¹ * MvPolynomial.X i₀
    have hl0_hom : l0 ∈ MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k 1 :=
      homog_C_mul _ (MvPolynomial.isHomogeneous_X k i₀)
    have hl0_eval : MvPolynomial.eval p l0 = 1 := by
      simp [l0, inv_mul_cancel₀ hi₀]
    let S : k := ∑ m : Fin (r + 1), v m * p m
    let c : Fin (r + 1) → k := fun j => v j - (if j = i₀ then (p i₀)⁻¹ * S else 0)
    have hc_eval : MvPolynomial.eval p (linForm c) = 0 := by
      rw [eval_linForm]
      have hsplit : ∑ j : Fin (r + 1), c j * p j =
          (∑ j : Fin (r + 1), v j * p j) -
            ∑ j : Fin (r + 1), (if j = i₀ then (p i₀)⁻¹ * S else 0) * p j := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        simp only [c]; ring
      have hsum2 : ∑ j : Fin (r + 1), (if j = i₀ then (p i₀)⁻¹ * S else 0) * p j = S := by
        rw [Finset.sum_eq_single i₀]
        · simp only [↓reduceIte]
          calc (p i₀)⁻¹ * S * p i₀ = (p i₀)⁻¹ * p i₀ * S := by ring
            _ = 1 * S := by rw [inv_mul_cancel₀ hi₀]
            _ = S := one_mul S
        · intro j _ hji; simp [hji]
        · intro h; exact False.elim (h (Finset.mem_univ i₀))
      rw [hsplit, hsum2, sub_self]
    let f : MvPolynomial (Fin (r + 1)) k :=
      linForm c * l0 ^ (d - 1) + MvPolynomial.C ((d : k)⁻¹ * S) * l0 ^ d
    refine ⟨f, ?_, ?_⟩
    · apply Submodule.add_mem
      · have h1 := homog_mul (linForm_mem_homog1 c) (homog_pow (m := d - 1) hl0_hom)
        have hdeg : 1 + 1 * (d - 1) = d := by omega
        rwa [hdeg] at h1
      · have h2 := homog_C_mul ((d : k)⁻¹ * S) (homog_pow (m := d) hl0_hom)
        rwa [one_mul] at h2
    · intro i
      simp only [f, map_add]
      rw [MvPolynomial.pderiv_C_mul, eval_pderiv_mul, map_mul, MvPolynomial.eval_C,
        pderiv_linForm, MvPolynomial.eval_C, hc_eval, zero_mul, zero_add,
        map_pow, hl0_eval, one_pow, one_mul, eval_pderiv_pow, hl0_eval, one_pow, mul_one]
      have hp0 : MvPolynomial.eval p (MvPolynomial.pderiv i l0) =
          if i = i₀ then (p i₀)⁻¹ else 0 := by
        by_cases h : i = i₀
        · subst h; simp [l0, MvPolynomial.pderiv_X]
        · simp [l0, MvPolynomial.pderiv_X, h, Ne.symm h]
      rw [hp0]
      by_cases hi : i = i₀
      · subst hi
        simp only [c, ↓reduceIte]
        have hcancel : (d : k)⁻¹ * S * ((d : k) * (p i)⁻¹) = (p i)⁻¹ * S := by
          calc (d : k)⁻¹ * S * ((d : k) * (p i)⁻¹)
              = ((d : k)⁻¹ * (d : k)) * ((p i)⁻¹ * S) := by ring
            _ = 1 * ((p i)⁻¹ * S) := by rw [inv_mul_cancel₀ hdk]
            _ = (p i)⁻¹ * S := one_mul _
        rw [hcancel, sub_add_cancel]
      · simp [c, hi]
  · intro f hf h0
    have heul := congrArg (MvPolynomial.eval p) (euler_identity hf)
    simp only [map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, h0, mul_zero,
      Finset.sum_const_zero] at heul
    exact (mul_eq_zero.mp heul.symm).resolve_left hdk

/-! ### Part 2: Classical Alexander–Hirschowitz defect families on `ℙʳ` -/

private lemma card_upper_tri (m : ℕ) :
    Fintype.card {p : Fin m × Fin m // p.1 ≤ p.2} = Nat.choose (m + 1) 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    let e : {p : Fin (m + 1) × Fin (m + 1) // p.1 ≤ p.2} ≃
        {p : Fin m × Fin m // p.1 ≤ p.2} ⊕ Fin (m + 1) :=
      { toFun := fun ⟨⟨a, b⟩, hab⟩ =>
          if hb : b.1 < m then
            Sum.inl ⟨(⟨a.1, lt_of_le_of_lt hab hb⟩, ⟨b.1, hb⟩), hab⟩
          else
            Sum.inr a
        invFun := fun
          | Sum.inl ⟨⟨a, b⟩, hab⟩ => ⟨(a.castSucc, b.castSucc), hab⟩
          | Sum.inr a => ⟨(a, Fin.last m), Fin.le_last a⟩
        left_inv := by
          rintro ⟨⟨a, b⟩, hab⟩
          by_cases hb : b.1 < m
          · simp [hb]
          · have hbm : b = Fin.last m := Fin.ext (by have := b.isLt; simp [Fin.last]; omega)
            simp [hbm]
        right_inv := by
          rintro (⟨⟨a, b⟩, hab⟩ | a)
          · simp [b.isLt]
          · simp }
    rw [Fintype.card_congr e, Fintype.card_sum, ih, Fintype.card_fin]
    have hch : Nat.choose (m + 1 + 1) 2 = Nat.choose (m + 1) 2 + (m + 1) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    omega

private lemma quad_monomial_lin_indep {k : Type*} [Field k] (r : ℕ)
    (c : {ab : Fin (r + 1) × Fin (r + 1) // ab.1 ≤ ab.2} → k)
    (hsum : (∑ ab : {ab : Fin (r + 1) × Fin (r + 1) // ab.1 ≤ ab.2},
      MvPolynomial.C (c ab) * (MvPolynomial.X ab.1.1 * MvPolynomial.X ab.1.2)) = 0) :
    ∀ ab, c ab = 0 := by
  classical
  intro ab0
  let s0 : Fin (r + 1) →₀ ℕ := Finsupp.single ab0.1.1 1 + Finsupp.single ab0.1.2 1
  have hcoeff := congrArg (MvPolynomial.coeff s0) hsum
  simp only [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul] at hcoeff
  have hterm : ∀ ab : {ab : Fin (r + 1) × Fin (r + 1) // ab.1 ≤ ab.2},
      MvPolynomial.coeff s0
        ((MvPolynomial.X ab.1.1 : MvPolynomial (Fin (r + 1)) k) * MvPolynomial.X ab.1.2) =
      if ab = ab0 then 1 else 0 := by
    intro ab
    have hX : (MvPolynomial.X ab.1.1 : MvPolynomial (Fin (r + 1)) k) * MvPolynomial.X ab.1.2 =
        MvPolynomial.monomial (Finsupp.single ab.1.1 1 + Finsupp.single ab.1.2 1) (1 : k) := by
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
    rw [hX, MvPolynomial.coeff_monomial]
    by_cases heq : ab = ab0
    · subst heq; simp [s0]
    · suffices hne : Finsupp.single ab.1.1 1 + Finsupp.single ab.1.2 1 ≠ s0 by
        simp [hne, heq]
      intro hfs
      apply heq
      apply Subtype.ext
      have hval : ∀ x : Fin (r + 1),
          (if ab.1.1 = x then (1 : ℕ) else 0) + (if ab.1.2 = x then 1 else 0) =
          (if ab0.1.1 = x then 1 else 0) + (if ab0.1.2 = x then 1 else 0) := by
        intro x
        have hx := congrArg (fun f : Fin (r + 1) →₀ ℕ => f x) hfs
        simpa [s0, Finsupp.single_apply] using hx
      have h1 := hval ab.1.1
      have h2 := hval ab.1.2
      have h3 := hval ab0.1.1
      have h4 := hval ab0.1.2
      have hab : ab.1.1 ≤ ab.1.2 := ab.2
      have hab0 : ab0.1.1 ≤ ab0.1.2 := ab0.2
      rcases ab with ⟨⟨a1, b1⟩, _⟩
      rcases ab0 with ⟨⟨a2, b2⟩, _⟩
      dsimp at h1 h2 h3 h4 hab hab0 ⊢
      have ha : a1 = a2 := by
        by_contra h
        have ha1 : a1 = b2 := by
          by_contra hne2
          simp [Ne.symm h, Ne.symm hne2] at h1
        have ha2 : a2 = b1 := by
          by_contra hne3
          simp [h, Ne.symm hne3] at h3; omega
        exact h (le_antisymm (ha2 ▸ hab) (ha1 ▸ hab0))
      have hb : b1 = b2 := by
        by_contra h
        have hb1 : b1 = a2 := by
          by_contra hne2
          simp [Ne.symm h, Ne.symm hne2] at h2
        have hb2 : b2 = a1 := by
          by_contra hne3
          simp [h, Ne.symm hne3] at h4
        exact h (le_antisymm (hb1 ▸ hab0) (hb2 ▸ hab))
      exact Prod.ext ha hb
  simp_rw [hterm] at hcoeff
  simpa using hcoeff

private lemma quadratic_exception {k : Type*} [Field k] (r n : ℕ) (h2 : 2 ≤ n) (hnr : n ≤ r) :
    ∃ φ : {ab : Fin (r + 1) × Fin (r + 1) // n ≤ ab.1.1 ∧ ab.1 ≤ ab.2} →
        MvPolynomial (Fin (r + 1)) k,
      (∀ ab, φ ab ∈ MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k 2) ∧
      (∀ ab (j : Fin n),
        MvPolynomial.eval (Pi.single (⟨j.1, by omega⟩ : Fin (r + 1)) (1 : k)) (φ ab) = 0 ∧
        ∀ i : Fin (r + 1),
          MvPolynomial.eval (Pi.single (⟨j.1, by omega⟩ : Fin (r + 1)) (1 : k))
            (MvPolynomial.pderiv i (φ ab)) = 0) ∧
      (∀ c : {ab : Fin (r + 1) × Fin (r + 1) // n ≤ ab.1.1 ∧ ab.1 ≤ ab.2} → k,
        (∑ ab, MvPolynomial.C (c ab) * φ ab) = 0 → ∀ ab, c ab = 0) ∧
      Fintype.card {ab : Fin (r + 1) × Fin (r + 1) // n ≤ ab.1.1 ∧ ab.1 ≤ ab.2} =
        Nat.choose (r + 2 - n) 2 ∧
      Nat.choose (r + 2 - n) 2 + n * (r + 1) = Nat.choose (r + 2) 2 + Nat.choose n 2 ∧
      0 < Nat.choose n 2 := by
  classical
  refine ⟨fun ab => MvPolynomial.X ab.1.1 * MvPolynomial.X ab.1.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ab
    exact homog_mul (MvPolynomial.isHomogeneous_X k ab.1.1) (MvPolynomial.isHomogeneous_X k ab.1.2)
  · intro ab j
    have hne1 : ab.1.1 ≠ (⟨j.1, by omega⟩ : Fin (r + 1)) := by
      intro h
      have hv : ab.1.1.1 = j.1 := congrArg Fin.val h
      have := ab.2.1; have := j.isLt; omega
    have hne2 : ab.1.2 ≠ (⟨j.1, by omega⟩ : Fin (r + 1)) := by
      intro h
      have hv : ab.1.2.1 = j.1 := congrArg Fin.val h
      have hle : ab.1.1.1 ≤ ab.1.2.1 := ab.2.2
      have := ab.2.1; have := j.isLt; omega
    have he1 : MvPolynomial.eval (Pi.single (⟨j.1, by omega⟩ : Fin (r + 1)) (1 : k))
        (MvPolynomial.X ab.1.1) = 0 := by
      simp [hne1]
    have he2 : MvPolynomial.eval (Pi.single (⟨j.1, by omega⟩ : Fin (r + 1)) (1 : k))
        (MvPolynomial.X ab.1.2) = 0 := by
      simp [hne2]
    constructor
    · simp [he1]
    · intro i
      rw [eval_pderiv_mul, he1, he2]
      simp
  · intro c hsum ab0
    let cFull : {ab : Fin (r + 1) × Fin (r + 1) // ab.1 ≤ ab.2} → k :=
      fun ab => if h : n ≤ ab.1.1 then c ⟨ab.1, h, ab.2⟩ else 0
    have hfull : (∑ ab : {ab : Fin (r + 1) × Fin (r + 1) // ab.1 ≤ ab.2},
        MvPolynomial.C (cFull ab) * (MvPolynomial.X ab.1.1 * MvPolynomial.X ab.1.2)) = 0 := by
      rw [← hsum]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun ab : {ab : Fin (r + 1) × Fin (r + 1) // ab.1 ≤ ab.2} => n ≤ ab.1.1)]
      have hzero : ∑ ab ∈ Finset.univ.filter
          (fun ab : {ab : Fin (r + 1) × Fin (r + 1) // ab.1 ≤ ab.2} => ¬ n ≤ ab.1.1),
          MvPolynomial.C (cFull ab) * (MvPolynomial.X ab.1.1 * MvPolynomial.X ab.1.2) = 0 := by
        apply Finset.sum_eq_zero
        intro ab hab
        have hn : ¬ n ≤ ab.1.1 := (Finset.mem_filter.mp hab).2
        simp [cFull, hn]
      rw [hzero, add_zero]
      apply Finset.sum_bij (fun ab hab => ⟨ab.1, (Finset.mem_filter.mp hab).2, ab.2⟩)
      · intro _ _; exact Finset.mem_univ _
      · intro a1 _ a2 _ h
        have h' : a1.1 = a2.1 := congrArg (fun x : {ab : Fin (r + 1) × Fin (r + 1) // n ≤ ab.1.1 ∧ ab.1 ≤ ab.2} => x.1) h
        exact Subtype.ext h'
      · intro b _
        exact ⟨⟨b.1, b.2.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2.1⟩, rfl⟩
      · intro a ha
        have hn : n ≤ a.1.1 := (Finset.mem_filter.mp ha).2
        simp [cFull, hn]
    have h0 := quad_monomial_lin_indep r cFull hfull ⟨ab0.1, ab0.2.2⟩
    simpa [cFull, ab0.2.1] using h0
  · let e : {ab : Fin (r + 1) × Fin (r + 1) // n ≤ ab.1.1 ∧ ab.1 ≤ ab.2} ≃
        {p : Fin (r + 1 - n) × Fin (r + 1 - n) // p.1 ≤ p.2} :=
      { toFun := fun ⟨⟨a, b⟩, h1, h2⟩ =>
          ⟨(⟨a.1 - n, by have := a.isLt; omega⟩, ⟨b.1 - n, by have := b.isLt; omega⟩), by
            change a.1 - n ≤ b.1 - n; have hle : a.1 ≤ b.1 := h2; omega⟩
        invFun := fun ⟨⟨a, b⟩, h⟩ =>
          ⟨(⟨a.1 + n, by have := a.isLt; omega⟩, ⟨b.1 + n, by have := b.isLt; omega⟩),
            by change n ≤ a.1 + n; omega,
            by change a.1 + n ≤ b.1 + n; exact Nat.add_le_add_right h n⟩
        left_inv := fun ⟨⟨a, b⟩, h1, h2⟩ => by
          have hle : a.1 ≤ b.1 := h2
          have h1' : n ≤ a.1 := h1
          apply Subtype.ext; ext <;> dsimp <;> omega
        right_inv := fun ⟨⟨a, b⟩, h⟩ => by
          apply Subtype.ext; ext <;> dsimp <;> omega }
    rw [Fintype.card_congr e, card_upper_tri]
    have heq : r + 1 - n + 1 = r + 2 - n := by omega
    rw [heq]
  · obtain ⟨m, rfl⟩ : ∃ m, r = n + m := ⟨r - n, by omega⟩
    have h1 : n + m + 2 - n = m + 2 := by omega
    rw [h1, Nat.choose_two_right, Nat.choose_two_right, Nat.choose_two_right]
    have hdiv1 : 2 ∣ (m + 2) * (m + 1) := by
      rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨(t + 1) * (2 * t + 1), by ring⟩
      · exact ⟨(2 * t + 3) * (t + 1), by ring⟩
    have hdiv2 : 2 ∣ (n + m + 2) * (n + m + 1) := by
      rcases Nat.even_or_odd (n + m) with ⟨t, ht⟩ | ⟨t, ht⟩
      · refine ⟨(t + 1) * (2 * t + 1), ?_⟩; rw [ht]; ring
      · refine ⟨(2 * t + 3) * (t + 1), ?_⟩; rw [ht]; ring
    have hdiv3 : 2 ∣ n * (n - 1) := by
      rcases Nat.even_or_odd n with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨t * (t + t - 1), by ring⟩
      · exact ⟨(2 * t + 1) * t, by
          have : 2 * t + 1 - 1 = 2 * t := by omega
          rw [this]; ring⟩
    have hsub1 : m + 2 - 1 = m + 1 := by omega
    have hsub2 : n + m + 2 - 1 = n + m + 1 := by omega
    rw [hsub1, hsub2]
    rcases hdiv1 with ⟨a, ha⟩
    rcases hdiv2 with ⟨b, hb⟩
    rcases hdiv3 with ⟨c, hc⟩
    rw [ha, hb, hc, Nat.mul_div_cancel_left _ (by norm_num),
      Nat.mul_div_cancel_left _ (by norm_num), Nat.mul_div_cancel_left _ (by norm_num)]
    have h2eq : 2 * (a + n * (n + m + 1)) = 2 * (b + c) := by
      have hn1 : 1 ≤ n := by omega
      zify [hn1] at ha hb hc ⊢
      linarith
    omega
  · rw [Nat.choose_two_right]
    have hprod : 2 ≤ n * (n - 1) := by
      obtain ⟨t, rfl⟩ : ∃ t, n = t + 2 := ⟨n - 2, by omega⟩
      have hsub : t + 2 - 1 = t + 1 := by omega
      rw [hsub]; nlinarith
    omega

private lemma quartic_sporadic_exception {k : Type*} [Field k] (r n : ℕ)
    (hlt : n < Nat.choose (r + 2) 2) (p : Fin n → Fin (r + 1) → k) :
    ∃ f ∈ MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k 4,
      f ≠ 0 ∧
      ∀ j : Fin n,
        MvPolynomial.eval (p j) f = 0 ∧
        ∀ i : Fin (r + 1), MvPolynomial.eval (p j) (MvPolynomial.pderiv i f) = 0 := by
  classical
  let I := {ab : Fin (r + 1) × Fin (r + 1) // ab.1 ≤ ab.2}
  let T : (I → k) →ₗ[k] (Fin n → k) :=
    { toFun := fun c j => ∑ ab : I, c ab * (p j ab.1.1 * p j ab.1.2)
      map_add' := fun c1 c2 => by
        ext j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        ext j; simp [Finset.mul_sum, mul_assoc] }
  have hfinlt : Module.finrank k (Fin n → k) < Module.finrank k (I → k) := by
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_fin, card_upper_tri]
    exact hlt
  have hnotinj : ¬ Function.Injective T := fun hinj =>
    not_lt_of_ge (LinearMap.finrank_le_finrank_of_injective hinj) hfinlt
  have hker : ∃ c : I → k, c ≠ 0 ∧ T c = 0 := by
    by_contra hall
    push Not at hall
    apply hnotinj
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    by_contra hc0
    exact hall c hc0 hc
  rcases hker with ⟨c, hc0, hTc⟩
  let Q : MvPolynomial (Fin (r + 1)) k :=
    ∑ ab : I, MvPolynomial.C (c ab) * (MvPolynomial.X ab.1.1 * MvPolynomial.X ab.1.2)
  have hQ_hom : Q ∈ MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k 2 := by
    apply Submodule.sum_mem
    intro ab _
    exact homog_C_mul _ (homog_mul (MvPolynomial.isHomogeneous_X k ab.1.1)
      (MvPolynomial.isHomogeneous_X k ab.1.2))
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    apply hc0
    funext ab
    exact quad_monomial_lin_indep r c hQ0 ab
  have hQ_eval : ∀ j : Fin n, MvPolynomial.eval (p j) Q = 0 := by
    intro j
    have hj := congrFun hTc j
    simpa [Q, T] using hj
  refine ⟨Q * Q, homog_mul hQ_hom hQ_hom, mul_ne_zero hQ_ne hQ_ne, ?_⟩
  intro j
  constructor
  · simp [hQ_eval j]
  · intro i
    rw [eval_pderiv_mul, hQ_eval j]
    simp

/-! ### Part 3: 1-point jet surjectivity on `ℙʳ/G` for all `d ≥ 2|G| - 1` -/

private lemma exists_separating_linForm {k : Type*} [Field k] {r : ℕ}
    {p q : Fin (r + 1) → k} (hp : p ≠ 0) (hnot : ∀ c : k, q ≠ c • p) :
    ∃ c : Fin (r + 1) → k,
      MvPolynomial.eval p (linForm c) = 1 ∧ MvPolynomial.eval q (linForm c) = 0 := by
  classical
  have hex0 : ∃ i0 : Fin (r + 1), p i0 ≠ 0 := by
    by_contra h; push Not at h; exact hp (funext h)
  rcases hex0 with ⟨i0, hi0⟩
  have hex1 : ∃ i1 : Fin (r + 1), q i1 ≠ (q i0 * (p i0)⁻¹) * p i1 := by
    by_contra h
    push Not at h
    apply hnot (q i0 * (p i0)⁻¹)
    funext i
    exact h i
  rcases hex1 with ⟨i1, hi1⟩
  have hne : i1 ≠ i0 := by
    intro heq; subst heq; apply hi1
    rw [mul_assoc, inv_mul_cancel₀ hi0, mul_one]
  let det : k := p i0 * q i1 - p i1 * q i0
  have hdet : det ≠ 0 := by
    intro hd0
    apply hi1
    have heq : p i0 * q i1 = p i1 * q i0 := sub_eq_zero.mp hd0
    calc q i1 = (p i0)⁻¹ * (p i0 * q i1) := by rw [← mul_assoc, inv_mul_cancel₀ hi0, one_mul]
      _ = (p i0)⁻¹ * (p i1 * q i0) := by rw [heq]
      _ = q i0 * (p i0)⁻¹ * p i1 := by ring
  let c : Fin (r + 1) → k := fun i =>
    (if i = i0 then q i1 * det⁻¹ else 0) + (if i = i1 then -(q i0 * det⁻¹) else 0)
  refine ⟨c, ?_, ?_⟩
  · rw [eval_linForm]
    have hsplit : ∑ i : Fin (r + 1), c i * p i =
        (∑ i : Fin (r + 1), (if i = i0 then q i1 * det⁻¹ else 0) * p i) +
        (∑ i : Fin (r + 1), (if i = i1 then -(q i0 * det⁻¹) else 0) * p i) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; simp only [c]; ring
    rw [hsplit, Finset.sum_eq_single i0, Finset.sum_eq_single i1]
    · simp only [↓reduceIte]
      calc q i1 * det⁻¹ * p i0 + -(q i0 * det⁻¹) * p i1 = det * det⁻¹ := by simp only [det]; ring
        _ = 1 := mul_inv_cancel₀ hdet
    · intro i _ hi; simp [hi]
    · intro h; exact False.elim (h (Finset.mem_univ i1))
    · intro i _ hi; simp [hi]
    · intro h; exact False.elim (h (Finset.mem_univ i0))
  · rw [eval_linForm]
    have hsplit : ∑ i : Fin (r + 1), c i * q i =
        (∑ i : Fin (r + 1), (if i = i0 then q i1 * det⁻¹ else 0) * q i) +
        (∑ i : Fin (r + 1), (if i = i1 then -(q i0 * det⁻¹) else 0) * q i) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; simp only [c]; ring
    rw [hsplit, Finset.sum_eq_single i0, Finset.sum_eq_single i1]
    · simp only [↓reduceIte]; ring
    · intro i _ hi; simp [hi]
    · intro h; exact False.elim (h (Finset.mem_univ i1))
    · intro i _ hi; simp [hi]
    · intro h; exact False.elim (h (Finset.mem_univ i0))

private lemma quotient_one_point {k : Type*} [Field k] {G : Type*} [Group G] [Fintype G]
    (r d : ℕ) (ρ : G →* Matrix.GeneralLinearGroup (Fin (r + 1)) k)
    (p : Fin (r + 1) → k) (hp : p ≠ 0)
    (hfree : ∀ g : G, g ≠ 1 → ∀ c : k, (ρ g).1.mulVec p ≠ c • p)
    (hd : 2 * Fintype.card G - 1 ≤ d) (hdk : (d : k) ≠ 0) :
    (∀ v : Fin (r + 1) → k,
      ∃ f ∈ MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k d,
        (∀ g : G, linAct (ρ g).1 f = f) ∧
        ∀ i : Fin (r + 1), MvPolynomial.eval p (MvPolynomial.pderiv i f) = v i) ∧
    (∀ f : MvPolynomial (Fin (r + 1)) k,
      (∀ g : G, linAct (ρ g).1 f = f) →
      (∀ i : Fin (r + 1), MvPolynomial.eval p (MvPolynomial.pderiv i f) = 0) →
      ∀ g : G, ∀ i : Fin (r + 1),
        MvPolynomial.eval ((ρ g).1.mulVec p) (MvPolynomial.pderiv i f) = 0) := by
  classical
  constructor
  · intro v
    have hcard_pos : 1 ≤ Fintype.card G := Fintype.card_pos
    have hsep : ∀ g : G, g ≠ 1 →
        ∃ c : Fin (r + 1) → k,
          MvPolynomial.eval p (linForm c) = 1 ∧
          MvPolynomial.eval ((ρ g).1.mulVec p) (linForm c) = 0 :=
      fun g hg => exists_separating_linForm hp (hfree g hg)
    choose cg hcg_p hcg_g using hsep
    let cMap : G → Fin (r + 1) → k := fun g => if hg : g ≠ 1 then cg g hg else 0
    let S : Finset G := Finset.univ.erase (1 : G)
    let h : MvPolynomial (Fin (r + 1)) k := ∏ g ∈ S, (linForm (cMap g)) ^ 2
    have hS_card : S.card = Fintype.card G - 1 := by
      simp [S]
    have hh_hom : h ∈ MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k (2 * S.card) := by
      have hprod : ∀ T : Finset G,
          (∏ g ∈ T, (linForm (cMap g)) ^ 2) ∈
          MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k (2 * T.card) := by
        intro T
        induction T using Finset.induction_on with
        | empty =>
          simp only [Finset.prod_empty, Finset.card_empty, mul_zero]
          exact MvPolynomial.isHomogeneous_one (Fin (r + 1)) k
        | insert a T ha ih =>
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
          have hsq : (linForm (cMap a)) ^ 2 ∈
              MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k 2 := by
            have := homog_pow (m := 2) (linForm_mem_homog1 (cMap a))
            simpa using this
          have hm := homog_mul hsq ih
          have hdeg : 2 + 2 * T.card = 2 * (T.card + 1) := by ring
          rwa [hdeg] at hm
      exact hprod S
    have hh_eval_p : MvPolynomial.eval p h = 1 := by
      simp only [h, map_prod, map_pow]
      apply Finset.prod_eq_one
      intro g hg
      have hg1 : g ≠ 1 := (Finset.mem_erase.mp hg).1
      simp [cMap, hg1, hcg_p g hg1]
    have hvanish : ∀ (A : MvPolynomial (Fin (r + 1)) k) (g : G), g ≠ 1 →
        MvPolynomial.eval p (linAct (ρ g).1 (A * h)) = 0 ∧
        ∀ i : Fin (r + 1), MvPolynomial.eval p (MvPolynomial.pderiv i (linAct (ρ g).1 (A * h))) = 0 := by
      intro A g hg1
      have hgS : g ∈ S := Finset.mem_erase.mpr ⟨hg1, Finset.mem_univ g⟩
      let R : MvPolynomial (Fin (r + 1)) k := ∏ g' ∈ S.erase g, (linForm (cMap g')) ^ 2
      have hh_split : h = (linForm (cMap g)) ^ 2 * R := (Finset.mul_prod_erase S _ hgS).symm
      let L : MvPolynomial (Fin (r + 1)) k := linAct (ρ g).1 (linForm (cMap g))
      have hL0 : MvPolynomial.eval p L = 0 := by
        rw [eval_linAct]
        simp [cMap, hg1, hcg_g g hg1]
      have hact : linAct (ρ g).1 (A * h) = L ^ 2 * linAct (ρ g).1 (A * R) := by
        rw [hh_split]
        have heq : A * ((linForm (cMap g)) ^ 2 * R) = (linForm (cMap g)) ^ 2 * (A * R) := by ring
        rw [heq]
        simp only [linAct, map_mul, map_pow, L]
      constructor
      · rw [hact, map_mul, map_pow, hL0]; simp
      · intro i
        rw [hact, eval_pderiv_mul, eval_pderiv_pow, map_pow, hL0]
        simp
    let rey : MvPolynomial (Fin (r + 1)) k → MvPolynomial (Fin (r + 1)) k :=
      fun F => ∑ g : G, linAct (ρ g).1 F
    have hrey_inv : ∀ F (h0 : G), linAct (ρ h0).1 (rey F) = rey F := by
      intro F h0
      simp only [rey, linAct, map_sum]
      have hstep : ∀ g : G, linAct (ρ h0).1 (linAct (ρ g).1 F) = linAct (ρ (g * h0)).1 F := by
        intro g
        rw [linAct_mul, map_mul]
        rfl
      simp_rw [show ∀ g : G,
        MvPolynomial.aeval (fun i => ∑ j : Fin (r + 1), MvPolynomial.C ((ρ h0).1 i j) * MvPolynomial.X j)
          (MvPolynomial.aeval (fun i => ∑ j : Fin (r + 1), MvPolynomial.C ((ρ g).1 i j) * MvPolynomial.X j) F) =
        linAct (ρ (g * h0)).1 F from hstep]
      exact Fintype.sum_equiv (Equiv.mulRight h0) _ _ (fun _ => rfl)
    have hrey_hom : ∀ F, F ∈ MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k d →
        rey F ∈ MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k d := by
      intro F hF
      apply Submodule.sum_mem
      intro g _
      exact linAct_mem_homog (ρ g).1 hF
    have hrey_eval : ∀ A, MvPolynomial.eval p (rey (A * h)) = MvPolynomial.eval p A := by
      intro A
      simp only [rey, map_sum]
      rw [Finset.sum_eq_single (1 : G)]
      · rw [map_one, show (1 : Matrix.GeneralLinearGroup (Fin (r + 1)) k).1 = 1 from rfl,
          linAct_one, map_mul, hh_eval_p, mul_one]
      · intro g _ hg1
        exact (hvanish A g hg1).1
      · intro h1; exact False.elim (h1 (Finset.mem_univ 1))
    have hrey_pderiv : ∀ A i,
        MvPolynomial.eval p (MvPolynomial.pderiv i (rey (A * h))) =
        MvPolynomial.eval p (MvPolynomial.pderiv i (A * h)) := by
      intro A i
      simp only [rey, map_sum]
      rw [Finset.sum_eq_single (1 : G)]
      · rw [map_one, show (1 : Matrix.GeneralLinearGroup (Fin (r + 1)) k).1 = 1 from rfl,
          linAct_one]
      · intro g _ hg1
        exact (hvanish A g hg1).2 i
      · intro h1; exact False.elim (h1 (Finset.mem_univ 1))
    have hex0 : ∃ i₀ : Fin (r + 1), p i₀ ≠ 0 := by
      by_contra h0; push Not at h0; exact hp (funext h0)
    rcases hex0 with ⟨i₀, hi₀⟩
    let l0 : MvPolynomial (Fin (r + 1)) k := MvPolynomial.C (p i₀)⁻¹ * MvPolynomial.X i₀
    have hl0_hom : l0 ∈ MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k 1 :=
      homog_C_mul _ (MvPolynomial.isHomogeneous_X k i₀)
    have hl0_eval : MvPolynomial.eval p l0 = 1 := by
      simp [l0, inv_mul_cancel₀ hi₀]
    let m : ℕ := d - (2 * Fintype.card G - 1)
    have hm_deg : m + 1 + 2 * S.card = d := by omega
    let F0 : MvPolynomial (Fin (r + 1)) k := l0 ^ (m + 1) * h
    have hF0_hom : F0 ∈ MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k d := by
      have hp1 := homog_pow (m := m + 1) hl0_hom
      rw [one_mul] at hp1
      have hmul := homog_mul hp1 hh_hom
      rwa [hm_deg] at hmul
    let f0 : MvPolynomial (Fin (r + 1)) k := rey F0
    have hf0_hom : f0 ∈ MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k d := hrey_hom F0 hF0_hom
    have hf0_eval : MvPolynomial.eval p f0 = 1 := by
      rw [show f0 = rey (l0 ^ (m + 1) * h) from rfl, hrey_eval, map_pow, hl0_eval, one_pow]
    let w0 : Fin (r + 1) → k := fun i => MvPolynomial.eval p (MvPolynomial.pderiv i f0)
    have hw0_dot : ∑ i : Fin (r + 1), w0 i * p i = (d : k) := by
      have heul := congrArg (MvPolynomial.eval p) (euler_identity hf0_hom)
      simp only [map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, hf0_eval, mul_one] at heul
      calc ∑ i : Fin (r + 1), w0 i * p i
          = ∑ i : Fin (r + 1), p i * MvPolynomial.eval p (MvPolynomial.pderiv i f0) := by
              apply Finset.sum_congr rfl; intro i _; simp only [w0]; ring
        _ = (d : k) := heul
    let α : k := (d : k)⁻¹ * ∑ j : Fin (r + 1), v j * p j
    let c : Fin (r + 1) → k := fun i => v i - α * w0 i
    have hc_eval : MvPolynomial.eval p (linForm c) = 0 := by
      rw [eval_linForm]
      have hsplit : ∑ i : Fin (r + 1), c i * p i =
          (∑ i : Fin (r + 1), v i * p i) - α * (∑ i : Fin (r + 1), w0 i * p i) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro i _; simp only [c]; ring
      rw [hsplit, hw0_dot]
      simp only [α]
      calc (∑ j : Fin (r + 1), v j * p j) - (d : k)⁻¹ * (∑ j : Fin (r + 1), v j * p j) * (d : k)
          = (∑ j : Fin (r + 1), v j * p j) * (1 - (d : k)⁻¹ * (d : k)) := by ring
        _ = (∑ j : Fin (r + 1), v j * p j) * (1 - 1) := by rw [inv_mul_cancel₀ hdk]
        _ = 0 := by ring
    let F1 : MvPolynomial (Fin (r + 1)) k := (linForm c * l0 ^ m) * h
    have hF1_hom : F1 ∈ MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k d := by
      have hp1 := homog_pow (m := m) hl0_hom
      rw [one_mul] at hp1
      have hmul := homog_mul (homog_mul (linForm_mem_homog1 c) hp1) hh_hom
      have hdeg : 1 + m + 2 * S.card = d := by omega
      rwa [hdeg] at hmul
    let f1 : MvPolynomial (Fin (r + 1)) k := rey F1
    have hf1_hom : f1 ∈ MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k d := hrey_hom F1 hF1_hom
    have hf1_pderiv : ∀ i : Fin (r + 1), MvPolynomial.eval p (MvPolynomial.pderiv i f1) = c i := by
      intro i
      rw [show f1 = rey ((linForm c * l0 ^ m) * h) from rfl, hrey_pderiv,
        mul_assoc, eval_pderiv_mul, hc_eval, zero_mul, zero_add,
        map_mul, map_pow, hl0_eval, one_pow, hh_eval_p, one_mul, one_mul,
        pderiv_linForm, MvPolynomial.eval_C]
    let f : MvPolynomial (Fin (r + 1)) k := f1 + MvPolynomial.C α * f0
    refine ⟨f, Submodule.add_mem _ hf1_hom (homog_C_mul α hf0_hom), ?_, ?_⟩
    · intro g
      simp only [f, linAct, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      rw [show MvPolynomial.aeval _ f1 = linAct (ρ g).1 f1 from rfl,
        show MvPolynomial.aeval _ f0 = linAct (ρ g).1 f0 from rfl,
        hrey_inv F1 g, hrey_inv F0 g]
    · intro i
      simp only [f, map_add, MvPolynomial.pderiv_C_mul, map_mul, MvPolynomial.eval_C,
        hf1_pderiv i]
      simp only [c, w0]
      ring
  · intro f hinv h0 g i
    have hfg : linAct (ρ g⁻¹).1 f = f := hinv g⁻¹
    have hp1 := congrArg (fun P => MvPolynomial.eval ((ρ g).1.mulVec p) (MvPolynomial.pderiv i P)) hfg
    rw [pderiv_linAct, map_sum] at hp1
    rw [← hp1]
    apply Finset.sum_eq_zero
    intro j _
    rw [map_mul, eval_linAct, Matrix.mulVec_mulVec]
    have hmul : (ρ g⁻¹).1 * (ρ g).1 = 1 := by
      have h1 : ρ g⁻¹ * ρ g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
      exact congrArg Units.val h1
    rw [hmul, Matrix.one_mulVec, h0 j, mul_zero]

/-! ### Part 4: Sharpness at orbifold fixed point of `ℤ/2ℤ` on `ℙ²` -/

private lemma orbifold_fixed_point_obstruction {k : Type*} [Field k] (h2 : (2 : k) ≠ 0)
    (f : MvPolynomial (Fin 3) k)
    (hinv : linAct (Matrix.of ![![(1 : k), 0, 0], ![0, -1, 0], ![0, 0, -1]]) f = f) :
    MvPolynomial.eval (![(1 : k), 0, 0]) (MvPolynomial.pderiv 1 f) = 0 ∧
    MvPolynomial.eval (![(1 : k), 0, 0]) (MvPolynomial.pderiv 2 f) = 0 := by
  let σ : Matrix (Fin 3) (Fin 3) k := Matrix.of ![![(1 : k), 0, 0], ![0, -1, 0], ![0, 0, -1]]
  let p0 : Fin 3 → k := ![1, 0, 0]
  have hinv' : linAct σ f = f := hinv
  have hfix : σ.mulVec p0 = p0 := by
    ext i; fin_cases i <;> simp [σ, p0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hneg : ∀ (i : Fin 3), (i = 1 ∨ i = 2) → MvPolynomial.eval p0 (MvPolynomial.pderiv i f) = 0 := by
    intro i hi
    have h1 := congrArg (fun P => MvPolynomial.eval p0 (MvPolynomial.pderiv i P)) hinv'
    rw [pderiv_linAct, map_sum] at h1
    simp only [map_mul, MvPolynomial.eval_C, eval_linAct, hfix] at h1
    rcases hi with rfl | rfl
    · simp [σ, Fin.sum_univ_three] at h1
      have h2x : (2 : k) * MvPolynomial.eval p0 (MvPolynomial.pderiv 1 f) = 0 := by
        calc (2 : k) * MvPolynomial.eval p0 (MvPolynomial.pderiv 1 f)
            = MvPolynomial.eval p0 (MvPolynomial.pderiv 1 f) -
                (-MvPolynomial.eval p0 (MvPolynomial.pderiv 1 f)) := by ring
          _ = MvPolynomial.eval p0 (MvPolynomial.pderiv 1 f) -
                MvPolynomial.eval p0 (MvPolynomial.pderiv 1 f) := by rw [h1]
          _ = 0 := sub_self _
      exact (mul_eq_zero.mp h2x).resolve_left h2
    · simp [σ, Fin.sum_univ_three] at h1
      have h2x : (2 : k) * MvPolynomial.eval p0 (MvPolynomial.pderiv 2 f) = 0 := by
        calc (2 : k) * MvPolynomial.eval p0 (MvPolynomial.pderiv 2 f)
            = MvPolynomial.eval p0 (MvPolynomial.pderiv 2 f) -
                (-MvPolynomial.eval p0 (MvPolynomial.pderiv 2 f)) := by ring
          _ = MvPolynomial.eval p0 (MvPolynomial.pderiv 2 f) -
                MvPolynomial.eval p0 (MvPolynomial.pderiv 2 f) := by rw [h1]
          _ = 0 := sub_self _
      exact (mul_eq_zero.mp h2x).resolve_left h2
  exact ⟨hneg 1 (Or.inl rfl), hneg 2 (Or.inr rfl)⟩

end OMA.P_mo_375294

theorem OMA.solution : type_of% @OMA.S_mo_375294.main := by
  refine ⟨?_, ⟨?_, ⟨?_, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩⟩,
    ?_, ?_⟩
  · intro k _ r d p hd1 hdk hp
    exact OMA.P_mo_375294.one_point_proj r d p hd1 hdk hp
  · intro k _ r n h2 hnr
    exact OMA.P_mo_375294.quadratic_exception r n h2 hnr
  · intro k _ r n hlt p
    exact OMA.P_mo_375294.quartic_sporadic_exception r n hlt p
  · intro k _ G _ _ r d ρ p hp hfree hd hdk
    exact OMA.P_mo_375294.quotient_one_point r d ρ p hp hfree hd hdk
  · intro k _ h2 f hinv
    exact OMA.P_mo_375294.orbifold_fixed_point_obstruction h2 f hinv
