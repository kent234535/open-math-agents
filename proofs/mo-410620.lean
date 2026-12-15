import OMAStatements.S_mo_410620

/-!
# Proof of `mo-410620`: Prime-to-`p` `G`-Torsors over `𝔸¹_S` and the Artin–Schreier Obstruction
-/

namespace OMA.P_mo_410620

open OMA.S_mo_410620

/-! ### Helper Lemmas on Nilpotents and Geometric Sums -/

private lemma isNilpotent_zero {A : Type*} [CommRing A] : IsNilpotent (0 : A) :=
  ⟨1, pow_one 0⟩

private lemma isNilpotent_mul_left {A : Type*} [CommRing A] (a : A) {v : A}
    (hv : IsNilpotent v) : IsNilpotent (a * v) := by
  rcases hv with ⟨N, hN⟩
  exact ⟨N, by rw [mul_pow, hN, mul_zero]⟩

private lemma isNilpotent_neg {A : Type*} [CommRing A] {v : A}
    (hv : IsNilpotent v) : IsNilpotent (-v) := by
  have h : -v = (-1 : A) * v := by simp
  rw [h]
  exact isNilpotent_mul_left (-1) hv

private lemma mul_add_pow_eq_zero {A : Type*} [CommRing A] (a b : A) :
    ∀ (k : ℕ) (c : A), (∀ i j : ℕ, i + j = k → c * a ^ i * b ^ j = 0) →
      c * (a + b) ^ k = 0
  | 0, c, h => by
    have h0 := h 0 0 rfl
    simpa using h0
  | k + 1, c, h => by
    have hstep : c * (a + b) ^ (k + 1) = (c * a) * (a + b) ^ k + (c * b) * (a + b) ^ k := by
      rw [pow_succ, mul_add, mul_add]
      congr 1
      · rw [mul_comm ((a + b) ^ k) a, ← mul_assoc]
      · rw [mul_comm ((a + b) ^ k) b, ← mul_assoc]
    rw [hstep]
    have h1 : (c * a) * (a + b) ^ k = 0 :=
      mul_add_pow_eq_zero a b k (c * a) fun i j hij => by
        have h' := h (i + 1) j (by omega)
        calc
          c * a * a ^ i * b ^ j = c * a ^ (i + 1) * b ^ j := by
            rw [pow_succ, mul_comm (a ^ i) a, ← mul_assoc]
          _ = 0 := h'
    have h2 : (c * b) * (a + b) ^ k = 0 :=
      mul_add_pow_eq_zero a b k (c * b) fun i j hij => by
        have h' := h i (j + 1) (by omega)
        calc
          c * b * a ^ i * b ^ j = c * a ^ i * b ^ (j + 1) := by
            rw [pow_succ, mul_assoc c b (a ^ i), mul_comm b (a ^ i), ← mul_assoc,
              mul_assoc (c * a ^ i) b (b ^ j), mul_comm b (b ^ j)]
          _ = 0 := h'
    rw [h1, h2, add_zero]

private lemma isNilpotent_add {A : Type*} [CommRing A] {a b : A}
    (ha : IsNilpotent a) (hb : IsNilpotent b) : IsNilpotent (a + b) := by
  rcases ha with ⟨m, hm⟩
  rcases hb with ⟨n, hn⟩
  refine ⟨m + n, ?_⟩
  have h := mul_add_pow_eq_zero a b (m + n) 1 fun i j hij => by
    by_cases him : m ≤ i
    · have hai : a ^ i = 0 := by
        rw [← Nat.add_sub_of_le him, pow_add, hm, zero_mul]
      rw [hai, mul_zero, zero_mul]
    · have hjn : n ≤ j := by omega
      have hbj : b ^ j = 0 := by
        rw [← Nat.add_sub_of_le hjn, pow_add, hn, zero_mul]
      rw [hbj, mul_zero]
  simpa using h

private def geomSum {A : Type*} [CommRing A] (x : A) : ℕ → A
  | 0 => 0
  | N + 1 => geomSum x N + x ^ N

private lemma one_sub_mul_geomSum {A : Type*} [CommRing A] (x : A) :
    ∀ N : ℕ, (1 - x) * geomSum x N = 1 - x ^ N
  | 0 => by simp [geomSum]
  | N + 1 => by
    rw [geomSum, mul_add, one_sub_mul_geomSum x N, sub_mul, one_mul, pow_succ',
      ← add_sub_assoc, sub_add_cancel]

private lemma isUnit_one_sub_of_isNilpotent {A : Type*} [CommRing A] {x : A}
    (hx : IsNilpotent x) : IsUnit (1 - x) := by
  rcases hx with ⟨N, hN⟩
  refine ⟨⟨1 - x, geomSum x N, ?_, ?_⟩, rfl⟩
  · rw [one_sub_mul_geomSum, hN, sub_zero]
  · rw [mul_comm, one_sub_mul_geomSum, hN, sub_zero]

private lemma isUnit_add_of_isUnit_of_isNilpotent {A : Type*} [CommRing A] {u v : A}
    (hu : IsUnit u) (hv : IsNilpotent v) : IsUnit (u + v) := by
  rcases hu with ⟨u', rfl⟩
  have hnil : IsNilpotent (-(u'⁻¹.val * v)) :=
    isNilpotent_neg (isNilpotent_mul_left u'⁻¹.val hv)
  have h1 : IsUnit (1 - -(u'⁻¹.val * v)) := isUnit_one_sub_of_isNilpotent hnil
  have heq : (u' : A) + v = (u' : A) * (1 - -(u'⁻¹.val * v)) := by
    rw [sub_neg_eq_add, mul_add, mul_one, ← mul_assoc, Units.mul_inv, one_mul]
  rw [heq]
  exact u'.isUnit.mul h1

/-! ### Part 1: Units of `R[T]` Have Unit Constant Term and Nilpotent Higher Coefficients -/

private lemma lead_pow_mul_coeff_eq_zero {R : Type*} [CommRing R]
    {f g : Polynomial R} (hfg : f * g = 1) {d : ℕ} (hd : f.natDegree = d + 1) :
    ∀ r : ℕ, r ≤ g.natDegree → (f.coeff (d + 1)) ^ (r + 1) * g.coeff (g.natDegree - r) = 0 := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro hr
    set e := g.natDegree
    have hcoeff0 : (f * g).coeff (d + 1 + (e - r)) = 0 := by
      rw [hfg, Polynomial.coeff_one]
      simp
    have hmul0 : (f.coeff (d + 1)) ^ r * (f * g).coeff (d + 1 + (e - r)) = 0 := by
      rw [hcoeff0, mul_zero]
    rw [Polynomial.coeff_mul, Finset.mul_sum] at hmul0
    have hmem : (d + 1, e - r) ∈ Finset.antidiagonal (d + 1 + (e - r)) :=
      Finset.mem_antidiagonal.mpr rfl
    have hsingle :
        (∑ p ∈ Finset.antidiagonal (d + 1 + (e - r)),
          (f.coeff (d + 1)) ^ r * (f.coeff p.1 * g.coeff p.2)) =
        (f.coeff (d + 1)) ^ r * (f.coeff (d + 1) * g.coeff (e - r)) := by
      rw [Finset.sum_eq_single (d + 1, e - r)]
      · intro p hp hne
        have hsum : p.1 + p.2 = d + 1 + (e - r) := Finset.mem_antidiagonal.mp hp
        by_cases hgt : d + 1 < p.1
        · have hf0 : f.coeff p.1 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          rw [hf0, zero_mul, mul_zero]
        · have hlt : p.1 < d + 1 := by
            by_contra hge
            have hp1 : p.1 = d + 1 := by omega
            have hp2 : p.2 = e - r := by omega
            exact hne (Prod.ext hp1 hp2)
          by_cases hp2e : e < p.2
          · have hg0 : g.coeff p.2 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hp2e
            rw [hg0, mul_zero, mul_zero]
          · set r' := e - p.2
            have hr' : r' < r := by omega
            have hr'e : r' ≤ e := by omega
            have hp2eq : e - r' = p.2 := by omega
            have hih := ih r' hr' hr'e
            rw [hp2eq] at hih
            have hpow : (f.coeff (d + 1)) ^ r * g.coeff p.2 = 0 := by
              have hle : r' + 1 ≤ r := by omega
              rw [← Nat.add_sub_of_le hle, pow_add, mul_comm ((f.coeff (d + 1)) ^ (r' + 1)),
                mul_assoc, hih, mul_zero]
            calc
              (f.coeff (d + 1)) ^ r * (f.coeff p.1 * g.coeff p.2) =
                  f.coeff p.1 * ((f.coeff (d + 1)) ^ r * g.coeff p.2) := by
                rw [← mul_assoc, mul_comm ((f.coeff (d + 1)) ^ r) (f.coeff p.1), mul_assoc]
              _ = 0 := by rw [hpow, mul_zero]
      · intro habs
        exact False.elim (habs hmem)
    rw [hsingle, ← mul_assoc, ← pow_succ] at hmul0
    exact hmul0

private lemma isNilpotent_monomial {R : Type*} [CommRing R] (k : ℕ) {a : R}
    (ha : IsNilpotent a) : IsNilpotent (Polynomial.monomial k a) := by
  rcases ha with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  rw [Polynomial.monomial_pow, hN, Polynomial.monomial_zero_right]

private lemma poly_unit_higher_coeffs_nilpotent {R : Type*} [CommRing R] :
    ∀ (d : ℕ) (f : Polynomial R), f.natDegree ≤ d → IsUnit f →
      ∀ k : ℕ, 1 ≤ k → IsNilpotent (f.coeff k)
  | 0, f, hd, _, k, hk => by
    have h0 : f.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [h0]
    exact isNilpotent_zero
  | d + 1, f, hd, hf, k, hk => by
    by_cases hle : f.natDegree ≤ d
    · exact poly_unit_higher_coeffs_nilpotent d f hle hf k hk
    · have hdeg : f.natDegree = d + 1 := by omega
      rcases hf with ⟨u, hu⟩
      have hfg : f * u.inv = 1 := by rw [← hu]; exact u.val_inv
      have hlead_g0 : (f.coeff (d + 1)) ^ (u.inv.natDegree + 1) * u.inv.coeff 0 = 0 := by
        have h := lead_pow_mul_coeff_eq_zero hfg hdeg u.inv.natDegree le_rfl
        simpa [Nat.sub_self] using h
      have hfg0 : f.coeff 0 * u.inv.coeff 0 = 1 := by
        have h := congrArg (fun p : Polynomial R => p.coeff 0) hfg
        rw [Polynomial.mul_coeff_zero, Polynomial.coeff_one_zero] at h
        exact h
      have hlead_nil : IsNilpotent (f.coeff (d + 1)) := by
        refine ⟨u.inv.natDegree + 1, ?_⟩
        calc
          (f.coeff (d + 1)) ^ (u.inv.natDegree + 1) =
              (f.coeff (d + 1)) ^ (u.inv.natDegree + 1) * (u.inv.coeff 0 * f.coeff 0) := by
            rw [mul_comm (u.inv.coeff 0) (f.coeff 0), hfg0, mul_one]
          _ = ((f.coeff (d + 1)) ^ (u.inv.natDegree + 1) * u.inv.coeff 0) * f.coeff 0 := by
            rw [mul_assoc]
          _ = 0 := by rw [hlead_g0, zero_mul]
      let f' : Polynomial R := f - Polynomial.monomial (d + 1) (f.coeff (d + 1))
      have hf'_unit : IsUnit f' := by
        have hnil : IsNilpotent (-Polynomial.monomial (d + 1) (f.coeff (d + 1))) :=
          isNilpotent_neg (isNilpotent_monomial (d + 1) hlead_nil)
        have hf'_eq : f' = f + (-Polynomial.monomial (d + 1) (f.coeff (d + 1))) := sub_eq_add_neg _ _
        rw [hf'_eq]
        exact isUnit_add_of_isUnit_of_isNilpotent ⟨u, hu⟩ hnil
      have hf'_zero : ∀ m : ℕ, d < m → f'.coeff m = 0 := by
        intro m hm
        simp only [f', Polynomial.coeff_sub, Polynomial.coeff_monomial]
        by_cases hmd : m = d + 1
        · subst hmd; simp
        · have hgt : f.natDegree < m := by omega
          have hne : d + 1 ≠ m := Ne.symm hmd
          simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, hne]
      have hf'_deg : f'.natDegree ≤ d := by
        by_contra h
        have hne : f' ≠ 0 := by intro h0; rw [h0] at h; simp at h
        have hlead : f'.coeff f'.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
        exact hlead (hf'_zero f'.natDegree (by omega))
      by_cases hkd : k = d + 1
      · subst hkd; exact hlead_nil
      · have heq : f'.coeff k = f.coeff k := by
          simp only [f', Polynomial.coeff_sub, Polynomial.coeff_monomial]
          have hne : d + 1 ≠ k := Ne.symm hkd
          simp [hne]
        rw [← heq]
        exact poly_unit_higher_coeffs_nilpotent d f' hf'_deg hf'_unit k hk

private lemma poly_unit_coeff {R : Type} [CommRing R] (u : (Polynomial R)ˣ) :
    IsUnit (u.val.coeff 0) ∧ ∀ k : ℕ, 1 ≤ k → IsNilpotent (u.val.coeff k) := by
  refine ⟨?_, poly_unit_higher_coeffs_nilpotent u.val.natDegree u.val le_rfl u.isUnit⟩
  have h1 : u.val.coeff 0 * u.inv.coeff 0 = 1 := by
    have h := congrArg (fun p : Polynomial R => p.coeff 0) u.val_inv
    rw [Polynomial.mul_coeff_zero, Polynomial.coeff_one_zero] at h
    exact h
  refine ⟨⟨u.val.coeff 0, u.inv.coeff 0, h1, by rw [mul_comm, h1]⟩, rfl⟩

/-! ### Part 2: Hensel–Newton `n`-th Root Lifting for Nilpotent Perturbations -/

private lemma add_pow_taylor_quad {A : Type*} [CommRing A] :
    ∀ (n : ℕ) (a b : A), ∃ r : A, (a + b) ^ n = a ^ n + (n : A) * a ^ (n - 1) * b + r * b ^ 2
  | 0, a, b => ⟨0, by simp⟩
  | 1, a, b => ⟨0, by simp⟩
  | n + 2, a, b => by
    rcases add_pow_taylor_quad (n + 1) a b with ⟨r, hr⟩
    refine ⟨((n + 1 : ℕ) : A) * a ^ n + r * (a + b), ?_⟩
    have hsub : n + 1 - 1 = n := rfl
    rw [hsub] at hr
    have hsub2 : n + 2 - 1 = n + 1 := rfl
    rw [hsub2, pow_succ (a + b) (n + 1), hr]
    push_cast
    have h1 : a ^ (n + 1) * a = a ^ (n + 2) := (pow_succ a (n + 1)).symm
    have h2 : ((n : A) + 1) * a ^ n * b * a = ((n : A) + 1) * a ^ (n + 1) * b := by
      rw [mul_assoc (((n : A) + 1) * a ^ n) b a, mul_comm b a, ← mul_assoc,
        mul_assoc ((n : A) + 1) (a ^ n) a, ← pow_succ a n]
    have h3 : ((n : A) + 1) * a ^ n * b * b = ((n : A) + 1) * a ^ n * b ^ 2 := by
      rw [mul_assoc (((n : A) + 1) * a ^ n) b b, ← sq]
    have h4 : r * b ^ 2 * (a + b) = r * (a + b) * b ^ 2 := by
      rw [mul_assoc r (b ^ 2) (a + b), mul_comm (b ^ 2) (a + b), ← mul_assoc]
    have h5 : a ^ (n + 1) * b + ((n : A) + 1) * a ^ (n + 1) * b =
        ((n : A) + 2) * a ^ (n + 1) * b := by
      calc
        a ^ (n + 1) * b + ((n : A) + 1) * a ^ (n + 1) * b =
            ((1 : A) + ((n : A) + 1)) * (a ^ (n + 1) * b) := by
          rw [add_mul (1 : A), one_mul, ← mul_assoc]
        _ = ((n : A) + 2) * a ^ (n + 1) * b := by
          rw [← mul_assoc, add_comm (1 : A), add_assoc, one_add_one_eq_two]
    rw [add_mul, add_mul, mul_add (a ^ (n + 1)), mul_add (((n : A) + 1) * a ^ n * b),
      h1, h2, h3, h4, add_mul (((n : A) + 1) * a ^ n) (r * (a + b)) (b ^ 2)]
    rw [add_assoc (a ^ (n + 2)) (a ^ (n + 1) * b), ← add_assoc (a ^ (n + 1) * b), h5,
      ← add_assoc (a ^ (n + 2)), add_assoc (a ^ (n + 2) + ((n : A) + 2) * a ^ (n + 1) * b)]

private lemma newton_lift_step {A : Type*} [CommRing A] {n : ℕ} (hn : IsUnit (n : A))
    {v : A} (hv : IsNilpotent v) :
    ∀ k : ℕ, ∃ y : A, IsUnit y ∧ ∃ q : A, y ^ n - (1 + v) = q * v ^ (2 ^ k)
  | 0 => ⟨1, isUnit_one, -1, by simp⟩
  | k + 1 => by
    rcases newton_lift_step hn hv k with ⟨y, hy, q, hq⟩
    have hderiv_unit : IsUnit ((n : A) * y ^ (n - 1)) := hn.mul (hy.pow (n - 1))
    rcases hderiv_unit with ⟨du, hdu⟩
    let δ : A := -((du⁻¹).val) * (q * v ^ (2 ^ k))
    have hδ_nil : IsNilpotent δ := by
      have hvpow : IsNilpotent (v ^ (2 ^ k)) := by
        rcases hv with ⟨N, hN⟩
        exact ⟨N, by rw [← pow_mul, mul_comm, pow_mul, hN, zero_pow (by positivity)]⟩
      exact isNilpotent_mul_left (-((du⁻¹).val) * q) hvpow |> fun h => by
        simpa [δ, mul_assoc] using h
    have hy'_unit : IsUnit (y + δ) := isUnit_add_of_isUnit_of_isNilpotent hy hδ_nil
    rcases add_pow_taylor_quad n y δ with ⟨r, hr⟩
    have hcancel : (n : A) * y ^ (n - 1) * δ = -(q * v ^ (2 ^ k)) := by
      rw [← hdu]
      dsimp [δ]
      rw [neg_mul, mul_neg, ← mul_assoc, Units.mul_inv, one_mul]
    have hpow2 : (v ^ (2 ^ k)) ^ 2 = v ^ (2 ^ (k + 1)) := by
      rw [← pow_mul, pow_succ]
    refine ⟨y + δ, hy'_unit, r * (-((du⁻¹).val) * q) ^ 2, ?_⟩
    calc
      (y + δ) ^ n - (1 + v) =
          (y ^ n - (1 + v)) + (n : A) * y ^ (n - 1) * δ + r * δ ^ 2 := by
        rw [hr, add_sub_right_comm, add_sub_right_comm]
      _ = q * v ^ (2 ^ k) + -(q * v ^ (2 ^ k)) + r * δ ^ 2 := by
        rw [hq, hcancel]
      _ = r * δ ^ 2 := by rw [add_neg_cancel, zero_add]
      _ = r * (-((du⁻¹).val) * q) ^ 2 * v ^ (2 ^ (k + 1)) := by
        dsimp [δ]
        rw [← mul_assoc (-((du⁻¹).val)) q, mul_pow, hpow2, ← mul_assoc]

private lemma lt_two_pow (N : ℕ) : N ≤ 2 ^ N := by
  induction N with
  | zero => decide
  | succ N ih =>
    rw [pow_succ]
    have hpos : 1 ≤ 2 ^ N := Nat.one_le_pow N 2 (by decide)
    omega

private lemma exists_nth_root_one_add_nilpotent {A : Type} [CommRing A] {n : ℕ}
    (_ : 1 ≤ n) (hn : IsUnit (n : A)) {v : A} (hv : IsNilpotent v) :
    ∃ y : A, IsUnit y ∧ y ^ n = 1 + v := by
  rcases hv with ⟨N, hN⟩
  rcases newton_lift_step hn ⟨N, hN⟩ N with ⟨y, hy, q, hq⟩
  have hvpow : v ^ (2 ^ N) = 0 := by
    have hle : N ≤ 2 ^ N := lt_two_pow N
    rw [← Nat.add_sub_of_le hle, pow_add, hN, zero_mul]
  rw [hvpow, mul_zero] at hq
  exact ⟨y, hy, sub_eq_zero.mp hq⟩

/-! ### Part 3: Triviality of Kummer `μ_n`-Torsors over `𝔸¹_R` -/

private lemma poly_nilpotent_of_coeffs {R : Type*} [CommRing R] (v : Polynomial R) :
    ∀ (m : ℕ), (∀ k : ℕ, k < m → IsNilpotent (v.coeff k)) →
      IsNilpotent (∑ k ∈ Finset.range m, Polynomial.monomial k (v.coeff k))
  | 0, _ => by simp
  | m + 1, h => by
    rw [Finset.sum_range_succ]
    exact isNilpotent_add
      (poly_nilpotent_of_coeffs v m fun k hk => h k (Nat.lt_succ_of_lt hk))
      (isNilpotent_monomial m (h m (Nat.lt_succ_self m)))

private lemma poly_eq_sum_range_monomial {R : Type*} [CommRing R] (v : Polynomial R) :
    v = ∑ k ∈ Finset.range (v.natDegree + 1), Polynomial.monomial k (v.coeff k) := by
  ext j
  rw [Polynomial.finsetSum_coeff]
  by_cases hj : j < v.natDegree + 1
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      simp [Polynomial.coeff_monomial, hkj]
    · intro habs
      exact False.elim (habs (Finset.mem_range.mpr hj))
  · have h0 : v.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [h0]
    symm
    refine Finset.sum_eq_zero fun k hk => ?_
    have hkj : k ≠ j := by
      have hk' := Finset.mem_range.mp hk
      omega
    simp [Polynomial.coeff_monomial, hkj]

private lemma kummer_trivial_over_A1 {R : Type} [CommRing R] {n : ℕ}
    (hn1 : 1 ≤ n) (hn : IsUnit (n : R))
    (hroot : ∀ r : R, IsUnit r → ∃ c : R, c ^ n = r) (u : (Polynomial R)ˣ) :
    ∃ w : (Polynomial R)ˣ, w ^ n = u := by
  rcases poly_unit_coeff u with ⟨hu0, hunil⟩
  rcases hroot (u.val.coeff 0) hu0 with ⟨c, hc⟩
  have hc_unit : IsUnit c := by
    have hcn : IsUnit (c ^ n) := hc ▸ hu0
    have h1 : c ^ n = c * c ^ (n - 1) := by
      cases n with
      | zero => omega
      | succ m => exact pow_succ' c m
    rw [h1] at hcn
    exact isUnit_of_mul_isUnit_left hcn
  rcases hc_unit with ⟨cu, hcu⟩
  let v : Polynomial R := Polynomial.C (cu⁻¹.val ^ n) * u.val - 1
  have hv_coeff : ∀ k : ℕ, IsNilpotent (v.coeff k) := by
    intro k
    cases k with
    | zero =>
      have hv0 : v.coeff 0 = 0 := by
        simp only [v, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_one_zero]
        rw [← hc, ← hcu, ← mul_pow, Units.inv_mul, one_pow, sub_self]
      rw [hv0]
      exact isNilpotent_zero
    | succ k =>
      have hvk : v.coeff (k + 1) = cu⁻¹.val ^ n * u.val.coeff (k + 1) := by
        simp only [v, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_one]
        simp
      rw [hvk]
      exact isNilpotent_mul_left _ (hunil (k + 1) (Nat.succ_le_succ (Nat.zero_le k)))
  have hv_nil : IsNilpotent v := by
    rw [poly_eq_sum_range_monomial v]
    exact poly_nilpotent_of_coeffs v (v.natDegree + 1) fun k _ => hv_coeff k
  have hn_poly : IsUnit (n : Polynomial R) := by
    have heq : (n : Polynomial R) = Polynomial.C (n : R) := by simp
    rw [heq]
    exact hn.map Polynomial.C
  rcases exists_nth_root_one_add_nilpotent hn1 hn_poly hv_nil with ⟨y, hy, hyn⟩
  have hw_unit : IsUnit (Polynomial.C c * y) := (hcu ▸ cu.isUnit).map Polynomial.C |>.mul hy
  rcases hw_unit with ⟨w, hw⟩
  refine ⟨w, ?_⟩
  apply Units.ext
  change w.val ^ n = u.val
  rw [hw, mul_pow, ← Polynomial.C_pow, hyn]
  have h1v : 1 + v = Polynomial.C (cu⁻¹.val ^ n) * u.val := by
    dsimp [v]
    rw [add_sub_cancel]
  rw [h1v, ← mul_assoc, ← Polynomial.C_mul, ← hcu, ← mul_pow, Units.mul_inv, one_pow,
    Polynomial.C_1, one_mul]

/-! ### Part 4: Sharpness via the Artin–Schreier Torsor in Characteristic `p` -/

private lemma succ_mul_choose_eq :
    ∀ (n k : ℕ), (n + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1)
  | 0, 0 => rfl
  | 0, k + 1 => by simp [Nat.choose_eq_zero_of_lt]
  | n + 1, 0 => by simp
  | n + 1, k + 1 => by
    have ih1 := succ_mul_choose_eq n k
    have ih2 := succ_mul_choose_eq n (k + 1)
    calc
      (n + 1 + 1) * (n + 1).choose (k + 1) =
          (n + 1) * (n + 1).choose (k + 1) + (n + 1).choose (k + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      _ = (n + 1) * (n.choose k + n.choose (k + 1)) + (n + 1).choose (k + 1) := by
        rw [Nat.choose_succ_succ]
      _ = (n + 1) * n.choose k + (n + 1).choose (k + 1) + (n + 1) * n.choose (k + 1) := by
        rw [Nat.mul_add]; omega
      _ = (n + 1).choose (k + 1) * (k + 1) + (n + 1).choose (k + 1) +
            (n + 1).choose (k + 1 + 1) * (k + 1 + 1) := by
        rw [ih1, ih2]
      _ = ((n + 1).choose (k + 1) + (n + 1).choose (k + 1 + 1)) * (k + 1 + 1) := by
        rw [Nat.add_mul, Nat.mul_add ((n + 1).choose (k + 1)) (k + 1) 1, Nat.mul_one]
      _ = (n + 1 + 1).choose (k + 1 + 1) * (k + 1 + 1) := by
        rw [Nat.choose_succ_succ (n + 1) (k + 1)]

private lemma add_one_pow_char {R : Type*} [CommRing R] {p : ℕ} (hp : Nat.Prime p)
    [CharP R p] (x : R) : (x + 1) ^ p = x ^ p + 1 := by
  have hbin : (x + 1) ^ p = ∑ k ∈ Finset.range (p + 1), (p.choose k : R) * x ^ k := by
    have h := (Commute.all x (1 : R)).add_pow p
    simpa [mul_comm] using h
  have hmid : ∑ k ∈ Finset.range (p - 1), (p.choose (k + 1) : R) * x ^ (k + 1) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    have hmul_eq : p * (p - 1).choose k = p.choose (k + 1) * (k + 1) := by
      have h := succ_mul_choose_eq (p - 1) k
      have hps : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
      rwa [hps] at h
    have hdvd_mul : p ∣ p.choose (k + 1) * (k + 1) := ⟨(p - 1).choose k, hmul_eq.symm⟩
    have hndvd : ¬ p ∣ (k + 1) := Nat.not_dvd_of_pos_of_lt (Nat.succ_pos k) (by omega)
    have hdvd : p ∣ p.choose (k + 1) := (hp.dvd_mul.mp hdvd_mul).resolve_right hndvd
    rcases hdvd with ⟨m, hm⟩
    have hcast : (p.choose (k + 1) : R) = 0 := by
      rw [hm, Nat.cast_mul, CharP.cast_eq_zero R p, zero_mul]
    rw [hcast, zero_mul]
  have hpsub : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
  have hsplit :
      (∑ k ∈ Finset.range p, (p.choose k : R) * x ^ k) =
      (∑ k ∈ Finset.range (p - 1), (p.choose (k + 1) : R) * x ^ (k + 1)) + 1 := by
    have h1 : (∑ k ∈ Finset.range (p - 1 + 1), (p.choose k : R) * x ^ k) =
        (∑ k ∈ Finset.range (p - 1), (p.choose (k + 1) : R) * x ^ (k + 1)) + 1 := by
      rw [Finset.sum_range_succ']
      simp
    rwa [hpsub] at h1
  rw [hbin, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul,
    hsplit, hmid, zero_add, add_comm]

private lemma add_nat_pow_char {R : Type*} [CommRing R] {p : ℕ} (hp : Nat.Prime p)
    [CharP R p] (x : R) : ∀ a : ℕ, (x + (a : R)) ^ p = x ^ p + (a : R)
  | 0 => by simp
  | a + 1 => by
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, add_one_pow_char hp, add_nat_pow_char hp x a,
      add_assoc]

private lemma artinSchreier_counterexample {p : ℕ} (hp : Nat.Prime p)
    {k : Type} [CommRing k] [IsDomain k] [CharP k p] :
    Polynomial.derivative (artinSchreierPoly k p) = -1 ∧
    (∀ (f : Polynomial k) (a : ℕ),
      (f + Polynomial.C (a : k)) ^ p - (f + Polynomial.C (a : k)) = f ^ p - f) ∧
    (∀ f : Polynomial k, f ^ p - f ≠ Polynomial.X) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp [artinSchreierPoly]
    rw [Polynomial.derivative_sub, Polynomial.derivative_sub, Polynomial.derivative_pow,
      Polynomial.derivative_X, Polynomial.derivative_C]
    have hp0 : (p : Polynomial k) = 0 := CharP.cast_eq_zero (Polynomial k) p
    rw [hp0, Polynomial.C_0, zero_mul, zero_mul, zero_sub, sub_zero]
  · intro f a
    have hca : Polynomial.C (a : k) = (a : Polynomial k) := by simp
    rw [hca, add_nat_pow_char hp f a, add_sub_add_right_eq_sub]
  · intro f hf
    by_cases hd : f.natDegree = 0
    · have h0 : (f ^ p - f).natDegree = 0 := by
        have hle : (f ^ p - f).natDegree ≤ 0 := by
          refine le_trans (Polynomial.natDegree_sub_le (f ^ p) f) ?_
          rw [Polynomial.natDegree_pow, hd, mul_zero, max_self]
        exact Nat.eq_zero_of_le_zero hle
      have hx : (Polynomial.X : Polynomial k).natDegree = 1 := Polynomial.natDegree_X
      rw [hf, hx] at h0
      omega
    · have hpos : 1 ≤ f.natDegree := Nat.pos_of_ne_zero hd
      have hp2 : 2 ≤ p := hp.two_le
      have hlt : f.natDegree < (f ^ p).natDegree := by
        rw [Polynomial.natDegree_pow]
        have hmul : 2 * f.natDegree ≤ p * f.natDegree := Nat.mul_le_mul_right f.natDegree hp2
        omega
      have hdeg : (f ^ p - f).natDegree = p * f.natDegree := by
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_pow]
      have hx : (Polynomial.X : Polynomial k).natDegree = 1 := Polynomial.natDegree_X
      rw [hf, hx] at hdeg
      have hge2 : 2 ≤ p * f.natDegree := by
        have h1 : 2 * 1 ≤ 2 * f.natDegree := Nat.mul_le_mul_left 2 hpos
        have h2 : 2 * f.natDegree ≤ p * f.natDegree := Nat.mul_le_mul_right f.natDegree hp2
        omega
      omega

/-! ### Part 5: Homotopy Invariance of `π_1^{ét,(p')}` Implies Triviality of `G`-Torsors -/

private def conjHomBy {P G : Type*} [Group P] [Group G] (g : G) (ψ : P →* G) : P →* G where
  toFun x := g * ψ x * g⁻¹
  map_one' := by simp
  map_mul' x y := by
    rw [map_mul]
    simp [mul_assoc]

private lemma primeToP_homotopy_invariance_torsors {p : ℕ} {P₁ P₀ : Type}
    [Group P₁] [Group P₀] {f : P₁ →* P₀} (hf : PrimeToPHomotopyEquiv p f)
    (G : Type) [Group G] [Fintype G] (hcop : Nat.Coprime p (Fintype.card G)) :
    Function.Bijective (pullbackConjHom (G := G) f) ∧
    (Subsingleton P₀ → Subsingleton (ConjHom P₁ G)) := by
  have hbij := hf G hcop
  have hpull_bij : Function.Bijective (pullbackConjHom (G := G) f) := by
    refine ⟨?_, ?_⟩
    · intro q₁ q₂ hq
      refine Quotient.inductionOn₂ q₁ q₂ (fun ψ₁ ψ₂ h => ?_) hq
      have hrel : conjRel P₁ G (ψ₁.comp f) (ψ₂.comp f) := Quotient.exact h
      rcases hrel with ⟨g, hg⟩
      have hcomp : ψ₂.comp f = (conjHomBy g ψ₁).comp f := by
        ext x
        exact hg x
      have heq : ψ₂ = conjHomBy g ψ₁ := hbij.1 hcomp
      apply Quotient.sound
      refine ⟨g, fun y => ?_⟩
      exact congrArg (fun φ : P₀ →* G => φ y) heq
    · intro q
      refine Quotient.inductionOn q fun φ => ?_
      rcases hbij.2 φ with ⟨ψ, hψ⟩
      have hψ' : ψ.comp f = φ := hψ
      exact ⟨Quotient.mk (conjSetoid P₀ G) ψ,
        by change Quotient.mk (conjSetoid P₁ G) (ψ.comp f) = _; rw [hψ']⟩
  refine ⟨hpull_bij, fun hsub => ?_⟩
  have h0 : Subsingleton (ConjHom P₀ G) := by
    refine ⟨fun a b => Quotient.inductionOn₂ a b fun ψ₁ ψ₂ => ?_⟩
    have heq : ψ₁ = ψ₂ := by
      ext y
      have hy : y = 1 := @Subsingleton.elim P₀ hsub y 1
      rw [hy, map_one, map_one]
    rw [heq]
  refine ⟨fun a b => ?_⟩
  rcases hpull_bij.2 a with ⟨a₀, rfl⟩
  rcases hpull_bij.2 b with ⟨b₀, rfl⟩
  rw [@Subsingleton.elim (ConjHom P₀ G) h0 a₀ b₀]

end OMA.P_mo_410620

theorem OMA.solution : type_of% @OMA.S_mo_410620.main :=
  ⟨OMA.P_mo_410620.poly_unit_coeff,
    OMA.P_mo_410620.exists_nth_root_one_add_nilpotent,
    OMA.P_mo_410620.kummer_trivial_over_A1,
    OMA.P_mo_410620.artinSchreier_counterexample,
    OMA.P_mo_410620.primeToP_homotopy_invariance_torsors⟩
