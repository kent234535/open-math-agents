import OMAStatements.S_mo_200527

/-!
# Proof for MO 200527: On equations defining space curves
-/

open OMA.S_mo_200527

namespace OMA.P_mo_200527

private lemma part1_principal {R : Type} [CommRing R] (P Q A B : R) :
    let F := A * P + B * Q
    let q := Ideal.Quotient.mk (Ideal.span ({F} : Set R))
    F ∈ Ideal.span ({P, Q} : Set R) ∧
    (IsUnit A → Ideal.map q (Ideal.span ({P, Q} : Set R)) = Ideal.span ({q Q} : Set _)) ∧
    (IsUnit B → Ideal.map q (Ideal.span ({P, Q} : Set R)) = Ideal.span ({q P} : Set _)) := by
  dsimp only
  set F : R := A * P + B * Q
  set q := Ideal.Quotient.mk (Ideal.span ({F} : Set R))
  have hP : P ∈ Ideal.span ({P, Q} : Set R) := Ideal.subset_span (Set.mem_insert P _)
  have hQ : Q ∈ Ideal.span ({P, Q} : Set R) :=
    Ideal.subset_span (Set.mem_insert_of_mem P (Set.mem_singleton Q))
  have hqF : q F = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton F))
  have hrel : q A * q P + q B * q Q = 0 := by
    simpa [F, map_add, map_mul] using hqF
  refine ⟨Ideal.add_mem _ (Ideal.mul_mem_left _ A hP) (Ideal.mul_mem_left _ B hQ), ?_, ?_⟩
  · rintro ⟨u, rfl⟩
    have hqP : q P = -(q (↑u⁻¹ : R) * q B) * q Q := by
      have h1 : q (↑u : R) * q P = -(q B * q Q) := eq_neg_of_add_eq_zero_left hrel
      calc q P = q (↑u⁻¹ * ↑u : R) * q P := by rw [Units.inv_mul, map_one, one_mul]
        _ = q (↑u⁻¹ : R) * (q (↑u : R) * q P) := by rw [map_mul, mul_assoc]
        _ = q (↑u⁻¹ : R) * -(q B * q Q) := by rw [h1]
        _ = -(q (↑u⁻¹ : R) * q B) * q Q := by ring
    refine le_antisymm ?_ ?_
    · rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
      rintro x (hx | hx)
      · rw [hx]
        change q P ∈ Ideal.span ({q Q} : Set _)
        rw [hqP]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
      · rw [Set.mem_singleton_iff.mp hx]
        exact Ideal.subset_span rfl
    · rw [Ideal.span_le]
      rintro x hx
      rw [Set.mem_singleton_iff.mp hx]
      exact Ideal.mem_map_of_mem q hQ
  · rintro ⟨u, rfl⟩
    have hqQ : q Q = -(q (↑u⁻¹ : R) * q A) * q P := by
      have h1 : q (↑u : R) * q Q = -(q A * q P) := eq_neg_of_add_eq_zero_right hrel
      calc q Q = q (↑u⁻¹ * ↑u : R) * q Q := by rw [Units.inv_mul, map_one, one_mul]
        _ = q (↑u⁻¹ : R) * (q (↑u : R) * q Q) := by rw [map_mul, mul_assoc]
        _ = q (↑u⁻¹ : R) * -(q A * q P) := by rw [h1]
        _ = -(q (↑u⁻¹ : R) * q A) * q P := by ring
    refine le_antisymm ?_ ?_
    · rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
      rintro x (hx | hx)
      · rw [hx]
        exact Ideal.subset_span rfl
      · rw [Set.mem_singleton_iff.mp hx]
        change q Q ∈ Ideal.span ({q P} : Set _)
        rw [hqQ]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    · rw [Ideal.span_le]
      rintro x hx
      rw [Set.mem_singleton_iff.mp hx]
      exact Ideal.mem_map_of_mem q hP

private lemma coeff_mul_X_pow_eq_zero {σ : Type*} [DecidableEq σ] {k : Type*} [CommRing k]
    (i : σ) (c : ℕ) (r : MvPolynomial σ k) (m : σ →₀ ℕ) (hm : m i < c) :
    MvPolynomial.coeff m (r * MvPolynomial.X i ^ c) = 0 := by
  rw [MvPolynomial.coeff_mul, MvPolynomial.X_pow_eq_monomial]
  refine Finset.sum_eq_zero ?_
  intro x hx
  rw [MvPolynomial.coeff_monomial]
  split_ifs with h
  · exfalso
    have hadd := Finset.mem_antidiagonal.mp hx
    have hmi : m i = x.1 i + x.2 i := by rw [← hadd]; rfl
    rw [← h, Finsupp.single_eq_same] at hmi
    omega
  · simp

private lemma coeff_add_single_mul_X_pow {σ : Type*} {k : Type*} [CommRing k]
    (i : σ) (c : ℕ) (r : MvPolynomial σ k) (m : σ →₀ ℕ) :
    MvPolynomial.coeff (m + Finsupp.single i c) (r * MvPolynomial.X i ^ c) =
      MvPolynomial.coeff m r := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_mul_monomial, mul_one]

private lemma dvd_X_pow_of_coeff_eq_zero {σ : Type*} [DecidableEq σ] {k : Type*} [CommRing k]
    (i : σ) (c : ℕ) (r : MvPolynomial σ k)
    (hr : ∀ m : σ →₀ ℕ, m i < c → MvPolynomial.coeff m r = 0) :
    MvPolynomial.X i ^ c ∣ r := by
  rw [r.as_sum]
  refine Finset.dvd_sum ?_
  intro m hm
  have hmc : c ≤ m i := by
    by_contra hlt
    exact (MvPolynomial.mem_support_iff.mp hm) (hr m (Nat.lt_of_not_ge hlt))
  refine ⟨MvPolynomial.monomial (m - Finsupp.single i c) (MvPolynomial.coeff m r), ?_⟩
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul]
  have hmeq : Finsupp.single i c + (m - Finsupp.single i c) = m := by
    ext j
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    by_cases hj : i = j
    · subst hj
      rw [if_pos rfl]
      omega
    · rw [if_neg hj, Nat.sub_zero, zero_add]
  rw [hmeq]

private lemma not_isReduced_curveIdeal {k : Type} [Field k] (a b : ℕ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (h : 2 ≤ a ∨ 2 ≤ b) :
    ¬ IsReduced (MvPolynomial (Fin 4) k ⧸ curveIdeal (k := k) a b) := by
  intro hred
  have hcoeff_zero : ∀ p ∈ curveIdeal (k := k) a b, ∀ m : Fin 4 →₀ ℕ,
      m 0 < a → m 1 < b → MvPolynomial.coeff m p = 0 := by
    intro p hp m hm0 hm1
    rcases Ideal.mem_span_pair.mp hp with ⟨r, s, rfl⟩
    rw [MvPolynomial.coeff_add, coeff_mul_X_pow_eq_zero 0 a r m hm0,
      coeff_mul_X_pow_eq_zero 1 b s m hm1, add_zero]
  rcases h with ha2 | hb2
  · have hnil : IsNilpotent (Ideal.Quotient.mk (curveIdeal (k := k) a b) (MvPolynomial.X 0)) := by
      refine ⟨a, ?_⟩
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_insert _ _)
    have hzero : Ideal.Quotient.mk (curveIdeal (k := k) a b) (MvPolynomial.X 0) = 0 :=
      hred.eq_zero _ hnil
    have hmem : (MvPolynomial.X 0 : MvPolynomial (Fin 4) k) ∈ curveIdeal (k := k) a b :=
      Ideal.Quotient.eq_zero_iff_mem.mp hzero
    have h0 := hcoeff_zero _ hmem (Finsupp.single 0 1)
      (by simp; omega) (by simp; omega)
    rw [MvPolynomial.coeff_X] at h0
    simp at h0
  · have hnil : IsNilpotent (Ideal.Quotient.mk (curveIdeal (k := k) a b) (MvPolynomial.X 1)) := by
      refine ⟨b, ?_⟩
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have hzero : Ideal.Quotient.mk (curveIdeal (k := k) a b) (MvPolynomial.X 1) = 0 :=
      hred.eq_zero _ hnil
    have hmem : (MvPolynomial.X 1 : MvPolynomial (Fin 4) k) ∈ curveIdeal (k := k) a b :=
      Ideal.Quotient.eq_zero_iff_mem.mp hzero
    have h0 := hcoeff_zero _ hmem (Finsupp.single 1 1)
      (by simp; omega) (by simp; omega)
    rw [MvPolynomial.coeff_X] at h0
    simp at h0

private lemma nonZeroDivisor_chart2 {k : Type} [Field k] (a b n : ℕ) :
    let f : MvPolynomial (Fin 3) k :=
      MvPolynomial.X 1 ^ b + MvPolynomial.X 0 ^ a * MvPolynomial.X 2 ^ (n - a)
    Ideal.Quotient.mk (Ideal.span ({f} : Set (MvPolynomial (Fin 3) k))) (MvPolynomial.X 0 ^ a) ∈
      nonZeroDivisors (MvPolynomial (Fin 3) k ⧸ Ideal.span ({f} : Set (MvPolynomial (Fin 3) k))) := by
  dsimp only
  set f : MvPolynomial (Fin 3) k :=
    MvPolynomial.X 1 ^ b + MvPolynomial.X 0 ^ a * MvPolynomial.X 2 ^ (n - a)
  rw [mem_nonZeroDivisors_iff]
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx
    rcases hx with ⟨r, hr⟩
    have hr_coeff : ∀ m : Fin 3 →₀ ℕ, m 0 < a → MvPolynomial.coeff m r = 0 := by
      intro m hm0
      have hLHS : MvPolynomial.coeff (m + Finsupp.single 1 b) (MvPolynomial.X 0 ^ a * h) = 0 := by
        rw [mul_comm]
        exact coeff_mul_X_pow_eq_zero 0 a h _ (by simp [hm0])
      have hRHS : MvPolynomial.coeff (m + Finsupp.single 1 b) (f * r) = MvPolynomial.coeff m r := by
        have hrew : f * r = r * MvPolynomial.X 1 ^ b +
            (r * MvPolynomial.X 2 ^ (n - a)) * MvPolynomial.X 0 ^ a := by
          simp only [f]; ring
        rw [hrew, MvPolynomial.coeff_add, coeff_add_single_mul_X_pow 1 b r m,
          coeff_mul_X_pow_eq_zero 0 a _ _ (by simp [hm0]), add_zero]
      rw [← hRHS, ← hr, hLHS]
    rcases dvd_X_pow_of_coeff_eq_zero 0 a r hr_coeff with ⟨r', hr'⟩
    have hcancel : MvPolynomial.X 0 ^ a * h = MvPolynomial.X 0 ^ a * (f * r') := by
      rw [hr, hr']; ring
    have hX0 : (MvPolynomial.X 0 ^ a : MvPolynomial (Fin 3) k) ≠ 0 :=
      pow_ne_zero a (MvPolynomial.X_ne_zero 0)
    have hh : h = f * r' := mul_left_cancel₀ hX0 hcancel
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨r', hh⟩
  · intro x hx
    obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx
    rcases hx with ⟨r, hr⟩
    have hr_coeff : ∀ m : Fin 3 →₀ ℕ, m 0 < a → MvPolynomial.coeff m r = 0 := by
      intro m hm0
      have hLHS : MvPolynomial.coeff (m + Finsupp.single 1 b) (h * MvPolynomial.X 0 ^ a) = 0 :=
        coeff_mul_X_pow_eq_zero 0 a h _ (by simp [hm0])
      have hRHS : MvPolynomial.coeff (m + Finsupp.single 1 b) (f * r) = MvPolynomial.coeff m r := by
        have hrew : f * r = r * MvPolynomial.X 1 ^ b +
            (r * MvPolynomial.X 2 ^ (n - a)) * MvPolynomial.X 0 ^ a := by
          simp only [f]; ring
        rw [hrew, MvPolynomial.coeff_add, coeff_add_single_mul_X_pow 1 b r m,
          coeff_mul_X_pow_eq_zero 0 a _ _ (by simp [hm0]), add_zero]
      rw [← hRHS, ← hr, hLHS]
    rcases dvd_X_pow_of_coeff_eq_zero 0 a r hr_coeff with ⟨r', hr'⟩
    have hcancel : h * MvPolynomial.X 0 ^ a = (f * r') * MvPolynomial.X 0 ^ a := by
      rw [hr, hr']; ring
    have hX0 : (MvPolynomial.X 0 ^ a : MvPolynomial (Fin 3) k) ≠ 0 :=
      pow_ne_zero a (MvPolynomial.X_ne_zero 0)
    have hh : h = f * r' := mul_right_cancel₀ hX0 hcancel
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨r', hh⟩

private lemma nonZeroDivisor_chart3 {k : Type} [Field k] (a b n : ℕ) :
    let f : MvPolynomial (Fin 3) k :=
      MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ (n - b) + MvPolynomial.X 0 ^ a
    Ideal.Quotient.mk (Ideal.span ({f} : Set (MvPolynomial (Fin 3) k))) (MvPolynomial.X 1 ^ b) ∈
      nonZeroDivisors (MvPolynomial (Fin 3) k ⧸ Ideal.span ({f} : Set (MvPolynomial (Fin 3) k))) := by
  dsimp only
  set f : MvPolynomial (Fin 3) k :=
    MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ (n - b) + MvPolynomial.X 0 ^ a
  rw [mem_nonZeroDivisors_iff]
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx
    rcases hx with ⟨r, hr⟩
    have hr_coeff : ∀ m : Fin 3 →₀ ℕ, m 1 < b → MvPolynomial.coeff m r = 0 := by
      intro m hm1
      have hLHS : MvPolynomial.coeff (m + Finsupp.single 0 a) (MvPolynomial.X 1 ^ b * h) = 0 := by
        rw [mul_comm]
        exact coeff_mul_X_pow_eq_zero 1 b h _ (by simp [hm1])
      have hRHS : MvPolynomial.coeff (m + Finsupp.single 0 a) (f * r) = MvPolynomial.coeff m r := by
        have hrew : f * r = (r * MvPolynomial.X 2 ^ (n - b)) * MvPolynomial.X 1 ^ b +
            r * MvPolynomial.X 0 ^ a := by
          simp only [f]; ring
        rw [hrew, MvPolynomial.coeff_add, coeff_mul_X_pow_eq_zero 1 b _ _ (by simp [hm1]),
          coeff_add_single_mul_X_pow 0 a r m, zero_add]
      rw [← hRHS, ← hr, hLHS]
    rcases dvd_X_pow_of_coeff_eq_zero 1 b r hr_coeff with ⟨r', hr'⟩
    have hcancel : MvPolynomial.X 1 ^ b * h = MvPolynomial.X 1 ^ b * (f * r') := by
      rw [hr, hr']; ring
    have hX1 : (MvPolynomial.X 1 ^ b : MvPolynomial (Fin 3) k) ≠ 0 :=
      pow_ne_zero b (MvPolynomial.X_ne_zero 1)
    have hh : h = f * r' := mul_left_cancel₀ hX1 hcancel
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨r', hh⟩
  · intro x hx
    obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx
    rcases hx with ⟨r, hr⟩
    have hr_coeff : ∀ m : Fin 3 →₀ ℕ, m 1 < b → MvPolynomial.coeff m r = 0 := by
      intro m hm1
      have hLHS : MvPolynomial.coeff (m + Finsupp.single 0 a) (h * MvPolynomial.X 1 ^ b) = 0 :=
        coeff_mul_X_pow_eq_zero 1 b h _ (by simp [hm1])
      have hRHS : MvPolynomial.coeff (m + Finsupp.single 0 a) (f * r) = MvPolynomial.coeff m r := by
        have hrew : f * r = (r * MvPolynomial.X 2 ^ (n - b)) * MvPolynomial.X 1 ^ b +
            r * MvPolynomial.X 0 ^ a := by
          simp only [f]; ring
        rw [hrew, MvPolynomial.coeff_add, coeff_mul_X_pow_eq_zero 1 b _ _ (by simp [hm1]),
          coeff_add_single_mul_X_pow 0 a r m, zero_add]
      rw [← hRHS, ← hr, hLHS]
    rcases dvd_X_pow_of_coeff_eq_zero 1 b r hr_coeff with ⟨r', hr'⟩
    have hcancel : h * MvPolynomial.X 1 ^ b = (f * r') * MvPolynomial.X 1 ^ b := by
      rw [hr, hr']; ring
    have hX1 : (MvPolynomial.X 1 ^ b : MvPolynomial (Fin 3) k) ≠ 0 :=
      pow_ne_zero b (MvPolynomial.X_ne_zero 1)
    have hh : h = f * r' := mul_right_cancel₀ hX1 hcancel
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨r', hh⟩

private lemma ideal_map_eq_of_eq {R : Type} [CommRing R] {f f' : R} {I : Ideal R} {g : R}
    (hf : f = f')
    (h : Ideal.map (Ideal.Quotient.mk (Ideal.span ({f} : Set R))) I =
      Ideal.span ({Ideal.Quotient.mk (Ideal.span ({f} : Set R)) g} : Set _)) :
    Ideal.map (Ideal.Quotient.mk (Ideal.span ({f'} : Set R))) I =
      Ideal.span ({Ideal.Quotient.mk (Ideal.span ({f'} : Set R)) g} : Set _) := by
  subst hf; exact h

private lemma cartier_chart_of_eq {k : Type} [CommRing k]
    {f f' : MvPolynomial (Fin 3) k} {J J' : Ideal (MvPolynomial (Fin 3) k)}
    (hf : f = f') (hJ : J = J')
    (h : ∃ g ∈ nonZeroDivisors (MvPolynomial (Fin 3) k ⧸
        Ideal.span ({f'} : Set (MvPolynomial (Fin 3) k))),
      Ideal.map (Ideal.Quotient.mk (Ideal.span ({f'} : Set (MvPolynomial (Fin 3) k)))) J' =
        Ideal.span ({g} : Set _)) :
    ∃ g ∈ nonZeroDivisors (MvPolynomial (Fin 3) k ⧸
        Ideal.span ({f} : Set (MvPolynomial (Fin 3) k))),
      Ideal.map (Ideal.Quotient.mk (Ideal.span ({f} : Set (MvPolynomial (Fin 3) k)))) J =
        Ideal.span ({g} : Set _) := by
  subst hf; subst hJ; exact h

private lemma effective_cartier_curve {k : Type} [Field k] (a b n : ℕ) :
    IsEffectiveCartierOnHypersurface (curveIdeal (k := k) a b)
      (hypersurfacePoly (k := k) a b n) := by
  intro i
  fin_cases i
  · -- Chart i = 0 (x = 1): dehomog 0 (X 0 ^ a) = 1
    refine ⟨1, one_mem (nonZeroDivisors _), ?_⟩
    rw [Ideal.span_singleton_one, Ideal.eq_top_iff_one]
    have hX0 : (MvPolynomial.X 0 ^ a : MvPolynomial (Fin 4) k) ∈ curveIdeal (k := k) a b :=
      Ideal.subset_span (Set.mem_insert _ _)
    have h1 : dehomog (k := k) 0 (MvPolynomial.X 0 ^ a) = 1 := by
      simp [dehomog]
    have hmem := Ideal.mem_map_of_mem
      (Ideal.Quotient.mk (Ideal.span ({dehomog (k := k) 0 (hypersurfacePoly a b n)} : Set _)))
      (Ideal.mem_map_of_mem (dehomog (k := k) 0) hX0)
    rwa [h1, map_one] at hmem
  · -- Chart i = 1 (y = 1): dehomog 1 (X 1 ^ b) = 1
    refine ⟨1, one_mem (nonZeroDivisors _), ?_⟩
    rw [Ideal.span_singleton_one, Ideal.eq_top_iff_one]
    have hX1 : (MvPolynomial.X 1 ^ b : MvPolynomial (Fin 4) k) ∈ curveIdeal (k := k) a b :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have h1 : dehomog (k := k) 1 (MvPolynomial.X 1 ^ b) = 1 := by
      simp [dehomog]
    have hmem := Ideal.mem_map_of_mem
      (Ideal.Quotient.mk (Ideal.span ({dehomog (k := k) 1 (hypersurfacePoly a b n)} : Set _)))
      (Ideal.mem_map_of_mem (dehomog (k := k) 1) hX1)
    rwa [h1, map_one] at hmem
  · -- Chart i = 2 (z = 1)
    have h20 : (Fin.insertNth (2 : Fin 4) (1 : MvPolynomial (Fin 3) k) MvPolynomial.X :
        Fin 4 → MvPolynomial (Fin 3) k) 0 = MvPolynomial.X 0 := by
      have h : (0 : Fin 4) = (2 : Fin 4).succAbove 0 := by decide
      rw [h, Fin.insertNth_apply_succAbove]
    have h21 : (Fin.insertNth (2 : Fin 4) (1 : MvPolynomial (Fin 3) k) MvPolynomial.X :
        Fin 4 → MvPolynomial (Fin 3) k) 1 = MvPolynomial.X 1 := by
      have h : (1 : Fin 4) = (2 : Fin 4).succAbove 1 := by decide
      rw [h, Fin.insertNth_apply_succAbove]
    have h23 : (Fin.insertNth (2 : Fin 4) (1 : MvPolynomial (Fin 3) k) MvPolynomial.X :
        Fin 4 → MvPolynomial (Fin 3) k) 3 = MvPolynomial.X 2 := by
      have h : (3 : Fin 4) = (2 : Fin 4).succAbove 2 := by decide
      rw [h, Fin.insertNth_apply_succAbove]
    have hf : dehomog (k := k) ⟨2, by decide⟩ (hypersurfacePoly a b n) =
        MvPolynomial.X 1 ^ b + MvPolynomial.X 0 ^ a * MvPolynomial.X 2 ^ (n - a) := by
      change dehomog (k := k) 2 (hypersurfacePoly a b n) = _
      simp [dehomog, hypersurfacePoly, h20, h21, h23]
    have hI : Ideal.map (dehomog (k := k) ⟨2, by decide⟩) (curveIdeal (k := k) a b) =
        Ideal.span ({MvPolynomial.X 1 ^ b, MvPolynomial.X 0 ^ a} : Set (MvPolynomial (Fin 3) k)) := by
      change Ideal.map (dehomog (k := k) 2) (curveIdeal (k := k) a b) = _
      rw [curveIdeal, Ideal.map_span]
      congr 1
      ext p
      simp [dehomog, h20, h21, eq_comm, or_comm]
    dsimp only
    refine cartier_chart_of_eq hf hI ?_
    refine ⟨Ideal.Quotient.mk _ (MvPolynomial.X 0 ^ a), nonZeroDivisor_chart2 a b n, ?_⟩
    have hpart := (part1_principal (R := MvPolynomial (Fin 3) k)
      (MvPolynomial.X 1 ^ b) (MvPolynomial.X 0 ^ a) 1 (MvPolynomial.X 2 ^ (n - a))).2.1 isUnit_one
    have hfeq : (1 : MvPolynomial (Fin 3) k) * MvPolynomial.X 1 ^ b +
        MvPolynomial.X 2 ^ (n - a) * MvPolynomial.X 0 ^ a =
        MvPolynomial.X 1 ^ b + MvPolynomial.X 0 ^ a * MvPolynomial.X 2 ^ (n - a) := by ring
    exact ideal_map_eq_of_eq hfeq hpart
  · -- Chart i = 3 (w = 1)
    have h30 : (Fin.insertNth (3 : Fin 4) (1 : MvPolynomial (Fin 3) k) MvPolynomial.X :
        Fin 4 → MvPolynomial (Fin 3) k) 0 = MvPolynomial.X 0 := by
      have h : (0 : Fin 4) = (3 : Fin 4).succAbove 0 := by decide
      rw [h, Fin.insertNth_apply_succAbove]
    have h31 : (Fin.insertNth (3 : Fin 4) (1 : MvPolynomial (Fin 3) k) MvPolynomial.X :
        Fin 4 → MvPolynomial (Fin 3) k) 1 = MvPolynomial.X 1 := by
      have h : (1 : Fin 4) = (3 : Fin 4).succAbove 1 := by decide
      rw [h, Fin.insertNth_apply_succAbove]
    have h32 : (Fin.insertNth (3 : Fin 4) (1 : MvPolynomial (Fin 3) k) MvPolynomial.X :
        Fin 4 → MvPolynomial (Fin 3) k) 2 = MvPolynomial.X 2 := by
      have h : (2 : Fin 4) = (3 : Fin 4).succAbove 2 := by decide
      rw [h, Fin.insertNth_apply_succAbove]
    have hf : dehomog (k := k) ⟨3, by decide⟩ (hypersurfacePoly a b n) =
        MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ (n - b) + MvPolynomial.X 0 ^ a := by
      change dehomog (k := k) 3 (hypersurfacePoly a b n) = _
      simp [dehomog, hypersurfacePoly, h30, h31, h32]
    have hI : Ideal.map (dehomog (k := k) ⟨3, by decide⟩) (curveIdeal (k := k) a b) =
        Ideal.span ({MvPolynomial.X 1 ^ b, MvPolynomial.X 0 ^ a} : Set (MvPolynomial (Fin 3) k)) := by
      change Ideal.map (dehomog (k := k) 3) (curveIdeal (k := k) a b) = _
      rw [curveIdeal, Ideal.map_span]
      congr 1
      ext p
      simp [dehomog, h30, h31, eq_comm, or_comm]
    dsimp only
    refine cartier_chart_of_eq hf hI ?_
    refine ⟨Ideal.Quotient.mk _ (MvPolynomial.X 1 ^ b), nonZeroDivisor_chart3 a b n, ?_⟩
    have hpart := (part1_principal (R := MvPolynomial (Fin 3) k)
      (MvPolynomial.X 1 ^ b) (MvPolynomial.X 0 ^ a) (MvPolynomial.X 2 ^ (n - b)) 1).2.2 isUnit_one
    have hfeq : MvPolynomial.X 2 ^ (n - b) * MvPolynomial.X 1 ^ b +
        (1 : MvPolynomial (Fin 3) k) * MvPolynomial.X 0 ^ a =
        MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ (n - b) + MvPolynomial.X 0 ^ a := by ring
    exact ideal_map_eq_of_eq hfeq hpart

private lemma two_mul_sum_range_int (m : ℕ) :
    2 * ∑ i ∈ Finset.range m, (i : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private lemma part3_hilb (a b t : ℕ) (ht : a + b ≤ t + 2) :
    (2 * hilbCount a b t : ℤ) =
      2 * (a : ℤ) * b * t + (a : ℤ) * b * (4 - a - b) := by
  have hsum : (hilbCount a b t : ℤ) =
      ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, ((t : ℤ) + 1 - (i : ℤ) - (j : ℤ)) := by
    unfold hilbCount
    push_cast
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    have hi' : i < a := Finset.mem_range.mp hi
    have hj' : j < b := Finset.mem_range.mp hj
    have hij : i + j ≤ t := by omega
    rw [if_pos hij]
    omega
  rw [hsum]
  have hinner : ∀ i : ℕ,
      ∑ j ∈ Finset.range b, ((t : ℤ) + 1 - (i : ℤ) - (j : ℤ)) =
        (b : ℤ) * ((t : ℤ) + 1 - (i : ℤ)) - ∑ j ∈ Finset.range b, (j : ℤ) := by
    intro i
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  simp_rw [hinner]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have houter : ∑ i ∈ Finset.range a, (b : ℤ) * ((t : ℤ) + 1 - (i : ℤ)) =
      (b : ℤ) * ((a : ℤ) * ((t : ℤ) + 1) - ∑ i ∈ Finset.range a, (i : ℤ)) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [houter]
  have hA := two_mul_sum_range_int a
  have hB := two_mul_sum_range_int b
  calc 2 * ((b : ℤ) * ((a : ℤ) * ((t : ℤ) + 1) - ∑ i ∈ Finset.range a, (i : ℤ)) -
        (a : ℤ) * ∑ j ∈ Finset.range b, (j : ℤ))
      = 2 * (a : ℤ) * (b : ℤ) * ((t : ℤ) + 1) -
        (b : ℤ) * (2 * ∑ i ∈ Finset.range a, (i : ℤ)) -
        (a : ℤ) * (2 * ∑ j ∈ Finset.range b, (j : ℤ)) := by ring
    _ = 2 * (a : ℤ) * (b : ℤ) * ((t : ℤ) + 1) -
        (b : ℤ) * ((a : ℤ) * ((a : ℤ) - 1)) -
        (a : ℤ) * ((b : ℤ) * ((b : ℤ) - 1)) := by rw [hA, hB]
    _ = 2 * (a : ℤ) * b * t + (a : ℤ) * b * (4 - a - b) := by ring

end OMA.P_mo_200527

theorem OMA.solution : type_of% @OMA.S_mo_200527.main := by
  refine ⟨fun P Q A B => OMA.P_mo_200527.part1_principal P Q A B, ?_, ?_⟩
  · intro k _ a b ha hb
    refine ⟨OMA.P_mo_200527.not_isReduced_curveIdeal a b ha hb, ?_⟩
    intro n hn
    have han : a ≤ n := le_trans (le_max_left a b) hn
    have hbn : b ≤ n := le_trans (le_max_right a b) hn
    refine ⟨?_, ?_, ?_, OMA.P_mo_200527.effective_cartier_curve a b n⟩
    · exact Ideal.add_mem _
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _)))
    · have h1 : (MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ (n - b) :
          MvPolynomial (Fin 4) k).IsHomogeneous n := by
        simpa [Nat.add_sub_of_le hbn] using
          ((MvPolynomial.isHomogeneous_X k (1 : Fin 4)).pow b).mul
            ((MvPolynomial.isHomogeneous_X k (2 : Fin 4)).pow (n - b))
      have h2 : (MvPolynomial.X 0 ^ a * MvPolynomial.X 3 ^ (n - a) :
          MvPolynomial (Fin 4) k).IsHomogeneous n := by
        simpa [Nat.add_sub_of_le han] using
          ((MvPolynomial.isHomogeneous_X k (0 : Fin 4)).pow a).mul
            ((MvPolynomial.isHomogeneous_X k (3 : Fin 4)).pow (n - a))
      exact h1.add h2
    · intro hzero
      have hcoeff := congr_arg
        (MvPolynomial.coeff (Finsupp.single (1 : Fin 4) b + Finsupp.single (2 : Fin 4) (n - b)))
        hzero
      rw [hypersurfacePoly, MvPolynomial.coeff_add, MvPolynomial.coeff_zero] at hcoeff
      have hc1 : MvPolynomial.coeff
          (Finsupp.single (1 : Fin 4) b + Finsupp.single (2 : Fin 4) (n - b))
          (MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ (n - b) : MvPolynomial (Fin 4) k) = 1 := by
        rw [OMA.P_mo_200527.coeff_add_single_mul_X_pow 2 (n - b), MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.coeff_monomial, if_pos rfl]
      have hc2 : MvPolynomial.coeff
          (Finsupp.single (1 : Fin 4) b + Finsupp.single (2 : Fin 4) (n - b))
          (MvPolynomial.X 0 ^ a * MvPolynomial.X 3 ^ (n - a) : MvPolynomial (Fin 4) k) = 0 := by
        rw [mul_comm]
        exact OMA.P_mo_200527.coeff_mul_X_pow_eq_zero 0 a _ _ (by simp; omega)
      rw [hc1, hc2, add_zero] at hcoeff
      exact one_ne_zero hcoeff
  · intro a b
    refine ⟨fun t ht => OMA.P_mo_200527.part3_hilb a b t ht, fun n => by ring⟩
