import OMAStatements.S_mo_261948

open Polynomial

namespace OMA.ReverseSeries
variable {A : Type*} [CommRing A]

-- Read the first n+1 terms of a series in reverse order, as a polynomial.
private noncomputable def cut (n : ℕ) (s : PowerSeries A) : A[X] :=
  ∑ i ∈ Finset.range (n+1), monomial i (PowerSeries.coeff (n-i) s)

private theorem cut_coeff (n : ℕ) (s : PowerSeries A) (i : ℕ) :
    (cut n s).coeff i = if i ≤ n then PowerSeries.coeff (n-i) s else 0 := by
  simp [cut, finsetSum_coeff, coeff_monomial]

private theorem cut_mul (n : ℕ) (s r : PowerSeries A) :
    cut n (s*r) = ∑ j ∈ Finset.range (n+1), PowerSeries.coeff j s • cut (n-j) r := by
  ext i
  rw [cut_coeff, finsetSum_coeff]
  simp only [coeff_smul, cut_coeff, smul_eq_mul]
  split
  next hi =>
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun j k => PowerSeries.coeff j s * PowerSeries.coeff k r)]
    refine Eq.trans ?_ (Finset.sum_subset (Finset.range_mono
      (Nat.succ_le_succ (Nat.sub_le n i))) ?_)
    · apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      rw [if_pos (by omega : i ≤ n-j), show n-j-i = n-i-j by omega]
    · intro j hj2 hj
      rw [Finset.mem_range] at hj2
      rw [Finset.mem_range] at hj
      rw [if_neg (by omega : ¬ i ≤ n-j), mul_zero]
  next hi =>
    symm
    apply Finset.sum_eq_zero
    intro j _
    rw [if_neg (by omega : ¬ i ≤ n-j), mul_zero]

-- All cuts landing in a fixed A-submodule is an ideal condition on series.
private noncomputable def good (V : Submodule A A[X]) : Ideal (PowerSeries A) where
  carrier := {r | ∀ n, cut n r ∈ V}
  zero_mem' := by
    intro n
    have h : cut n (0 : PowerSeries A) = 0 := by ext; simp [cut_coeff]
    rw [h]
    exact V.zero_mem
  add_mem' := by
    intro a b ha hb n
    have h : cut n (a+b) = cut n a + cut n b := by
      ext i
      simp only [cut_coeff, coeff_add, map_add]
      split <;> simp
    rw [h]
    exact V.add_mem (ha n) (hb n)
  smul_mem' := by
    intro a r hr n
    rw [smul_eq_mul, cut_mul]
    exact V.sum_mem fun j _ => V.smul_mem _ (hr (n-j))

private noncomputable def revSeries (f : A[X]) : PowerSeries A :=
  PowerSeries.mk fun j => if j ≤ f.natDegree then f.coeff (f.natDegree-j) else 0

private theorem cut_rev (f : A[X]) (n : ℕ) (hn : f.natDegree ≤ n) :
    cut n (revSeries f) = X^(n-f.natDegree) * f := by
  ext i
  rw [cut_coeff, coeff_X_pow_mul']
  simp only [revSeries, PowerSeries.coeff_mk]
  split
  next hi =>
    by_cases h : n - f.natDegree ≤ i
    · rw [if_pos h, if_pos (by omega : n - i ≤ f.natDegree),
        show f.natDegree - (n-i) = i - (n-f.natDegree) by omega]
    · rw [if_neg h, if_neg (by omega : ¬ n - i ≤ f.natDegree)]
  next hi =>
    rw [if_pos (by omega : n - f.natDegree ≤ i), coeff_eq_zero_of_natDegree_lt (by omega)]

-- Finitely many reversed generators suffice. Their cuts are multiples
-- of the originals, up to a single bounded-degree A-module.
private theorem cover [IsNoetherianRing (PowerSeries A)] (I : Ideal A[X]) :
    ∃ (s : Set A[X]) (N : ℕ), s.Finite ∧ s ⊆ I ∧
      I.restrictScalars A ≤ (Ideal.span s).restrictScalars A ⊔ degreeLE A N := by
  classical
  let U := revSeries '' (I : Set A[X])
  obtain ⟨t, hsub, heq⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
    (R := PowerSeries A) U).mp (IsNoetherian.noetherian _)
  obtain ⟨s, hs, hsfin, him⟩ := t.finite_toSet.exists_subset_finite_image_eq
    (s := (I : Set A[X])) (f := revSeries) hsub
  obtain ⟨N, hN⟩ := span_le_degreeLE_of_finite hsfin
  let V := (Ideal.span s).restrictScalars A ⊔ degreeLE A N
  have incl : Submodule.span (PowerSeries A) U ≤ good V := by
    rw [heq, ← him]
    apply Submodule.span_le.mpr
    rintro _ ⟨f, hf, rfl⟩ n
    by_cases hn : f.natDegree ≤ n
    · rw [cut_rev f n hn]
      apply (le_sup_left : (Ideal.span s).restrictScalars A ≤ V)
      exact (Ideal.span s).mul_mem_left _ (Ideal.subset_span hf)
    · apply (le_sup_right : degreeLE A N ≤ V)
      have bound : f.natDegree ≤ N :=
        natDegree_le_iff_degree_le.mpr (mem_degreeLE.mp (hN (Submodule.subset_span hf)))
      apply mem_degreeLE.mpr
      apply (degree_le_iff_coeff_zero _ _).mpr
      intro i hi
      have : N < i := WithBot.coe_lt_coe.mp hi
      rw [cut_coeff, if_neg (by omega : ¬ i ≤ n)]
  refine ⟨s, N, hsfin, hs, ?_⟩
  intro f hf
  have rev_mem : revSeries f ∈ good V := incl (Submodule.subset_span ⟨f, hf, rfl⟩)
  have cut_mem : cut f.natDegree (revSeries f) ∈ V := rev_mem f.natDegree
  simpa only [cut_rev f _ le_rfl, Nat.sub_self, pow_zero, one_mul] using cut_mem

private theorem finite_ideal [IsNoetherianRing (PowerSeries A)] (I : Ideal A[X]) : I.FG := by
  classical
  let : IsNoetherianRing A := isNoetherianRing_of_surjective (PowerSeries A) A
    PowerSeries.constantCoeff (fun a => ⟨PowerSeries.C a, PowerSeries.constantCoeff_C a⟩)
  obtain ⟨s, N, hsfin, hs, hcover⟩ := cover I
  have hsmall : (degreeLE A N).FG := by
    rw [degreeLE_eq_span_X_pow]
    exact Submodule.fg_span (Finset.finite_toSet _)
  obtain ⟨t, htfin, ht⟩ := Submodule.fg_def.mp
    (hsmall.of_le (inf_le_right : I.restrictScalars A ⊓ degreeLE A N ≤ _))
  refine Submodule.fg_def.mpr ⟨s ∪ t, hsfin.union htfin, ?_⟩
  rw [Submodule.span_union]
  have hsi : Ideal.span s ≤ I := Ideal.span_le.mpr hs
  apply le_antisymm
  · refine sup_le hsi (Submodule.span_le.mpr ?_)
    intro f hf
    have ht' : f ∈ Submodule.span A t := Submodule.subset_span hf
    rw [ht] at ht'
    exact ht'.1
  · intro f hf
    obtain ⟨g, hg, r, hr, hgr⟩ := Submodule.mem_sup.mp (hcover hf)
    have hir : r ∈ I := by
      have h := I.sub_mem hf (hsi hg)
      rwa [← hgr, add_sub_cancel_left] at h
    have hrt : r ∈ Submodule.span A t := by rw [ht]; exact ⟨hir, hr⟩
    exact Submodule.mem_sup.mpr ⟨g, hg, r, Submodule.span_le_restrictScalars A A[X] t hrt, hgr⟩

end OMA.ReverseSeries

theorem OMA.solution : type_of% @OMA.S_mo_261948.main := by
  intro A _ h
  exact (isNoetherianRing_iff_ideal_fg _).mpr OMA.ReverseSeries.finite_ideal
