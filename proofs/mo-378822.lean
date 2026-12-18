import OMAStatements.S_mo_378822
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Proof of mo-378822: Loeb Measures, Nonstandard Hulls, and Ross's Lifting Theorem

We prove `OMA.S_mo_378822.main` in four self-contained parts:
1. Countable saturation of `UltraProd` along `hyperfilter ℕ`, compactness of the internal algebra,
   Carathéodory measurability and `σ`-additivity of the Loeb probability measure `μ_L`, and
   internal-set approximation of every Loeb-measurable set.
2. Banach completeness (`CompleteSpace V.Hull`) of the nonstandard hull `V̂ = Fin(V) / V_0`.
3. Ross's lifting theorem for arbitrary and bounded Loeb-measurable (`AEStronglyMeasurable`)
   functions `f : Ω → V̂`, via lifting simple approximations and `Nat.findGreatest` diagonalization.
4. Isometric embedding `E → ^*Ê` and characterization of surjectivity by `FiniteDimensional ℝ E`.
-/

namespace OMA.P_mo_378822

open Filter MeasureTheory ArchimedeanClass Topology
open OMA.S_mo_378822
open OMA.S_mo_378822.InternalProbSpace
open OMA.S_mo_378822.InternalNormedSpace

/-! ### Common Ultrafilter & Hyperreal Helpers -/

private lemma eventually_ge_hyperfilter (k : ℕ) :
    ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), k ≤ n := by
  have hle : (hyperfilter ℕ : Filter ℕ) ≤ cofinite := hyperfilter_le_cofinite
  exact hle (Filter.eventually_cofinite.mpr ((Set.finite_lt_nat k).subset fun n hn => by
    change ¬ (k ≤ n) at hn
    exact Nat.lt_of_not_ge hn))

private lemma hyperreal_ofSeq_nonneg_of_forall {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) :
    (0 : Hyperreal) ≤ Hyperreal.ofSeq f :=
  (Hyperreal.ofSeq_le_ofSeq).mpr (Eventually.of_forall hf)

private lemma hyperreal_ofSeq_le_ofReal {f : ℕ → ℝ} {c : ℝ}
    (hf : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), f n ≤ c) :
    Hyperreal.ofSeq f ≤ ofRealOrderRingHom c :=
  (Hyperreal.ofSeq_le_ofSeq).mpr hf

private lemma hyperreal_ofReal_le_ofSeq {f : ℕ → ℝ} {c : ℝ}
    (hf : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), c ≤ f n) :
    ofRealOrderRingHom c ≤ Hyperreal.ofSeq f :=
  (Hyperreal.ofSeq_le_ofSeq).mpr hf

private lemma isFinite_of_eventually_norm_le {f : ℕ → ℝ} {c : ℝ}
    (h0 : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), 0 ≤ f n)
    (hc : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), f n ≤ c) :
    0 ≤ ArchimedeanClass.mk (Hyperreal.ofSeq f) := by
  have hnn : (0 : Hyperreal) ≤ Hyperreal.ofSeq f := (Hyperreal.ofSeq_le_ofSeq).mpr h0
  have hle : Hyperreal.ofSeq f ≤ ofRealOrderRingHom c := hyperreal_ofSeq_le_ofReal hc
  exact le_trans (mk_map_nonneg_of_archimedean ofRealOrderRingHom c)
    (ArchimedeanClass.mk_antitoneOn hnn (hnn.trans hle) hle)

private lemma eventually_lt_of_stdPart_lt {f : ℕ → ℝ} {r : ℝ}
    (hfin : 0 ≤ ArchimedeanClass.mk (Hyperreal.ofSeq f))
    (hlt : stdPart (Hyperreal.ofSeq f) < r) :
    ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), f n < r := by
  have hlt' : Hyperreal.ofSeq f < ofRealOrderRingHom r :=
    lt_of_stdPart_lt ofRealOrderRingHom hfin hlt
  have hle : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), f n ≤ r :=
    (Hyperreal.ofSeq_le_ofSeq).mp (le_of_lt hlt')
  have hne : ¬ (∀ᶠ n in (hyperfilter ℕ : Filter ℕ), f n = r) := fun heq =>
    ne_of_lt hlt' (Quotient.sound heq)
  have hne' : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), f n ≠ r :=
    (hyperfilter ℕ).eventually_not.mpr hne
  exact (hle.and hne').mono fun _ ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2

private lemma stdPart_ofSeq_le {f : ℕ → ℝ} {r : ℝ}
    (h0 : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), 0 ≤ f n)
    (hle : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), f n ≤ r) :
    stdPart (Hyperreal.ofSeq f) ≤ r :=
  stdPart_le_of_le ofRealOrderRingHom (isFinite_of_eventually_norm_le h0 hle)
    (hyperreal_ofSeq_le_ofReal hle)

private lemma sum_Ico_two_inv_pow_le (k m : ℕ) :
    ∑ j ∈ Finset.Ico k m, ((2 : ℝ)⁻¹ ^ j) ≤ 2 * (2 : ℝ)⁻¹ ^ k := by
  by_cases hkm : k ≤ m
  · have hsum : ∑ j ∈ Finset.Ico k m, ((2 : ℝ)⁻¹ ^ j) =
        (2 : ℝ)⁻¹ ^ k * ∑ i ∈ Finset.range (m - k), ((2 : ℝ)⁻¹ ^ i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun j _ => j - k) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_Ico] at hj
        rw [Finset.mem_range]
        omega
      · intro j₁ hj₁ j₂ hj₂ h
        rw [Finset.mem_Ico] at hj₁ hj₂
        omega
      · intro i hi
        rw [Finset.mem_range] at hi
        refine ⟨k + i, ?_, by omega⟩
        rw [Finset.mem_Ico]
        omega
      · intro j hj
        rw [Finset.mem_Ico] at hj
        rw [← pow_add, Nat.add_sub_of_le hj.1]
    rw [hsum]
    have hgeom : ∑ i ∈ Finset.range (m - k), ((2 : ℝ)⁻¹ ^ i) ≤ 2 := by
      rw [geom_sum_eq (by norm_num : (2 : ℝ)⁻¹ ≠ 1)]
      have hden : (2 : ℝ)⁻¹ - 1 = -(2 : ℝ)⁻¹ := by norm_num
      have hnn : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (m - k) := by positivity
      rw [hden, div_le_iff_of_neg (by norm_num : -(2 : ℝ)⁻¹ < 0)]
      linarith
    have hpow : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ k := by positivity
    nlinarith
  · rw [Finset.Ico_eq_empty_of_le (le_of_not_ge hkm), Finset.sum_empty]
    positivity

private lemma nat_findGreatest_ge {P : ℕ → ℕ → Prop} [∀ n, DecidablePred (P n)]
    (hP : ∀ k, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), P n k) (k : ℕ) :
    ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), k ≤ Nat.findGreatest (P n) n := by
  filter_upwards [eventually_ge_hyperfilter k, hP k] with n hkn hPnk
  exact Nat.le_findGreatest hkn hPnk

/-! ### Section 1: Loeb Measure & Internal Set Approximation -/

private lemma carrier_nonempty (P : InternalProbSpace) (n : ℕ) : Nonempty (P.carrier n) := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h1 : P.measure n Set.univ = 1 := (P.isProb n).measure_univ
  have h0 : P.measure n Set.univ = 0 := by
    rw [Set.eq_empty_of_isEmpty (Set.univ : Set (P.carrier n)), measure_empty]
  rw [h0] at h1
  exact zero_ne_one h1

private lemma internalSet_empty (P : InternalProbSpace) :
    P.internalSet (fun _ => ∅) = ∅ := by
  ext ω
  obtain ⟨x, rfl⟩ := Quotient.exists_rep ω
  change (∀ᶠ _ in (hyperfilter ℕ : Filter ℕ), False) ↔ False
  simp [(hyperfilter ℕ).neBot.ne]

private lemma internalSet_univ (P : InternalProbSpace) :
    P.internalSet (fun _ => Set.univ) = Set.univ := by
  ext ω
  obtain ⟨x, rfl⟩ := Quotient.exists_rep ω
  change (∀ᶠ _ in (hyperfilter ℕ : Filter ℕ), True) ↔ True
  simp

private lemma internalSet_inter (P : InternalProbSpace) (A B : ∀ n, Set (P.carrier n)) :
    P.internalSet (fun n => A n ∩ B n) = P.internalSet A ∩ P.internalSet B := by
  ext ω
  obtain ⟨x, rfl⟩ := Quotient.exists_rep ω
  exact eventually_and

private lemma internalSet_union (P : InternalProbSpace) (A B : ∀ n, Set (P.carrier n)) :
    P.internalSet (fun n => A n ∪ B n) = P.internalSet A ∪ P.internalSet B := by
  ext ω
  obtain ⟨x, rfl⟩ := Quotient.exists_rep ω
  exact (hyperfilter ℕ).eventually_or

private lemma internalSet_diff (P : InternalProbSpace) (A B : ∀ n, Set (P.carrier n)) :
    P.internalSet (fun n => A n \ B n) = P.internalSet A \ P.internalSet B := by
  ext ω
  obtain ⟨x, rfl⟩ := Quotient.exists_rep ω
  change (∀ᶠ n in (hyperfilter ℕ : Filter ℕ), x n ∈ A n ∧ x n ∉ B n) ↔ _
  rw [eventually_and, (hyperfilter ℕ).eventually_not]
  rfl

private lemma internalSet_symmDiff (P : InternalProbSpace) (A B : ∀ n, Set (P.carrier n)) :
    P.internalSet (fun n => symmDiff (A n) (B n)) =
      symmDiff (P.internalSet A) (P.internalSet B) := by
  change P.internalSet (fun n => (A n \ B n) ∪ (B n \ A n)) =
    (P.internalSet A \ P.internalSet B) ∪ (P.internalSet B \ P.internalSet A)
  rw [internalSet_union, internalSet_diff, internalSet_diff]

private lemma internalSet_biUnion_finset (P : InternalProbSpace) {ι : Type*} (s : Finset ι)
    (A : ι → ∀ n, Set (P.carrier n)) :
    P.internalSet (fun n => ⋃ i ∈ s, A i n) = ⋃ i ∈ s, P.internalSet (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [internalSet_empty]
  | @insert a s _ ih =>
    have h1 : (fun n => ⋃ i ∈ insert a s, A i n) = fun n => A a n ∪ ⋃ i ∈ s, A i n := by
      funext n; simp
    rw [h1, internalSet_union, ih]
    simp

private lemma internalSet_subset_iff (P : InternalProbSpace) (A B : ∀ n, Set (P.carrier n)) :
    P.internalSet A ⊆ P.internalSet B ↔ ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), A n ⊆ B n := by
  constructor
  · intro hsub
    by_contra hnot
    have hev : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ¬ (A n ⊆ B n) :=
      (hyperfilter ℕ).eventually_not.mpr hnot
    have hex : ∀ n, ∃ y : P.carrier n, ¬ (A n ⊆ B n) → y ∈ A n ∧ y ∉ B n := fun n => by
      by_cases hn : A n ⊆ B n
      · exact ⟨Classical.choice (carrier_nonempty P n), fun h => (h hn).elim⟩
      · obtain ⟨y, hyA, hyB⟩ := Set.not_subset.mp hn
        exact ⟨y, fun _ => ⟨hyA, hyB⟩⟩
    choose x hx using hex
    have hxA : UltraProd.mk x ∈ P.internalSet A :=
      hev.mono fun n hn => (hx n hn).1
    have hxB : UltraProd.mk x ∈ P.internalSet B := hsub hxA
    have hcontra : ∀ᶠ _ in (hyperfilter ℕ : Filter ℕ), False :=
      (hev.and hxB).mono fun n ⟨hn, hm⟩ => (hx n hn).2 hm
    exact (hyperfilter ℕ).neBot.ne (Filter.empty_mem_iff_bot.mp hcontra)
  · intro hev ω hω
    obtain ⟨x, rfl⟩ := Quotient.exists_rep ω
    exact (hev.and hω).mono fun _ ⟨hsub, hm⟩ => hsub hm

private lemma internalSet_eq_iff (P : InternalProbSpace) (A B : ∀ n, Set (P.carrier n)) :
    P.internalSet A = P.internalSet B ↔ ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), A n = B n := by
  rw [Set.Subset.antisymm_iff, internalSet_subset_iff, internalSet_subset_iff, ← eventually_and]
  exact ⟨fun h => h.mono fun _ ⟨h1, h2⟩ => Set.Subset.antisymm h1 h2,
         fun h => h.mono fun _ heq => ⟨heq.subset, heq.symm.subset⟩⟩

private lemma internalProb_nonneg (P : InternalProbSpace) (A : ∀ n, Set (P.carrier n)) :
    (0 : Hyperreal) ≤ P.internalProb A :=
  hyperreal_ofSeq_nonneg_of_forall fun _ => ENNReal.toReal_nonneg

private lemma internalProb_isFinite (P : InternalProbSpace) (A : ∀ n, Set (P.carrier n)) :
    0 ≤ ArchimedeanClass.mk (P.internalProb A) :=
  isFinite_of_eventually_norm_le
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
    (Eventually.of_forall fun n => by
      have : IsProbabilityMeasure (P.measure n) := P.isProb n
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by
        rw [ENNReal.ofReal_one]
        exact prob_le_one))

private lemma stdPart_internalProb_nonneg (P : InternalProbSpace) (A : ∀ n, Set (P.carrier n)) :
    0 ≤ stdPart (P.internalProb A) :=
  stdPart_nonneg (internalProb_nonneg P A)

private lemma loebPreMeasure_internalSet (P : InternalProbSpace) (A : ∀ n, Set (P.carrier n))
    (hA : ∀ n, @MeasurableSet _ (P.measSpace n) (A n)) :
    P.loebPreMeasure (P.internalSet A) = ENNReal.ofReal (stdPart (P.internalProb A)) := by
  apply le_antisymm
  · exact iInf_le_of_le A (iInf_le_of_le hA (iInf_le_of_le rfl le_rfl))
  · refine le_iInf fun B => le_iInf fun _ => le_iInf fun hEq => ?_
    have hev : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), A n = B n :=
      (internalSet_eq_iff P A B).mp hEq
    have hprob : P.internalProb A = P.internalProb B :=
      Quotient.sound (hev.mono fun n hn => by dsimp only; rw [hn])
    rw [hprob]

private lemma internalProb_mono (P : InternalProbSpace) {A B : ∀ n, Set (P.carrier n)}
    (hsub : P.internalSet A ⊆ P.internalSet B) :
    stdPart (P.internalProb A) ≤ stdPart (P.internalProb B) := by
  have hev := (internalSet_subset_iff P A B).mp hsub
  have hle : P.internalProb A ≤ P.internalProb B :=
    (Hyperreal.ofSeq_le_ofSeq).mpr (hev.mono fun n hn => by
      have : IsProbabilityMeasure (P.measure n) := P.isProb n
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hn))
  exact stdPart_monotoneOn (internalProb_isFinite P A) (internalProb_isFinite P B) hle

private lemma internalProb_finset_biUnion_le (P : InternalProbSpace) (N : ℕ)
    (B : ℕ → ∀ n, Set (P.carrier n)) :
    stdPart (P.internalProb (fun n => ⋃ k ∈ Finset.range N, B k n)) ≤
      ∑ k ∈ Finset.range N, stdPart (P.internalProb (B k)) := by
  induction N with
  | zero =>
    have h0 : P.internalProb (fun _ => ∅) = 0 := by
      change Hyperreal.ofSeq (fun n => (P.measure n ∅).toReal) = 0
      have hf : (fun n => (P.measure n ∅).toReal) = fun _ => (0 : ℝ) := by
        funext n; simp
      rw [hf]; rfl
    simp only [Finset.range_zero, Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty,
      Finset.sum_empty, h0, stdPart_zero, le_rfl]
  | succ N ih =>
    have hunion : (fun n => ⋃ k ∈ Finset.range (N + 1), B k n) =
        fun n => (⋃ k ∈ Finset.range N, B k n) ∪ B N n := by
      funext n
      rw [Finset.range_add_one]
      ext x; simp [or_comm]
    rw [hunion, Finset.sum_range_succ]
    have hle : P.internalProb (fun n => (⋃ k ∈ Finset.range N, B k n) ∪ B N n) ≤
        P.internalProb (fun n => ⋃ k ∈ Finset.range N, B k n) + P.internalProb (B N) :=
      (Hyperreal.ofSeq_le_ofSeq).mpr (Eventually.of_forall fun n => by
        have : IsProbabilityMeasure (P.measure n) := P.isProb n
        calc (P.measure n ((⋃ k ∈ Finset.range N, B k n) ∪ B N n)).toReal
            ≤ (P.measure n (⋃ k ∈ Finset.range N, B k n) + P.measure n (B N n)).toReal :=
              ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
                (measure_union_le _ _)
          _ = (P.measure n (⋃ k ∈ Finset.range N, B k n)).toReal + (P.measure n (B N n)).toReal :=
              ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _))
    have hsum_fin : 0 ≤ ArchimedeanClass.mk
        (P.internalProb (fun n => ⋃ k ∈ Finset.range N, B k n) + P.internalProb (B N)) :=
      le_trans (le_min (internalProb_isFinite P _) (internalProb_isFinite P _)) (min_le_mk_add _ _)
    have hst := stdPart_monotoneOn (internalProb_isFinite P _) hsum_fin hle
    rw [stdPart_add (internalProb_isFinite P _) (internalProb_isFinite P _)] at hst
    linarith

private lemma internalProb_inter_add_diff (P : InternalProbSpace)
    (A B : ∀ n, Set (P.carrier n))
    (hB : ∀ n, @MeasurableSet _ (P.measSpace n) (B n)) :
    stdPart (P.internalProb (fun n => A n ∩ B n)) +
      stdPart (P.internalProb (fun n => A n \ B n)) =
      stdPart (P.internalProb A) := by
  have heq : P.internalProb (fun n => A n ∩ B n) + P.internalProb (fun n => A n \ B n) =
      P.internalProb A :=
    Quotient.sound (Eventually.of_forall fun n => by
      dsimp only
      let _ := P.measSpace n
      have : IsProbabilityMeasure (P.measure n) := P.isProb n
      rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        measure_inter_add_sdiff (A n) (hB n)])
  rw [← stdPart_add (internalProb_isFinite P _) (internalProb_isFinite P _), heq]

/-- Countable saturation of `UltraProd`: if every finite intersection of internal sets is nonempty,
then the countable intersection is nonempty. -/
private lemma internalSet_iInter_nonempty (P : InternalProbSpace)
    (A : ℕ → ∀ n, Set (P.carrier n))
    (hfin : ∀ N : ℕ, (⋂ k ∈ Finset.range (N + 1), P.internalSet (A k)).Nonempty) :
    (⋂ k : ℕ, P.internalSet (A k)).Nonempty := by
  classical
  have hP : ∀ N : ℕ, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      (⋂ k ∈ Finset.range (N + 1), A k n).Nonempty := by
    intro N
    obtain ⟨ω, hω⟩ := hfin N
    obtain ⟨x, rfl⟩ := Quotient.exists_rep ω
    have hall : ∀ k ∈ Finset.range (N + 1),
        ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), x n ∈ A k n := fun k hk =>
      Set.mem_iInter₂.mp hω k hk
    have hall' : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
        ∀ k ∈ Finset.range (N + 1), x n ∈ A k n :=
      (Filter.eventually_all_finset (Finset.range (N + 1))).mpr hall
    exact hall'.mono fun n hn => ⟨x n, Set.mem_iInter₂.mpr hn⟩
  let Q : ℕ → ℕ → Prop := fun n N => (⋂ k ∈ Finset.range (N + 1), A k n).Nonempty
  have hmono : ∀ n k₁ k₂, k₁ ≤ k₂ → Q n k₂ → Q n k₁ := by
    intro n k₁ k₂ hle ⟨y, hy⟩
    refine ⟨y, Set.mem_iInter₂.mpr fun k hk => Set.mem_iInter₂.mp hy k ?_⟩
    rw [Finset.mem_range] at hk ⊢; omega
  let m : ℕ → ℕ := fun n => Nat.findGreatest (Q n) n
  have hex : ∀ n, ∃ y : P.carrier n, Q n (m n) → y ∈ ⋂ k ∈ Finset.range (m n + 1), A k n :=
    fun n => by
      by_cases hq : Q n (m n)
      · obtain ⟨y, hy⟩ := hq; exact ⟨y, fun _ => hy⟩
      · exact ⟨Classical.choice (carrier_nonempty P n), fun h => (hq h).elim⟩
  choose x hx using hex
  refine ⟨UltraProd.mk x, Set.mem_iInter.mpr fun k => ?_⟩
  have hge := nat_findGreatest_ge hP k
  filter_upwards [hge, hP k] with n hkn hQk
  change k ≤ m n at hkn
  have hQm : Q n (m n) :=
    Nat.findGreatest_spec (Nat.zero_le n) (hmono n 0 k (Nat.zero_le k) hQk)
  have hmem := hx n hQm
  exact Set.mem_iInter₂.mp hmem k (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn))

/-- Compactness of the internal algebra: every countable cover of an internal set by internal sets
admits a finite subcover. -/
private lemma internal_cover_finite_subcover (P : InternalProbSpace)
    (A : ∀ n, Set (P.carrier n)) (B : ℕ → ∀ n, Set (P.carrier n))
    (hcov : P.internalSet A ⊆ ⋃ k : ℕ, P.internalSet (B k)) :
    ∃ N : ℕ, P.internalSet A ⊆ ⋃ k ∈ Finset.range N, P.internalSet (B k) := by
  by_contra hnot
  push Not at hnot
  let C : ℕ → ∀ n, Set (P.carrier n) := fun k n => A n \ B k n
  have hfin : ∀ N : ℕ, (⋂ k ∈ Finset.range (N + 1), P.internalSet (C k)).Nonempty := by
    intro N
    obtain ⟨ω, hωA, hωB⟩ := Set.not_subset.mp (hnot (N + 1))
    refine ⟨ω, Set.mem_iInter₂.mpr fun k hk => ?_⟩
    rw [internalSet_diff]
    exact ⟨hωA, fun h => hωB (Set.mem_biUnion hk h)⟩
  obtain ⟨ω, hω⟩ := internalSet_iInter_nonempty P C hfin
  have hω0 := Set.mem_iInter.mp hω 0
  rw [internalSet_diff] at hω0
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hcov hω0.1)
  have hωk := Set.mem_iInter.mp hω k
  rw [internalSet_diff] at hωk
  exact hωk.2 hk

private lemma isInternalMeasSet_of_loebPreMeasure_ne_top (P : InternalProbSpace)
    {S : Set P.Omega} (hS : P.loebPreMeasure S ≠ ⊤) :
    P.IsInternalMeasSet S := by
  by_contra hnot
  apply hS
  unfold InternalProbSpace.loebPreMeasure
  rw [iInf_eq_top]
  intro A
  rw [iInf_eq_top]
  intro hA
  rw [iInf_eq_top]
  intro hEq
  exact (hnot ⟨A, hA, hEq⟩).elim

private lemma loebOuterMeasure_internalSet (P : InternalProbSpace)
    (A : ∀ n, Set (P.carrier n)) (hA : ∀ n, @MeasurableSet _ (P.measSpace n) (A n)) :
    P.loebOuterMeasure (P.internalSet A) = ENNReal.ofReal (stdPart (P.internalProb A)) := by
  apply le_antisymm
  · calc P.loebOuterMeasure (P.internalSet A)
        ≤ P.loebPreMeasure (P.internalSet A) := OuterMeasure.ofFunction_le _
      _ = ENNReal.ofReal (stdPart (P.internalProb A)) := loebPreMeasure_internalSet P A hA
  · rw [InternalProbSpace.loebOuterMeasure, OuterMeasure.ofFunction_apply]
    refine le_iInf fun t => le_iInf fun hcov => ?_
    by_cases htop : (∑' k, P.loebPreMeasure (t k)) = ⊤
    · rw [htop]; exact le_top
    · have hne : ∀ k, P.loebPreMeasure (t k) ≠ ⊤ := fun k hk =>
        htop (ENNReal.tsum_eq_top_of_eq_top ⟨k, hk⟩)
      have hint : ∀ k, P.IsInternalMeasSet (t k) := fun k =>
        isInternalMeasSet_of_loebPreMeasure_ne_top P (hne k)
      choose B hBm hBeq using hint
      have hcov' : P.internalSet A ⊆ ⋃ k : ℕ, P.internalSet (B k) := by
        intro ω hω
        obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hcov hω)
        exact Set.mem_iUnion.mpr ⟨k, hBeq k ▸ hk⟩
      obtain ⟨N, hN⟩ := internal_cover_finite_subcover P A B hcov'
      rw [← internalSet_biUnion_finset] at hN
      calc ENNReal.ofReal (stdPart (P.internalProb A))
          ≤ ENNReal.ofReal (stdPart (P.internalProb (fun n => ⋃ k ∈ Finset.range N, B k n))) :=
            ENNReal.ofReal_le_ofReal (internalProb_mono P hN)
        _ ≤ ENNReal.ofReal (∑ k ∈ Finset.range N, stdPart (P.internalProb (B k))) :=
            ENNReal.ofReal_le_ofReal (internalProb_finset_biUnion_le P N B)
        _ = ∑ k ∈ Finset.range N, ENNReal.ofReal (stdPart (P.internalProb (B k))) :=
            ENNReal.ofReal_sum_of_nonneg fun k _ => stdPart_internalProb_nonneg P (B k)
        _ = ∑ k ∈ Finset.range N, P.loebPreMeasure (t k) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hBeq k, loebPreMeasure_internalSet P (B k) (hBm k)]
        _ ≤ ∑' k, P.loebPreMeasure (t k) := ENNReal.sum_le_tsum _

private lemma isCaratheodory_internalSet (P : InternalProbSpace)
    (A : ∀ n, Set (P.carrier n)) (hA : ∀ n, @MeasurableSet _ (P.measSpace n) (A n)) :
    P.loebOuterMeasure.IsCaratheodory (P.internalSet A) := by
  rw [OuterMeasure.isCaratheodory_iff_le']
  intro T
  conv_rhs => rw [InternalProbSpace.loebOuterMeasure, OuterMeasure.ofFunction_apply]
  refine le_iInf fun t => le_iInf fun hcov => ?_
  by_cases htop : (∑' k, P.loebPreMeasure (t k)) = ⊤
  · rw [htop]; exact le_top
  · have hne : ∀ k, P.loebPreMeasure (t k) ≠ ⊤ := fun k hk =>
      htop (ENNReal.tsum_eq_top_of_eq_top ⟨k, hk⟩)
    choose B hBm hBeq using fun k => isInternalMeasSet_of_loebPreMeasure_ne_top P (hne k)
    have h1 : P.loebOuterMeasure (T ∩ P.internalSet A) ≤
        ∑' k, ENNReal.ofReal (stdPart (P.internalProb (fun n => B k n ∩ A n))) := by
      calc P.loebOuterMeasure (T ∩ P.internalSet A)
          ≤ P.loebOuterMeasure (⋃ k, P.internalSet (fun n => B k n ∩ A n)) := by
            refine P.loebOuterMeasure.mono fun ω ⟨hT, hωA⟩ => ?_
            obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hcov hT)
            refine Set.mem_iUnion.mpr ⟨k, ?_⟩
            rw [internalSet_inter]
            exact ⟨hBeq k ▸ hk, hωA⟩
        _ ≤ ∑' k, P.loebOuterMeasure (P.internalSet (fun n => B k n ∩ A n)) :=
            measure_iUnion_le _
        _ = ∑' k, ENNReal.ofReal (stdPart (P.internalProb (fun n => B k n ∩ A n))) := by
            congr 1; funext k
            exact loebOuterMeasure_internalSet P _ fun n => (hBm k n).inter (hA n)
    have h2 : P.loebOuterMeasure (T \ P.internalSet A) ≤
        ∑' k, ENNReal.ofReal (stdPart (P.internalProb (fun n => B k n \ A n))) := by
      calc P.loebOuterMeasure (T \ P.internalSet A)
          ≤ P.loebOuterMeasure (⋃ k, P.internalSet (fun n => B k n \ A n)) := by
            refine P.loebOuterMeasure.mono fun ω ⟨hT, hωA⟩ => ?_
            obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hcov hT)
            refine Set.mem_iUnion.mpr ⟨k, ?_⟩
            rw [internalSet_diff]
            exact ⟨hBeq k ▸ hk, hωA⟩
        _ ≤ ∑' k, P.loebOuterMeasure (P.internalSet (fun n => B k n \ A n)) :=
            measure_iUnion_le _
        _ = ∑' k, ENNReal.ofReal (stdPart (P.internalProb (fun n => B k n \ A n))) := by
            congr 1; funext k
            exact loebOuterMeasure_internalSet P _ fun n => (hBm k n).diff (hA n)
    calc P.loebOuterMeasure (T ∩ P.internalSet A) + P.loebOuterMeasure (T \ P.internalSet A)
        ≤ (∑' k, ENNReal.ofReal (stdPart (P.internalProb (fun n => B k n ∩ A n)))) +
          (∑' k, ENNReal.ofReal (stdPart (P.internalProb (fun n => B k n \ A n)))) :=
          add_le_add h1 h2
      _ = ∑' k, (ENNReal.ofReal (stdPart (P.internalProb (fun n => B k n ∩ A n))) +
            ENNReal.ofReal (stdPart (P.internalProb (fun n => B k n \ A n)))) :=
          ENNReal.tsum_add.symm
      _ = ∑' k, P.loebPreMeasure (t k) := by
          congr 1; funext k
          rw [← ENNReal.ofReal_add (stdPart_internalProb_nonneg P _) (stdPart_internalProb_nonneg P _),
            internalProb_inter_add_diff P (B k) A hA, hBeq k,
            loebPreMeasure_internalSet P (B k) (hBm k)]

private lemma loebMeasure_internalSet (P : InternalProbSpace)
    (A : ∀ n, Set (P.carrier n)) (hA : ∀ n, @MeasurableSet _ (P.measSpace n) (A n)) :
    @MeasurableSet _ P.loebMeasSpace (P.internalSet A) ∧
      P.loebMeasure (P.internalSet A) = ENNReal.ofReal (stdPart (P.internalProb A)) := by
  have hm : @MeasurableSet _ P.loebMeasSpace (P.internalSet A) :=
    isCaratheodory_internalSet P A hA
  refine ⟨hm, ?_⟩
  rw [InternalProbSpace.loebMeasure, toMeasure_apply _ _ hm]
  exact loebOuterMeasure_internalSet P A hA

private lemma isProbabilityMeasure_loebMeasure (P : InternalProbSpace) :
    @IsProbabilityMeasure _ P.loebMeasSpace P.loebMeasure := by
  refine ⟨?_⟩
  rw [← internalSet_univ P]
  rw [(loebMeasure_internalSet P (fun _ => Set.univ)
    (fun n => @MeasurableSet.univ _ (P.measSpace n))).2]
  have h1 : P.internalProb (fun _ => Set.univ) = 1 := by
    change Hyperreal.ofSeq (fun n => (P.measure n Set.univ).toReal) = 1
    have hf : (fun n => (P.measure n Set.univ).toReal) = fun _ => (1 : ℝ) := by
      funext n
      have : IsProbabilityMeasure (P.measure n) := P.isProb n
      simp
    rw [hf]; rfl
  rw [h1, stdPart_one, ENNReal.ofReal_one]

private lemma loeb_approx_internal_eps (P : InternalProbSpace)
    {E : Set P.Omega} (hE : @MeasurableSet _ P.loebMeasSpace E)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ∀ n, Set (P.carrier n),
      (∀ n, @MeasurableSet _ (P.measSpace n) (A n)) ∧
      P.loebMeasure (symmDiff E (P.internalSet A)) < ENNReal.ofReal ε := by
  let _ : MeasurableSpace P.Omega := P.loebMeasSpace
  have : IsProbabilityMeasure P.loebMeasure := isProbabilityMeasure_loebMeasure P
  have hμE_ne : P.loebMeasure E ≠ ⊤ := measure_ne_top _ _
  have hlt : P.loebOuterMeasure E < P.loebMeasure E + ENNReal.ofReal (ε / 2) := by
    rw [InternalProbSpace.loebMeasure, toMeasure_apply _ _ hE] at hμE_ne ⊢
    exact ENNReal.lt_add_right hμE_ne (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
  rw [InternalProbSpace.loebOuterMeasure, OuterMeasure.ofFunction_apply] at hlt
  obtain ⟨t, ht⟩ := iInf_lt_iff.mp hlt
  obtain ⟨hcov, hsum⟩ := iInf_lt_iff.mp ht
  have hsum_ne : (∑' k, P.loebPreMeasure (t k)) ≠ ⊤ :=
    ne_top_of_lt (lt_of_lt_of_le hsum le_top)
  have hne : ∀ k, P.loebPreMeasure (t k) ≠ ⊤ := fun k hk =>
    hsum_ne (ENNReal.tsum_eq_top_of_eq_top ⟨k, hk⟩)
  choose B hBm hBeq using fun k => isInternalMeasSet_of_loebPreMeasure_ne_top P (hne k)
  have hsummable : Summable fun k => (P.loebPreMeasure (t k)).toReal :=
    ENNReal.summable_toReal hsum_ne
  have htail : ∃ N : ℕ, ∑' k, P.loebPreMeasure (t (k + N)) < ENNReal.ofReal (ε / 2) := by
    have hlt_real : 0 < ε / 2 := half_pos hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hsummable.hasSum.tendsto_sum_nat) (ε / 2) hlt_real
    refine ⟨N, ?_⟩
    have htsum_eq : ∑' k, P.loebPreMeasure (t (k + N)) =
        ENNReal.ofReal (∑' k, (P.loebPreMeasure (t (k + N))).toReal) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => ENNReal.toReal_nonneg)]
      · congr 1; funext k; exact (ENNReal.ofReal_toReal (hne _)).symm
      · exact hsummable.comp_injective (add_left_injective N)
    rw [htsum_eq]
    refine (ENNReal.ofReal_lt_ofReal_iff (half_pos hε)).mpr ?_
    have hsplit := hsummable.sum_add_tsum_nat_add N
    have hdist := hN N le_rfl
    rw [Real.dist_eq, abs_lt] at hdist
    linarith
  obtain ⟨N, hN⟩ := htail
  let A : ∀ n, Set (P.carrier n) := fun n => ⋃ k ∈ Finset.range N, B k n
  have hAm : ∀ n, @MeasurableSet _ (P.measSpace n) (A n) := fun n => by
    let _ := P.measSpace n
    exact MeasurableSet.biUnion (Finset.countable_toSet _) fun k _ => hBm k n
  refine ⟨A, hAm, ?_⟩
  have hUeq : P.internalSet A = ⋃ k ∈ Finset.range N, t k := by
    rw [internalSet_biUnion_finset]
    exact Set.iUnion₂_congr fun k _ => (hBeq k).symm
  have h1 : P.loebMeasure (E \ P.internalSet A) < ENNReal.ofReal (ε / 2) := by
    have hsub : E \ P.internalSet A ⊆ ⋃ k : ℕ, t (k + N) := by
      intro ω ⟨hωE, hωA⟩
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hcov hωE)
      by_cases hkN : k < N
      · exact (hωA (hUeq ▸ Set.mem_biUnion (Finset.mem_range.mpr hkN) hk)).elim
      · refine Set.mem_iUnion.mpr ⟨k - N, ?_⟩
        rwa [Nat.sub_add_cancel (not_lt.mp hkN)]
    calc P.loebMeasure (E \ P.internalSet A)
        ≤ P.loebMeasure (⋃ k : ℕ, t (k + N)) := measure_mono hsub
      _ ≤ ∑' k, P.loebMeasure (t (k + N)) := measure_iUnion_le _
      _ = ∑' k, P.loebPreMeasure (t (k + N)) := by
          congr 1; funext k
          rw [hBeq (k + N), (loebMeasure_internalSet P (B (k + N)) (hBm (k + N))).2,
            loebPreMeasure_internalSet P (B (k + N)) (hBm (k + N))]
      _ < ENNReal.ofReal (ε / 2) := hN
  have h2 : P.loebMeasure (P.internalSet A \ E) < ENNReal.ofReal (ε / 2) := by
    have hUle : P.loebMeasure (P.internalSet A ∪ E) ≤ ∑' k, P.loebPreMeasure (t k) := by
      have hsub : P.internalSet A ∪ E ⊆ ⋃ k : ℕ, t k := by
        refine Set.union_subset ?_ hcov
        rw [hUeq]
        exact Set.iUnion₂_subset fun k _ => Set.subset_iUnion t k
      calc P.loebMeasure (P.internalSet A ∪ E)
          ≤ P.loebMeasure (⋃ k : ℕ, t k) := measure_mono hsub
        _ ≤ ∑' k, P.loebMeasure (t k) := measure_iUnion_le _
        _ = ∑' k, P.loebPreMeasure (t k) := by
            congr 1; funext k
            rw [hBeq k, (loebMeasure_internalSet P (B k) (hBm k)).2,
              loebPreMeasure_internalSet P (B k) (hBm k)]
    have hsplit : P.loebMeasure (P.internalSet A \ E) + P.loebMeasure E =
        P.loebMeasure (P.internalSet A ∪ E) := by
      rw [← measure_union disjoint_sdiff_self_left hE, Set.sdiff_union_self]
    have hlt' : P.loebMeasure (P.internalSet A \ E) + P.loebMeasure E <
        ENNReal.ofReal (ε / 2) + P.loebMeasure E := by
      rw [hsplit, add_comm (ENNReal.ofReal (ε / 2))]
      exact lt_of_le_of_lt hUle hsum
    exact (ENNReal.add_lt_add_iff_right hμE_ne).mp hlt'
  calc P.loebMeasure (symmDiff E (P.internalSet A))
      ≤ P.loebMeasure (E \ P.internalSet A) + P.loebMeasure (P.internalSet A \ E) :=
        measure_union_le _ _
    _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add h1 h2
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (le_of_lt (half_pos hε)) (le_of_lt (half_pos hε)),
          add_halves]

private lemma loeb_approx_internal (P : InternalProbSpace)
    (E : Set P.Omega) (hE : @MeasurableSet _ P.loebMeasSpace E) :
    ∃ S : Set P.Omega, P.IsInternalMeasSet S ∧ P.loebMeasure (symmDiff E S) = 0 := by
  classical
  let _ : MeasurableSpace P.Omega := P.loebMeasSpace
  have : IsProbabilityMeasure P.loebMeasure := isProbabilityMeasure_loebMeasure P
  have hex : ∀ k : ℕ, ∃ A : ∀ n, Set (P.carrier n),
      (∀ n, @MeasurableSet _ (P.measSpace n) (A n)) ∧
      P.loebMeasure (symmDiff E (P.internalSet A)) < ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + 2)) :=
    fun k => loeb_approx_internal_eps P hE (by positivity)
  choose C hCm hC using hex
  have hstep : ∀ j : ℕ, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      (P.measure n (symmDiff (C j n) (C (j + 1) n))).toReal < (2 : ℝ)⁻¹ ^ j := by
    intro j
    have htri : P.loebMeasure (symmDiff (P.internalSet (C j)) (P.internalSet (C (j + 1)))) <
        ENNReal.ofReal ((2 : ℝ)⁻¹ ^ j) := by
      have hsub : symmDiff (P.internalSet (C j)) (P.internalSet (C (j + 1))) ⊆
          symmDiff E (P.internalSet (C j)) ∪ symmDiff E (P.internalSet (C (j + 1))) := by
        intro ω hω
        rw [symmDiff_comm E (P.internalSet (C j))]
        exact symmDiff_triangle (P.internalSet (C j)) E (P.internalSet (C (j + 1))) hω
      calc P.loebMeasure (symmDiff (P.internalSet (C j)) (P.internalSet (C (j + 1))))
          ≤ P.loebMeasure (symmDiff E (P.internalSet (C j)) ∪ symmDiff E (P.internalSet (C (j + 1)))) :=
            measure_mono hsub
        _ ≤ P.loebMeasure (symmDiff E (P.internalSet (C j))) +
            P.loebMeasure (symmDiff E (P.internalSet (C (j + 1)))) :=
            measure_union_le _ _
        _ < ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (j + 2)) + ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (j + 1 + 2)) :=
            ENNReal.add_lt_add (hC j) (hC (j + 1))
        _ ≤ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ j) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hpow : (0 : ℝ) < (2 : ℝ)⁻¹ ^ j := by positivity
            rw [pow_add, pow_add, pow_add]
            norm_num
            nlinarith
    rw [← internalSet_symmDiff, (loebMeasure_internalSet P _ (fun n =>
      @MeasurableSet.symmDiff _ (P.measSpace n) _ _ (hCm j n) (hCm (j + 1) n))).2] at htri
    have hlt_real : stdPart (P.internalProb (fun n => symmDiff (C j n) (C (j + 1) n))) <
        (2 : ℝ)⁻¹ ^ j :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp htri
    exact eventually_lt_of_stdPart_lt (internalProb_isFinite P _) hlt_real
  let Q : ℕ → ℕ → Prop := fun n M =>
    ∀ j < M, (P.measure n (symmDiff (C j n) (C (j + 1) n))).toReal < (2 : ℝ)⁻¹ ^ j
  have hQ : ∀ M : ℕ, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), Q n M := by
    intro M
    have hfin : ∀ j ∈ Finset.range M, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
        (P.measure n (symmDiff (C j n) (C (j + 1) n))).toReal < (2 : ℝ)⁻¹ ^ j :=
      fun j _ => hstep j
    exact ((Filter.eventually_all_finset (Finset.range M)).mpr hfin).mono fun n hn j hj =>
      hn j (Finset.mem_range.mpr hj)
  let m : ℕ → ℕ := fun n => Nat.findGreatest (Q n) n
  let D : ∀ n, Set (P.carrier n) := fun n => C (m n) n
  have hDm : ∀ n, @MeasurableSet _ (P.measSpace n) (D n) := fun n => hCm (m n) n
  refine ⟨P.internalSet D, ⟨D, hDm, rfl⟩, ?_⟩
  have hle_zero : ∀ k : ℕ, P.loebMeasure (symmDiff E (P.internalSet D)) ≤
      ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + 2) + 2 * (2 : ℝ)⁻¹ ^ k) := by
    intro k
    have hDS : P.loebMeasure (symmDiff (P.internalSet (C k)) (P.internalSet D)) ≤
        ENNReal.ofReal (2 * (2 : ℝ)⁻¹ ^ k) := by
      rw [← internalSet_symmDiff, (loebMeasure_internalSet P _ (fun n =>
        @MeasurableSet.symmDiff _ (P.measSpace n) _ _ (hCm k n) (hDm n))).2]
      refine ENNReal.ofReal_le_ofReal ?_
      refine stdPart_ofSeq_le (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_
      filter_upwards [nat_findGreatest_ge hQ k] with n hkn
      change k ≤ m n at hkn
      have hQm : Q n (m n) :=
        Nat.findGreatest_spec (Nat.zero_le n) (fun j hj => (Nat.not_lt_zero j hj).elim)
      have hsub : symmDiff (C k n) (C (m n) n) ⊆
          ⋃ j ∈ Finset.Ico k (m n), symmDiff (C j n) (C (j + 1) n) := by
        have hrec : ∀ r, k ≤ r → symmDiff (C k n) (C r n) ⊆
            ⋃ j ∈ Finset.Ico k r, symmDiff (C j n) (C (j + 1) n) := by
          intro r hkr
          induction r, hkr using Nat.le_induction with
          | base => simp
          | succ s hks ihs =>
            intro z hz
            rcases symmDiff_triangle (C k n) (C s n) (C (s + 1) n) hz with h1' | h2'
            · obtain ⟨j, hj, hzj⟩ := Set.mem_iUnion₂.mp (ihs h1')
              refine Set.mem_iUnion₂.mpr ⟨j, ?_, hzj⟩
              rw [Finset.mem_Ico] at hj ⊢; omega
            · refine Set.mem_iUnion₂.mpr ⟨s, ?_, h2'⟩
              rw [Finset.mem_Ico]; omega
        exact hrec (m n) hkn
      have : IsProbabilityMeasure (P.measure n) := P.isProb n
      calc (P.measure n (symmDiff (C k n) (C (m n) n))).toReal
          ≤ (P.measure n (⋃ j ∈ Finset.Ico k (m n), symmDiff (C j n) (C (j + 1) n))).toReal :=
            ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
        _ ≤ (∑ j ∈ Finset.Ico k (m n), P.measure n (symmDiff (C j n) (C (j + 1) n))).toReal :=
            ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _)
              (measure_biUnion_finset_le _ _)
        _ = ∑ j ∈ Finset.Ico k (m n), (P.measure n (symmDiff (C j n) (C (j + 1) n))).toReal :=
            ENNReal.toReal_sum fun _ _ => measure_ne_top _ _
        _ ≤ ∑ j ∈ Finset.Ico k (m n), (2 : ℝ)⁻¹ ^ j :=
            Finset.sum_le_sum fun j hj => le_of_lt (hQm j (Finset.mem_Ico.mp hj).2)
        _ ≤ 2 * (2 : ℝ)⁻¹ ^ k := sum_Ico_two_inv_pow_le k (m n)
    have htri : symmDiff E (P.internalSet D) ⊆
        symmDiff E (P.internalSet (C k)) ∪ symmDiff (P.internalSet (C k)) (P.internalSet D) :=
      symmDiff_triangle E (P.internalSet (C k)) (P.internalSet D)
    calc P.loebMeasure (symmDiff E (P.internalSet D))
        ≤ P.loebMeasure (symmDiff E (P.internalSet (C k))) +
          P.loebMeasure (symmDiff (P.internalSet (C k)) (P.internalSet D)) :=
          le_trans (measure_mono htri) (measure_union_le _ _)
      _ ≤ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + 2)) + ENNReal.ofReal (2 * (2 : ℝ)⁻¹ ^ k) :=
          add_le_add (le_of_lt (hC k)) hDS
      _ = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + 2) + 2 * (2 : ℝ)⁻¹ ^ k) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
  refine le_antisymm ?_ bot_le
  have htend : Tendsto (fun k : ℕ => ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + 2) + 2 * (2 : ℝ)⁻¹ ^ k))
      atTop (𝓝 (ENNReal.ofReal 0)) := by
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    have h1 : Tendsto (fun k : ℕ => (2 : ℝ)⁻¹ ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h2 : Tendsto (fun k : ℕ => (2 : ℝ)⁻¹ ^ (k + 2)) atTop (𝓝 0) :=
      h1.comp (tendsto_add_atTop_nat 2)
    have h3 : Tendsto (fun k : ℕ => 2 * (2 : ℝ)⁻¹ ^ k) atTop (𝓝 (2 * 0)) := h1.const_mul 2
    simpa using h2.add h3
  rw [ENNReal.ofReal_zero] at htend
  exact ge_of_tendsto htend (Eventually.of_forall hle_zero)

/-! ### Section 2: Completeness of the Nonstandard Hull `V.Hull` -/

private lemma hull_dist_hullMk_le (V : InternalNormedSpace)
    {f g : ∀ n, V.carrier n}
    (hf : V.IsFinite (UltraProd.mk f)) (hg : V.IsFinite (UltraProd.mk g))
    {r : ℝ}
    (hle : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      @norm _ (V.normedGroup n).toNorm
        (@HAdd.hAdd _ _ _ (@instHAdd _ (V.normedGroup n).toAdd) (f n)
          (@Neg.neg _ (V.normedGroup n).toNeg (g n))) ≤ r) :
    dist (V.hullMk ⟨UltraProd.mk f, hf⟩) (V.hullMk ⟨UltraProd.mk g, hg⟩) ≤ r := by
  change stdPart (Hyperreal.ofSeq _) ≤ r
  exact stdPart_ofSeq_le
    (Eventually.of_forall fun n => by let _ := V.normedGroup n; exact norm_nonneg _) hle

private lemma eventually_norm_sub_lt_of_hull_dist_lt (V : InternalNormedSpace)
    {f g : ∀ n, V.carrier n}
    (hf : V.IsFinite (UltraProd.mk f)) (hg : V.IsFinite (UltraProd.mk g))
    {r : ℝ}
    (hlt : dist (V.hullMk ⟨UltraProd.mk f, hf⟩) (V.hullMk ⟨UltraProd.mk g, hg⟩) < r) :
    ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      @norm _ (V.normedGroup n).toNorm
        (@HAdd.hAdd _ _ _ (@instHAdd _ (V.normedGroup n).toAdd) (f n)
          (@Neg.neg _ (V.normedGroup n).toNeg (g n))) < r := by
  change stdPart (Hyperreal.ofSeq _) < r at hlt
  change 0 ≤ ArchimedeanClass.mk (Hyperreal.ofSeq _) at hf hg
  have hfin : 0 ≤ ArchimedeanClass.mk (Hyperreal.ofSeq fun n => @norm _ (V.normedGroup n).toNorm
      (@HAdd.hAdd _ _ _ (@instHAdd _ (V.normedGroup n).toAdd) (f n)
        (@Neg.neg _ (V.normedGroup n).toNeg (g n)))) := by
    have htri : Hyperreal.ofSeq (fun n => @norm _ (V.normedGroup n).toNorm
        (@HAdd.hAdd _ _ _ (@instHAdd _ (V.normedGroup n).toAdd) (f n)
          (@Neg.neg _ (V.normedGroup n).toNeg (g n)))) ≤
        Hyperreal.ofSeq (fun n => @norm _ (V.normedGroup n).toNorm (f n)) +
        Hyperreal.ofSeq (fun n => @norm _ (V.normedGroup n).toNorm (g n)) :=
      (Hyperreal.ofSeq_le_ofSeq).mpr (Eventually.of_forall fun n => by
        let _ := V.normedGroup n
        have h := norm_add_le (f n) (-g n)
        rwa [norm_neg] at h)
    have hnn : (0 : Hyperreal) ≤ Hyperreal.ofSeq (fun n => @norm _ (V.normedGroup n).toNorm
        (@HAdd.hAdd _ _ _ (@instHAdd _ (V.normedGroup n).toAdd) (f n)
          (@Neg.neg _ (V.normedGroup n).toNeg (g n)))) :=
      (Hyperreal.ofSeq_le_ofSeq).mpr (Eventually.of_forall fun n => by
        let _ := V.normedGroup n; exact norm_nonneg _)
    exact le_trans (le_trans (le_min hf hg) (min_le_mk_add _ _))
      (ArchimedeanClass.mk_antitoneOn hnn (hnn.trans htri) htri)
  exact eventually_lt_of_stdPart_lt hfin hlt

private lemma completeSpace_hull (V : InternalNormedSpace) : CompleteSpace V.Hull := by
  classical
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hstep : ∀ k : ℕ, ∃ N : ℕ, ∀ m ≥ N, ∀ l ≥ N, dist (u m) (u l) < (2 : ℝ)⁻¹ ^ (k + 1) :=
    fun k => Metric.cauchySeq_iff.mp hu ((2 : ℝ)⁻¹ ^ (k + 1)) (by positivity)
  choose N hN using hstep
  let φ : ℕ → ℕ := Nat.rec (N 0) fun k prev => max (prev + 1) (N (k + 1))
  have hφ_mono : StrictMono φ :=
    strictMono_nat_of_lt_succ fun k => lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hφ_ge : ∀ k, N k ≤ φ k := by
    intro k
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  have hφ_dist : ∀ k, dist (u (φ (k + 1))) (u (φ k)) < (2 : ℝ)⁻¹ ^ (k + 1) := fun k =>
    hN k (φ (k + 1)) (le_trans (hφ_ge k) (le_of_lt (hφ_mono (Nat.lt_succ_self k))))
      (φ k) (hφ_ge k)
  have hrep : ∀ k : ℕ, ∃ (f : ∀ n, V.carrier n) (hf : V.IsFinite (UltraProd.mk f)),
      V.hullMk ⟨UltraProd.mk f, hf⟩ = u (φ k) := by
    intro k
    obtain ⟨⟨x, hx⟩, hEq⟩ := Quotient.exists_rep (u (φ k))
    obtain ⟨f, rfl⟩ := Quotient.exists_rep x
    exact ⟨f, hx, hEq⟩
  choose f hf hfEq using hrep
  let Q : ℕ → ℕ → Prop := fun n M =>
    ∀ j < M,
      @norm _ (V.normedGroup n).toNorm
        (@HAdd.hAdd _ _ _ (@instHAdd _ (V.normedGroup n).toAdd) (f (j + 1) n)
          (@Neg.neg _ (V.normedGroup n).toNeg (f j n))) < (2 : ℝ)⁻¹ ^ (j + 1)
  have hQ : ∀ M : ℕ, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), Q n M := by
    intro M
    have hfin : ∀ j ∈ Finset.range M, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
        @norm _ (V.normedGroup n).toNorm
          (@HAdd.hAdd _ _ _ (@instHAdd _ (V.normedGroup n).toAdd) (f (j + 1) n)
            (@Neg.neg _ (V.normedGroup n).toNeg (f j n))) < (2 : ℝ)⁻¹ ^ (j + 1) := by
      intro j _
      have hlt := hφ_dist j
      rw [← hfEq (j + 1), ← hfEq j] at hlt
      exact eventually_norm_sub_lt_of_hull_dist_lt V (hf (j + 1)) (hf j) hlt
    exact ((Filter.eventually_all_finset (Finset.range M)).mpr hfin).mono fun n hn j hj =>
      hn j (Finset.mem_range.mpr hj)
  let m : ℕ → ℕ := fun n => Nat.findGreatest (Q n) n
  let g : ∀ n, V.carrier n := fun n => f (m n) n
  have htel : ∀ k n, k ≤ m n →
      @norm _ (V.normedGroup n).toNorm
        (@HAdd.hAdd _ _ _ (@instHAdd _ (V.normedGroup n).toAdd) (g n)
          (@Neg.neg _ (V.normedGroup n).toNeg (f k n))) ≤ 2 * (2 : ℝ)⁻¹ ^ (k + 1) := by
    intro k n hkn
    let _ := V.normedGroup n
    have hQm : Q n (m n) :=
      Nat.findGreatest_spec (Nat.zero_le n) (fun j hj => (Nat.not_lt_zero j hj).elim)
    have hbound : ∀ r, k ≤ r → r ≤ m n →
        ‖f r n + -f k n‖ ≤ ∑ j ∈ Finset.Ico k r, (2 : ℝ)⁻¹ ^ (j + 1) := by
      intro r hkr hrm
      induction r, hkr using Nat.le_induction with
      | base => simp
      | succ s hks ih =>
        have hstep_s : ‖f (s + 1) n + -f s n‖ < (2 : ℝ)⁻¹ ^ (s + 1) :=
          hQm s (lt_of_lt_of_le (Nat.lt_succ_self s) hrm)
        have hsplit : f (s + 1) n + -f k n = (f (s + 1) n + -f s n) + (f s n + -f k n) := by
          rw [add_assoc, neg_add_cancel_left]
        calc ‖f (s + 1) n + -f k n‖
            ≤ ‖f (s + 1) n + -f s n‖ + ‖f s n + -f k n‖ := by rw [hsplit]; exact norm_add_le _ _
          _ ≤ (2 : ℝ)⁻¹ ^ (s + 1) + ∑ j ∈ Finset.Ico k s, (2 : ℝ)⁻¹ ^ (j + 1) :=
              add_le_add (le_of_lt hstep_s) (ih (le_trans (Nat.le_succ s) hrm))
          _ = ∑ j ∈ Finset.Ico k (s + 1), (2 : ℝ)⁻¹ ^ (j + 1) := by
              rw [Finset.sum_Ico_succ_top hks, add_comm]
    calc ‖g n + -f k n‖
        ≤ ∑ j ∈ Finset.Ico k (m n), (2 : ℝ)⁻¹ ^ (j + 1) := hbound (m n) hkn le_rfl
      _ = (2 : ℝ)⁻¹ * ∑ j ∈ Finset.Ico k (m n), (2 : ℝ)⁻¹ ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by rw [pow_succ']
      _ ≤ (2 : ℝ)⁻¹ * (2 * (2 : ℝ)⁻¹ ^ k) :=
          mul_le_mul_of_nonneg_left (sum_Ico_two_inv_pow_le k (m n)) (by norm_num)
      _ = 2 * (2 : ℝ)⁻¹ ^ (k + 1) := by rw [pow_succ']; ring
  have hg : V.IsFinite (UltraProd.mk g) := by
    change 0 ≤ ArchimedeanClass.mk (Hyperreal.ofSeq _)
    have htri : Hyperreal.ofSeq (fun n => @norm _ (V.normedGroup n).toNorm (g n)) ≤
        Hyperreal.ofSeq (fun n => @norm _ (V.normedGroup n).toNorm (f 0 n)) +
          ofRealOrderRingHom 1 := by
      refine (Hyperreal.ofSeq_le_ofSeq).mpr ?_
      filter_upwards [nat_findGreatest_ge hQ 0] with n hn
      let _ := V.normedGroup n
      have h0 := htel 0 n hn
      have hsplit : g n = (g n + -f 0 n) + f 0 n := by rw [add_assoc, neg_add_cancel, add_zero]
      have hnorm : ‖g n‖ ≤ ‖g n + -f 0 n‖ + ‖f 0 n‖ := by
        conv_lhs => rw [hsplit]
        exact norm_add_le (g n + -f 0 n) (f 0 n)
      have hval : (2 : ℝ) * (2 : ℝ)⁻¹ ^ (0 + 1) = 1 := by norm_num
      linarith
    have hnn : (0 : Hyperreal) ≤ Hyperreal.ofSeq (fun n => @norm _ (V.normedGroup n).toNorm (g n)) :=
      hyperreal_ofSeq_nonneg_of_forall fun n => by let _ := V.normedGroup n; exact norm_nonneg _
    have hsum_fin : 0 ≤ ArchimedeanClass.mk
        (Hyperreal.ofSeq (fun n => @norm _ (V.normedGroup n).toNorm (f 0 n)) +
          ofRealOrderRingHom 1) :=
      le_trans (le_min (hf 0) (mk_map_nonneg_of_archimedean ofRealOrderRingHom 1))
        (min_le_mk_add _ _)
    exact le_trans hsum_fin (ArchimedeanClass.mk_antitoneOn hnn (hnn.trans htri) htri)
  let L : V.Hull := V.hullMk ⟨UltraProd.mk g, hg⟩
  refine ⟨L, tendsto_nhds_of_cauchySeq_of_subseq hu hφ_mono.tendsto_atTop ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htend : Tendsto (fun k : ℕ => 2 * (2 : ℝ)⁻¹ ^ (k + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => (2 : ℝ)⁻¹ ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using (h1.comp (tendsto_add_atTop_nat 1)).const_mul 2
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp htend ε hε
  refine ⟨K, fun k hk => ?_⟩
  rw [Function.comp_apply, dist_comm, ← hfEq k]
  have hle : dist L (V.hullMk ⟨UltraProd.mk (f k), hf k⟩) ≤ 2 * (2 : ℝ)⁻¹ ^ (k + 1) :=
    hull_dist_hullMk_le V hg (hf k)
      ((nat_findGreatest_ge hQ k).mono fun n hn => htel k n hn)
  have hK' := hK k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hK'
  exact lt_of_le_of_lt hle hK'

/-! ### Section 3: Ross's Lifting Theorem for Loeb-Measurable Functions -/

private noncomputable def buildSimpleLift (P : InternalProbSpace) (V : InternalNormedSpace)
    (A : V.Hull → ∀ n, Set (P.carrier n))
    (r : V.Hull → ∀ n, V.carrier n) :
    List V.Hull → ∀ n, P.carrier n → V.carrier n
  | [], n, _ => @Zero.zero _ (V.normedGroup n).toZero
  | v :: vs, n, y =>
      @ite _ (y ∈ A v n) (Classical.propDecidable _) (r v n) (buildSimpleLift P V A r vs n y)

private lemma lift_simpleFunc (P : InternalProbSpace) (V : InternalNormedSpace)
    (s : @SimpleFunc P.Omega P.loebMeasSpace V.Hull) (M : ℝ) (hM : 0 ≤ M) :
    ∃ (S : ∀ n, P.carrier n → V.carrier n),
      (∀ n, @StronglyMeasurable _ _
        (V.normedGroup n).toUniformSpace.toTopologicalSpace (P.measSpace n) (S n)) ∧
      ((∀ ω, ‖s ω‖ ≤ M) → ∀ n y, @norm _ (V.normedGroup n).toNorm (S n y) ≤ M + 1) ∧
      (∀ᵐ ω ∂P.loebMeasure, ∀ (x : ∀ n, P.carrier n), ω = UltraProd.mk x →
        ∃ hfin : V.IsFinite (UltraProd.mk fun n => S n (x n)),
          V.hullMk ⟨UltraProd.mk fun n => S n (x n), hfin⟩ = s ω) := by
  classical
  let _ : MeasurableSpace P.Omega := P.loebMeasSpace
  have : IsProbabilityMeasure P.loebMeasure := isProbabilityMeasure_loebMeasure P
  let L : List V.Hull := s.range.toList
  have hLmem : ∀ v, v ∈ L ↔ v ∈ s.range := fun v => Finset.mem_toList
  have hA_ex : ∀ v : V.Hull, ∃ A : ∀ n, Set (P.carrier n),
      (∀ n, @MeasurableSet _ (P.measSpace n) (A n)) ∧
      P.loebMeasure (symmDiff (s ⁻¹' {v}) (P.internalSet A)) = 0 := by
    intro v
    obtain ⟨U, ⟨A, hAm, rfl⟩, h0⟩ := loeb_approx_internal P (s ⁻¹' {v}) (s.measurableSet_fiber v)
    exact ⟨A, hAm, h0⟩
  choose A hAm hA0 using hA_ex
  have hr_ex : ∀ v : V.Hull, ∃ (r : ∀ n, V.carrier n) (hr : V.IsFinite (UltraProd.mk r)),
      V.hullMk ⟨UltraProd.mk r, hr⟩ = v ∧
      (‖v‖ ≤ M → ∀ n, @norm _ (V.normedGroup n).toNorm (r n) ≤ M + 1) := by
    intro v
    obtain ⟨⟨x, hx⟩, hEq⟩ := Quotient.exists_rep v
    obtain ⟨r₀, rfl⟩ := Quotient.exists_rep x
    by_cases hv : ‖v‖ ≤ M
    · have hst : stdPart (Hyperreal.ofSeq fun n => @norm _ (V.normedGroup n).toNorm (r₀ n)) < M + 1 := by
        have hnorm : ‖v‖ = stdPart (Hyperreal.ofSeq fun n => @norm _ (V.normedGroup n).toNorm (r₀ n)) := by
          rw [← hEq]; rfl
        linarith
      have hev : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
          @norm _ (V.normedGroup n).toNorm (r₀ n) < M + 1 :=
        eventually_lt_of_stdPart_lt hx hst
      let r : ∀ n, V.carrier n := fun n =>
        if @norm _ (V.normedGroup n).toNorm (r₀ n) ≤ M + 1 then r₀ n
        else @Zero.zero _ (V.normedGroup n).toZero
      have hr_eq : UltraProd.mk r = UltraProd.mk r₀ :=
        Quotient.sound (hev.mono fun n hn => by dsimp only [r]; rw [if_pos (le_of_lt hn)])
      refine ⟨r, hr_eq ▸ hx, ?_, fun _ n => ?_⟩
      · have hsub : (⟨UltraProd.mk r, hr_eq ▸ hx⟩ : V.FinSpace) = ⟨UltraProd.mk r₀, hx⟩ :=
          Subtype.ext hr_eq
        rw [hsub]
        exact hEq
      · dsimp only [r]
        split_ifs with hle
        · exact hle
        · let _ := V.normedGroup n
          change ‖(0 : V.carrier n)‖ ≤ M + 1
          rw [norm_zero]; linarith
    · exact ⟨r₀, hx, hEq, fun h => (hv h).elim⟩
  choose r hr hrEq hrBd using hr_ex
  have hbuild_meas : ∀ l n, @StronglyMeasurable _ _
      (V.normedGroup n).toUniformSpace.toTopologicalSpace (P.measSpace n)
      (buildSimpleLift P V A r l n) := by
    intro l n
    let _ := P.measSpace n
    let _ := V.normedGroup n
    induction l with
    | nil =>
      change StronglyMeasurable fun _ : P.carrier n => (0 : V.carrier n)
      exact stronglyMeasurable_const
    | cons v vs ih =>
      change StronglyMeasurable fun y : P.carrier n =>
        if y ∈ A v n then r v n else buildSimpleLift P V A r vs n y
      exact StronglyMeasurable.ite (hAm v n) stronglyMeasurable_const ih
  have hbuild_bd : ∀ l, (∀ v ∈ l, ‖v‖ ≤ M) → ∀ n y,
      @norm _ (V.normedGroup n).toNorm (buildSimpleLift P V A r l n y) ≤ M + 1 := by
    intro l hl n y
    induction l with
    | nil =>
      let _ := V.normedGroup n
      change ‖(0 : V.carrier n)‖ ≤ M + 1
      rw [norm_zero]; linarith
    | cons v vs ih =>
      simp only [buildSimpleLift]
      split_ifs
      · exact hrBd v (hl v List.mem_cons_self) n
      · exact ih (fun w hw => hl w (List.mem_cons_of_mem v hw))
  have hbuild_fin : ∀ l (x : ∀ n, P.carrier n),
      V.IsFinite (UltraProd.mk fun n => buildSimpleLift P V A r l n (x n)) := by
    intro l x
    induction l with
    | nil =>
      change 0 ≤ ArchimedeanClass.mk (Hyperreal.ofSeq _)
      have h0 : (fun n => @norm _ (V.normedGroup n).toNorm
          (buildSimpleLift P V A r [] n (x n))) = fun _ => (0 : ℝ) := by
        funext n
        let _ := V.normedGroup n
        change ‖(0 : V.carrier n)‖ = 0
        exact norm_zero
      rw [h0]; change 0 ≤ ArchimedeanClass.mk (0 : Hyperreal); simp
    | cons v vs ih =>
      by_cases hv : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), x n ∈ A v n
      · have heq : UltraProd.mk (fun n => buildSimpleLift P V A r (v :: vs) n (x n)) =
            UltraProd.mk (r v) :=
          Quotient.sound (hv.mono fun n hn => by simp only [buildSimpleLift, if_pos hn])
        rw [heq]; exact hr v
      · have hnv : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), x n ∉ A v n :=
          (hyperfilter ℕ).eventually_not.mpr hv
        have heq : UltraProd.mk (fun n => buildSimpleLift P V A r (v :: vs) n (x n)) =
            UltraProd.mk (fun n => buildSimpleLift P V A r vs n (x n)) :=
          Quotient.sound (hnv.mono fun n hn => by simp only [buildSimpleLift, if_neg hn])
        rw [heq]; exact ih
  have hbuild_val : ∀ l (x : ∀ n, P.carrier n) (w : V.Hull),
      w ∈ l →
      (∀ v ∈ l, (UltraProd.mk x ∈ P.internalSet (A v) ↔ v = w)) →
      UltraProd.mk (fun n => buildSimpleLift P V A r l n (x n)) = UltraProd.mk (r w) := by
    intro l x w hwl huniq
    induction l with
    | nil => cases hwl
    | cons v vs ih =>
      by_cases hvw : v = w
      · subst hvw
        have hv : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), x n ∈ A v n :=
          (huniq v List.mem_cons_self).mpr rfl
        exact Quotient.sound (hv.mono fun n hn => by simp only [buildSimpleLift, if_pos hn])
      · have hnv : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), x n ∉ A v n :=
          (hyperfilter ℕ).eventually_not.mpr (fun h => hvw ((huniq v List.mem_cons_self).mp h))
        have hwvs : w ∈ vs := by
          rcases List.mem_cons.mp hwl with rfl | h
          · exact (hvw rfl).elim
          · exact h
        have heq : UltraProd.mk (fun n => buildSimpleLift P V A r (v :: vs) n (x n)) =
            UltraProd.mk (fun n => buildSimpleLift P V A r vs n (x n)) :=
          Quotient.sound (hnv.mono fun n hn => by simp only [buildSimpleLift, if_neg hn])
        rw [heq]
        exact ih hwvs (fun u hu => huniq u (List.mem_cons_of_mem v hu))
  refine ⟨buildSimpleLift P V A r L, hbuild_meas L, ?_, ?_⟩
  · intro hsbd n y
    refine hbuild_bd L (fun v hv => ?_) n y
    obtain ⟨ω, rfl⟩ := SimpleFunc.mem_range.mp ((hLmem v).mp hv)
    exact hsbd ω
  · have hnull : P.loebMeasure (⋃ v ∈ s.range, symmDiff (s ⁻¹' {v}) (P.internalSet (A v))) = 0 := by
      refine le_antisymm ?_ bot_le
      calc P.loebMeasure (⋃ v ∈ s.range, symmDiff (s ⁻¹' {v}) (P.internalSet (A v)))
          ≤ ∑ v ∈ s.range, P.loebMeasure (symmDiff (s ⁻¹' {v}) (P.internalSet (A v))) :=
            measure_biUnion_finset_le _ _
        _ = 0 := by simp [hA0]
    have hae : ∀ᵐ ω ∂P.loebMeasure,
        ω ∉ ⋃ v ∈ s.range, symmDiff (s ⁻¹' {v}) (P.internalSet (A v)) :=
      compl_mem_ae_iff.mpr (by simpa using hnull)
    filter_upwards [hae] with ω hω x hx
    subst hx
    have hfin := hbuild_fin L x
    refine ⟨hfin, ?_⟩
    have huniq : ∀ v ∈ L, (UltraProd.mk x ∈ P.internalSet (A v) ↔ v = s (UltraProd.mk x)) := by
      intro v hv
      have hvr : v ∈ s.range := (hLmem v).mp hv
      have hnot : UltraProd.mk x ∉ symmDiff (s ⁻¹' {v}) (P.internalSet (A v)) :=
        fun h => hω (Set.mem_biUnion hvr h)
      constructor
      · intro hA
        have : UltraProd.mk x ∈ s ⁻¹' {v} := by
          by_contra hc; exact hnot (Or.inr ⟨hA, hc⟩)
        exact this.symm
      · intro heq
        by_contra hA
        exact hnot (Or.inl ⟨heq.symm, hA⟩)
    have heq := hbuild_val L x (s (UltraProd.mk x))
      ((hLmem _).mpr (SimpleFunc.mem_range_self s _)) huniq
    have hmk : V.hullMk ⟨UltraProd.mk (fun n => buildSimpleLift P V A r L n (x n)), hfin⟩ =
        V.hullMk ⟨UltraProd.mk (r (s (UltraProd.mk x))), hr (s (UltraProd.mk x))⟩ := by
      congr 1
      exact Subtype.ext heq
    rw [hmk, hrEq]

private lemma choose_fast_subseq {α E : Type} [MeasurableSpace α] [NormedAddCommGroup E]
    (μ : Measure α) [IsProbabilityMeasure μ] (f : α → E) (hf : AEStronglyMeasurable f μ)
    (s : ℕ → SimpleFunc α E)
    (hs_tend : ∀ᵐ ω ∂μ, Tendsto (fun k => s k ω) atTop (𝓝 (f ω))) :
    ∃ k0 : ℕ → ℕ, ∀ j : ℕ,
      μ {ω | (2 : ℝ)⁻¹ ^ (j + 2) < ‖s (k0 j) ω - f ω‖} <
        ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (j + 2)) := by
  let g := hf.mk f
  have hg : StronglyMeasurable g := hf.stronglyMeasurable_mk
  have hfg : f =ᵐ[μ] g := hf.ae_eq_mk
  have hsubseq : ∀ j : ℕ, ∃ k : ℕ,
      μ {ω | (2 : ℝ)⁻¹ ^ (j + 2) < ‖s k ω - f ω‖} <
        ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (j + 2)) := by
    intro j
    let T : ℕ → Set α := fun N => ⋃ k ≥ N, {ω | (2 : ℝ)⁻¹ ^ (j + 2) < ‖s k ω - g ω‖}
    have hT_anti : Antitone T := fun a b hab ω hω => by
      obtain ⟨k, hk, hmem⟩ := Set.mem_iUnion₂.mp hω
      exact Set.mem_iUnion₂.mpr ⟨k, le_trans hab hk, hmem⟩
    have hs_tend_g : ∀ᵐ ω ∂μ, Tendsto (fun k => s k ω) atTop (𝓝 (g ω)) := by
      filter_upwards [hs_tend, hfg] with ω htend heq
      rwa [← heq]
    have hT_null : μ (⋂ N, T N) = 0 := by
      refine measure_mono_null (fun ω hω => ?_) (ae_iff.mp hs_tend_g)
      intro htend
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend ((2 : ℝ)⁻¹ ^ (j + 2)) (by positivity)
      obtain ⟨k, hk, hmem⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp hω N)
      have hlt := hN k hk
      rw [dist_eq_norm] at hlt
      exact not_lt.mpr (le_of_lt hlt) hmem
    have hT_meas : ∀ N, NullMeasurableSet (T N) μ := fun N => by
      refine NullMeasurableSet.iUnion fun k => NullMeasurableSet.iUnion fun _ => ?_
      have hmeas : Measurable (fun ω => ‖s k ω - g ω‖) :=
        ((s k).stronglyMeasurable.sub hg).norm.measurable
      exact (hmeas measurableSet_Ioi).nullMeasurableSet
    have htend0 : Tendsto (fun N => μ (T N)) atTop (𝓝 (μ (⋂ N, T N))) :=
      tendsto_measure_iInter_atTop hT_meas hT_anti ⟨0, measure_ne_top _ _⟩
    rw [hT_null] at htend0
    have hpos : (0 : ENNReal) < ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (j + 2)) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.mp htend0)
      (ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (j + 2)) / 2)
      (ENNReal.div_pos hpos.ne' ENNReal.ofNat_ne_top)
    refine ⟨N, ?_⟩
    have hsub : μ {ω | (2 : ℝ)⁻¹ ^ (j + 2) < ‖s N ω - f ω‖} ≤ μ (T N) := by
      refine measure_mono_ae ?_
      filter_upwards [hfg] with ω heq hω
      refine Set.mem_iUnion₂.mpr ⟨N, le_rfl, ?_⟩
      change (2 : ℝ)⁻¹ ^ (j + 2) < ‖s N ω - g ω‖
      rw [← heq]
      exact hω
    calc μ {ω | (2 : ℝ)⁻¹ ^ (j + 2) < ‖s N ω - f ω‖}
        ≤ μ (T N) := hsub
      _ ≤ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (j + 2)) / 2 := hN N le_rfl
      _ < ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (j + 2)) :=
          ENNReal.half_lt_self hpos.ne' ENNReal.ofReal_ne_top
  exact Classical.axiomOfChoice hsubseq

private lemma diagonalize_internal_lifts (P : InternalProbSpace) (V : InternalNormedSpace)
    (f : P.Omega → V.Hull)
    (hf : @AEStronglyMeasurable _ _ _ P.loebMeasSpace _ f P.loebMeasure)
    (s : ℕ → @SimpleFunc P.Omega P.loebMeasSpace V.Hull)
    (hs_tend : ∀ᵐ ω ∂P.loebMeasure, Tendsto (fun k => s k ω) atTop (𝓝 (f ω)))
    (M : ℝ) (hM : 0 ≤ M) :
    ∃ (F : P.Omega → V.Space),
      IsInternalMeasFun P V F ∧
      ((∀ k ω, ‖s k ω‖ ≤ M) → ∀ ω, V.IsFinite (F ω)) ∧
      (∀ᵐ ω ∂P.loebMeasure, ∃ hfin : V.IsFinite (F ω), V.hullMk ⟨F ω, hfin⟩ = f ω) := by
  classical
  let _ : MeasurableSpace P.Omega := P.loebMeasSpace
  have : IsProbabilityMeasure P.loebMeasure := isProbabilityMeasure_loebMeasure P
  obtain ⟨k0, hk0⟩ := choose_fast_subseq P.loebMeasure f hf s hs_tend
  have hS_ex : ∀ j : ℕ, ∃ S : ∀ n, P.carrier n → V.carrier n,
      (∀ n, @StronglyMeasurable _ _
        (V.normedGroup n).toUniformSpace.toTopologicalSpace (P.measSpace n) (S n)) ∧
      ((∀ k ω, ‖s k ω‖ ≤ M) → ∀ n y, @norm _ (V.normedGroup n).toNorm (S n y) ≤ M + 1) ∧
      (∀ᵐ ω ∂P.loebMeasure, ∀ (x : ∀ n, P.carrier n), ω = UltraProd.mk x →
        ∃ hfin : V.IsFinite (UltraProd.mk fun n => S n (x n)),
          V.hullMk ⟨UltraProd.mk fun n => S n (x n), hfin⟩ = s (k0 j) ω) := by
    intro j
    obtain ⟨S, hSm, hSbd, hSae⟩ := lift_simpleFunc P V (s (k0 j)) M hM
    exact ⟨S, hSm, fun hbd => hSbd (hbd (k0 j)), hSae⟩
  choose S hSm hSbd hSae using hS_ex
  let E : ℕ → ∀ n, Set (P.carrier n) := fun j n =>
    {y : P.carrier n | (2 : ℝ)⁻¹ ^ j ≤
      @norm _ (V.normedGroup n).toNorm
        (@HAdd.hAdd _ _ _ (@instHAdd _ (V.normedGroup n).toAdd) (S (j + 1) n y)
          (@Neg.neg _ (V.normedGroup n).toNeg (S j n y)))}
  have hEm : ∀ j n, @MeasurableSet _ (P.measSpace n) (E j n) := by
    intro j n
    let _ := P.measSpace n
    let _ := V.normedGroup n
    have hdiff : StronglyMeasurable (fun y => S (j + 1) n y + -S j n y) :=
      (hSm (j + 1) n).add (hSm j n).neg
    exact hdiff.norm.measurable measurableSet_Ici
  have hEstep : ∀ j : ℕ, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      (P.measure n (E j n)).toReal < (2 : ℝ)⁻¹ ^ j := by
    intro j
    have hle : P.loebMeasure (P.internalSet (E j)) < ENNReal.ofReal ((2 : ℝ)⁻¹ ^ j) := by
      have hae_both := (hSae j).and (hSae (j + 1))
      have hnull_sub : P.loebMeasure (P.internalSet (E j)) ≤
          P.loebMeasure ({ω | (2 : ℝ)⁻¹ ^ (j + 2) < ‖s (k0 j) ω - f ω‖} ∪
            {ω | (2 : ℝ)⁻¹ ^ (j + 1 + 2) < ‖s (k0 (j + 1)) ω - f ω‖}) := by
        refine measure_mono_ae ?_
        filter_upwards [hae_both] with ω ⟨h1, h2⟩ hωE
        obtain ⟨x, rfl⟩ := Quotient.exists_rep ω
        obtain ⟨hfin1, hmk1⟩ := h1 x rfl
        obtain ⟨hfin2, hmk2⟩ := h2 x rfl
        have hdist_ge : (2 : ℝ)⁻¹ ^ j ≤ dist (s (k0 (j + 1)) (UltraProd.mk x))
            (s (k0 j) (UltraProd.mk x)) := by
          change V.hullMk ⟨UltraProd.mk fun n => S j n (x n), hfin1⟩ = s (k0 j) (UltraProd.mk x) at hmk1
          change V.hullMk ⟨UltraProd.mk fun n => S (j + 1) n (x n), hfin2⟩ = s (k0 (j + 1)) (UltraProd.mk x) at hmk2
          rw [← hmk1, ← hmk2]
          change (2 : ℝ)⁻¹ ^ j ≤ stdPart (Hyperreal.ofSeq _)
          have hfin_diff : 0 ≤ ArchimedeanClass.mk (Hyperreal.ofSeq fun n =>
              @norm _ (V.normedGroup n).toNorm
                (@HAdd.hAdd _ _ _ (@instHAdd _ (V.normedGroup n).toAdd) (S (j + 1) n (x n))
                  (@Neg.neg _ (V.normedGroup n).toNeg (S j n (x n))))) := by
            change 0 ≤ ArchimedeanClass.mk (Hyperreal.ofSeq _) at hfin1 hfin2
            have htri : Hyperreal.ofSeq (fun n => @norm _ (V.normedGroup n).toNorm
                (@HAdd.hAdd _ _ _ (@instHAdd _ (V.normedGroup n).toAdd) (S (j + 1) n (x n))
                  (@Neg.neg _ (V.normedGroup n).toNeg (S j n (x n))))) ≤
                Hyperreal.ofSeq (fun n => @norm _ (V.normedGroup n).toNorm (S (j + 1) n (x n))) +
                Hyperreal.ofSeq (fun n => @norm _ (V.normedGroup n).toNorm (S j n (x n))) :=
              (Hyperreal.ofSeq_le_ofSeq).mpr (Eventually.of_forall fun n => by
                let _ := V.normedGroup n
                have h := norm_add_le (S (j + 1) n (x n)) (-S j n (x n))
                rwa [norm_neg] at h)
            have hnn : (0 : Hyperreal) ≤ Hyperreal.ofSeq (fun n => @norm _ (V.normedGroup n).toNorm
                (@HAdd.hAdd _ _ _ (@instHAdd _ (V.normedGroup n).toAdd) (S (j + 1) n (x n))
                  (@Neg.neg _ (V.normedGroup n).toNeg (S j n (x n))))) :=
              hyperreal_ofSeq_nonneg_of_forall fun n => by let _ := V.normedGroup n; exact norm_nonneg _
            exact le_trans (le_trans (le_min hfin2 hfin1) (min_le_mk_add _ _))
              (ArchimedeanClass.mk_antitoneOn hnn (hnn.trans htri) htri)
          exact le_stdPart_of_le ofRealOrderRingHom hfin_diff (hyperreal_ofReal_le_ofSeq hωE)
        by_contra hnot
        have hnot1 : ‖s (k0 j) (UltraProd.mk x) - f (UltraProd.mk x)‖ ≤ (2 : ℝ)⁻¹ ^ (j + 2) :=
          not_lt.mp fun h => hnot (Or.inl h)
        have hnot2 : ‖s (k0 (j + 1)) (UltraProd.mk x) - f (UltraProd.mk x)‖ ≤
            (2 : ℝ)⁻¹ ^ (j + 1 + 2) := not_lt.mp fun h => hnot (Or.inr h)
        have htri : dist (s (k0 (j + 1)) (UltraProd.mk x)) (s (k0 j) (UltraProd.mk x)) ≤
            ‖s (k0 (j + 1)) (UltraProd.mk x) - f (UltraProd.mk x)‖ +
            ‖s (k0 j) (UltraProd.mk x) - f (UltraProd.mk x)‖ := by
          calc dist (s (k0 (j + 1)) (UltraProd.mk x)) (s (k0 j) (UltraProd.mk x))
              ≤ dist (s (k0 (j + 1)) (UltraProd.mk x)) (f (UltraProd.mk x)) +
                dist (f (UltraProd.mk x)) (s (k0 j) (UltraProd.mk x)) := dist_triangle _ _ _
            _ = ‖s (k0 (j + 1)) (UltraProd.mk x) - f (UltraProd.mk x)‖ +
                ‖s (k0 j) (UltraProd.mk x) - f (UltraProd.mk x)‖ := by
                  rw [dist_eq_norm, dist_comm, dist_eq_norm]
        have hpow : (0 : ℝ) < (2 : ℝ)⁻¹ ^ j := by positivity
        have hsum_lt : (2 : ℝ)⁻¹ ^ (j + 1 + 2) + (2 : ℝ)⁻¹ ^ (j + 2) < (2 : ℝ)⁻¹ ^ j := by
          rw [pow_add, pow_add, pow_add]; norm_num; nlinarith
        linarith
      calc P.loebMeasure (P.internalSet (E j))
          ≤ P.loebMeasure ({ω | (2 : ℝ)⁻¹ ^ (j + 2) < ‖s (k0 j) ω - f ω‖} ∪
              {ω | (2 : ℝ)⁻¹ ^ (j + 1 + 2) < ‖s (k0 (j + 1)) ω - f ω‖}) := hnull_sub
        _ ≤ P.loebMeasure {ω | (2 : ℝ)⁻¹ ^ (j + 2) < ‖s (k0 j) ω - f ω‖} +
            P.loebMeasure {ω | (2 : ℝ)⁻¹ ^ (j + 1 + 2) < ‖s (k0 (j + 1)) ω - f ω‖} :=
            measure_union_le _ _
        _ < ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (j + 2)) + ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (j + 1 + 2)) :=
            ENNReal.add_lt_add (hk0 j) (hk0 (j + 1))
        _ ≤ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ j) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hpow : (0 : ℝ) < (2 : ℝ)⁻¹ ^ j := by positivity
            rw [pow_add, pow_add, pow_add]; norm_num; nlinarith
    rw [(loebMeasure_internalSet P (E j) (hEm j)).2] at hle
    exact eventually_lt_of_stdPart_lt (internalProb_isFinite P (E j))
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hle)
  let Q : ℕ → ℕ → Prop := fun n M => ∀ j < M, (P.measure n (E j n)).toReal < (2 : ℝ)⁻¹ ^ j
  have hQ : ∀ M : ℕ, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), Q n M := by
    intro M
    have hfin : ∀ j ∈ Finset.range M, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
        (P.measure n (E j n)).toReal < (2 : ℝ)⁻¹ ^ j := fun j _ => hEstep j
    exact ((Filter.eventually_all_finset (Finset.range M)).mpr hfin).mono fun n hn j hj =>
      hn j (Finset.mem_range.mpr hj)
  let m : ℕ → ℕ := fun n => Nat.findGreatest (Q n) n
  let Fn : ∀ n, P.carrier n → V.carrier n := fun n => S (m n) n
  let F : P.Omega → V.Space :=
    Quotient.lift (fun x : ∀ n, P.carrier n => UltraProd.mk fun n => Fn n (x n))
      (fun _ _ h => Quotient.sound (h.mono fun _ hx => congrArg _ hx))
  have hF_meas : IsInternalMeasFun P V F := ⟨Fn, fun n => hSm (m n) n, fun _ => rfl⟩
  have hF_bd : (∀ k ω, ‖s k ω‖ ≤ M) → ∀ ω, V.IsFinite (F ω) := by
    intro hsbd ω
    obtain ⟨x, rfl⟩ := Quotient.exists_rep ω
    exact isFinite_of_eventually_norm_le
      (Eventually.of_forall fun n => by let _ := V.normedGroup n; exact norm_nonneg _)
      (Eventually.of_forall fun n => hSbd (m n) hsbd n (x n))
  refine ⟨F, hF_meas, hF_bd, ?_⟩
  let B : ℕ → ∀ n, Set (P.carrier n) := fun k n =>
    {y : P.carrier n | 2 * (2 : ℝ)⁻¹ ^ k <
      @norm _ (V.normedGroup n).toNorm
        (@HAdd.hAdd _ _ _ (@instHAdd _ (V.normedGroup n).toAdd) (Fn n y)
          (@Neg.neg _ (V.normedGroup n).toNeg (S k n y)))}
  have hBm : ∀ k n, @MeasurableSet _ (P.measSpace n) (B k n) := by
    intro k n
    let _ := P.measSpace n
    let _ := V.normedGroup n
    have hdiff : StronglyMeasurable (fun y => Fn n y + -S k n y) :=
      (hSm (m n) n).add (hSm k n).neg
    exact hdiff.norm.measurable measurableSet_Ioi
  have hB_meas : ∀ k : ℕ, P.loebMeasure (P.internalSet (B k)) ≤
      ENNReal.ofReal (2 * (2 : ℝ)⁻¹ ^ k) := by
    intro k
    rw [(loebMeasure_internalSet P (B k) (hBm k)).2]
    refine ENNReal.ofReal_le_ofReal ?_
    refine stdPart_ofSeq_le (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_
    filter_upwards [nat_findGreatest_ge hQ k] with n hkn
    change k ≤ m n at hkn
    have hQm : Q n (m n) :=
      Nat.findGreatest_spec (Nat.zero_le n) (fun j hj => (Nat.not_lt_zero j hj).elim)
    have hsub : B k n ⊆ ⋃ j ∈ Finset.Ico k (m n), E j n := by
      intro y hy
      by_contra hnot
      rw [Set.mem_iUnion₂] at hnot
      push Not at hnot
      let _ := V.normedGroup n
      have htel : ∀ r, k ≤ r → r ≤ m n →
          ‖S r n y + -S k n y‖ ≤ ∑ j ∈ Finset.Ico k r, (2 : ℝ)⁻¹ ^ j := by
        intro r hkr hrm
        induction r, hkr using Nat.le_induction with
        | base => simp
        | succ t hkt ih =>
          have hnot_t : ‖S (t + 1) n y + -S t n y‖ < (2 : ℝ)⁻¹ ^ t :=
            not_le.mp (hnot t (Finset.mem_Ico.mpr ⟨hkt, lt_of_lt_of_le (Nat.lt_succ_self t) hrm⟩))
          have hsplit : S (t + 1) n y + -S k n y =
              (S (t + 1) n y + -S t n y) + (S t n y + -S k n y) := by
            rw [add_assoc, neg_add_cancel_left]
          calc ‖S (t + 1) n y + -S k n y‖
              ≤ ‖S (t + 1) n y + -S t n y‖ + ‖S t n y + -S k n y‖ := by
                rw [hsplit]; exact norm_add_le _ _
            _ ≤ (2 : ℝ)⁻¹ ^ t + ∑ j ∈ Finset.Ico k t, (2 : ℝ)⁻¹ ^ j :=
                add_le_add (le_of_lt hnot_t) (ih (le_trans (Nat.le_succ t) hrm))
            _ = ∑ j ∈ Finset.Ico k (t + 1), (2 : ℝ)⁻¹ ^ j := by
                rw [Finset.sum_Ico_succ_top hkt, add_comm]
      have hle_sum : ‖Fn n y + -S k n y‖ ≤ 2 * (2 : ℝ)⁻¹ ^ k :=
        le_trans (htel (m n) hkn le_rfl) (sum_Ico_two_inv_pow_le k (m n))
      exact not_lt.mpr hle_sum hy
    have : IsProbabilityMeasure (P.measure n) := P.isProb n
    calc (P.measure n (B k n)).toReal
        ≤ (P.measure n (⋃ j ∈ Finset.Ico k (m n), E j n)).toReal :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
      _ ≤ (∑ j ∈ Finset.Ico k (m n), P.measure n (E j n)).toReal :=
          ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _)
            (measure_biUnion_finset_le _ _)
      _ = ∑ j ∈ Finset.Ico k (m n), (P.measure n (E j n)).toReal :=
          ENNReal.toReal_sum fun _ _ => measure_ne_top _ _
      _ ≤ ∑ j ∈ Finset.Ico k (m n), (2 : ℝ)⁻¹ ^ j :=
          Finset.sum_le_sum fun j hj => le_of_lt (hQm j (Finset.mem_Ico.mp hj).2)
      _ ≤ 2 * (2 : ℝ)⁻¹ ^ k := sum_Ico_two_inv_pow_le k (m n)
  have hBC_null : P.loebMeasure (⋂ N : ℕ, ⋃ k ≥ N, P.internalSet (B k)) = 0 := by
    refine le_antisymm ?_ bot_le
    have hbound : ∀ N : ℕ, P.loebMeasure (⋂ M : ℕ, ⋃ k ≥ M, P.internalSet (B k)) ≤
        ∑' k : ℕ, ENNReal.ofReal (2 * (2 : ℝ)⁻¹ ^ (k + N)) := by
      intro N
      calc P.loebMeasure (⋂ M : ℕ, ⋃ k ≥ M, P.internalSet (B k))
          ≤ P.loebMeasure (⋃ k ≥ N, P.internalSet (B k)) :=
            measure_mono (Set.iInter_subset _ N)
        _ = P.loebMeasure (⋃ k : ℕ, P.internalSet (B (k + N))) := by
            congr 1; ext ω; simp only [Set.mem_iUnion, exists_prop]
            exact ⟨fun ⟨k, hk, h⟩ => ⟨k - N, by rwa [Nat.sub_add_cancel hk]⟩,
                   fun ⟨k, h⟩ => ⟨k + N, Nat.le_add_left N k, h⟩⟩
        _ ≤ ∑' k : ℕ, P.loebMeasure (P.internalSet (B (k + N))) := measure_iUnion_le _
        _ ≤ ∑' k : ℕ, ENNReal.ofReal (2 * (2 : ℝ)⁻¹ ^ (k + N)) :=
            ENNReal.tsum_le_tsum fun k => hB_meas (k + N)
    have hsum_val : ∀ N : ℕ, ∑' k : ℕ, ENNReal.ofReal (2 * (2 : ℝ)⁻¹ ^ (k + N)) =
        ENNReal.ofReal (4 * (2 : ℝ)⁻¹ ^ N) := by
      intro N
      have h2 : (fun k : ℕ => 2 * (2 : ℝ)⁻¹ ^ (k + N)) =
          fun k => (2 * (2 : ℝ)⁻¹ ^ N) * (2 : ℝ)⁻¹ ^ k := by
        funext k; rw [pow_add]; ring
      have hsumm : Summable (fun k : ℕ => 2 * (2 : ℝ)⁻¹ ^ (k + N)) := by
        rw [h2]; exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsumm, h2,
        tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      congr 1; ring
    have htend : Tendsto (fun N : ℕ => ENNReal.ofReal (4 * (2 : ℝ)⁻¹ ^ N)) atTop
        (𝓝 (ENNReal.ofReal 0)) := by
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      have h1 : Tendsto (fun N : ℕ => (2 : ℝ)⁻¹ ^ N) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using h1.const_mul 4
    rw [ENNReal.ofReal_zero] at htend
    exact ge_of_tendsto htend (Eventually.of_forall fun N => by rw [← hsum_val N]; exact hbound N)
  have hBC_ae : ∀ᵐ ω ∂P.loebMeasure, ∃ N : ℕ, ∀ k ≥ N, ω ∉ P.internalSet (B k) := by
    have hcomp : ∀ᵐ ω ∂P.loebMeasure, ω ∉ ⋂ N : ℕ, ⋃ k ≥ N, P.internalSet (B k) :=
      compl_mem_ae_iff.mpr (by simpa using hBC_null)
    filter_upwards [hcomp] with ω hω
    simpa [Set.mem_iInter, Set.mem_iUnion] using hω
  have hsk_null : P.loebMeasure
      (⋂ N : ℕ, ⋃ k ≥ N, {ω | (2 : ℝ)⁻¹ ^ (k + 2) < ‖s (k0 k) ω - f ω‖}) = 0 := by
    refine le_antisymm ?_ bot_le
    have hbound : ∀ N : ℕ,
        P.loebMeasure (⋂ M : ℕ, ⋃ k ≥ M, {ω | (2 : ℝ)⁻¹ ^ (k + 2) < ‖s (k0 k) ω - f ω‖}) ≤
        ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + N + 2)) := by
      intro N
      calc P.loebMeasure (⋂ M : ℕ, ⋃ k ≥ M, {ω | (2 : ℝ)⁻¹ ^ (k + 2) < ‖s (k0 k) ω - f ω‖})
          ≤ P.loebMeasure (⋃ k ≥ N, {ω | (2 : ℝ)⁻¹ ^ (k + 2) < ‖s (k0 k) ω - f ω‖}) :=
            measure_mono (Set.iInter_subset _ N)
        _ = P.loebMeasure (⋃ k : ℕ, {ω | (2 : ℝ)⁻¹ ^ (k + N + 2) < ‖s (k0 (k + N)) ω - f ω‖}) := by
            congr 1; ext ω; simp only [Set.mem_iUnion, exists_prop]
            exact ⟨fun ⟨k, hk, h⟩ => ⟨k - N, by rwa [Nat.sub_add_cancel hk]⟩,
                   fun ⟨k, h⟩ => ⟨k + N, Nat.le_add_left N k, h⟩⟩
        _ ≤ ∑' k : ℕ, P.loebMeasure {ω | (2 : ℝ)⁻¹ ^ (k + N + 2) < ‖s (k0 (k + N)) ω - f ω‖} :=
            measure_iUnion_le _
        _ ≤ ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + N + 2)) :=
            ENNReal.tsum_le_tsum fun k => le_of_lt (hk0 (k + N))
    have hsum_val : ∀ N : ℕ, ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + N + 2)) =
        ENNReal.ofReal (2 * (2 : ℝ)⁻¹ ^ (N + 2)) := by
      intro N
      have h2 : (fun k : ℕ => (2 : ℝ)⁻¹ ^ (k + N + 2)) =
          fun k => (2 : ℝ)⁻¹ ^ (N + 2) * (2 : ℝ)⁻¹ ^ k := by
        funext k; rw [show k + N + 2 = (N + 2) + k by omega, pow_add]
      have hsumm : Summable (fun k : ℕ => (2 : ℝ)⁻¹ ^ (k + N + 2)) := by
        rw [h2]; exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsumm, h2,
        tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      congr 1; ring
    have htend : Tendsto (fun N : ℕ => ENNReal.ofReal (2 * (2 : ℝ)⁻¹ ^ (N + 2))) atTop
        (𝓝 (ENNReal.ofReal 0)) := by
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      have h1 : Tendsto (fun N : ℕ => (2 : ℝ)⁻¹ ^ N) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using (h1.comp (tendsto_add_atTop_nat 2)).const_mul 2
    rw [ENNReal.ofReal_zero] at htend
    exact ge_of_tendsto htend (Eventually.of_forall fun N => by rw [← hsum_val N]; exact hbound N)
  have hsk_ae : ∀ᵐ ω ∂P.loebMeasure, Tendsto (fun k => s (k0 k) ω) atTop (𝓝 (f ω)) := by
    have hcomp : ∀ᵐ ω ∂P.loebMeasure,
        ω ∉ ⋂ N : ℕ, ⋃ k ≥ N, {ω | (2 : ℝ)⁻¹ ^ (k + 2) < ‖s (k0 k) ω - f ω‖} :=
      compl_mem_ae_iff.mpr (by simpa using hsk_null)
    filter_upwards [hcomp] with ω hω
    have hex : ∃ N : ℕ, ∀ k ≥ N, ‖s (k0 k) ω - f ω‖ ≤ (2 : ℝ)⁻¹ ^ (k + 2) := by
      simpa [Set.mem_iInter, Set.mem_iUnion] using hω
    obtain ⟨N, hN⟩ := hex
    rw [Metric.tendsto_atTop]
    intro ε hε
    have htend0 : Tendsto (fun k : ℕ => (2 : ℝ)⁻¹ ^ (k + 2)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 2)
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp htend0 ε hε
    refine ⟨max N K, fun k hk => ?_⟩
    rw [dist_eq_norm]
    have h1 := hN k (le_trans (le_max_left N K) hk)
    have h2 := hK k (le_trans (le_max_right N K) hk)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
    exact lt_of_le_of_lt h1 h2
  have hall_Sae : ∀ᵐ ω ∂P.loebMeasure, ∀ k : ℕ, ∀ (x : ∀ n, P.carrier n), ω = UltraProd.mk x →
      ∃ hfin : V.IsFinite (UltraProd.mk fun n => S k n (x n)),
        V.hullMk ⟨UltraProd.mk fun n => S k n (x n), hfin⟩ = s (k0 k) ω :=
    ae_all_iff.mpr hSae
  filter_upwards [hBC_ae, hsk_ae, hall_Sae] with ω ⟨N, hN⟩ hsk hallS
  obtain ⟨x, rfl⟩ := Quotient.exists_rep ω
  obtain ⟨hfinN, _⟩ := hallS N x rfl
  have hnotN : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      @norm _ (V.normedGroup n).toNorm
        (@HAdd.hAdd _ _ _ (@instHAdd _ (V.normedGroup n).toAdd) (Fn n (x n))
          (@Neg.neg _ (V.normedGroup n).toNeg (S N n (x n)))) ≤ 2 * (2 : ℝ)⁻¹ ^ N := by
    have hnot := (hyperfilter ℕ).eventually_not.mpr (hN N le_rfl)
    exact hnot.mono fun n hn => not_lt.mp hn
  have hfinF : V.IsFinite (F (UltraProd.mk x)) := by
    change 0 ≤ ArchimedeanClass.mk (Hyperreal.ofSeq _)
    have htri : Hyperreal.ofSeq (fun n => @norm _ (V.normedGroup n).toNorm (Fn n (x n))) ≤
        Hyperreal.ofSeq (fun n => @norm _ (V.normedGroup n).toNorm (S N n (x n))) +
          ofRealOrderRingHom (2 * (2 : ℝ)⁻¹ ^ N) := by
      refine (Hyperreal.ofSeq_le_ofSeq).mpr (hnotN.mono fun n hn => ?_)
      let _ := V.normedGroup n
      have hsplit : Fn n (x n) = (Fn n (x n) + -S N n (x n)) + S N n (x n) := by
        rw [add_assoc, neg_add_cancel, add_zero]
      have hnorm : ‖Fn n (x n)‖ ≤ ‖Fn n (x n) + -S N n (x n)‖ + ‖S N n (x n)‖ := by
        conv_lhs => rw [hsplit]
        exact norm_add_le (Fn n (x n) + -S N n (x n)) (S N n (x n))
      linarith
    have hnn : (0 : Hyperreal) ≤ Hyperreal.ofSeq (fun n => @norm _ (V.normedGroup n).toNorm (Fn n (x n))) :=
      hyperreal_ofSeq_nonneg_of_forall fun n => by let _ := V.normedGroup n; exact norm_nonneg _
    have hsum_fin : 0 ≤ ArchimedeanClass.mk
        (Hyperreal.ofSeq (fun n => @norm _ (V.normedGroup n).toNorm (S N n (x n))) +
          ofRealOrderRingHom (2 * (2 : ℝ)⁻¹ ^ N)) :=
      le_trans (le_min hfinN (mk_map_nonneg_of_archimedean ofRealOrderRingHom _)) (min_le_mk_add _ _)
    exact le_trans hsum_fin (ArchimedeanClass.mk_antitoneOn hnn (hnn.trans htri) htri)
  refine ⟨hfinF, ?_⟩
  have htendF : Tendsto (fun k => s (k0 k) (UltraProd.mk x)) atTop
      (𝓝 (V.hullMk ⟨F (UltraProd.mk x), hfinF⟩)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have htend0 : Tendsto (fun k : ℕ => 2 * (2 : ℝ)⁻¹ ^ k) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => (2 : ℝ)⁻¹ ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using h1.const_mul 2
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp htend0 ε hε
    refine ⟨max N K, fun k hk => ?_⟩
    obtain ⟨hfink, hmkk⟩ := hallS k x rfl
    change V.hullMk ⟨UltraProd.mk fun n => S k n (x n), hfink⟩ = s (k0 k) (UltraProd.mk x) at hmkk
    rw [dist_comm, ← hmkk]
    have hnotk : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
        @norm _ (V.normedGroup n).toNorm
          (@HAdd.hAdd _ _ _ (@instHAdd _ (V.normedGroup n).toAdd) (Fn n (x n))
            (@Neg.neg _ (V.normedGroup n).toNeg (S k n (x n)))) ≤ 2 * (2 : ℝ)⁻¹ ^ k :=
      ((hyperfilter ℕ).eventually_not.mpr (hN k (le_trans (le_max_left N K) hk))).mono fun _ h =>
        not_lt.mp h
    have hle := hull_dist_hullMk_le V hfinF hfink hnotk
    have hK' := hK k (le_trans (le_max_right N K) hk)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hK'
    exact lt_of_le_of_lt hle hK'
  exact tendsto_nhds_unique htendF hsk

/-! ### Section 4: Standard Normed Space `E` vs. Nonstandard Hull `^*Ê` -/

private lemma standardToHull_norm (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) :
    ‖standardToHull E x‖ = ‖x‖ := by
  change stdPart (ofRealOrderRingHom ‖x‖) = ‖x‖
  exact stdPart_map_real ofRealOrderRingHom ‖x‖

private lemma standardToHull_surjective_iff (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Function.Surjective (standardToHull E) ↔ FiniteDimensional ℝ E := by
  constructor
  · intro hsurj
    refine FiniteDimensional.of_isCompact_closedBall₀ (𝕜 := ℝ) zero_lt_one ?_
    rw [isCompact_iff_isSeqCompact]
    intro x hx
    have hx_le : ∀ n, ‖x n‖ ≤ 1 := fun n => by
      have h := Metric.mem_closedBall.mp (hx n)
      rwa [dist_zero_right] at h
    have hx_fin : (ofStandard E).IsFinite (UltraProd.mk x) :=
      isFinite_of_eventually_norm_le
        (Eventually.of_forall fun n => norm_nonneg (x n))
        (Eventually.of_forall hx_le)
    obtain ⟨y, hy⟩ := hsurj ((ofStandard E).hullMk ⟨UltraProd.mk x, hx_fin⟩)
    have hy_mem : y ∈ Metric.closedBall (0 : E) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, ← standardToHull_norm E y, hy]
      change stdPart (Hyperreal.ofSeq fun n => ‖x n‖) ≤ 1
      exact stdPart_ofSeq_le
        (Eventually.of_forall fun n => norm_nonneg (x n))
        (Eventually.of_forall hx_le)
    have hinf : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ‖x n - y‖ < ε := by
      intro ε hε
      have hdist : dist ((ofStandard E).hullMk ⟨UltraProd.mk x, hx_fin⟩) (standardToHull E y) < ε := by
        rw [hy, dist_self]; exact hε
      have hev := eventually_norm_sub_lt_of_hull_dist_lt (ofStandard E) hx_fin
        (mk_map_nonneg_of_archimedean ofRealOrderRingHom ‖y‖) hdist
      exact hev.mono fun n hn => by rw [sub_eq_add_neg]; exact hn
    have hnext : ∀ (k prev : ℕ), ∃ n : ℕ, prev < n ∧ ‖x n - y‖ < (k + 1 : ℝ)⁻¹ := by
      intro k prev
      have hev : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), prev + 1 ≤ n ∧ ‖x n - y‖ < (k + 1 : ℝ)⁻¹ :=
        (eventually_ge_hyperfilter (prev + 1)).and (hinf _ (by positivity))
      obtain ⟨n, hn1, hn2⟩ := hev.exists
      exact ⟨n, by omega, hn2⟩
    let φ : ℕ → ℕ := Nat.rec (hnext 0 0).choose fun k prev => (hnext (k + 1) prev).choose
    have hφ_mono : StrictMono φ :=
      strictMono_nat_of_lt_succ fun k => (hnext (k + 1) (φ k)).choose_spec.1
    have hφ_bound : ∀ k, ‖x (φ k) - y‖ < (k + 1 : ℝ)⁻¹ := by
      intro k
      cases k with
      | zero => exact (hnext 0 0).choose_spec.2
      | succ k => exact (hnext (k + 1) (φ k)).choose_spec.2
    refine ⟨y, hy_mem, φ, hφ_mono, ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    refine ⟨K, fun k hk => ?_⟩
    rw [Function.comp_apply, dist_eq_norm]
    have hle : ((k + 1 : ℝ)⁻¹) ≤ ((K + 1 : ℝ)⁻¹) := by
      rw [inv_le_inv₀ (by positivity) (by positivity)]
      exact_mod_cast Nat.add_le_add_right hk 1
    exact lt_trans (hφ_bound k) (lt_of_le_of_lt hle (by simpa [one_div] using hK))
  · intro hfd z
    obtain ⟨⟨u, hu⟩, rfl⟩ := Quotient.exists_rep z
    obtain ⟨x, rfl⟩ := Quotient.exists_rep u
    have : FiniteDimensional ℝ E := hfd
    have : ProperSpace E := inferInstance
    let x' : ℕ → E := x
    let R : ℝ := stdPart (Hyperreal.ofSeq fun n => ‖x' n‖) + 1
    have hlt : stdPart (Hyperreal.ofSeq fun n => ‖x' n‖) < R := by linarith
    have hev : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), x' n ∈ Metric.closedBall (0 : E) R := by
      have h1 := eventually_lt_of_stdPart_lt hu hlt
      exact h1.mono fun n hn => by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact le_of_lt hn
    have hcomp : IsCompact (Metric.closedBall (0 : E) R) := isCompact_closedBall (0 : E) R
    let F : Ultrafilter E := (hyperfilter ℕ).map x'
    have hmem : Metric.closedBall (0 : E) R ∈ F := hev
    obtain ⟨y, _, hy⟩ := (isCompact_iff_ultrafilter_le_nhds'.mp hcomp) F hmem
    refine ⟨y, ?_⟩
    refine eq_of_dist_eq_zero ?_
    refine le_antisymm ?_ dist_nonneg
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    have hnhds : Metric.ball y ε ∈ 𝓝 y := Metric.ball_mem_nhds y hε
    have hball : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ‖y - x' n‖ ≤ ε := by
      have h1 : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), x' n ∈ Metric.ball y ε := hy hnhds
      exact h1.mono fun n hn => by
        rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hn
        exact le_of_lt hn
    exact hull_dist_hullMk_le (ofStandard E)
      (mk_map_nonneg_of_archimedean ofRealOrderRingHom ‖y‖) hu
      (hball.mono fun n hn => by change ‖y + -x' n‖ ≤ ε; rwa [← sub_eq_add_neg])

end OMA.P_mo_378822

/-- Verified solution to `OMA.S_mo_378822.main` (mo-378822). -/
theorem OMA.solution : type_of% @OMA.S_mo_378822.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P
    refine ⟨fun A hA => OMA.P_mo_378822.loebMeasure_internalSet P A hA,
      OMA.P_mo_378822.isProbabilityMeasure_loebMeasure P,
      fun E hE => OMA.P_mo_378822.loeb_approx_internal P E hE⟩
  · intro V
    exact OMA.P_mo_378822.completeSpace_hull V
  · intro P V f hf
    let _ : MeasurableSpace P.Omega := P.loebMeasSpace
    let g := hf.mk f
    have hg : MeasureTheory.StronglyMeasurable g := hf.stronglyMeasurable_mk
    have hfg : f =ᵐ[P.loebMeasure] g := hf.ae_eq_mk
    refine ⟨?_, ?_⟩
    · have htend : ∀ᵐ ω ∂P.loebMeasure, Filter.Tendsto (fun k => hg.approx k ω) Filter.atTop (nhds (f ω)) := by
        filter_upwards [hfg] with ω hω
        rw [hω]
        exact hg.tendsto_approx ω
      obtain ⟨F, hFm, _, hFae⟩ :=
        OMA.P_mo_378822.diagonalize_internal_lifts P V f hf hg.approx htend 0 le_rfl
      exact ⟨F, hFm, hFae⟩
    · rintro ⟨M, hM⟩
      let M' := max M 0
      have hM' : 0 ≤ M' := le_max_right M 0
      have htend : ∀ᵐ ω ∂P.loebMeasure,
          Filter.Tendsto (fun k => hg.approxBounded M' k ω) Filter.atTop (nhds (f ω)) := by
        filter_upwards [hfg] with ω hω
        rw [hω]
        exact hg.tendsto_approxBounded_of_norm_le (by rw [← hω]; exact le_trans (hM ω) (le_max_left M 0))
      have hbd : ∀ k ω, ‖hg.approxBounded M' k ω‖ ≤ M' := fun k ω =>
        hg.norm_approxBounded_le hM' k ω
      obtain ⟨F, hFm, hFfin, hFae⟩ :=
        OMA.P_mo_378822.diagonalize_internal_lifts P V f hf (hg.approxBounded M') htend M' hM'
      refine ⟨F, hFfin hbd, hFm, ?_⟩
      filter_upwards [hFae] with ω ⟨_, hEq⟩
      exact hEq
  · intro E _ _
    exact ⟨OMA.P_mo_378822.standardToHull_norm E,
      OMA.P_mo_378822.standardToHull_surjective_iff E⟩
