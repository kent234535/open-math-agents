import OMAStatements.S_mo_322443
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.HahnBanach

open OMA.S_mo_322443 MeasureTheory
open scoped InnerProductSpace CompactlySupported

/-!
### Section 1: Elementary Operations on `SectionSpace` and Canonical Variation Functional
-/

private noncomputable def scalarMulSection {X : Type*} [TopologicalSpace X] {N : ℕ}
    {P : X → (EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N))}
    (u : C(X, ℝ)) (s : SectionSpace P) : SectionSpace P where
  toFun := ⟨fun x => (u x : ℂ) • s.toFun x,
    (Complex.continuous_ofReal.comp u.continuous).smul s.toFun.continuous⟩
  proj_eq := fun x => by
    change P x ((u x : ℂ) • s.toFun x) = (u x : ℂ) • s.toFun x
    rw [map_smul, s.proj_eq x]

private lemma sectionSpace_norm_eq {X : Type*} [TopologicalSpace X] [CompactSpace X] {N : ℕ}
    {P : X → (EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N))}
    (s : SectionSpace P) : ‖s‖ = ‖s.toFun‖ := rfl

private lemma sectionSpace_norm_le {X : Type*} [TopologicalSpace X] [CompactSpace X] {N : ℕ}
    {P : X → (EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N))}
    (s : SectionSpace P) {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, ‖s.toFun x‖ ≤ C) : ‖s‖ ≤ C := by
  rw [sectionSpace_norm_eq]
  exact (ContinuousMap.norm_le _ hC).mpr h

private lemma sectionSpace_pointwise_le_norm {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {N : ℕ} {P : X → (EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N))}
    (s : SectionSpace P) (x : X) : ‖s.toFun x‖ ≤ ‖s‖ :=
  ContinuousMap.norm_coe_le_norm s.toFun x

private lemma canonicalVariation_set_nonempty {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {N : ℕ} {P : X → (EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N))}
    (Λ : SectionSpace P →L[ℂ] ℂ) {f : C(X, ℝ)} (hf : ∀ x, 0 ≤ f x) :
    {r : ℝ | ∃ s : SectionSpace P, (∀ x, ‖s.toFun x‖ ≤ f x) ∧ r = (Λ s).re}.Nonempty :=
  ⟨0, 0, fun x => by
    change ‖(0 : EuclideanSpace ℂ (Fin N))‖ ≤ f x
    simpa using hf x, by simp⟩

private lemma canonicalVariation_set_bddAbove {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {N : ℕ} {P : X → (EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N))}
    (Λ : SectionSpace P →L[ℂ] ℂ) (f : C(X, ℝ)) :
    BddAbove {r : ℝ | ∃ s : SectionSpace P, (∀ x, ‖s.toFun x‖ ≤ f x) ∧ r = (Λ s).re} := by
  refine ⟨‖Λ‖ * ‖f‖, ?_⟩
  rintro r ⟨s, hs, rfl⟩
  have hs_norm : ‖s‖ ≤ ‖f‖ := sectionSpace_norm_le s (norm_nonneg f) fun x =>
    le_trans (hs x) (le_trans (le_abs_self (f x)) (ContinuousMap.norm_coe_le_norm f x))
  calc
    (Λ s).re ≤ ‖Λ s‖ := Complex.re_le_norm (Λ s)
    _ ≤ ‖Λ‖ * ‖s‖ := Λ.le_opNorm s
    _ ≤ ‖Λ‖ * ‖f‖ := mul_le_mul_of_nonneg_left hs_norm (norm_nonneg Λ)

private lemma canonicalVariation_nonneg {X : Type*} [TopologicalSpace X] [CompactSpace X] {N : ℕ}
    {P : X → (EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N))}
    (Λ : SectionSpace P →L[ℂ] ℂ) {f : C(X, ℝ)} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ canonicalVariation P Λ f := by
  refine le_csSup (canonicalVariation_set_bddAbove Λ f) ?_
  exact ⟨0, fun x => by
    change ‖(0 : EuclideanSpace ℂ (Fin N))‖ ≤ f x
    simpa using hf x, by simp⟩

private lemma le_canonicalVariation {X : Type*} [TopologicalSpace X] [CompactSpace X] {N : ℕ}
    {P : X → (EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N))}
    (Λ : SectionSpace P →L[ℂ] ℂ) {f : C(X, ℝ)} (s : SectionSpace P)
    (hs : ∀ x, ‖s.toFun x‖ ≤ f x) :
    (Λ s).re ≤ canonicalVariation P Λ f :=
  le_csSup (canonicalVariation_set_bddAbove Λ f) ⟨s, hs, rfl⟩

private lemma canonicalVariation_le_mul_norm {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {N : ℕ} {P : X → (EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N))}
    (Λ : SectionSpace P →L[ℂ] ℂ) {f : C(X, ℝ)} (hf : ∀ x, 0 ≤ f x) :
    canonicalVariation P Λ f ≤ ‖Λ‖ * ‖f‖ := by
  refine csSup_le (canonicalVariation_set_nonempty Λ hf) ?_
  rintro r ⟨s, hs, rfl⟩
  have hs_norm : ‖s‖ ≤ ‖f‖ := sectionSpace_norm_le s (norm_nonneg f) fun x =>
    le_trans (hs x) (le_trans (le_abs_self (f x)) (ContinuousMap.norm_coe_le_norm f x))
  calc
    (Λ s).re ≤ ‖Λ s‖ := Complex.re_le_norm (Λ s)
    _ ≤ ‖Λ‖ * ‖s‖ := Λ.le_opNorm s
    _ ≤ ‖Λ‖ * ‖f‖ := mul_le_mul_of_nonneg_left hs_norm (norm_nonneg Λ)

private lemma canonicalVariation_mono {X : Type*} [TopologicalSpace X] [CompactSpace X] {N : ℕ}
    {P : X → (EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N))}
    (Λ : SectionSpace P →L[ℂ] ℂ) {f g : C(X, ℝ)} (hf : ∀ x, 0 ≤ f x) (hfg : ∀ x, f x ≤ g x) :
    canonicalVariation P Λ f ≤ canonicalVariation P Λ g := by
  refine csSup_le (canonicalVariation_set_nonempty Λ hf) ?_
  rintro r ⟨s, hs, rfl⟩
  exact le_canonicalVariation Λ s (fun x => le_trans (hs x) (hfg x))

private lemma canonicalVariation_smul {X : Type*} [TopologicalSpace X] [CompactSpace X] {N : ℕ}
    {P : X → (EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N))}
    (Λ : SectionSpace P →L[ℂ] ℂ) {c : ℝ} (hc : 0 ≤ c) {f : C(X, ℝ)} (hf : ∀ x, 0 ≤ f x) :
    canonicalVariation P Λ (c • f) = c * canonicalVariation P Λ f := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp only [zero_mul]
    apply le_antisymm
    · refine csSup_le (canonicalVariation_set_nonempty Λ (fun x => by simp)) ?_
      rintro r ⟨s, hs, rfl⟩
      have hs0 : s = 0 := by
        cases s with | mk tf hp =>
        refine (SectionSpace.mk.injEq _ _ _ _).mpr ?_
        refine ContinuousMap.ext fun x => ?_
        have hx : ‖tf x‖ ≤ 0 := by simpa using hs x
        exact norm_le_zero_iff.mp hx
      simp [hs0]
    · exact canonicalVariation_nonneg Λ (fun x => by simp)
  · apply le_antisymm
    · refine csSup_le (canonicalVariation_set_nonempty Λ (fun x => mul_nonneg hc (hf x))) ?_
      rintro r ⟨s, hs, rfl⟩
      let t : SectionSpace P := ((c⁻¹ : ℝ) : ℂ) • s
      have ht : ∀ x, ‖t.toFun x‖ ≤ f x := fun x => by
        change ‖((c⁻¹ : ℝ) : ℂ) • s.toFun x‖ ≤ f x
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hc)]
        have hx : ‖s.toFun x‖ ≤ c * f x := hs x
        calc
          c⁻¹ * ‖s.toFun x‖ ≤ c⁻¹ * (c * f x) :=
            mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hc)
          _ = f x := inv_mul_cancel_left₀ (ne_of_gt hc_pos) (f x)
      have hre : (Λ t).re = c⁻¹ * (Λ s).re := by
        have hmap : Λ t = ((c⁻¹ : ℝ) : ℂ) * Λ s := by
          change Λ (((c⁻¹ : ℝ) : ℂ) • s) = ((c⁻¹ : ℝ) : ℂ) * Λ s
          rw [map_smul, smul_eq_mul]
        rw [hmap, Complex.re_ofReal_mul]
      have hle : (Λ t).re ≤ canonicalVariation P Λ f := le_canonicalVariation Λ t ht
      rw [hre] at hle
      calc
        (Λ s).re = c * (c⁻¹ * (Λ s).re) := (mul_inv_cancel_left₀ (ne_of_gt hc_pos) _).symm
        _ ≤ c * canonicalVariation P Λ f := mul_le_mul_of_nonneg_left hle hc
    · rw [← le_div_iff₀' hc_pos]
      refine csSup_le (canonicalVariation_set_nonempty Λ hf) ?_
      rintro r ⟨s, hs, rfl⟩
      rw [le_div_iff₀' hc_pos]
      let t : SectionSpace P := (c : ℂ) • s
      have ht : ∀ x, ‖t.toFun x‖ ≤ (c • f) x := fun x => by
        change ‖(c : ℂ) • s.toFun x‖ ≤ c * f x
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc]
        exact mul_le_mul_of_nonneg_left (hs x) hc
      have hre : (Λ t).re = c * (Λ s).re := by
        have hmap : Λ t = (c : ℂ) * Λ s := by
          change Λ ((c : ℂ) • s) = (c : ℂ) * Λ s
          rw [map_smul, smul_eq_mul]
        rw [hmap, Complex.re_ofReal_mul]
      rw [← hre]
      exact le_canonicalVariation Λ t ht

private lemma canonicalVariation_add {X : Type*} [TopologicalSpace X] [CompactSpace X] {N : ℕ}
    {P : X → (EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N))}
    (Λ : SectionSpace P →L[ℂ] ℂ) {f g : C(X, ℝ)} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    canonicalVariation P Λ (f + g) = canonicalVariation P Λ f + canonicalVariation P Λ g := by
  apply le_antisymm
  · refine csSup_le (canonicalVariation_set_nonempty Λ (fun x => add_nonneg (hf x) (hg x))) ?_
    rintro r ⟨s, hs, rfl⟩
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let δ : ℝ := ε / (‖Λ‖ + 1)
    have hδ : 0 < δ := div_pos hε (by linarith [norm_nonneg Λ])
    have hdenom_pos : ∀ x : X, 0 < f x + g x + δ := fun x => by
      linarith [hf x, hg x]
    let d : C(X, ℝ) := ⟨fun x => f x + g x + δ,
      (f.continuous.add g.continuous).add continuous_const⟩
    have hd_ne : ∀ x : X, d x ≠ 0 := fun x => ne_of_gt (hdenom_pos x)
    let u₁ : C(X, ℝ) := ⟨fun x => f x / d x, f.continuous.div d.continuous hd_ne⟩
    let u₂ : C(X, ℝ) := ⟨fun x => g x / d x, g.continuous.div d.continuous hd_ne⟩
    let u₃ : C(X, ℝ) := ⟨fun x => δ / d x, continuous_const.div d.continuous hd_ne⟩
    let s₁ : SectionSpace P := scalarMulSection u₁ s
    let s₂ : SectionSpace P := scalarMulSection u₂ s
    let s₃ : SectionSpace P := scalarMulSection u₃ s
    have hsum : s₁ + s₂ + s₃ = s := by
      cases s with | mk tf hp =>
      refine (SectionSpace.mk.injEq _ _ _ _).mpr ?_
      refine ContinuousMap.ext fun x => ?_
      change ((u₁ x : ℂ) • tf x + (u₂ x : ℂ) • tf x) + (u₃ x : ℂ) • tf x = tf x
      rw [← add_smul, ← add_smul]
      have h1 : u₁ x + u₂ x + u₃ x = 1 := by
        change f x / (f x + g x + δ) + g x / (f x + g x + δ) + δ / (f x + g x + δ) = 1
        rw [← add_div, ← add_div, div_self (ne_of_gt (hdenom_pos x))]
      have h1c : (u₁ x : ℂ) + (u₂ x : ℂ) + (u₃ x : ℂ) = 1 := by
        exact_mod_cast h1
      rw [h1c, one_smul]
    have hs₁ : ∀ x, ‖s₁.toFun x‖ ≤ f x := fun x => by
      change ‖((u₁ x : ℝ) : ℂ) • s.toFun x‖ ≤ f x
      have hu_eq : u₁ x = f x / (f x + g x + δ) := rfl
      have hu_nn : 0 ≤ u₁ x := by rw [hu_eq]; exact div_nonneg (hf x) (le_of_lt (hdenom_pos x))
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hu_nn, hu_eq]
      have hfrac : ‖s.toFun x‖ / (f x + g x + δ) ≤ 1 := by
        rw [div_le_one (hdenom_pos x)]
        have hsx : ‖s.toFun x‖ ≤ f x + g x := hs x
        linarith
      calc
        f x / (f x + g x + δ) * ‖s.toFun x‖ = f x * (‖s.toFun x‖ / (f x + g x + δ)) := by ring
        _ ≤ f x * 1 := mul_le_mul_of_nonneg_left hfrac (hf x)
        _ = f x := mul_one _
    have hs₂ : ∀ x, ‖s₂.toFun x‖ ≤ g x := fun x => by
      change ‖((u₂ x : ℝ) : ℂ) • s.toFun x‖ ≤ g x
      have hu_eq : u₂ x = g x / (f x + g x + δ) := rfl
      have hu_nn : 0 ≤ u₂ x := by rw [hu_eq]; exact div_nonneg (hg x) (le_of_lt (hdenom_pos x))
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hu_nn, hu_eq]
      have hfrac : ‖s.toFun x‖ / (f x + g x + δ) ≤ 1 := by
        rw [div_le_one (hdenom_pos x)]
        have hsx : ‖s.toFun x‖ ≤ f x + g x := hs x
        linarith
      calc
        g x / (f x + g x + δ) * ‖s.toFun x‖ = g x * (‖s.toFun x‖ / (f x + g x + δ)) := by ring
        _ ≤ g x * 1 := mul_le_mul_of_nonneg_left hfrac (hg x)
        _ = g x := mul_one _
    have hs₃_norm : ‖s₃‖ ≤ δ := sectionSpace_norm_le s₃ (le_of_lt hδ) fun x => by
      change ‖((u₃ x : ℝ) : ℂ) • s.toFun x‖ ≤ δ
      have hu_eq : u₃ x = δ / (f x + g x + δ) := rfl
      have hu_nn : 0 ≤ u₃ x := by
        rw [hu_eq]; exact div_nonneg (le_of_lt hδ) (le_of_lt (hdenom_pos x))
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hu_nn, hu_eq]
      have hfrac : ‖s.toFun x‖ / (f x + g x + δ) ≤ 1 := by
        rw [div_le_one (hdenom_pos x)]
        have hsx : ‖s.toFun x‖ ≤ f x + g x := hs x
        linarith
      calc
        δ / (f x + g x + δ) * ‖s.toFun x‖ = δ * (‖s.toFun x‖ / (f x + g x + δ)) := by ring
        _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hfrac (le_of_lt hδ)
        _ = δ := mul_one _
    have hΛs₃ : (Λ s₃).re ≤ ε := by
      calc
        (Λ s₃).re ≤ ‖Λ s₃‖ := Complex.re_le_norm (Λ s₃)
        _ ≤ ‖Λ‖ * ‖s₃‖ := Λ.le_opNorm s₃
        _ ≤ ‖Λ‖ * δ := mul_le_mul_of_nonneg_left hs₃_norm (norm_nonneg Λ)
        _ = ε * (‖Λ‖ / (‖Λ‖ + 1)) := by dsimp [δ]; ring
        _ ≤ ε * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one (by linarith [norm_nonneg Λ])).mpr (by linarith)) (le_of_lt hε)
        _ = ε := mul_one _
    have hre_sum : (Λ s).re = (Λ s₁).re + (Λ s₂).re + (Λ s₃).re := by
      rw [← hsum, map_add, map_add, Complex.add_re, Complex.add_re]
    linarith [le_canonicalVariation Λ s₁ hs₁, le_canonicalVariation Λ s₂ hs₂]
  · have hstep : ∀ s₁ : SectionSpace P, (∀ x, ‖s₁.toFun x‖ ≤ f x) →
        (Λ s₁).re + canonicalVariation P Λ g ≤ canonicalVariation P Λ (f + g) := by
      intro s₁ hs₁
      have hle : canonicalVariation P Λ g ≤ canonicalVariation P Λ (f + g) - (Λ s₁).re := by
        refine csSup_le (canonicalVariation_set_nonempty Λ hg) ?_
        rintro r ⟨s₂, hs₂, rfl⟩
        have hsum_le : ∀ x, ‖(s₁ + s₂).toFun x‖ ≤ (f + g) x := fun x =>
          le_trans (norm_add_le (s₁.toFun x) (s₂.toFun x)) (add_le_add (hs₁ x) (hs₂ x))
        have hre : (Λ (s₁ + s₂)).re = (Λ s₁).re + (Λ s₂).re := by
          rw [map_add, Complex.add_re]
        linarith [le_canonicalVariation Λ (s₁ + s₂) hsum_le]
      linarith
    have hle1 : canonicalVariation P Λ f ≤
        canonicalVariation P Λ (f + g) - canonicalVariation P Λ g := by
      refine csSup_le (canonicalVariation_set_nonempty Λ hf) ?_
      rintro r ⟨s₁, hs₁, rfl⟩
      linarith [hstep s₁ hs₁]
    linarith

private lemma exists_unit_phase_re_eq_norm (z : ℂ) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ (ζ * z).re = ‖z‖ := by
  by_cases hz : z = 0
  · exact ⟨1, by simp, by simp [hz]⟩
  · refine ⟨starRingEnd ℂ z / (‖z‖ : ℂ), ?_, ?_⟩
    · rw [norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
        div_self (norm_ne_zero_iff.mpr hz)]
    · have hmul : (starRingEnd ℂ z / (‖z‖ : ℂ)) * z = (‖z‖ : ℂ) := by
        have hne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
        rw [div_mul_eq_mul_div, Complex.conj_mul']
        field_simp [hne]
      rw [hmul, Complex.ofReal_re]

private lemma norm_apply_le_canonicalVariation {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {N : ℕ} {P : X → (EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N))}
    (Λ : SectionSpace P →L[ℂ] ℂ) (s : SectionSpace P) :
    ‖Λ s‖ ≤ canonicalVariation P Λ ⟨fun x => ‖s.toFun x‖, s.toFun.continuous.norm⟩ := by
  obtain ⟨ζ, hζ_norm, hζ_re⟩ := exists_unit_phase_re_eq_norm (Λ s)
  let t : SectionSpace P := ζ • s
  have ht : ∀ x, ‖t.toFun x‖ ≤ ‖s.toFun x‖ := fun x => by
    change ‖ζ • s.toFun x‖ ≤ ‖s.toFun x‖
    rw [norm_smul, hζ_norm, one_mul]
  have hre : (Λ t).re = ‖Λ s‖ := by
    change (Λ (ζ • s)).re = ‖Λ s‖
    rw [map_smul, smul_eq_mul, hζ_re]
  rw [← hre]
  exact le_canonicalVariation Λ t ht

private lemma canonicalVariation_const_one {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {N : ℕ} {P : X → (EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N))}
    (Λ : SectionSpace P →L[ℂ] ℂ) :
    canonicalVariation P Λ (ContinuousMap.const X (1 : ℝ)) = ‖Λ‖ := by
  apply le_antisymm
  · have hnorm_one : ‖ContinuousMap.const X (1 : ℝ)‖ ≤ 1 :=
      (ContinuousMap.norm_le _ zero_le_one).mpr fun _ => by simp
    calc
      canonicalVariation P Λ (ContinuousMap.const X (1 : ℝ))
          ≤ ‖Λ‖ * ‖ContinuousMap.const X (1 : ℝ)‖ :=
            canonicalVariation_le_mul_norm Λ (fun _ => zero_le_one)
      _ ≤ ‖Λ‖ * 1 := mul_le_mul_of_nonneg_left hnorm_one (norm_nonneg Λ)
      _ = ‖Λ‖ := mul_one _
  · refine ContinuousLinearMap.opNorm_le_bound Λ
      (canonicalVariation_nonneg Λ (fun _ => zero_le_one)) fun s => ?_
    calc
      ‖Λ s‖ ≤ canonicalVariation P Λ ⟨fun x => ‖s.toFun x‖, s.toFun.continuous.norm⟩ :=
        norm_apply_le_canonicalVariation Λ s
      _ ≤ canonicalVariation P Λ (‖s‖ • ContinuousMap.const X (1 : ℝ)) := by
        refine canonicalVariation_mono Λ (fun x => norm_nonneg (s.toFun x)) fun x => ?_
        simpa using sectionSpace_pointwise_le_norm s x
      _ = ‖s‖ * canonicalVariation P Λ (ContinuousMap.const X (1 : ℝ)) :=
        canonicalVariation_smul Λ (norm_nonneg s) (fun _ => zero_le_one)
      _ = canonicalVariation P Λ (ContinuousMap.const X (1 : ℝ)) * ‖s‖ := mul_comm _ _

/-!
### Section 2: Canonical Regular Borel Measure via Riesz–Markov–Kakutani and $L^2(\nu)$ Polar Section
-/

private noncomputable def posPartCont {X : Type*} [TopologicalSpace X] (f : C(X, ℝ)) : C(X, ℝ) :=
  ⟨fun x => max (f x) 0, f.continuous.max continuous_const⟩

private noncomputable def negPartCont {X : Type*} [TopologicalSpace X] (f : C(X, ℝ)) : C(X, ℝ) :=
  ⟨fun x => max (-f x) 0, f.continuous.neg.max continuous_const⟩

private lemma posPartCont_nonneg {X : Type*} [TopologicalSpace X] (f : C(X, ℝ)) (x : X) :
    0 ≤ posPartCont f x := le_max_right _ _

private lemma negPartCont_nonneg {X : Type*} [TopologicalSpace X] (f : C(X, ℝ)) (x : X) :
    0 ≤ negPartCont f x := le_max_right _ _

private lemma posPartCont_sub_negPartCont {X : Type*} [TopologicalSpace X] (f : C(X, ℝ)) (x : X) :
    posPartCont f x - negPartCont f x = f x := by
  change max (f x) 0 - max (-f x) 0 = f x
  by_cases h : 0 ≤ f x
  · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
  · rw [max_eq_right (le_of_lt (not_le.mp h)), max_eq_left (by linarith), zero_sub, neg_neg]

private noncomputable def variationPosLin {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {N : ℕ} {P : X → (EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N))}
    (Λ : SectionSpace P →L[ℂ] ℂ) : CompactlySupportedContinuousMap X ℝ →ₚ[ℝ] ℝ where
  toFun f := canonicalVariation P Λ (posPartCont f.toContinuousMap) -
    canonicalVariation P Λ (negPartCont f.toContinuousMap)
  map_add' f g := by
    let fp := posPartCont f.toContinuousMap
    let fn := negPartCont f.toContinuousMap
    let gp := posPartCont g.toContinuousMap
    let gn := negPartCont g.toContinuousMap
    let h := (f + g).toContinuousMap
    let hp := posPartCont h
    let hn := negPartCont h
    have heq : hp + fn + gn = hn + fp + gp := by
      ext x
      have h1 := posPartCont_sub_negPartCont f.toContinuousMap x
      have h2 := posPartCont_sub_negPartCont g.toContinuousMap x
      have h3 := posPartCont_sub_negPartCont h x
      have hh : h x = f.toContinuousMap x + g.toContinuousMap x := rfl
      change hp x + fn x + gn x = hn x + fp x + gp x
      linarith
    have hL : canonicalVariation P Λ (hp + fn + gn) =
        canonicalVariation P Λ hp + canonicalVariation P Λ fn + canonicalVariation P Λ gn := by
      rw [canonicalVariation_add Λ (fun x => add_nonneg (posPartCont_nonneg h x)
        (negPartCont_nonneg f.toContinuousMap x)) (negPartCont_nonneg g.toContinuousMap),
        canonicalVariation_add Λ (posPartCont_nonneg h) (negPartCont_nonneg f.toContinuousMap)]
    have hR : canonicalVariation P Λ (hn + fp + gp) =
        canonicalVariation P Λ hn + canonicalVariation P Λ fp + canonicalVariation P Λ gp := by
      rw [canonicalVariation_add Λ (fun x => add_nonneg (negPartCont_nonneg h x)
        (posPartCont_nonneg f.toContinuousMap x)) (posPartCont_nonneg g.toContinuousMap),
        canonicalVariation_add Λ (negPartCont_nonneg h) (posPartCont_nonneg f.toContinuousMap)]
    rw [heq] at hL
    linarith
  map_smul' c f := by
    simp only [RingHom.id_apply]
    by_cases hc : 0 ≤ c
    · have hp : posPartCont (c • f).toContinuousMap = c • posPartCont f.toContinuousMap := by
        ext x
        change max (c * f x) 0 = c * max (f x) 0
        rw [mul_max_of_nonneg _ _ hc, mul_zero]
      have hn : negPartCont (c • f).toContinuousMap = c • negPartCont f.toContinuousMap := by
        ext x
        change max (-(c * f x)) 0 = c * max (-f x) 0
        rw [show -(c * f x) = c * (-f x) by ring, mul_max_of_nonneg _ _ hc, mul_zero]
      rw [hp, hn, canonicalVariation_smul Λ hc (posPartCont_nonneg f.toContinuousMap),
        canonicalVariation_smul Λ hc (negPartCont_nonneg f.toContinuousMap)]
      ring
    · have hnc : 0 ≤ -c := by linarith
      have hp : posPartCont (c • f).toContinuousMap = (-c) • negPartCont f.toContinuousMap := by
        ext x
        change max (c * f x) 0 = (-c) * max (-f x) 0
        rw [show c * f x = (-c) * (-f x) by ring, mul_max_of_nonneg _ _ hnc, mul_zero]
      have hn : negPartCont (c • f).toContinuousMap = (-c) • posPartCont f.toContinuousMap := by
        ext x
        change max (-(c * f x)) 0 = (-c) * max (f x) 0
        rw [show -(c * f x) = (-c) * f x by ring, mul_max_of_nonneg _ _ hnc, mul_zero]
      rw [hp, hn, canonicalVariation_smul Λ hnc (negPartCont_nonneg f.toContinuousMap),
        canonicalVariation_smul Λ hnc (posPartCont_nonneg f.toContinuousMap)]
      ring
  monotone' f g hfg := by
    let fp := posPartCont f.toContinuousMap
    let fn := negPartCont f.toContinuousMap
    let gp := posPartCont g.toContinuousMap
    let gn := negPartCont g.toContinuousMap
    have hle : ∀ x, (fp + gn) x ≤ (gp + fn) x := fun x => by
      have h1 := posPartCont_sub_negPartCont f.toContinuousMap x
      have h2 := posPartCont_sub_negPartCont g.toContinuousMap x
      have h3 : f.toContinuousMap x ≤ g.toContinuousMap x := hfg x
      change fp x + gn x ≤ gp x + fn x
      linarith
    have hmono := canonicalVariation_mono Λ
      (fun x => add_nonneg (posPartCont_nonneg f.toContinuousMap x)
        (negPartCont_nonneg g.toContinuousMap x)) hle
    rw [canonicalVariation_add Λ (posPartCont_nonneg f.toContinuousMap)
          (negPartCont_nonneg g.toContinuousMap),
        canonicalVariation_add Λ (posPartCont_nonneg g.toContinuousMap)
          (negPartCont_nonneg f.toContinuousMap)] at hmono
    linarith

private lemma variationPosLin_nonneg_eq {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {N : ℕ} {P : X → (EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N))}
    (Λ : SectionSpace P →L[ℂ] ℂ) (f : C(X, ℝ)) (hf : ∀ x, 0 ≤ f x) :
    variationPosLin Λ ⟨f, HasCompactSupport.of_compactSpace f⟩ = canonicalVariation P Λ f := by
  have hp : posPartCont f = f := by
    ext x
    exact max_eq_left (hf x)
  have hn : negPartCont f = 0 := by
    ext x
    exact max_eq_right (by linarith [hf x])
  change canonicalVariation P Λ (posPartCont f) - canonicalVariation P Λ (negPartCont f) = _
  rw [hp, hn]
  have h0 : canonicalVariation P Λ 0 = 0 := by
    have := canonicalVariation_smul Λ le_rfl hf
    simpa using this
  rw [h0, sub_zero]

private lemma integral_norm_le_sqrt_mul_L2_norm {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsFiniteMeasure ν] {N : ℕ}
    (f : X → EuclideanSpace ℂ (Fin N)) (hf : MemLp f 2 ν) :
    ∫ x, ‖f x‖ ∂ν ≤ Real.sqrt (ν.real Set.univ) * ‖hf.toLp f‖ := by
  have hf_int : Integrable (fun x => ‖f x‖) ν := (hf.integrable one_le_two).norm
  have hf2_int : Integrable (fun x => ‖f x‖ ^ 2) ν := hf.norm.integrable_sq
  have hL2_sq : ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂ν := by
    have hre : (⟪hf.toLp f, hf.toLp f⟫_ℂ).re = ‖hf.toLp f‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      change ((‖hf.toLp f‖ : ℂ) ^ 2).re = ‖hf.toLp f‖ ^ 2
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    rw [← hre, L2.inner_def]
    have hae : (fun x => ⟪(hf.toLp f) x, (hf.toLp f) x⟫_ℂ) =ᵐ[ν]
        (fun x => ((‖f x‖ ^ 2 : ℝ) : ℂ)) := by
      filter_upwards [hf.coeFn_toLp] with x hx
      rw [hx, inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [integral_congr_ae hae,
      show (∫ x, ((‖f x‖ ^ 2 : ℝ) : ℂ) ∂ν) = ((∫ x, ‖f x‖ ^ 2 ∂ν : ℝ) : ℂ) from integral_ofReal,
      Complex.ofReal_re]
  set A : ℝ := ν.real Set.univ
  set B : ℝ := ∫ x, ‖f x‖ ∂ν
  set C : ℝ := ‖hf.toLp f‖ ^ 2
  have hA : 0 ≤ A := measureReal_nonneg
  have hB : 0 ≤ B := integral_nonneg fun x => norm_nonneg (f x)
  have hC : 0 ≤ C := sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 - 2 * B * t + C := by
    intro t
    have h0 : 0 ≤ ∫ x, (t - ‖f x‖) ^ 2 ∂ν := integral_nonneg fun x => sq_nonneg _
    have hexp : (fun x => (t - ‖f x‖) ^ 2) =
        fun x => (t ^ 2 - 2 * t * ‖f x‖) + ‖f x‖ ^ 2 := by
      ext x; ring
    have hsub_int : Integrable (fun x => t ^ 2 - 2 * t * ‖f x‖) ν :=
      (integrable_const (t ^ 2)).sub (hf_int.const_mul (2 * t))
    rw [hexp, integral_add hsub_int hf2_int,
      integral_sub (integrable_const (t ^ 2)) (hf_int.const_mul (2 * t)),
      integral_const, smul_eq_mul, integral_const_mul, ← hL2_sq] at h0
    linarith
  have hdisc : B ^ 2 ≤ A * C := by
    by_cases hA0 : A = 0
    · have hB0 : B = 0 := by
        by_contra hne
        have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hne)
        have hneg := hquad ((C + 1) / (2 * B))
        rw [hA0, zero_mul] at hneg
        have : 2 * B * ((C + 1) / (2 * B)) = C + 1 :=
          mul_div_cancel₀ _ (by linarith)
        linarith
      rw [hB0, hA0]
      simp
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hmin := hquad (B / A)
      have hsimp : A * (B / A) ^ 2 - 2 * B * (B / A) + C = C - B ^ 2 / A := by
        field_simp [ne_of_gt hApos]
        ring
      rw [hsimp] at hmin
      have : B ^ 2 / A ≤ C := by linarith
      linarith [(div_le_iff₀ hApos).mp this]
  have hsqrt : B ≤ Real.sqrt (A * C) := by
    rw [← Real.sqrt_sq hB]
    exact Real.sqrt_le_sqrt hdisc
  rw [Real.sqrt_mul hA, Real.sqrt_sq (norm_nonneg _)] at hsqrt
  exact hsqrt

private lemma canonical_representation {X : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [MeasurableSpace X] [BorelSpace X] {N : ℕ}
    (P : X → (EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)))
    (hP : IsHermitianProj P) (Λ : SectionSpace P →L[ℂ] ℂ) :
    ∃ (ν : Measure X) (σ : X → EuclideanSpace ℂ (Fin N)),
      ν.Regular ∧
      IsFiniteMeasure ν ∧
      AEStronglyMeasurable σ ν ∧
      (∀ x, P x (σ x) = σ x) ∧
      (∀ f : C(X, ℝ), (∀ x, 0 ≤ f x) → ∫ x, f x ∂ν = canonicalVariation P Λ f) ∧
      ν.real Set.univ = ‖Λ‖ ∧
      (∀ s : SectionSpace P, ‖Λ s‖ ≤ ∫ x, ‖s.toFun x‖ ∂ν) ∧
      (∀ s : SectionSpace P, Λ s = ∫ x, ⟪σ x, s.toFun x⟫_ℂ ∂ν) ∧
      (∀ ν' : Measure X, ν'.Regular →
        (∀ f : C(X, ℝ), (∀ x, 0 ≤ f x) → ∫ x, f x ∂ν' = canonicalVariation P Λ f) →
        ν' = ν) := by
  let L := variationPosLin Λ
  let ν : Measure X := RealRMK.rieszMeasure L
  have hν_reg : ν.Regular := RealRMK.regular_rieszMeasure L
  have hν_fin : IsFiniteMeasure ν := ⟨isCompact_univ.measure_lt_top⟩
  have hν_var : ∀ f : C(X, ℝ), (∀ x, 0 ≤ f x) → ∫ x, f x ∂ν = canonicalVariation P Λ f := by
    intro f hf
    let fc : CompactlySupportedContinuousMap X ℝ := ⟨f, HasCompactSupport.of_compactSpace f⟩
    have h1 := RealRMK.integral_rieszMeasure L fc
    exact h1.trans (variationPosLin_nonneg_eq Λ f hf)
  have hν_mass : ν.real Set.univ = ‖Λ‖ := by
    have h1 := hν_var (ContinuousMap.const X (1 : ℝ)) (fun _ => zero_le_one)
    rw [canonicalVariation_const_one Λ] at h1
    simpa [Measure.real] using h1
  have hν_dom : ∀ s : SectionSpace P, ‖Λ s‖ ≤ ∫ x, ‖s.toFun x‖ ∂ν := fun s => by
    have h1 := hν_var ⟨fun x => ‖s.toFun x‖, s.toFun.continuous.norm⟩ (fun x => norm_nonneg (s.toFun x))
    exact le_trans (norm_apply_le_canonicalVariation Λ s) (le_of_eq h1.symm)
  let E := EuclideanSpace ℂ (Fin N)
  let H := Lp E 2 ν
  have hmemLp : ∀ s : SectionSpace P, MemLp s.toFun 2 ν := fun s =>
    s.toFun.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace s.toFun)
  let ι : SectionSpace P →ₗ[ℂ] H :=
    { toFun := fun s => (hmemLp s).toLp s.toFun
      map_add' := fun s₁ s₂ => by
        rw [← MemLp.toLp_add (hmemLp s₁) (hmemLp s₂)]
        rfl
      map_smul' := fun c s => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul c (hmemLp s)]
        rfl }
  have hbound : ∀ s : SectionSpace P, ‖Λ s‖ ≤ Real.sqrt (ν.real Set.univ) * ‖ι s‖ := fun s =>
    le_trans (hν_dom s) (integral_norm_le_sqrt_mul_L2_norm ν s.toFun (hmemLp s))
  let S : Subspace ℂ H := LinearMap.range ι
  have hwell : ∀ s₁ s₂ : SectionSpace P, ι s₁ = ι s₂ → Λ s₁ = Λ s₂ := by
    intro s₁ s₂ h12
    have h0 : ι (s₁ - s₂) = 0 := by rw [map_sub, h12, sub_self]
    have hle : ‖Λ (s₁ - s₂)‖ ≤ 0 := by
      have hb := hbound (s₁ - s₂)
      rw [h0, norm_zero, mul_zero] at hb
      exact hb
    exact sub_eq_zero.mp (by rw [← map_sub]; exact norm_le_zero_iff.mp hle)
  let ΛS_lin : S →ₗ[ℂ] ℂ :=
    { toFun := fun y => Λ (Classical.choose y.2)
      map_add' := fun y₁ y₂ => by
        have h1 := Classical.choose_spec y₁.2
        have h2 := Classical.choose_spec y₂.2
        have h12 := Classical.choose_spec (y₁ + y₂).2
        have heq : ι (Classical.choose (y₁ + y₂).2) =
            ι (Classical.choose y₁.2 + Classical.choose y₂.2) := by
          rw [map_add, h1, h2, h12]
          rfl
        rw [hwell _ _ heq, map_add]
      map_smul' := fun c y => by
        have h1 := Classical.choose_spec y.2
        have hc := Classical.choose_spec (c • y).2
        have heq : ι (Classical.choose (c • y).2) = ι (c • Classical.choose y.2) := by
          rw [map_smul, h1, hc]
          rfl
        rw [hwell _ _ heq, map_smul, RingHom.id_apply] }
  let ΛS : StrongDual ℂ S :=
    ΛS_lin.mkContinuous (Real.sqrt (ν.real Set.univ)) fun y => by
      have hspec := Classical.choose_spec y.2
      change ‖Λ (Classical.choose y.2)‖ ≤ Real.sqrt (ν.real Set.univ) * ‖y‖
      calc
        ‖Λ (Classical.choose y.2)‖ ≤ Real.sqrt (ν.real Set.univ) * ‖ι (Classical.choose y.2)‖ :=
          hbound (Classical.choose y.2)
        _ = Real.sqrt (ν.real Set.univ) * ‖y‖ := by rw [hspec]; rfl
  obtain ⟨ΛH, hΛH_ext, _⟩ := exists_extension_norm_eq S ΛS
  let σ₀ : H := (InnerProductSpace.toDual ℂ H).symm ΛH
  let σ : X → E := fun x => P x (σ₀ x)
  have hσ_meas : AEStronglyMeasurable σ ν := by
    have hpair : AEStronglyMeasurable (fun x => (P x, σ₀ x)) ν :=
      hP.1.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable σ₀)
    have heval : Continuous (fun p : (E →L[ℂ] E) × E => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    exact heval.comp_aestronglyMeasurable hpair
  have hσ_proj : ∀ x, P x (σ x) = σ x := fun x =>
    congrArg (fun T => T (σ₀ x)) (hP.2.1 x)
  have hσ_rep : ∀ s : SectionSpace P, Λ s = ∫ x, ⟪σ x, s.toFun x⟫_ℂ ∂ν := by
    intro s
    have hy : ι s ∈ S := ⟨s, rfl⟩
    have hΛ_eq : Λ s = ΛH (ι s) := by
      have h1 := hΛH_ext ⟨ι s, hy⟩
      have h2 : ΛS ⟨ι s, hy⟩ = Λ s := hwell _ _ (Classical.choose_spec hy)
      rw [← h2, ← h1]
    have hdual : ΛH (ι s) = ⟪σ₀, ι s⟫_ℂ := by
      have := InnerProductSpace.toDual_symm_apply (𝕜 := ℂ) (E := H) (y := ΛH) (x := ι s)
      exact this.symm
    rw [hΛ_eq, hdual, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hmemLp s).coeFn_toLp] with x hx
    change ⟪σ₀ x, ((hmemLp s).toLp s.toFun) x⟫_ℂ = ⟪P x (σ₀ x), s.toFun x⟫_ℂ
    rw [hx, hP.2.2 x (σ₀ x) (s.toFun x), s.proj_eq x]
  have hν_uniq : ∀ ν' : Measure X, ν'.Regular →
      (∀ f : C(X, ℝ), (∀ x, 0 ≤ f x) → ∫ x, f x ∂ν' = canonicalVariation P Λ f) →
      ν' = ν := by
    intro ν' hν'_reg hν'_var
    have : ν'.Regular := hν'_reg
    have : IsFiniteMeasure ν' := ⟨isCompact_univ.measure_lt_top⟩
    refine Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
    let fp := posPartCont f.toContinuousMap
    let fn := negPartCont f.toContinuousMap
    have hsub : (f : X → ℝ) = fun x => fp x - fn x := by
      ext x
      exact (posPartCont_sub_negPartCont f.toContinuousMap x).symm
    have hfp_int' : Integrable fp ν' := fp.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace fp)
    have hfn_int' : Integrable fn ν' := fn.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace fn)
    have hfp_int : Integrable fp ν := fp.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace fp)
    have hfn_int : Integrable fn ν := fn.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace fn)
    calc
      ∫ x, f x ∂ν' = ∫ x, (fp x - fn x) ∂ν' := by simp_rw [hsub]
      _ = (∫ x, fp x ∂ν') - ∫ x, fn x ∂ν' := integral_sub hfp_int' hfn_int'
      _ = canonicalVariation P Λ fp - canonicalVariation P Λ fn := by
        rw [hν'_var fp (posPartCont_nonneg f.toContinuousMap),
          hν'_var fn (negPartCont_nonneg f.toContinuousMap)]
      _ = (∫ x, fp x ∂ν) - ∫ x, fn x ∂ν := by
        rw [hν_var fp (posPartCont_nonneg f.toContinuousMap),
          hν_var fn (negPartCont_nonneg f.toContinuousMap)]
      _ = ∫ x, (fp x - fn x) ∂ν := (integral_sub hfp_int hfn_int).symm
      _ = ∫ x, f x ∂ν := by simp_rw [hsub]
  exact ⟨ν, σ, hν_reg, hν_fin, hσ_meas, hσ_proj, hν_var, hν_mass, hν_dom, hσ_rep, hν_uniq⟩

/-!
### Section 3: Converse Pairing and Exact Isometry for Unit Sections
-/

private lemma converse_pairing {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {N : ℕ}
    (P : X → (EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)))
    (ν : Measure X) [IsFiniteMeasure ν] (σ : SectionSpace P) :
    ∃ Λ : SectionSpace P →L[ℂ] ℂ,
      (∀ s : SectionSpace P, Λ s = ∫ x, ⟪σ.toFun x, s.toFun x⟫_ℂ ∂ν) ∧
      ‖Λ‖ ≤ ∫ x, ‖σ.toFun x‖ ∂ν ∧
      ((∀ x, ‖σ.toFun x‖ = 1) →
        ‖Λ‖ = ν.real Set.univ ∧
        ∀ f : C(X, ℝ), (∀ x, 0 ≤ f x) → canonicalVariation P Λ f = ∫ x, f x ∂ν) := by
  have hint_inner : ∀ s : SectionSpace P, Integrable (fun x => ⟪σ.toFun x, s.toFun x⟫_ℂ) ν :=
    fun s => (σ.toFun.continuous.inner s.toFun.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_norm_σ : Integrable (fun x => ‖σ.toFun x‖) ν :=
    σ.toFun.continuous.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let Λ_lin : SectionSpace P →ₗ[ℂ] ℂ :=
    { toFun := fun s => ∫ x, ⟪σ.toFun x, s.toFun x⟫_ℂ ∂ν
      map_add' := fun s₁ s₂ => by
        have hpt : (fun x => ⟪σ.toFun x, (s₁ + s₂).toFun x⟫_ℂ) =
            fun x => ⟪σ.toFun x, s₁.toFun x⟫_ℂ + ⟪σ.toFun x, s₂.toFun x⟫_ℂ := by
          ext x
          exact inner_add_right _ _ _
        rw [hpt, integral_add (hint_inner s₁) (hint_inner s₂)]
      map_smul' := fun c s => by
        have hpt : (fun x => ⟪σ.toFun x, (c • s).toFun x⟫_ℂ) =
            fun x => c • ⟪σ.toFun x, s.toFun x⟫_ℂ := by
          ext x
          exact inner_smul_right _ _ _
        rw [hpt, integral_smul, RingHom.id_apply] }
  have hbound : ∀ s : SectionSpace P, ‖Λ_lin s‖ ≤ (∫ x, ‖σ.toFun x‖ ∂ν) * ‖s‖ := fun s => by
    calc
      ‖∫ x, ⟪σ.toFun x, s.toFun x⟫_ℂ ∂ν‖
          ≤ ∫ x, ‖⟪σ.toFun x, s.toFun x⟫_ℂ‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ x, ‖σ.toFun x‖ * ‖s‖ ∂ν := by
        refine integral_mono (hint_inner s).norm (hint_norm_σ.mul_const ‖s‖) fun x => ?_
        exact le_trans (norm_inner_le_norm _ _)
          (mul_le_mul_of_nonneg_left (sectionSpace_pointwise_le_norm s x) (norm_nonneg _))
      _ = (∫ x, ‖σ.toFun x‖ ∂ν) * ‖s‖ := integral_mul_const _ _
  let Λ : SectionSpace P →L[ℂ] ℂ := Λ_lin.mkContinuous (∫ x, ‖σ.toFun x‖ ∂ν) hbound
  have hΛ_apply : ∀ s : SectionSpace P, Λ s = ∫ x, ⟪σ.toFun x, s.toFun x⟫_ℂ ∂ν := fun _ => rfl
  have hΛ_norm_le : ‖Λ‖ ≤ ∫ x, ‖σ.toFun x‖ ∂ν :=
    LinearMap.mkContinuous_norm_le Λ_lin (integral_nonneg fun x => norm_nonneg _) hbound
  refine ⟨Λ, hΛ_apply, hΛ_norm_le, fun hunit => ?_⟩
  have hmass_eq : ∫ x, ‖σ.toFun x‖ ∂ν = ν.real Set.univ := by
    simp [hunit, Measure.real]
  have hΛ_norm : ‖Λ‖ = ν.real Set.univ := by
    apply le_antisymm
    · rwa [← hmass_eq]
    · have hσ_norm : ‖σ‖ ≤ 1 := sectionSpace_norm_le σ zero_le_one fun x => le_of_eq (hunit x)
      have hΛσ : Λ σ = (ν.real Set.univ : ℂ) := by
        rw [hΛ_apply]
        have hpt : ∀ x, ⟪σ.toFun x, σ.toFun x⟫_ℂ = (1 : ℂ) := fun x => by
          rw [inner_self_eq_norm_sq_to_K, hunit x]
          simp
        simp_rw [hpt]
        rw [integral_const]
        simp [Measure.real]
      calc
        ν.real Set.univ = ‖(ν.real Set.univ : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg]
        _ = ‖Λ σ‖ := by rw [hΛσ]
        _ ≤ ‖Λ‖ * ‖σ‖ := Λ.le_opNorm σ
        _ ≤ ‖Λ‖ * 1 := mul_le_mul_of_nonneg_left hσ_norm (norm_nonneg Λ)
        _ = ‖Λ‖ := mul_one _
  refine ⟨hΛ_norm, fun f hf => ?_⟩
  have hf_int : Integrable f ν :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  apply le_antisymm
  · refine csSup_le (canonicalVariation_set_nonempty Λ hf) ?_
    rintro r ⟨s, hs, rfl⟩
    calc
      (Λ s).re ≤ ‖Λ s‖ := Complex.re_le_norm (Λ s)
      _ ≤ ∫ x, ‖⟪σ.toFun x, s.toFun x⟫_ℂ‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ x, f x ∂ν := by
        refine integral_mono (hint_inner s).norm hf_int fun x => ?_
        calc
          ‖⟪σ.toFun x, s.toFun x⟫_ℂ‖ ≤ ‖σ.toFun x‖ * ‖s.toFun x‖ := norm_inner_le_norm _ _
          _ = ‖s.toFun x‖ := by rw [hunit x, one_mul]
          _ ≤ f x := hs x
  · let s : SectionSpace P := scalarMulSection f σ
    have hs : ∀ x, ‖s.toFun x‖ ≤ f x := fun x => by
      change ‖(f x : ℂ) • σ.toFun x‖ ≤ f x
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hf x), hunit x, mul_one]
    have hΛs : (Λ s).re = ∫ x, f x ∂ν := by
      rw [hΛ_apply]
      have hpt : ∀ x, ⟪σ.toFun x, s.toFun x⟫_ℂ = ((f x : ℝ) : ℂ) := fun x => by
        change ⟪σ.toFun x, (f x : ℂ) • σ.toFun x⟫_ℂ = (f x : ℂ)
        rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hunit x]
        simp
      simp_rw [hpt]
      rw [show (∫ x, ((f x : ℝ) : ℂ) ∂ν) = ((∫ x, f x ∂ν : ℝ) : ℂ) from integral_ofReal,
        Complex.ofReal_re]
    rw [← hΛs]
    exact le_canonicalVariation Λ s hs

/-!
### Section 4: Canonical Isometric Identification Inside $C(X, \mathbb{C}^N)^*$
-/

private lemma hermitianProj_norm_le {X : Type*} [TopologicalSpace X] {N : ℕ}
    {P : X → (EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N))}
    (hP : IsHermitianProj P) (x : X) (v : EuclideanSpace ℂ (Fin N)) :
    ‖P x v‖ ≤ ‖v‖ := by
  by_cases h0 : ‖P x v‖ = 0
  · rw [h0]
    exact norm_nonneg v
  · have hpos : 0 < ‖P x v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hsq : ‖P x v‖ ^ 2 ≤ ‖P x v‖ * ‖v‖ := by
      have hid : ⟪P x v, P x v⟫_ℂ = ⟪P x v, v⟫_ℂ := by
        rw [← hP.2.2 x (P x v) v]
        have hidem : P x (P x v) = P x v := congrArg (fun T => T v) (hP.2.1 x)
        rw [hidem]
      have hre : ‖P x v‖ ^ 2 = (⟪P x v, v⟫_ℂ).re := by
        rw [← hid, inner_self_eq_norm_sq_to_K]
        change ‖P x v‖ ^ 2 = ((‖P x v‖ : ℂ) ^ 2).re
        rw [← Complex.ofReal_pow, Complex.ofReal_re]
      rw [hre]
      exact le_trans (Complex.re_le_norm _) (norm_inner_le_norm _ _)
    nlinarith

private lemma canonical_isometric_identification {X : Type} [TopologicalSpace X] [CompactSpace X]
    {N : ℕ} (P : X → (EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)))
    (hP : IsHermitianProj P) :
    ∃ E : (SectionSpace P →L[ℂ] ℂ) →ₗ[ℂ] (C(X, EuclideanSpace ℂ (Fin N)) →L[ℂ] ℂ),
      (∀ Λ f, E Λ f = Λ (projSection P hP f)) ∧
      (∀ Λ, ‖E Λ‖ = ‖Λ‖) ∧
      (∀ Λ f, E Λ (projSection P hP f).toFun = E Λ f) ∧
      (∀ Ψ : C(X, EuclideanSpace ℂ (Fin N)) →L[ℂ] ℂ,
        (∀ f, Ψ (projSection P hP f).toFun = Ψ f) →
        ∃! Λ, E Λ = Ψ) := by
  let projLin : C(X, EuclideanSpace ℂ (Fin N)) →ₗ[ℂ] SectionSpace P :=
    { toFun := projSection P hP
      map_add' := fun f g => (SectionSpace.mk.injEq _ _ _ _).mpr
        (ContinuousMap.ext fun x => map_add (P x) (f x) (g x))
      map_smul' := fun c f => (SectionSpace.mk.injEq _ _ _ _).mpr
        (ContinuousMap.ext fun x => map_smul (P x) c (f x)) }
  let projCLM : C(X, EuclideanSpace ℂ (Fin N)) →L[ℂ] SectionSpace P :=
    projLin.mkContinuous 1 fun f => by
      rw [one_mul]
      exact sectionSpace_norm_le _ (norm_nonneg f) fun x =>
        le_trans (hermitianProj_norm_le hP x (f x)) (ContinuousMap.norm_coe_le_norm f x)
  have hproj_norm : ‖projCLM‖ ≤ 1 :=
    LinearMap.mkContinuous_norm_le projLin zero_le_one _
  let inclLin : SectionSpace P →ₗ[ℂ] C(X, EuclideanSpace ℂ (Fin N)) :=
    { toFun := SectionSpace.toFun
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let inclCLM : SectionSpace P →L[ℂ] C(X, EuclideanSpace ℂ (Fin N)) :=
    inclLin.mkContinuous 1 fun s => by rw [one_mul]; rfl
  have hproj_incl : ∀ s : SectionSpace P, projSection P hP s.toFun = s := fun s => by
    cases s with | mk tf hp =>
    refine (SectionSpace.mk.injEq _ _ _ _).mpr ?_
    exact ContinuousMap.ext fun x => hp x
  let E : (SectionSpace P →L[ℂ] ℂ) →ₗ[ℂ] (C(X, EuclideanSpace ℂ (Fin N)) →L[ℂ] ℂ) :=
    { toFun := fun Λ => Λ.comp projCLM
      map_add' := fun Λ₁ Λ₂ => by ext f; rfl
      map_smul' := fun c Λ => by ext f; rfl }
  refine ⟨E, fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro Λ
    apply le_antisymm
    · calc
        ‖Λ.comp projCLM‖ ≤ ‖Λ‖ * ‖projCLM‖ := ContinuousLinearMap.opNorm_comp_le Λ projCLM
        _ ≤ ‖Λ‖ * 1 := mul_le_mul_of_nonneg_left hproj_norm (norm_nonneg Λ)
        _ = ‖Λ‖ := mul_one _
    · refine ContinuousLinearMap.opNorm_le_bound Λ (norm_nonneg (E Λ)) fun s => ?_
      have heq : E Λ s.toFun = Λ s := by
        change Λ (projSection P hP s.toFun) = Λ s
        rw [hproj_incl s]
      rw [← heq]
      exact (E Λ).le_opNorm s.toFun
  · intro Λ f
    change Λ (projSection P hP (projSection P hP f).toFun) = Λ (projSection P hP f)
    rw [hproj_incl (projSection P hP f)]
  · intro Ψ hΨ
    refine ⟨Ψ.comp inclCLM, ?_, ?_⟩
    · ext f
      exact hΨ f
    · intro Λ hΛ
      ext s
      have := congrArg (fun Φ => Φ s.toFun) hΛ
      change Λ (projSection P hP s.toFun) = Ψ s.toFun at this
      rwa [hproj_incl s] at this

/-!
### Section 5: Assembly of `OMA.solution`
-/

theorem OMA.solution : type_of% @OMA.S_mo_322443.main :=
  ⟨fun _ _ Λ =>
      ⟨fun _ hc _ hf => canonicalVariation_smul Λ hc hf,
       fun _ _ hf hfg => canonicalVariation_mono Λ hf hfg,
       fun _ _ hf hg => canonicalVariation_add Λ hf hg,
       canonicalVariation_const_one Λ,
       fun s => norm_apply_le_canonicalVariation Λ s⟩,
   fun P hP Λ => canonical_representation P hP Λ,
   fun P _ ν _ σ => converse_pairing P ν σ,
   fun P hP => canonical_isometric_identification P hP⟩
