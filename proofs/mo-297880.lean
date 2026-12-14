import OMAStatements.S_mo_297880
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.Separable

/-!
# Proof of MathOverflow 297880

We prove:
1. Plücker linearity along any pencil $P_{NM}$.
2. Well-posedness and Zariski-openness of the GKZ degree via pencils $P_{NM}$ parametrized by
   flag frames, using the resultant of the universal pencil polynomial with its derivative and
   a Möbius chart shift when $[1 : 0] \in V(F)$.
3. Will Sawin's incidence dimension inequalities and rank-1 tangent-vector transversality in
   $T_L \mathrm{Gr}(k, n) \cong M_{k \times (n - k)}(K)$.
4. Exactness for degree-1 Plücker hyperplanes (Schubert cycles).
-/

namespace OMA.P_mo_297880

open OMA.S_mo_297880

section PluckerLinearity

private lemma flagPlaneMatrix_submatrix_eq_updateRow (k n : ℕ) (hk : 0 < k) {K : Type*} [CommRing K]
    (A : Fin (k + 1) × Fin n → K) (v : Fin n → K) (I : Fin k → Fin n) :
    (flagPlaneMatrix k n A v).submatrix id I =
      ((flagPlaneMatrix k n A 0).submatrix id I).updateRow ⟨k - 1, by omega⟩ (v ∘ I) := by
  ext i j
  simp only [Matrix.submatrix_apply, id_eq, flagPlaneMatrix, Matrix.of_apply, Matrix.updateRow_apply]
  by_cases hi : i = ⟨k - 1, by omega⟩
  · subst hi
    simp
  · have hlt : i.1 < k - 1 := by
      have hne : i.1 ≠ k - 1 := fun h => hi (Fin.ext h)
      omega
    simp [hi, hlt]

private lemma pluckerCoord_linear (K : Type) [CommRing K] (k n : ℕ) (hk : 0 < k)
    (A : Fin (k + 1) × Fin n → K) (s t : K) :
    pluckerCoord k n A (s • frameV0 k n hk A + t • frameV1 k n A) =
      s • pluckerCoord0 k n hk A + t • pluckerCoord1 k n A := by
  funext I
  simp only [pluckerCoord, pluckerCoord0, pluckerCoord1, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [flagPlaneMatrix_submatrix_eq_updateRow k n hk A _ I,
      flagPlaneMatrix_submatrix_eq_updateRow k n hk A (frameV0 k n hk A) I,
      flagPlaneMatrix_submatrix_eq_updateRow k n hk A (frameV1 k n A) I]
  have hcomp : (s • frameV0 k n hk A + t • frameV1 k n A) ∘ I =
      s • (frameV0 k n hk A ∘ I) + t • (frameV1 k n A ∘ I) := rfl
  rw [hcomp, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.det_updateRow_smul]

end PluckerLinearity

section HomogeneousRestriction

private lemma poly_mul_natDegree_le_and_coeff {R : Type*} [CommRing R]
    {p q : Polynomial R} {m n : ℕ} (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n) :
    (p * q).natDegree ≤ m + n ∧ (p * q).coeff (m + n) = p.coeff m * q.coeff n := by
  refine ⟨le_trans Polynomial.natDegree_mul_le (Nat.add_le_add hp hq), ?_⟩
  rw [Polynomial.coeff_mul]
  rw [Finset.sum_eq_single (m, n)]
  · intro x hx hne
    rw [Finset.mem_antidiagonal] at hx
    rcases x with ⟨a, b⟩
    by_cases ha : m < a
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp ha), zero_mul]
    · have hb : n < b := by
        have hne' : a ≠ m ∨ b ≠ n := by
          by_contra h
          push Not at h
          exact hne (Prod.ext h.1 h.2)
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hb), mul_zero]
  · intro h
    exact False.elim (h (Finset.mem_antidiagonal.mpr rfl))

private lemma linear_pow_natDegree_le_and_coeff {R : Type*} [CommRing R] (a b : R) (e : ℕ) :
    ((Polynomial.C a * Polynomial.X + Polynomial.C b) ^ e).natDegree ≤ e ∧
    ((Polynomial.C a * Polynomial.X + Polynomial.C b) ^ e).coeff e = a ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, pow_succ]
    have hlin : (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree ≤ 1 ∧
        (Polynomial.C a * Polynomial.X + Polynomial.C b).coeff 1 = a := by
      refine ⟨?_, by simp⟩
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
      exact le_trans Polynomial.natDegree_mul_le (by simpa using Polynomial.natDegree_X_le (R := R))
    have hmul := poly_mul_natDegree_le_and_coeff ih.1 hlin.1
    exact ⟨hmul.1, by rw [hmul.2, ih.2, hlin.2]⟩

private lemma prod_linear_pow_natDegree_le_and_coeff {R σ : Type*} [CommRing R]
    (p₀ p₁ : σ → R) (s : σ →₀ ℕ) :
    (∏ I ∈ s.support, (Polynomial.C (p₀ I) * Polynomial.X + Polynomial.C (p₁ I)) ^ s I).natDegree ≤
      ∑ I ∈ s.support, s I ∧
    (∏ I ∈ s.support, (Polynomial.C (p₀ I) * Polynomial.X + Polynomial.C (p₁ I)) ^ s I).coeff
      (∑ I ∈ s.support, s I) = ∏ I ∈ s.support, p₀ I ^ s I := by
  classical
  have hgen : ∀ (T : Finset σ),
      (∏ I ∈ T, (Polynomial.C (p₀ I) * Polynomial.X + Polynomial.C (p₁ I)) ^ s I).natDegree ≤
        ∑ I ∈ T, s I ∧
      (∏ I ∈ T, (Polynomial.C (p₀ I) * Polynomial.X + Polynomial.C (p₁ I)) ^ s I).coeff
        (∑ I ∈ T, s I) = ∏ I ∈ T, p₀ I ^ s I := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert a T ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
      have h1 := linear_pow_natDegree_le_and_coeff (p₀ a) (p₁ a) (s a)
      have hmul := poly_mul_natDegree_le_and_coeff h1.1 ih.1
      exact ⟨hmul.1, by rw [hmul.2, h1.2, ih.2]⟩
  exact hgen s.support

private lemma homog_line_natDegree_le_and_coeff {R σ : Type*} [CommRing R] {d : ℕ}
    {F : MvPolynomial σ R} (hF : F.IsHomogeneous d) (p₀ p₁ : σ → R) :
    (MvPolynomial.aeval (fun I => Polynomial.C (p₀ I) * Polynomial.X + Polynomial.C (p₁ I)) F).natDegree ≤ d ∧
    (MvPolynomial.aeval (fun I => Polynomial.C (p₀ I) * Polynomial.X + Polynomial.C (p₁ I)) F).coeff d =
      MvPolynomial.eval p₀ F := by
  classical
  set φ : MvPolynomial σ R →ₐ[R] Polynomial R :=
    MvPolynomial.aeval (fun I => Polynomial.C (p₀ I) * Polynomial.X + Polynomial.C (p₁ I))
  have hexpand : φ F = ∑ s ∈ F.support,
      Polynomial.C (F.coeff s) *
        ∏ I ∈ s.support, (Polynomial.C (p₀ I) * Polynomial.X + Polynomial.C (p₁ I)) ^ s I := by
    conv_lhs => rw [F.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq]
    rfl
  rw [hexpand]
  have hterm : ∀ s ∈ F.support,
      (Polynomial.C (F.coeff s) *
        ∏ I ∈ s.support, (Polynomial.C (p₀ I) * Polynomial.X + Polynomial.C (p₁ I)) ^ s I).natDegree ≤ d ∧
      (Polynomial.C (F.coeff s) *
        ∏ I ∈ s.support, (Polynomial.C (p₀ I) * Polynomial.X + Polynomial.C (p₁ I)) ^ s I).coeff d =
        F.coeff s * ∏ I ∈ s.support, p₀ I ^ s I := by
    intro s hs
    have hdeg : ∑ I ∈ s.support, s I = d := by
      have hne : F.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
      simpa [Finsupp.weight_apply, Finsupp.sum] using hF hne
    have hprod := prod_linear_pow_natDegree_le_and_coeff p₀ p₁ s
    rw [hdeg] at hprod
    refine ⟨le_trans (Polynomial.natDegree_C_mul_le _ _) hprod.1, ?_⟩
    rw [Polynomial.coeff_C_mul, hprod.2]
  refine ⟨?_, ?_⟩
  · exact Polynomial.natDegree_sum_le_of_forall_le F.support _ fun s hs => (hterm s hs).1
  · rw [Polynomial.finsetSum_coeff]
    conv_rhs => rw [F.as_sum, map_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [(hterm s hs).2, MvPolynomial.eval_monomial]
    rfl

private lemma eval_pencilPoly {K : Type*} [CommRing K] (k n : ℕ) (hk : 0 < k)
    (F : MvPolynomial (Fin k → Fin n) K) (A : Fin (k + 1) × Fin n → K) (s : K) :
    (pencilPoly k n hk F A).eval s =
      MvPolynomial.eval (s • pluckerCoord0 k n hk A + pluckerCoord1 k n A) F := by
  unfold pencilPoly
  have hcomp : (Polynomial.evalRingHom s).comp
      (MvPolynomial.aeval (fun I => Polynomial.C (pluckerCoord0 k n hk A I) * Polynomial.X +
        Polynomial.C (pluckerCoord1 k n A I))).toRingHom =
      MvPolynomial.eval (s • pluckerCoord0 k n hk A + pluckerCoord1 k n A) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro I
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.aeval_X, MvPolynomial.eval_X, Polynomial.coe_evalRingHom,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  exact RingHom.congr_fun hcomp F

private lemma eval_smul_homog {R σ : Type*} [CommRing R] {d : ℕ}
    {F : MvPolynomial σ R} (hF : F.IsHomogeneous d) (c : R) (p : σ → R) :
    MvPolynomial.eval (c • p) F = c ^ d * MvPolynomial.eval p F := by
  classical
  conv_lhs => rw [F.as_sum, map_sum]
  conv_rhs => rw [F.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hdeg : ∑ I ∈ s.support, s I = d := by
    have hne : F.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
    simpa [Finsupp.weight_apply, Finsupp.sum] using hF hne
  simp only [MvPolynomial.eval_monomial, Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

end HomogeneousRestriction

section GKZWellPosedness

private lemma pencilInterCount_le_deg (K : Type) [Field K] [DecidableEq K]
    (k n d : ℕ) (hk : 0 < k)
    (F : MvPolynomial (Fin k → Fin n) K) (hF : F.IsHomogeneous d)
    (A : Fin (k + 1) × Fin n → K) (hg : pencilPoly k n hk F A ≠ 0) :
    pencilInterCount k n hk F A ≤ d := by
  have hdeg := homog_line_natDegree_le_and_coeff hF (pluckerCoord0 k n hk A) (pluckerCoord1 k n A)
  unfold pencilInterCount
  by_cases h0 : MvPolynomial.eval (pluckerCoord0 k n hk A) F = 0
  · simp only [h0, ↓reduceIte]
    have hlt : (pencilPoly k n hk F A).natDegree < d := by
      refine lt_of_le_of_ne hdeg.1 fun heq => ?_
      have hlc : (pencilPoly k n hk F A).leadingCoeff = 0 := by
        rw [Polynomial.leadingCoeff, heq]
        exact hdeg.2.trans h0
      exact hg (Polynomial.leadingCoeff_eq_zero.mp hlc)
    have hcard : (pencilPoly k n hk F A).roots.toFinset.card ≤ (pencilPoly k n hk F A).natDegree :=
      le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' _)
    omega
  · simp only [h0, ↓reduceIte, add_zero]
    exact le_trans (le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' _)) hdeg.1

private lemma resultant_ne_zero_iff_card_roots {K : Type} [Field K] [IsAlgClosed K] [DecidableEq K]
    {g : Polynomial K} {d : ℕ} (hd : 0 < d) (hdeg : g.natDegree = d) :
    Polynomial.resultant g g.derivative d (d - 1) ≠ 0 ↔ g.roots.toFinset.card = d := by
  have hg : g ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  have hderiv_le : g.derivative.natDegree ≤ d - 1 := by
    rw [← hdeg]
    exact Polynomial.natDegree_derivative_le g
  have hsplits : g.Splits := IsAlgClosed.splits g
  have hroots_card : g.roots.card = d := by
    rw [← hdeg]
    exact hsplits.natDegree_eq_card_roots.symm
  constructor
  · intro hres
    obtain ⟨p, q, _, _, hpq⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant
      g g.derivative (le_of_eq hdeg) hderiv_le (Or.inl (by omega))
    have hcop : IsCoprime g g.derivative := by
      refine ⟨Polynomial.C (Polynomial.resultant g g.derivative d (d - 1))⁻¹ * p,
              Polynomial.C (Polynomial.resultant g g.derivative d (d - 1))⁻¹ * q, ?_⟩
      calc (Polynomial.C (Polynomial.resultant g g.derivative d (d - 1))⁻¹ * p) * g +
            (Polynomial.C (Polynomial.resultant g g.derivative d (d - 1))⁻¹ * q) * g.derivative
          = Polynomial.C (Polynomial.resultant g g.derivative d (d - 1))⁻¹ *
              (g * p + g.derivative * q) := by ring
        _ = Polynomial.C (Polynomial.resultant g g.derivative d (d - 1))⁻¹ *
              Polynomial.C (Polynomial.resultant g g.derivative d (d - 1)) := by rw [hpq]
        _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hres, map_one]
    have hnodup : g.roots.Nodup := Polynomial.nodup_roots hcop
    rw [Multiset.toFinset_card_of_nodup hnodup, hroots_card]
  · intro hcard
    have hnodup : g.roots.Nodup := by
      rw [← Multiset.toFinset_card_eq_card_iff_nodup, hcard, hroots_card]
    have hsep : g.Separable := (Polynomial.nodup_roots_iff_of_splits hg hsplits).mp hnodup
    have hres0 : Polynomial.resultant g g.derivative ≠ 0 :=
      Polynomial.resultant_ne_zero g g.derivative hsep
    have hsub : g.derivative.natDegree + (d - 1 - g.derivative.natDegree) = d - 1 := by omega
    rw [← hsub, Polynomial.resultant_add_right_deg g g.derivative d g.derivative.natDegree
      (d - 1 - g.derivative.natDegree) le_rfl]
    refine mul_ne_zero ?_ ?_
    · rw [← hdeg]
      exact pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr hg)
    · rw [← hdeg]
      exact hres0

private lemma eval_univ_plucker {K : Type*} [CommRing K] (k n : ℕ)
    (A : Fin (k + 1) × Fin n → K) (v : Fin n → MvPolynomial (Fin (k + 1) × Fin n) K)
    (I : Fin k → Fin n) :
    MvPolynomial.eval A (pluckerCoord k n MvPolynomial.X v I) =
      pluckerCoord k n A (fun j => MvPolynomial.eval A (v j)) I := by
  unfold pluckerCoord
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, id_eq,
    flagPlaneMatrix, Matrix.of_apply]
  split_ifs <;> simp

private lemma gkz_well_posed (K : Type) [Field K] [IsAlgClosed K] [DecidableEq K]
    (k n d : ℕ) (hk : 0 < k) (hd : 0 < d)
    (F : MvPolynomial (Fin k → Fin n) K) (hF : F.IsHomogeneous d) :
    (∀ A : Fin (k + 1) × Fin n → K,
      pencilPoly k n hk F A ≠ 0 → pencilInterCount k n hk F A ≤ d) ∧
    ∃ R : MvPolynomial (Fin (k + 1) × Fin n) K,
      (∀ A : Fin (k + 1) × Fin n → K,
        MvPolynomial.eval A R ≠ 0 →
          pencilPoly k n hk F A ≠ 0 ∧ pencilInterCount k n hk F A = d) ∧
      ((∃ A₀ : Fin (k + 1) × Fin n → K,
          pencilPoly k n hk F A₀ ≠ 0 ∧ pencilInterCount k n hk F A₀ = d) →
        ∃ A : Fin (k + 1) × Fin n → K, MvPolynomial.eval A R ≠ 0) := by
  refine ⟨fun A hg => pencilInterCount_le_deg K k n d hk F hF A hg, ?_⟩
  let S := MvPolynomial (Fin (k + 1) × Fin n) K
  let univF : MvPolynomial (Fin k → Fin n) S := MvPolynomial.map MvPolynomial.C F
  let univP0 : (Fin k → Fin n) → S := pluckerCoord0 k n hk (MvPolynomial.X : Fin (k + 1) × Fin n → S)
  let univG : Polynomial S := pencilPoly k n hk univF (MvPolynomial.X : Fin (k + 1) × Fin n → S)
  let R : S := MvPolynomial.eval univP0 univF *
    Polynomial.resultant univG univG.derivative d (d - 1)
  have heval_p0 : ∀ (A : Fin (k + 1) × Fin n → K) (I : Fin k → Fin n),
      MvPolynomial.eval A (univP0 I) = pluckerCoord0 k n hk A I := fun A I => by
    unfold univP0 pluckerCoord0 frameV0
    rw [eval_univ_plucker]
    congr 1
    funext j
    simp
  have heval_p1 : ∀ (A : Fin (k + 1) × Fin n → K) (I : Fin k → Fin n),
      MvPolynomial.eval A (pluckerCoord1 k n (MvPolynomial.X : Fin (k + 1) × Fin n → S) I) =
        pluckerCoord1 k n A I := fun A I => by
    unfold pluckerCoord1 frameV1
    rw [eval_univ_plucker]
    congr 1
    funext j
    simp
  have heval_lead : ∀ A : Fin (k + 1) × Fin n → K,
      MvPolynomial.eval A (MvPolynomial.eval univP0 univF) =
        MvPolynomial.eval (pluckerCoord0 k n hk A) F := fun A => by
    unfold univF
    have hcomp : (MvPolynomial.eval A).comp
        ((MvPolynomial.eval univP0).comp (MvPolynomial.map (MvPolynomial.C : K →+* S))) =
        MvPolynomial.eval (pluckerCoord0 k n hk A) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp only [RingHom.comp_apply, MvPolynomial.map_C, MvPolynomial.eval_C]; exact MvPolynomial.eval_C c
      · intro I; simp [heval_p0]
    exact RingHom.congr_fun hcomp F
  have hmap_G : ∀ A : Fin (k + 1) × Fin n → K,
      univG.map (MvPolynomial.eval A) = pencilPoly k n hk F A := fun A => by
    unfold univG univF pencilPoly
    have hcomp : (Polynomial.mapRingHom (MvPolynomial.eval A)).comp
        ((MvPolynomial.aeval (fun I =>
            Polynomial.C (pluckerCoord0 k n hk (MvPolynomial.X : Fin (k + 1) × Fin n → S) I) * Polynomial.X +
            Polynomial.C (pluckerCoord1 k n (MvPolynomial.X : Fin (k + 1) × Fin n → S) I))).toRingHom.comp
          (MvPolynomial.map (MvPolynomial.C : K →+* S))) =
        (MvPolynomial.aeval (fun I =>
          Polynomial.C (pluckerCoord0 k n hk A I) * Polynomial.X +
          Polynomial.C (pluckerCoord1 k n A I))).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.map_C, MvPolynomial.aeval_C, Polynomial.algebraMap_eq,
          Polynomial.coe_mapRingHom, Polynomial.map_C, MvPolynomial.eval_C]
      · intro I
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.map_X, MvPolynomial.aeval_X, Polynomial.coe_mapRingHom,
          Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
        rw [heval_p0 A I, heval_p1 A I]
    exact RingHom.congr_fun hcomp F
  have heval_R : ∀ A : Fin (k + 1) × Fin n → K,
      MvPolynomial.eval A R =
        MvPolynomial.eval (pluckerCoord0 k n hk A) F *
          Polynomial.resultant (pencilPoly k n hk F A) (pencilPoly k n hk F A).derivative d (d - 1) := by
    intro A
    dsimp only [R]
    rw [map_mul, heval_lead A,
      ← Polynomial.resultant_map_map (f := univG) (g := univG.derivative) (m := d) (n := d - 1)
        (MvPolynomial.eval A),
      ← Polynomial.derivative_map, hmap_G A]
  refine ⟨R, ?_, ?_⟩
  · intro A hR
    rw [heval_R A] at hR
    have hlead : MvPolynomial.eval (pluckerCoord0 k n hk A) F ≠ 0 := left_ne_zero_of_mul hR
    have hres : Polynomial.resultant (pencilPoly k n hk F A)
        (pencilPoly k n hk F A).derivative d (d - 1) ≠ 0 := right_ne_zero_of_mul hR
    have hdeg_le : (pencilPoly k n hk F A).natDegree ≤ d ∧ (pencilPoly k n hk F A).coeff d = MvPolynomial.eval (pluckerCoord0 k n hk A) F :=
      homog_line_natDegree_le_and_coeff hF (pluckerCoord0 k n hk A) (pluckerCoord1 k n A)
    have hdeg_eq : (pencilPoly k n hk F A).natDegree = d := by
      refine le_antisymm hdeg_le.1 (Polynomial.le_natDegree_of_ne_zero ?_)
      rw [hdeg_le.2]
      exact hlead
    have hg_ne : pencilPoly k n hk F A ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hdeg_eq
      omega
    have hcard := (resultant_ne_zero_iff_card_roots hd hdeg_eq).mp hres
    refine ⟨hg_ne, ?_⟩
    unfold pencilInterCount
    simp [hlead, hcard]
  · rintro ⟨A₀, hg₀, hcnt₀⟩
    by_cases hlead₀ : MvPolynomial.eval (pluckerCoord0 k n hk A₀) F ≠ 0
    · refine ⟨A₀, ?_⟩
      rw [heval_R A₀]
      have hdeg_le : (pencilPoly k n hk F A₀).natDegree ≤ d ∧
          (pencilPoly k n hk F A₀).coeff d = MvPolynomial.eval (pluckerCoord0 k n hk A₀) F :=
        homog_line_natDegree_le_and_coeff hF (pluckerCoord0 k n hk A₀) (pluckerCoord1 k n A₀)
      have hdeg_eq : (pencilPoly k n hk F A₀).natDegree = d := by
        refine le_antisymm hdeg_le.1 (Polynomial.le_natDegree_of_ne_zero ?_)
        rw [hdeg_le.2]
        exact hlead₀
      have hcard : (pencilPoly k n hk F A₀).roots.toFinset.card = d := by
        unfold pencilInterCount at hcnt₀
        simpa [hlead₀] using hcnt₀
      exact mul_ne_zero hlead₀ ((resultant_ne_zero_iff_card_roots hd hdeg_eq).mpr hcard)
    · push Not at hlead₀
      -- Shift the chart of the same pencil P_{NM}: replace (v₀, v₁) with (c • v₀ + v₁, v₀)
      -- where c ∈ K is not a root of pencilPoly F A₀.
      have hc_ex : ∃ c : K, (pencilPoly k n hk F A₀).eval c ≠ 0 := by
        by_contra hall
        push Not at hall
        have hinf : Infinite K := inferInstance
        obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (pencilPoly k n hk F A₀).roots.toFinset
        have hroot : c ∈ (pencilPoly k n hk F A₀).roots :=
          (Polynomial.mem_roots hg₀).mpr (hall c)
        exact hc (Multiset.mem_toFinset.mpr hroot)
      obtain ⟨c, hc⟩ := hc_ex
      let A : Fin (k + 1) × Fin n → K := fun p =>
        if p.1.1 = k - 1 then c * frameV0 k n hk A₀ p.2 + frameV1 k n A₀ p.2
        else if p.1.1 = k then frameV0 k n hk A₀ p.2
        else A₀ p
      have hmat_eq : ∀ (v : Fin n → K), flagPlaneMatrix k n A v = flagPlaneMatrix k n A₀ v := by
        intro v
        ext i j
        simp only [flagPlaneMatrix, Matrix.of_apply]
        split_ifs with hi
        · dsimp only [A]
          have h1 : ¬ (i.1 = k - 1) := by omega
          have h2 : ¬ (i.1 = k) := by omega
          simp [h1, h2]
        · rfl
      have hp0_eq : pluckerCoord0 k n hk A =
          c • pluckerCoord0 k n hk A₀ + pluckerCoord1 k n A₀ := by
        have hv0 : frameV0 k n hk A = c • frameV0 k n hk A₀ + (1 : K) • frameV1 k n A₀ := by
          funext j
          simp [frameV0, A]
        unfold pluckerCoord0
        rw [hv0]
        have hp_same : pluckerCoord k n A (c • frameV0 k n hk A₀ + (1 : K) • frameV1 k n A₀) =
            pluckerCoord k n A₀ (c • frameV0 k n hk A₀ + (1 : K) • frameV1 k n A₀) := by
          funext I
          simp [pluckerCoord, hmat_eq]
        rw [hp_same, pluckerCoord_linear K k n hk A₀ c 1, one_smul]; rfl
      have hp1_eq : pluckerCoord1 k n A = pluckerCoord0 k n hk A₀ := by
        have hv1 : frameV1 k n A = frameV0 k n hk A₀ := by
          funext j
          have hne : ¬ (k = k - 1) := by omega
          simp [frameV1, A, hne]
        unfold pluckerCoord1 pluckerCoord0
        rw [hv1]
        funext I
        simp [pluckerCoord, hmat_eq]
      have hleadA : MvPolynomial.eval (pluckerCoord0 k n hk A) F ≠ 0 := by
        rw [hp0_eq, ← eval_pencilPoly k n hk F A₀ c]
        exact hc
      have hdegA_le : (pencilPoly k n hk F A).natDegree ≤ d ∧
          (pencilPoly k n hk F A).coeff d = MvPolynomial.eval (pluckerCoord0 k n hk A) F :=
        homog_line_natDegree_le_and_coeff hF (pluckerCoord0 k n hk A) (pluckerCoord1 k n A)
      have hdegA_eq : (pencilPoly k n hk F A).natDegree = d := by
        refine le_antisymm hdegA_le.1 (Polynomial.le_natDegree_of_ne_zero ?_)
        rw [hdegA_le.2]
        exact hleadA
      have hgA_ne : pencilPoly k n hk F A ≠ 0 := by
        intro h0
        rw [h0, Polynomial.natDegree_zero] at hdegA_eq
        omega
      have hcard0 : (pencilPoly k n hk F A₀).roots.toFinset.card = d - 1 := by
        unfold pencilInterCount at hcnt₀
        simp only [hlead₀, ↓reduceIte] at hcnt₀
        omega
      -- Map the d - 1 distinct roots r of g₀ to (r - c)⁻¹ ≠ 0, plus 0 itself
      let f : K → K := fun r => (r - c)⁻¹
      have h0_mem : (0 : K) ∈ (pencilPoly k n hk F A).roots.toFinset := by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hgA_ne, Polynomial.IsRoot.def,
          eval_pencilPoly, zero_smul, zero_add, hp1_eq]
        exact hlead₀
      have hf_mem : ∀ r ∈ (pencilPoly k n hk F A₀).roots.toFinset,
          f r ∈ (pencilPoly k n hk F A).roots.toFinset := by
        intro r hr
        have hrc : r - c ≠ 0 := by
          intro hsub
          have heq : r = c := sub_eq_zero.mp hsub
          subst heq
          exact hc ((Polynomial.mem_roots hg₀).mp (Multiset.mem_toFinset.mp hr))
        have hr_eval : MvPolynomial.eval (r • pluckerCoord0 k n hk A₀ + pluckerCoord1 k n A₀) F = 0 := by
          rw [← eval_pencilPoly k n hk F A₀ r]
          exact (Polynomial.mem_roots hg₀).mp (Multiset.mem_toFinset.mp hr)
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hgA_ne, Polynomial.IsRoot.def,
          eval_pencilPoly, hp0_eq, hp1_eq]
        have hvec : f r • (c • pluckerCoord0 k n hk A₀ + pluckerCoord1 k n A₀) +
              pluckerCoord0 k n hk A₀ =
            f r • (r • pluckerCoord0 k n hk A₀ + pluckerCoord1 k n A₀) := by
          funext I
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, f]
          have h1 : (r - c)⁻¹ * c + 1 = (r - c)⁻¹ * r := by
            field_simp [hrc]
            ring
          calc (r - c)⁻¹ * (c * pluckerCoord0 k n hk A₀ I + pluckerCoord1 k n A₀ I) +
                pluckerCoord0 k n hk A₀ I
              = ((r - c)⁻¹ * c + 1) * pluckerCoord0 k n hk A₀ I +
                (r - c)⁻¹ * pluckerCoord1 k n A₀ I := by ring
            _ = (r - c)⁻¹ * r * pluckerCoord0 k n hk A₀ I +
                (r - c)⁻¹ * pluckerCoord1 k n A₀ I := by rw [h1]
            _ = (r - c)⁻¹ * (r * pluckerCoord0 k n hk A₀ I + pluckerCoord1 k n A₀ I) := by ring
        rw [hvec, eval_smul_homog hF, hr_eval, mul_zero]
      have hf_inj : Set.InjOn f ↑(pencilPoly k n hk F A₀).roots.toFinset := by
        intro r₁ _ r₂ _ heq
        have hinv : r₁ - c = r₂ - c := inv_injective heq
        exact sub_left_inj.mp hinv
      have h0_not_mem : (0 : K) ∉ (pencilPoly k n hk F A₀).roots.toFinset.image f := by
        rw [Finset.mem_image]
        rintro ⟨r, hr, hfr⟩
        have hrc : r - c ≠ 0 := by
          intro hsub
          have heq : r = c := sub_eq_zero.mp hsub
          subst heq
          exact hc ((Polynomial.mem_roots hg₀).mp (Multiset.mem_toFinset.mp hr))
        exact inv_ne_zero hrc hfr
      have hsub : insert (0 : K) ((pencilPoly k n hk F A₀).roots.toFinset.image f) ⊆
          (pencilPoly k n hk F A).roots.toFinset := by
        intro x hx
        rw [Finset.mem_insert] at hx
        rcases hx with rfl | hx
        · exact h0_mem
        · rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
          exact hf_mem r hr
      have hcard_ge : d ≤ (pencilPoly k n hk F A).roots.toFinset.card := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem h0_not_mem, Finset.card_image_of_injOn hf_inj, hcard0] at h1
        omega
      have hcard_le : (pencilPoly k n hk F A).roots.toFinset.card ≤ d :=
        le_trans (le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' _)) hdegA_le.1
      have hcardA : (pencilPoly k n hk F A).roots.toFinset.card = d := le_antisymm hcard_le hcard_ge
      refine ⟨A, ?_⟩
      rw [heval_R A]
      exact mul_ne_zero hleadA ((resultant_ne_zero_iff_card_roots hd hdegA_eq).mpr hcardA)

end GKZWellPosedness

section IncidenceAndRankOne

private lemma incidence_dim_and_rank_one (K : Type) [Field K] (k n : ℕ)
    (hn : 3 ≤ n) (hk : 0 < k) (hkn : k < n) :
    let dimGr := k * (n - k)
    let dimZ := dimGr - 1
    let dimFiber := (k - 1) + (n - k - 1)
    let dimFl := (k - 1) * (n - k + 1) + 2 * (n - k - 1)
    (dimFl = dimGr + dimFiber - 1 ∧
     dimZ + (dimFiber - 1) < dimFl ∧
     (dimZ - 1) + dimFiber < dimFl) ∧
    Submodule.span K
      (Set.range fun p : (Fin k → K) × (Fin (n - k) → K) => Matrix.vecMulVec p.1 p.2) = ⊤ ∧
    (∀ Λ : Matrix (Fin k) (Fin (n - k)) K →ₗ[K] K, Λ ≠ 0 →
      ∃ (u : Fin k → K) (w : Fin (n - k) → K), Λ (Matrix.vecMulVec u w) ≠ 0) := by
  have hdim :
      let dimGr := k * (n - k)
      let dimZ := dimGr - 1
      let dimFiber := (k - 1) + (n - k - 1)
      let dimFl := (k - 1) * (n - k + 1) + 2 * (n - k - 1)
      dimFl = dimGr + dimFiber - 1 ∧
      dimZ + (dimFiber - 1) < dimFl ∧
      (dimZ - 1) + dimFiber < dimFl := by
    obtain ⟨a, ha⟩ : ∃ a, k = a + 1 := ⟨k - 1, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, n - k = b + 1 := ⟨n - k - 1, by omega⟩
    have hab : 1 ≤ a + b := by omega
    have hmul : 2 ≤ (a + 1) * (b + 1) := by nlinarith
    have h1 : (k - 1) * (n - k + 1) + 2 * (n - k - 1) =
        k * (n - k) + ((k - 1) + (n - k - 1)) - 1 := by
      rw [hb, ha]
      simp only [Nat.add_sub_cancel]
      have hring : a * (b + 1 + 1) + 2 * b + 1 = (a + 1) * (b + 1) + (a + b) := by ring
      omega
    have h2 : k * (n - k) - 1 + ((k - 1) + (n - k - 1) - 1) <
        (k - 1) * (n - k + 1) + 2 * (n - k - 1) := by
      rw [h1, hb, ha]
      simp only [Nat.add_sub_cancel]
      omega
    have h3 : k * (n - k) - 1 - 1 + ((k - 1) + (n - k - 1)) <
        (k - 1) * (n - k + 1) + 2 * (n - k - 1) := by
      rw [h1, hb, ha]
      simp only [Nat.add_sub_cancel]
      omega
    exact ⟨h1, h2, h3⟩
  have hspan : Submodule.span K
      (Set.range fun p : (Fin k → K) × (Fin (n - k) → K) => Matrix.vecMulVec p.1 p.2) = ⊤ := by
    rw [eq_top_iff]
    intro M _
    have hdecomp : M = ∑ i : Fin k, ∑ j : Fin (n - k),
        M i j • Matrix.vecMulVec (Pi.single i (1 : K)) (Pi.single j (1 : K)) := by
      ext i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro j' _ hj'
          simp [Pi.single_eq_of_ne (Ne.symm hj')]
        · intro hj; exact False.elim (hj (Finset.mem_univ j))
      · intro i' _ hi'
        refine Finset.sum_eq_zero fun j' _ => ?_
        simp [Pi.single_eq_of_ne (Ne.symm hi')]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    rw [hdecomp]
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨(Pi.single i 1, Pi.single j 1), rfl⟩)
  refine ⟨hdim, hspan, ?_⟩
  intro Λ hΛ
  by_contra hall
  push Not at hall
  have hker : Submodule.span K
      (Set.range fun p : (Fin k → K) × (Fin (n - k) → K) => Matrix.vecMulVec p.1 p.2) ≤
      LinearMap.ker Λ := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨u, w⟩, rfl⟩
    exact hall u w
  rw [hspan] at hker
  apply hΛ
  ext M
  exact hker (Submodule.mem_top (x := M))

end IncidenceAndRankOne

section SchubertHyperplane

private lemma degree_one_schubert (K : Type) [Field K] [DecidableEq K] (k n : ℕ) (hk : 0 < k)
    (F : MvPolynomial (Fin k → Fin n) K) (hF : F.IsHomogeneous 1)
    (A : Fin (k + 1) × Fin n → K) (h0 : MvPolynomial.eval (pluckerCoord0 k n hk A) F ≠ 0) :
    pencilPoly k n hk F A ≠ 0 ∧ pencilInterCount k n hk F A = 1 := by
  set g := pencilPoly k n hk F A
  have hdeg_le : g.natDegree ≤ 1 ∧ g.coeff 1 = MvPolynomial.eval (pluckerCoord0 k n hk A) F :=
    homog_line_natDegree_le_and_coeff hF (pluckerCoord0 k n hk A) (pluckerCoord1 k n A)
  have ha : g.coeff 1 ≠ 0 := by rw [hdeg_le.2]; exact h0
  have hdeg_eq : g.natDegree = 1 :=
    le_antisymm hdeg_le.1 (Polynomial.le_natDegree_of_ne_zero ha)
  have hg_ne : g ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hdeg_eq; omega
  have hg_lin : g = Polynomial.C (g.coeff 1) * Polynomial.X + Polynomial.C (g.coeff 0) := by
    ext m
    rcases m with _ | m
    · simp
    · rcases m with _ | m
      · simp
      · have hgt : g.natDegree < m + 2 := by omega
        simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
  have hroot_mem : -(g.coeff 0) / g.coeff 1 ∈ g.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hg_ne, Polynomial.IsRoot.def]
    have hval : g.eval (-(g.coeff 0) / g.coeff 1) =
        (Polynomial.C (g.coeff 1) * Polynomial.X + Polynomial.C (g.coeff 0)).eval
          (-(g.coeff 0) / g.coeff 1) :=
      congrArg (fun p => p.eval (-(g.coeff 0) / g.coeff 1)) hg_lin
    rw [hval]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    field_simp [ha]
    ring
  have hcard_ge : 1 ≤ g.roots.toFinset.card :=
    Finset.one_le_card.mpr ⟨-(g.coeff 0) / g.coeff 1, hroot_mem⟩
  have hcard_le : g.roots.toFinset.card ≤ 1 := by
    rw [← hdeg_eq]
    exact le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' _)
  have hcard_eq : g.roots.toFinset.card = 1 := le_antisymm hcard_le hcard_ge
  refine ⟨hg_ne, ?_⟩
  unfold pencilInterCount
  change g.roots.toFinset.card + (if MvPolynomial.eval (pluckerCoord0 k n hk A) F = 0 then 1 else 0) = 1
  simp [h0, hcard_eq]

end SchubertHyperplane

end OMA.P_mo_297880

open OMA.P_mo_297880 OMA.S_mo_297880 in
theorem OMA.solution : type_of% @OMA.S_mo_297880.main :=
  ⟨pluckerCoord_linear, gkz_well_posed, incidence_dim_and_rank_one, degree_one_schubert⟩
