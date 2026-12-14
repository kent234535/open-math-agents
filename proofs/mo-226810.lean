import OMAStatements.S_mo_226810

namespace OMA.S_mo_226810.Proof

open OMA.S_mo_226810

lemma yoneda_spec_map (k A : Type) [CommRing k] [CommRing A] [Algebra k A]
    (ξ : ∀ (R : Type) [CommRing R] [Algebra k R], (A →ₐ[k] R) → Rˣ) :
    IsNaturalSpecMap k A ξ ↔
      ∃! u : Aˣ, ∀ (R : Type) [CommRing R] [Algebra k R] (φ : A →ₐ[k] R),
        ξ R φ = Units.map φ.toMonoidHom u := by
  constructor
  · intro hnat
    refine ⟨ξ A (AlgHom.id k A), ?_, ?_⟩
    · intro R _ _ φ
      have h := hnat A R φ (AlgHom.id k A)
      simpa using h
    · intro v hv
      have h := hv A (AlgHom.id k A)
      simpa using h.symm
  · rintro ⟨u, hu, _⟩ R S _ _ _ _ f φ
    rw [hu S (f.comp φ), hu R φ]
    apply Units.ext
    rfl

lemma powChar_isAlgChar (k : Type) [CommRing k] (n : Int) :
    IsAlgChar k (powChar k n) := by
  intro R S _ _ _ _ f x
  exact (map_zpow (Units.map f.toMonoidHom) x n).symm

private lemma laurent_mul_max {k : Type} [CommRing k]
    (p q : LaurentPolynomial k)
    (hp : p.coeff.support.Nonempty) (hq : q.coeff.support.Nonempty) :
    (p * q).coeff (p.coeff.support.max' hp + q.coeff.support.max' hq) =
      p.coeff (p.coeff.support.max' hp) * q.coeff (q.coeff.support.max' hq) := by
  let M₁ := p.coeff.support.max' hp
  let M₂ := q.coeff.support.max' hq
  change (p * q).coeff (M₁ + M₂) = p.coeff M₁ * q.coeff M₂
  rw [AddMonoidAlgebra.coeff_mul]
  rw [Finsupp.sum]
  rw [Finset.sum_eq_single M₁]
  · rw [Finsupp.sum]
    rw [Finset.sum_eq_single M₂]
    · simp
    · intro b hb hne
      have hle : b ≤ M₂ := Finset.le_max' q.coeff.support b hb
      have hne' : M₁ + b ≠ M₁ + M₂ := by omega
      simp [hne']
    · intro hnot
      exact absurd (Finset.max'_mem q.coeff.support hq) hnot
  · intro a ha hne
    rw [Finsupp.sum]
    refine Finset.sum_eq_zero ?_
    intro b hb
    have ha_le : a ≤ M₁ := Finset.le_max' p.coeff.support a ha
    have hb_le : b ≤ M₂ := Finset.le_max' q.coeff.support b hb
    have hne' : a + b ≠ M₁ + M₂ := by omega
    simp [hne']
  · intro hnot
    exact absurd (Finset.max'_mem p.coeff.support hp) hnot

private lemma laurent_mul_min {k : Type} [CommRing k]
    (p q : LaurentPolynomial k)
    (hp : p.coeff.support.Nonempty) (hq : q.coeff.support.Nonempty) :
    (p * q).coeff (p.coeff.support.min' hp + q.coeff.support.min' hq) =
      p.coeff (p.coeff.support.min' hp) * q.coeff (q.coeff.support.min' hq) := by
  let m₁ := p.coeff.support.min' hp
  let m₂ := q.coeff.support.min' hq
  change (p * q).coeff (m₁ + m₂) = p.coeff m₁ * q.coeff m₂
  rw [AddMonoidAlgebra.coeff_mul]
  rw [Finsupp.sum]
  rw [Finset.sum_eq_single m₁]
  · rw [Finsupp.sum]
    rw [Finset.sum_eq_single m₂]
    · simp
    · intro b hb hne
      have hge : m₂ ≤ b := Finset.min'_le q.coeff.support b hb
      have hne' : m₁ + b ≠ m₁ + m₂ := by omega
      simp [hne']
    · intro hnot
      exact absurd (Finset.min'_mem q.coeff.support hq) hnot
  · intro a ha hne
    rw [Finsupp.sum]
    refine Finset.sum_eq_zero ?_
    intro b hb
    have ha_ge : m₁ ≤ a := Finset.min'_le p.coeff.support a ha
    have hb_ge : m₂ ≤ b := Finset.min'_le q.coeff.support b hb
    have hne' : a + b ≠ m₁ + m₂ := by omega
    simp [hne']
  · intro hnot
    exact absurd (Finset.min'_mem p.coeff.support hp) hnot

private lemma laurent_unit_eq_C_mul_T {k : Type} [CommRing k] [IsDomain k]
    (u : (LaurentPolynomial k)ˣ) :
    ∃ (c : k) (n : Int), u.1 = LaurentPolynomial.C c * LaurentPolynomial.T n := by
  let p : LaurentPolynomial k := u.1
  let q : LaurentPolynomial k := u.2
  have hpq : p * q = 1 := u.val_inv
  have hp_ne : p.coeff ≠ 0 := by
    intro h0
    have hp0 : p = 0 := AddMonoidAlgebra.ext (by simpa using h0)
    rw [hp0, zero_mul] at hpq
    exact zero_ne_one hpq
  have hq_ne : q.coeff ≠ 0 := by
    intro h0
    have hq0 : q = 0 := AddMonoidAlgebra.ext (by simpa using h0)
    rw [hq0, mul_zero] at hpq
    exact zero_ne_one hpq
  have hp : p.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr hp_ne
  have hq : q.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr hq_ne
  let M₁ := p.coeff.support.max' hp
  let M₂ := q.coeff.support.max' hq
  let m₁ := p.coeff.support.min' hp
  let m₂ := q.coeff.support.min' hq
  have hM_ne : (p * q).coeff (M₁ + M₂) ≠ 0 := by
    rw [laurent_mul_max p q hp hq]
    exact mul_ne_zero
      (Finsupp.mem_support_iff.mp (Finset.max'_mem p.coeff.support hp))
      (Finsupp.mem_support_iff.mp (Finset.max'_mem q.coeff.support hq))
  have hm_ne : (p * q).coeff (m₁ + m₂) ≠ 0 := by
    rw [laurent_mul_min p q hp hq]
    exact mul_ne_zero
      (Finsupp.mem_support_iff.mp (Finset.min'_mem p.coeff.support hp))
      (Finsupp.mem_support_iff.mp (Finset.min'_mem q.coeff.support hq))
  have h1_apply : ∀ z : Int, (1 : LaurentPolynomial k).coeff z = if z = 0 then 1 else 0 := by
    intro z
    change (Finsupp.single (0 : Int) (1 : k)) z = if z = 0 then 1 else 0
    by_cases hz : z = 0
    · subst hz; simp
    · simp [hz]
  have hM0 : M₁ + M₂ = 0 := by
    by_contra hne
    rw [hpq, h1_apply] at hM_ne
    simp [hne] at hM_ne
  have hm0 : m₁ + m₂ = 0 := by
    by_contra hne
    rw [hpq, h1_apply] at hm_ne
    simp [hne] at hm_ne
  have hle1 : m₁ ≤ M₁ := Finset.min'_le p.coeff.support M₁ (Finset.max'_mem p.coeff.support hp)
  have hle2 : m₂ ≤ M₂ := Finset.min'_le q.coeff.support M₂ (Finset.max'_mem q.coeff.support hq)
  have heq1 : m₁ = M₁ := by omega
  refine ⟨p.coeff M₁, M₁, ?_⟩
  apply AddMonoidAlgebra.ext
  ext z
  have hCT : LaurentPolynomial.C (p.coeff M₁) * LaurentPolynomial.T M₁ =
      AddMonoidAlgebra.single M₁ (p.coeff M₁) := by
    change AddMonoidAlgebra.single (0 : Int) (p.coeff M₁) *
        AddMonoidAlgebra.single M₁ (1 : k) = AddMonoidAlgebra.single M₁ (p.coeff M₁)
    rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
  rw [hCT]
  change p.coeff z = (Finsupp.single M₁ (p.coeff M₁)) z
  by_cases hz : z = M₁
  · subst hz; simp
  · rw [Finsupp.single_eq_of_ne hz]
    by_contra hnz
    have hmem : z ∈ p.coeff.support := Finsupp.mem_support_iff.mpr hnz
    have hge : m₁ ≤ z := Finset.min'_le p.coeff.support z hmem
    have hle : z ≤ M₁ := Finset.le_max' p.coeff.support z hmem
    omega

private noncomputable def evalUnit {k R : Type} [CommRing k] [CommRing R] [Algebra k R]
    (x : Rˣ) : LaurentPolynomial k →ₐ[k] R :=
  AddMonoidAlgebra.lift k R Int
    { toFun := fun m => (x ^ Multiplicative.toAdd m : Rˣ).1
      map_one' := by simp
      map_mul' := fun a b => by
        change (x ^ (Multiplicative.toAdd a + Multiplicative.toAdd b) : Rˣ).1 =
          (x ^ Multiplicative.toAdd a : Rˣ).1 * (x ^ Multiplicative.toAdd b : Rˣ).1
        rw [zpow_add]
        rfl }

private lemma evalUnit_T {k R : Type} [CommRing k] [CommRing R] [Algebra k R]
    (x : Rˣ) (n : Int) :
    evalUnit (k := k) x (LaurentPolynomial.T n) = (x ^ n : Rˣ).1 := by
  change (AddMonoidAlgebra.lift k R Int _) (AddMonoidAlgebra.single n (1 : k)) = (x ^ n : Rˣ).1
  rw [AddMonoidAlgebra.lift_single]
  simp

private lemma evalUnit_C {k R : Type} [CommRing k] [CommRing R] [Algebra k R]
    (x : Rˣ) (c : k) :
    evalUnit (k := k) x (LaurentPolynomial.C c) = algebraMap k R c := by
  change (AddMonoidAlgebra.lift k R Int _) (AddMonoidAlgebra.single (0 : Int) c) = algebraMap k R c
  rw [AddMonoidAlgebra.lift_single]
  simp [Algebra.smul_def]

private noncomputable def T_unit (k : Type) [CommRing k] : (LaurentPolynomial k)ˣ where
  val := LaurentPolynomial.T 1
  inv := LaurentPolynomial.T (-1)
  val_inv := by rw [← LaurentPolynomial.T_add]; simp
  inv_val := by rw [← LaurentPolynomial.T_add]; simp

private lemma T_unit_zpow (k : Type) [CommRing k] (n : Int) :
    ((T_unit k) ^ n).1 = LaurentPolynomial.T n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [zpow_add, zpow_one]
    change ((T_unit k) ^ (m : Int)).1 * (T_unit k).1 = LaurentPolynomial.T ((m : Int) + 1)
    rw [ih]
    change LaurentPolynomial.T (m : Int) * LaurentPolynomial.T 1 =
      LaurentPolynomial.T ((m : Int) + 1)
    rw [← LaurentPolynomial.T_add]
  | pred m ih =>
    rw [zpow_sub, zpow_one]
    change ((T_unit k) ^ (-(m : Int))).1 * (T_unit k)⁻¹.1 = LaurentPolynomial.T (-(m : Int) - 1)
    rw [ih]
    change LaurentPolynomial.T (-(m : Int)) * LaurentPolynomial.T (-1) =
      LaurentPolynomial.T (-(m : Int) - 1)
    rw [← LaurentPolynomial.T_add]
    congr 1

lemma algChar_classification (k : Type) [CommRing k] [IsDomain k]
    (ξ : ∀ (R : Type) [CommRing R] [Algebra k R], Rˣ →* Rˣ)
    (hξ : IsAlgChar k ξ) :
    ∃! n : Int, ∀ (R : Type) [CommRing R] [Algebra k R] (x : Rˣ),
      ξ R x = x ^ n := by
  let u : (LaurentPolynomial k)ˣ := ξ (LaurentPolynomial k) (T_unit k)
  rcases laurent_unit_eq_C_mul_T u with ⟨c, n, hu⟩
  have hmap_T : ∀ (R : Type) [CommRing R] [Algebra k R] (x : Rˣ),
      Units.map (evalUnit (k := k) x).toMonoidHom (T_unit k) = x := by
    intro R _ _ x
    apply Units.ext
    change evalUnit (k := k) x (LaurentPolynomial.T 1) = x.1
    rw [evalUnit_T, zpow_one]
  have hξ_eval : ∀ (R : Type) [CommRing R] [Algebra k R] (x : Rˣ),
      (ξ R x).1 = algebraMap k R c * (x ^ n : Rˣ).1 := by
    intro R _ _ x
    have hnat := hξ (LaurentPolynomial k) R (evalUnit (k := k) x) (T_unit k)
    rw [hmap_T R x] at hnat
    have hv := congrArg Units.val hnat
    change (ξ R x).1 = evalUnit (k := k) x u.1 at hv
    rw [hu, map_mul, evalUnit_C, evalUnit_T] at hv
    exact hv
  have hc1 : c = 1 := by
    have h1 := hξ_eval k 1
    rw [map_one] at h1
    simpa using h1.symm
  refine ⟨n, ?_, ?_⟩
  · intro R _ _ x
    apply Units.ext
    rw [hξ_eval R x, hc1, map_one, one_mul]
  · intro m hm
    have h1 := hm (LaurentPolynomial k) (T_unit k)
    have h2 : ξ (LaurentPolynomial k) (T_unit k) = (T_unit k) ^ n := by
      apply Units.ext
      rw [hξ_eval (LaurentPolynomial k) (T_unit k), hc1, map_one, one_mul]
    have hTm : (LaurentPolynomial.T m : LaurentPolynomial k) = LaurentPolynomial.T n := by
      rw [← T_unit_zpow k m, ← T_unit_zpow k n]
      exact congrArg Units.val (h1.symm.trans h2)
    by_contra hne
    have hcoeff := congrArg (fun f : LaurentPolynomial k => f.coeff m) hTm
    change (Finsupp.single m (1 : k)) m = (Finsupp.single n (1 : k)) m at hcoeff
    rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at hcoeff
    exact one_ne_zero hcoeff

private lemma two_zpow_eq_two (n : Int) (h : (2 : ℝ) ^ n = 2) : n = 1 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : n ≤ 0 := by omega
    have hpow : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (0 : Int) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle
    rw [zpow_zero] at hpow
    linarith
  · have hge : (2 : Int) ≤ n := by omega
    have hpow : (2 : ℝ) ^ (2 : Int) ≤ (2 : ℝ) ^ n :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hge
    have h4 : (2 : ℝ) ^ (2 : Int) = 4 := by norm_num
    rw [h4] at hpow
    linarith

lemma conj_not_algChar :
    ¬ ∃ (ξ : ∀ (R : Type) [CommRing R] [Algebra ℂ R], Rˣ →* Rˣ),
      IsAlgChar ℂ ξ ∧
      ξ ℂ = Units.map (starRingEnd ℂ).toMonoidHom := by
  rintro ⟨ξ, hξ, hconj⟩
  rcases algChar_classification ℂ ξ hξ with ⟨n, hn, _⟩
  have h2u : (2 : ℂ) ≠ 0 := by norm_num
  let u2 : ℂˣ := Units.mk0 (2 : ℂ) h2u
  have h2eq : (starRingEnd ℂ) (2 : ℂ) = (2 : ℂ) ^ n := by
    have h := congrArg (fun f : ℂˣ →* ℂˣ => (f u2).1) hconj
    rw [hn ℂ u2, Units.val_zpow_eq_zpow_val] at h
    exact h.symm
  have h2real : ((2 : ℝ) ^ n : ℂ) = (2 : ℂ) := by
    have hstar : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat (starRingEnd ℂ) 2
    rw [hstar] at h2eq
    simpa [Complex.ofReal_zpow] using h2eq.symm
  have h2r : (2 : ℝ) ^ n = 2 := by
    have h2c : (((2 : ℝ) ^ n : ℝ) : ℂ) = ((2 : ℝ) : ℂ) := by simpa using h2real
    exact Complex.ofReal_injective h2c
  have hn1 : n = 1 := two_zpow_eq_two n h2r
  let uI : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
  have hIeq : (starRingEnd ℂ) Complex.I = Complex.I ^ n := by
    have h := congrArg (fun f : ℂˣ →* ℂˣ => (f uI).1) hconj
    rw [hn ℂ uI, Units.val_zpow_eq_zpow_val] at h
    exact h.symm
  rw [hn1, zpow_one, Complex.conj_I] at hIeq
  have him := congrArg Complex.im hIeq
  simp at him
  norm_num at him

lemma abs_not_algChar :
    ¬ ∃ (ξ : ∀ (R : Type) [CommRing R] [Algebra ℂ R], Rˣ →* Rˣ),
      IsAlgChar ℂ ξ ∧
      ∀ x : ℝˣ, ξ ℂ (Units.map Complex.ofRealHom.toMonoidHom x) = absCharC x := by
  rintro ⟨ξ, hξ, habs⟩
  rcases algChar_classification ℂ ξ hξ with ⟨n, hn, _⟩
  have hreal : ∀ x : ℝˣ, |x.1| = x.1 ^ n := by
    intro x
    have h := habs x
    rw [hn ℂ (Units.map Complex.ofRealHom.toMonoidHom x)] at h
    have hv := congrArg Units.val h
    rw [Units.val_zpow_eq_zpow_val] at hv
    change ((x.1 : ℂ) ^ n) = ((|x.1| : ℝ) : ℂ) at hv
    have hv' : ((x.1 ^ n : ℝ) : ℂ) = ((|x.1| : ℝ) : ℂ) := by
      simpa [Complex.ofReal_zpow] using hv
    exact (Complex.ofReal_injective hv').symm
  let r2 : ℝˣ := Units.mk0 (2 : ℝ) (by norm_num)
  have h2 : (2 : ℝ) ^ n = 2 := by
    have h := hreal r2
    have habs2 : |(2 : ℝ)| = 2 := by norm_num
    exact h.symm.trans habs2
  have hn1 : n = 1 := two_zpow_eq_two n h2
  let rm1 : ℝˣ := Units.mk0 (-1 : ℝ) (by norm_num)
  have hm1 := hreal rm1
  rw [hn1, zpow_one] at hm1
  norm_num [rm1] at hm1

end OMA.S_mo_226810.Proof

theorem OMA.solution : type_of% @OMA.S_mo_226810.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k A _ _ _ ξ
    exact OMA.S_mo_226810.Proof.yoneda_spec_map k A ξ
  · intro k _ n
    exact OMA.S_mo_226810.Proof.powChar_isAlgChar k n
  · intro k _ _ ξ hξ
    exact OMA.S_mo_226810.Proof.algChar_classification k ξ hξ
  · exact OMA.S_mo_226810.Proof.conj_not_algChar
  · exact OMA.S_mo_226810.Proof.abs_not_algChar
