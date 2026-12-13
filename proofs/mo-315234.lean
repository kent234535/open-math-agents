import OMAStatements.S_mo_315234

namespace OMA.S_mo_315234

private theorem part1_functoriality
    (S : Type) [CommRing S] (A : ℕ → S → Prop)
    (φ ψ : S ≃+* S) (hφ : IsGradedAut A φ) (hψ : IsGradedAut A ψ) :
    (∀ P : ProjPt A, projMap A (RingEquiv.refl S) (fun _ _ => Iff.rfl) P = P) ∧
    (∀ P : ProjPt A,
      projMap A (ψ.trans φ) (fun d s => (hψ d s).trans (hφ d (ψ s))) P =
        projMap A ψ hψ (projMap A φ hφ P)) ∧
    (∀ P : ProjPt A,
      projMap A φ.symm (fun d s => by
        constructor
        · intro h; exact (hφ d (φ.symm s)).mpr (by rw [φ.apply_symm_apply]; exact h)
        · intro h; have h' := (hφ d (φ.symm s)).mp h; rw [φ.apply_symm_apply] at h'; exact h')
        (projMap A φ hφ P) = P) := by
  refine ⟨?_, ?_, ?_⟩
  · intro P
    exact Subtype.ext rfl
  · intro P
    exact Subtype.ext rfl
  · intro P
    apply Subtype.ext
    funext s
    show P.1 (φ (φ.symm s)) = P.1 s
    rw [φ.apply_symm_apply]

private theorem part2_frac_equiv
    (S : Type) [CommRing S] (A : ℕ → S → Prop)
    (φ : S ≃+* S) (hφ : IsGradedAut A φ)
    (d k : ℕ) (f : S) (x y : HomogFrac A d k) :
    FracEq f x y ↔ FracEq (φ f) (mapFrac φ hφ x) (mapFrac φ hφ y) := by
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r, ?_⟩
    have h := congrArg φ hr
    simp only [map_mul, map_pow, map_sub, map_zero] at h
    exact h
  · rintro ⟨r, hr⟩
    refine ⟨r, ?_⟩
    have h := congrArg φ.symm hr
    simp only [map_mul, map_pow, map_sub, map_zero, mapFrac, φ.symm_apply_apply] at h
    exact h

private theorem part3_pullback_huybrechts
    (S : Type) [CommRing S] (A : ℕ → S → Prop)
    (φ : S ≃+* S) (hφ : IsGradedAut A φ) (k : ℕ) :
    (∀ a : { x : S // A k x },
      pullbackSec A φ hφ k (canonSec A k a) =
        canonSec A k ⟨φ a.1, (hφ k a.1).mp a.2⟩) ∧
    (∀ s : GlobalSec A k,
      pullbackSec A φ.symm (fun d u => by
        constructor
        · intro h; exact (hφ d (φ.symm u)).mpr (by rw [φ.apply_symm_apply]; exact h)
        · intro h; have h' := (hφ d (φ.symm u)).mp h; rw [φ.apply_symm_apply] at h'; exact h')
        k (pullbackSec A φ hφ k s) = s) ∧
    (∀ (ψ : S ≃+* S) (hψ : IsGradedAut A ψ),
      (∀ a b : { x : S // A k x }, GlobalSecEq A k (canonSec A k a) (canonSec A k b) → a = b) →
      (∀ s : GlobalSec A k, GlobalSecEq A k (pullbackSec A φ hφ k s) (pullbackSec A ψ hψ k s)) →
      ∀ a : S, A k a → φ a = ψ a) := by
  have hInter : ∀ a : { x : S // A k x },
      pullbackSec A φ hφ k (canonSec A k a) =
        canonSec A k ⟨φ a.1, (hφ k a.1).mp a.2⟩ := by
    intro a
    apply Subtype.ext
    funext d f hd hf
    exact Subtype.ext rfl
  refine ⟨hInter, ?_, ?_⟩
  · intro s
    apply Subtype.ext
    funext d f hd hf
    apply Subtype.ext
    simp only [pullbackSec, mapFrac, RingEquiv.symm_symm, φ.symm_apply_apply]
    have hdep : ∀ (g : S) (hg : A d g), g = f →
        (s.1 d g hd hg).1 = (s.1 d f hd hf).1 := by
      rintro _ hg rfl
      rfl
    exact hdep (φ.symm (φ f)) _ (φ.symm_apply_apply f)
  · intro ψ hψ hSat hEq a ha
    have h1 := hEq (canonSec A k ⟨a, ha⟩)
    have hInterψ : pullbackSec A ψ hψ k (canonSec A k ⟨a, ha⟩) =
        canonSec A k ⟨ψ a, (hψ k a).mp ha⟩ := by
      apply Subtype.ext
      funext d f hd hf
      exact Subtype.ext rfl
    rw [hInter ⟨a, ha⟩, hInterψ] at h1
    exact congrArg Subtype.val (hSat ⟨φ a, (hφ k a).mp ha⟩ ⟨ψ a, (hψ k a).mp ha⟩ h1)

private theorem part4_scaling_kernel
    (S : Type) [CommRing S] (A : ℕ → S → Prop)
    (u : Sˣ) (σ : S ≃+* S) (hσ : IsGradedAut A σ)
    (hscale : ∀ (d : ℕ) (a : S), A d a → σ a = (u : S) ^ d * a) :
    (∀ P : ProjPt A, projMap A σ hσ P = P) ∧
    (∀ (d m : ℕ) (f a : S), A d f → A (m * d) a → f ^ m * σ a = (σ f) ^ m * a) := by
  constructor
  · intro P
    have hhom_mem : ∀ (d : ℕ) (a : S), A d a → (P.1 (σ a) ↔ P.1 a) := by
      intro d a ha
      rw [hscale d a ha]
      constructor
      · intro h
        have h' := P.2.2.2.1 (((u⁻¹ : Sˣ) : S) ^ d) ((u : S) ^ d * a) h
        have hunit : (((u⁻¹ : Sˣ) : S) ^ d) * ((u : S) ^ d) = 1 := by
          rw [← mul_pow, Units.inv_mul, one_pow]
        rw [← mul_assoc, hunit, one_mul] at h'
        exact h'
      · intro h
        exact P.2.2.2.1 ((u : S) ^ d) a h
    apply Subtype.ext
    funext s
    apply propext
    have h1 := (projMap A σ hσ P).2.2.2.2.2.2.1 s
    have h2 := P.2.2.2.2.2.2.1 s
    rw [h1, h2]
    constructor
    · rintro ⟨l, hsum, hm⟩
      exact ⟨l, hsum, fun x hx => (hhom_mem x.1 x.2.1 x.2.2).mp (hm x hx)⟩
    · rintro ⟨l, hsum, hm⟩
      exact ⟨l, hsum, fun x hx => (hhom_mem x.1 x.2.1 x.2.2).mpr (hm x hx)⟩
  · intro d m f a hf ha
    rw [hscale (m * d) a ha, hscale d f hf, mul_pow, ← pow_mul, mul_comm d m, mul_left_comm,
      mul_assoc]

private theorem part5_poly_witness :
    IsNatGrading polyGrading ∧
    Nonempty (ProjPt polyGrading) ∧
    ∃ (σ : Polynomial ℤ ≃+* Polynomial ℤ) (hσ : IsGradedAut polyGrading σ),
      σ ≠ RingEquiv.refl (Polynomial ℤ) ∧
      (∀ P : ProjPt polyGrading, projMap polyGrading σ hσ P = P) ∧
      (∀ (d m : ℕ) (f a : Polynomial ℤ),
        polyGrading d f → polyGrading (m * d) a → f ^ m * σ a = (σ f) ^ m * a) := by
  have hGrad : IsNatGrading polyGrading := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro d
      exact ⟨0, (Polynomial.monomial_zero_right d).symm⟩
    · rintro d _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
      exact ⟨c₁ + c₂, (map_add (Polynomial.monomial d) c₁ c₂).symm⟩
    · rintro d _ ⟨c, rfl⟩
      refine ⟨-c, ?_⟩
      simp [Polynomial.monomial_neg]
    · exact ⟨1, by simp⟩
    · rintro d₁ d₂ _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
      exact ⟨c₁ * c₂, Polynomial.monomial_mul_monomial d₁ d₂ c₁ c₂⟩
  have hNonempty : Nonempty (ProjPt polyGrading) := by
    refine ⟨⟨fun p => p = 0, ?_⟩⟩
    refine ⟨rfl, fun _ _ ha hb => by rw [ha, hb, add_zero],
      fun r _ ha => by rw [ha, mul_zero], one_ne_zero,
      fun _ _ hab => mul_eq_zero.mp hab, ?_, ?_⟩
    · intro s
      constructor
      · intro hs
        exact ⟨[], by simpa using hs, fun _ h => nomatch h⟩
      · rintro ⟨l, rfl, hm⟩
        induction l with
        | nil => rfl
        | cons hd tl ih =>
          simp only [List.map_cons, List.sum_cons]
          rw [hm hd (List.mem_cons_self ..),
            ih (fun x hx => hm x (List.mem_cons_of_mem _ hx)), add_zero]
    · refine ⟨1, Polynomial.X, le_refl 1, ⟨1, by simp [Polynomial.monomial_one_right_eq_X_pow]⟩,
        Polynomial.X_ne_zero⟩
  let σHom : Polynomial ℤ →+* Polynomial ℤ :=
    Polynomial.eval₂RingHom Polynomial.C (-Polynomial.X)
  have hσ_monomial : ∀ (d : ℕ) (c : ℤ),
      σHom (Polynomial.monomial d c) = (-1 : Polynomial ℤ) ^ d * Polynomial.monomial d c := by
    intro d c
    change Polynomial.eval₂ Polynomial.C (-Polynomial.X) (Polynomial.monomial d c) = _
    rw [Polynomial.eval₂_monomial]
    have hpow : (-Polynomial.X : Polynomial ℤ) ^ d = (-1 : Polynomial ℤ) ^ d * Polynomial.X ^ d := by
      rw [neg_eq_neg_one_mul, mul_pow]
    rw [hpow, ← Polynomial.C_mul_X_pow_eq_monomial, mul_left_comm]
  have hσ_inv : ∀ p : Polynomial ℤ, σHom (σHom p) = p := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq => simp [ihp, ihq]
    | monomial d c =>
      rw [hσ_monomial, map_mul, map_pow, map_neg, map_one, hσ_monomial,
        ← mul_assoc, ← mul_pow]
      have hsq : (-1 : Polynomial ℤ) * (-1) = 1 := by simp
      rw [hsq, one_pow, one_mul]
  let σ : Polynomial ℤ ≃+* Polynomial ℤ :=
    { toFun := σHom
      invFun := σHom
      left_inv := hσ_inv
      right_inv := hσ_inv
      map_mul' := σHom.map_mul
      map_add' := σHom.map_add }
  have hscale : ∀ (d : ℕ) (a : Polynomial ℤ),
      polyGrading d a → σ a = (((-1 : (Polynomial ℤ)ˣ) : Polynomial ℤ) ^ d) * a := by
    rintro d _ ⟨c, rfl⟩
    change σHom (Polynomial.monomial d c) = _
    simpa using hσ_monomial d c
  have hσ : IsGradedAut polyGrading σ := by
    intro d s
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨(-1 : ℤ) ^ d * c, ?_⟩
      change σHom (Polynomial.monomial d c) = _
      rw [hσ_monomial]
      have hneg1 : (-1 : Polynomial ℤ) = Polynomial.C (-1 : ℤ) := by simp
      rw [hneg1, ← map_pow, ← Polynomial.C_mul_X_pow_eq_monomial,
        ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, mul_assoc]
    · intro hs
      rcases hs with ⟨c, hc⟩
      have hback : s = σ (σ s) := (hσ_inv s).symm
      rw [hback, hc]
      refine ⟨(-1 : ℤ) ^ d * c, ?_⟩
      change σHom (Polynomial.monomial d c) = _
      rw [hσ_monomial]
      have hneg1 : (-1 : Polynomial ℤ) = Polynomial.C (-1 : ℤ) := by simp
      rw [hneg1, ← map_pow, ← Polynomial.C_mul_X_pow_eq_monomial,
        ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, mul_assoc]
  have hne : σ ≠ RingEquiv.refl (Polynomial ℤ) := by
    intro heq
    have hX := congrArg (fun e : Polynomial ℤ ≃+* Polynomial ℤ => (e Polynomial.X).coeff 1) heq
    have hL : (σ Polynomial.X).coeff 1 = -1 := by
      have h1 : σ Polynomial.X = -Polynomial.X := by
        change Polynomial.eval₂ Polynomial.C (-Polynomial.X) Polynomial.X = -Polynomial.X
        simp
      rw [h1]
      simp
    have hR : ((RingEquiv.refl (Polynomial ℤ)) Polynomial.X).coeff 1 = 1 := by
      simp
    rw [hL, hR] at hX
    exact absurd hX (by decide)
  have hker := part4_scaling_kernel (Polynomial ℤ) polyGrading (-1) σ hσ hscale
  exact ⟨hGrad, hNonempty, σ, hσ, hne, hker.1, hker.2⟩

end OMA.S_mo_315234

theorem OMA.solution : type_of% @OMA.S_mo_315234.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.S_mo_315234.part1_functoriality
  · exact OMA.S_mo_315234.part2_frac_equiv
  · exact OMA.S_mo_315234.part3_pullback_huybrechts
  · exact OMA.S_mo_315234.part4_scaling_kernel
  · exact OMA.S_mo_315234.part5_poly_witness
