import OMAStatements.S_mo_476866

open OMA.S_mo_476866

private theorem freeAlgebra_quotient_comm
    (R : Type) [CommRing R] (ι : Type) (I : TwoSidedIdeal (FreeAlgebra R ι))
    (hcomm : ∀ a b : ι,
      FreeAlgebra.ι R a * FreeAlgebra.ι R b - FreeAlgebra.ι R b * FreeAlgebra.ι R a ∈ I)
    (x y : (TwoSidedIdeal.orderIsoRingCon I).Quotient) : x * y = y * x := by
  let c := TwoSidedIdeal.orderIsoRingCon I
  have hrel : ∀ u v : FreeAlgebra R ι, u - v ∈ I → c.mk' u = c.mk' v := by
    intro u v huv
    apply (RingCon.eq c).mpr
    have h0 : c (u - v) 0 := (TwoSidedIdeal.mem_iff I (u - v)).mp huv
    have h1 := c.add h0 (c.refl v)
    rwa [sub_add_cancel, zero_add] at h1
  have hι : ∀ (a : ι) (v : FreeAlgebra R ι),
      c.mk' (FreeAlgebra.ι R a) * c.mk' v = c.mk' v * c.mk' (FreeAlgebra.ι R a) := by
    intro a v
    induction v using FreeAlgebra.induction with
    | grade0 r =>
      rw [← map_mul, ← map_mul, Algebra.commutes]
    | grade1 b =>
      rw [← map_mul, ← map_mul]
      exact hrel _ _ (hcomm a b)
    | add v₁ v₂ ih₁ ih₂ =>
      simp only [map_add, mul_add, add_mul, ih₁, ih₂]
    | mul v₁ v₂ ih₁ ih₂ =>
      simp only [map_mul]
      calc c.mk' (FreeAlgebra.ι R a) * (c.mk' v₁ * c.mk' v₂)
          = (c.mk' (FreeAlgebra.ι R a) * c.mk' v₁) * c.mk' v₂ := (mul_assoc _ _ _).symm
        _ = (c.mk' v₁ * c.mk' (FreeAlgebra.ι R a)) * c.mk' v₂ := by rw [ih₁]
        _ = c.mk' v₁ * (c.mk' (FreeAlgebra.ι R a) * c.mk' v₂) := mul_assoc _ _ _
        _ = c.mk' v₁ * (c.mk' v₂ * c.mk' (FreeAlgebra.ι R a)) := by rw [ih₂]
        _ = c.mk' v₁ * c.mk' v₂ * c.mk' (FreeAlgebra.ι R a) := (mul_assoc _ _ _).symm
  have hall : ∀ u v : FreeAlgebra R ι, c.mk' u * c.mk' v = c.mk' v * c.mk' u := by
    intro u v
    induction u using FreeAlgebra.induction with
    | grade0 r =>
      rw [← map_mul, ← map_mul, Algebra.commutes]
    | grade1 a =>
      exact hι a v
    | add u₁ u₂ ih₁ ih₂ =>
      simp only [map_add, add_mul, mul_add, ih₁, ih₂]
    | mul u₁ u₂ ih₁ ih₂ =>
      simp only [map_mul]
      calc c.mk' u₁ * c.mk' u₂ * c.mk' v
          = c.mk' u₁ * (c.mk' u₂ * c.mk' v) := mul_assoc _ _ _
        _ = c.mk' u₁ * (c.mk' v * c.mk' u₂) := by rw [ih₂]
        _ = (c.mk' u₁ * c.mk' v) * c.mk' u₂ := (mul_assoc _ _ _).symm
        _ = (c.mk' v * c.mk' u₁) * c.mk' u₂ := by rw [ih₁]
        _ = c.mk' v * (c.mk' u₁ * c.mk' u₂) := mul_assoc _ _ _
  obtain ⟨u, rfl⟩ := c.mk'_surjective x
  obtain ⟨v, rfl⟩ := c.mk'_surjective y
  exact hall u v

private theorem symmetricSubalgebra_props
    (R : Type) [CommRing R] [IsNoetherianRing R] (n : ℕ) :
    IsNoetherianRing (MvPolynomial.symmetricSubalgebra (Fin n) R) ∧
    Algebra.FinitePresentation R (MvPolynomial.symmetricSubalgebra (Fin n) R) ∧
    ringKrullDim (MvPolynomial.symmetricSubalgebra (Fin n) R) = ringKrullDim R + n := by
  let e : MvPolynomial (Fin n) R ≃ₐ[R] MvPolynomial.symmetricSubalgebra (Fin n) R :=
    MvPolynomial.esymmAlgEquiv (Fin n) R (Fintype.card_fin n)
  refine ⟨?_, ?_, ?_⟩
  · exact isNoetherianRing_of_ringEquiv (MvPolynomial (Fin n) R) e.toRingEquiv
  · exact Algebra.FinitePresentation.equiv e
  · rw [← ringKrullDim_eq_of_ringEquiv e.toRingEquiv,
        MvPolynomial.ringKrullDim_of_isNoetherianRing, Nat.card_eq_fintype_card, Fintype.card_fin]

private theorem ringKrullDim_localization_away_le
    {A : Type} [CommRing A] (f : A) :
    ringKrullDim (Localization.Away f) ≤ ringKrullDim A := by
  let iso := IsLocalization.orderIsoOfPrime (Submonoid.powers f) (Localization.Away f)
  let emb : PrimeSpectrum (Localization.Away f) → PrimeSpectrum A := fun p =>
    ⟨(iso ⟨p.asIdeal, p.isPrime⟩).1, (iso ⟨p.asIdeal, p.isPrime⟩).2.1⟩
  have hemb : StrictMono emb := by
    intro p q hpq
    change (iso ⟨p.asIdeal, p.isPrime⟩).1 < (iso ⟨q.asIdeal, q.isPrime⟩).1
    have hlt : (⟨p.asIdeal, p.isPrime⟩ : {I : Ideal (Localization.Away f) // I.IsPrime}) <
        ⟨q.asIdeal, q.isPrime⟩ := hpq
    exact iso.strictMono hlt
  exact Order.krullDim_le_of_strictMono emb hemb

private theorem glCharRing_props
    (R : Type) [CommRing R] [IsNoetherianRing R] (n : ℕ) :
    IsNoetherianRing (glCharRing R n) ∧
    Algebra.FinitePresentation R (glCharRing R n) ∧
    ringKrullDim (glCharRing R n) ≤ ringKrullDim R + (n + 1 : ℕ) := by
  obtain ⟨hnoeth, hfp, hdim⟩ := symmetricSubalgebra_props R (n + 1)
  have : IsNoetherianRing (MvPolynomial.symmetricSubalgebra (Fin (n + 1)) R) := hnoeth
  have : Algebra.FinitePresentation R (MvPolynomial.symmetricSubalgebra (Fin (n + 1)) R) := hfp
  have : Algebra.FinitePresentation (MvPolynomial.symmetricSubalgebra (Fin (n + 1)) R)
      (glCharRing R n) := IsLocalization.Away.finitePresentation (detChar R n)
  refine ⟨?_, ?_, ?_⟩
  · exact IsLocalization.isNoetherianRing (Submonoid.powers (detChar R n)) (glCharRing R n) hnoeth
  · exact Algebra.FinitePresentation.trans R (MvPolynomial.symmetricSubalgebra (Fin (n + 1)) R)
      (glCharRing R n)
  · calc ringKrullDim (glCharRing R n)
        ≤ ringKrullDim (MvPolynomial.symmetricSubalgebra (Fin (n + 1)) R) :=
          ringKrullDim_localization_away_le (detChar R n)
      _ = ringKrullDim R + (n + 1 : ℕ) := hdim

private theorem glCharRing_krullDim_field
    (k : Type) [Field k] (n : ℕ) :
    ringKrullDim (glCharRing k n) = (n + 1 : ℕ) := by
  have hle : ringKrullDim (glCharRing k n) ≤ (n + 1 : ℕ) := by
    have h := (glCharRing_props k n).2.2
    have hk : ringKrullDim k = 0 := Order.krullDim_eq_zero_of_unique
    simpa only [hk, zero_add] using h
  refine le_antisymm hle ?_
  let e : MvPolynomial (Fin (n + 1)) k ≃ₐ[k] MvPolynomial.symmetricSubalgebra (Fin (n + 1)) k :=
    MvPolynomial.esymmAlgEquiv (Fin (n + 1)) k (Fintype.card_fin (n + 1))
  have he_last : e (MvPolynomial.X (Fin.last n)) = detChar k n := by
    apply Subtype.ext
    change MvPolynomial.esymmAlgHom (Fin (n + 1)) k (n + 1) (MvPolynomial.X (Fin.last n)) =
      MvPolynomial.esymm (Fin (n + 1)) k (n + 1)
    simp [MvPolynomial.esymmAlgHom]
  let ev (j : Fin (n + 2)) : MvPolynomial (Fin (n + 1)) k →+* MvPolynomial (Fin (n + 1)) k :=
    MvPolynomial.eval₂Hom MvPolynomial.C (fun i : Fin (n + 1) =>
      if i.1 < j.1 then 1 else MvPolynomial.X i)
  have hev_comp : ∀ (j₁ j₂ : Fin (n + 2)), j₁ ≤ j₂ →
      ∀ f : MvPolynomial (Fin (n + 1)) k, ev j₂ (ev j₁ f) = ev j₂ f := by
    intro j₁ j₂ hj f
    have hring : (ev j₂).comp (ev j₁) = ev j₂ := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [ev]
      · intro i
        simp only [RingHom.comp_apply, ev, MvPolynomial.eval₂Hom_X']
        by_cases h1 : i.1 < j₁.1
        · have h2 : i.1 < j₂.1 := lt_of_lt_of_le h1 hj
          simp [h1, h2]
        · simp [h1]
    exact DFunLike.congr_fun hring f
  let iso := IsLocalization.orderIsoOfPrime (Submonoid.powers (detChar k n)) (glCharRing k n)
  let primePoly (j : Fin (n + 2)) :
      { p : Ideal (MvPolynomial.symmetricSubalgebra (Fin (n + 1)) k) //
        p.IsPrime ∧
        Disjoint (Submonoid.powers (detChar k n) :
          Set (MvPolynomial.symmetricSubalgebra (Fin (n + 1)) k))
          (p : Set (MvPolynomial.symmetricSubalgebra (Fin (n + 1)) k)) } := by
    refine ⟨Ideal.comap e.symm.toRingHom (RingHom.ker (ev j)), ?_, ?_⟩
    · have : (RingHom.ker (ev j)).IsPrime := RingHom.ker_isPrime (ev j)
      exact Ideal.comap_isPrime e.symm.toRingHom (RingHom.ker (ev j))
    · rw [Set.disjoint_left]
      intro x hx1 hx2
      rcases hx1 with ⟨m, rfl⟩
      have hm : (ev j) (e.symm ((detChar k n) ^ m)) = 0 := hx2
      rw [map_pow, ← he_last, AlgEquiv.symm_apply_apply, map_pow] at hm
      have hval := congrArg (MvPolynomial.eval (fun _ : Fin (n + 1) => (1 : k))) hm
      have hxval : MvPolynomial.eval (fun _ : Fin (n + 1) => (1 : k))
          (ev j (MvPolynomial.X (Fin.last n))) = 1 := by
        simp only [ev, MvPolynomial.eval₂Hom_X']
        split_ifs <;> simp
      rw [map_pow, hxval, one_pow, map_zero] at hval
      exact one_ne_zero hval
  let series : LTSeries (PrimeSpectrum (glCharRing k n)) :=
    { length := n + 1
      toFun := fun j => ⟨(iso.symm (primePoly j)).1, (iso.symm (primePoly j)).2⟩
      step := fun j => by
        have hlt : primePoly j.castSucc < primePoly j.succ := by
          change Ideal.comap e.symm.toRingHom (RingHom.ker (ev j.castSucc)) <
            Ideal.comap e.symm.toRingHom (RingHom.ker (ev j.succ))
          refine lt_of_le_of_ne ?_ ?_
          · intro x hx
            change ev j.succ (e.symm x) = 0
            rw [← hev_comp j.castSucc j.succ (Fin.le_of_lt Fin.castSucc_lt_succ) (e.symm x)]
            have hx' : ev j.castSucc (e.symm x) = 0 := hx
            rw [hx', map_zero]
          · intro heq
            let w : MvPolynomial (Fin (n + 1)) k := MvPolynomial.X j - 1
            have hw_succ : e w ∈ Ideal.comap e.symm.toRingHom (RingHom.ker (ev j.succ)) := by
              change ev j.succ (e.symm (e w)) = 0
              rw [AlgEquiv.symm_apply_apply]
              simp [w, ev]
            have hw_cast : e w ∈ Ideal.comap e.symm.toRingHom (RingHom.ker (ev j.castSucc)) := by
              rwa [heq]
            have hw0 : ev j.castSucc w = 0 := by
              change ev j.castSucc (e.symm (e w)) = 0 at hw_cast
              rwa [AlgEquiv.symm_apply_apply] at hw_cast
            have hnotlt : ¬ j.1 < j.castSucc.1 := lt_irrefl j.1
            have hw0' : MvPolynomial.X j - (1 : MvPolynomial (Fin (n + 1)) k) = 0 := by
              simpa [w, ev, hnotlt] using hw0
            have h0 := congrArg (MvPolynomial.eval (fun _ : Fin (n + 1) => (0 : k))) hw0'
            simp at h0
        exact iso.symm.strictMono hlt }
  have hge : (series.length : WithBot ℕ∞) ≤ ringKrullDim (glCharRing k n) :=
    le_iSup (fun s : LTSeries (PrimeSpectrum (glCharRing k n)) => (s.length : WithBot ℕ∞)) series
  simpa only [series] using hge

theorem OMA.solution : type_of% @OMA.S_mo_476866.main :=
  ⟨freeAlgebra_quotient_comm, symmetricSubalgebra_props,
   glCharRing_props, glCharRing_krullDim_field⟩
