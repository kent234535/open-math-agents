import OMAStatements.S_mo_510181
import Mathlib.LinearAlgebra.Basis.VectorSpace

open scoped TensorProduct
open OMA.S_mo_510181

namespace OMA.P_mo_510181

noncomputable section

private lemma cyclePullback_apply {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (q : ℕ)
    (hdim : PreservesPrimeKrullDim f) (hfin : HasFiniteSpecFibers f)
    (α : CycleGroup R q) (p : DimPrime S q) :
    cyclePullback f q hdim hfin α p = α (comapDimPrime f q hdim p) := by
  unfold cyclePullback
  simp [Finsupp.onFinset_apply]

private lemma nontrivial_tensorProduct_of_field {K : Type*} [Field K]
    {L₁ L₂ : Type*} [Field L₁] [Field L₂] [Algebra K L₁] [Algebra K L₂] :
    Nontrivial (L₁ ⊗[K] L₂) := by
  have hker₁ : LinearMap.ker (Algebra.linearMap K L₁) = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    exact (algebraMap K L₁).injective
  have hker₂ : LinearMap.ker (Algebra.linearMap K L₂) = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    exact (algebraMap K L₂).injective
  obtain ⟨g₁, hg₁⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap K L₁) hker₁
  obtain ⟨g₂, hg₂⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap K L₂) hker₂
  have hg₁_one : g₁ 1 = 1 := by
    have h := LinearMap.congr_fun hg₁ 1
    simpa [Algebra.linearMap_apply] using h
  have hg₂_one : g₂ 1 = 1 := by
    have h := LinearMap.congr_fun hg₂ 1
    simpa [Algebra.linearMap_apply] using h
  let bil : L₁ →ₗ[K] L₂ →ₗ[K] K := (LinearMap.mul K K).compl₁₂ g₁ g₂
  let φ : L₁ ⊗[K] L₂ →ₗ[K] K := TensorProduct.lift bil
  refine ⟨⟨(1 : L₁) ⊗ₜ[K] (1 : L₂), 0, ?_⟩⟩
  intro h0
  have h1 : φ ((1 : L₁) ⊗ₜ[K] (1 : L₂)) = φ 0 := congrArg φ h0
  simp only [φ, bil, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
    hg₁_one, hg₂_one, mul_one, map_zero] at h1
  exact one_ne_zero h1

private def tensorLift {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] (f g : B →ₐ[A] C) : B ⊗[A] B →ₐ[A] C :=
  Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)

private lemma tensorLift_tmul {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] (f g : B →ₐ[A] C) (b₁ b₂ : B) :
    tensorLift f g (b₁ ⊗ₜ[A] b₂) = f b₁ * g b₂ :=
  Algebra.TensorProduct.lift_tmul f g (fun _ _ => Commute.all _ _) b₁ b₂

private lemma exists_prime_tensorProduct {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (q₁ q₂ : PrimeSpectrum B)
    (hq : PrimeSpectrum.comap (algebraMap A B) q₁ = PrimeSpectrum.comap (algebraMap A B) q₂) :
    ∃ r : PrimeSpectrum (B ⊗[A] B),
      PrimeSpectrum.comap (proj₁ A B) r = q₁ ∧
      PrimeSpectrum.comap (proj₂ A B) r = q₂ := by
  let p : PrimeSpectrum A := PrimeSpectrum.comap (algebraMap A B) q₁
  have hp₂ : p.asIdeal = Ideal.comap (algebraMap A B) q₂.asIdeal :=
    congrArg PrimeSpectrum.asIdeal hq
  have : p.asIdeal.IsPrime := p.isPrime
  have : q₁.asIdeal.IsPrime := q₁.isPrime
  have : q₂.asIdeal.IsPrime := q₂.isPrime
  let ι₁ : (A ⧸ p.asIdeal) →+* (B ⧸ q₁.asIdeal) :=
    Ideal.Quotient.lift p.asIdeal ((Ideal.Quotient.mk q₁.asIdeal).comp (algebraMap A B))
      (fun a ha => by
        rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
        exact ha)
  let ι₂ : (A ⧸ p.asIdeal) →+* (B ⧸ q₂.asIdeal) :=
    Ideal.Quotient.lift p.asIdeal ((Ideal.Quotient.mk q₂.asIdeal).comp (algebraMap A B))
      (fun a ha => by
        rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
        have ha' : a ∈ Ideal.comap (algebraMap A B) q₂.asIdeal := hp₂ ▸ ha
        exact ha')
  have hι₁_inj : Function.Injective ι₁ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.eq_zero_iff_mem]
    have ha : Ideal.Quotient.mk q₁.asIdeal (algebraMap A B a) = 0 := by
      simpa [ι₁] using hx
    change algebraMap A B a ∈ q₁.asIdeal
    exact Ideal.Quotient.eq_zero_iff_mem.mp ha
  have hι₂_inj : Function.Injective ι₂ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.eq_zero_iff_mem]
    have ha : Ideal.Quotient.mk q₂.asIdeal (algebraMap A B a) = 0 := by
      simpa [ι₂] using hx
    have ha' : algebraMap A B a ∈ q₂.asIdeal := Ideal.Quotient.eq_zero_iff_mem.mp ha
    exact hp₂.symm ▸ (ha' : a ∈ Ideal.comap (algebraMap A B) q₂.asIdeal)
  let Kp := FractionRing (A ⧸ p.asIdeal)
  let K₁ := FractionRing (B ⧸ q₁.asIdeal)
  let K₂ := FractionRing (B ⧸ q₂.asIdeal)
  let f₁ : Kp →+* K₁ :=
    IsFractionRing.lift (g := (algebraMap (B ⧸ q₁.asIdeal) K₁).comp ι₁)
      ((IsFractionRing.injective (B ⧸ q₁.asIdeal) K₁).comp hι₁_inj)
  let f₂ : Kp →+* K₂ :=
    IsFractionRing.lift (g := (algebraMap (B ⧸ q₂.asIdeal) K₂).comp ι₂)
      ((IsFractionRing.injective (B ⧸ q₂.asIdeal) K₂).comp hι₂_inj)
  let : Algebra Kp K₁ := f₁.toAlgebra
  let : Algebra Kp K₂ := f₂.toAlgebra
  have : Nontrivial (K₁ ⊗[Kp] K₂) := nontrivial_tensorProduct_of_field
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (K₁ ⊗[Kp] K₂)
  have : m.IsPrime := hm.isPrime
  let aToKp : A →+* Kp :=
    (algebraMap (A ⧸ p.asIdeal) Kp).comp (Ideal.Quotient.mk p.asIdeal)
  let : Algebra A (K₁ ⊗[Kp] K₂) :=
    ((algebraMap Kp (K₁ ⊗[Kp] K₂)).comp aToKp).toAlgebra
  let bToK₁ : B →+* K₁ :=
    (algebraMap (B ⧸ q₁.asIdeal) K₁).comp (Ideal.Quotient.mk q₁.asIdeal)
  let bToK₂ : B →+* K₂ :=
    (algebraMap (B ⧸ q₂.asIdeal) K₂).comp (Ideal.Quotient.mk q₂.asIdeal)
  let ψ₁ : B →ₐ[A] K₁ ⊗[Kp] K₂ :=
    { toRingHom :=
        (Algebra.TensorProduct.includeLeft (R := Kp) (S := Kp) (A := K₁) (B := K₂)).toRingHom.comp
          bToK₁
      commutes' := fun a => by
        change (bToK₁ (algebraMap A B a)) ⊗ₜ[Kp] (1 : K₂) =
          (algebraMap Kp (K₁ ⊗[Kp] K₂)) (aToKp a)
        have hf₁ : f₁ (aToKp a) = bToK₁ (algebraMap A B a) := by
          simp [f₁, aToKp, bToK₁, ι₁]
        rw [← hf₁]
        rw [show f₁ (aToKp a) = aToKp a • (1 : K₁) by rw [Algebra.smul_def, mul_one]; rfl,
          Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul']
        rfl }
  let ψ₂ : B →ₐ[A] K₁ ⊗[Kp] K₂ :=
    { toRingHom :=
        (Algebra.TensorProduct.includeRight (R := Kp) (A := K₁) (B := K₂)).toRingHom.comp bToK₂
      commutes' := fun a => by
        change (1 : K₁) ⊗ₜ[Kp] (bToK₂ (algebraMap A B a)) =
          (algebraMap Kp (K₁ ⊗[Kp] K₂)) (aToKp a)
        have hf₂ : f₂ (aToKp a) = bToK₂ (algebraMap A B a) := by
          simp [f₂, aToKp, bToK₂, ι₂]
        rw [← hf₂]
        rw [show f₂ (aToKp a) = aToKp a • (1 : K₂) by rw [Algebra.smul_def, mul_one]; rfl,
          Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul]
        rfl }
  let ψAlg : B ⊗[A] B →ₐ[A] K₁ ⊗[Kp] K₂ := tensorLift ψ₁ ψ₂
  let ψ : B ⊗[A] B →+* K₁ ⊗[Kp] K₂ := ψAlg.toRingHom
  let r : PrimeSpectrum (B ⊗[A] B) := PrimeSpectrum.comap ψ ⟨m, hm.isPrime⟩
  refine ⟨r, ?_, ?_⟩
  · ext b
    change ψ (proj₁ A B b) ∈ m ↔ b ∈ q₁.asIdeal
    have hψ₁ : ψ (proj₁ A B b) = (bToK₁ b) ⊗ₜ[Kp] (1 : K₂) := by
      change ψAlg (b ⊗ₜ[A] (1 : B)) = _
      rw [tensorLift_tmul, map_one, mul_one]
      rfl
    rw [hψ₁]
    let k₁ToQ : K₁ →+* (K₁ ⊗[Kp] K₂) ⧸ m :=
      (Ideal.Quotient.mk m).comp
        (Algebra.TensorProduct.includeLeft (R := Kp) (S := Kp) (A := K₁) (B := K₂)).toRingHom
    have hk₁_inj : Function.Injective k₁ToQ := k₁ToQ.injective
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change k₁ToQ (bToK₁ b) = 0 ↔ b ∈ q₁.asIdeal
    rw [map_eq_zero_iff k₁ToQ hk₁_inj]
    change algebraMap (B ⧸ q₁.asIdeal) K₁ (Ideal.Quotient.mk q₁.asIdeal b) = 0 ↔ b ∈ q₁.asIdeal
    rw [map_eq_zero_iff _ (IsFractionRing.injective (B ⧸ q₁.asIdeal) K₁),
      Ideal.Quotient.eq_zero_iff_mem]
  · ext b
    change ψ (proj₂ A B b) ∈ m ↔ b ∈ q₂.asIdeal
    have hψ₂ : ψ (proj₂ A B b) = (1 : K₁) ⊗ₜ[Kp] (bToK₂ b) := by
      change ψAlg ((1 : B) ⊗ₜ[A] b) = _
      rw [tensorLift_tmul, map_one, one_mul]
      rfl
    rw [hψ₂]
    let k₂ToQ : K₂ →+* (K₁ ⊗[Kp] K₂) ⧸ m :=
      (Ideal.Quotient.mk m).comp
        (Algebra.TensorProduct.includeRight (R := Kp) (A := K₁) (B := K₂)).toRingHom
    have hk₂_inj : Function.Injective k₂ToQ := k₂ToQ.injective
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change k₂ToQ (bToK₂ b) = 0 ↔ b ∈ q₂.asIdeal
    rw [map_eq_zero_iff k₂ToQ hk₂_inj]
    change algebraMap (B ⧸ q₂.asIdeal) K₂ (Ideal.Quotient.mk q₂.asIdeal b) = 0 ↔ b ∈ q₂.asIdeal
    rw [map_eq_zero_iff _ (IsFractionRing.injective (B ⧸ q₂.asIdeal) K₂),
      Ideal.Quotient.eq_zero_iff_mem]

private lemma proj₁_comp_algebraMap_eq_proj₂ {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] :
    (proj₁ A B).comp (algebraMap A B) = (proj₂ A B).comp (algebraMap A B) := by
  ext a
  change (algebraMap A B a) ⊗ₜ[A] (1 : B) = (1 : B) ⊗ₜ[A] (algebraMap A B a)
  rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

private lemma part1_exact_descent {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] (q : ℕ)
    (hsurj : Function.Surjective (PrimeSpectrum.comap (algebraMap A B)))
    (hdim : PreservesPrimeKrullDim (algebraMap A B))
    (hfin : HasFiniteSpecFibers (algebraMap A B))
    (hdim₁ : PreservesPrimeKrullDim (proj₁ A B))
    (hfin₁ : HasFiniteSpecFibers (proj₁ A B))
    (hdim₂ : PreservesPrimeKrullDim (proj₂ A B))
    (hfin₂ : HasFiniteSpecFibers (proj₂ A B)) :
    Function.Injective (cyclePullback (algebraMap A B) q hdim hfin) ∧
    (∀ α : CycleGroup A q,
      cyclePullback (proj₁ A B) q hdim₁ hfin₁ (cyclePullback (algebraMap A B) q hdim hfin α) =
      cyclePullback (proj₂ A B) q hdim₂ hfin₂ (cyclePullback (algebraMap A B) q hdim hfin α)) ∧
    (∀ β : CycleGroup B q,
      cyclePullback (proj₁ A B) q hdim₁ hfin₁ β =
      cyclePullback (proj₂ A B) q hdim₂ hfin₂ β →
      ∃! α : CycleGroup A q, cyclePullback (algebraMap A B) q hdim hfin α = β) := by
  have hsurj_dim : Function.Surjective (comapDimPrime (algebraMap A B) q hdim) := by
    intro p
    obtain ⟨q₀, hq₀⟩ := hsurj p.1
    refine ⟨⟨q₀, (hdim q₀).trans (hq₀ ▸ p.2)⟩, ?_⟩
    exact Subtype.ext hq₀
  have hinj : Function.Injective (cyclePullback (algebraMap A B) q hdim hfin) := by
    intro α₁ α₂ hα
    ext p
    obtain ⟨q₀, hq₀⟩ := hsurj_dim p
    have h := DFunLike.congr_fun hα q₀
    rw [cyclePullback_apply, cyclePullback_apply, hq₀] at h
    exact h
  refine ⟨hinj, ?_, ?_⟩
  · intro α
    ext r
    rw [cyclePullback_apply, cyclePullback_apply, cyclePullback_apply, cyclePullback_apply]
    congr 1
    apply Subtype.ext
    change PrimeSpectrum.comap (algebraMap A B) (PrimeSpectrum.comap (proj₁ A B) r.1) =
      PrimeSpectrum.comap (algebraMap A B) (PrimeSpectrum.comap (proj₂ A B) r.1)
    rw [← PrimeSpectrum.comap_comp_apply, ← PrimeSpectrum.comap_comp_apply,
      proj₁_comp_algebraMap_eq_proj₂]
  · intro β hβ
    have hconst : ∀ q₁ q₂ : DimPrime B q,
        comapDimPrime (algebraMap A B) q hdim q₁ = comapDimPrime (algebraMap A B) q hdim q₂ →
        β q₁ = β q₂ := by
      intro q₁ q₂ hq
      obtain ⟨r, hr₁, hr₂⟩ :=
        exists_prime_tensorProduct (A := A) q₁.1 q₂.1 (congrArg Subtype.val hq)
      let r' : DimPrime (B ⊗[A] B) q := ⟨r, (hdim₁ r).trans (hr₁ ▸ q₁.2)⟩
      have h := DFunLike.congr_fun hβ r'
      rw [cyclePullback_apply, cyclePullback_apply] at h
      have h1 : comapDimPrime (proj₁ A B) q hdim₁ r' = q₁ := Subtype.ext hr₁
      have h2 : comapDimPrime (proj₂ A B) q hdim₂ r' = q₂ := Subtype.ext hr₂
      rwa [h1, h2] at h
    let liftP : DimPrime A q → DimPrime B q := fun p => Classical.choose (hsurj_dim p)
    have hliftP : ∀ p : DimPrime A q, comapDimPrime (algebraMap A B) q hdim (liftP p) = p :=
      fun p => Classical.choose_spec (hsurj_dim p)
    classical
    let α : CycleGroup A q :=
      Finsupp.onFinset (β.support.image (comapDimPrime (algebraMap A B) q hdim))
        (fun p => β (liftP p))
        (fun p hp => by
          rw [Finset.mem_image]
          exact ⟨liftP p, Finsupp.mem_support_iff.mpr hp, hliftP p⟩)
    refine ⟨α, ?_, fun α' hα' => hinj (hα'.trans ?_)⟩
    · ext q₀
      rw [cyclePullback_apply]
      change (Finsupp.onFinset _ _ _) (comapDimPrime (algebraMap A B) q hdim q₀) = β q₀
      rw [Finsupp.onFinset_apply]
      exact hconst (liftP (comapDimPrime (algebraMap A B) q hdim q₀)) q₀ (hliftP _)
    · symm
      ext q₀
      rw [cyclePullback_apply]
      change (Finsupp.onFinset _ _ _) (comapDimPrime (algebraMap A B) q hdim q₀) = β q₀
      rw [Finsupp.onFinset_apply]
      exact hconst (liftP (comapDimPrime (algebraMap A B) q hdim q₀)) q₀ (hliftP _)

private lemma lift_ltSeries_of_isIntegral {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] (hinj : Function.Injective (algebraMap R S)) :
    ∀ (n : ℕ) (s : LTSeries (PrimeSpectrum R)), s.length = n →
      ∃ t : LTSeries (PrimeSpectrum S),
        t.length = n ∧ PrimeSpectrum.comap (algebraMap R S) t.last = s.last := by
  intro n
  induction n with
  | zero =>
    intro s _
    have hbot : Ideal.comap (algebraMap R S) (⊥ : Ideal S) ≤ (s.last).asIdeal := by
      intro x hx
      have hx0 : algebraMap R S x = 0 := Ideal.mem_bot.mp hx
      have : x = 0 := hinj (hx0.trans (map_zero _).symm)
      rw [this]
      exact Ideal.zero_mem _
    have : (s.last).asIdeal.IsPrime := (s.last).isPrime
    obtain ⟨Q, _, hQ_prime, hQ_over⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral (s.last).asIdeal (⊥ : Ideal S) hbot
    refine ⟨RelSeries.singleton _ ⟨Q, hQ_prime⟩, rfl, PrimeSpectrum.ext hQ_over⟩
  | succ n ih =>
    intro s hs
    let s' := s.eraseLast
    have hs'_len : s'.length = n := by
      simp [s', hs]
    obtain ⟨t, ht_len, ht_last⟩ := ih s' hs'_len
    have hlt_s : s'.last < s.last := by
      simpa [s', RelSeries.last, RelSeries.eraseLast] using
        s.strictMono (show (⟨s.length - 1, by omega⟩ : Fin (s.length + 1)) < Fin.last s.length by
          simp [Fin.lt_def]
          omega)
    have hle_comap : Ideal.comap (algebraMap R S) t.last.asIdeal ≤ s.last.asIdeal := by
      have hEq : Ideal.comap (algebraMap R S) t.last.asIdeal = s'.last.asIdeal :=
        congrArg PrimeSpectrum.asIdeal ht_last
      rw [hEq]
      exact le_of_lt hlt_s
    have : s.last.asIdeal.IsPrime := s.last.isPrime
    have : t.last.asIdeal.IsPrime := t.last.isPrime
    obtain ⟨Q, hQ_ge, hQ_prime, hQ_over⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime s.last.asIdeal t.last.asIdeal hle_comap
    have hQ_gt : t.last < ⟨Q, hQ_prime⟩ := by
      refine lt_of_le_of_ne hQ_ge ?_
      intro hEq
      have hEq_comap : s'.last = s.last := by
        rw [← ht_last, hEq]
        exact PrimeSpectrum.ext hQ_over
      exact ne_of_lt hlt_s hEq_comap
    refine ⟨t.snoc ⟨Q, hQ_prime⟩ hQ_gt, ?_, ?_⟩
    · simp [ht_len]
    · have hlast : (t.snoc ⟨Q, hQ_prime⟩ hQ_gt).last = ⟨Q, hQ_prime⟩ :=
        (RelSeries.last_append t (RelSeries.singleton _ ⟨Q, hQ_prime⟩) hQ_gt).trans
          (RelSeries.last_singleton _)
      rw [hlast]
      exact PrimeSpectrum.ext hQ_over

private lemma ringKrullDim_eq_of_isIntegral_injective {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] (hinj : Function.Injective (algebraMap R S)) :
    ringKrullDim S = ringKrullDim R := by
  apply le_antisymm
  · refine Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S)) ?_
    intro q₁ q₂ hlt
    have : q₁.asIdeal.IsPrime := q₁.isPrime
    exact Ideal.IsIntegral.comap_lt_comap hlt
  · unfold ringKrullDim Order.krullDim
    refine iSup_le fun s => ?_
    obtain ⟨t, ht_len, _⟩ := lift_ltSeries_of_isIntegral hinj s.length s rfl
    rw [← ht_len]
    exact le_iSup (fun u : LTSeries (PrimeSpectrum S) => (u.length : WithBot ℕ∞)) t

private lemma preservesPrimeKrullDim_of_isIntegral {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] :
    PreservesPrimeKrullDim (algebraMap R S) := by
  intro q
  let p : PrimeSpectrum R := PrimeSpectrum.comap (algebraMap R S) q
  let e : (R ⧸ p.asIdeal) →+* (S ⧸ q.asIdeal) :=
    Ideal.Quotient.lift p.asIdeal ((Ideal.Quotient.mk q.asIdeal).comp (algebraMap R S))
      (fun a ha => by
        rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
        exact ha)
  have he_inj : Function.Injective e := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.eq_zero_iff_mem]
    have ha : Ideal.Quotient.mk q.asIdeal (algebraMap R S a) = 0 := by
      simpa [e] using hx
    change algebraMap R S a ∈ q.asIdeal
    exact Ideal.Quotient.eq_zero_iff_mem.mp ha
  let : Algebra (R ⧸ p.asIdeal) (S ⧸ q.asIdeal) := e.toAlgebra
  have : Algebra.IsIntegral (R ⧸ p.asIdeal) (S ⧸ q.asIdeal) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨P, hP_monic, hP_eval⟩ := Algebra.IsIntegral.isIntegral (R := R) s
    refine ⟨P.map (Ideal.Quotient.mk p.asIdeal), hP_monic.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : e.comp (Ideal.Quotient.mk p.asIdeal) =
        (Ideal.Quotient.mk q.asIdeal).comp (algebraMap R S) := by
      ext a
      rfl
    change Polynomial.eval₂ (e.comp (Ideal.Quotient.mk p.asIdeal)) (Ideal.Quotient.mk q.asIdeal s) P = 0
    rw [hcomp, ← Polynomial.hom_eval₂ P (algebraMap R S) (Ideal.Quotient.mk q.asIdeal) s,
      hP_eval, map_zero]
  exact ringKrullDim_eq_of_isIntegral_injective he_inj

private lemma isIntegral_tensorProduct_left {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [Algebra.IsIntegral A B] :
    Algebra.IsIntegral B (B ⊗[A] B) := by
  refine ⟨fun x => ?_⟩
  refine TensorProduct.induction_on x isIntegral_zero ?_ ?_
  · intro b₁ b₂
    have h1 : IsIntegral B (b₁ ⊗ₜ[A] (1 : B)) := by
      change IsIntegral B (algebraMap B (B ⊗[A] B) b₁)
      exact isIntegral_algebraMap
    have h2 : IsIntegral B ((1 : B) ⊗ₜ[A] b₂) := by
      obtain ⟨P, hP_monic, hP_eval⟩ := Algebra.IsIntegral.isIntegral (R := A) b₂
      refine ⟨P.map (algebraMap A B), hP_monic.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      have hcomp : (algebraMap B (B ⊗[A] B)).comp (algebraMap A B) =
          (Algebra.TensorProduct.includeRight (R := A) (A := B) (B := B)).toRingHom.comp
            (algebraMap A B) := by
        ext a
        exact RingHom.congr_fun proj₁_comp_algebraMap_eq_proj₂ a
      rw [hcomp]
      change Polynomial.eval₂
          ((Algebra.TensorProduct.includeRight (R := A) (A := B) (B := B)).toRingHom.comp
            (algebraMap A B))
          ((Algebra.TensorProduct.includeRight (R := A) (A := B) (B := B)).toRingHom b₂) P = 0
      rw [← Polynomial.hom_eval₂ P (algebraMap A B)
        (Algebra.TensorProduct.includeRight (R := A) (A := B) (B := B)).toRingHom b₂,
        hP_eval, map_zero]
    have hmul : b₁ ⊗ₜ[A] b₂ = (b₁ ⊗ₜ[A] (1 : B)) * ((1 : B) ⊗ₜ[A] b₂) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [hmul]
    exact h1.mul h2
  · intro x y hx hy
    exact hx.add hy

private lemma part2_integral_dimension {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [Algebra.IsIntegral A B] :
    PreservesPrimeKrullDim (algebraMap A B) ∧
    (Function.Injective (algebraMap A B) →
      Function.Surjective (PrimeSpectrum.comap (algebraMap A B))) ∧
    PreservesPrimeKrullDim (proj₁ A B) ∧
    PreservesPrimeKrullDim (proj₂ A B) := by
  have hdim_AB : PreservesPrimeKrullDim (algebraMap A B) := preservesPrimeKrullDim_of_isIntegral
  have hsurj : Function.Injective (algebraMap A B) →
      Function.Surjective (PrimeSpectrum.comap (algebraMap A B)) := by
    intro hinj p
    have hbot : Ideal.comap (algebraMap A B) (⊥ : Ideal B) ≤ p.asIdeal := by
      intro x hx
      have hx0 : algebraMap A B x = 0 := Ideal.mem_bot.mp hx
      have : x = 0 := hinj (hx0.trans (map_zero _).symm)
      rw [this]
      exact Ideal.zero_mem _
    have : p.asIdeal.IsPrime := p.isPrime
    obtain ⟨Q, _, hQ_prime, hQ_over⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral p.asIdeal (⊥ : Ideal B) hbot
    exact ⟨⟨Q, hQ_prime⟩, PrimeSpectrum.ext hQ_over⟩
  have : Algebra.IsIntegral B (B ⊗[A] B) := isIntegral_tensorProduct_left
  have hdim_p1 : PreservesPrimeKrullDim (proj₁ A B) := by
    intro r
    exact preservesPrimeKrullDim_of_isIntegral (R := B) (S := B ⊗[A] B) r
  have hdim_p2 : PreservesPrimeKrullDim (proj₂ A B) := by
    intro r
    let e : (B ⊗[A] B) ≃+* (B ⊗[A] B) := (Algebra.TensorProduct.comm A B B).toRingEquiv
    let r' : PrimeSpectrum (B ⊗[A] B) := PrimeSpectrum.comap e.symm.toRingHom r
    have hEq_q : ringKrullDim ((B ⊗[A] B) ⧸ r.asIdeal) = ringKrullDim ((B ⊗[A] B) ⧸ r'.asIdeal) := by
      have hmap : r.asIdeal.map e.toRingHom = r'.asIdeal := by
        ext x
        change x ∈ Ideal.map e.toRingHom r.asIdeal ↔ e.symm x ∈ r.asIdeal
        constructor
        · intro hx
          refine Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective |>.mp hx |>.elim ?_
          rintro y ⟨hy, rfl⟩
          simpa using hy
        · intro hx
          have hmem : e (e.symm x) ∈ Ideal.map e.toRingHom r.asIdeal :=
            Ideal.mem_map_of_mem e.toRingHom hx
          simpa using hmem
      exact ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv r.asIdeal r'.asIdeal e hmap.symm)
    have hcomap : PrimeSpectrum.comap (proj₁ A B) r' = PrimeSpectrum.comap (proj₂ A B) r := by
      ext b
      change e.symm (proj₁ A B b) ∈ r.asIdeal ↔ proj₂ A B b ∈ r.asIdeal
      have hswap : e.symm (proj₁ A B b) = proj₂ A B b := by
        simp [e, proj₁, proj₂]
      rw [hswap]
    rw [hEq_q, hdim_p1 r', hcomap]
  exact ⟨hdim_AB, hsurj, hdim_p1, hdim_p2⟩

private lemma part3_functoriality {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C) (q : ℕ)
    (hf_dim : PreservesPrimeKrullDim f) (hf_fin : HasFiniteSpecFibers f)
    (hg_dim : PreservesPrimeKrullDim g) (hg_fin : HasFiniteSpecFibers g)
    (hid_dim : PreservesPrimeKrullDim (RingHom.id A))
    (hid_fin : HasFiniteSpecFibers (RingHom.id A))
    (hcomp_dim : PreservesPrimeKrullDim (g.comp f))
    (hcomp_fin : HasFiniteSpecFibers (g.comp f)) :
    (∀ α : CycleGroup A q,
      cyclePullback (RingHom.id A) q hid_dim hid_fin α = α) ∧
    (∀ α : CycleGroup A q,
      cyclePullback (g.comp f) q hcomp_dim hcomp_fin α =
      cyclePullback g q hg_dim hg_fin (cyclePullback f q hf_dim hf_fin α)) ∧
    (∀ (p₀ : DimPrime A q) (p : DimPrime B q),
      (comapDimPrime f q hf_dim p = p₀ →
        cyclePullback f q hf_dim hf_fin (Finsupp.single p₀ 1) p = 1) ∧
      (comapDimPrime f q hf_dim p ≠ p₀ →
        cyclePullback f q hf_dim hf_fin (Finsupp.single p₀ 1) p = 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro α
    ext p
    rw [cyclePullback_apply]
    congr 1
  · intro α
    ext r
    rw [cyclePullback_apply, cyclePullback_apply, cyclePullback_apply]
    congr 1
  · intro p₀ p
    constructor
    · intro hEq
      rw [cyclePullback_apply, hEq, Finsupp.single_eq_same]
    · intro hNe
      rw [cyclePullback_apply, Finsupp.single_eq_of_ne hNe]

end

end OMA.P_mo_510181

theorem OMA.solution : type_of% @OMA.S_mo_510181.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A B _ _ _ q hsurj hdim hfin hdim₁ hfin₁ hdim₂ hfin₂
    exact OMA.P_mo_510181.part1_exact_descent q hsurj hdim hfin hdim₁ hfin₁ hdim₂ hfin₂
  · intro A B _ _ _ _
    exact OMA.P_mo_510181.part2_integral_dimension
  · intro A B C _ _ _ f g q hf_dim hf_fin hg_dim hg_fin hid_dim hid_fin hcomp_dim hcomp_fin
    exact OMA.P_mo_510181.part3_functoriality f g q hf_dim hf_fin hg_dim hg_fin
      hid_dim hid_fin hcomp_dim hcomp_fin
