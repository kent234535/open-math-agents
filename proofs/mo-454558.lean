import OMAStatements.S_mo_454558

open OMA.S_mo_454558
open scoped BigOperators

private lemma charMonomial_zero {d r : ℕ} (F : SmoothFan d r) :
    charMonomial F 0 = 1 := by
  unfold charMonomial
  have h : (fun i : Fin r => ∑ a : Fin d, (0 : Fin d → ℤ) a * F.rays i a) = 0 := by
    ext i
    simp
  rw [h]
  rfl

private lemma charMonomial_add {d r : ℕ} (F : SmoothFan d r) (m₁ m₂ : Fin d → ℤ) :
    charMonomial F (m₁ + m₂) = charMonomial F m₁ * charMonomial F m₂ := by
  unfold charMonomial
  rw [AddMonoidAlgebra.single_mul_single, one_mul]
  congr 1
  ext i
  simp [add_mul, Finset.sum_add_distrib]

private lemma multLinearIdeal_eq_coord {d r : ℕ} (F : SmoothFan d r) :
    multLinearIdeal F =
      Ideal.span { p : LaurentRing r |
        ∃ a : Fin d, p = charMonomial F (Pi.single a (1 : ℤ)) - 1 } := by
  set J : Ideal (LaurentRing r) :=
    Ideal.span { p : LaurentRing r |
      ∃ a : Fin d, p = charMonomial F (Pi.single a (1 : ℤ)) - 1 }
  apply le_antisymm
  · rw [multLinearIdeal, Ideal.span_le]
    rintro p ⟨m, rfl⟩
    have h_zero : charMonomial F 0 - 1 ∈ J := by
      rw [charMonomial_zero, sub_self]
      exact J.zero_mem
    have h_add : ∀ m₁ m₂ : Fin d → ℤ,
        charMonomial F m₁ - 1 ∈ J → charMonomial F m₂ - 1 ∈ J →
        charMonomial F (m₁ + m₂) - 1 ∈ J := by
      intro m₁ m₂ h₁ h₂
      have heq : charMonomial F (m₁ + m₂) - 1 =
          charMonomial F m₁ * (charMonomial F m₂ - 1) + (charMonomial F m₁ - 1) := by
        rw [charMonomial_add]
        ring
      rw [heq]
      exact J.add_mem (J.mul_mem_left _ h₂) h₁
    have h_neg : ∀ m₁ : Fin d → ℤ,
        charMonomial F m₁ - 1 ∈ J → charMonomial F (-m₁) - 1 ∈ J := by
      intro m₁ h₁
      have hmul : charMonomial F (-m₁) * charMonomial F m₁ = 1 := by
        rw [← charMonomial_add, neg_add_cancel, charMonomial_zero]
      have heq : charMonomial F (-m₁) - 1 = -charMonomial F (-m₁) * (charMonomial F m₁ - 1) := by
        calc
          charMonomial F (-m₁) - 1 = charMonomial F (-m₁) - charMonomial F (-m₁) * charMonomial F m₁ := by
            rw [hmul]
          _ = -charMonomial F (-m₁) * (charMonomial F m₁ - 1) := by ring
      rw [heq]
      exact J.mul_mem_left _ h₁
    have h_single : ∀ (a : Fin d) (k : ℤ), charMonomial F (Pi.single a k) - 1 ∈ J := by
      intro a k
      induction k using Int.induction_on with
      | zero =>
        simpa [Pi.single_zero] using h_zero
      | succ n ih =>
        have h1 : (Pi.single a ((n : ℤ) + 1) : Fin d → ℤ) = Pi.single a (n : ℤ) + Pi.single a (1 : ℤ) := by
          ext b
          by_cases hba : b = a
          · subst hba; simp
          · simp [Pi.single_eq_of_ne hba]
        rw [h1]
        exact h_add _ _ ih (Ideal.subset_span ⟨a, rfl⟩)
      | pred n ih =>
        have h1 : (Pi.single a (-(n : ℤ) - 1) : Fin d → ℤ) = Pi.single a (-(n : ℤ)) + -(Pi.single a (1 : ℤ)) := by
          ext b
          by_cases hba : b = a
          · subst hba; simp [sub_eq_add_neg]
          · simp [Pi.single_eq_of_ne hba]
        rw [h1]
        exact h_add _ _ ih (h_neg _ (Ideal.subset_span ⟨a, rfl⟩))
    have h_finset : ∀ s : Finset (Fin d),
        charMonomial F (∑ a ∈ s, Pi.single a (m a)) - 1 ∈ J := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using h_zero
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact h_add _ _ (h_single a (m a)) ih
    have hm_eq : m = ∑ a : Fin d, Pi.single a (m a) := by
      ext b
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hm_eq]
    exact h_finset Finset.univ
  · exact Ideal.span_mono fun p ⟨a, hp⟩ => ⟨Pi.single a (1 : ℤ), hp⟩

private def toF {G : Type*} (p : AddMonoidAlgebra ℤ G) : G →₀ ℤ := p.coeff

private lemma toF_injective {G : Type*} : Function.Injective (@toF G) := fun a b h => by
  cases a; cases b; congr

private lemma toF_sum {G ι : Type*} (s : Finset ι) (f : ι → AddMonoidAlgebra ℤ G) :
    toF (∑ i ∈ s, f i) = ∑ i ∈ s, toF (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg (toF (f a) + ·) ih

private lemma ama_eq_sum_single {G : Type*} [AddCommMonoid G] (p : AddMonoidAlgebra ℤ G) :
    p = ∑ c ∈ (toF p).support, (toF p c) • AddMonoidAlgebra.single c (1 : ℤ) := by
  apply toF_injective
  rw [toF_sum]
  conv_lhs => rw [← Finsupp.sum_single (toF p)]
  rw [Finsupp.sum]
  apply Finset.sum_congr rfl
  intro c _
  ext x
  change Finsupp.single c (toF p c) x = ((toF p c) • Finsupp.single c (1 : ℤ)) x
  simp

private lemma ama_mapDomain_toF_apply {G H : Type*} [AddCommMonoid G] [AddCommMonoid H] [DecidableEq H]
    (g : G →+ H) (p : AddMonoidAlgebra ℤ G) (d : H) :
    toF (AddMonoidAlgebra.mapDomainRingHom ℤ g p) d =
      ∑ c ∈ (toF p).support.filter (fun c => g c = d), toF p c := by
  conv_lhs => rw [ama_eq_sum_single p]
  rw [map_sum, toF_sum, Finsupp.finsetSum_apply, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro c _
  rw [map_zsmul, AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
  change ((toF p c) • Finsupp.single (g c) (1 : ℤ)) d = if g c = d then toF p c else 0
  simp [Finsupp.single_apply]

private lemma ama_mapDomain_support {G H : Type*} [AddCommMonoid G] [AddCommMonoid H] [DecidableEq H]
    (g : G →+ H) (p : AddMonoidAlgebra ℤ G) {d : H}
    (hd : d ∈ (toF (AddMonoidAlgebra.mapDomainRingHom ℤ g p)).support) :
    d ∈ (toF p).support.image g := by
  rw [Finsupp.mem_support_iff, ama_mapDomain_toF_apply] at hd
  by_contra hnot
  apply hd
  apply Finset.sum_eq_zero
  intro c hc
  rw [Finset.mem_filter] at hc
  exact absurd (Finset.mem_image.mpr ⟨c, hc.1, hc.2⟩) hnot

private lemma ama_mapDomain_comp {G H K : Type*} [AddCommMonoid G] [AddCommMonoid H]
    [AddCommMonoid K] (g₁ : G →+ H) (g₂ : H →+ K) (p : AddMonoidAlgebra ℤ G) :
    AddMonoidAlgebra.mapDomainRingHom ℤ g₂ (AddMonoidAlgebra.mapDomainRingHom ℤ g₁ p) =
      AddMonoidAlgebra.mapDomainRingHom ℤ (g₂.comp g₁) p := by
  have hhom : (AddMonoidAlgebra.mapDomainRingHom ℤ g₂).comp
      (AddMonoidAlgebra.mapDomainRingHom ℤ g₁) =
      AddMonoidAlgebra.mapDomainRingHom ℤ (g₂.comp g₁) := by
    apply AddMonoidAlgebra.ringHom_ext'
    · ext; simp
    · ext x
      simp [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
  exact congrArg (fun φ : AddMonoidAlgebra ℤ G →+* AddMonoidAlgebra ℤ K => φ p) hhom

private def evalCone {d r : ℕ} (F : SmoothFan d r) (σ : Finset (Fin r)) :
    (Fin d → ℤ) →+ (σ → ℤ) where
  toFun m i := ∑ a : Fin d, m a * F.rays i.1 a
  map_zero' := by ext i; simp
  map_add' m₁ m₂ := by ext i; simp [add_mul, Finset.sum_add_distrib]

private noncomputable def evalConeRing {d r : ℕ} (F : SmoothFan d r) (σ : Finset (Fin r)) :
    CharRing d →+* AddMonoidAlgebra ℤ (σ → ℤ) :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (evalCone F σ)

private noncomputable def coneToAlg {d r : ℕ} (F : SmoothFan d r) (σ : Finset (Fin r)) :
    (CharRing d ⧸ conePerpIdeal F σ) →+* AddMonoidAlgebra ℤ (σ → ℤ) :=
  Ideal.Quotient.lift (conePerpIdeal F σ) (evalConeRing F σ) (by
    intro p hp
    have hle : conePerpIdeal F σ ≤ RingHom.ker (evalConeRing F σ) := by
      rw [conePerpIdeal, Ideal.span_le]
      rintro q ⟨m, hm, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_one, evalConeRing,
        AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
      have h0 : evalCone F σ m = 0 := by
        ext ⟨i, hi⟩
        exact hm i hi
      rw [h0]
      exact sub_self 1
    exact hle hp)

private noncomputable def coneEquiv {d r : ℕ} (F : SmoothFan d r) {σ : Finset (Fin r)}
    (hσ : σ ∈ F.cones) :
    (CharRing d ⧸ conePerpIdeal F σ) ≃+* AddMonoidAlgebra ℤ (σ → ℤ) := by
  let dual := Classical.choose (F.smooth hσ)
  have hdual : ∀ i j : σ, ∑ a : Fin d, dual i a * F.rays j.1 a = if i = j then 1 else 0 :=
    Classical.choose_spec (F.smooth hσ)
  let sec : (σ → ℤ) →+ (Fin d → ℤ) :=
    { toFun := fun c a => ∑ i : σ, c i * dual i a
      map_zero' := by ext a; simp
      map_add' := fun c₁ c₂ => by ext a; simp [add_mul, Finset.sum_add_distrib] }
  have h_eval_sec : ∀ c : σ → ℤ, evalCone F σ (sec c) = c := by
    intro c
    ext j
    show ∑ a : Fin d, (∑ i : σ, c i * dual i a) * F.rays j.1 a = c j
    calc
      ∑ a : Fin d, (∑ i : σ, c i * dual i a) * F.rays j.1 a
          = ∑ a : Fin d, ∑ i : σ, c i * (dual i a * F.rays j.1 a) := by
            congr 1; ext a; rw [Finset.sum_mul]; congr 1; ext i; ring
      _ = ∑ i : σ, ∑ a : Fin d, c i * (dual i a * F.rays j.1 a) := Finset.sum_comm
      _ = ∑ i : σ, c i * (∑ a : Fin d, dual i a * F.rays j.1 a) := by
            congr 1; ext i; rw [← Finset.mul_sum]
      _ = ∑ i : σ, c i * (if i = j then 1 else 0) := by
            congr 1; ext i; rw [hdual i j]
      _ = c j := by simp
  let algToCone : AddMonoidAlgebra ℤ (σ → ℤ) →+* (CharRing d ⧸ conePerpIdeal F σ) :=
    (Ideal.Quotient.mk (conePerpIdeal F σ)).comp (AddMonoidAlgebra.mapDomainRingHom ℤ sec)
  have hleft_hom : algToCone.comp (coneToAlg F σ) = RingHom.id _ := by
    apply Ideal.Quotient.ringHom_ext
    apply AddMonoidAlgebra.ringHom_ext'
    · ext; simp
    · apply MonoidHom.ext; intro m
      change algToCone (coneToAlg F σ (Ideal.Quotient.mk _ (AddMonoidAlgebra.single (Multiplicative.toAdd m) (1 : ℤ)))) =
        Ideal.Quotient.mk _ (AddMonoidAlgebra.single (Multiplicative.toAdd m) (1 : ℤ))
      let m' : Fin d → ℤ := Multiplicative.toAdd m
      change algToCone (coneToAlg F σ (Ideal.Quotient.mk _ (AddMonoidAlgebra.single m' (1 : ℤ)))) =
        Ideal.Quotient.mk _ (AddMonoidAlgebra.single m' (1 : ℤ))
      simp only [coneToAlg, Ideal.Quotient.lift_mk, evalConeRing, algToCone, RingHom.comp_apply,
        AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
      rw [Ideal.Quotient.eq]
      let m₀ : Fin d → ℤ := sec (evalCone F σ m')
      have hperp : ∀ i ∈ σ, ∑ a : Fin d, (m₀ - m') a * F.rays i a = 0 := by
        intro i hi
        have h1 : evalCone F σ (m₀ - m') ⟨i, hi⟩ = 0 := by
          rw [map_sub, h_eval_sec, sub_self]
          rfl
        exact h1
      have hmem : AddMonoidAlgebra.single (m₀ - m') (1 : ℤ) - 1 ∈ conePerpIdeal F σ :=
        Ideal.subset_span ⟨m₀ - m', hperp, rfl⟩
      have heq : AddMonoidAlgebra.single m₀ (1 : ℤ) - AddMonoidAlgebra.single m' (1 : ℤ) =
          AddMonoidAlgebra.single m' (1 : ℤ) * (AddMonoidAlgebra.single (m₀ - m') (1 : ℤ) - 1) := by
        rw [mul_sub, mul_one, AddMonoidAlgebra.single_mul_single, one_mul, add_sub_cancel]
      rw [heq]
      exact (conePerpIdeal F σ).mul_mem_left _ hmem
  have hright_hom : (coneToAlg F σ).comp algToCone = RingHom.id _ := by
    apply AddMonoidAlgebra.ringHom_ext'
    · ext; simp
    · apply MonoidHom.ext; intro c
      change coneToAlg F σ (algToCone (AddMonoidAlgebra.single (Multiplicative.toAdd c) (1 : ℤ))) = AddMonoidAlgebra.single (Multiplicative.toAdd c) (1 : ℤ)
      simp only [algToCone, RingHom.comp_apply, coneToAlg, Ideal.Quotient.lift_mk, evalConeRing,
        AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single, h_eval_sec]
  exact
    { toFun := coneToAlg F σ
      invFun := algToCone
      left_inv := fun x => congrArg (fun φ : _ →+* _ => φ x) hleft_hom
      right_inv := fun y => congrArg (fun φ : _ →+* _ => φ y) hright_hom
      map_mul' := map_mul (coneToAlg F σ)
      map_add' := map_add (coneToAlg F σ) }

private lemma coneEquiv_apply {d r : ℕ} (F : SmoothFan d r) {σ : Finset (Fin r)}
    (hσ : σ ∈ F.cones) (x : CharRing d ⧸ conePerpIdeal F σ) :
    coneEquiv F hσ x = coneToAlg F σ x := rfl

private def restrCone {r : ℕ} (σ : Finset (Fin r)) : (Fin r → ℤ) →+ (σ → ℤ) where
  toFun e i := e i.1
  map_zero' := rfl
  map_add' _ _ := rfl

private def inclRestr {r : ℕ} {σ τ : Finset (Fin r)} (h : τ ⊆ σ) : (σ → ℤ) →+ (τ → ℤ) where
  toFun c i := c ⟨i.1, h i.2⟩
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma coneEquiv_coneRes {d r : ℕ} (F : SmoothFan d r) {σ τ : Finset (Fin r)}
    (hσ : σ ∈ F.cones) (hτ : τ ∈ F.cones) (h : τ ⊆ σ)
    (x : CharRing d ⧸ conePerpIdeal F σ) :
    coneEquiv F hτ (coneRes F h x) =
      AddMonoidAlgebra.mapDomainRingHom ℤ (inclRestr h) (coneEquiv F hσ x) := by
  rcases Ideal.Quotient.mk_surjective x with ⟨c, rfl⟩
  rw [coneEquiv_apply, coneEquiv_apply]
  change coneToAlg F τ (Ideal.Quotient.mk _ c) =
    AddMonoidAlgebra.mapDomainRingHom ℤ (inclRestr h) (coneToAlg F σ (Ideal.Quotient.mk _ c))
  simp only [coneToAlg, Ideal.Quotient.lift_mk, evalConeRing]
  rw [ama_mapDomain_comp]
  rfl

private noncomputable def evalAtCone {d r : ℕ} (F : SmoothFan d r)
    (σ : { s : Finset (Fin r) // s ∈ F.cones }) :
    LaurentRing r →+* (CharRing d ⧸ conePerpIdeal F σ.1) :=
  (coneEquiv F σ.2).symm.toRingHom.comp (AddMonoidAlgebra.mapDomainRingHom ℤ (restrCone σ.1))

private lemma coneEquiv_evalAtCone {d r : ℕ} (F : SmoothFan d r)
    (σ : { s : Finset (Fin r) // s ∈ F.cones }) (p : LaurentRing r) :
    coneEquiv F σ.2 (evalAtCone F σ p) =
      AddMonoidAlgebra.mapDomainRingHom ℤ (restrCone σ.1) p := by
  simp [evalAtCone]

private noncomputable def psiRing {d r : ℕ} (F : SmoothFan d r) : LaurentRing r →+* PE F where
  toFun p := ⟨fun σ => evalAtCone F σ p, fun σ τ h => by
    apply (coneEquiv F τ.2).injective
    rw [coneEquiv_coneRes F σ.2 τ.2 h, coneEquiv_evalAtCone, coneEquiv_evalAtCone,
      ama_mapDomain_comp]
    rfl⟩
  map_one' := Subtype.ext (funext fun _ => map_one _)
  map_mul' x y := Subtype.ext (funext fun _ => map_mul _ x y)
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_add' x y := Subtype.ext (funext fun _ => map_add _ x y)

private noncomputable def psi {d r : ℕ} (F : SmoothFan d r) : KSR F →+* PE F :=
  Ideal.Quotient.lift (kStanleyReisnerIdeal F) (psiRing F) (by
    intro p hp
    have hle : kStanleyReisnerIdeal F ≤ RingHom.ker (psiRing F) := by
      rw [kStanleyReisnerIdeal, Ideal.span_le]
      rintro q ⟨S, hS, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker]
      apply Subtype.ext
      ext σ
      change evalAtCone F σ (∏ i ∈ S, (1 - laurentGen r i)) = 0
      apply (coneEquiv F σ.2).injective
      rw [map_zero, coneEquiv_evalAtCone, map_prod]
      have hnot : ¬ S ⊆ σ.1 := fun hsub => hS (F.down_closed σ.2 hsub)
      rw [Finset.not_subset] at hnot
      rcases hnot with ⟨i, hiS, hiσ⟩
      apply Finset.prod_eq_zero hiS
      rw [map_sub, map_one, laurentGen, AddMonoidAlgebra.mapDomainRingHom_apply,
        AddMonoidAlgebra.mapDomain_single]
      have h0 : restrCone σ.1 (Pi.single i (1 : ℤ)) = 0 := by
        ext ⟨j, hj⟩
        have hji : j ≠ i := fun h => hiσ (h ▸ hj)
        exact Pi.single_eq_of_ne hji 1
      rw [h0]
      exact sub_self 1
    exact hle hp)

private lemma psi_charMonomial {d r : ℕ} (F : SmoothFan d r) (m : Fin d → ℤ) :
    psi F (Ideal.Quotient.mk (kStanleyReisnerIdeal F) (charMonomial F m)) =
      rtMap F (AddMonoidAlgebra.single m (1 : ℤ)) := by
  apply Subtype.ext
  ext σ
  change evalAtCone F σ (charMonomial F m) =
    Ideal.Quotient.mk (conePerpIdeal F σ.1) (AddMonoidAlgebra.single m 1)
  apply (coneEquiv F σ.2).injective
  rw [coneEquiv_evalAtCone, coneEquiv_apply]
  simp only [charMonomial, coneToAlg, Ideal.Quotient.lift_mk, evalConeRing,
    AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
  rfl

private noncomputable def singlePow {r : ℕ} (i : Fin r) (k : ℤ) : LaurentRing r :=
  AddMonoidAlgebra.single (Pi.single i k : Fin r → ℤ) (1 : ℤ)

private def expSupp {r : ℕ} (e : Fin r → ℤ) : Finset (Fin r) :=
  Finset.univ.filter (fun i => e i ≠ 0)

private def expRestrict {r : ℕ} (e : Fin r → ℤ) (T : Finset (Fin r)) : Fin r → ℤ :=
  fun i => if i ∈ T then e i else 0

private def expExtend {r : ℕ} {τ : Finset (Fin r)} (c : τ → ℤ) : Fin r → ℤ :=
  fun i => if h : i ∈ τ then c ⟨i, h⟩ else 0

private noncomputable def basisElem {r : ℕ} (e : Fin r → ℤ) : LaurentRing r :=
  ∏ i ∈ expSupp e, (singlePow i (e i) - 1)

private lemma single_eq_sum_basisElem {r : ℕ} (e : Fin r → ℤ) :
    AddMonoidAlgebra.single e (1 : ℤ) =
      ∑ T ∈ (expSupp e).powerset, basisElem (expRestrict e T) := by
  have hprod : AddMonoidAlgebra.single e (1 : ℤ) =
      ∏ i ∈ expSupp e, ((singlePow i (e i) - 1) + 1) := by
    have h1 : ∀ i : Fin r, (singlePow i (e i) - 1) + 1 = singlePow i (e i) :=
      fun _ => sub_add_cancel _ _
    simp_rw [h1]
    have hsum : e = ∑ i ∈ expSupp e, (Pi.single i (e i) : Fin r → ℤ) := by
      ext j
      rw [Finset.sum_apply]
      by_cases hj : e j = 0
      · rw [hj, Finset.sum_eq_zero]
        intro i hi
        have hij : j ≠ i := fun h => by
          subst h
          exact (Finset.mem_filter.mp hi).2 hj
        exact Pi.single_eq_of_ne hij _
      · have hmem : j ∈ expSupp e := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij; exact Pi.single_eq_of_ne hij.symm _
        · intro h; exact absurd hmem h
    conv_lhs => rw [hsum]
    clear h1 hsum
    induction (expSupp e) using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih, singlePow,
        AddMonoidAlgebra.single_mul_single, one_mul]
  rw [hprod, Finset.prod_add]
  apply Finset.sum_congr rfl
  intro T hT
  rw [Finset.mem_powerset] at hT
  simp only [Finset.prod_const_one, mul_one]
  unfold basisElem
  have hsupp : expSupp (expRestrict e T) = T := by
    ext i
    rw [expSupp, Finset.mem_filter]
    dsimp only [expRestrict]
    constructor
    · rintro ⟨_, h⟩
      by_contra hi
      simp [hi] at h
    · intro hi
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [hi, ↓reduceIte]
      exact (Finset.mem_filter.mp (hT hi)).2
  rw [hsupp]
  apply Finset.prod_congr rfl
  intro i hi
  simp only [expRestrict, hi, ↓reduceIte]

private lemma singlePow_sub_one_mem_span {r : ℕ} (i : Fin r) (k : ℤ) :
    singlePow i k - 1 ∈ Ideal.span ({1 - laurentGen r i} : Set (LaurentRing r)) := by
  set I := Ideal.span ({1 - laurentGen r i} : Set (LaurentRing r))
  have hgen : singlePow i 1 - 1 ∈ I := by
    have : singlePow i 1 - 1 = -(1 - laurentGen r i) := by
      unfold singlePow laurentGen; ring
    rw [this]
    exact I.neg_mem (Ideal.subset_span rfl)
  have hadd : ∀ k₁ k₂ : ℤ,
      singlePow i k₁ - 1 ∈ I → singlePow i k₂ - 1 ∈ I → singlePow i (k₁ + k₂) - 1 ∈ I := by
    intro k₁ k₂ h₁ h₂
    have hm : singlePow i (k₁ + k₂) = singlePow i k₁ * singlePow i k₂ := by
      unfold singlePow
      rw [AddMonoidAlgebra.single_mul_single, one_mul, ← Pi.single_add]
    have heq : singlePow i (k₁ + k₂) - 1 =
        singlePow i k₁ * (singlePow i k₂ - 1) + (singlePow i k₁ - 1) := by
      rw [hm]; ring
    rw [heq]
    exact I.add_mem (I.mul_mem_left _ h₂) h₁
  have hneg : ∀ k₁ : ℤ, singlePow i k₁ - 1 ∈ I → singlePow i (-k₁) - 1 ∈ I := by
    intro k₁ h₁
    have hm : singlePow i (-k₁) * singlePow i k₁ = 1 := by
      unfold singlePow
      rw [AddMonoidAlgebra.single_mul_single, one_mul, ← Pi.single_add, neg_add_cancel,
        Pi.single_zero]
      rfl
    have heq : singlePow i (-k₁) - 1 = -singlePow i (-k₁) * (singlePow i k₁ - 1) := by
      calc
        singlePow i (-k₁) - 1 = singlePow i (-k₁) - singlePow i (-k₁) * singlePow i k₁ := by
          rw [hm]
        _ = -singlePow i (-k₁) * (singlePow i k₁ - 1) := by ring
    rw [heq]
    exact I.mul_mem_left _ h₁
  induction k using Int.induction_on with
  | zero =>
    unfold singlePow
    rw [Pi.single_zero]
    change (1 : LaurentRing r) - 1 ∈ I
    rw [sub_self]
    exact I.zero_mem
  | succ n ih => exact hadd (n : ℤ) 1 ih hgen
  | pred n ih => exact hadd (-(n : ℤ)) (-1) ih (hneg 1 hgen)

private lemma basisElem_mem_kSR {d r : ℕ} (F : SmoothFan d r) (e : Fin r → ℤ)
    (h : expSupp e ∉ F.cones) : basisElem e ∈ kStanleyReisnerIdeal F := by
  have hdiv : ∀ i ∈ expSupp e,
      ∃ q : LaurentRing r, singlePow i (e i) - 1 = q * (1 - laurentGen r i) := by
    intro i _
    have hmem := singlePow_sub_one_mem_span i (e i)
    rw [Ideal.mem_span_singleton] at hmem
    rcases hmem with ⟨q, hq⟩
    exact ⟨q, by rw [hq, mul_comm]⟩
  choose q hq using hdiv
  have hprod : basisElem e =
      (∏ i ∈ (expSupp e).attach, q i.1 i.2) * (∏ i ∈ expSupp e, (1 - laurentGen r i)) := by
    unfold basisElem
    rw [← Finset.prod_attach (expSupp e) (fun i => 1 - laurentGen r i), ← Finset.prod_mul_distrib,
      ← Finset.prod_attach (expSupp e) (fun i => singlePow i (e i) - 1)]
    apply Finset.prod_congr rfl
    intro i _
    exact hq i.1 i.2
  rw [hprod]
  exact (kStanleyReisnerIdeal F).mul_mem_left _ (Ideal.subset_span ⟨expSupp e, h, rfl⟩)

private lemma coneEquiv_evalAtCone_basisElem_eq_zero {d r : ℕ} (F : SmoothFan d r)
    (σ : { s : Finset (Fin r) // s ∈ F.cones }) (e : Fin r → ℤ) (h : ¬ expSupp e ⊆ σ.1) :
    coneEquiv F σ.2 (evalAtCone F σ (basisElem e)) = 0 := by
  rw [coneEquiv_evalAtCone, basisElem, map_prod]
  rw [Finset.not_subset] at h
  rcases h with ⟨i, hi, hiσ⟩
  apply Finset.prod_eq_zero hi
  rw [map_sub, map_one, singlePow, AddMonoidAlgebra.mapDomainRingHom_apply,
    AddMonoidAlgebra.mapDomain_single]
  have h0 : restrCone σ.1 (Pi.single i (e i)) = 0 := by
    ext ⟨j, hj⟩
    have hji : j ≠ i := fun h => hiσ (h ▸ hj)
    exact Pi.single_eq_of_ne hji _
  rw [h0]
  exact sub_self 1

private lemma single_eq_sum_basisElem_cone {r : ℕ} (σ : Finset (Fin r)) (c : σ → ℤ) :
    AddMonoidAlgebra.single c (1 : ℤ) =
      ∑ τ ∈ σ.powerset.filter (fun τ => ∀ i : σ, i.1 ∈ τ → c i ≠ 0),
        AddMonoidAlgebra.mapDomainRingHom ℤ (restrCone σ)
          (basisElem (expRestrict (expExtend c) τ)) := by
  have h1 := congrArg (AddMonoidAlgebra.mapDomainRingHom ℤ (restrCone σ))
    (single_eq_sum_basisElem (expExtend c))
  have hlhs : AddMonoidAlgebra.mapDomainRingHom ℤ (restrCone σ)
      (AddMonoidAlgebra.single (expExtend c) (1 : ℤ)) =
      AddMonoidAlgebra.single c (1 : ℤ) := by
    rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
    congr 1
    ext ⟨i, hi⟩
    simp [restrCone, expExtend, hi]
  rw [hlhs, map_sum] at h1
  rw [h1]
  apply Finset.sum_congr
  · ext τ
    simp only [Finset.mem_powerset, Finset.mem_filter]
    constructor
    · intro hτ
      refine ⟨fun i hi => ?_, fun ⟨i, hiσ⟩ hiτ => ?_⟩
      · have h2 := Finset.mem_filter.mp (hτ hi)
        by_contra hiσ
        simp [expExtend, hiσ] at h2
      · have h2 := (Finset.mem_filter.mp (hτ hiτ)).2
        simpa [expExtend, hiσ] using h2
    · rintro ⟨hτσ, hnz⟩ i hiτ
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hiσ : i ∈ σ := hτσ hiτ
      simpa [expExtend, hiσ] using hnz ⟨i, hiσ⟩ hiτ
  · intro _ _
    rfl

private lemma psi_surjective {d r : ℕ} (F : SmoothFan d r) :
    Function.Surjective (psi F) := by
  intro g
  let gtilde : ∀ σ : { s : Finset (Fin r) // s ∈ F.cones }, AddMonoidAlgebra ℤ (σ.1 → ℤ) :=
    fun σ => coneEquiv F σ.2 (g.1 σ)
  have hcompat : ∀ (σ τ : { s : Finset (Fin r) // s ∈ F.cones }) (h : τ.1 ⊆ σ.1),
      AddMonoidAlgebra.mapDomainRingHom ℤ (inclRestr h) (gtilde σ) = gtilde τ := by
    intro σ τ h
    dsimp only [gtilde]
    rw [← coneEquiv_coneRes F σ.2 τ.2 h, g.2 σ τ h]
  let f : LaurentRing r :=
    ∑ τ ∈ F.cones.attach,
      ∑ d ∈ (toF (gtilde τ)).support.filter (fun d : τ.1 → ℤ => ∀ i : τ.1, d i ≠ 0),
        (toF (gtilde τ) d) • basisElem (expExtend d)
  refine ⟨Ideal.Quotient.mk (kStanleyReisnerIdeal F) f, ?_⟩
  apply Subtype.ext
  ext σ
  change evalAtCone F σ f = g.1 σ
  apply (coneEquiv F σ.2).injective
  rw [coneEquiv_evalAtCone]
  show AddMonoidAlgebra.mapDomainRingHom ℤ (restrCone σ.1) f = gtilde σ
  dsimp only [f]
  rw [map_sum]
  have hfilter :
      ∑ τ ∈ F.cones.attach,
        AddMonoidAlgebra.mapDomainRingHom ℤ (restrCone σ.1)
          (∑ d ∈ (toF (gtilde τ)).support.filter (fun d : τ.1 → ℤ => ∀ i : τ.1, d i ≠ 0),
            (toF (gtilde τ) d) • basisElem (expExtend d)) =
      ∑ τ ∈ F.cones.attach.filter (fun τ => τ.1 ⊆ σ.1),
        ∑ d ∈ (toF (gtilde τ)).support.filter (fun d : τ.1 → ℤ => ∀ i : τ.1, d i ≠ 0),
          (toF (gtilde τ) d) •
            AddMonoidAlgebra.mapDomainRingHom ℤ (restrCone σ.1) (basisElem (expExtend d)) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro τ _
    by_cases hτσ : τ.1 ⊆ σ.1
    · simp only [hτσ, ↓reduceIte, map_sum, map_zsmul]
    · simp only [hτσ, ↓reduceIte, map_sum, map_zsmul]
      apply Finset.sum_eq_zero
      intro d hd
      have hnz : ∀ i : τ.1, d i ≠ 0 := (Finset.mem_filter.mp hd).2
      have hsupp : expSupp (expExtend d) = τ.1 := by
        ext i
        rw [expSupp, Finset.mem_filter]
        dsimp only [expExtend]
        by_cases hi : i ∈ τ.1
        · simp [hi, hnz ⟨i, hi⟩]
        · simp [hi]
      have hzero : AddMonoidAlgebra.mapDomainRingHom ℤ (restrCone σ.1) (basisElem (expExtend d)) = 0 := by
        rw [← coneEquiv_evalAtCone F σ]
        exact coneEquiv_evalAtCone_basisElem_eq_zero F σ (expExtend d) (by rw [hsupp]; exact hτσ)
      rw [hzero, smul_zero]
  rw [hfilter]
  have hg_exp : gtilde σ =
      ∑ c ∈ (toF (gtilde σ)).support,
        ∑ τ ∈ σ.1.powerset.filter (fun τ => ∀ i : σ.1, i.1 ∈ τ → c i ≠ 0),
          (toF (gtilde σ) c) •
            AddMonoidAlgebra.mapDomainRingHom ℤ (restrCone σ.1)
              (basisElem (expRestrict (expExtend c) τ)) := by
    conv_lhs => rw [ama_eq_sum_single (gtilde σ)]
    apply Finset.sum_congr rfl
    intro c _
    rw [single_eq_sum_basisElem_cone σ.1 c, Finset.smul_sum]
  rw [hg_exp]
  have hsum_τ :
      ∑ τ ∈ F.cones.attach.filter (fun τ => τ.1 ⊆ σ.1),
        ∑ d ∈ (toF (gtilde τ)).support.filter (fun d : τ.1 → ℤ => ∀ i : τ.1, d i ≠ 0),
          (toF (gtilde τ) d) •
            AddMonoidAlgebra.mapDomainRingHom ℤ (restrCone σ.1) (basisElem (expExtend d)) =
      ∑ τ ∈ σ.1.powerset,
        ∑ c ∈ (toF (gtilde σ)).support.filter (fun c => ∀ i : σ.1, i.1 ∈ τ → c i ≠ 0),
          (toF (gtilde σ) c) •
            AddMonoidAlgebra.mapDomainRingHom ℤ (restrCone σ.1)
              (basisElem (expRestrict (expExtend c) τ)) := by
    refine Finset.sum_bij (fun τ _ => τ.1) ?_ ?_ ?_ ?_
    · intro τ hτ
      exact Finset.mem_powerset.mpr (Finset.mem_filter.mp hτ).2
    · intro τ₁ _ τ₂ _ h
      exact Subtype.ext h
    · intro τ hτ
      have hτσ : τ ⊆ σ.1 := Finset.mem_powerset.mp hτ
      exact ⟨⟨τ, F.down_closed σ.2 hτσ⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hτσ⟩, rfl⟩
    · intro τ hτ
      have hτσ : τ.1 ⊆ σ.1 := (Finset.mem_filter.mp hτ).2
      have hcoeff : ∀ d : τ.1 → ℤ,
          toF (gtilde τ) d =
            ∑ c ∈ (toF (gtilde σ)).support.filter (fun c => inclRestr hτσ c = d),
              toF (gtilde σ) c := by
        intro d
        rw [← hcompat σ τ hτσ, ama_mapDomain_toF_apply]
      have hstep1 :
          ∑ d ∈ (toF (gtilde τ)).support.filter (fun d : τ.1 → ℤ => ∀ i : τ.1, d i ≠ 0),
            (toF (gtilde τ) d) •
              AddMonoidAlgebra.mapDomainRingHom ℤ (restrCone σ.1) (basisElem (expExtend d)) =
          ∑ d ∈ ((toF (gtilde σ)).support.image (inclRestr hτσ)).filter
              (fun d : τ.1 → ℤ => ∀ i : τ.1, d i ≠ 0),
            (∑ c ∈ (toF (gtilde σ)).support.filter (fun c => inclRestr hτσ c = d),
              toF (gtilde σ) c) •
              AddMonoidAlgebra.mapDomainRingHom ℤ (restrCone σ.1) (basisElem (expExtend d)) := by
        have hstep0 :
            ∑ d ∈ (toF (gtilde τ)).support.filter (fun d : τ.1 → ℤ => ∀ i : τ.1, d i ≠ 0),
              (toF (gtilde τ) d) •
                AddMonoidAlgebra.mapDomainRingHom ℤ (restrCone σ.1) (basisElem (expExtend d)) =
            ∑ d ∈ ((toF (gtilde σ)).support.image (inclRestr hτσ)).filter
                (fun d : τ.1 → ℤ => ∀ i : τ.1, d i ≠ 0),
              (toF (gtilde τ) d) •
                AddMonoidAlgebra.mapDomainRingHom ℤ (restrCone σ.1) (basisElem (expExtend d)) := by
          apply Finset.sum_subset
          · intro d hd
            rw [Finset.mem_filter] at hd ⊢
            refine ⟨?_, hd.2⟩
            rw [← hcompat σ τ hτσ] at hd
            exact ama_mapDomain_support (inclRestr hτσ) (gtilde σ) hd.1
          · intro d hd hnot
            rw [Finset.mem_filter] at hd hnot
            have hd0 : toF (gtilde τ) d = 0 := by
              by_contra hne
              exact hnot ⟨Finsupp.mem_support_iff.mpr hne, hd.2⟩
            rw [hd0, zero_smul]
        rw [hstep0]
        apply Finset.sum_congr rfl
        intro d _
        rw [hcoeff d]
      rw [hstep1]
      simp_rw [Finset.sum_smul]
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := inclRestr hτσ)
        (s := (toF (gtilde σ)).support.filter (fun c => ∀ i : σ.1, i.1 ∈ τ.1 → c i ≠ 0))
        (t := ((toF (gtilde σ)).support.image (inclRestr hτσ)).filter
          (fun d : τ.1 → ℤ => ∀ i : τ.1, d i ≠ 0))]
      · apply Finset.sum_congr rfl
        intro d hd
        have hnz_d : ∀ i : τ.1, d i ≠ 0 := (Finset.mem_filter.mp hd).2
        have hfilt : ((toF (gtilde σ)).support.filter
            (fun c => ∀ i : σ.1, i.1 ∈ τ.1 → c i ≠ 0)).filter (fun c => inclRestr hτσ c = d) =
            (toF (gtilde σ)).support.filter (fun c => inclRestr hτσ c = d) := by
          ext c
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨⟨hc, _⟩, heq⟩; exact ⟨hc, heq⟩
          · rintro ⟨hc, heq⟩
            refine ⟨⟨hc, fun ⟨i, hiσ⟩ hiτ => ?_⟩, heq⟩
            have hval : c ⟨i, hiσ⟩ = d ⟨i, hiτ⟩ := congrFun heq ⟨i, hiτ⟩
            rw [hval]
            exact hnz_d ⟨i, hiτ⟩
        rw [hfilt]
        apply Finset.sum_congr rfl
        intro c hc
        have heq := (Finset.mem_filter.mp hc).2
        congr 3
        ext i
        by_cases hiτ : i ∈ τ.1
        · simp only [expExtend, expRestrict, hiτ, hτσ hiτ, ↓reduceDIte, ↓reduceIte]
          exact (congrFun heq ⟨i, hiτ⟩).symm
        · simp [expExtend, expRestrict, hiτ]
      · intro c hc
        rw [Finset.mem_filter] at hc ⊢
        refine ⟨Finset.mem_image_of_mem _ hc.1, fun ⟨i, hiτ⟩ => hc.2 ⟨i, hτσ hiτ⟩ hiτ⟩
  rw [hsum_τ]
  simp_rw [Finset.sum_filter]
  exact Finset.sum_comm

private lemma psi_injective {d r : ℕ} (F : SmoothFan d r) :
    Function.Injective (psi F) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  rcases Ideal.Quotient.mk_surjective x with ⟨p, rfl⟩
  rw [Ideal.Quotient.eq_zero_iff_mem]
  have hp_eval : ∀ σ : { s : Finset (Fin r) // s ∈ F.cones },
      AddMonoidAlgebra.mapDomainRingHom ℤ (restrCone σ.1) p = 0 := by
    intro σ
    have h1 : evalAtCone F σ p = 0 := congrArg (fun g : PE F => g.1 σ) hx
    rw [← coneEquiv_evalAtCone F σ, h1, map_zero]
  have hp_exp : p =
      ∑ T ∈ (Finset.univ : Finset (Finset (Fin r))),
        ∑ e ∈ (toF p).support.filter (fun e => T ⊆ expSupp e),
          (toF p e) • basisElem (expRestrict e T) := by
    conv_lhs => rw [ama_eq_sum_single p]
    calc
      ∑ e ∈ (toF p).support, (toF p e) • AddMonoidAlgebra.single e (1 : ℤ)
          = ∑ e ∈ (toF p).support,
              ∑ T ∈ (expSupp e).powerset, (toF p e) • basisElem (expRestrict e T) := by
            apply Finset.sum_congr rfl
            intro e _
            rw [single_eq_sum_basisElem e, Finset.smul_sum]
      _ = ∑ e ∈ (toF p).support, ∑ T ∈ (Finset.univ : Finset (Finset (Fin r))),
            if T ⊆ expSupp e then (toF p e) • basisElem (expRestrict e T) else 0 := by
            apply Finset.sum_congr rfl
            intro e _
            rw [← Finset.sum_filter]
            apply Finset.sum_congr
            · ext T; simp [Finset.mem_powerset]
            · intro _ _; rfl
      _ = ∑ T ∈ (Finset.univ : Finset (Finset (Fin r))),
            ∑ e ∈ (toF p).support.filter (fun e => T ⊆ expSupp e),
              (toF p e) • basisElem (expRestrict e T) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro T _
            rw [Finset.sum_filter]
  rw [hp_exp]
  apply Submodule.sum_mem
  intro T _
  by_cases hT : T ∈ F.cones
  · have h0 : ∑ e ∈ (toF p).support.filter (fun e => T ⊆ expSupp e),
        (toF p e) • basisElem (expRestrict e T) = 0 := by
      let σ : { s : Finset (Fin r) // s ∈ F.cones } := ⟨T, hT⟩
      have hzero : AddMonoidAlgebra.mapDomainRingHom ℤ (restrCone T) p = 0 := hp_eval σ
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := restrCone T)
        (t := ((toF p).support.filter (fun e => T ⊆ expSupp e)).image (restrCone T))
        (fun _ he => Finset.mem_image_of_mem _ he)]
      apply Finset.sum_eq_zero
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨e₀, he₀, rfl⟩
      have hTsub : T ⊆ expSupp e₀ := (Finset.mem_filter.mp he₀).2
      have hconst : ∀ e ∈ ((toF p).support.filter (fun e => T ⊆ expSupp e)).filter
          (fun e => restrCone T e = restrCone T e₀),
          basisElem (expRestrict e T) = basisElem (expRestrict e₀ T) := by
        intro e he
        have heq := (Finset.mem_filter.mp he).2
        congr 1
        ext i
        by_cases hi : i ∈ T
        · simp only [expRestrict, hi, ↓reduceIte]
          exact congrFun heq ⟨i, hi⟩
        · simp [expRestrict, hi]
      rw [Finset.sum_congr rfl (fun e he => by rw [hconst e he]), ← Finset.sum_smul]
      have hcoeff0 : ∑ e ∈ ((toF p).support.filter (fun e => T ⊆ expSupp e)).filter
          (fun e => restrCone T e = restrCone T e₀), toF p e = 0 := by
        have hfilter_eq : ((toF p).support.filter (fun e => T ⊆ expSupp e)).filter
            (fun e => restrCone T e = restrCone T e₀) =
            (toF p).support.filter (fun e => restrCone T e = restrCone T e₀) := by
          ext e
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨⟨he, _⟩, heq⟩; exact ⟨he, heq⟩
          · rintro ⟨he, heq⟩
            refine ⟨⟨he, fun i hi => ?_⟩, heq⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hval : e i = e₀ i := congrFun heq ⟨i, hi⟩
            rw [hval]
            exact (Finset.mem_filter.mp (hTsub hi)).2
        rw [hfilter_eq, ← ama_mapDomain_toF_apply (restrCone T) p (restrCone T e₀), hzero]
        rfl
      rw [hcoeff0, zero_smul]
    rw [h0]
    exact (kStanleyReisnerIdeal F).zero_mem
  · apply Submodule.sum_mem
    intro e he
    rw [zsmul_eq_mul]
    apply (kStanleyReisnerIdeal F).mul_mem_left
    have hTsub : T ⊆ expSupp e := (Finset.mem_filter.mp he).2
    have hsupp : expSupp (expRestrict e T) = T := by
      ext i
      rw [expSupp, Finset.mem_filter]
      dsimp only [expRestrict]
      constructor
      · rintro ⟨_, h⟩
        by_contra hi
        simp [hi] at h
      · intro hi
        refine ⟨Finset.mem_univ _, ?_⟩
        simp only [hi, ↓reduceIte]
        exact (Finset.mem_filter.mp (hTsub hi)).2
    exact basisElem_mem_kSR F (expRestrict e T) (by rw [hsupp]; exact hT)

private noncomputable def ksrEquivPE {d r : ℕ} (F : SmoothFan d r) : KSR F ≃+* PE F :=
  RingEquiv.ofBijective (psi F) ⟨psi_injective F, psi_surjective F⟩

private noncomputable def kPresEquivK0 {d r : ℕ} (F : SmoothFan d r) : KPres F ≃+* K0Toric F := by
  let e : KSR F ≃+* PE F := ksrEquivPE F
  let π : LaurentRing r →+* KSR F := Ideal.Quotient.mk (kStanleyReisnerIdeal F)
  let q : PE F →+* K0Toric F := Ideal.Quotient.mk (Ideal.map (rtMap F) (augIdeal d))
  let f : LaurentRing r →+* K0Toric F := q.comp (e.toRingHom.comp π)
  have hf_surj : Function.Surjective f :=
    (Ideal.Quotient.mk_surjective).comp (e.surjective.comp Ideal.Quotient.mk_surjective)
  have hmap_eq : Ideal.map (e.symm.toRingHom.comp (rtMap F)) (augIdeal d) =
      Ideal.map π (multLinearIdeal F) := by
    rw [augIdeal, multLinearIdeal, Ideal.map_span, Ideal.map_span]
    congr 1
    ext x
    constructor
    · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
      refine ⟨charMonomial F m - 1, ⟨m, rfl⟩, ?_⟩
      change π (charMonomial F m - 1) = e.symm (rtMap F (AddMonoidAlgebra.single m 1 - 1))
      rw [map_sub, map_one, map_sub, map_one, map_sub, map_one]
      congr 1
      apply e.injective
      rw [e.apply_symm_apply]
      exact psi_charMonomial F m
    · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
      refine ⟨AddMonoidAlgebra.single m 1 - 1, ⟨m, rfl⟩, ?_⟩
      change e.symm (rtMap F (AddMonoidAlgebra.single m 1 - 1)) = π (charMonomial F m - 1)
      rw [map_sub, map_one, map_sub, map_one, map_sub, map_one]
      congr 1
      apply e.injective
      rw [e.apply_symm_apply]
      exact (psi_charMonomial F m).symm
  have hker : RingHom.ker f = kStanleyReisnerIdeal F ⊔ multLinearIdeal F := by
    apply le_antisymm
    · intro p hp
      rw [RingHom.mem_ker] at hp
      have hmem : e (π p) ∈ Ideal.map (rtMap F) (augIdeal d) :=
        Ideal.Quotient.eq_zero_iff_mem.mp hp
      have hmem2 : π p ∈ Ideal.map (e.symm.toRingHom.comp (rtMap F)) (augIdeal d) := by
        rw [← e.symm_apply_apply (π p), ← Ideal.map_map]
        exact Ideal.mem_map_of_mem e.symm.toRingHom hmem
      rw [hmap_eq] at hmem2
      have hmem3 : π p ∈ Ideal.map π (kStanleyReisnerIdeal F ⊔ multLinearIdeal F) :=
        Ideal.map_mono le_sup_right hmem2
      have hker_π : RingHom.ker π = kStanleyReisnerIdeal F := Ideal.mk_ker
      rw [Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective] at hmem3
      rcases hmem3 with ⟨y, hy, hyp⟩
      have hdiff : p - y ∈ kStanleyReisnerIdeal F := by
        rw [← hker_π, RingHom.mem_ker, map_sub, hyp, sub_self]
      have hpeq : p = (p - y) + y := (sub_add_cancel p y).symm
      rw [hpeq]
      exact Ideal.add_mem _ (Ideal.mem_sup_left hdiff) hy
    · refine sup_le ?_ ?_
      · intro p hp
        rw [RingHom.mem_ker]
        change q (e (π p)) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero, map_zero]
      · rw [multLinearIdeal, Ideal.span_le]
        rintro p ⟨m, rfl⟩
        rw [SetLike.mem_coe, RingHom.mem_ker]
        change q (e (π (charMonomial F m - 1))) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        rw [map_sub, map_one, map_sub, map_one]
        have hcm : e (π (charMonomial F m)) = rtMap F (AddMonoidAlgebra.single m 1) :=
          psi_charMonomial F m
        rw [hcm, ← map_one (rtMap F), ← map_sub]
        exact Ideal.mem_map_of_mem (rtMap F) (Ideal.subset_span ⟨m, rfl⟩)
  let g : KPres F →+* K0Toric F :=
    Ideal.Quotient.lift (kStanleyReisnerIdeal F ⊔ multLinearIdeal F) f
      (fun p hp => by rw [← RingHom.mem_ker, hker]; exact hp)
  refine RingEquiv.ofBijective g ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    rcases Ideal.Quotient.mk_surjective x with ⟨p, rfl⟩
    rw [Ideal.Quotient.eq_zero_iff_mem, ← hker]
    exact hx
  · intro y
    rcases hf_surj y with ⟨p, rfl⟩
    exact ⟨Ideal.Quotient.mk _ p, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_454558.main := by
  intro d r F
  exact ⟨⟨ksrEquivPE F, psi_charMonomial F⟩, ⟨kPresEquivK0 F⟩, multLinearIdeal_eq_coord F⟩
