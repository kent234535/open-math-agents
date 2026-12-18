import OMAStatements.S_mo_407345
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.RationalRoot

open OMA.S_mo_407345

private lemma liftNormal_restrictNormal (L : IntermediateField ℚ Qbar) [Normal ℚ L]
    (τ : L ≃ₐ[ℚ] L) :
    (τ.liftNormal Qbar).restrictNormal L = τ := by
  apply AlgEquiv.ext
  intro x
  apply Subtype.ext
  change algebraMap L Qbar ((τ.liftNormal Qbar).restrictNormal L x) = algebraMap L Qbar (τ x)
  rw [AlgEquiv.restrictNormal_commutes]
  exact AlgEquiv.liftNormal_commutes τ Qbar x

private lemma fixed_by_GQ_eq_rat (x : Qbar) (hx : ∀ σ : GQ, σ x = x) :
    ∃ q : ℚ, algebraMap ℚ Qbar q = x := by
  let L : IntermediateField ℚ Qbar := IntermediateField.adjoin ℚ ({x} : Set Qbar)
  have : FiniteDimensional ℚ L :=
    IntermediateField.finiteDimensional_adjoin (fun y _ => (Algebra.IsAlgebraic.isAlgebraic y).isIntegral)
  let E : IntermediateField ℚ Qbar := IntermediateField.normalClosure ℚ L Qbar
  have : FiniteDimensional ℚ E := normalClosure.is_finiteDimensional ℚ L Qbar
  have : IsGalois ℚ E := IsGalois.mk
  have hxE : x ∈ E :=
    IntermediateField.le_normalClosure L (IntermediateField.subset_adjoin ℚ {x} rfl)
  have hmem : (⟨x, hxE⟩ : E) ∈ IntermediateField.fixedField (⊤ : Subgroup (E ≃ₐ[ℚ] E)) := by
    rw [IntermediateField.mem_fixedField_iff]
    intro τ _
    apply Subtype.ext
    have hcomm := AlgEquiv.liftNormal_commutes τ Qbar ⟨x, hxE⟩
    change algebraMap E Qbar (τ ⟨x, hxE⟩) = x
    rw [← hcomm]
    exact hx (τ.liftNormal Qbar)
  rw [IsGalois.fixedField_top] at hmem
  rcases IntermediateField.mem_bot.mp hmem with ⟨q, hq⟩
  exact ⟨q, congrArg Subtype.val hq⟩

private lemma rat_isIntegral_int_iff (q : ℚ) :
    IsIntegral ℤ (algebraMap ℚ Qbar q) ↔ ∃ n : ℤ, (n : ℚ) = q := by
  constructor
  · intro h
    have hq : IsIntegral ℤ q :=
      (isIntegral_algebraMap_iff (algebraMap ℚ Qbar).injective).mp h
    exact IsIntegrallyClosed.isIntegral_iff.mp hq
  · rintro ⟨n, rfl⟩
    have h : algebraMap ℚ Qbar (n : ℚ) = algebraMap ℤ Qbar n := by simp
    rw [h]
    exact isIntegral_algebraMap

private lemma H0O_iff (x : OQbar) : x ∈ H0O ↔ ∃ n : ℤ, (n : OQbar) = x := by
  constructor
  · intro hx
    obtain ⟨q, hq⟩ := fixed_by_GQ_eq_rat x.1 (fun σ => congrArg Subtype.val (hx σ))
    have hint : IsIntegral ℤ (algebraMap ℚ Qbar q) := by
      rw [hq]
      exact x.2
    obtain ⟨n, rfl⟩ := (rat_isIntegral_int_iff q).mp hint
    refine ⟨n, Subtype.ext ?_⟩
    simp [← hq]
  · rintro ⟨n, rfl⟩ σ
    apply Subtype.ext
    change σ (n : Qbar) = (n : Qbar)
    exact map_intCast σ n

private lemma exists_normal_finite_of_finite {S : Set Qbar} (hS : S.Finite) :
    ∃ E : IntermediateField ℚ Qbar,
      Normal ℚ E ∧ FiniteDimensional ℚ E ∧ ∀ a ∈ S, a ∈ E := by
  let L : IntermediateField ℚ Qbar := IntermediateField.adjoin ℚ S
  have : FiniteDimensional ℚ L := by
    have : Finite S := hS.to_subtype
    exact IntermediateField.finiteDimensional_adjoin (fun y _ => (Algebra.IsAlgebraic.isAlgebraic y).isIntegral)
  let E : IntermediateField ℚ Qbar := IntermediateField.normalClosure ℚ L Qbar
  refine ⟨E, inferInstance, normalClosure.is_finiteDimensional ℚ L Qbar, fun a ha => ?_⟩
  exact IntermediateField.le_normalClosure L (IntermediateField.subset_adjoin ℚ S ha)

private lemma exists_nonzero_trace (E : IntermediateField ℚ Qbar) [Normal ℚ E]
    [FiniteDimensional ℚ E] :
    ∃ a : E, ∑ g : E ≃ₐ[ℚ] E, (g a : Qbar) ≠ 0 := by
  by_contra h
  push Not at h
  have hlin := linearIndependent_algHom_toLinearMap ℚ E Qbar
  let emb : (E ≃ₐ[ℚ] E) → (E →ₐ[ℚ] Qbar) := fun g => E.val.comp g.toAlgHom
  have hemb_inj : Function.Injective emb := by
    intro g₁ g₂ h12
    apply AlgEquiv.ext
    intro x
    apply Subtype.ext
    exact AlgHom.congr_fun h12 x
  have hlin' : LinearIndependent Qbar (fun g : E ≃ₐ[ℚ] E => (emb g).toLinearMap) :=
    hlin.comp emb hemb_inj
  have hsum : ∑ g : E ≃ₐ[ℚ] E, (1 : Qbar) • (emb g).toLinearMap = 0 := by
    apply LinearMap.ext
    intro a
    simp only [LinearMap.sum_apply, one_smul, LinearMap.zero_apply]
    exact h a
  have hcoeff := Fintype.linearIndependent_iff.mp hlin' (fun _ => (1 : Qbar)) hsum 1
  exact one_ne_zero hcoeff

private lemma H1ContQbar_subsingleton : Subsingleton H1ContQbar := by
  refine ⟨fun x y => ?_⟩
  induction x using QuotientAddGroup.induction_on with
  | H c₁ =>
    induction y using QuotientAddGroup.induction_on with
    | H c₂ =>
      suffices hzero : ∀ c : Z1ContQbar, c ∈ B1Qbar by
        have h1 : QuotientAddGroup.mk c₁ = (0 : H1ContQbar) :=
          (QuotientAddGroup.eq_zero_iff c₁).mpr (hzero c₁)
        have h2 : QuotientAddGroup.mk c₂ = (0 : H1ContQbar) :=
          (QuotientAddGroup.eq_zero_iff c₂).mpr (hzero c₂)
        rw [h1, h2]
      intro c
      rcases c.2 with ⟨hc, S, hSfin, hS⟩
      obtain ⟨E, hEnorm, hEfin, hSE⟩ := exists_normal_finite_of_finite hSfin
      have : Normal ℚ E := hEnorm
      have : FiniteDimensional ℚ E := hEfin
      obtain ⟨a, ha⟩ := exists_nonzero_trace E
      let T : Qbar := ∑ g : E ≃ₐ[ℚ] E, (g a : Qbar)
      let s : (E ≃ₐ[ℚ] E) → GQ := fun g => g.liftNormal Qbar
      let b : Qbar := -T⁻¹ * ∑ g : E ≃ₐ[ℚ] E, c.1 (s g) * (g a : Qbar)
      refine ⟨b, fun σ => ?_⟩
      let h : E ≃ₐ[ℚ] E := σ.restrictNormal E
      have hTσ : σ T = T := by
        simp only [T, map_sum]
        have hstep : ∀ g : E ≃ₐ[ℚ] E, σ (g a : Qbar) = ((h * g) a : Qbar) := by
          intro g
          change σ (algebraMap E Qbar (g a)) = algebraMap E Qbar (h (g a))
          exact (AlgEquiv.restrictNormal_commutes σ E (g a)).symm
        simp_rw [hstep]
        exact Equiv.sum_comp (Equiv.mulLeft h) (fun g : E ≃ₐ[ℚ] E => (g a : Qbar))
      have hagree : ∀ g : E ≃ₐ[ℚ] E, c.1 (σ * s g) = c.1 (s (h * g)) := by
        intro g
        apply hS
        intro u hu
        have huE : u ∈ E := hSE u hu
        change (σ * s g) (algebraMap E Qbar ⟨u, huE⟩) = (s (h * g)) (algebraMap E Qbar ⟨u, huE⟩)
        have h1 : (σ * s g).restrictNormal E = h * g := by
          change (AlgEquiv.restrictNormalHom E) (σ * s g) = h * g
          rw [map_mul]
          exact congrArg (h * ·) (liftNormal_restrictNormal E g)
        have h2 : (s (h * g)).restrictNormal E = h * g := liftNormal_restrictNormal E (h * g)
        rw [← AlgEquiv.restrictNormal_commutes (σ * s g) E ⟨u, huE⟩,
          ← AlgEquiv.restrictNormal_commutes (s (h * g)) E ⟨u, huE⟩, h1, h2]
      have hσb : σ b = b + c.1 σ := by
        simp only [b, map_mul, map_neg, map_inv₀, hTσ, map_sum]
        have hterm : ∀ g : E ≃ₐ[ℚ] E,
            σ (c.1 (s g)) * σ (g a : Qbar) =
              c.1 (s (h * g)) * ((h * g) a : Qbar) - c.1 σ * ((h * g) a : Qbar) := by
          intro g
          have hcoc : c.1 (σ * s g) = c.1 σ + σ (c.1 (s g)) := hc σ (s g)
          have hval : σ (c.1 (s g)) = c.1 (s (h * g)) - c.1 σ := by
            rw [← hagree g]
            linear_combination -hcoc
          have hga : σ (g a : Qbar) = ((h * g) a : Qbar) := by
            change σ (algebraMap E Qbar (g a)) = algebraMap E Qbar (h (g a))
            exact (AlgEquiv.restrictNormal_commutes σ E (g a)).symm
          rw [hval, hga]
          ring
        simp_rw [hterm, Finset.sum_sub_distrib]
        have hsum1 : ∑ g : E ≃ₐ[ℚ] E, c.1 (s (h * g)) * ((h * g) a : Qbar) =
            ∑ g : E ≃ₐ[ℚ] E, c.1 (s g) * (g a : Qbar) :=
          Equiv.sum_comp (Equiv.mulLeft h) (fun g : E ≃ₐ[ℚ] E => c.1 (s g) * (g a : Qbar))
        have hsum2 : ∑ g : E ≃ₐ[ℚ] E, c.1 σ * ((h * g) a : Qbar) = c.1 σ * T := by
          rw [← Finset.mul_sum]
          congr 1
          exact Equiv.sum_comp (Equiv.mulLeft h) (fun g : E ≃ₐ[ℚ] E => (g a : Qbar))
        rw [hsum1, hsum2]
        have hT0 : T ≠ 0 := ha
        field_simp [hT0]
        ring
      linear_combination -hσb

private lemma connectingHom_surjective : Function.Surjective connectingHom := by
  intro y
  induction y using QuotientAddGroup.induction_on with
  | H c =>
    let cQ : Z1ContQbar := ⟨fun σ => (c.1 σ).1, by
      rcases c.2 with ⟨hc, S, hSfin, hS⟩
      refine ⟨fun σ τ => congrArg Subtype.val (hc σ τ), S, hSfin, fun σ τ h => ?_⟩
      exact congrArg Subtype.val (hS σ τ h)⟩
    have hzero : QuotientAddGroup.mk cQ = (0 : H1ContQbar) :=
      @Subsingleton.elim _ H1ContQbar_subsingleton _ _
    rw [QuotientAddGroup.eq_zero_iff] at hzero
    rcases hzero with ⟨b, hb⟩
    have hb_mem : b ∈ invModO := by
      intro σ
      rw [← hb σ]
      exact (c.1 σ).2
    refine ⟨⟨b, hb_mem⟩, ?_⟩
    change QuotientAddGroup.mk _ = QuotientAddGroup.mk c
    congr 1
    apply Subtype.ext
    funext σ
    apply Subtype.ext
    exact (hb σ).symm

private lemma connectingHom_eq_zero_iff (x : invModO) :
    connectingHom x = 0 ↔ ∃ (q : ℚ) (b : OQbar), x.1 = algebraMap ℚ Qbar q + b.1 := by
  rw [connectingHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, QuotientAddGroup.eq_zero_iff]
  constructor
  · rintro ⟨b, hb⟩
    have hfix : ∀ σ : GQ, σ (x.1 - b.1) = x.1 - b.1 := by
      intro σ
      have hσ := congrArg Subtype.val (hb σ)
      change σ x.1 - x.1 = σ b.1 - b.1 at hσ
      rw [map_sub]
      linear_combination hσ
    obtain ⟨q, hq⟩ := fixed_by_GQ_eq_rat (x.1 - b.1) hfix
    refine ⟨q, b, ?_⟩
    linear_combination -hq
  · rintro ⟨q, b, hqb⟩
    refine ⟨b, fun σ => ?_⟩
    apply Subtype.ext
    change σ x.1 - x.1 = σ b.1 - b.1
    rw [hqb, map_add, AlgEquiv.commutes]
    ring

private lemma H1ContO_torsion (y : H1ContO) : ∃ d : ℕ, 0 < d ∧ d • y = 0 := by
  induction y using QuotientAddGroup.induction_on with
  | H c =>
    rcases c.2 with ⟨hc, S, hSfin, hS⟩
    obtain ⟨E, hEnorm, hEfin, hSE⟩ := exists_normal_finite_of_finite hSfin
    have : Normal ℚ E := hEnorm
    have : FiniteDimensional ℚ E := hEfin
    let G := E ≃ₐ[ℚ] E
    let s : G → GQ := fun g => g.liftNormal Qbar
    let d : ℕ := Fintype.card G
    refine ⟨d, Fintype.card_pos, ?_⟩
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    let b : OQbar := -∑ g : G, c.1 (s g)
    refine ⟨b, fun σ => ?_⟩
    let h : G := σ.restrictNormal E
    have hagree : ∀ g : G, c.1 (σ * s g) = c.1 (s (h * g)) := by
      intro g
      apply hS
      intro u hu
      have huE : u ∈ E := hSE u hu
      change (σ * s g) (algebraMap E Qbar ⟨u, huE⟩) = (s (h * g)) (algebraMap E Qbar ⟨u, huE⟩)
      have h1 : (σ * s g).restrictNormal E = h * g := by
        change (AlgEquiv.restrictNormalHom E) (σ * s g) = h * g
        rw [map_mul]
        exact congrArg (h * ·) (liftNormal_restrictNormal E g)
      have h2 : (s (h * g)).restrictNormal E = h * g := liftNormal_restrictNormal E (h * g)
      rw [← AlgEquiv.restrictNormal_commutes (σ * s g) E ⟨u, huE⟩,
        ← AlgEquiv.restrictNormal_commutes (s (h * g)) E ⟨u, huE⟩, h1, h2]
    apply Subtype.ext
    change (d • (c.1 σ).1 : Qbar) = σ b.1 - b.1
    rw [nsmul_eq_mul]
    have hbval : b.1 = -∑ g : G, (c.1 (s g)).1 := by
      simp [b, AddSubmonoidClass.coe_finsetSum]
    rw [hbval, map_neg, map_sum]
    have hterm : ∀ g : G, σ (c.1 (s g)).1 = (c.1 (s (h * g))).1 - (c.1 σ).1 := by
      intro g
      have hcoc := congrArg Subtype.val (hc σ (s g))
      change (c.1 (σ * s g)).1 = (c.1 σ).1 + σ (c.1 (s g)).1 at hcoc
      rw [hagree g] at hcoc
      linear_combination -hcoc
    simp_rw [hterm, Finset.sum_sub_distrib]
    have hsum1 : ∑ g : G, (c.1 (s (h * g))).1 = ∑ g : G, (c.1 (s g)).1 :=
      Equiv.sum_comp (Equiv.mulLeft h) (fun g : G => (c.1 (s g)).1)
    have hsum2 : ∑ _g : G, (c.1 σ).1 = (d : Qbar) * (c.1 σ).1 := by
      simp [d]
    rw [hsum1, hsum2]
    ring

private lemma fixed_by_rel_galois (L : IntermediateField ℚ Qbar) (x : Qbar)
    (hx : ∀ σ : Qbar ≃ₐ[L] Qbar, σ x = x) : x ∈ L := by
  let M : IntermediateField L Qbar := IntermediateField.adjoin L ({x} : Set Qbar)
  have : FiniteDimensional L M :=
    IntermediateField.finiteDimensional_adjoin (fun y _ => (Algebra.IsAlgebraic.isAlgebraic y).isIntegral)
  let E : IntermediateField L Qbar := IntermediateField.normalClosure L M Qbar
  have : FiniteDimensional L E := normalClosure.is_finiteDimensional L M Qbar
  have : IsGalois L E := IsGalois.mk
  have hxE : x ∈ E :=
    IntermediateField.le_normalClosure M (IntermediateField.subset_adjoin L {x} rfl)
  have hmem : (⟨x, hxE⟩ : E) ∈ IntermediateField.fixedField (⊤ : Subgroup (E ≃ₐ[L] E)) := by
    rw [IntermediateField.mem_fixedField_iff]
    intro τ _
    apply Subtype.ext
    have hcomm := AlgEquiv.liftNormal_commutes τ Qbar ⟨x, hxE⟩
    change algebraMap E Qbar (τ ⟨x, hxE⟩) = x
    rw [← hcomm]
    exact hx (τ.liftNormal Qbar)
  rw [IsGalois.fixedField_top] at hmem
  rcases IntermediateField.mem_bot.mp hmem with ⟨a, ha⟩
  have hxa : (a : Qbar) = x := congrArg Subtype.val ha
  rw [← hxa]
  exact a.2

private lemma inflateCocycle_mem_B1O_iff (L : IntermediateField ℚ Qbar) [Normal ℚ L]
    [FiniteDimensional ℚ L] (c : (L ≃ₐ[ℚ] L) → integralClosure ℤ L)
    (hc : ∀ σ τ : L ≃ₐ[ℚ] L, c (σ * τ) = c σ +
      ⟨σ (c τ).1, IsIntegral.map (σ.toAlgHom.restrictScalars ℤ) (c τ).2⟩) :
    inflateCocycle L c hc ∈ B1O ↔
      ∃ b : integralClosure ℤ L, ∀ τ : L ≃ₐ[ℚ] L,
        c τ = ⟨τ b.1, IsIntegral.map (τ.toAlgHom.restrictScalars ℤ) b.2⟩ - b := by
  constructor
  · rintro ⟨b, hb⟩
    have hc1 : c 1 = 0 := by
      have h1 := hc 1 1
      simp only [mul_one, AlgEquiv.one_apply, Subtype.coe_eta] at h1
      exact add_left_cancel (by simpa using h1.symm : c 1 + c 1 = c 1 + 0)
    have hbL : b.1 ∈ L := by
      apply fixed_by_rel_galois L b.1
      intro σL
      let σ : GQ := σL.restrictScalars ℚ
      have hres1 : σ.restrictNormal L = 1 := by
        apply AlgEquiv.ext
        intro u
        apply Subtype.ext
        change algebraMap L Qbar (σ.restrictNormal L u) = algebraMap L Qbar u
        rw [AlgEquiv.restrictNormal_commutes]
        exact σL.commutes u
      have hσ := congrArg Subtype.val (hb σ)
      change ((c (σ.restrictNormal L)).1 : Qbar) = σ b.1 - b.1 at hσ
      rw [hres1, hc1] at hσ
      change (0 : Qbar) = σL b.1 - b.1 at hσ
      linear_combination -hσ
    have hb_int : IsIntegral ℤ (⟨b.1, hbL⟩ : L) :=
      (isIntegral_algebraMap_iff (algebraMap L Qbar).injective).mp b.2
    refine ⟨⟨⟨b.1, hbL⟩, hb_int⟩, fun τ => ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    have hσ := congrArg Subtype.val (hb (τ.liftNormal Qbar))
    change ((c ((τ.liftNormal Qbar).restrictNormal L)).1 : Qbar) =
      (τ.liftNormal Qbar) b.1 - b.1 at hσ
    rw [liftNormal_restrictNormal] at hσ
    have hcomm := AlgEquiv.liftNormal_commutes τ Qbar ⟨b.1, hbL⟩
    change ((c τ).1 : Qbar) = algebraMap L Qbar (τ ⟨b.1, hbL⟩) - b.1
    rw [← hcomm]
    exact hσ
  · rintro ⟨b, hb⟩
    refine ⟨⟨(b.1 : Qbar), IsIntegral.map (L.val.restrictScalars ℤ) b.2⟩, fun σ => ?_⟩
    apply Subtype.ext
    change ((c (σ.restrictNormal L)).1 : Qbar) = σ (b.1 : Qbar) - (b.1 : Qbar)
    rw [hb (σ.restrictNormal L)]
    change algebraMap L Qbar (σ.restrictNormal L b.1) - (b.1 : Qbar) =
      σ (b.1 : Qbar) - (b.1 : Qbar)
    rw [AlgEquiv.restrictNormal_commutes]
    rfl

private lemma isIntegral_of_sq_eq_int {x : Qbar} {m : ℤ} (hx : x ^ 2 = (m : Qbar)) :
    IsIntegral ℤ x := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.C m, ?_, ?_⟩
  · exact Polynomial.monic_X_pow_sub_C m (by norm_num)
  · rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, eq_intCast, hx, sub_self]

private lemma invModO_of_sq_eq_int {x : Qbar} {m : ℤ} (hx : x ^ 2 = (m : Qbar)) :
    x / 2 ∈ invModO := by
  intro σ
  have hsq : (σ x) ^ 2 = x ^ 2 := by
    rw [← map_pow, hx, map_intCast]
  have hpm : σ x = x ∨ σ x = -x := sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  have h2 : σ (2 : Qbar) = 2 := map_ofNat σ 2
  rw [map_div₀, h2]
  rcases hpm with hpos | hneg
  · rw [hpos, sub_self]
    exact zero_mem _
  · have hsub : (-x) / 2 - x / 2 = -x := by ring
    rw [hneg, hsub]
    exact neg_mem (isIntegral_of_sq_eq_int hx)

private lemma minpoly_quad_of_not_rat {b : Qbar} {p r : ℚ}
    (hnot : ∀ q : ℚ, algebraMap ℚ Qbar q ≠ b)
    (hroot : b ^ 2 + algebraMap ℚ Qbar p * b + algebraMap ℚ Qbar r = 0) :
    minpoly ℚ b = Polynomial.X ^ 2 + Polynomial.C p * Polynomial.X + Polynomial.C r := by
  let P : Polynomial ℚ := Polynomial.X ^ 2 + Polynomial.C p * Polynomial.X + Polynomial.C r
  have hPmonic : P.Monic := by
    have hdeg1 : (Polynomial.C p * Polynomial.X + Polynomial.C r).natDegree < 2 := by
      have h1 : (Polynomial.C p * Polynomial.X).natDegree ≤ 1 := by
        calc (Polynomial.C p * Polynomial.X).natDegree
            ≤ (Polynomial.C p).natDegree + Polynomial.X.natDegree := Polynomial.natDegree_mul_le
          _ ≤ 0 + 1 := by simp
          _ = 1 := zero_add 1
      have h2 : (Polynomial.C r).natDegree ≤ 1 := by simp
      have h3 := Polynomial.natDegree_add_le (Polynomial.C p * Polynomial.X) (Polynomial.C r)
      omega
    have hrew : P = Polynomial.X ^ 2 + (Polynomial.C p * Polynomial.X + Polynomial.C r) := by
      simp only [P, add_assoc]
    rw [hrew]
    exact (Polynomial.monic_X_pow 2).add_of_left (by
      rw [Polynomial.degree_X_pow]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hdeg1))
  have hPdeg : P.natDegree = 2 := by
    have hdeg1 : (Polynomial.C p * Polynomial.X + Polynomial.C r).natDegree < 2 := by
      have h1 : (Polynomial.C p * Polynomial.X).natDegree ≤ 1 := by
        calc (Polynomial.C p * Polynomial.X).natDegree
            ≤ (Polynomial.C p).natDegree + Polynomial.X.natDegree := Polynomial.natDegree_mul_le
          _ ≤ 0 + 1 := by simp
          _ = 1 := zero_add 1
      have h2 : (Polynomial.C r).natDegree ≤ 1 := by simp
      have h3 := Polynomial.natDegree_add_le (Polynomial.C p * Polynomial.X) (Polynomial.C r)
      omega
    have hrew : P = Polynomial.X ^ 2 + (Polynomial.C p * Polynomial.X + Polynomial.C r) := by
      simp only [P, add_assoc]
    rw [hrew, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simpa using hdeg1)]
    simp
  have hPeval : Polynomial.aeval b P = 0 := by
    simp only [P, map_add, map_pow, Polynomial.aeval_X, map_mul, Polynomial.aeval_C]
    exact hroot
  have hdvd : minpoly ℚ b ∣ P := minpoly.dvd ℚ b hPeval
  have hmin_monic : (minpoly ℚ b).Monic :=
    minpoly.monic (Algebra.IsAlgebraic.isAlgebraic b).isIntegral
  have hmin_le : (minpoly ℚ b).natDegree ≤ 2 := by
    rw [← hPdeg]
    exact Polynomial.natDegree_le_of_dvd hdvd hPmonic.ne_zero
  have hmin_pos : 0 < (minpoly ℚ b).natDegree :=
    minpoly.natDegree_pos (Algebra.IsAlgebraic.isAlgebraic b).isIntegral
  have hmin_ne1 : (minpoly ℚ b).natDegree ≠ 1 := by
    intro h1
    have hdeg := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq h1)
    have hlc : (minpoly ℚ b).coeff 1 = 1 := by
      rw [← h1]
      exact hmin_monic.leadingCoeff
    rw [hlc, map_one, one_mul] at hdeg
    have haev := minpoly.aeval ℚ b
    rw [hdeg, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at haev
    exact hnot (-(minpoly ℚ b).coeff 0) (by
      rw [map_neg]
      linear_combination -haev)
  have hmin_eq2 : (minpoly ℚ b).natDegree = 2 := by omega
  rcases hdvd with ⟨Q, hQ⟩
  have hQ0 : Q ≠ 0 := fun h0 => hPmonic.ne_zero (by rw [hQ, h0, mul_zero])
  have hQdeg : Q.natDegree = 0 := by
    have hmul := Polynomial.natDegree_mul hmin_monic.ne_zero hQ0
    rw [← hQ, hPdeg, hmin_eq2] at hmul
    omega
  have hQlc : Q.leadingCoeff = 1 := by
    have hlc := Polynomial.leadingCoeff_mul (minpoly ℚ b) Q
    rw [← hQ, hPmonic.leadingCoeff, hmin_monic.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hQ1 : Q = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hQdeg]
    have hc0 : Q.coeff 0 = 1 := by
      rw [← hQdeg]
      exact hQlc
    rw [hc0, map_one]
  change minpoly ℚ b = P
  rw [hQ, hQ1, mul_one]

private lemma half_root_not_coboundary {x : Qbar} {m : ℤ} (hx : x ^ 2 = (m : Qbar))
    (hmod : m % 4 ≠ 0 ∧ m % 4 ≠ 1) (hnot : ∀ q : ℚ, algebraMap ℚ Qbar q ≠ x)
    (q : ℚ) (b : OQbar) (hqb : x / 2 = algebraMap ℚ Qbar q + b.1) : False := by
  have hb_not : ∀ r : ℚ, algebraMap ℚ Qbar r ≠ b.1 := by
    intro r hr
    apply hnot (2 * (q + r))
    have h1 : x = 2 * (algebraMap ℚ Qbar q + b.1) := by linear_combination 2 * hqb
    rw [h1, ← hr, map_mul, map_add]
    simp
  have hroot : b.1 ^ 2 + algebraMap ℚ Qbar (2 * q) * b.1 +
      algebraMap ℚ Qbar (q ^ 2 - (m : ℚ) / 4) = 0 := by
    have h1 : b.1 + algebraMap ℚ Qbar q = x / 2 := by linear_combination -hqb
    have hsq : (b.1 + algebraMap ℚ Qbar q) ^ 2 = (m : Qbar) / 4 := by
      rw [h1, div_pow, hx]
      norm_num
    have hmcast : algebraMap ℚ Qbar ((m : ℚ) / 4) = (m : Qbar) / 4 := by
      rw [map_div₀]
      simp
    rw [map_mul, map_sub, map_pow, hmcast]
    simp only [map_ofNat]
    linear_combination hsq
  have hmp := minpoly_quad_of_not_rat hb_not hroot
  have hint := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ b.2
  rw [hmp] at hint
  have hc1 : (minpoly ℤ b.1).coeff 1 = (2 * q : ℚ) := by
    have h := congrArg (fun P => P.coeff 1) hint
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_map] at h
    simpa using h.symm
  have hc0 : (minpoly ℤ b.1).coeff 0 = (q ^ 2 - (m : ℚ) / 4 : ℚ) := by
    have h := congrArg (fun P => P.coeff 0) hint
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_map] at h
    simpa using h.symm
  set a : ℤ := (minpoly ℤ b.1).coeff 1
  set c : ℤ := (minpoly ℤ b.1).coeff 0
  have haq : q = (a : ℚ) / 2 := by linarith
  rw [haq] at hc0
  have hint_eq : ((a ^ 2 - m : ℤ) : ℚ) = ((4 * c : ℤ) : ℚ) := by
    push_cast
    linarith
  have hZ : a ^ 2 - m = 4 * c := Int.cast_injective hint_eq
  have ha2 : (a % 4) ^ 2 % 4 = m % 4 := by
    have h1 : a ^ 2 % 4 = m % 4 := by omega
    rw [← h1, pow_two, pow_two, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
  have hrem : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  rcases hrem with h0 | h1 | h2 | h3
  · rw [h0] at ha2; norm_num at ha2; exact hmod.1 ha2.symm
  · rw [h1] at ha2; norm_num at ha2; exact hmod.2 ha2.symm
  · rw [h2] at ha2; norm_num at ha2; exact hmod.1 ha2.symm
  · rw [h3] at ha2; norm_num at ha2; exact hmod.2 ha2.symm

private lemma exists_two_independent_2torsion :
    ∃ x y : H1ContO, x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ 2 • x = 0 ∧ 2 • y = 0 := by
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : Qbar) (by norm_num : 0 < 2)
  obtain ⟨r₂, hr₂⟩ := IsAlgClosed.exists_pow_nat_eq (2 : Qbar) (by norm_num : 0 < 2)
  have hi_cast : i ^ 2 = ((-1 : ℤ) : Qbar) := by simpa using hi
  have hr₂_cast : r₂ ^ 2 = ((2 : ℤ) : Qbar) := by simpa using hr₂
  have hi_not_rat : ∀ q : ℚ, algebraMap ℚ Qbar q ≠ i := by
    intro q hq
    have hsq : algebraMap ℚ Qbar (q ^ 2) = algebraMap ℚ Qbar (-1 : ℚ) := by
      rw [map_pow, hq, hi, map_neg, map_one]
    have hq2 : q ^ 2 = -1 := (algebraMap ℚ Qbar).injective hsq
    nlinarith [sq_nonneg q]
  have hr₂_not_rat : ∀ q : ℚ, algebraMap ℚ Qbar q ≠ r₂ := by
    intro q hq
    have hsq : algebraMap ℚ Qbar (q ^ 2) = algebraMap ℚ Qbar (2 : ℚ) := by
      rw [map_pow, hq, hr₂]
      simp
    have hq2 : q ^ 2 = 2 := (algebraMap ℚ Qbar).injective hsq
    have hnum : (q.num : ℚ) ^ 2 = 2 * (q.den : ℚ) ^ 2 := by
      have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      have hqeq : (q.num : ℚ) / q.den = q := Rat.num_div_den q
      rw [← hqeq] at hq2
      field_simp [hden0] at hq2
      linarith
    have hZ : q.num ^ 2 = 2 * (q.den : ℤ) ^ 2 := by
      exact_mod_cast hnum
    have hdvd2 : (2 : ℤ) ∣ q.num := by
      have hpar : q.num % 2 = 0 ∨ q.num % 2 = 1 := by omega
      rcases hpar with h0 | h1
      · exact Int.dvd_of_emod_eq_zero h0
      · have hsq1 : q.num ^ 2 % 2 = 1 := by rw [pow_two, Int.mul_emod, h1]; norm_num
        omega
    rcases hdvd2 with ⟨k, hk⟩
    have hden_even : (2 : ℤ) ∣ (q.den : ℤ) := by
      have h2 : (q.den : ℤ) ^ 2 = 2 * k ^ 2 := by rw [hk] at hZ; linarith
      have hpar : (q.den : ℤ) % 2 = 0 ∨ (q.den : ℤ) % 2 = 1 := by omega
      rcases hpar with h0 | h1
      · exact Int.dvd_of_emod_eq_zero h0
      · have hsq1 : (q.den : ℤ) ^ 2 % 2 = 1 := by rw [pow_two, Int.mul_emod, h1]; norm_num
        omega
    have hcop : IsCoprime q.num (q.den : ℤ) :=
      Int.isCoprime_iff_gcd_eq_one.mpr q.reduced
    have h2dvd1 : (2 : ℤ) ∣ 1 := by
      rcases hcop with ⟨u, v, huv⟩
      rw [← huv]
      exact dvd_add (dvd_mul_of_dvd_right (⟨k, hk⟩ : (2 : ℤ) ∣ q.num) u)
        (dvd_mul_of_dvd_right hden_even v)
    omega
  let x₀ : invModO := ⟨i / 2, invModO_of_sq_eq_int hi_cast⟩
  let y₀ : invModO := ⟨r₂ / 2, invModO_of_sq_eq_int hr₂_cast⟩
  refine ⟨connectingHom x₀, connectingHom y₀, ?_, ?_, ?_, ?_, ?_⟩
  · intro hx0
    rw [connectingHom_eq_zero_iff] at hx0
    rcases hx0 with ⟨q, b, hqb⟩
    exact half_root_not_coboundary hi_cast (by decide) hi_not_rat q b hqb
  · intro hy0
    rw [connectingHom_eq_zero_iff] at hy0
    rcases hy0 with ⟨q, b, hqb⟩
    exact half_root_not_coboundary hr₂_cast (by decide) hr₂_not_rat q b hqb
  · intro hxy
    have hdiff : connectingHom (x₀ - y₀) = 0 := by
      rw [map_sub, hxy, sub_self]
    rw [connectingHom_eq_zero_iff] at hdiff
    rcases hdiff with ⟨q, b, hqb⟩
    change i / 2 - r₂ / 2 = algebraMap ℚ Qbar q + b.1 at hqb
    let K : IntermediateField ℚ Qbar := IntermediateField.adjoin ℚ ({i} : Set Qbar)
    have hr₂_not_K : r₂ ∉ K := by
      intro hmem
      have hK_span : ∀ z ∈ K, ∃ a c : ℚ, z = algebraMap ℚ Qbar a + algebraMap ℚ Qbar c * i := by
        intro z hz
        let S : IntermediateField ℚ Qbar :=
          { carrier := {w | ∃ a c : ℚ, w = algebraMap ℚ Qbar a + algebraMap ℚ Qbar c * i}
            mul_mem' := by
              rintro _ _ ⟨a₁, c₁, rfl⟩ ⟨a₂, c₂, rfl⟩
              refine ⟨a₁ * a₂ - c₁ * c₂, a₁ * c₂ + c₁ * a₂, ?_⟩
              simp only [map_sub, map_add, map_mul]
              linear_combination (algebraMap ℚ Qbar c₁ * algebraMap ℚ Qbar c₂) * hi
            one_mem' := ⟨1, 0, by simp⟩
            add_mem' := by
              rintro _ _ ⟨a₁, c₁, rfl⟩ ⟨a₂, c₂, rfl⟩
              refine ⟨a₁ + a₂, c₁ + c₂, ?_⟩
              simp only [map_add]
              ring
            zero_mem' := ⟨0, 0, by simp⟩
            inv_mem' := by
              rintro _ ⟨a, c, rfl⟩
              by_cases h0 : a = 0 ∧ c = 0
              · rcases h0 with ⟨rfl, rfl⟩
                exact ⟨0, 0, by simp⟩
              · have hd : a ^ 2 + c ^ 2 ≠ 0 := by
                  intro hsum
                  have ha0 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg c]
                  have hc0 : c = 0 := by nlinarith [sq_nonneg a, sq_nonneg c]
                  exact h0 ⟨ha0, hc0⟩
                have hne : algebraMap ℚ Qbar a + algebraMap ℚ Qbar c * i ≠ 0 := by
                  intro hzero
                  by_cases hc : c = 0
                  · subst hc
                    simp only [map_zero, zero_mul, add_zero] at hzero
                    exact h0 ⟨(algebraMap ℚ Qbar).injective (hzero.trans (map_zero _).symm), rfl⟩
                  · apply hi_not_rat (-a / c)
                    have hc' : algebraMap ℚ Qbar c ≠ 0 :=
                      fun h => hc ((algebraMap ℚ Qbar).injective (h.trans (map_zero _).symm))
                    rw [map_div₀, map_neg]
                    field_simp [hc']
                    linear_combination -hzero
                refine ⟨a / (a ^ 2 + c ^ 2), -c / (a ^ 2 + c ^ 2), ?_⟩
                symm
                apply eq_inv_of_mul_eq_one_left
                have hd' : algebraMap ℚ Qbar (a ^ 2 + c ^ 2) ≠ 0 :=
                  fun h => hd ((algebraMap ℚ Qbar).injective (h.trans (map_zero _).symm))
                simp only [map_div₀, map_neg, map_add, map_pow] at hd' ⊢
                field_simp [hd']
                linear_combination -(algebraMap ℚ Qbar c ^ 2) * hi
            algebraMap_mem' := fun a => ⟨a, 0, by simp⟩ }
        have hle : K ≤ S := IntermediateField.adjoin_le_iff.mpr (by
          intro z hz
          rw [Set.mem_singleton_iff] at hz
          subst hz
          exact ⟨0, 1, by simp⟩)
        exact hle hz
      obtain ⟨a, c, hac⟩ := hK_span r₂ hmem
      have hsq : (algebraMap ℚ Qbar a + algebraMap ℚ Qbar c * i) ^ 2 = 2 := by
        rw [← hac, hr₂]
      have h2 : algebraMap ℚ Qbar (a ^ 2 - c ^ 2 - 2) + algebraMap ℚ Qbar (2 * a * c) * i = 0 := by
        simp only [map_sub, map_mul, map_pow, map_ofNat]
        linear_combination hsq - algebraMap ℚ Qbar c ^ 2 * hi
      by_cases h2ac : 2 * a * c = 0
      · have hzero : a = 0 ∨ c = 0 := by
          rcases mul_eq_zero.mp h2ac with h1 | h2'
          · exact Or.inl (by linarith)
          · exact Or.inr h2'
        rcases hzero with rfl | rfl
        · simp only [mul_zero, zero_mul, map_zero, add_zero] at h2
          have hq : 0 ^ 2 - c ^ 2 - 2 = 0 :=
            (algebraMap ℚ Qbar).injective (h2.trans (map_zero _).symm)
          nlinarith [sq_nonneg c]
        · exact hr₂_not_rat a (by rw [hac]; simp)
      · apply hi_not_rat (-(a ^ 2 - c ^ 2 - 2) / (2 * a * c))
        have hc' : algebraMap ℚ Qbar (2 * a * c) ≠ 0 :=
          fun h => h2ac ((algebraMap ℚ Qbar).injective (h.trans (map_zero _).symm))
        rw [map_div₀, map_neg, div_eq_iff hc']
        linear_combination -(h2)
    have hτ_exists : ∃ τ : GQ, τ i = i ∧ τ r₂ = -r₂ := by
      have hnot_fixed : ¬ (∀ τ : Qbar ≃ₐ[K] Qbar, τ r₂ = r₂) := fun h =>
        hr₂_not_K (fixed_by_rel_galois K r₂ h)
      push Not at hnot_fixed
      rcases hnot_fixed with ⟨τK, hτK⟩
      let τ : GQ := τK.restrictScalars ℚ
      have hτi : τ i = i :=
        τK.commutes ⟨i, IntermediateField.subset_adjoin ℚ {i} rfl⟩
      have hτr₂_sq : (τ r₂) ^ 2 = r₂ ^ 2 := by
        rw [← map_pow, hr₂, map_ofNat]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hτr₂_sq with hpos | hneg
      · exact False.elim (hτK hpos)
      · exact ⟨τ, hτi, hneg⟩
    rcases hτ_exists with ⟨τ, hτi, hτr₂⟩
    have hσ_exists : ∃ σ : GQ, σ i = -i := by
      have hnot_fixed : ¬ (∀ σ : GQ, σ i = i) := fun h => by
        obtain ⟨r, hr⟩ := fixed_by_GQ_eq_rat i h
        exact hi_not_rat r hr
      push Not at hnot_fixed
      rcases hnot_fixed with ⟨σ, hσ⟩
      have hσ_sq : (σ i) ^ 2 = i ^ 2 := by
        rw [← map_pow, hi, map_neg, map_one]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hσ_sq with hpos | hneg
      · exact False.elim (hσ hpos)
      · exact ⟨σ, hneg⟩
    rcases hσ_exists with ⟨σ, hσi⟩
    have hbeq : b.1 = i / 2 - r₂ / 2 - algebraMap ℚ Qbar q := by linear_combination -hqb
    have hτb : τ b.1 = i / 2 + r₂ / 2 - algebraMap ℚ Qbar q := by
      rw [hbeq, map_sub, map_sub, map_div₀, map_div₀, map_ofNat, hτi, hτr₂, AlgEquiv.commutes]
      ring
    have hτb_int : IsIntegral ℤ (τ b.1) :=
      IsIntegral.map (τ.toAlgHom.restrictScalars ℤ) b.2
    have hsum_int : IsIntegral ℤ (b.1 + τ b.1) := b.2.add hτb_int
    have h2q_int : IsIntegral ℤ (algebraMap ℚ Qbar (2 * q)) := by
      have hi_int : IsIntegral ℤ i := isIntegral_of_sq_eq_int hi_cast
      have h2q_eq : algebraMap ℚ Qbar (2 * q) = i - (b.1 + τ b.1) := by
        rw [hτb, hbeq, map_mul, map_ofNat]
        ring
      rw [h2q_eq]
      exact hi_int.sub hsum_int
    obtain ⟨m, hm⟩ := (rat_isIntegral_int_iff (2 * q)).mp h2q_int
    have hq_eq : algebraMap ℚ Qbar q = (m : Qbar) / 2 := by
      have h1 : q = (m : ℚ) / 2 := by linarith
      rw [h1, map_div₀]
      simp
    have hprod_int : IsIntegral ℤ (b.1 * τ b.1) := b.2.mul hτb_int
    have hprod_eq : b.1 * τ b.1 = (((m ^ 2 - 3 : ℤ) : Qbar) - 2 * (m : Qbar) * i) / 4 := by
      rw [hτb, hbeq, hq_eq]
      push_cast
      linear_combination (hi - hr₂) / 4
    have hσprod_int : IsIntegral ℤ (σ (b.1 * τ b.1)) :=
      IsIntegral.map (σ.toAlgHom.restrictScalars ℤ) hprod_int
    have hσprod_eq : σ (b.1 * τ b.1) = (((m ^ 2 - 3 : ℤ) : Qbar) + 2 * (m : Qbar) * i) / 4 := by
      rw [hprod_eq, map_div₀, map_sub, map_intCast, map_mul, map_mul, map_ofNat, map_intCast,
        hσi, map_ofNat]
      ring
    have hhalf_int : IsIntegral ℤ (algebraMap ℚ Qbar (((m ^ 2 - 3 : ℤ) : ℚ) / 2)) := by
      have heq : algebraMap ℚ Qbar (((m ^ 2 - 3 : ℤ) : ℚ) / 2) =
          b.1 * τ b.1 + σ (b.1 * τ b.1) := by
        rw [hσprod_eq, hprod_eq, map_div₀]
        simp only [map_intCast, map_ofNat]
        ring
      rw [heq]
      exact hprod_int.add hσprod_int
    obtain ⟨t, ht⟩ := (rat_isIntegral_int_iff (((m ^ 2 - 3 : ℤ) : ℚ) / 2)).mp hhalf_int
    have htZ : m ^ 2 - 3 = 2 * t := by
      have hq' : ((m ^ 2 - 3 : ℤ) : ℚ) = ((2 * t : ℤ) : ℚ) := by rw [Int.cast_mul, Int.cast_ofNat]; linarith
      exact Int.cast_injective hq'
    have hmodd : m % 2 = 1 := by
      have h01 : m % 2 = 0 ∨ m % 2 = 1 := by omega
      rcases h01 with h0 | h1
      · have hsq0 : m ^ 2 % 2 = 0 := by rw [pow_two, Int.mul_emod, h0]; norm_num
        omega
      · exact h1
    let k : ℤ := m / 2
    have hmk : m = 2 * k + 1 := by omega
    have hhalf1i_int : IsIntegral ℤ ((1 + i) / 2) := by
      have hcomb : (1 + i) / 2 =
          (((k ^ 2 + k : ℤ) : Qbar) - (k : Qbar) * i) - b.1 * τ b.1 := by
        rw [hprod_eq, hmk]
        push_cast
        ring
      rw [hcomb]
      have hk1 : IsIntegral ℤ ((k ^ 2 + k : ℤ) : Qbar) := by
        change IsIntegral ℤ (algebraMap ℤ Qbar (k ^ 2 + k))
        exact isIntegral_algebraMap
      have hk2 : IsIntegral ℤ (k : Qbar) := by
        change IsIntegral ℤ (algebraMap ℤ Qbar k)
        exact isIntegral_algebraMap
      exact (hk1.sub (hk2.mul (isIntegral_of_sq_eq_int hi_cast))).sub hprod_int
    have hneg_quarter_int : IsIntegral ℤ (algebraMap ℚ Qbar (-1 / 4 : ℚ)) := by
      have hsq1i : ((1 + i) / 2) ^ 2 = i / 2 := by linear_combination hi / 4
      have hpow4 : ((1 + i) / 2) ^ 4 = algebraMap ℚ Qbar (-1 / 4 : ℚ) := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsq1i, map_div₀, map_neg, map_one, map_ofNat]
        linear_combination hi / 4
      rw [← hpow4]
      exact hhalf1i_int.pow 4
    obtain ⟨u, hu⟩ := (rat_isIntegral_int_iff (-1 / 4 : ℚ)).mp hneg_quarter_int
    have huZ : 4 * u = -1 := by
      have hq' : ((4 * u : ℤ) : ℚ) = ((-1 : ℤ) : ℚ) := by push_cast; linarith
      exact Int.cast_injective hq'
    omega
  · rw [← map_nsmul, connectingHom_eq_zero_iff]
    refine ⟨0, ⟨i, isIntegral_of_sq_eq_int hi_cast⟩, ?_⟩
    change (2 : ℕ) • (i / 2) = algebraMap ℚ Qbar 0 + i
    simp only [nsmul_eq_mul, Nat.cast_ofNat, map_zero, zero_add]
    ring
  · rw [← map_nsmul, connectingHom_eq_zero_iff]
    refine ⟨0, ⟨r₂, isIntegral_of_sq_eq_int hr₂_cast⟩, ?_⟩
    change (2 : ℕ) • (r₂ / 2) = algebraMap ℚ Qbar 0 + r₂
    simp only [nsmul_eq_mul, Nat.cast_ofNat, map_zero, zero_add]
    ring

private lemma gauss_tateH0_equiv :
    Nonempty (tateH0 (ℤ × ℤ) gaussConj (fun p => by ext <;> simp [gaussConj]) ≃+ ZMod 2) := by
  let hσ : ∀ p : ℤ × ℤ, gaussConj (gaussConj p) = p := fun p => by ext <;> simp [gaussConj]
  let f : fixedSubgroup (ℤ × ℤ) gaussConj →+ ZMod 2 :=
    { toFun := fun p => (p.1.1 : ZMod 2)
      map_zero' := by simp
      map_add' := fun a b => by simp }
  have hker : f.ker = AddMonoidHom.range (normIntoFixed (ℤ × ℤ) gaussConj hσ) := by
    ext ⟨⟨a, b⟩, hab⟩
    have hb0 : b = 0 := by
      have h2 := congrArg Prod.snd hab
      dsimp [gaussConj] at h2
      omega
    subst hb0
    simp only [AddMonoidHom.mem_ker, AddMonoidHom.mem_range, f, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨(k, 0), ?_⟩
      apply Subtype.ext
      ext
      · change k + k = a; omega
      · rfl
    · rintro ⟨⟨x, y⟩, hxy⟩
      have h1 := congrArg (fun p => p.1.1) hxy
      change x + x = a at h1
      exact ⟨x, by omega⟩
  have hsurj : Function.Surjective f := by
    intro z
    refine ⟨⟨((z.val : ℤ), 0), by ext <;> simp [gaussConj]⟩, ?_⟩
    change (((z.val : ℤ) : ZMod 2)) = z
    simp
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective f hsurj)⟩

private lemma gauss_groupH1_equiv :
    Nonempty (groupH1 (ℤ × ℤ) gaussConj (fun p => by ext <;> simp [gaussConj]) ≃+ ZMod 2) := by
  let hσ : ∀ p : ℤ × ℤ, gaussConj (gaussConj p) = p := fun p => by ext <;> simp [gaussConj]
  let f : kerNormSubgroup (ℤ × ℤ) gaussConj →+ ZMod 2 :=
    { toFun := fun p => (p.1.2 : ZMod 2)
      map_zero' := by simp
      map_add' := fun a b => by simp }
  have hker : f.ker = AddMonoidHom.range (coboundaryIntoKer (ℤ × ℤ) gaussConj hσ) := by
    ext ⟨⟨a, b⟩, hab⟩
    have ha0 : a = 0 := by
      have h1 := congrArg Prod.fst hab
      dsimp [gaussConj] at h1
      omega
    subst ha0
    simp only [AddMonoidHom.mem_ker, AddMonoidHom.mem_range, f, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨(0, -k), ?_⟩
      apply Subtype.ext
      ext
      · rfl
      · change -(-k) - (-k) = b; omega
    · rintro ⟨⟨x, y⟩, hxy⟩
      have h2 := congrArg (fun p => p.1.2) hxy
      change -y - y = b at h2
      exact ⟨-y, by omega⟩
  have hsurj : Function.Surjective f := by
    intro z
    refine ⟨⟨(0, (z.val : ℤ)), by ext <;> simp [gaussConj]⟩, ?_⟩
    change (((z.val : ℤ) : ZMod 2)) = z
    simp
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective f hsurj)⟩

private lemma golden_tateH0_subsingleton :
    Subsingleton (tateH0 (ℤ × ℤ) goldenConj (fun p => by ext <;> dsimp [goldenConj] <;> omega)) := by
  let hσ : ∀ p : ℤ × ℤ, goldenConj (goldenConj p) = p :=
    fun p => by ext <;> dsimp [goldenConj] <;> omega
  refine ⟨fun x y => ?_⟩
  induction x using QuotientAddGroup.induction_on with
  | H a =>
    induction y using QuotientAddGroup.induction_on with
    | H b =>
      suffices hzero : ∀ p : fixedSubgroup (ℤ × ℤ) goldenConj,
          p ∈ AddMonoidHom.range (normIntoFixed (ℤ × ℤ) goldenConj hσ) by
        have ha0 : QuotientAddGroup.mk a = (0 : tateH0 (ℤ × ℤ) goldenConj hσ) :=
          (QuotientAddGroup.eq_zero_iff a).mpr (hzero a)
        have hb0 : QuotientAddGroup.mk b = (0 : tateH0 (ℤ × ℤ) goldenConj hσ) :=
          (QuotientAddGroup.eq_zero_iff b).mpr (hzero b)
        rw [ha0, hb0]
      rintro ⟨⟨u, v⟩, huv⟩
      have hv0 : v = 0 := by
        have h2 := congrArg Prod.snd huv
        dsimp [goldenConj] at h2
        omega
      subst hv0
      refine ⟨(0, u), ?_⟩
      apply Subtype.ext
      ext
      · change (0 : ℤ) + (0 + u) = u; omega
      · change u + (-u) = 0; omega

private lemma golden_groupH1_subsingleton :
    Subsingleton (groupH1 (ℤ × ℤ) goldenConj (fun p => by ext <;> dsimp [goldenConj] <;> omega)) := by
  let hσ : ∀ p : ℤ × ℤ, goldenConj (goldenConj p) = p :=
    fun p => by ext <;> dsimp [goldenConj] <;> omega
  refine ⟨fun x y => ?_⟩
  induction x using QuotientAddGroup.induction_on with
  | H a =>
    induction y using QuotientAddGroup.induction_on with
    | H b =>
      suffices hzero : ∀ p : kerNormSubgroup (ℤ × ℤ) goldenConj,
          p ∈ AddMonoidHom.range (coboundaryIntoKer (ℤ × ℤ) goldenConj hσ) by
        have ha0 : QuotientAddGroup.mk a = (0 : groupH1 (ℤ × ℤ) goldenConj hσ) :=
          (QuotientAddGroup.eq_zero_iff a).mpr (hzero a)
        have hb0 : QuotientAddGroup.mk b = (0 : groupH1 (ℤ × ℤ) goldenConj hσ) :=
          (QuotientAddGroup.eq_zero_iff b).mpr (hzero b)
        rw [ha0, hb0]
      rintro ⟨⟨u, v⟩, huv⟩
      have hv : v = -2 * u := by
        have h1 := congrArg Prod.fst huv
        dsimp [goldenConj] at h1
        omega
      subst hv
      refine ⟨(0, u), ?_⟩
      apply Subtype.ext
      ext
      · change (0 : ℤ) + u - 0 = u; omega
      · change (-u) - u = -2 * u; omega

theorem OMA.solution : type_of% @OMA.S_mo_407345.main := by
  refine ⟨H0O_iff, H1ContQbar_subsingleton,
    ⟨connectingHom_surjective, connectingHom_eq_zero_iff⟩,
    H1ContO_torsion, inflateCocycle_mem_B1O_iff,
    exists_two_independent_2torsion,
    ⟨gauss_tateH0_equiv, gauss_groupH1_equiv⟩,
    ⟨golden_tateH0_subsingleton, golden_groupH1_subsingleton⟩⟩
