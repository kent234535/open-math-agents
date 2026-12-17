import OMAStatements.S_mo_466652

/-!
# Proof of MathOverflow 466652: What are the categories of IND and PRO schemes?

Complete proof of `OMA.S_mo_466652.main`:
1. `Scheme.{0}` embeds fully faithfully into `Ind Scheme.{0}`, `Ind Scheme.{0}` embeds fully
   faithfully into presheaves `Scheme.{0}ᵒᵖ ⥤ Type 0`, and `Ind Scheme.{0}` has all small
   filtered colimits.
2. `Scheme.{0}` embeds fully faithfully into `(Ind Scheme.{0}ᵒᵖ)ᵒᵖ`, and `(Ind Scheme.{0}ᵒᵖ)ᵒᵖ`
   has all small cofiltered limits.
3. Strictness of `Ind Scheme.{0}`: the formal scheme `colim_n Spec(ZMod (2^(n+1)))` is not in
   the essential image of `Ind.yoneda : Scheme.{0} ⥤ Ind Scheme.{0}`.
4. Strictness of `(Ind Scheme.{0}ᵒᵖ)ᵒᵖ`: the pro-affine scheme
   `lim_n Spec(Localization.Away (n! : ℤ))` is not in the essential image of
   `(Ind.yoneda (C := Scheme.{0}ᵒᵖ)).rightOp : Scheme.{0} ⥤ (Ind Scheme.{0}ᵒᵖ)ᵒᵖ`.
-/

namespace MO466652Proof

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

/-!
## Section 1: Embeddings and Filtered/Cofiltered Completeness
-/

section Foundations

private theorem ind_foundations :
    Nonempty (Ind.yoneda (C := Scheme.{0})).FullyFaithful ∧
    Nonempty (Ind.inclusion Scheme.{0}).FullyFaithful ∧
    HasFilteredColimits (Ind Scheme.{0}) :=
  ⟨⟨Ind.yoneda.fullyFaithful⟩, ⟨Ind.inclusion.fullyFaithful⟩, inferInstance⟩

private theorem pro_foundations :
    Nonempty (Ind.yoneda (C := Scheme.{0}ᵒᵖ)).rightOp.FullyFaithful ∧
    HasCofilteredLimits (Ind Scheme.{0}ᵒᵖ)ᵒᵖ := by
  refine ⟨⟨Ind.yoneda.fullyFaithful.rightOp⟩, ?_⟩
  exact
    { HasLimitsOfShape := fun J _ _ =>
        hasLimitsOfShape_op_of_hasColimitsOfShape (C := Ind Scheme.{0}ᵒᵖ) (J := J) }

end Foundations

/-!
## Section 2: Strictness of Ind-Schemes via `colim_n Spec(ZMod (2^(n+1)))`
-/

section IndStrictness

private def zmodRingDiagram : ℕᵒᵖ ⥤ CommRingCat.{0} where
  obj n := CommRingCat.of (ZMod (2 ^ (n.unop + 1)))
  map {m n} f :=
    CommRingCat.ofHom
      (ZMod.castHom (Nat.pow_dvd_pow 2 (Nat.add_le_add_right (leOfHom f.unop) 1))
        (ZMod (2 ^ (n.unop + 1))))
  map_id n := by
    apply CommRingCat.hom_ext
    exact ZMod.castHom_self
  map_comp {l m n} f g := by
    apply CommRingCat.hom_ext
    exact (ZMod.castHom_comp
      (Nat.pow_dvd_pow 2 (Nat.add_le_add_right (leOfHom g.unop) 1))
      (Nat.pow_dvd_pow 2 (Nat.add_le_add_right (leOfHom f.unop) 1))).symm

private noncomputable def formalTwoAdicDiagram : ℕ ⥤ Scheme.{0} :=
  zmodRingDiagram.rightOp ⋙ Scheme.Spec

private noncomputable def formalTwoAdicIndScheme : Ind Scheme.{0} :=
  (Ind.lim ℕ).obj formalTwoAdicDiagram

private theorem ind_strict :
    ∃ X : Ind Scheme.{0}, ∀ Y : Scheme.{0}, IsEmpty (Ind.yoneda.obj Y ≅ X) := by
  refine ⟨formalTwoAdicIndScheme, fun Y => ⟨fun e => ?_⟩⟩
  let η : yoneda.obj Y ≅ colimit (formalTwoAdicDiagram ⋙ yoneda) :=
    Ind.yonedaCompInclusion.symm.app Y ≪≫
      (Ind.inclusion Scheme.{0}).mapIso e ≪≫
      Ind.limCompInclusion.app formalTwoAdicDiagram
  let evY := colimitObjIsoColimitCompEvaluation (formalTwoAdicDiagram ⋙ yoneda) (op Y)
  have hrep :=
    Types.jointly_surjective_of_isColimit
      (colimit.isColimit ((formalTwoAdicDiagram ⋙ yoneda) ⋙ (evaluation _ _).obj (op Y)))
      (evY.hom (η.hom.app (op Y) (𝟙 Y)))
  rcases hrep with ⟨N, g, _⟩
  let gSch : Y ⟶ Scheme.Spec.obj (op (CommRingCat.of (ZMod (2 ^ (N + 1))))) := g
  let ψ : ZMod (2 ^ (N + 1)) →+* Γ(Y, ⊤) :=
    ((Scheme.ΓSpecIso (CommRingCat.of (ZMod (2 ^ (N + 1))))).inv ≫ gSch.appTop).hom
  let evN :=
    colimitObjIsoColimitCompEvaluation (formalTwoAdicDiagram ⋙ yoneda)
      (op (formalTwoAdicDiagram.obj (N + 1)))
  let idImg :=
    evN.inv
      (colimit.ι
        ((formalTwoAdicDiagram ⋙ yoneda) ⋙
          (evaluation _ _).obj (op (formalTwoAdicDiagram.obj (N + 1))))
        (N + 1) (𝟙 (formalTwoAdicDiagram.obj (N + 1))))
  let hSch : Scheme.Spec.obj (op (CommRingCat.of (ZMod (2 ^ (N + 2))))) ⟶ Y :=
    η.inv.app (op (formalTwoAdicDiagram.obj (N + 1))) idImg
  let φ : Γ(Y, ⊤) →+* ZMod (2 ^ (N + 2)) :=
    (hSch.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of (ZMod (2 ^ (N + 2))))).hom).hom
  let compHom : ZMod (2 ^ (N + 1)) →+* ZMod (2 ^ (N + 2)) := φ.comp ψ
  have hzero1 : ((2 ^ (N + 1) : ℕ) : ZMod (2 ^ (N + 1))) = 0 :=
    (ZMod.natCast_eq_zero_iff (2 ^ (N + 1)) (2 ^ (N + 1))).mpr (dvd_refl _)
  have hzero2 : ((2 ^ (N + 1) : ℕ) : ZMod (2 ^ (N + 2))) = 0 := by
    have hmap := congrArg compHom hzero1
    rw [map_natCast, map_zero] at hmap
    exact hmap
  have hdvd : 2 ^ (N + 2) ∣ 2 ^ (N + 1) :=
    (ZMod.natCast_eq_zero_iff (2 ^ (N + 1)) (2 ^ (N + 2))).mp hzero2
  have hle : 2 ^ (N + 2) ≤ 2 ^ (N + 1) := Nat.le_of_dvd (Nat.pow_pos (by decide)) hdvd
  have hlt : 2 ^ (N + 1) < 2 ^ (N + 2) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  exact Nat.not_lt.mpr hle hlt

end IndStrictness

/-!
## Section 3: Strictness of Pro-Schemes via `lim_n Spec(Localization.Away (n! : ℤ))`
-/

section ProStrictness

private theorem factorial_dvd_factorial {n m : ℕ} (h : n ≤ m) :
    Nat.factorial n ∣ Nat.factorial m := by
  induction m with
  | zero =>
    have hn : n = 0 := Nat.eq_zero_of_le_zero h
    subst hn
    exact dvd_refl _
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact dvd_refl _
    · exact dvd_trans (ih (Nat.lt_succ_iff.mp hlt)) ⟨k + 1, by rw [Nat.factorial_succ, mul_comm]⟩

private theorem prime_not_dvd_factorial {p n : ℕ} (hp : p.Prime) (h : n < p) :
    ¬ p ∣ Nat.factorial n := by
  induction n with
  | zero =>
    intro hd
    exact Nat.not_lt.mpr (Nat.le_of_dvd Nat.zero_lt_one hd) hp.one_lt
  | succ k ih =>
    rw [Nat.factorial_succ]
    intro hd
    rcases hp.dvd_mul.mp hd with h1 | h2
    · exact Nat.not_lt.mpr (Nat.le_of_dvd (Nat.succ_pos k) h1) h
    · exact ih (Nat.lt_trans (Nat.lt_succ_self k) h) h2

private noncomputable def awayFactorialMap {n m : ℕ} (h : n ≤ m) :
    Localization.Away (Nat.factorial n : ℤ) →+* Localization.Away (Nat.factorial m : ℤ) :=
  IsLocalization.Away.lift (Nat.factorial n : ℤ)
    (g := algebraMap ℤ (Localization.Away (Nat.factorial m : ℤ))) <| by
      have hdvd : (Nat.factorial n : ℤ) ∣ (Nat.factorial m : ℤ) :=
        Int.ofNat_dvd.mpr (factorial_dvd_factorial h)
      rcases hdvd with ⟨c, hc⟩
      have hu : IsUnit (algebraMap ℤ (Localization.Away (Nat.factorial m : ℤ)) (Nat.factorial m : ℤ)) :=
        IsLocalization.Away.algebraMap_isUnit (Nat.factorial m : ℤ)
      have hmul : algebraMap ℤ (Localization.Away (Nat.factorial m : ℤ)) (Nat.factorial m : ℤ) =
          algebraMap ℤ (Localization.Away (Nat.factorial m : ℤ)) (Nat.factorial n : ℤ) *
            algebraMap ℤ (Localization.Away (Nat.factorial m : ℤ)) c := by
        rw [← map_mul, ← hc]
      rw [hmul] at hu
      exact isUnit_of_mul_isUnit_left hu

private noncomputable def awayFactorialRingDiagram : ℕ ⥤ CommRingCat.{0} where
  obj n := CommRingCat.of (Localization.Away (Nat.factorial n : ℤ))
  map {n m} f := CommRingCat.ofHom (awayFactorialMap (leOfHom f))
  map_id n := by
    apply CommRingCat.hom_ext
    apply IsLocalization.ringHom_ext (Submonoid.powers (Nat.factorial n : ℤ))
    ext x
    change awayFactorialMap (le_refl n) (algebraMap ℤ _ x) = algebraMap ℤ _ x
    exact IsLocalization.lift_eq _ x
  map_comp {l m n} f g := by
    apply CommRingCat.hom_ext
    apply IsLocalization.ringHom_ext (Submonoid.powers (Nat.factorial l : ℤ))
    ext x
    change awayFactorialMap (leOfHom (f ≫ g)) (algebraMap ℤ _ x) =
      awayFactorialMap (leOfHom g) (awayFactorialMap (leOfHom f) (algebraMap ℤ _ x))
    dsimp only [awayFactorialMap, IsLocalization.Away.lift]
    rw [IsLocalization.lift_eq, IsLocalization.lift_eq, IsLocalization.lift_eq]

private noncomputable def proFactorialDiagram : ℕ ⥤ Scheme.{0}ᵒᵖ :=
  awayFactorialRingDiagram ⋙ Scheme.Spec.rightOp

private noncomputable def proFactorialScheme : (Ind Scheme.{0}ᵒᵖ)ᵒᵖ :=
  op ((Ind.lim ℕ).obj proFactorialDiagram)

private theorem pro_strict :
    ∃ P : (Ind Scheme.{0}ᵒᵖ)ᵒᵖ, ∀ Y : Scheme.{0},
      IsEmpty ((Ind.yoneda (C := Scheme.{0}ᵒᵖ)).rightOp.obj Y ≅ P) := by
  refine ⟨proFactorialScheme, fun Y => ⟨fun e => ?_⟩⟩
  let e' : Ind.yoneda.obj (op Y) ≅ (Ind.lim ℕ).obj proFactorialDiagram := e.unop.symm
  let η : yoneda.obj (op Y) ≅ colimit (proFactorialDiagram ⋙ yoneda) :=
    Ind.yonedaCompInclusion.symm.app (op Y) ≪≫
      (Ind.inclusion Scheme.{0}ᵒᵖ).mapIso e' ≪≫
      Ind.limCompInclusion.app proFactorialDiagram
  let evY := colimitObjIsoColimitCompEvaluation (proFactorialDiagram ⋙ yoneda) (op (op Y))
  have hrep :=
    Types.jointly_surjective_of_isColimit
      (colimit.isColimit ((proFactorialDiagram ⋙ yoneda) ⋙ (evaluation _ _).obj (op (op Y))))
      (evY.hom (η.hom.app (op (op Y)) (𝟙 (op Y))))
  rcases hrep with ⟨N, g, _⟩
  let gSch : Scheme.Spec.obj (op (awayFactorialRingDiagram.obj N)) ⟶ Y := g.unop
  let ψ : Γ(Y, ⊤) →+* Localization.Away (Nat.factorial N : ℤ) :=
    (gSch.appTop ≫ (Scheme.ΓSpecIso (awayFactorialRingDiagram.obj N)).hom).hom
  rcases Nat.exists_infinite_primes (N + 1) with ⟨p, hNp, hp⟩
  let evp :=
    colimitObjIsoColimitCompEvaluation (proFactorialDiagram ⋙ yoneda)
      (op (proFactorialDiagram.obj p))
  let idImg :=
    evp.inv
      (colimit.ι
        ((proFactorialDiagram ⋙ yoneda) ⋙
          (evaluation _ _).obj (op (proFactorialDiagram.obj p)))
        p (𝟙 (proFactorialDiagram.obj p)))
  let hOp : proFactorialDiagram.obj p ⟶ op Y :=
    η.inv.app (op (proFactorialDiagram.obj p)) idImg
  let hSch : Y ⟶ Scheme.Spec.obj (op (awayFactorialRingDiagram.obj p)) := hOp.unop
  let φ : Localization.Away (Nat.factorial p : ℤ) →+* Γ(Y, ⊤) :=
    ((Scheme.ΓSpecIso (awayFactorialRingDiagram.obj p)).inv ≫ hSch.appTop).hom
  have hp_unit_Rp : IsUnit ((p : ℤ) : Localization.Away (Nat.factorial p : ℤ)) := by
    have hdvd : (p : ℤ) ∣ (Nat.factorial p : ℤ) := by
      have hp1 : 1 ≤ p := hp.one_le
      have hfac : p ∣ Nat.factorial p := by
        cases p with
        | zero => exact absurd hp1 (by decide)
        | succ k => exact ⟨Nat.factorial k, Nat.factorial_succ k⟩
      exact Int.ofNat_dvd.mpr hfac
    rcases hdvd with ⟨c, hc⟩
    have hu : IsUnit (algebraMap ℤ (Localization.Away (Nat.factorial p : ℤ)) (Nat.factorial p : ℤ)) :=
      IsLocalization.Away.algebraMap_isUnit (Nat.factorial p : ℤ)
    have hmul : algebraMap ℤ (Localization.Away (Nat.factorial p : ℤ)) (Nat.factorial p : ℤ) =
        algebraMap ℤ (Localization.Away (Nat.factorial p : ℤ)) (p : ℤ) *
          algebraMap ℤ (Localization.Away (Nat.factorial p : ℤ)) c := by
      rw [← map_mul, ← hc]
    rw [hmul] at hu
    simpa only [eq_intCast] using isUnit_of_mul_isUnit_left hu
  have hp_unit_RN : IsUnit ((p : ℤ) : Localization.Away (Nat.factorial N : ℤ)) := by
    have hmap := hp_unit_Rp.map (ψ.comp φ)
    simpa only [map_intCast] using hmap
  have hnotdvd : ¬ p ∣ Nat.factorial N := prime_not_dvd_factorial hp hNp
  have hcop : Nat.Coprime (Nat.factorial N) p := (hp.coprime_iff_not_dvd.mpr hnotdvd).symm
  have hfac_unit : IsUnit ((Int.castRingHom (ZMod p)) (Nat.factorial N : ℤ)) := by
    have hbez : ((Nat.gcd (Nat.factorial N) p : ℕ) : ℤ) =
        (Nat.factorial N : ℤ) * Nat.gcdA (Nat.factorial N) p +
          (p : ℤ) * Nat.gcdB (Nat.factorial N) p :=
      Nat.gcd_eq_gcd_ab (Nat.factorial N) p
    rw [hcop.gcd_eq_one] at hbez
    have hcast := congrArg (Int.castRingHom (ZMod p)) hbez
    have hp0 : (Int.castRingHom (ZMod p)) (p : ℤ) = 0 := by
      change ((p : ℤ) : ZMod p) = 0
      rw [Int.cast_natCast]
      exact (ZMod.natCast_eq_zero_iff p p).mpr (dvd_refl p)
    rw [Nat.cast_one, map_one, map_add, map_mul, map_mul, hp0, zero_mul, add_zero] at hcast
    exact isUnit_iff_exists_inv.mpr ⟨_, hcast.symm⟩
  let toZMod : Localization.Away (Nat.factorial N : ℤ) →+* ZMod p :=
    IsLocalization.Away.lift (Nat.factorial N : ℤ)
      (g := Int.castRingHom (ZMod p)) hfac_unit
  have hp_unit_ZMod : IsUnit ((p : ℤ) : ZMod p) := by
    have hmap := hp_unit_RN.map toZMod
    simpa only [map_intCast] using hmap
  have hp_zero_ZMod : ((p : ℤ) : ZMod p) = 0 := by
    rw [Int.cast_natCast]
    exact (ZMod.natCast_eq_zero_iff p p).mpr (dvd_refl p)
  rw [hp_zero_ZMod] at hp_unit_ZMod
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hp.ne_one
  exact not_isUnit_zero hp_unit_ZMod

end ProStrictness

end MO466652Proof

/-- Complete proof of `OMA.S_mo_466652.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_466652.main :=
  ⟨MO466652Proof.ind_foundations,
   MO466652Proof.pro_foundations,
   MO466652Proof.ind_strict,
   MO466652Proof.pro_strict⟩
