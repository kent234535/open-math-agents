import OMAStatements.S_mo_297737

/-!
# Proof for `mo-297737`: Analytic Class Number Formula for Orders
-/

namespace OMA.P_mo_297737

open OMA.S_mo_297737

/-! ## Section 1: Part 1 — Conductor index & annihilation -/

private lemma part1_conductor_index :
    ∀ (R : Type) [CommRing R] (O : Subring R) [O.toAddSubgroup.FiniteIndex],
      O.toAddSubgroup.index ≠ 0 ∧ ((O.toAddSubgroup.index : R) ∈ conductorIdeal O) := by
  intro R _ O _
  refine ⟨AddSubgroup.index_ne_zero_of_finite, ?_⟩
  intro r
  have hmem : O.toAddSubgroup.index • r ∈ O.toAddSubgroup :=
    AddSubgroup.nsmul_index_mem O.toAddSubgroup r
  rw [nsmul_eq_mul] at hmem
  exact hmem

/-! ## Section 2: Parts 2 & 3 — Coprime ideal norm-preservation & bijection -/

private lemma mem_span_subring_mul_conductor {R : Type} [CommRing R] (O : Subring R)
    (I : Ideal O) {x b : R} (hx : x ∈ Ideal.map O.subtype I) (hb : b ∈ conductorIdeal O) :
    ∃ y ∈ I, x * b = (y : R) := by
  change x ∈ Submodule.span R (O.subtype '' (I : Set O)) at hx
  suffices h : ∀ u ∈ Submodule.span R (O.subtype '' (I : Set O)),
      ∀ b ∈ conductorIdeal O, ∃ y ∈ I, u * b = (y : R) from h x hx b hb
  intro u hu
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨a, ha, rfl⟩ b hb
    have hba : b * 1 ∈ O := hb 1
    rw [mul_one] at hba
    refine ⟨⟨b, hba⟩ * a, I.mul_mem_left _ ha, ?_⟩
    change (a : R) * b = b * (a : R)
    rw [mul_comm]
  · intro b _
    exact ⟨0, I.zero_mem, zero_mul b⟩
  · intro u v _ _ ihu ihv b hb
    obtain ⟨y₁, hy₁, h₁⟩ := ihu b hb
    obtain ⟨y₂, hy₂, h₂⟩ := ihv b hb
    exact ⟨y₁ + y₂, I.add_mem hy₁ hy₂, by rw [add_mul, h₁, h₂]; rfl⟩
  · intro c u _ ihu b hb
    have hcb : c * b ∈ conductorIdeal O := Ideal.mul_mem_left _ c hb
    obtain ⟨y, hy, h⟩ := ihu (c * b) hcb
    refine ⟨y, hy, ?_⟩
    rw [smul_eq_mul, mul_comm c u, mul_assoc, h]

private lemma part2_coprime_map :
    ∀ (R : Type) [CommRing R] (O : Subring R) (I : Ideal O),
      I ⊔ conductorSubIdeal O = ⊤ →
      Ideal.map O.subtype I ⊔ conductorIdeal O = ⊤ ∧
      Ideal.comap O.subtype (Ideal.map O.subtype I) = I ∧
      Nonempty (O ⧸ I ≃+* R ⧸ Ideal.map O.subtype I) ∧
      Nat.card (O ⧸ I) = Nat.card (R ⧸ Ideal.map O.subtype I) := by
  intro R _ O I hcop
  have h1 : (1 : O) ∈ I ⊔ conductorSubIdeal O := by rw [hcop]; trivial
  rw [Submodule.mem_sup] at h1
  rcases h1 with ⟨a, ha, b, hb, hab⟩
  have habR : (a : R) + (b : R) = 1 := congrArg Subtype.val hab
  have ha_map : (a : R) ∈ Ideal.map O.subtype I := Ideal.mem_map_of_mem O.subtype ha
  have hb_cond : (b : R) ∈ conductorIdeal O := hb
  have hsup : Ideal.map O.subtype I ⊔ conductorIdeal O = ⊤ := by
    rw [eq_top_iff]
    intro r _
    rw [← mul_one r, ← habR, mul_add]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ r (Ideal.mem_sup_left ha_map))
      (Ideal.mul_mem_left _ r (Ideal.mem_sup_right hb_cond))
  have hcomap : Ideal.comap O.subtype (Ideal.map O.subtype I) = I := by
    apply le_antisymm _ Ideal.le_comap_map
    intro x hx
    rw [Ideal.mem_comap] at hx
    obtain ⟨y, hy, hxb⟩ := mem_span_subring_mul_conductor O I hx hb_cond
    have hxy : x = x * a + y := by
      apply Subtype.ext
      calc (x : R) = (x : R) * 1 := (mul_one _).symm
        _ = (x : R) * ((a : R) + (b : R)) := by rw [habR]
        _ = (x : R) * (a : R) + (x : R) * (b : R) := mul_add _ _ _
        _ = (x * a + y : O) := by rw [show (x : R) * (b : R) = (y : R) from hxb]; rfl
    rw [hxy]
    exact I.add_mem (I.mul_mem_left x ha) hy
  let φ : O ⧸ I →+* R ⧸ Ideal.map O.subtype I :=
    Ideal.quotientMap (Ideal.map O.subtype I) O.subtype Ideal.le_comap_map
  have hbij : Function.Bijective φ := by
    constructor
    · rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
      intro q hq
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
      change Ideal.Quotient.mk (Ideal.map O.subtype I) (x : R) = 0 at hq
      rw [Ideal.Quotient.eq_zero_iff_mem] at hq
      have hxI : x ∈ I := by rw [← hcomap]; exact hq
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hxI
    · intro q
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
      have hrb : r * (b : R) ∈ O := by
        have := hb_cond r
        rwa [mul_comm] at this
      refine ⟨Ideal.Quotient.mk I ⟨r * (b : R), hrb⟩, ?_⟩
      change Ideal.Quotient.mk (Ideal.map O.subtype I) (r * (b : R)) =
        Ideal.Quotient.mk (Ideal.map O.subtype I) r
      rw [Ideal.Quotient.eq]
      have hdiff : r * (b : R) - r = -(r * (a : R)) := by
        calc r * (b : R) - r = r * ((b : R) - 1) := by ring
          _ = r * -(a : R) := by rw [← habR]; ring
          _ = -(r * (a : R)) := by ring
      rw [hdiff]
      exact Submodule.neg_mem _ (Ideal.mul_mem_left _ r ha_map)
  let e : O ⧸ I ≃+* R ⧸ Ideal.map O.subtype I := RingEquiv.ofBijective φ hbij
  exact ⟨hsup, hcomap, ⟨e⟩, Nat.card_congr e.toEquiv⟩

private lemma part3_coprime_comap :
    ∀ (R : Type) [CommRing R] (O : Subring R) (J : Ideal R),
      J ⊔ conductorIdeal O = ⊤ →
      Ideal.comap O.subtype J ⊔ conductorSubIdeal O = ⊤ ∧
      Ideal.map O.subtype (Ideal.comap O.subtype J) = J := by
  intro R _ O J hcop
  have h1 : (1 : R) ∈ J ⊔ conductorIdeal O := by rw [hcop]; trivial
  rw [Submodule.mem_sup] at h1
  rcases h1 with ⟨j, hj, b, hb, hjb⟩
  have hbO : b ∈ O := by simpa using hb 1
  have hjO : j ∈ O := by
    have : j = 1 - b := eq_sub_of_add_eq hjb
    rw [this]
    exact O.sub_mem O.one_mem hbO
  have hj_comap : (⟨j, hjO⟩ : O) ∈ Ideal.comap O.subtype J := hj
  have hb_cond : (⟨b, hbO⟩ : O) ∈ conductorSubIdeal O := hb
  have hsup : Ideal.comap O.subtype J ⊔ conductorSubIdeal O = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = x * ⟨j, hjO⟩ + x * ⟨b, hbO⟩ := by
      apply Subtype.ext
      change (x : R) = (x : R) * j + (x : R) * b
      rw [← mul_add, hjb, mul_one]
    rw [hx]
    exact Submodule.add_mem_sup (Ideal.mul_mem_left _ x hj_comap)
      (Ideal.mul_mem_left _ x hb_cond)
  have hmap : Ideal.map O.subtype (Ideal.comap O.subtype J) = J := by
    apply le_antisymm Ideal.map_comap_le
    intro x hx
    have hxbO : x * b ∈ O := by
      have := hb x
      rwa [mul_comm] at this
    have hxbJ : x * b ∈ J := Ideal.mul_mem_right b J hx
    have hxb_map : x * b ∈ Ideal.map O.subtype (Ideal.comap O.subtype J) :=
      Ideal.mem_map_of_mem O.subtype (x := ⟨x * b, hxbO⟩) hxbJ
    have hxj_map : x * j ∈ Ideal.map O.subtype (Ideal.comap O.subtype J) :=
      Ideal.mul_mem_left _ x (Ideal.mem_map_of_mem O.subtype hj_comap)
    have hx_eq : x = x * j + x * b := by rw [← mul_add, hjb, mul_one]
    rw [hx_eq]
    exact Ideal.add_mem _ hxj_map hxb_map
  exact ⟨hsup, hmap⟩

/-! ## Section 3: Part 4 — Unit-index divisibility via conductor quotients -/

private lemma part4_unit_index :
    ∀ (R : Type) [CommRing R] (O : Subring R),
      MonoidHom.ker (Units.map (Ideal.Quotient.mk (conductorIdeal O)).toMonoidHom) ≤
        unitSubgroup O ∧
      (Finite (R ⧸ conductorIdeal O)ˣ →
        (unitSubgroup O).FiniteIndex ∧
        (unitSubgroup O).index ∣ Nat.card (R ⧸ conductorIdeal O)ˣ) := by
  intro R _ O
  let φ : Rˣ →* (R ⧸ conductorIdeal O)ˣ :=
    Units.map (Ideal.Quotient.mk (conductorIdeal O)).toMonoidHom
  have hker_le : MonoidHom.ker φ ≤ unitSubgroup O := by
    intro u hu
    rw [MonoidHom.mem_ker] at hu
    have hu1 : Ideal.Quotient.mk (conductorIdeal O) (u : R) = 1 := congrArg Units.val hu
    have hu_inv_u : φ u⁻¹ = 1 := by rw [map_inv, hu, inv_one]
    have hu_inv : Ideal.Quotient.mk (conductorIdeal O) ((u⁻¹ : Rˣ) : R) = 1 :=
      congrArg Units.val hu_inv_u
    have hdiff1 : (u : R) - 1 ∈ conductorIdeal O :=
      Ideal.Quotient.eq.mp (by simpa using hu1)
    have hdiff2 : ((u⁻¹ : Rˣ) : R) - 1 ∈ conductorIdeal O :=
      Ideal.Quotient.eq.mp (by simpa using hu_inv)
    have hO1 : (u : R) ∈ O := by
      have h1 : (u : R) - 1 ∈ O := by simpa using hdiff1 1
      simpa using O.add_mem h1 O.one_mem
    have hO2 : ((u⁻¹ : Rˣ) : R) ∈ O := by
      have h2 : ((u⁻¹ : Rˣ) : R) - 1 ∈ O := by simpa using hdiff2 1
      simpa using O.add_mem h2 O.one_mem
    exact ⟨hO1, hO2⟩
  refine ⟨hker_le, fun _ => ?_⟩
  have hcard_ker : Nat.card (Rˣ ⧸ MonoidHom.ker φ) ∣ Nat.card (R ⧸ conductorIdeal O)ˣ := by
    let e := QuotientGroup.quotientKerEquivRange φ
    rw [Nat.card_congr e.toEquiv]
    exact Subgroup.card_subgroup_dvd_card φ.range
  have hfin_quot : Finite (Rˣ ⧸ MonoidHom.ker φ) :=
    Finite.of_injective _ (QuotientGroup.quotientKerEquivRange φ).toEquiv.injective
  have := hfin_quot
  have hfi_ker : (MonoidHom.ker φ).FiniteIndex :=
    Subgroup.finiteIndex_of_finite_quotient
  have hdvd_ker : (MonoidHom.ker φ).index ∣ Nat.card (R ⧸ conductorIdeal O)ˣ := by
    rw [Subgroup.index_eq_card]
    exact hcard_ker
  have hfi_unit : (unitSubgroup O).FiniteIndex :=
    Subgroup.finiteIndex_of_le hker_le
  have hdvd_unit : (unitSubgroup O).index ∣ Nat.card (R ⧸ conductorIdeal O)ˣ :=
    dvd_trans (Subgroup.index_dvd_of_le hker_le) hdvd_ker
  exact ⟨hfi_unit, hdvd_unit⟩

/-! ## Section 4: Part 5 — Multiplier ring stratification -/

private lemma part5_multiplier_ring :
    ∀ (R : Type) [CommRing R] (O : Subring R) (I : Ideal O),
      O ≤ multiplierRing O I ∧
      (∀ a : O, (∀ r : R, r * (a : R) = 0 → r = 0) →
        I = Ideal.span {a} → multiplierRing O I = O) := by
  intro R _ O I
  refine ⟨fun a ha x hx => ⟨⟨a, ha⟩ * x, I.mul_mem_left _ hx, rfl⟩, ?_⟩
  intro a hreg hspan
  apply le_antisymm _ (fun x hx y hy => ⟨⟨x, hx⟩ * y, I.mul_mem_left _ hy, rfl⟩)
  intro r hr
  have haI : a ∈ I := by rw [hspan]; exact Ideal.subset_span (Set.mem_singleton a)
  obtain ⟨y, hy, hry⟩ := hr a haI
  rw [hspan, Ideal.mem_span_singleton] at hy
  rcases hy with ⟨c, rfl⟩
  have hdiff : (r - (c : R)) * (a : R) = 0 := by
    calc (r - (c : R)) * (a : R) = r * (a : R) - (c : R) * (a : R) := sub_mul _ _ _
      _ = ((a * c : O) : R) - (c : R) * (a : R) := by rw [hry]
      _ = 0 := by change (a : R) * (c : R) - (c : R) * (a : R) = 0; ring
  have hrc : r = (c : R) := sub_eq_zero.mp (hreg _ hdiff)
  rw [hrc]
  exact c.2

/-! ## Section 5: Parts 6 & 7 — Non-maximal Eisenstein orders `ℤ[mω] ⊂ ℤ[ω]` -/

private lemma natCast_eisenstein (m : ℕ) : (m : EisensteinInt) = ⟨m, 0⟩ := by
  induction m with
  | zero => rfl
  | succ n ih =>
    rw [Nat.cast_succ, ih]
    exact congrArg₂ EisensteinInt.mk (by change (n : ℤ) + 1 = _; push_cast; ring)
      (by change (0 : ℤ) + 0 = 0; ring)

private lemma eisensteinOrder_index (m : ℕ) (_hm : 2 ≤ m) :
    (eisensteinOrder m).toAddSubgroup.index = m := by
  let f : EisensteinInt →+ ZMod m :=
    { toFun := fun a => (a.im : ZMod m)
      map_zero' := by change ((0 : ℤ) : ZMod m) = 0; simp
      map_add' := fun a b => by change ((a.im + b.im : ℤ) : ZMod m) = _; push_cast; rfl }
  have hker : f.ker = (eisensteinOrder m).toAddSubgroup := by
    ext a
    rw [AddMonoidHom.mem_ker]
    change (a.im : ZMod m) = 0 ↔ (m : ℤ) ∣ a.im
    exact ZMod.intCast_zmod_eq_zero_iff_dvd a.im m
  have hsurj : Function.Surjective f := by
    intro z
    have hm0 : m ≠ 0 := by omega
    have : NeZero m := ⟨hm0⟩
    refine ⟨⟨0, z.val⟩, ?_⟩
    change ((z.val : ℤ) : ZMod m) = z
    simp
  let e := QuotientAddGroup.quotientKerEquivOfSurjective f hsurj
  have hcard : Nat.card (EisensteinInt ⧸ (eisensteinOrder m).toAddSubgroup) = m := by
    rw [← hker, Nat.card_congr e.toEquiv, Nat.card_zmod]
  rw [AddSubgroup.index_eq_card, hcard]

private lemma eisensteinOrder_conductor (m : ℕ) :
    conductorIdeal (eisensteinOrder m) = Ideal.span {(m : EisensteinInt)} := by
  ext a
  rw [Ideal.mem_span_singleton]
  constructor
  · intro ha
    have him : (m : ℤ) ∣ a.im := ha 1 |>.elim fun k hk => ⟨k, by simpa using hk⟩
    have ha_om : a * ⟨0, 1⟩ ∈ eisensteinOrder m := ha ⟨0, 1⟩
    rcases him with ⟨kim, hkim⟩
    rcases ha_om with ⟨kdiff, hkdiff⟩
    have hre_div : (m : ℤ) ∣ a.re := by
      have h1 : (a * ⟨0, 1⟩).im = a.re - a.im := by
        change a.re * 1 + a.im * 0 - a.im * 1 = a.re - a.im
        ring
      rw [h1] at hkdiff
      have hdiff : (m : ℤ) ∣ a.re - a.im := ⟨kdiff, hkdiff⟩
      simpa using dvd_add hdiff ⟨kim, hkim⟩
    rcases hre_div with ⟨kre, hkre⟩
    refine ⟨⟨kre, kim⟩, ?_⟩
    rw [natCast_eisenstein]
    refine congrArg₂ EisensteinInt.mk ?_ ?_
    · change a.re = (m : ℤ) * kre - 0 * kim
      rw [hkre]; ring
    · change a.im = (m : ℤ) * kim + 0 * kre - 0 * kim
      rw [hkim]; ring
  · rintro ⟨b, rfl⟩ r
    rw [mul_assoc, natCast_eisenstein]
    have him : (({ re := (m : ℤ), im := 0 } : EisensteinInt) * (b * r)).im =
        (m : ℤ) * (b * r).im := by
      change (m : ℤ) * (b * r).im + 0 * (b * r).re - 0 * (b * r).im = (m : ℤ) * (b * r).im
      ring
    exact ⟨(b * r).im, him⟩

private lemma eisensteinOrder_quot_card (m : ℕ) (hm : 2 ≤ m) :
    Nat.card (eisensteinOrder m ⧸ conductorSubIdeal (eisensteinOrder m)) = m := by
  let O := eisensteinOrder m
  let c := conductorSubIdeal O
  let f : O →+* ZMod m :=
    { toFun := fun a => (a.1.re : ZMod m)
      map_one' := by change ((1 : ℤ) : ZMod m) = 1; simp
      map_mul' := fun a b => by
        rcases a.2 with ⟨ka, hka⟩
        rcases b.2 with ⟨kb, hkb⟩
        change (((a.1.re * b.1.re - a.1.im * b.1.im : ℤ) : ZMod m)) =
          (a.1.re : ZMod m) * (b.1.re : ZMod m)
        rw [hka, hkb]
        push_cast
        simp only [CharP.cast_eq_zero, zero_mul, sub_zero]
      map_zero' := by change ((0 : ℤ) : ZMod m) = 0; simp
      map_add' := fun a b => by
        change (((a.1.re + b.1.re : ℤ) : ZMod m)) = (a.1.re : ZMod m) + (b.1.re : ZMod m)
        push_cast; rfl }
  have hker : RingHom.ker f = c := by
    ext a
    rw [RingHom.mem_ker]
    change (a.1.re : ZMod m) = 0 ↔ a.1 ∈ conductorIdeal O
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, eisensteinOrder_conductor, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨kre, hkre⟩
      rcases a.2 with ⟨kim, hkim⟩
      refine ⟨⟨kre, kim⟩, ?_⟩
      rw [natCast_eisenstein]
      refine congrArg₂ EisensteinInt.mk ?_ ?_
      · change a.1.re = (m : ℤ) * kre - 0 * kim; rw [hkre]; ring
      · change a.1.im = (m : ℤ) * kim + 0 * kre - 0 * kim; rw [hkim]; ring
    · rintro ⟨b, hb⟩
      rw [natCast_eisenstein] at hb
      have hre := congrArg EisensteinInt.re hb
      change a.1.re = (m : ℤ) * b.re - 0 * b.im at hre
      exact ⟨b.re, by rw [hre]; ring⟩
  have hsurj : Function.Surjective f := by
    intro z
    have hm0 : m ≠ 0 := by omega
    have : NeZero m := ⟨hm0⟩
    refine ⟨⟨⟨z.val, 0⟩, ⟨0, by change (0 : ℤ) = (m : ℤ) * 0; ring⟩⟩, ?_⟩
    change ((z.val : ℤ) : ZMod m) = z
    simp
  have hcard : Nat.card (O ⧸ c) = Nat.card (ZMod m) := by
    rw [← hker]
    exact Nat.card_congr (RingHom.quotientKerEquivOfSurjective hsurj).toEquiv
  rw [hcard, Nat.card_zmod]

private lemma part6_eisenstein_family :
    ∀ m : ℕ, 2 ≤ m →
      (eisensteinOrder m).toAddSubgroup.index = m ∧
      conductorIdeal (eisensteinOrder m) = Ideal.span {(m : EisensteinInt)} ∧
      Nat.card (eisensteinOrder m ⧸ conductorSubIdeal (eisensteinOrder m)) = m ∧
      multiplierRing (eisensteinOrder m) (conductorSubIdeal (eisensteinOrder m)) = ⊤ ∧
      multiplierRing (eisensteinOrder m) (conductorSubIdeal (eisensteinOrder m)) ≠
        eisensteinOrder m := by
  intro m hm
  have hidx := eisensteinOrder_index m hm
  have hcond := eisensteinOrder_conductor m
  have hqcard := eisensteinOrder_quot_card m hm
  have hmult : multiplierRing (eisensteinOrder m) (conductorSubIdeal (eisensteinOrder m)) = ⊤ := by
    rw [eq_top_iff]
    intro r _ x hx
    have hrx_cond : r * (x : EisensteinInt) ∈ conductorIdeal (eisensteinOrder m) :=
      Ideal.mul_mem_left _ r hx
    have hrx_O : r * (x : EisensteinInt) ∈ eisensteinOrder m := by
      simpa using hrx_cond 1
    exact ⟨⟨r * (x : EisensteinInt), hrx_O⟩, hrx_cond, rfl⟩
  have hne : multiplierRing (eisensteinOrder m) (conductorSubIdeal (eisensteinOrder m)) ≠
      eisensteinOrder m := by
    rw [hmult]
    intro htop
    have hmem : (⟨0, 1⟩ : EisensteinInt) ∈ eisensteinOrder m := by
      rw [← htop]; trivial
    rcases hmem with ⟨k, hk⟩
    change (1 : ℤ) = (m : ℤ) * k at hk
    have hdvd : (m : ℤ) ∣ 1 := ⟨k, hk⟩
    have hm1 : (m : ℤ) ≤ 1 := Int.le_of_dvd (by omega) hdvd
    omega
  exact ⟨hidx, hcond, hqcard, hmult, hne⟩

private lemma part7_eisenstein_two :
    (unitSubgroup (eisensteinOrder 2)).index = 3 ∧
    Nat.card (EisensteinInt ⧸ conductorIdeal (eisensteinOrder 2))ˣ = 3 ∧
    Nat.card (eisensteinOrder 2 ⧸ conductorSubIdeal (eisensteinOrder 2))ˣ = 1 := by
  let O₂ := eisensteinOrder 2
  let c₂ := conductorSubIdeal O₂
  -- 1. Nat.card (O₂ ⧸ c₂)ˣ = 1 via O₂ ⧸ c₂ ≃+* ZMod 2
  have hO2_units : Nat.card (O₂ ⧸ c₂)ˣ = 1 := by
    let f : O₂ →+* ZMod 2 :=
      { toFun := fun a => (a.1.re : ZMod 2)
        map_one' := by change ((1 : ℤ) : ZMod 2) = 1; simp
        map_mul' := fun a b => by
          rcases a.2 with ⟨ka, hka⟩
          rcases b.2 with ⟨kb, hkb⟩
          change (((a.1.re * b.1.re - a.1.im * b.1.im : ℤ) : ZMod 2)) =
            (a.1.re : ZMod 2) * (b.1.re : ZMod 2)
          rw [hka, hkb]; push_cast
          have h2 : (2 : ZMod 2) = 0 := rfl
          rw [h2]
          ring
        map_zero' := by change ((0 : ℤ) : ZMod 2) = 0; simp
        map_add' := fun a b => by
          change (((a.1.re + b.1.re : ℤ) : ZMod 2)) = (a.1.re : ZMod 2) + (b.1.re : ZMod 2)
          push_cast; rfl }
    have hker : RingHom.ker f = c₂ := by
      ext a
      rw [RingHom.mem_ker]
      change (a.1.re : ZMod 2) = 0 ↔ a.1 ∈ conductorIdeal O₂
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd, eisensteinOrder_conductor, Ideal.mem_span_singleton]
      constructor
      · rintro ⟨kre, hkre⟩
        rcases a.2 with ⟨kim, hkim⟩
        refine ⟨⟨kre, kim⟩, ?_⟩
        rw [natCast_eisenstein]
        refine congrArg₂ EisensteinInt.mk ?_ ?_
        · change a.1.re = (2 : ℤ) * kre - 0 * kim; rw [hkre]; ring
        · change a.1.im = (2 : ℤ) * kim + 0 * kre - 0 * kim; rw [hkim]; ring
      · rintro ⟨b, hb⟩
        rw [natCast_eisenstein] at hb
        have hre := congrArg EisensteinInt.re hb
        change a.1.re = (2 : ℤ) * b.re - 0 * b.im at hre
        exact ⟨b.re, by rw [hre]; ring⟩
    have hsurj : Function.Surjective f := by
      intro z
      refine ⟨⟨⟨z.val, 0⟩, ⟨0, by change (0 : ℤ) = (2 : ℕ) * 0; ring⟩⟩, ?_⟩
      change ((z.val : ℤ) : ZMod 2) = z
      simp
    let e := RingHom.quotientKerEquivOfSurjective hsurj
    have hcard_u : Nat.card (O₂ ⧸ c₂)ˣ = Nat.card (ZMod 2)ˣ := by
      rw [← hker]
      exact Nat.card_congr (Units.mapEquiv e).toEquiv
    rw [hcard_u]
    have huniq : ∀ u : (ZMod 2)ˣ, u = 1 := by decide
    exact Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b => by rw [huniq a, huniq b]⟩, ⟨1⟩⟩
  -- 2. Equivalence EisensteinInt ⧸ conductorIdeal O₂ ≃ ZMod 2 × ZMod 2
  let qMap : EisensteinInt →+ ZMod 2 × ZMod 2 :=
    { toFun := fun a => ((a.re : ZMod 2), (a.im : ZMod 2))
      map_zero' := by change (((0 : ℤ) : ZMod 2), ((0 : ℤ) : ZMod 2)) = (0, 0); simp
      map_add' := fun a b => by
        ext <;> change ((_ + _ : ℤ) : ZMod 2) = _ <;> push_cast <;> rfl }
  have hqKer : qMap.ker = (conductorIdeal O₂).toAddSubgroup := by
    ext a
    rw [AddMonoidHom.mem_ker]
    change ((a.re : ZMod 2), (a.im : ZMod 2)) = (0, 0) ↔ a ∈ conductorIdeal O₂
    rw [Prod.mk.injEq, ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd,
      eisensteinOrder_conductor, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨⟨kre, hkre⟩, ⟨kim, hkim⟩⟩
      refine ⟨⟨kre, kim⟩, ?_⟩
      rw [natCast_eisenstein]
      refine congrArg₂ EisensteinInt.mk ?_ ?_
      · change a.re = (2 : ℤ) * kre - 0 * kim; rw [hkre]; ring
      · change a.im = (2 : ℤ) * kim + 0 * kre - 0 * kim; rw [hkim]; ring
    · rintro ⟨b, hb⟩
      rw [natCast_eisenstein] at hb
      have hre := congrArg EisensteinInt.re hb
      have him := congrArg EisensteinInt.im hb
      change a.re = (2 : ℤ) * b.re - 0 * b.im at hre
      change a.im = (2 : ℤ) * b.im + 0 * b.re - 0 * b.im at him
      exact ⟨⟨b.re, by rw [hre]; ring⟩, ⟨b.im, by rw [him]; ring⟩⟩
  let eQuot : (EisensteinInt ⧸ conductorIdeal O₂) ≃+ ZMod 2 × ZMod 2 :=
    { toFun := QuotientAddGroup.lift (conductorIdeal O₂).toAddSubgroup qMap
        (fun a ha => by rw [← hqKer] at ha; exact ha)
      invFun := fun p => Ideal.Quotient.mk (conductorIdeal O₂) ⟨p.1.val, p.2.val⟩
      map_add' := fun x y => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        exact map_add qMap a b
      left_inv := fun x => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        change Ideal.Quotient.mk (conductorIdeal O₂)
          ⟨((a.re : ZMod 2)).val, ((a.im : ZMod 2)).val⟩ =
          Ideal.Quotient.mk (conductorIdeal O₂) a
        rw [Ideal.Quotient.eq]
        have ha : (⟨((a.re : ZMod 2)).val, ((a.im : ZMod 2)).val⟩ : EisensteinInt) - a ∈
            conductorIdeal O₂ := by
          change (⟨((a.re : ZMod 2)).val, ((a.im : ZMod 2)).val⟩ : EisensteinInt) - a ∈
            (conductorIdeal O₂).toAddSubgroup
          rw [← hqKer, AddMonoidHom.mem_ker]
          change qMap (⟨((a.re : ZMod 2)).val, ((a.im : ZMod 2)).val⟩ - a) = (0, 0)
          ext <;> change ((_ - _ : ℤ) : ZMod 2) = 0 <;> push_cast <;> simp
        exact ha
      right_inv := fun ⟨z₁, z₂⟩ => by
        change qMap ⟨z₁.val, z₂.val⟩ = (z₁, z₂)
        ext <;> simp [qMap] }
  have : Nontrivial (EisensteinInt ⧸ conductorIdeal O₂) := eQuot.symm.injective.nontrivial
  let ω : EisensteinInt := ⟨0, 1⟩
  let ω_inv : EisensteinInt := ⟨-1, -1⟩
  have hω_mul : ω * ω_inv = 1 := congrArg₂ EisensteinInt.mk (by ring) (by ring)
  have hω1_mul : (1 + ω) * (-ω) = 1 := by
    refine congrArg₂ EisensteinInt.mk ?_ ?_
    · change (1 + 0 : ℤ) * (-0) - (0 + 1) * (-1) = 1; ring
    · change (1 + 0 : ℤ) * (-1) + (0 + 1) * (-0) - (0 + 1) * (-1) = 0; ring
  let uω : EisensteinIntˣ := ⟨ω, ω_inv, hω_mul, by rw [mul_comm, hω_mul]⟩
  let uω1 : EisensteinIntˣ := ⟨1 + ω, -ω, hω1_mul, by rw [mul_comm, hω1_mul]⟩
  let ψ : EisensteinIntˣ →* (EisensteinInt ⧸ conductorIdeal O₂)ˣ :=
    Units.map (Ideal.Quotient.mk (conductorIdeal O₂)).toMonoidHom
  have hcases_all : ∀ p : ZMod 2 × ZMod 2, p ≠ (0, 0) →
      p = (1, 0) ∨ p = (0, 1) ∨ p = (1, 1) := by decide
  have hψ_surj : Function.Surjective ψ := by
    intro u
    have hu_ne : (u : EisensteinInt ⧸ conductorIdeal O₂) ≠ 0 := u.ne_zero
    let p := eQuot (u : EisensteinInt ⧸ conductorIdeal O₂)
    have hp_ne : p ≠ (0, 0) := by
      intro h0
      apply hu_ne
      exact eQuot.injective (by rw [map_zero]; exact h0)
    rcases hcases_all p hp_ne with hp | hp | hp
    · refine ⟨1, Units.ext ?_⟩
      apply eQuot.injective
      change eQuot (Ideal.Quotient.mk _ 1) = p
      rw [hp]; rfl
    · refine ⟨uω, Units.ext ?_⟩
      apply eQuot.injective
      change eQuot (Ideal.Quotient.mk _ ω) = p
      rw [hp]; rfl
    · refine ⟨uω1, Units.ext ?_⟩
      apply eQuot.injective
      change eQuot (Ideal.Quotient.mk _ (1 + ω)) = p
      rw [hp]; rfl
  have hU_card : Nat.card (EisensteinInt ⧸ conductorIdeal O₂)ˣ = 3 := by
    have hbij : Function.Bijective (fun u : (EisensteinInt ⧸ conductorIdeal O₂)ˣ =>
        (⟨eQuot (u : EisensteinInt ⧸ conductorIdeal O₂), by
          intro h0
          exact u.ne_zero (eQuot.injective (by rw [map_zero]; exact h0))⟩ :
          { p : ZMod 2 × ZMod 2 // p ≠ (0, 0) })) := by
      constructor
      · intro u₁ u₂ h
        ext1
        exact eQuot.injective (Subtype.mk.inj h)
      · rintro ⟨p, hp⟩
        rcases hcases_all p hp with rfl | rfl | rfl
        · refine ⟨ψ 1, Subtype.ext ?_⟩
          change eQuot (Ideal.Quotient.mk _ 1) = (1, 0); rfl
        · refine ⟨ψ uω, Subtype.ext ?_⟩
          change eQuot (Ideal.Quotient.mk _ ω) = (0, 1); rfl
        · refine ⟨ψ uω1, Subtype.ext ?_⟩
          change eQuot (Ideal.Quotient.mk _ (1 + ω)) = (1, 1); rfl
    rw [Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_eq_fintype_card]
    decide
  have hker_eq : MonoidHom.ker ψ = unitSubgroup O₂ := by
    apply le_antisymm
    · exact (part4_unit_index EisensteinInt O₂).1
    · intro u hu
      rw [MonoidHom.mem_ker]
      ext1
      apply eQuot.injective
      change eQuot (Ideal.Quotient.mk _ (u : EisensteinInt)) = eQuot 1
      change qMap (u : EisensteinInt) = (1, 0)
      rcases hu.1 with ⟨kim, hkim⟩
      have hmul := congrArg EisensteinInt.re u.val_inv
      change (u : EisensteinInt).re * ((u⁻¹ : EisensteinIntˣ) : EisensteinInt).re -
        (u : EisensteinInt).im * ((u⁻¹ : EisensteinIntˣ) : EisensteinInt).im = 1 at hmul
      have hz2 : ((u : EisensteinInt).re : ZMod 2) *
          (((u⁻¹ : EisensteinIntˣ) : EisensteinInt).re : ZMod 2) = 1 := by
        have hcon := congrArg (fun z : ℤ => (z : ZMod 2)) hmul
        rw [hkim] at hcon
        push_cast at hcon
        have h2 : (2 : ZMod 2) = 0 := rfl
        rw [h2] at hcon
        simpa using hcon
      have hz_eq : ∀ x y : ZMod 2, x * y = 1 → x = 1 := by decide
      ext
      · exact hz_eq _ _ hz2
      · change ((u : EisensteinInt).im : ZMod 2) = 0
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact ⟨kim, hkim⟩
  have hidx_unit : (unitSubgroup O₂).index = 3 := by
    rw [← hker_eq, Subgroup.index_eq_card]
    let e := QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj
    rw [Nat.card_congr e.toEquiv, hU_card]
  exact ⟨hidx_unit, hU_card, hO2_units⟩

end OMA.P_mo_297737

theorem OMA.solution : type_of% @OMA.S_mo_297737.main :=
  ⟨OMA.P_mo_297737.part1_conductor_index,
   OMA.P_mo_297737.part2_coprime_map,
   OMA.P_mo_297737.part3_coprime_comap,
   OMA.P_mo_297737.part4_unit_index,
   OMA.P_mo_297737.part5_multiplier_ring,
   OMA.P_mo_297737.part6_eisenstein_family,
   OMA.P_mo_297737.part7_eisenstein_two⟩
