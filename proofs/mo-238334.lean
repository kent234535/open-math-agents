import OMAStatements.S_mo_238334

/-!
# Proof for MathOverflow mo-238334: Localization in equivariant cohomology theory for groups other than (p-)tori
-/

namespace OMA.P_mo_238334

open OMA.S_mo_238334

private theorem part1_localization_iso
    {R H_rel H_X H_F H_rel' : Type} [CommRing R]
    [AddCommGroup H_rel] [Module R H_rel]
    [AddCommGroup H_X] [Module R H_X]
    [AddCommGroup H_F] [Module R H_F]
    [AddCommGroup H_rel'] [Module R H_rel']
    (S : Submonoid R)
    (j : H_rel →ₗ[R] H_X) (iStar : H_X →ₗ[R] H_F) (δ : H_F →ₗ[R] H_rel')
    (hexact₁ : ∀ x : H_X, iStar x = 0 ↔ ∃ u : H_rel, j u = x)
    (hexact₂ : ∀ y : H_F, δ y = 0 ↔ ∃ x : H_X, iStar x = y)
    (hloc₁ : isLocZero (M := H_rel) S)
    (hloc₂ : isLocZero (M := H_rel') S) :
    (∀ a b : H_X × S, locRel S a b → locRel S (locMap S iStar a) (locMap S iStar b)) ∧
    (∀ a b : H_X × S, locRel S (locMap S iStar a) (locMap S iStar b) → locRel S a b) ∧
    (∀ y : H_F × S, ∃ x : H_X × S, locRel S (locMap S iStar x) y) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro a b ⟨t, ht⟩
    refine ⟨t, ?_⟩
    dsimp only [locMap]
    calc (t : R) • ((b.2 : R) • iStar a.1 - (a.2 : R) • iStar b.1)
        = iStar ((t : R) • ((b.2 : R) • a.1 - (a.2 : R) • b.1)) := by
            rw [map_smul, map_sub, map_smul, map_smul]
      _ = iStar 0 := by rw [ht]
      _ = 0 := map_zero iStar
  · rintro a b ⟨t, ht⟩
    dsimp only [locMap] at ht
    have hi0 : iStar ((t : R) • ((b.2 : R) • a.1 - (a.2 : R) • b.1)) = 0 := by
      rw [map_smul, map_sub, map_smul, map_smul]
      exact ht
    obtain ⟨u, hu⟩ := (hexact₁ _).mp hi0
    obtain ⟨s, hs⟩ := hloc₁ u
    refine ⟨s * t, ?_⟩
    calc ((s * t : S) : R) • ((b.2 : R) • a.1 - (a.2 : R) • b.1)
        = (s : R) • ((t : R) • ((b.2 : R) • a.1 - (a.2 : R) • b.1)) := by
            rw [Submonoid.coe_mul, mul_smul]
      _ = (s : R) • j u := by rw [hu]
      _ = j ((s : R) • u) := (map_smul j (s : R) u).symm
      _ = j 0 := by rw [hs]
      _ = 0 := map_zero j
  · rintro ⟨m, s⟩
    obtain ⟨t, ht⟩ := hloc₂ (δ m)
    have hδ0 : δ ((t : R) • m) = 0 := by
      rw [map_smul]
      exact ht
    obtain ⟨x₀, hx₀⟩ := (hexact₂ _).mp hδ0
    refine ⟨(x₀, t * s), 1, ?_⟩
    dsimp only [locMap]
    rw [hx₀, Submonoid.coe_mul, smul_smul, mul_comm (s : R) (t : R), sub_self, smul_zero]

private theorem not_dvd_one_of_two_le {p : ℕ} (hp : 2 ≤ p) : ¬ ((p : ℤ) ∣ 1) := by
  rintro ⟨k, hk⟩
  have hnat : p * k.natAbs = 1 := by
    have h := congrArg Int.natAbs hk.symm
    simpa [Int.natAbs_mul] using h
  have hdvd : p ∣ 1 := ⟨k.natAbs, hnat.symm⟩
  have hle : p ≤ 1 := Nat.le_of_dvd (Nat.succ_pos 0) hdvd
  omega

private theorem part2_zp_zero_divisors (p : ℕ) (hp : 2 ≤ p) :
    ¬ zpRel p (Polynomial.C (p : ℤ)) 0 ∧
    ¬ zpRel p Polynomial.X 0 ∧
    zpRel p (Polynomial.C (p : ℤ) * Polynomial.X) 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h0 := h.1
    simp only [Polynomial.coeff_C_zero, Polynomial.coeff_zero] at h0
    omega
  · intro h
    have h1 := h.2 1 (le_refl 1)
    simp only [Polynomial.coeff_X_one, Polynomial.coeff_zero, sub_zero] at h1
    exact not_dvd_one_of_two_le hp h1
  · refine ⟨?_, ?_⟩
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_zero, Polynomial.coeff_zero, mul_zero]
    · intro n _
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_zero, sub_zero]
      exact ⟨Polynomial.X.coeff n, rfl⟩

private theorem part3_zp_aug_and_powers (p : ℕ) (hp : 2 ≤ p) :
    (∀ s : Polynomial ℤ, s.coeff 0 = 0 → zpRel p (Polynomial.C (p : ℤ) * s) 0) ∧
    (∀ k : ℕ, ¬ zpRel p (Polynomial.X ^ k) 0) := by
  constructor
  · intro s hs0
    refine ⟨?_, ?_⟩
    · rw [Polynomial.coeff_C_mul, hs0, Polynomial.coeff_zero, mul_zero]
    · intro n _
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_zero, sub_zero]
      exact ⟨s.coeff n, rfl⟩
  · intro k h
    cases k with
    | zero =>
      have h0 := h.1
      simp only [pow_zero, Polynomial.coeff_one_zero, Polynomial.coeff_zero] at h0
      exact one_ne_zero h0
    | succ k' =>
      have hk := h.2 (k' + 1) (Nat.succ_le_succ (Nat.zero_le k'))
      simp only [Polynomial.coeff_X_pow_self, Polynomial.coeff_zero, sub_zero] at hk
      exact not_dvd_one_of_two_le hp hk

private theorem isLocZero_of_zero_mem {R : Type} [CommRing R] (S : Submonoid R)
    (h0S : (0 : R) ∈ S) {M : Type} [AddCommGroup M] [Module R M] :
    isLocZero (M := M) S := by
  intro m
  exact ⟨⟨0, h0S⟩, zero_smul R m⟩

private theorem part4_mixed_torsion_collapse
    {R : Type} [CommRing R] (p q : ℕ) (a b : ℤ)
    (hcoprime : a * (p : ℤ) + b * (q : ℤ) = 1)
    (x y : R) (hpx : (p : R) * x = 0) (hqy : (q : R) * y = 0)
    (S : Submonoid R)
    (hxS : ∃ r₁ : R, r₁ * x ∈ S) (hyS : ∃ r₂ : R, r₂ * y ∈ S) :
    (0 : R) ∈ S ∧
    ∀ {M : Type} [AddCommGroup M] [Module R M], isLocZero (M := M) S := by
  obtain ⟨r₁, hr₁⟩ := hxS
  obtain ⟨r₂, hr₂⟩ := hyS
  have hprodS : (r₁ * x) * (r₂ * y) ∈ S := S.mul_mem hr₁ hr₂
  have hp_kill : (p : R) * ((r₁ * x) * (r₂ * y)) = 0 := by
    calc (p : R) * ((r₁ * x) * (r₂ * y))
        = r₁ * ((p : R) * x) * (r₂ * y) := by ac_rfl
      _ = 0 := by rw [hpx, mul_zero, zero_mul]
  have hq_kill : (q : R) * ((r₁ * x) * (r₂ * y)) = 0 := by
    calc (q : R) * ((r₁ * x) * (r₂ * y))
        = (r₁ * x) * (r₂ * ((q : R) * y)) := by ac_rfl
      _ = 0 := by rw [hqy, mul_zero, mul_zero]
  have hcast : (a : R) * (p : R) + (b : R) * (q : R) = 1 := by
    have h := congrArg (Int.cast (R := R)) hcoprime
    simpa [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one] using h
  have hzero : (r₁ * x) * (r₂ * y) = 0 := by
    calc (r₁ * x) * (r₂ * y)
        = 1 * ((r₁ * x) * (r₂ * y)) := (one_mul _).symm
      _ = ((a : R) * (p : R) + (b : R) * (q : R)) * ((r₁ * x) * (r₂ * y)) := by rw [hcast]
      _ = (a : R) * ((p : R) * ((r₁ * x) * (r₂ * y))) +
          (b : R) * ((q : R) * ((r₁ * x) * (r₂ * y))) := by
            rw [add_mul, mul_assoc (a : R), mul_assoc (b : R)]
      _ = 0 := by rw [hp_kill, hq_kill, mul_zero, mul_zero, add_zero]
  have h0S : (0 : R) ∈ S := by
    rw [← hzero]
    exact hprodS
  exact ⟨h0S, fun {M} _ _ => isLocZero_of_zero_mem S h0S⟩

private theorem part5_rational_collapse
    {R : Type} [CommRing R] (p : ℕ) (u : R) (hpu : u * (p : R) = 1)
    (x : R) (hpx : (p : R) * x = 0)
    (S : Submonoid R) (hxS : ∃ r : R, r * x ∈ S) :
    x = 0 ∧ (0 : R) ∈ S ∧
    ∀ {M : Type} [AddCommGroup M] [Module R M], isLocZero (M := M) S := by
  have hx0 : x = 0 := by
    calc x = 1 * x := (one_mul x).symm
      _ = (u * (p : R)) * x := by rw [hpu]
      _ = u * ((p : R) * x) := mul_assoc u (p : R) x
      _ = 0 := by rw [hpx, mul_zero]
  obtain ⟨r, hr⟩ := hxS
  have h0S : (0 : R) ∈ S := by
    rw [hx0, mul_zero] at hr
    exact hr
  exact ⟨hx0, h0S, fun {M} _ _ => isLocZero_of_zero_mem S h0S⟩

private theorem main_proved : type_of% @OMA.S_mo_238334.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R H_rel H_X H_F H_rel' _ _ _ _ _ _ _ _ _ S j iStar δ hexact₁ hexact₂ hloc₁ hloc₂
    exact part1_localization_iso S j iStar δ hexact₁ hexact₂ hloc₁ hloc₂
  · intro p hp
    exact part2_zp_zero_divisors p hp
  · intro p hp
    exact part3_zp_aug_and_powers p hp
  · intro R _ p q a b hcoprime x y hpx hqy S hxS hyS
    exact part4_mixed_torsion_collapse p q a b hcoprime x y hpx hqy S hxS hyS
  · intro R _ p u hpu x hpx S hxS
    exact part5_rational_collapse p u hpu x hpx S hxS

end OMA.P_mo_238334

theorem OMA.solution : type_of% @OMA.S_mo_238334.main :=
  OMA.P_mo_238334.main_proved
