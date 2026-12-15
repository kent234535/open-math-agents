import OMAStatements.S_mo_300649

namespace OMA.P_mo_300649

section CharacteristicHelpers

private lemma two_ne_zero_of_mod_four_eq_three {k : Type*} [Field k] {p : ℕ}
    [CharP k p] (hp : p % 4 = 3) : (2 : k) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff k p 2).mp (by simpa using h)
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

private lemma four_ne_zero_of_mod_four_eq_three {k : Type*} [Field k] {p : ℕ}
    [CharP k p] (hp : p % 4 = 3) : (4 : k) ≠ 0 := by
  have h2 : (2 : k) ≠ 0 := two_ne_zero_of_mod_four_eq_three hp
  have h4 : (4 : k) = 2 * 2 := by norm_num
  rw [h4]
  exact mul_ne_zero h2 h2

private lemma prime_ge_seven_of_mod_four_eq_three {p : ℕ} (hprime : Nat.Prime p)
    (hp : p % 4 = 3) (hp3 : p ≠ 3) : 7 ≤ p := by
  have h2 : 2 ≤ p := hprime.two_le
  omega

private lemma three_ne_zero_of_ge_seven {k : Type*} [Field k] {p : ℕ}
    [CharP k p] (hp7 : 7 ≤ p) : (3 : k) ≠ 0 := by
  intro h
  have hdvd : p ∣ 3 := (CharP.cast_eq_zero_iff k p 3).mp (by simpa using h)
  have hle : p ≤ 3 := Nat.le_of_dvd (by decide) hdvd
  omega

private lemma five_ne_zero_of_ge_seven {k : Type*} [Field k] {p : ℕ}
    [CharP k p] (hp7 : 7 ≤ p) : (5 : k) ≠ 0 := by
  intro h
  have hdvd : p ∣ 5 := (CharP.cast_eq_zero_iff k p 5).mp (by simpa using h)
  have hle : p ≤ 5 := Nat.le_of_dvd (by decide) hdvd
  omega

private lemma exists_pow_eq {k : Type*} [Field k] [IsAlgClosed k]
    (n : ℕ) (hn : 1 ≤ n) (c : k) : ∃ r : k, r ^ n = c := by
  let f : Polynomial k := Polynomial.X ^ n - Polynomial.C c
  have hnd : f.natDegree = n := Polynomial.natDegree_X_pow_sub_C
  have hf0 : f ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hnd
    omega
  have hdeg : f.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hf0, hnd]
    intro h0
    have : n = 0 := Nat.cast_eq_zero.mp h0
    omega
  rcases IsAlgClosed.exists_root f hdeg with ⟨r, hr⟩
  refine ⟨r, ?_⟩
  have hval : r ^ n - c = 0 := by
    simpa [f, Polynomial.IsRoot] using hr
  exact sub_eq_zero.mp hval

end CharacteristicHelpers

section Part1SmoothAndLines

private lemma part1 (k : Type*) [Field k] [IsAlgClosed k] (p : ℕ) [CharP k p]
    (hp : p % 4 = 3) :
    (∀ x y z t : k,
        (4 * x ^ 3 = 0 ∧ 4 * y ^ 3 = 0 ∧ 4 * z ^ 3 = 0 ∧ 4 * t ^ 3 = 0) ↔
          x = 0 ∧ y = 0 ∧ z = 0 ∧ t = 0) ∧
    (∃ ζ : Fin 4 ↪ k,
        (∀ a : Fin 4, ζ a ^ 4 = -1) ∧
        (∀ (a b : Fin 4) (s w : k),
          (ζ a * s) ^ 4 + s ^ 4 + (ζ b * w) ^ 4 + w ^ 4 = 0 ∧
          (ζ a * s) ^ 4 + (ζ b * w) ^ 4 + s ^ 4 + w ^ 4 = 0 ∧
          (ζ a * s) ^ 4 + (ζ b * w) ^ 4 + w ^ 4 + s ^ 4 = 0)) := by
  have h2 : (2 : k) ≠ 0 := two_ne_zero_of_mod_four_eq_three hp
  have h4 : (4 : k) ≠ 0 := four_ne_zero_of_mod_four_eq_three hp
  constructor
  · intro x y z t
    constructor
    · rintro ⟨hx, hy, hz, ht⟩
      have hcube : ∀ a : k, 4 * a ^ 3 = 0 → a = 0 := fun a ha => by
        have ha3 : a ^ 3 = 0 := (mul_eq_zero.mp ha).resolve_left h4
        exact eq_zero_of_pow_eq_zero ha3
      exact ⟨hcube x hx, hcube y hy, hcube z hz, hcube t ht⟩
    · rintro ⟨rfl, rfl, rfl, rfl⟩
      simp
  · rcases exists_pow_eq (k := k) 2 (by decide) (-1) with ⟨i, hi⟩
    rcases exists_pow_eq (k := k) 4 (by decide) (-1) with ⟨ζ₀, hζ₀⟩
    have hζ₀_ne : ζ₀ ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by decide)] at hζ₀
      exact one_ne_zero (neg_eq_zero.mp hζ₀.symm)
    have h1_ne_neg1 : (1 : k) ≠ -1 := by
      intro h
      have : (2 : k) = 0 := by linear_combination h
      exact h2 this
    have hi_ne_zero : i ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by decide)] at hi
      exact one_ne_zero (neg_eq_zero.mp hi.symm)
    have hi_ne_one : i ≠ 1 := by
      intro h
      rw [h, one_pow] at hi
      exact h1_ne_neg1 hi
    have hi_ne_neg1 : i ≠ -1 := by
      intro h
      rw [h] at hi
      have : (1 : k) = -1 := by linear_combination hi
      exact h1_ne_neg1 this
    have hi_ne_negi : i ≠ -i := by
      intro h
      have : (2 : k) * i = 0 := by linear_combination h
      exact (mul_ne_zero h2 hi_ne_zero) this
    let f : Fin 4 → k := fun a => i ^ a.val * ζ₀
    have hi3 : i ^ 3 = -i := by
      calc
        i ^ 3 = i ^ 2 * i := by ring
        _ = (-1) * i := by rw [hi]
        _ = -i := by ring
    have hinj : Function.Injective f := by
      intro a b hab
      have hpow_eq : i ^ a.val = i ^ b.val := mul_right_cancel₀ hζ₀_ne hab
      fin_cases a <;> fin_cases b <;> dsimp only at hpow_eq
      · rfl
      · exact absurd (by simpa using hpow_eq.symm) hi_ne_one
      · exact absurd (by simpa [hi] using hpow_eq) h1_ne_neg1
      · exact absurd (by rw [pow_zero, hi3] at hpow_eq; linear_combination hpow_eq) hi_ne_neg1
      · exact absurd (by simpa using hpow_eq) hi_ne_one
      · rfl
      · exact absurd (by simpa [hi] using hpow_eq) hi_ne_neg1
      · exact absurd (by rw [pow_one, hi3] at hpow_eq; exact hpow_eq) hi_ne_negi
      · exact absurd (by simpa [hi] using hpow_eq.symm) h1_ne_neg1
      · exact absurd (by simpa [hi] using hpow_eq.symm) hi_ne_neg1
      · rfl
      · exact absurd (by rw [hi, hi3] at hpow_eq; linear_combination hpow_eq) hi_ne_one
      · exact absurd (by rw [hi3, pow_zero] at hpow_eq; linear_combination -hpow_eq) hi_ne_neg1
      · exact absurd (by rw [hi3, pow_one] at hpow_eq; exact hpow_eq.symm) hi_ne_negi
      · exact absurd (by rw [hi3, hi] at hpow_eq; linear_combination -hpow_eq) hi_ne_one
      · rfl
    have hpow : ∀ a : Fin 4, f a ^ 4 = -1 := by
      intro a
      dsimp only [f]
      rw [mul_pow, ← pow_mul, mul_comm a.val 4, pow_mul, show i ^ 4 = (i ^ 2) ^ 2 by ring,
        hi, neg_one_sq, one_pow, one_mul, hζ₀]
    refine ⟨⟨f, hinj⟩, hpow, ?_⟩
    intro a b s w
    dsimp only [Function.Embedding.coeFn_mk]
    refine ⟨?_, ?_, ?_⟩
    · rw [mul_pow (f a), mul_pow (f b), hpow a, hpow b]; ring
    · rw [mul_pow (f a), mul_pow (f b), hpow a, hpow b]; ring
    · rw [mul_pow (f a), mul_pow (f b), hpow a, hpow b]; ring

end Part1SmoothAndLines

section Part2LinePencilFibration

private lemma j_eq_c4_cubed_div_delta {k : Type*} [Field k] (W : WeierstrassCurve k)
    (h : W.IsElliptic) : @WeierstrassCurve.j k _ W h = W.c₄ ^ 3 / W.Δ := by
  rw [WeierstrassCurve.j, div_eq_inv_mul]
  congr 1
  have hval : ((@WeierstrassCurve.Δ' k _ W h : kˣ) : k) = W.Δ :=
    @WeierstrassCurve.coe_Δ' k _ W h
  rw [← hval, Units.val_inv_eq_inv_val]

private lemma part2 (k : Type*) [Field k] [IsAlgClosed k] (p : ℕ) [Fact (Nat.Prime p)]
    [CharP k p] (hp : p % 4 = 3) (ζ : k) (hζ : ζ ^ 4 = -1) :
    let E : k → WeierstrassCurve k := fun u =>
      ⟨0, -12 * u ^ 6, 0, 48 * u ^ 3 * (u ^ 9 - u), -64 * (u ^ 9 - u) ^ 2⟩
    (∀ u y z t : k,
      let w : k := z - ζ * t
      let Y₁ : k := ζ * y + u * w / 2
      let T₁ : k := ζ * t + w / 2
      (ζ * y + u * w) ^ 4 + y ^ 4 + z ^ 4 + t ^ 4 =
        w * (4 * T₁ ^ 3 + T₁ * w ^ 2 + 4 * u * Y₁ ^ 3 + u ^ 3 * Y₁ * w ^ 2)) ∧
    (∀ u T₁ w : k,
      let s : k := T₁ + u ^ 3
      s ≠ 0 →
      4 * T₁ ^ 3 + T₁ * w ^ 2 + 4 * u + u ^ 3 * w ^ 2 = 0 →
      let X : k := 4 * (u ^ 9 - u) * s⁻¹
      let Y : k := 4 * (u ^ 9 - u) * w * s⁻¹
      Y ^ 2 = X ^ 3 + (E u).a₂ * X ^ 2 + (E u).a₄ * X + (E u).a₆) ∧
    (∀ u : k, (E u).Δ = -1769472 * u ^ 4 * (u ^ 8 - 1) ^ 2) ∧
    (p ≠ 3 →
      (∀ u : k, u ≠ 0 → u ^ 8 ≠ 1 →
        ∃ h : (E u).IsElliptic,
          @WeierstrassCurve.j k _ (E u) h = -6912 * u ^ 8 / (u ^ 8 - 1) ^ 2) ∧
      (∃ (u₁ u₂ : k) (h₁ : (E u₁).IsElliptic) (h₂ : (E u₂).IsElliptic),
        @WeierstrassCurve.j k _ (E u₁) h₁ ≠ @WeierstrassCurve.j k _ (E u₂) h₂)) ∧
    (p = 3 → ∀ u : k, (E u).Δ = 0) := by
  have h2 : (2 : k) ≠ 0 := two_ne_zero_of_mod_four_eq_three hp
  let E : k → WeierstrassCurve k := fun u =>
    ⟨0, -12 * u ^ 6, 0, 48 * u ^ 3 * (u ^ 9 - u), -64 * (u ^ 9 - u) ^ 2⟩
  have hΔ : ∀ u : k, (E u).Δ = -1769472 * u ^ 4 * (u ^ 8 - 1) ^ 2 := by
    intro u
    simp only [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  have hc4 : ∀ u : k, (E u).c₄ = 2304 * u ^ 4 := by
    intro u
    simp only [E, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    ring
  refine ⟨?_, ?_, hΔ, ?_, ?_⟩
  · intro u y z t
    dsimp only
    have hζ' : ζ ^ 4 + 1 = 0 := by linear_combination hζ
    field_simp [h2]
    linear_combination 8 * (y ^ 4 + t ^ 4) * hζ'
  · intro u T₁ w
    dsimp only [E]
    intro hs hcub
    field_simp [hs]
    linear_combination 16 * (u ^ 9 - u) ^ 2 * hcub
  · intro hp3
    have hp7 : 7 ≤ p := prime_ge_seven_of_mod_four_eq_three Fact.out hp hp3
    have h3 : (3 : k) ≠ 0 := three_ne_zero_of_ge_seven hp7
    have h5 : (5 : k) ≠ 0 := five_ne_zero_of_ge_seven hp7
    have h1769472 : (-1769472 : k) ≠ 0 := by
      have heq : (-1769472 : k) = -(2 ^ 16 * 3 ^ 3) := by norm_num
      rw [heq]
      exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 16 h2) (pow_ne_zero 3 h3))
    have hsmooth : ∀ u : k, u ≠ 0 → u ^ 8 ≠ 1 →
        ∃ h : (E u).IsElliptic,
          @WeierstrassCurve.j k _ (E u) h = -6912 * u ^ 8 / (u ^ 8 - 1) ^ 2 := by
      intro u hu hu8
      have hu8_sub : u ^ 8 - 1 ≠ 0 := sub_ne_zero.mpr hu8
      have hΔne : (E u).Δ ≠ 0 := by
        rw [hΔ u]
        exact mul_ne_zero (mul_ne_zero h1769472 (pow_ne_zero 4 hu)) (pow_ne_zero 2 hu8_sub)
      have hell : (E u).IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔne⟩
      refine ⟨hell, ?_⟩
      rw [j_eq_c4_cubed_div_delta (E u) hell, div_eq_iff hΔne, hc4 u, hΔ u]
      field_simp [hu8_sub]
      ring
    refine ⟨hsmooth, ?_⟩
    rcases exists_pow_eq (k := k) 8 (by decide) (2 : k) with ⟨u₁, hu₁⟩
    rcases exists_pow_eq (k := k) 8 (by decide) (3 : k) with ⟨u₂, hu₂⟩
    have hu₁_ne : u₁ ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by decide)] at hu₁
      exact h2 hu₁.symm
    have hu₂_ne : u₂ ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by decide)] at hu₂
      exact h3 hu₂.symm
    have hu₁_8 : u₁ ^ 8 ≠ 1 := by
      rw [hu₁]
      intro h
      have : (1 : k) = 0 := by linear_combination h
      exact one_ne_zero this
    have hu₂_8 : u₂ ^ 8 ≠ 1 := by
      rw [hu₂]
      intro h
      have : (2 : k) = 0 := by linear_combination h
      exact h2 this
    rcases hsmooth u₁ hu₁_ne hu₁_8 with ⟨h₁, hj₁⟩
    rcases hsmooth u₂ hu₂_ne hu₂_8 with ⟨h₂, hj₂⟩
    refine ⟨u₁, u₂, h₁, h₂, ?_⟩
    rw [hj₁, hj₂, hu₁, hu₂]
    intro heq
    have h4 : (4 : k) ≠ 0 := four_ne_zero_of_mod_four_eq_three hp
    have hdiff : (-8640 : k) = 0 := by
      have h1' : (2 - 1 : k) ^ 2 = 1 := by norm_num
      have h2' : (3 - 1 : k) ^ 2 = 4 := by norm_num
      rw [h1', h2', div_one] at heq
      have hmul : -6912 * (2 : k) * 4 = -6912 * 3 := by
        calc
          -6912 * (2 : k) * 4 = (-6912 * 3 / 4) * 4 := by rw [heq]
          _ = -6912 * 3 := div_mul_cancel₀ _ h4
      have hmul' : (4 : k) * (-8640 : k) = 0 := by linear_combination hmul
      exact (mul_eq_zero.mp hmul').resolve_left h4
    have h8640 : (-8640 : k) ≠ 0 := by
      have heq' : (-8640 : k) = -(2 ^ 6 * 3 ^ 3 * 5) := by norm_num
      rw [heq']
      exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero 6 h2) (pow_ne_zero 3 h3)) h5)
    exact h8640 hdiff
  · intro hp3 u
    subst hp3
    rw [hΔ u]
    have h3zero : (3 : k) = 0 := by
      simpa using (CharP.cast_eq_zero_iff k 3 3).mpr dvd_rfl
    have heq : (-1769472 : k) = -589824 * 3 := by norm_num
    rw [heq, h3zero]
    ring

end Part2LinePencilFibration

section Part3And4IsotrivialFibrations

private lemma coeff_X_sq_sub_one_pow_odd {k : Type*} [CommRing k] :
    ∀ (n d : ℕ), d % 2 = 1 →
      (((Polynomial.X ^ 2 - 1 : Polynomial k) ^ n).coeff d) = 0
  | 0, d, hd => by
    rw [pow_zero, Polynomial.coeff_one]
    have hd0 : d ≠ 0 := by omega
    simp [hd0]
  | n + 1, d, hd => by
    rw [pow_succ, mul_sub, mul_one, Polynomial.coeff_sub]
    have h1 : (((Polynomial.X ^ 2 - 1 : Polynomial k) ^ n * Polynomial.X ^ 2).coeff d) = 0 := by
      by_cases hd2 : 2 ≤ d
      · have hsub : d = (d - 2) + 2 := by omega
        conv_lhs => rw [hsub, Polynomial.coeff_mul_X_pow]
        exact coeff_X_sq_sub_one_pow_odd n (d - 2) (by omega)
      · have hd1 : d = 1 := by omega
        subst hd1
        rw [Polynomial.coeff_mul_X_pow']
        simp
    have h2 : (((Polynomial.X ^ 2 - 1 : Polynomial k) ^ n).coeff d) = 0 :=
      coeff_X_sq_sub_one_pow_odd n d hd
    rw [h1, h2, sub_zero]

private lemma hasse_invariant_zero {k : Type*} [Field k] (p : ℕ) [Fact (Nat.Prime p)]
    [CharP k p] (hp : p % 4 = 3) :
    ((Polynomial.X ^ 3 - Polynomial.X : Polynomial k) ^ ((p - 1) / 2)).coeff (p - 1) = 0 := by
  let m : ℕ := (p - 1) / 2
  have h2m : p - 1 = m + m := by omega
  have hmod : m % 2 = 1 := by omega
  have hfac : (Polynomial.X ^ 3 - Polynomial.X : Polynomial k) =
      Polynomial.X * (Polynomial.X ^ 2 - 1) := by ring
  rw [hfac, mul_pow]
  change ((Polynomial.X : Polynomial k) ^ m * (Polynomial.X ^ 2 - 1) ^ m).coeff (p - 1) = 0
  rw [h2m, Polynomial.coeff_X_pow_mul]
  exact coeff_X_sq_sub_one_pow_odd m m hmod

private lemma part3 (k : Type*) [Field k] [IsAlgClosed k] (p : ℕ) [Fact (Nat.Prime p)]
    [CharP k p] (hp : p % 4 = 3) :
    let E₀ : WeierstrassCurve k := ⟨0, 0, 0, -1, 0⟩
    let W : k → WeierstrassCurve k := fun u => ⟨0, 0, 0, -(u ^ 3 - u) ^ 2, 0⟩
    (∀ u : k, (W u).Δ = 64 * (u ^ 3 - u) ^ 6) ∧
    (∀ u : k, u ^ 3 - u ≠ 0 →
      ∃ h : (W u).IsElliptic,
        @WeierstrassCurve.j k _ (W u) h = (1728 : k) ∧
        ∃ C : WeierstrassCurve.VariableChange k, C • E₀ = W u) ∧
    ((Polynomial.X ^ 3 - Polynomial.X : Polynomial k) ^ ((p - 1) / 2)).coeff (p - 1) = 0 := by
  have h2 : (2 : k) ≠ 0 := two_ne_zero_of_mod_four_eq_three hp
  let E₀ : WeierstrassCurve k := ⟨0, 0, 0, -1, 0⟩
  let W : k → WeierstrassCurve k := fun u => ⟨0, 0, 0, -(u ^ 3 - u) ^ 2, 0⟩
  have hΔ : ∀ u : k, (W u).Δ = 64 * (u ^ 3 - u) ^ 6 := by
    intro u
    simp only [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  have hc4 : ∀ u : k, (W u).c₄ = 48 * (u ^ 3 - u) ^ 2 := by
    intro u
    simp only [W, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    ring
  refine ⟨hΔ, ?_, hasse_invariant_zero p hp⟩
  intro u hu
  have h64 : (64 : k) ≠ 0 := by
    have heq : (64 : k) = 2 ^ 6 := by norm_num
    rw [heq]
    exact pow_ne_zero 6 h2
  have hΔne : (W u).Δ ≠ 0 := by
    rw [hΔ u]
    exact mul_ne_zero h64 (pow_ne_zero 6 hu)
  have hell : (W u).IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔne⟩
  refine ⟨hell, ?_, ?_⟩
  · rw [j_eq_c4_cubed_div_delta (W u) hell, div_eq_iff hΔne, hc4 u, hΔ u]
    ring
  · rcases exists_pow_eq (k := k) 2 (by decide) (u ^ 3 - u) with ⟨c, hc⟩
    have hc_ne : c ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by decide)] at hc
      exact hu hc.symm
    let cU : kˣ := Units.mk0 c hc_ne
    refine ⟨⟨cU⁻¹, 0, 0, 0⟩, ?_⟩
    ext <;> dsimp only [HSMul.hSMul, SMul.smul, E₀, W] <;>
      simp only [inv_inv, cU, Units.val_mk0] <;> ring_nf
    rw [show c ^ 4 = (c ^ 2) ^ 2 by ring, hc]
    ring

private lemma part4 (k : Type*) [Field k] [IsAlgClosed k] (a b : k) (Q : Polynomial k) :
    let W₀ : WeierstrassCurve k := ⟨0, 0, 0, a, b⟩
    let W : k → WeierstrassCurve k := fun u =>
      ⟨0, 0, 0, a * (Q.eval u) ^ 2, b * (Q.eval u) ^ 3⟩
    ∀ h₀ : W₀.IsElliptic,
      (∀ u : k, (W u).Δ = (Q.eval u) ^ 6 * W₀.Δ) ∧
      (∀ u : k, Q.eval u ≠ 0 →
        ∃ h : (W u).IsElliptic,
          @WeierstrassCurve.j k _ (W u) h = @WeierstrassCurve.j k _ W₀ h₀ ∧
          ∃ C : WeierstrassCurve.VariableChange k, C • W₀ = W u) ∧
      (∀ u x₁ v₁ v₂ : k,
        v₁ ^ 2 = x₁ ^ 3 + a * x₁ + b →
        v₂ ^ 2 = Q.eval u →
        let X : k := Q.eval u * x₁
        let Y : k := Q.eval u * v₁ * v₂
        Y ^ 2 = X ^ 3 + (W u).a₄ * X + (W u).a₆) := by
  intro W₀ W h₀
  have hΔ : ∀ u : k, (W u).Δ = (Q.eval u) ^ 6 * W₀.Δ := by
    intro u
    simp only [W, W₀, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  have hc4 : ∀ u : k, (W u).c₄ = (Q.eval u) ^ 2 * W₀.c₄ := by
    intro u
    simp only [W, W₀, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    ring
  refine ⟨hΔ, ?_, ?_⟩
  · intro u hu
    have hΔ₀_ne : W₀.Δ ≠ 0 := isUnit_iff_ne_zero.mp h₀.isUnit
    have hΔne : (W u).Δ ≠ 0 := by
      rw [hΔ u]
      exact mul_ne_zero (pow_ne_zero 6 hu) hΔ₀_ne
    have hell : (W u).IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔne⟩
    refine ⟨hell, ?_, ?_⟩
    · rw [j_eq_c4_cubed_div_delta (W u) hell, j_eq_c4_cubed_div_delta W₀ h₀, hc4 u, hΔ u]
      have hq6 : (Q.eval u) ^ 6 ≠ 0 := pow_ne_zero 6 hu
      field_simp [hq6, hΔ₀_ne]
    · rcases exists_pow_eq (k := k) 2 (by decide) (Q.eval u) with ⟨c, hc⟩
      have hc_ne : c ≠ 0 := by
        intro h0
        rw [h0, zero_pow (by decide)] at hc
        exact hu hc.symm
      let cU : kˣ := Units.mk0 c hc_ne
      refine ⟨⟨cU⁻¹, 0, 0, 0⟩, ?_⟩
      ext <;> dsimp only [HSMul.hSMul, SMul.smul, W₀, W] <;>
        simp only [inv_inv, cU, Units.val_mk0] <;> ring_nf
      · rw [show c ^ 4 = (c ^ 2) ^ 2 by ring, hc]; ring
      · rw [show c ^ 6 = (c ^ 2) ^ 3 by ring, hc]; ring
  · intro u x₁ v₁ v₂ hv₁ hv₂
    dsimp only [W]
    calc
      (Q.eval u * v₁ * v₂) ^ 2 = (Q.eval u) ^ 2 * v₁ ^ 2 * v₂ ^ 2 := by ring
      _ = (Q.eval u) ^ 2 * (x₁ ^ 3 + a * x₁ + b) * Q.eval u := by rw [hv₁, hv₂]
      _ = (Q.eval u * x₁) ^ 3 + a * (Q.eval u) ^ 2 * (Q.eval u * x₁) + b * (Q.eval u) ^ 3 := by ring

end Part3And4IsotrivialFibrations

end OMA.P_mo_300649

theorem OMA.solution : type_of% @OMA.S_mo_300649.main := by
  intro k _ _ p _ _ hp
  refine ⟨OMA.P_mo_300649.part1 k p hp,
    fun ζ hζ => OMA.P_mo_300649.part2 k p hp ζ hζ,
    OMA.P_mo_300649.part3 k p hp,
    fun a b Q => OMA.P_mo_300649.part4 k a b Q⟩
