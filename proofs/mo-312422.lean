import OMAStatements.S_mo_312422

open OMA.S_mo_312422

/-! ### Part 1: Explicit 2-cocycle inflation coboundary for any central extension -/

private lemma central_ext_inflation_coboundary
    {A E G : Type} [CommGroup A] [Group E] [Group G]
    (ι : A →* E) (π : E →* G) (s : G → E)
    (hinj : Function.Injective ι)
    (hcent : ∀ a : A, ∀ e : E, ι a * e = e * ι a)
    (hexact : ∀ e : E, π e = 1 ↔ ∃ a : A, ι a = e)
    (hsec : ∀ g : G, π (s g) = g) :
    ∃ (ω : G → G → A) (β : E → A),
      (∀ g h : G, s g * s h = ι (ω g h) * s (g * h)) ∧
      IsTwoCocycle ω ∧
      (∀ x : E, x = ι (β x) * s (π x)) ∧
      (∀ x y : E, ω (π x) (π y) = twoCoboundary β x y) := by
  have hω_ex : ∀ g h : G, ∃ a : A, ι a = s g * s h * (s (g * h))⁻¹ := by
    intro g h
    apply (hexact _).mp
    simp [hsec]
  choose ω hω_raw using hω_ex
  have hω : ∀ g h : G, s g * s h = ι (ω g h) * s (g * h) := fun g h =>
    eq_mul_of_mul_inv_eq (hω_raw g h).symm
  have hcoc : IsTwoCocycle ω := by
    intro x y z
    have hL : s x * s y * s z = ι (ω x y * ω (x * y) z) * s (x * y * z) := by
      rw [hω x y, mul_assoc, hω (x * y) z, ← mul_assoc, map_mul]
    have hR : s x * (s y * s z) = ι (ω y z * ω x (y * z)) * s (x * (y * z)) := by
      rw [hω y z, ← mul_assoc, ← hcent (ω y z) (s x), mul_assoc (ι (ω y z)), hω x (y * z),
        ← mul_assoc, map_mul]
    have heq : ι (ω y z * ω x (y * z)) * s (x * y * z) =
        ι (ω (x * y) z * ω x y) * s (x * y * z) := by
      calc ι (ω y z * ω x (y * z)) * s (x * y * z)
          = ι (ω y z * ω x (y * z)) * s (x * (y * z)) := by rw [mul_assoc]
        _ = s x * (s y * s z) := hR.symm
        _ = s x * s y * s z := (mul_assoc _ _ _).symm
        _ = ι (ω x y * ω (x * y) z) * s (x * y * z) := hL
        _ = ι (ω (x * y) z * ω x y) * s (x * y * z) := by rw [mul_comm (ω x y)]
    exact hinj (mul_right_cancel heq)
  have hβ_ex : ∀ x : E, ∃ a : A, ι a = x * (s (π x))⁻¹ := by
    intro x
    apply (hexact _).mp
    simp [hsec]
  choose β hβ_raw using hβ_ex
  have hβ : ∀ x : E, x = ι (β x) * s (π x) := fun x =>
    eq_mul_of_mul_inv_eq (hβ_raw x).symm
  refine ⟨ω, β, hω, hcoc, hβ, ?_⟩
  intro x y
  have hmul : ι (β x * β y * ω (π x) (π y)) * s (π (x * y)) =
      ι (β (x * y)) * s (π (x * y)) := by
    calc ι (β x * β y * ω (π x) (π y)) * s (π (x * y))
        = ι (β x) * (ι (β y) * (ι (ω (π x) (π y)) * s (π x * π y))) := by
            rw [map_mul, map_mul, map_mul, mul_assoc, mul_assoc]
      _ = ι (β x) * (ι (β y) * (s (π x) * s (π y))) := by rw [← hω (π x) (π y)]
      _ = (ι (β x) * s (π x)) * (ι (β y) * s (π y)) := by
            rw [← mul_assoc (ι (β y)), hcent (β y) (s (π x)), mul_assoc (s (π x)),
              ← mul_assoc (ι (β x))]
      _ = x * y := by rw [← hβ x, ← hβ y]
      _ = ι (β (x * y)) * s (π (x * y)) := hβ (x * y)
  have hrel : β x * β y * ω (π x) (π y) = β (x * y) := hinj (mul_right_cancel hmul)
  rw [twoCoboundary, ← hrel]
  calc ω (π x) (π y)
      = (β x * (β x)⁻¹) * ((β y * (β y)⁻¹) * ω (π x) (π y)) := by simp
    _ = β x * β y * ω (π x) (π y) * (β x)⁻¹ * (β y)⁻¹ := by
        simp only [mul_assoc, mul_comm, mul_left_comm]

/-! ### Part 2: Concrete nontrivial 2-cocycle on `ℤ/2ℤ` trivialized on `ℤ/4ℤ` -/

private lemma zmod2_inflation_witness :
    (∀ x y z : ZMod 2,
      zmod2Cocycle y z + zmod2Cocycle x (y + z) = zmod2Cocycle (x + y) z + zmod2Cocycle x y) ∧
    (¬ ∃ β : ZMod 2 → ZMod 2, ∀ x y : ZMod 2, zmod2Cocycle x y = β (x + y) - β x - β y) ∧
    (∃ β : ZMod 4 → ZMod 2,
      let π := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
      ∀ x y : ZMod 4, zmod2Cocycle (π x) (π y) = β (x + y) - β x - β y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y z
    fin_cases x <;> fin_cases y <;> fin_cases z <;> decide
  · rintro ⟨β, hβ⟩
    have h0 := hβ 0 0
    have h1 := hβ 1 1
    have h0' : (0 : ZMod 2) = -β 0 := by simpa [zmod2Cocycle] using h0
    have h1' : (1 : ZMod 2) = β 0 - β 1 - β 1 := by
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      simpa [zmod2Cocycle, h11] using h1
    have hb0 : β 0 = 0 := neg_eq_zero.mp h0'.symm
    have h2b1 : β 1 + β 1 = 0 := by
      generalize β 1 = u
      fin_cases u <;> decide
    have h1'' : (1 : ZMod 2) = 0 := by
      rw [h1', hb0, zero_sub, sub_eq_add_neg, ← neg_add, h2b1, neg_zero]
    exact (by decide : (1 : ZMod 2) ≠ 0) h1''
  · refine ⟨fun x => if x.val < 2 then 0 else 1, ?_⟩
    intro π x y
    fin_cases x <;> fin_cases y <;> decide

/-! ### Part 3: Wu's formula identities and Steenrod-square vanishing -/

private lemma wu_identities :
    wuSq 1 2 = swClass 3 ∧
    wuSq 2 3 = swClass 2 * swClass 3 + swClass 5 ∧
    wuSq 4 5 = swClass 4 * swClass 5 + swClass 3 * swClass 6 + swClass 2 * swClass 7 + swClass 9 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [wuSq, Finset.sum_range_succ, swClass]
  · simp [wuSq, Finset.sum_range_succ, swClass, add_comm]
  · simp [wuSq, Finset.sum_range_succ, swClass]

private lemma steenrod_vanishing {S : Type} [CommRing S] (φ : MvPolynomial ℕ (ZMod 2) →+* S)
    (hw2 : φ (swClass 2) = 0)
    (hsq : ∀ i j : ℕ, φ (swClass j) = 0 → φ (wuSq i j) = 0) :
    φ (swClass 2) = 0 ∧ φ (swClass 3) = 0 ∧ φ (swClass 5) = 0 ∧ φ (swClass 9) = 0 := by
  have hw3 : φ (swClass 3) = 0 := by
    have h := hsq 1 2 hw2
    rwa [wu_identities.1] at h
  have hw5 : φ (swClass 5) = 0 := by
    have h := hsq 2 3 hw3
    rw [wu_identities.2.1, map_add, map_mul, hw2, zero_mul, zero_add] at h
    exact h
  have hw9 : φ (swClass 9) = 0 := by
    have h := hsq 4 5 hw5
    rw [wu_identities.2.2, map_add, map_add, map_add, map_mul, map_mul, map_mul,
      hw5, hw3, hw2, mul_zero, zero_mul, zero_mul, zero_add, zero_add, zero_add] at h
    exact h
  exact ⟨hw2, hw3, hw5, hw9⟩

/-! ### Part 4: Non-vanishing of `w_j` (`j ≠ 2^m + 1`) modulo Quillen's spin ideal -/

private lemma swClass_eq_X {j : ℕ} (hj : 2 ≤ j) : swClass j = MvPolynomial.X j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rfl

private lemma swClass_ne_zero_mod_quillenSpinIdeal (j : ℕ) (hj2 : 2 ≤ j)
    (hj : ∀ m : ℕ, j ≠ 2 ^ m + 1) :
    Ideal.Quotient.mk quillenSpinIdeal (swClass j) ≠ 0 := by
  intro hzero
  have hmem : swClass j ∈ quillenSpinIdeal := Ideal.Quotient.eq_zero_iff_mem.mp hzero
  let J : Ideal (MvPolynomial ℕ (ZMod 2)) :=
    { carrier := {p | ∀ d : ℕ →₀ ℕ, MvPolynomial.coeff d p ≠ 0 → ∃ m : ℕ, 1 ≤ d (2 ^ m + 1)}
      zero_mem' := fun d hd => (hd (MvPolynomial.coeff_zero d)).elim
      add_mem' := fun {p q} hp hq d hd => by
        rw [MvPolynomial.coeff_add] at hd
        by_cases hp0 : MvPolynomial.coeff d p = 0
        · rw [hp0, zero_add] at hd
          exact hq d hd
        · exact hp d hp0
      smul_mem' := fun r {p} hp d hd => by
        rw [smul_eq_mul, MvPolynomial.coeff_mul] at hd
        obtain ⟨⟨a, b⟩, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
        have hb : MvPolynomial.coeff b p ≠ 0 := right_ne_zero_of_mul hne
        obtain ⟨m, hm⟩ := hp b hb
        have hsum : a + b = d := Finset.mem_antidiagonal.mp hab
        refine ⟨m, ?_⟩
        rw [← hsum, Finsupp.add_apply]
        omega }
  have hle : quillenSpinIdeal ≤ J := by
    rw [quillenSpinIdeal, Ideal.span_le]
    rintro p ⟨m, rfl⟩ d hd
    have h2 : 2 ≤ 2 ^ m + 1 := Nat.succ_le_succ Nat.one_le_two_pow
    rw [swClass_eq_X h2, MvPolynomial.coeff_X] at hd
    have hdeq : Finsupp.single (2 ^ m + 1) 1 = d := by
      by_contra hne
      exact hd (if_neg hne)
    refine ⟨m, ?_⟩
    rw [← hdeq, Finsupp.single_eq_same]
  have hj_mem : swClass j ∈ J := hle hmem
  have hcoeff : MvPolynomial.coeff (Finsupp.single j 1) (swClass j) ≠ 0 := by
    rw [swClass_eq_X hj2, MvPolynomial.coeff_X, if_pos rfl]
    decide
  obtain ⟨m, hm⟩ := hj_mem (Finsupp.single j 1) hcoeff
  rw [Finsupp.single_eq_of_ne (hj m).symm] at hm
  omega

private lemma ne_two_pow_add_one_of_le_eight (j : ℕ) (h4 : j = 4 ∨ j = 6 ∨ j = 7 ∨ j = 8)
    (m : ℕ) : j ≠ 2 ^ m + 1 := by
  match m with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | k + 4 =>
    have h16 : 16 ≤ 2 ^ (k + 4) := by
      calc 16 = 2 ^ 4 := by decide
        _ ≤ 2 ^ (k + 4) := Nat.pow_le_pow_right (by omega) (by omega)
    omega

theorem OMA.solution : type_of% @OMA.S_mo_312422.main := by
  refine ⟨?_, zmod2_inflation_witness, ⟨wu_identities, ?_⟩,
    swClass_ne_zero_mod_quillenSpinIdeal, ?_, ?_, ?_, ?_⟩
  · intro A E G _ _ _ ι π s hinj hcent hexact hsec
    exact central_ext_inflation_coboundary ι π s hinj hcent hexact hsec
  · intro S _ φ hw2 hsq
    exact steenrod_vanishing φ hw2 hsq
  · exact swClass_ne_zero_mod_quillenSpinIdeal 4 (by omega)
      (ne_two_pow_add_one_of_le_eight 4 (Or.inl rfl))
  · exact swClass_ne_zero_mod_quillenSpinIdeal 6 (by omega)
      (ne_two_pow_add_one_of_le_eight 6 (Or.inr (Or.inl rfl)))
  · exact swClass_ne_zero_mod_quillenSpinIdeal 7 (by omega)
      (ne_two_pow_add_one_of_le_eight 7 (Or.inr (Or.inr (Or.inl rfl))))
  · exact swClass_ne_zero_mod_quillenSpinIdeal 8 (by omega)
      (ne_two_pow_add_one_of_le_eight 8 (Or.inr (Or.inr (Or.inr rfl))))
