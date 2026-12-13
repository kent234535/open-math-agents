import OMAStatements.S_mo_455317

namespace OMA.S_mo_455317

private lemma cube_eq_one_of_cyclotomic {K : Type*} [CommRing K] {ω : K}
    (hω : ω ^ 2 + ω + 1 = 0) : ω ^ 3 = 1 := by
  have h : ω ^ 3 - 1 = (ω - 1) * (ω ^ 2 + ω + 1) := by grind
  rw [hω, mul_zero] at h
  exact sub_eq_zero.mp h

private lemma two_ne_zero_of_charZero {K : Type*} [Field K] [CharZero K] : (2 : K) ≠ 0 :=
  two_ne_zero

private lemma I_ne_zero {K : Type*} [Field K] [CharZero K] {I : K} (hI : I ^ 2 = -1) : I ≠ 0 := by
  intro h0
  rw [h0, zero_pow (by decide)] at hI
  exact neg_ne_zero.mpr (one_ne_zero (α := K)) hI.symm

private lemma sq_eq_zero_imp {K : Type*} [Field K] {x : K} (h : x ^ 2 = 0) : x = 0 := by
  rw [sq] at h
  exact (mul_eq_zero.mp h).elim id id

private lemma pow_eq_one_of_three_dvd {K : Type*} [CommMonoid K] {ω : K}
    (hω3 : ω ^ 3 = 1) {n : ℕ} (hdvd : 3 ∣ n) : ω ^ n = 1 := by
  rcases hdvd with ⟨k, rfl⟩
  rw [pow_mul, hω3, one_pow]

private lemma part1 :
    ∀ (K : Type) [Field K] [CharZero K] (I ω : K),
      I ^ 2 = -1 → ω ^ 2 + ω + 1 = 0 →
      (∀ p ∈ FermatCurve 6 K,
        (p.1 ^ 3, p.2 ^ 3) ∈ DiagConic K ∧
        (ω * p.1, p.2) ∈ FermatCurve 6 K ∧
        (p.1, ω * p.2) ∈ FermatCurve 6 K ∧
        ((ω * p.1) ^ 3, p.2 ^ 3) = (p.1 ^ 3, p.2 ^ 3) ∧
        (p.1 ^ 3, (ω * p.2) ^ 3) = (p.1 ^ 3, p.2 ^ 3)) ∧
      (∀ p ∈ FermatCurve 4 K,
        (p.1 ^ 2, p.2 ^ 2) ∈ DiagConic K ∧
        (-p.1, p.2) ∈ FermatCurve 4 K ∧
        (p.1, -p.2) ∈ FermatCurve 4 K ∧
        ((-p.1) ^ 2, p.2 ^ 2) = (p.1 ^ 2, p.2 ^ 2) ∧
        (p.1 ^ 2, (-p.2) ^ 2) = (p.1 ^ 2, p.2 ^ 2)) ∧
      (∀ t : K, t ^ 2 + 1 ≠ 0 →
        conicParam I t ∈ DiagConic K ∧
        conicParam I t ≠ (I, 0) ∧
        (conicParam I t).2 / (I - (conicParam I t).1) = t) ∧
      (∀ p ∈ DiagConic K, p ≠ (I, 0) →
        (p.2 / (I - p.1)) ^ 2 + 1 ≠ 0 ∧
        conicParam I (p.2 / (I - p.1)) = p) := by
  intro K _ _ I ω hI hω
  have hω3 : ω ^ 3 = 1 := cube_eq_one_of_cyclotomic hω
  have hω6 : ω ^ 6 = 1 := by
    calc ω ^ 6 = (ω ^ 3) ^ 2 := by grind
      _ = 1 ^ 2 := by rw [hω3]
      _ = 1 := one_pow 2
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_charZero
  have hI0 : I ≠ 0 := I_ne_zero hI
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    change p.1 ^ 6 + p.2 ^ 6 + 1 = 0 at hp
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change (p.1 ^ 3) ^ 2 + (p.2 ^ 3) ^ 2 + 1 = 0
      calc (p.1 ^ 3) ^ 2 + (p.2 ^ 3) ^ 2 + 1 = p.1 ^ 6 + p.2 ^ 6 + 1 := by grind
        _ = 0 := hp
    · change (ω * p.1) ^ 6 + p.2 ^ 6 + 1 = 0
      rw [mul_pow, hω6, one_mul]
      exact hp
    · change p.1 ^ 6 + (ω * p.2) ^ 6 + 1 = 0
      rw [mul_pow, hω6, one_mul]
      exact hp
    · ext
      · simp only [mul_pow, hω3, one_mul]
      · rfl
    · ext
      · rfl
      · simp only [mul_pow, hω3, one_mul]
  · intro p hp
    change p.1 ^ 4 + p.2 ^ 4 + 1 = 0 at hp
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change (p.1 ^ 2) ^ 2 + (p.2 ^ 2) ^ 2 + 1 = 0
      calc (p.1 ^ 2) ^ 2 + (p.2 ^ 2) ^ 2 + 1 = p.1 ^ 4 + p.2 ^ 4 + 1 := by grind
        _ = 0 := hp
    · change (-p.1) ^ 4 + p.2 ^ 4 + 1 = 0
      calc (-p.1) ^ 4 + p.2 ^ 4 + 1 = p.1 ^ 4 + p.2 ^ 4 + 1 := by grind
        _ = 0 := hp
    · change p.1 ^ 4 + (-p.2) ^ 4 + 1 = 0
      calc p.1 ^ 4 + (-p.2) ^ 4 + 1 = p.1 ^ 4 + p.2 ^ 4 + 1 := by grind
        _ = 0 := hp
    · ext
      · simp only [neg_sq]
      · rfl
    · ext
      · rfl
      · simp only [neg_sq]
  · intro t ht
    have hden : (t ^ 2 + 1) ^ 2 ≠ 0 := pow_ne_zero 2 ht
    have hsub : I - I * (t ^ 2 - 1) / (t ^ 2 + 1) = 2 * I / (t ^ 2 + 1) := by
      rw [sub_eq_iff_eq_add, ← add_div, eq_div_iff ht]
      grind
    refine ⟨?_, ?_, ?_⟩
    · change (I * (t ^ 2 - 1) / (t ^ 2 + 1)) ^ 2 + (I * (2 * t) / (t ^ 2 + 1)) ^ 2 + 1 = 0
      rw [div_pow, div_pow, ← add_div, div_add' _ _ _ hden, div_eq_zero_iff]
      left
      calc (I * (t ^ 2 - 1)) ^ 2 + (I * (2 * t)) ^ 2 + 1 * (t ^ 2 + 1) ^ 2
          = I ^ 2 * ((t ^ 2 - 1) ^ 2 + (2 * t) ^ 2) + (t ^ 2 + 1) ^ 2 := by grind
        _ = (-1) * ((t ^ 2 - 1) ^ 2 + (2 * t) ^ 2) + (t ^ 2 + 1) ^ 2 := by rw [hI]
        _ = 0 := by grind
    · intro heq
      have h1 : I * (t ^ 2 - 1) / (t ^ 2 + 1) = I := congr_arg Prod.fst heq
      have h2' : I - I * (t ^ 2 - 1) / (t ^ 2 + 1) = 0 := sub_eq_zero.mpr h1.symm
      rw [hsub, div_eq_zero_iff] at h2'
      rcases h2' with hnum | hden'
      · exact mul_ne_zero h2 hI0 hnum
      · exact ht hden'
    · simp only [conicParam]
      rw [hsub, div_div_div_cancel_right₀ ht]
      have h2I : 2 * I ≠ 0 := mul_ne_zero h2 hI0
      rw [div_eq_iff h2I]
      grind
  · intro p hp hne
    rcases p with ⟨u, v⟩
    change u ^ 2 + v ^ 2 + 1 = 0 at hp
    have hIu : I - u ≠ 0 := by
      intro h0
      have hu : u = I := (sub_eq_zero.mp h0).symm
      rw [hu, hI] at hp
      have hv2 : v ^ 2 = 0 := by
        have h : -1 + v ^ 2 + 1 = v ^ 2 := by grind
        rw [← h]; exact hp
      have hv : v = 0 := sq_eq_zero_imp hv2
      exact hne (Prod.ext hu hv)
    have hIu2 : (I - u) ^ 2 ≠ 0 := pow_ne_zero 2 hIu
    have hsum : (v / (I - u)) ^ 2 + 1 = 2 * I / (I - u) := by
      rw [div_pow, div_add' _ _ _ hIu2, eq_div_iff hIu, div_mul_eq_mul_div,
        div_eq_iff hIu2]
      have hv2 : v ^ 2 = -(u ^ 2 + 1) := by
        have : v ^ 2 + (u ^ 2 + 1) = 0 := by
          calc v ^ 2 + (u ^ 2 + 1) = u ^ 2 + v ^ 2 + 1 := by grind
            _ = 0 := hp
        exact eq_neg_of_add_eq_zero_left this
      calc (v ^ 2 + 1 * (I - u) ^ 2) * (I - u)
          = (-(u ^ 2 + 1) + (I - u) ^ 2) * (I - u) := by rw [hv2, one_mul]
        _ = (I ^ 2 - 1 - 2 * I * u) * (I - u) := by grind
        _ = (-1 - 1 - 2 * I * u) * (I - u) := by rw [hI]
        _ = 2 * (-1 - I * u) * (I - u) := by grind
        _ = 2 * (I ^ 2 - I * u) * (I - u) := by rw [hI]
        _ = 2 * I * (I - u) ^ 2 := by grind
    have hdiff : (v / (I - u)) ^ 2 - 1 = 2 * u / (I - u) := by
      rw [div_pow, div_sub' hIu2, mul_one, eq_div_iff hIu, div_mul_eq_mul_div,
        div_eq_iff hIu2]
      have hv2 : v ^ 2 = -(u ^ 2 + 1) := by
        have : v ^ 2 + (u ^ 2 + 1) = 0 := by
          calc v ^ 2 + (u ^ 2 + 1) = u ^ 2 + v ^ 2 + 1 := by grind
            _ = 0 := hp
        exact eq_neg_of_add_eq_zero_left this
      calc (v ^ 2 - (I - u) ^ 2) * (I - u)
          = (-(u ^ 2 + 1) - (I - u) ^ 2) * (I - u) := by rw [hv2]
        _ = (-2 * u ^ 2 - 1 - I ^ 2 + 2 * I * u) * (I - u) := by grind
        _ = (-2 * u ^ 2 - 1 - (-1) + 2 * I * u) * (I - u) := by rw [hI]
        _ = 2 * u * (I - u) ^ 2 := by grind
    have hden_ne : (v / (I - u)) ^ 2 + 1 ≠ 0 := by
      rw [hsum]
      exact div_ne_zero (mul_ne_zero h2 hI0) hIu
    refine ⟨hden_ne, ?_⟩
    simp only [conicParam]
    ext
    · dsimp only
      rw [hdiff, hsum, mul_div_assoc', div_div_div_cancel_right₀ hIu]
      have h2I : 2 * I ≠ 0 := mul_ne_zero h2 hI0
      rw [div_eq_iff h2I]
      grind
    · dsimp only
      rw [hsum, mul_div_assoc', mul_div_assoc', div_div_div_cancel_right₀ hIu]
      have h2I : 2 * I ≠ 0 := mul_ne_zero h2 hI0
      rw [div_eq_iff h2I]
      grind

private lemma part2 :
    (fermatOneFormIdx 6).card = 10 ∧
      (invOneFormIdx 6 3).card = 0 ∧
      (invSym2FormIdx 6 3).card = 6 ∧
      (∀ (K : Type) [Field K] [CharZero K] (ω : K), ω ^ 2 + ω + 1 = 0 →
        ∀ (a b : ZMod 3) (p q : K × K),
          let act : K × K → K × K := fun z => (ω ^ a.val * z.1, ω ^ b.val * z.2)
          act p = q → act q = p → p = q) ∧
      (∀ (K : Type) [Field K] (ω : K), ω ^ 3 = 1 →
        ∀ i j : ℕ, ((i + j + 2 : ℕ) : ZMod 3) = 0 →
          1 ≤ i + j ∧ 3 ∣ (i + j - 1) ∧
          ∀ x1 x2 : K, (ω * x1) ^ i * (ω * x2) ^ j * (ω * ω) = x1 ^ i * x2 ^ j) ∧
      (∀ (K : Type) [Field K] (ω : K), ω ^ 3 = 1 →
        ∀ i j : ℕ, ((i + 2 * j : ℕ) : ZMod 3) = 0 →
          ∀ s1 s2 : K, (ω * s1) ^ i * (ω ^ 2 * s2) ^ j * (ω * ω ^ 2) = s1 ^ i * s2 ^ j) := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_⟩
  · intro K _ _ ω hω a b p q act hpq hqp
    have hω3 : ω ^ 3 = 1 := cube_eq_one_of_cyclotomic hω
    have hcube : ∀ z : K × K, act (act (act z)) = z := by
      intro z
      simp only [act]
      ext
      · calc ω ^ a.val * (ω ^ a.val * (ω ^ a.val * z.1))
            = (ω ^ 3) ^ a.val * z.1 := by rw [← pow_mul, mul_comm 3 a.val, pow_mul]; grind
          _ = 1 ^ a.val * z.1 := by rw [hω3]
          _ = z.1 := by rw [one_pow, one_mul]
      · calc ω ^ b.val * (ω ^ b.val * (ω ^ b.val * z.2))
            = (ω ^ 3) ^ b.val * z.2 := by rw [← pow_mul, mul_comm 3 b.val, pow_mul]; grind
          _ = 1 ^ b.val * z.2 := by rw [hω3]
          _ = z.2 := by rw [one_pow, one_mul]
    have h1 : act (act (act p)) = p := hcube p
    rw [hpq, hqp] at h1
    exact h1.symm.trans hpq
  · intro K _ ω hω3 i j hmod
    have hdvd : 3 ∣ (i + j + 2) := (ZMod.natCast_eq_zero_iff (i + j + 2) 3).mp hmod
    have hge1 : 1 ≤ i + j := by
      rcases hdvd with ⟨k, hk⟩
      omega
    have hdvd' : 3 ∣ (i + j - 1) := by
      rcases hdvd with ⟨k, hk⟩
      refine ⟨k - 1, ?_⟩
      omega
    refine ⟨hge1, hdvd', fun x1 x2 => ?_⟩
    have hpow : ω ^ (i + j + 2) = 1 := pow_eq_one_of_three_dvd hω3 hdvd
    calc (ω * x1) ^ i * (ω * x2) ^ j * (ω * ω)
        = (ω ^ i * x1 ^ i) * (ω ^ j * x2 ^ j) * ω ^ 2 := by rw [mul_pow, mul_pow]; grind
      _ = ω ^ (i + j + 2) * (x1 ^ i * x2 ^ j) := by
          rw [pow_add, pow_add]; grind
      _ = 1 * (x1 ^ i * x2 ^ j) := by rw [hpow]
      _ = x1 ^ i * x2 ^ j := one_mul _
  · intro K _ ω hω3 i j hmod s1 s2
    have hdvd : 3 ∣ (i + 2 * j) := (ZMod.natCast_eq_zero_iff (i + 2 * j) 3).mp hmod
    have hpow : ω ^ (i + 2 * j) = 1 := pow_eq_one_of_three_dvd hω3 hdvd
    calc (ω * s1) ^ i * (ω ^ 2 * s2) ^ j * (ω * ω ^ 2)
        = (ω ^ i * s1 ^ i) * ((ω ^ 2) ^ j * s2 ^ j) * (ω ^ 3) := by
          rw [mul_pow, mul_pow]; grind
      _ = ω ^ (i + 2 * j) * (s1 ^ i * s2 ^ j) * ω ^ 3 := by
          rw [← pow_mul, pow_add]; grind
      _ = 1 * (s1 ^ i * s2 ^ j) * 1 := by rw [hpow, hω3]
      _ = s1 ^ i * s2 ^ j := by rw [one_mul, mul_one]

private lemma part3 :
    (fermatOneFormIdx 4).card = 3 ∧
      (invOneFormIdx 4 2).card = 0 ∧
      (invSym2FormIdx 4 2).card = 0 ∧
      (∀ (K : Type) [Field K] [CharZero K] (s0 s1 s2 : K),
        quarticBranch 0 s0 s1 s2 = 0 →
        quarticBranch 1 s0 s1 s2 = 0 →
        quarticBranch 2 s0 s1 s2 = 0 →
        s0 = 0 ∧ s1 = 0 ∧ s2 = 0) ∧
      (∀ (K : Type) [Field K] [CharZero K] (I : K), I ^ 2 = -1 →
        ∀ (p1 p2 : K × K), p1 ∈ FermatCurve 4 K → p2 ∈ FermatCurve 4 K →
          enriquesFactor (-p1.1, p1.2) (-p2.1, p2.2) = enriquesFactor p1 p2 ∧
          enriquesFactor (p1.1, -p1.2) (p2.1, -p2.2) = enriquesFactor p1 p2 ∧
          enriquesFactor p2 p1 = enriquesFactor p1 p2 ∧
          2 * enriquesFactor p1 p2 = -((p1.1 ^ 2 - p2.1 ^ 2) ^ 2 + (p1.2 ^ 2 - p2.2 ^ 2) ^ 2) ∧
          enriquesFactor p1 p1 = 0 ∧
          enriquesFactor p1 (-p1.1, p1.2) = 0 ∧
          enriquesFactor p1 (p1.1, -p1.2) = 0 ∧
          enriquesFactor p1 (-p1.1, -p1.2) = 0 ∧
          (∀ t1 t2 : K, t1 ^ 2 + 1 ≠ 0 → t2 ^ 2 + 1 ≠ 0 →
            (p1.1 ^ 2, p1.2 ^ 2) = conicParam I t1 →
            (p2.1 ^ 2, p2.2 ^ 2) = conicParam I t2 →
            (p1.1 * p2.1) ^ 2 * quarticBranch 0 1 (t1 + t2) (t1 * t2) =
              -quarticBranch 1 1 (t1 + t2) (t1 * t2) ∧
            (p1.2 * p2.2) ^ 2 * quarticBranch 0 1 (t1 + t2) (t1 * t2) =
              -4 * quarticBranch 2 1 (t1 + t2) (t1 * t2) ∧
            enriquesFactor p1 p2 * quarticBranch 0 1 (t1 + t2) (t1 * t2) =
              2 * (t1 - t2) ^ 2)) := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · intro K _ _ s0 s1 s2 h0 h1 h2
    change (s2 - s0) ^ 2 + s1 ^ 2 = 0 at h0
    change (s2 + s0) ^ 2 - s1 ^ 2 = 0 at h1
    change s2 * s0 = 0 at h2
    have h2ne : (2 : K) ≠ 0 := two_ne_zero_of_charZero
    rcases mul_eq_zero.mp h2 with hs2 | hs0
    · rw [hs2] at h0 h1
      have hadd : 2 * s0 ^ 2 = 0 := by
        calc 2 * s0 ^ 2 = ((0 - s0) ^ 2 + s1 ^ 2) + ((0 + s0) ^ 2 - s1 ^ 2) := by grind
          _ = 0 + 0 := by rw [h0, h1]
          _ = 0 := add_zero 0
      have hs0' : s0 = 0 := sq_eq_zero_imp ((mul_eq_zero.mp hadd).resolve_left h2ne)
      rw [hs0'] at h0
      have hs1' : s1 = 0 := by
        have : s1 ^ 2 = 0 := by
          calc s1 ^ 2 = (0 - 0) ^ 2 + s1 ^ 2 := by grind
            _ = 0 := h0
        exact sq_eq_zero_imp this
      exact ⟨hs0', hs1', hs2⟩
    · rw [hs0] at h0 h1
      have hadd : 2 * s2 ^ 2 = 0 := by
        calc 2 * s2 ^ 2 = ((s2 - 0) ^ 2 + s1 ^ 2) + ((s2 + 0) ^ 2 - s1 ^ 2) := by grind
          _ = 0 + 0 := by rw [h0, h1]
          _ = 0 := add_zero 0
      have hs2' : s2 = 0 := sq_eq_zero_imp ((mul_eq_zero.mp hadd).resolve_left h2ne)
      rw [hs2'] at h0
      have hs1' : s1 = 0 := by
        have : s1 ^ 2 = 0 := by
          calc s1 ^ 2 = (0 - 0) ^ 2 + s1 ^ 2 := by grind
            _ = 0 := h0
        exact sq_eq_zero_imp this
      exact ⟨hs0, hs1', hs2'⟩
  · intro K _ _ I hI p1 p2 hp1 hp2
    change p1.1 ^ 4 + p1.2 ^ 4 + 1 = 0 at hp1
    change p2.1 ^ 4 + p2.2 ^ 4 + 1 = 0 at hp2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [enriquesFactor]; grind
    · simp only [enriquesFactor]; grind
    · simp only [enriquesFactor]; grind
    · simp only [enriquesFactor]
      have h1 : p1.1 ^ 4 + p1.2 ^ 4 = -1 := eq_neg_of_add_eq_zero_left hp1
      have h2 : p2.1 ^ 4 + p2.2 ^ 4 = -1 := eq_neg_of_add_eq_zero_left hp2
      calc 2 * (p1.1 ^ 2 * p2.1 ^ 2 + p1.2 ^ 2 * p2.2 ^ 2 + 1)
          = -((p1.1 ^ 2 - p2.1 ^ 2) ^ 2 + (p1.2 ^ 2 - p2.2 ^ 2) ^ 2) +
              (p1.1 ^ 4 + p1.2 ^ 4) + (p2.1 ^ 4 + p2.2 ^ 4) + 2 := by grind
        _ = -((p1.1 ^ 2 - p2.1 ^ 2) ^ 2 + (p1.2 ^ 2 - p2.2 ^ 2) ^ 2) + (-1) + (-1) + 2 := by
            rw [h1, h2]
        _ = -((p1.1 ^ 2 - p2.1 ^ 2) ^ 2 + (p1.2 ^ 2 - p2.2 ^ 2) ^ 2) := by grind
    · simp only [enriquesFactor]
      calc p1.1 ^ 2 * p1.1 ^ 2 + p1.2 ^ 2 * p1.2 ^ 2 + 1 = p1.1 ^ 4 + p1.2 ^ 4 + 1 := by grind
        _ = 0 := hp1
    · simp only [enriquesFactor]
      calc p1.1 ^ 2 * (-p1.1) ^ 2 + p1.2 ^ 2 * p1.2 ^ 2 + 1 = p1.1 ^ 4 + p1.2 ^ 4 + 1 := by grind
        _ = 0 := hp1
    · simp only [enriquesFactor]
      calc p1.1 ^ 2 * p1.1 ^ 2 + p1.2 ^ 2 * (-p1.2) ^ 2 + 1 = p1.1 ^ 4 + p1.2 ^ 4 + 1 := by grind
        _ = 0 := hp1
    · simp only [enriquesFactor]
      calc p1.1 ^ 2 * (-p1.1) ^ 2 + p1.2 ^ 2 * (-p1.2) ^ 2 + 1 = p1.1 ^ 4 + p1.2 ^ 4 + 1 := by grind
        _ = 0 := hp1
    · intro t1 t2 ht1 ht2 hpar1 hpar2
      have hu1 : p1.1 ^ 2 = I * (t1 ^ 2 - 1) / (t1 ^ 2 + 1) := congr_arg Prod.fst hpar1
      have hv1 : p1.2 ^ 2 = I * (2 * t1) / (t1 ^ 2 + 1) := congr_arg Prod.snd hpar1
      have hu2 : p2.1 ^ 2 = I * (t2 ^ 2 - 1) / (t2 ^ 2 + 1) := congr_arg Prod.fst hpar2
      have hv2 : p2.2 ^ 2 = I * (2 * t2) / (t2 ^ 2 + 1) := congr_arg Prod.snd hpar2
      have hB0 : quarticBranch 0 1 (t1 + t2) (t1 * t2) = (t1 ^ 2 + 1) * (t2 ^ 2 + 1) := by
        dsimp [quarticBranch]; grind
      have hB1 : quarticBranch 1 1 (t1 + t2) (t1 * t2) = (t1 ^ 2 - 1) * (t2 ^ 2 - 1) := by
        dsimp [quarticBranch]; grind
      have hB2 : quarticBranch 2 1 (t1 + t2) (t1 * t2) = t1 * t2 := by
        dsimp [quarticBranch]; grind
      have hden : (t1 ^ 2 + 1) * (t2 ^ 2 + 1) ≠ 0 := mul_ne_zero ht1 ht2
      refine ⟨?_, ?_, ?_⟩
      · rw [mul_pow, hu1, hu2, hB0, hB1, div_mul_div_comm, div_mul_cancel₀ _ hden]
        calc I * (t1 ^ 2 - 1) * (I * (t2 ^ 2 - 1))
            = I ^ 2 * ((t1 ^ 2 - 1) * (t2 ^ 2 - 1)) := by grind
          _ = (-1) * ((t1 ^ 2 - 1) * (t2 ^ 2 - 1)) := by rw [hI]
          _ = -((t1 ^ 2 - 1) * (t2 ^ 2 - 1)) := by grind
      · rw [mul_pow, hv1, hv2, hB0, hB2, div_mul_div_comm, div_mul_cancel₀ _ hden]
        calc I * (2 * t1) * (I * (2 * t2))
            = I ^ 2 * (4 * (t1 * t2)) := by grind
          _ = (-1) * (4 * (t1 * t2)) := by rw [hI]
          _ = -4 * (t1 * t2) := by grind
      · simp only [enriquesFactor]
        rw [hu1, hu2, hv1, hv2, hB0, div_mul_div_comm, div_mul_div_comm,
          add_mul, add_mul, div_mul_cancel₀ _ hden, div_mul_cancel₀ _ hden]
        calc I * (t1 ^ 2 - 1) * (I * (t2 ^ 2 - 1)) +
              I * (2 * t1) * (I * (2 * t2)) +
              1 * ((t1 ^ 2 + 1) * (t2 ^ 2 + 1))
            = I ^ 2 * ((t1 ^ 2 - 1) * (t2 ^ 2 - 1) + 4 * t1 * t2) +
                (t1 ^ 2 + 1) * (t2 ^ 2 + 1) := by grind
          _ = (-1) * ((t1 ^ 2 - 1) * (t2 ^ 2 - 1) + 4 * t1 * t2) +
                (t1 ^ 2 + 1) * (t2 ^ 2 + 1) := by rw [hI]
          _ = 2 * (t1 - t2) ^ 2 := by grind

end OMA.S_mo_455317

theorem OMA.solution : type_of% @OMA.S_mo_455317.main :=
  ⟨OMA.S_mo_455317.part1, OMA.S_mo_455317.part2, OMA.S_mo_455317.part3⟩
