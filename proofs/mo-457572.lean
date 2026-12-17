import OMAStatements.S_mo_457572

open OMA.S_mo_457572

private lemma cm_vanish_at_inert
    {R : Type*} [CommRing R] {p N D : ℕ} (F : HidaEigenform R p N) (η : ℕ → ℤ)
    (h2 : ∀ x : R, (2 : R) * x = 0 → x = 0)
    (hcm : HasCMBy F η D)
    {ℓ : ℕ} (hℓ : Nat.Prime ℓ) (hnd : ¬ ℓ ∣ D) (hneg : η ℓ = -1) :
    F.coeff ℓ = 0 := by
  have h := hcm ℓ hℓ hnd
  rw [hneg, Int.cast_neg, Int.cast_one, neg_one_mul] at h
  have h2a : (2 : R) * F.coeff ℓ = 0 := by
    calc (2 : R) * F.coeff ℓ = F.coeff ℓ + F.coeff ℓ := two_mul _
      _ = -F.coeff ℓ + F.coeff ℓ := congrArg (· + F.coeff ℓ) h.symm
      _ = 0 := neg_add_cancel _
  exact h2 _ h2a

private lemma legendreSym_nat_eq_zero_iff (q : ℕ) [Fact (Nat.Prime q)] (n : ℕ) :
    legendreSym q (n : ℤ) = 0 ↔ q ∣ n := by
  rw [legendreSym.eq_zero_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact Int.ofNat_dvd

private lemma legendreSym_nat_sq_one (q : ℕ) [Fact (Nat.Prime q)] {n : ℕ} (h : ¬ q ∣ n) :
    legendreSym q (n : ℤ) ^ 2 = 1 := by
  apply legendreSym.sq_one
  intro hdvd
  exact h (Int.ofNat_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd (n : ℤ) q).mp hdvd))

private lemma legendreSym_nat_mul (q : ℕ) [Fact (Nat.Prime q)] (m n : ℕ) :
    legendreSym q ((m * n : ℕ) : ℤ) = legendreSym q (m : ℤ) * legendreSym q (n : ℤ) := by
  rw [Nat.cast_mul, legendreSym.mul]

private lemma legendreSym_nat_pow (q : ℕ) [Fact (Nat.Prime q)] (a r : ℕ) :
    legendreSym q ((a ^ r : ℕ) : ℤ) = legendreSym q (a : ℤ) ^ r := by
  induction r with
  | zero =>
    simp [legendreSym.at_one]
  | succ r ih =>
    rw [pow_succ, legendreSym_nat_mul, ih, pow_succ]

private def twistByLegendre
    {R : Type*} [CommRing R] {p N : ℕ} (F : HidaEigenform R p N)
    (q : ℕ) [Fact (Nat.Prime q)] (hp : Nat.Prime p) (hqp : q ≠ p) :
    HidaEigenform R p (N * q) where
  coeff := fun n => (legendreSym q (n : ℤ) : R) * F.coeff n
  nebentypus := F.nebentypus
  coeff_one := by
    simp [legendreSym.at_one, F.coeff_one]
  coeff_mul_coprime := fun {m n} hcop => by
    rw [legendreSym_nat_mul, Int.cast_mul, F.coeff_mul_coprime hcop]
    ring
  hecke_prime_pow := fun {ℓ} hℓ hnd r => by
    have hq : Nat.Prime q := Fact.out
    have hndNp : ¬ ℓ ∣ N * p := fun h => hnd (dvd_trans h ⟨q, by ring⟩)
    have hq_nd_ℓ : ¬ q ∣ ℓ := fun h => by
      have heq : q = ℓ := (Nat.prime_dvd_prime_iff_eq hq hℓ).mp h
      exact hnd (heq ▸ ⟨N * p, by ring⟩)
    have hsq : (legendreSym q (ℓ : ℤ) : R) ^ 2 = 1 := by
      rw [← Int.cast_pow, legendreSym_nat_sq_one q hq_nd_ℓ, Int.cast_one]
    rw [F.hecke_prime_pow hℓ hndNp r, legendreSym_nat_pow, legendreSym_nat_pow,
      legendreSym_nat_pow, Int.cast_pow, Int.cast_pow, Int.cast_pow]
    set χ : R := (legendreSym q (ℓ : ℤ) : R)
    have hpow2 : χ ^ (r + 2) = χ ^ r := by
      rw [pow_add, hsq, mul_one]
    have hpow2' : χ ^ (r + 2) = χ * χ ^ (r + 1) := by
      rw [pow_succ']
    calc χ ^ (r + 2) * (F.coeff ℓ * F.coeff (ℓ ^ (r + 1)) - F.nebentypus ℓ * F.coeff (ℓ ^ r))
        = χ ^ (r + 2) * (F.coeff ℓ * F.coeff (ℓ ^ (r + 1))) -
            χ ^ (r + 2) * (F.nebentypus ℓ * F.coeff (ℓ ^ r)) := mul_sub _ _ _
      _ = (χ * χ ^ (r + 1)) * (F.coeff ℓ * F.coeff (ℓ ^ (r + 1))) -
            χ ^ r * (F.nebentypus ℓ * F.coeff (ℓ ^ r)) := by
          congr 1
          · rw [hpow2']
          · rw [hpow2]
      _ = χ * F.coeff ℓ * (χ ^ (r + 1) * F.coeff (ℓ ^ (r + 1))) -
            F.nebentypus ℓ * (χ ^ r * F.coeff (ℓ ^ r)) := by ring
  p_ordinary := by
    have hq : Nat.Prime q := Fact.out
    have hq_nd_p : ¬ q ∣ p := (Nat.prime_dvd_prime_iff_eq hq hp).not.mpr hqp
    have hsq : (legendreSym q (p : ℤ) : R) ^ 2 = 1 := by
      rw [← Int.cast_pow, legendreSym_nat_sq_one q hq_nd_p, Int.cast_one]
    have hu : IsUnit (legendreSym q (p : ℤ) : R) := by
      refine isUnit_iff_exists_inv.mpr ⟨(legendreSym q (p : ℤ) : R), ?_⟩
      simpa [sq] using hsq
    exact hu.mul F.p_ordinary

private lemma isQuadraticCharMod_mul_prime
    {η : ℕ → ℤ} {D q : ℕ} (hη : IsQuadraticCharMod η D) (hq : Nat.Prime q) :
    IsQuadraticCharMod (fun n => if q ∣ n then 0 else η n) (D * q) := by
  rcases hη with ⟨h1, hmul, hzero, hpm, hinf⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [hq.not_dvd_one, h1]
  · intro m n
    by_cases hm : q ∣ m
    · have hmn : q ∣ m * n := dvd_mul_of_dvd_left hm n
      simp [hm, hmn]
    · by_cases hn : q ∣ n
      · have hmn : q ∣ m * n := dvd_mul_of_dvd_right hn m
        simp [hm, hn, hmn]
      · have hmn : ¬ q ∣ m * n := fun h =>
          (hq.dvd_mul.mp h).elim hm hn
        simp [hm, hn, hmn, hmul]
  · intro n hncop
    by_cases hqn : q ∣ n
    · simp [hqn]
    · have hcopq : Nat.Coprime n q := (hq.coprime_iff_not_dvd.mpr hqn).symm
      have hncopD : ¬ Nat.Coprime n D := fun hD => hncop (hD.mul_right hcopq)
      simp [hqn, hzero n hncopD]
  · intro n hcop
    have hcopD : Nat.Coprime n D := hcop.coprime_mul_right_right
    have hcopq : Nat.Coprime n q := hcop.coprime_mul_left_right
    have hnq : ¬ q ∣ n := hq.coprime_iff_not_dvd.mp hcopq.symm
    simp [hnq, hpm n hcopD]
  · intro M
    rcases hinf (max M q) with ⟨ℓ, hℓgt, hℓp, hℓndD, hℓneg⟩
    have hMℓ : M < ℓ := lt_of_le_of_lt (le_max_left M q) hℓgt
    have hqℓ : q < ℓ := lt_of_le_of_lt (le_max_right M q) hℓgt
    have hℓ_ne_q : ℓ ≠ q := hqℓ.ne'
    have hq_nd_ℓ : ¬ q ∣ ℓ := (Nat.prime_dvd_prime_iff_eq hq hℓp).not.mpr hqℓ.ne
    have hℓ_nd_q : ¬ ℓ ∣ q := (Nat.prime_dvd_prime_iff_eq hℓp hq).not.mpr hℓ_ne_q
    have hℓ_nd_Dq : ¬ ℓ ∣ D * q := fun h => (hℓp.dvd_mul.mp h).elim hℓndD hℓ_nd_q
    exact ⟨ℓ, hMℓ, hℓp, hℓ_nd_Dq, by simp [hq_nd_ℓ, hℓneg]⟩

private lemma hasCM_twistByLegendre_iff
    {R : Type*} [CommRing R] {p N q : ℕ} (F : HidaEigenform R p N)
    [Fact (Nat.Prime q)] (hp : Nat.Prime p) (hqp : q ≠ p) :
    HasCM (twistByLegendre F q hp hqp) ↔ HasCM F := by
  have hq : Nat.Prime q := Fact.out
  constructor
  · rintro ⟨D, η, hη, hcm⟩
    refine ⟨D * q, fun n => if q ∣ n then 0 else η n,
      isQuadraticCharMod_mul_prime hη hq, ?_⟩
    intro ℓ hℓ hndDq
    have hndD : ¬ ℓ ∣ D := fun h => hndDq (dvd_mul_of_dvd_left h q)
    have hndq : ¬ ℓ ∣ q := fun h => hndDq (dvd_mul_of_dvd_right h D)
    have hℓ_ne_q : ℓ ≠ q := fun heq => hndq (heq ▸ dvd_refl q)
    have hq_nd_ℓ : ¬ q ∣ ℓ := (Nat.prime_dvd_prime_iff_eq hq hℓ).not.mpr hℓ_ne_q.symm
    have hsq : (legendreSym q (ℓ : ℤ) : R) ^ 2 = 1 := by
      rw [← Int.cast_pow, legendreSym_nat_sq_one q hq_nd_ℓ, Int.cast_one]
    have hg := hcm ℓ hℓ hndD
    dsimp only [twistByLegendre] at hg
    simp only [hq_nd_ℓ, ↓reduceIte]
    calc (η ℓ : R) * F.coeff ℓ
        = (η ℓ : R) * ((1 : R) * F.coeff ℓ) := by rw [one_mul]
      _ = (η ℓ : R) * ((legendreSym q (ℓ : ℤ) : R) ^ 2 * F.coeff ℓ) := by rw [hsq]
      _ = (legendreSym q (ℓ : ℤ) : R) *
            ((η ℓ : R) * ((legendreSym q (ℓ : ℤ) : R) * F.coeff ℓ)) := by ring
      _ = (legendreSym q (ℓ : ℤ) : R) * ((legendreSym q (ℓ : ℤ) : R) * F.coeff ℓ) := by rw [hg]
      _ = (legendreSym q (ℓ : ℤ) : R) ^ 2 * F.coeff ℓ := by ring
      _ = F.coeff ℓ := by rw [hsq, one_mul]
  · rintro ⟨D, η, hη, hcm⟩
    refine ⟨D, η, hη, fun ℓ hℓ hndD => ?_⟩
    dsimp only [twistByLegendre]
    calc (η ℓ : R) * ((legendreSym q (ℓ : ℤ) : R) * F.coeff ℓ)
        = (legendreSym q (ℓ : ℤ) : R) * ((η ℓ : R) * F.coeff ℓ) := by ring
      _ = (legendreSym q (ℓ : ℤ) : R) * F.coeff ℓ := by rw [hcm ℓ hℓ hndD]

private def trivialUnitEigenform (p : ℕ) : HidaEigenform ℤ p 1 where
  coeff := fun _ => 1
  nebentypus := fun _ => 0
  coeff_one := rfl
  coeff_mul_coprime := fun _ => by ring
  hecke_prime_pow := fun _ _ _ _ => by simp
  p_ordinary := isUnit_one

private lemma not_hasCM_trivialUnitEigenform (p : ℕ) :
    ¬ HasCM (trivialUnitEigenform p) := by
  rintro ⟨D, η, hη, hcm⟩
  rcases hη.2.2.2.2 0 with ⟨ℓ, _, hℓ, hnd, hneg⟩
  have h0 := cm_vanish_at_inert (trivialUnitEigenform p) η
    (fun x hx => by omega) hcm hℓ hnd hneg
  exact one_ne_zero h0

theorem OMA.solution : type_of% @OMA.S_mo_457572.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ p N D F η h2 hcm ℓ hℓ hnd hneg
    exact cm_vanish_at_inert F η h2 hcm hℓ hnd hneg
  · intro R _ p N q F hp hq _ hqp
    have : Fact (Nat.Prime q) := ⟨hq⟩
    refine ⟨twistByLegendre F q hp hqp, ?_, hasCM_twistByLegendre_iff F hp hqp⟩
    intro n hqn
    dsimp only [twistByLegendre]
    rw [(legendreSym_nat_eq_zero_iff q n).mpr hqn, Int.cast_zero, zero_mul]
  · intro p hp
    let q : ℕ := if p = 3 then 5 else 3
    have hq : Nat.Prime q := by
      dsimp only [q]
      split_ifs <;> decide
    have hqp : q ≠ p := by
      dsimp only [q]
      split_ifs with h <;> omega
    have : Fact (Nat.Prime q) := ⟨hq⟩
    refine ⟨1 * q, twistByLegendre (trivialUnitEigenform p) q hp hqp, ?_, ?_⟩
    · refine ⟨q, hq.one_lt.le, ?_⟩
      dsimp only [twistByLegendre]
      rw [(legendreSym_nat_eq_zero_iff q q).mpr (dvd_refl q), Int.cast_zero, zero_mul]
    · rw [hasCM_twistByLegendre_iff (trivialUnitEigenform p) hp hqp]
      exact not_hasCM_trivialUnitEigenform p
