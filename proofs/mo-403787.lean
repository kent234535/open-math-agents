import OMAStatements.S_mo_403787
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Proof for MathOverflow 403787

Proves `OMA.S_mo_403787.main`: every polynomial map `𝔸^n → SO(2)` over `ℂ` or `ℝ`
(given by `p ^ 2 + q ^ 2 = 1` in `MvPolynomial (Fin n) K`) is constant.
Over `ℂ`, factoring `p ^ 2 + q ^ 2 = (p + i q)(p - i q) = 1` shows both factors are units, hence
constant by `MvPolynomial.isUnit_iff_eq_C_of_isReduced`. Over `ℝ`, mapping into `MvPolynomial (Fin n) ℂ`
via `Complex.ofRealHom` reduces to the complex case by injectivity.
-/

private lemma const_of_sq_add_sq_eq_one_complex (n : ℕ)
    (p q : MvPolynomial (Fin n) ℂ) (hpq : p ^ 2 + q ^ 2 = 1) :
    p = MvPolynomial.C (p.coeff 0) ∧ q = MvPolynomial.C (q.coeff 0) := by
  let u : MvPolynomial (Fin n) ℂ := p + MvPolynomial.C Complex.I * q
  let v : MvPolynomial (Fin n) ℂ := p - MvPolynomial.C Complex.I * q
  have huv : u * v = 1 := by
    calc
      u * v = p ^ 2 - (MvPolynomial.C Complex.I) ^ 2 * q ^ 2 := by dsimp [u, v]; ring
      _ = p ^ 2 - MvPolynomial.C (Complex.I ^ 2) * q ^ 2 := by rw [map_pow]
      _ = p ^ 2 + q ^ 2 := by rw [Complex.I_sq, map_neg, map_one]; ring
      _ = 1 := hpq
  have hu : IsUnit u := ⟨⟨u, v, huv, mul_comm u v ▸ huv⟩, rfl⟩
  have hv : IsUnit v := ⟨⟨v, u, mul_comm u v ▸ huv, huv⟩, rfl⟩
  rcases MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hu with ⟨a, _, ha⟩
  rcases MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hv with ⟨b, _, hb⟩
  have hpC : p = MvPolynomial.C ((a + b) / 2) := by
    have h2 : MvPolynomial.C (2⁻¹ : ℂ) * (u + v) = p := by
      have huv_eq : u + v = MvPolynomial.C (2 : ℂ) * p := by
        dsimp [u, v]
        rw [map_ofNat]
        ring
      rw [huv_eq, ← mul_assoc, ← map_mul]
      norm_num
    rw [← h2, ha, hb, ← map_add, ← map_mul]
    congr 1
    ring
  have hqC : q = MvPolynomial.C (-(Complex.I / 2) * (a - b)) := by
    have h2i : MvPolynomial.C (-(Complex.I / 2)) * (u - v) = q := by
      have huv_eq : u - v = MvPolynomial.C (2 * Complex.I) * q := by
        dsimp [u, v]
        rw [map_mul, map_ofNat]
        ring
      rw [huv_eq, ← mul_assoc, ← map_mul]
      have hc : -(Complex.I / 2) * (2 * Complex.I) = 1 := by
        calc
          -(Complex.I / 2) * (2 * Complex.I) = -(Complex.I * Complex.I) := by ring
          _ = -(-1) := by rw [Complex.I_mul_I]
          _ = 1 := by norm_num
      rw [hc, map_one, one_mul]
    rw [← h2i, ha, hb, ← map_sub, ← map_mul]
  refine ⟨?_, ?_⟩
  · rw [hpC]; simp [MvPolynomial.coeff_C]
  · rw [hqC]; simp [MvPolynomial.coeff_C]

/-- Every polynomial map `𝔸^n → SO(2)` over `ℂ` and over `ℝ` is constant. -/
theorem OMA.solution : type_of% @OMA.S_mo_403787.main := by
  refine ⟨const_of_sq_add_sq_eq_one_complex, fun n p q hpq => ?_⟩
  let f : ℝ →+* ℂ := Complex.ofRealHom
  have hmap : (MvPolynomial.map f p) ^ 2 + (MvPolynomial.map f q) ^ 2 = 1 := by
    rw [← map_pow, ← map_pow, ← map_add, hpq, map_one]
  obtain ⟨hp', hq'⟩ :=
    const_of_sq_add_sq_eq_one_complex n (MvPolynomial.map f p) (MvPolynomial.map f q) hmap
  rw [MvPolynomial.coeff_map, ← MvPolynomial.map_C] at hp' hq'
  exact ⟨MvPolynomial.map_injective f Complex.ofReal_injective hp',
    MvPolynomial.map_injective f Complex.ofReal_injective hq'⟩
