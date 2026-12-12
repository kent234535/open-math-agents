import OMAStatements.S_mo_300419

namespace OMA

open OMA.S_mo_300419

private lemma part1_cotangent {K V_W V_Z : Type*} [Field K] [AddCommGroup V_W] [AddCommGroup V_Z]
    (gStar : V_W →+ V_Z) (c : K) :
    (∀ x, cotangentBeta K gStar (cotangentAlpha gStar c x) = 0) ∧
    Function.Surjective (cotangentBeta K gStar) ∧
    (IsShortExactCotangent gStar c ↔ c ≠ 0) := by
  have hcomp : ∀ x, cotangentBeta K gStar (cotangentAlpha gStar c x) = 0 := by
    rintro ⟨a, w⟩
    unfold cotangentBeta cotangentAlpha
    dsimp only
    rw [map_neg, add_neg_cancel]
  have hsurj : Function.Surjective (cotangentBeta K gStar) := by
    intro z
    refine ⟨((0, z), 0), ?_⟩
    unfold cotangentBeta
    dsimp only
    rw [map_zero, add_zero]
  refine ⟨hcomp, hsurj, ?_⟩
  constructor
  · rintro ⟨hinj, _, _⟩ hc0
    have heq : cotangentAlpha gStar c (1, 0) = cotangentAlpha gStar c (0, 0) := by
      unfold cotangentAlpha
      dsimp only
      rw [hc0, zero_mul, zero_mul]
    have h10 : ((1 : K), (0 : V_W)) = (0, 0) := hinj heq
    exact one_ne_zero (congrArg Prod.fst h10)
  · intro hc
    refine ⟨?_, hsurj, ?_⟩
    · rintro ⟨a1, w1⟩ ⟨a2, w2⟩ h
      unfold cotangentAlpha at h
      dsimp only at h
      have h1 : c * a1 = c * a2 := congrArg (fun p => p.1.1) h
      have h2 : -w1 = -w2 := congrArg Prod.snd h
      exact Prod.ext (mul_left_cancel₀ hc h1) (neg_injective h2)
    · rintro ⟨⟨b, z⟩, w⟩
      constructor
      · intro hbeta
        unfold cotangentBeta at hbeta
        dsimp only at hbeta
        refine ⟨(c⁻¹ * b, -w), ?_⟩
        unfold cotangentAlpha
        dsimp only
        have hz : gStar (-w) = z := by
          rw [map_neg]
          exact (eq_neg_of_add_eq_zero_left hbeta).symm
        refine Prod.ext (Prod.ext ?_ hz) (neg_neg w)
        rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
      · rintro ⟨x, hx⟩
        rw [← hx]
        exact hcomp x

private lemma part2_conormal_deriv {K : Type*} [Field K] (u : Polynomial K) (hu : u.eval 0 ≠ 0) :
    conormalDerivCoeff u 1 = u.eval 0 ∧
    (∀ e : ℕ, 2 ≤ e → conormalDerivCoeff u e = 0) ∧
    (∀ e : ℕ, 1 ≤ e → (conormalDerivCoeff u e ≠ 0 ↔ e = 1)) := by
  have h1 : conormalDerivCoeff u 1 = u.eval 0 := by
    unfold conormalDerivCoeff
    rw [pow_one, Polynomial.derivative_mul, Polynomial.derivative_X, mul_one,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, mul_zero, zero_add]
  have hge2 : ∀ e : ℕ, 2 ≤ e → conormalDerivCoeff u e = 0 := by
    intro e he
    unfold conormalDerivCoeff
    rw [Polynomial.derivative_mul, Polynomial.derivative_X_pow, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      zero_pow (by omega : e ≠ 0), zero_pow (by omega : e - 1 ≠ 0)]
    ring
  refine ⟨h1, hge2, ?_⟩
  intro e he
  constructor
  · intro hne
    by_contra he1
    have h2 : 2 ≤ e := by omega
    exact hne (hge2 e h2)
  · rintro rfl
    rw [h1]
    exact hu

private lemma part3_log_residue {K : Type*} [Field K] (u : Polynomial K) (e : ℕ) (he : 1 ≤ e) :
    Polynomial.X * Polynomial.derivative (u * Polynomial.X ^ e) =
      logDerivNumer u e * Polynomial.X ^ e ∧
    (u.eval 0 ≠ 0 → logResidueAtZero u e = (e : K)) := by
  constructor
  · unfold logDerivNumer
    rw [Polynomial.derivative_mul, Polynomial.derivative_X_pow]
    have hpow : Polynomial.X * (Polynomial.X : Polynomial K) ^ (e - 1) = Polynomial.X ^ e := by
      have hsub : e = (e - 1) + 1 := by omega
      conv_rhs => rw [hsub, pow_succ']
    calc Polynomial.X * (Polynomial.derivative u * Polynomial.X ^ e +
            u * (Polynomial.C (e : K) * Polynomial.X ^ (e - 1)))
        = Polynomial.X * Polynomial.derivative u * Polynomial.X ^ e +
            Polynomial.C (e : K) * u * (Polynomial.X * Polynomial.X ^ (e - 1)) := by ring
      _ = Polynomial.X * Polynomial.derivative u * Polynomial.X ^ e +
            Polynomial.C (e : K) * u * Polynomial.X ^ e := by rw [hpow]
      _ = (Polynomial.C (e : K) * u + Polynomial.X * Polynomial.derivative u) * Polynomial.X ^ e := by ring
  · intro hu0
    unfold logResidueAtZero logDerivNumer
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X, zero_mul, add_zero, mul_div_cancel_right₀ _ hu0]

end OMA

open OMA OMA.S_mo_300419 in
theorem OMA.solution : type_of% @OMA.S_mo_300419.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K V_W V_Z _ _ _ gStar c
    exact part1_cotangent gStar c
  · intro K _ u hu
    exact part2_conormal_deriv u hu
  · intro K _ u e he
    exact part3_log_residue u e he
  · intro n e m
    unfold tameResidueMod
    push_cast
    rfl
  · intro n m
    unfold tameResidueMod
    rw [one_mul]
  · intro n e _
    unfold tameResidueMod
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    constructor
    · intro h
      have hneg : (n : ℤ) ∣ -((1 : ℤ) - (e : ℤ)) := dvd_neg.mpr h
      have heq : -((1 : ℤ) - (e : ℤ)) = (e : ℤ) - 1 := by ring
      rwa [heq] at hneg
    · intro h
      have hneg : (n : ℤ) ∣ -((e : ℤ) - 1) := dvd_neg.mpr h
      have heq : -((e : ℤ) - 1) = (1 : ℤ) - (e : ℤ) := by ring
      rwa [heq] at hneg
  · intro n hn h21
    unfold tameResidueMod at h21
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h21
    have hdvd : (n : ℤ) ∣ 1 := by
      have : (n : ℤ) ∣ -((1 : ℤ) - 2) := dvd_neg.mpr h21
      simpa using this
    have hle : (n : ℤ) ≤ 1 := Int.le_of_dvd (by norm_num) hdvd
    omega
