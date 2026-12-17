import OMAStatements.S_mo_361617

namespace OMA.P_mo_361617

open OMA.S_mo_361617

private theorem prodFin_one {R : Type} [CommRing R] :
    ∀ n : Nat, prodFin n (fun _ => (1 : R)) = 1
  | 0 => rfl
  | n + 1 => by simp [prodFin, prodFin_one n]

private theorem prodFin_congr {R : Type} [CommRing R] :
    ∀ (n : Nat) (f g : Nat → R), (∀ i, i < n → f i = g i) → prodFin n f = prodFin n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    simp only [prodFin]
    rw [prodFin_congr n f g (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private theorem prodFin_mul {R : Type} [CommRing R] :
    ∀ (n : Nat) (f g : Nat → R),
      prodFin n (fun i => f i * g i) = prodFin n f * prodFin n g
  | 0, _, _ => by simp [prodFin]
  | n + 1, f, g => by
    simp only [prodFin, prodFin_mul n f g]
    rw [mul_assoc, mul_assoc]
    congr 1
    rw [← mul_assoc, mul_comm (prodFin n g), mul_assoc]

private theorem baseChangeEulerInv_eq {F : Type} [Field F]
    (st : SplitType) (d : Nat) (α : Nat → F) (T : F) :
    baseChangeEulerInv st d α T = eulerInv d α T * twistedEulerInv st d α T := by
  cases st with
  | split =>
    unfold baseChangeEulerInv twistedEulerInv twistChar
    rw [one_mul]
  | inert =>
    simp only [baseChangeEulerInv, twistedEulerInv, eulerInv, twistChar]
    rw [← prodFin_mul]
    apply prodFin_congr
    intro i _
    rw [neg_one_mul, mul_neg, sub_neg_eq_add]
    rw [sub_mul, mul_add, mul_add, one_mul, one_mul, mul_one]
    rw [add_sub_assoc, sub_add_eq_sub_sub, sub_self, zero_sub]
    rw [sub_eq_add_neg]
    congr 2
    rw [sq, sq, mul_assoc, mul_assoc]
    congr 1
    exact mul_left_comm (α i) T T
  | ramified =>
    unfold baseChangeEulerInv twistedEulerInv eulerInv twistChar
    have h1 : prodFin d (fun i => 1 - α i * (0 * T)) = 1 := by
      have hcongr : prodFin d (fun i => 1 - α i * (0 * T)) = prodFin d (fun _ => (1 : F)) := by
        apply prodFin_congr
        intro i _
        rw [zero_mul, mul_zero, sub_zero]
      rw [hcongr, prodFin_one]
    rw [h1, mul_one]

private theorem neg_one_pow_even {F : Type} [Field F] (m : Nat) :
    ((-1 : F) ^ (2 * m)) = 1 := by
  rw [pow_mul]
  have hsq : (-1 : F) ^ 2 = 1 := by
    rw [sq, neg_one_mul, neg_neg]
  rw [hsq, one_pow]

private theorem baseChangeTrace_eq {F : Type} [Field F]
    (st : SplitType) (d k : Nat) (α : Nat → F) (hk : 1 ≤ k) :
    baseChangeTrace st d α k =
      motiveTrace d α k + (twistChar st : F) ^ k * motiveTrace d α k := by
  cases st with
  | split =>
    unfold baseChangeTrace twistChar
    rw [one_pow, one_mul, two_mul]
  | inert =>
    unfold baseChangeTrace twistChar
    by_cases heven : k % 2 = 0
    · simp only [heven, ↓reduceIte]
      have hkEq : k = 2 * (k / 2) := by omega
      rw [hkEq, neg_one_pow_even, one_mul, two_mul]
    · simp only [heven, ↓reduceIte]
      have hkEq : k = 2 * (k / 2) + 1 := by omega
      rw [hkEq, pow_succ, neg_one_pow_even, one_mul, neg_one_mul, add_neg_cancel]
  | ramified =>
    unfold baseChangeTrace twistChar
    have hk0 : k ≠ 0 := by omega
    rw [zero_pow hk0, zero_mul, add_zero]

private theorem twisted_funcEq_iff_baseChange {F : Type} [Field F]
    (ΛM ΛMdual ΛMK ΛMKdual ΛMχ ΛMχdual εM εMK : ℚ → F) (s : ℚ)
    (hMK : ΛMK s = ΛM s * ΛMχ s)
    (hMKdual : ΛMKdual (1 - s) = ΛMdual (1 - s) * ΛMχdual (1 - s))
    (hM : ΛM s = εM s * ΛMdual (1 - s))
    (hεM : εM s ≠ 0)
    (hΛMdual : ΛMdual (1 - s) ≠ 0) :
    (ΛMχ s = (εMK s / εM s) * ΛMχdual (1 - s) ↔
     ΛMK s = εMK s * ΛMKdual (1 - s)) := by
  rw [hMK, hMKdual, hM]
  have hprod :
      (εM s * ΛMdual (1 - s)) * ((εMK s / εM s) * ΛMχdual (1 - s)) =
      εMK s * (ΛMdual (1 - s) * ΛMχdual (1 - s)) := by
    calc
      (εM s * ΛMdual (1 - s)) * ((εMK s / εM s) * ΛMχdual (1 - s))
          = (εM s * (εMK s / εM s)) * (ΛMdual (1 - s) * ΛMχdual (1 - s)) := by
            rw [mul_assoc, ← mul_assoc (ΛMdual (1 - s)), mul_comm (ΛMdual (1 - s)),
              mul_assoc (εMK s / εM s), ← mul_assoc]
      _ = εMK s * (ΛMdual (1 - s) * ΛMχdual (1 - s)) := by
            rw [mul_div_cancel₀ _ hεM]
  constructor
  · intro h
    rw [h, hprod]
  · intro h
    have hne : εM s * ΛMdual (1 - s) ≠ 0 := mul_ne_zero hεM hΛMdual
    apply mul_left_cancel₀ hne
    rw [h, hprod]

private theorem epsilon_involution {F : Type} [Field F]
    (εM εMdual εMK εMKdual : ℚ → F) (s : ℚ)
    (h1 : εM s * εMdual (1 - s) = 1)
    (h2 : εMK s * εMKdual (1 - s) = 1) :
    (εMK s / εM s) * (εMKdual (1 - s) / εMdual (1 - s)) = 1 := by
  rw [div_mul_div_comm, h2, h1, div_one]

private theorem twisted_not_deducible :
    ∃ (ΛM ΛMdual ΛMK ΛMKdual ΛMχ ΛMχdual εM εMdual : ℚ → ℚ),
      (∀ s : ℚ, ΛM s = εM s * ΛMdual (1 - s)) ∧
      (∀ s : ℚ, εM s * εMdual (1 - s) = 1) ∧
      (∀ s : ℚ, ΛMK s = ΛM s * ΛMχ s) ∧
      (∀ s : ℚ, ΛMKdual s = ΛMdual s * ΛMχdual s) ∧
      (∀ c : ℚ, ∃ s : ℚ, ΛMχ s ≠ c * ΛMχdual (1 - s)) := by
  refine ⟨fun _ => 1, fun _ => 1, fun s => s, fun _ => 1,
    fun s => s, fun _ => 1, fun _ => 1, fun _ => 1, ?_, ?_, ?_, ?_, ?_⟩
  · intro _; simp
  · intro _; simp
  · intro _; simp
  · intro _; simp
  · intro c
    refine ⟨c + 1, ?_⟩
    rw [mul_one]
    intro h
    have := congrArg (fun x : ℚ => x - c) h
    simp at this

end OMA.P_mo_361617

theorem OMA.solution : type_of% @OMA.S_mo_361617.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro F _ st d α T
    exact OMA.P_mo_361617.baseChangeEulerInv_eq st d α T
  · intro F _ st d k α hk
    exact OMA.P_mo_361617.baseChangeTrace_eq st d k α hk
  · intro F _ ΛM ΛMdual ΛMK ΛMKdual ΛMχ ΛMχdual εM εMK s hMK hMKdual hM hεM hΛMdual
    exact OMA.P_mo_361617.twisted_funcEq_iff_baseChange
      ΛM ΛMdual ΛMK ΛMKdual ΛMχ ΛMχdual εM εMK s hMK hMKdual hM hεM hΛMdual
  · intro F _ εM εMdual εMK εMKdual s h1 h2
    exact OMA.P_mo_361617.epsilon_involution εM εMdual εMK εMKdual s h1 h2
  · exact OMA.P_mo_361617.twisted_not_deducible
