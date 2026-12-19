import OMAStatements.S_mo_158629

namespace OMA.P_mo_158629

open OMA.S_mo_158629

/-! ### Section 1: Group Structure and `t`-adic Congruence on `OnePlusSeries R` -/

section BasicSeries

variable {R : Type} [CommRing R]

private lemma onePlus_ext {A B : OnePlusSeries R}
    (h : ∀ n : ℕ, PowerSeries.coeff n A.1 = PowerSeries.coeff n B.1) : A = B := by
  apply Subtype.ext
  exact PowerSeries.ext h

private lemma coeff0_eq_one (A : OnePlusSeries R) : PowerSeries.coeff 0 A.1 = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact A.2

private lemma mulSeries_one_right (A : OnePlusSeries R) :
    mulSeries A (oneSeries R) = A := by
  apply Subtype.ext
  exact mul_one A.1

private lemma mulSeries_one_left (A : OnePlusSeries R) :
    mulSeries (oneSeries R) A = A := by
  apply Subtype.ext
  exact one_mul A.1

private lemma mulSeries_assoc (A B C : OnePlusSeries R) :
    mulSeries (mulSeries A B) C = mulSeries A (mulSeries B C) := by
  apply Subtype.ext
  exact mul_assoc A.1 B.1 C.1

private lemma mulSeries_comm (A B : OnePlusSeries R) :
    mulSeries A B = mulSeries B A := by
  apply Subtype.ext
  exact mul_comm A.1 B.1

private lemma isUnit_of_onePlus (A : OnePlusSeries R) : IsUnit A.1 := by
  rw [PowerSeries.isUnit_iff_constantCoeff, A.2]
  exact isUnit_one

private noncomputable def invSeries (A : OnePlusSeries R) : OnePlusSeries R :=
  ⟨↑(isUnit_of_onePlus A).unit⁻¹, by
    have hmul : A.1 * ↑(isUnit_of_onePlus A).unit⁻¹ = 1 := by
      have h : ((isUnit_of_onePlus A).unit : PowerSeries R) * ↑(isUnit_of_onePlus A).unit⁻¹ = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      rw [IsUnit.unit_spec] at h
      exact h
    have hc := congr_arg PowerSeries.constantCoeff hmul
    rw [map_mul, map_one, A.2, one_mul] at hc
    exact hc⟩

private lemma mulSeries_inv_right (A : OnePlusSeries R) :
    mulSeries A (invSeries A) = oneSeries R := by
  apply Subtype.ext
  change A.1 * ↑(isUnit_of_onePlus A).unit⁻¹ = 1
  have h : ((isUnit_of_onePlus A).unit : PowerSeries R) * ↑(isUnit_of_onePlus A).unit⁻¹ = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  rw [IsUnit.unit_spec] at h
  exact h

private lemma mulSeries_inv_left (A : OnePlusSeries R) :
    mulSeries (invSeries A) A = oneSeries R := by
  rw [mulSeries_comm, mulSeries_inv_right]

private lemma pow_neg_eq_inv (P : PowerStructure R) (A : OnePlusSeries R) (m : R) :
    P.pow A (-m) = invSeries (P.pow A m) := by
  have h : mulSeries (P.pow A m) (P.pow A (-m)) = oneSeries R := by
    rw [← P.pow_add, add_neg_cancel, P.pow_zero]
  calc P.pow A (-m)
      = mulSeries (oneSeries R) (P.pow A (-m)) := (mulSeries_one_left _).symm
    _ = mulSeries (mulSeries (invSeries (P.pow A m)) (P.pow A m)) (P.pow A (-m)) := by
        rw [mulSeries_inv_left]
    _ = mulSeries (invSeries (P.pow A m)) (mulSeries (P.pow A m) (P.pow A (-m))) :=
        mulSeries_assoc _ _ _
    _ = mulSeries (invSeries (P.pow A m)) (oneSeries R) := by rw [h]
    _ = invSeries (P.pow A m) := mulSeries_one_right _

private lemma pow_neg_one_eq_inv (P : PowerStructure R) (A : OnePlusSeries R) :
    P.pow A (-1) = invSeries A := by
  rw [pow_neg_eq_inv, P.pow_one]

private lemma mulSeries_congr {N : ℕ} {A A' B B' : OnePlusSeries R}
    (hA : ∀ j < N, PowerSeries.coeff j A.1 = PowerSeries.coeff j A'.1)
    (hB : ∀ j < N, PowerSeries.coeff j B.1 = PowerSeries.coeff j B'.1) :
    ∀ j < N, PowerSeries.coeff j (mulSeries A B).1 = PowerSeries.coeff j (mulSeries A' B').1 := by
  intro j hj
  change PowerSeries.coeff j (A.1 * B.1) = PowerSeries.coeff j (A'.1 * B'.1)
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp_eq : p.1 + p.2 = j := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have hp1 : p.1 < N := by omega
  have hp2 : p.2 < N := by omega
  rw [hA p.1 hp1, hB p.2 hp2]

private lemma invSeries_congr {N : ℕ} {A B : OnePlusSeries R}
    (hAB : ∀ j < N, PowerSeries.coeff j A.1 = PowerSeries.coeff j B.1) :
    ∀ j < N, PowerSeries.coeff j (invSeries A).1 = PowerSeries.coeff j (invSeries B).1 := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    cases j with
    | zero =>
      rw [coeff0_eq_one, coeff0_eq_one]
    | succ k =>
      have h1 : PowerSeries.coeff (k + 1) (mulSeries A (invSeries A)).1 =
          PowerSeries.coeff (k + 1) (mulSeries B (invSeries B)).1 := by
        rw [mulSeries_inv_right, mulSeries_inv_right]
      change PowerSeries.coeff (k + 1) (A.1 * (invSeries A).1) =
        PowerSeries.coeff (k + 1) (B.1 * (invSeries B).1) at h1
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ] at h1
      simp only [coeff0_eq_one, one_mul] at h1
      have hsum :
          ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
              PowerSeries.coeff (p.1 + 1) A.1 * PowerSeries.coeff p.2 (invSeries A).1 =
            ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
              PowerSeries.coeff (p.1 + 1) B.1 * PowerSeries.coeff p.2 (invSeries B).1 := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have hp_eq : p.1 + p.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        rw [hAB (p.1 + 1) (by omega), ih p.2 (by omega) (by omega)]
      rw [hsum] at h1
      exact add_right_cancel h1

private lemma coeff_mulSeries_of_one_mod_lt {k : ℕ} {A C : OnePlusSeries R}
    (hC : ∀ j, 1 ≤ j → j < k → PowerSeries.coeff j C.1 = 0) :
    ∀ j < k, PowerSeries.coeff j (mulSeries A C).1 = PowerSeries.coeff j A.1 := by
  intro j hj
  change PowerSeries.coeff j (A.1 * C.1) = PowerSeries.coeff j A.1
  rw [PowerSeries.coeff_mul]
  have hmem : (j, 0) ∈ Finset.HasAntidiagonal.antidiagonal j := Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero j)
  rw [Finset.sum_eq_single (j, 0)]
  · rw [coeff0_eq_one, mul_one]
  · intro p hp hne
    have hp_eq : p.1 + p.2 = j := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hp2_ne : p.2 ≠ 0 := by
      intro h0
      apply hne
      ext
      · omega
      · exact h0
    rw [hC p.2 (by omega) (by omega), mul_zero]
  · intro hnot; exact (hnot hmem).elim

private lemma coeff_mulSeries_of_one_mod_eq {k : ℕ} (hk : 1 ≤ k) {A C : OnePlusSeries R}
    (hC : ∀ j, 1 ≤ j → j < k → PowerSeries.coeff j C.1 = 0) :
    PowerSeries.coeff k (mulSeries A C).1 =
      PowerSeries.coeff k A.1 + PowerSeries.coeff k C.1 := by
  change PowerSeries.coeff k (A.1 * C.1) = PowerSeries.coeff k A.1 + PowerSeries.coeff k C.1
  rw [PowerSeries.coeff_mul]
  have hsplit : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, PowerSeries.coeff p.1 A.1 * PowerSeries.coeff p.2 C.1 =
      (PowerSeries.coeff 0 A.1 * PowerSeries.coeff k C.1) +
        (PowerSeries.coeff k A.1 * PowerSeries.coeff 0 C.1) := by
    have h0k : (0, k) ∈ Finset.HasAntidiagonal.antidiagonal k := Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add k)
    have hk0 : (k, 0) ∈ Finset.HasAntidiagonal.antidiagonal k := Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero k)
    have hne : (0, k) ≠ (k, 0) := by
      intro h
      have := congr_arg Prod.fst h
      omega
    rw [← Finset.add_sum_erase _ _ h0k]
    have hk0' : (k, 0) ∈ (Finset.HasAntidiagonal.antidiagonal k).erase (0, k) :=
      Finset.mem_erase.mpr ⟨hne.symm, hk0⟩
    rw [← Finset.add_sum_erase _ _ hk0']
    have hrest : ∑ p ∈ ((Finset.HasAntidiagonal.antidiagonal k).erase (0, k)).erase (k, 0),
        PowerSeries.coeff p.1 A.1 * PowerSeries.coeff p.2 C.1 = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      have hp1 : p ≠ (k, 0) := (Finset.mem_erase.mp hp).1
      have hp2 : p ≠ (0, k) := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
      have hpmem : p ∈ Finset.HasAntidiagonal.antidiagonal k :=
        (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2
      have hp_eq : p.1 + p.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hpmem
      have hpos : 1 ≤ p.2 := by
        by_contra h0
        apply hp1
        ext <;> omega
      have hlt : p.2 < k := by
        by_contra hge
        apply hp2
        ext <;> omega
      rw [hC p.2 hpos hlt, mul_zero]
    rw [hrest, add_zero]
  rw [hsplit, coeff0_eq_one, coeff0_eq_one, one_mul, mul_one, add_comm]

private lemma substPow_coeff (k : ℕ) (A : OnePlusSeries R) (n : ℕ) :
    PowerSeries.coeff n (substPow k A).1 =
      if k ∣ n then PowerSeries.coeff (n / k) A.1 else 0 := by
  dsimp only [substPow, substPowRaw]
  exact PowerSeries.coeff_mk n _

private lemma substPow_coeff_lt {k : ℕ} {j : ℕ} (hj1 : 1 ≤ j) (hjk : j < k)
    (A : OnePlusSeries R) :
    PowerSeries.coeff j (substPow k A).1 = 0 := by
  rw [substPow_coeff, if_neg]
  intro hdvd
  have hle := Nat.le_of_dvd (by omega) hdvd
  omega

private lemma substPow_coeff_self {k : ℕ} (hk : 1 ≤ k) (A : OnePlusSeries R) :
    PowerSeries.coeff k (substPow k A).1 = PowerSeries.coeff 1 A.1 := by
  rw [substPow_coeff, if_pos (dvd_refl k), Nat.div_self (by omega)]

private lemma pow_of_one_mod {k : ℕ} (hk : 1 ≤ k) (P : PowerStructure R)
    (A : OnePlusSeries R) (hA : ∀ j, 1 ≤ j → j < k → PowerSeries.coeff j A.1 = 0) (m : R) :
    (∀ j, 1 ≤ j → j < k → PowerSeries.coeff j (P.pow A m).1 = 0) ∧
    PowerSeries.coeff k (P.pow A m).1 = m * PowerSeries.coeff k A.1 := by
  set c : R := PowerSeries.coeff k A.1
  let E : OnePlusSeries R := P.pow (substPow k (oneSubX R)) (-c)
  have hE_eq : E = substPow k (P.pow (oneSubX R) (-c)) := P.pow_substPow k hk (oneSubX R) (-c)
  have hAE : ∀ j < k + 1, PowerSeries.coeff j A.1 = PowerSeries.coeff j E.1 := by
    intro j hj
    rw [hE_eq]
    by_cases hj0 : j = 0
    · subst hj0; rw [coeff0_eq_one, coeff0_eq_one]
    · by_cases hjk : j < k
      · rw [hA j (by omega) hjk, substPow_coeff_lt (by omega) hjk]
      · have hjeq : j = k := by omega
        subst hjeq
        rw [substPow_coeff_self hk, P.oneSubX_neg_coeff1 c]
  have hpow_congr := P.pow_congr (k + 1) A E m hAE
  have hEm : P.pow E m = substPow k (P.pow (oneSubX R) (-(m * c))) := by
    dsimp only [E]
    rw [← P.pow_mul, P.pow_substPow k hk]
    have hmc : -c * m = -(m * c) := by ring
    rw [hmc]
  constructor
  · intro j hj1 hjk
    rw [hpow_congr j (by omega), hEm, substPow_coeff_lt hj1 hjk]
  · rw [hpow_congr k (by omega), hEm, substPow_coeff_self hk, P.oneSubX_neg_coeff1 (m * c)]

end BasicSeries

/-! ### Section 2: GZLMH Euler-Product Representation & Determination Theorem (Part 1) -/

section EulerProduct

variable {R : Type} [CommRing R]

private lemma prodSeries_zero (f : ℕ → OnePlusSeries R) :
    prodSeries 0 f = oneSeries R := rfl

private lemma prodSeries_succ (N : ℕ) (f : ℕ → OnePlusSeries R) :
    prodSeries (N + 1) f = mulSeries (prodSeries N f) (f (N + 1)) := rfl

private lemma prodSeries_congr {N : ℕ} {f g : ℕ → OnePlusSeries R}
    (h : ∀ k, 1 ≤ k → k ≤ N → f k = g k) :
    prodSeries N f = prodSeries N g := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [prodSeries_succ, prodSeries_succ, ih (fun k hk1 hkN => h k hk1 (by omega)),
      h (N + 1) (by omega) (le_refl _)]

private lemma pow_prodSeries (P : PowerStructure R) (N : ℕ) (f : ℕ → OnePlusSeries R) (m : R) :
    P.pow (prodSeries N f) m = prodSeries N (fun k => P.pow (f k) m) := by
  induction N with
  | zero =>
    rw [prodSeries_zero, prodSeries_zero]
    have h0 : P.pow (oneSeries R) 0 = oneSeries R := P.pow_zero (oneSeries R)
    rw [← h0, ← P.pow_mul, zero_mul, P.pow_zero]
  | succ N ih =>
    rw [prodSeries_succ, prodSeries_succ, P.mul_pow, ih]

private noncomputable def eulerPrefix (P : PowerStructure R) (A : OnePlusSeries R) :
    ℕ → (ℕ → R)
  | 0 => fun _ => 0
  | k + 1 =>
    let prev := eulerPrefix P A k
    let Q := prodSeries k (fun i => P.pow (substPow i (oneSubX R)) (-prev i))
    let c := PowerSeries.coeff (k + 1) (mulSeries A (invSeries Q)).1
    fun j => if j = k + 1 then c else prev j

private lemma eulerPrefix_stable (P : PowerStructure R) (A : OnePlusSeries R) :
    ∀ (N M j : ℕ), j ≤ N → N ≤ M → eulerPrefix P A M j = eulerPrefix P A N j := by
  intro N M
  induction M with
  | zero =>
    intro j hj hNM
    have hN : N = 0 := by omega
    subst hN; rfl
  | succ M ih =>
    intro j hj hNM
    by_cases hEq : N = M + 1
    · subst hEq; rfl
    · have hle : N ≤ M := by omega
      have hjne : j ≠ M + 1 := by omega
      change (if j = M + 1 then _ else eulerPrefix P A M j) = eulerPrefix P A N j
      rw [if_neg hjne]
      exact ih j hj hle

private lemma euler_product_exists_unique (P : PowerStructure R) (A : OnePlusSeries R) :
    ∃ b : ℕ → R,
      (∀ N : ℕ, ∀ j ≤ N,
        PowerSeries.coeff j (prodSeries N (fun k => P.pow (substPow k (oneSubX R)) (-b k))).1 =
          PowerSeries.coeff j A.1) ∧
      (∀ b' : ℕ → R,
        (∀ N : ℕ, ∀ j ≤ N,
          PowerSeries.coeff j (prodSeries N (fun k => P.pow (substPow k (oneSubX R)) (-b' k))).1 =
            PowerSeries.coeff j A.1) →
        ∀ k ≥ 1, b' k = b k) := by
  let b : ℕ → R := fun k => eulerPrefix P A k k
  have hb_eq : ∀ N k, k ≤ N → eulerPrefix P A N k = b k :=
    fun N k hk => eulerPrefix_stable P A k N k (le_refl k) hk
  have hex : ∀ N : ℕ, ∀ j ≤ N,
      PowerSeries.coeff j (prodSeries N (fun k => P.pow (substPow k (oneSubX R)) (-b k))).1 =
        PowerSeries.coeff j A.1 := by
    intro N
    induction N with
    | zero =>
      intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      rw [prodSeries_zero, coeff0_eq_one, coeff0_eq_one]
    | succ N ih =>
      set Q : OnePlusSeries R := prodSeries N (fun k => P.pow (substPow k (oneSubX R)) (-b k))
      have hQ_pref : Q = prodSeries N (fun i => P.pow (substPow i (oneSubX R)) (-eulerPrefix P A N i)) := by
        refine prodSeries_congr fun i _ hiN => ?_
        rw [hb_eq N i hiN]
      have hC_lt : ∀ j, 1 ≤ j → j < N + 1 →
          PowerSeries.coeff j (mulSeries A (invSeries Q)).1 = 0 := by
        intro j hj1 hjN
        have hQA : ∀ i < N + 1, PowerSeries.coeff i A.1 = PowerSeries.coeff i Q.1 :=
          fun i hi => (ih i (by omega)).symm
        have hmul := mulSeries_congr (B := invSeries Q) (B' := invSeries Q) hQA (fun _ _ => rfl) j hjN
        rw [mulSeries_inv_right] at hmul
        rw [hmul]
        change PowerSeries.coeff j (1 : PowerSeries R) = 0
        rw [PowerSeries.coeff_one, if_neg (by omega)]
      have hF_eq : P.pow (substPow (N + 1) (oneSubX R)) (-b (N + 1)) =
          substPow (N + 1) (P.pow (oneSubX R) (-b (N + 1))) :=
        P.pow_substPow (N + 1) (by omega) (oneSubX R) (-b (N + 1))
      have hF_lt : ∀ j, 1 ≤ j → j < N + 1 →
          PowerSeries.coeff j (P.pow (substPow (N + 1) (oneSubX R)) (-b (N + 1))).1 = 0 := by
        intro j hj1 hjN
        rw [hF_eq, substPow_coeff_lt hj1 hjN]
      have hF_self : PowerSeries.coeff (N + 1) (P.pow (substPow (N + 1) (oneSubX R)) (-b (N + 1))).1 =
          b (N + 1) := by
        rw [hF_eq, substPow_coeff_self (by omega), P.oneSubX_neg_coeff1]
      have hb_next : b (N + 1) = PowerSeries.coeff (N + 1) (mulSeries A (invSeries Q)).1 := by
        dsimp only [b, eulerPrefix]
        rw [if_pos rfl, ← hQ_pref]
      intro j hj
      rw [prodSeries_succ]
      by_cases hjlt : j < N + 1
      · rw [coeff_mulSeries_of_one_mod_lt hF_lt j hjlt, ih j (by omega)]
      · have hjeq : j = N + 1 := by omega
        subst hjeq
        rw [coeff_mulSeries_of_one_mod_eq (by omega) hF_lt, hF_self, hb_next]
        have hrec := coeff_mulSeries_of_one_mod_eq (k := N + 1) (by omega) (A := Q) hC_lt
        have hQC : mulSeries Q (mulSeries A (invSeries Q)) = A := by
          rw [mulSeries_comm A (invSeries Q), ← mulSeries_assoc, mulSeries_inv_right, mulSeries_one_left]
        rw [hQC] at hrec
        exact hrec.symm
  refine ⟨b, hex, ?_⟩
  intro b' hb' k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk1
    cases k with
    | zero => omega
    | succ N =>
      set Q : OnePlusSeries R := prodSeries N (fun i => P.pow (substPow i (oneSubX R)) (-b i))
      have hQ' : prodSeries N (fun i => P.pow (substPow i (oneSubX R)) (-b' i)) = Q := by
        refine prodSeries_congr fun i hi1 hiN => ?_
        rw [ih i (by omega) hi1]
      have h1 := hex (N + 1) (N + 1) (le_refl _)
      have h2 := hb' (N + 1) (N + 1) (le_refl _)
      rw [prodSeries_succ] at h1 h2
      rw [hQ'] at h2
      have hF_lt : ∀ r : R, ∀ j, 1 ≤ j → j < N + 1 →
          PowerSeries.coeff j (P.pow (substPow (N + 1) (oneSubX R)) (-r)).1 = 0 := by
        intro r j hj1 hjN
        rw [P.pow_substPow (N + 1) (by omega), substPow_coeff_lt hj1 hjN]
      have hF_self : ∀ r : R,
          PowerSeries.coeff (N + 1) (P.pow (substPow (N + 1) (oneSubX R)) (-r)).1 = r := by
        intro r
        rw [P.pow_substPow (N + 1) (by omega), substPow_coeff_self (by omega), P.oneSubX_neg_coeff1]
      rw [coeff_mulSeries_of_one_mod_eq (by omega) (hF_lt (b (N + 1))), hF_self] at h1
      rw [coeff_mulSeries_of_one_mod_eq (by omega) (hF_lt (b' (N + 1))), hF_self] at h2
      exact add_left_cancel (h2.trans h1.symm)

private lemma powerStructure_determined_by_oneSubX (P₁ P₂ : PowerStructure R)
    (hagree : ∀ m : R, P₁.pow (oneSubX R) (-m) = P₂.pow (oneSubX R) (-m)) :
    ∀ A m, P₁.pow A m = P₂.pow A m := by
  intro A m
  obtain ⟨b, hb, _⟩ := euler_product_exists_unique P₁ A
  apply onePlus_ext
  intro N
  let Q : OnePlusSeries R := prodSeries N (fun k => P₁.pow (substPow k (oneSubX R)) (-b k))
  have hQA : ∀ j < N + 1, PowerSeries.coeff j A.1 = PowerSeries.coeff j Q.1 :=
    fun j hj => (hb N j (by omega)).symm
  have h1 := P₁.pow_congr (N + 1) A Q m hQA N (by omega)
  have h2 := P₂.pow_congr (N + 1) A Q m hQA N (by omega)
  have hQ_eq : P₁.pow Q m = P₂.pow Q m := by
    have hQ2 : Q = prodSeries N (fun k => P₂.pow (substPow k (oneSubX R)) (-b k)) := by
      refine prodSeries_congr fun k hk1 _ => ?_
      rw [P₁.pow_substPow k hk1, P₂.pow_substPow k hk1, hagree (b k)]
    rw [pow_prodSeries P₁]
    conv_rhs => rw [hQ2, pow_prodSeries P₂]
    refine prodSeries_congr fun k hk1 _ => ?_
    rw [← P₁.pow_mul, ← P₂.pow_mul, P₁.pow_substPow k hk1, P₂.pow_substPow k hk1]
    have hneg : -b k * m = -(b k * m) := by ring
    rw [hneg, hagree (b k * m)]
  rw [h1, h2, hQ_eq]

end EulerProduct

/-! ### Section 3: Exact Characterization of Exponents `A = B^m` (Part 2) -/

section ExponentCharacterization

variable {R : Type} [CommRing R]

private lemma bijective_of_isUnit (P : PowerStructure R) (m : R) (hm : IsUnit m) :
    Function.Bijective (fun B : OnePlusSeries R => P.pow B m) := by
  refine ⟨?_, ?_⟩
  · intro B₁ B₂ hEq
    have h1 := congr_arg (fun X => P.pow X ↑hm.unit⁻¹) hEq
    rw [← P.pow_mul, ← P.pow_mul] at h1
    have hmul : m * ↑hm.unit⁻¹ = 1 := by
      have h : (hm.unit : R) * ↑hm.unit⁻¹ = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      rw [IsUnit.unit_spec] at h
      exact h
    rw [hmul, P.pow_one, P.pow_one] at h1
    exact h1
  · intro A
    refine ⟨P.pow A ↑hm.unit⁻¹, ?_⟩
    dsimp only
    rw [← P.pow_mul]
    have hmul : ↑hm.unit⁻¹ * m = 1 := by
      have h : (↑hm.unit⁻¹ : R) * (hm.unit : R) = 1 := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      rw [IsUnit.unit_spec] at h
      exact h
    rw [hmul, P.pow_one]

private lemma injective_of_nonZeroDiv (P : PowerStructure R) (m : R)
    (hm : ∀ x : R, m * x = 0 → x = 0) :
    Function.Injective (fun B : OnePlusSeries R => P.pow B m) := by
  intro B₁ B₂ hEq
  dsimp only at hEq
  let C : OnePlusSeries R := mulSeries B₁ (invSeries B₂)
  have hCm : P.pow C m = oneSeries R := by
    dsimp only [C]
    rw [P.mul_pow, hEq, ← pow_neg_one_eq_inv P B₂, ← P.pow_mul, ← P.pow_add]
    have h0 : m + -1 * m = 0 := by ring
    rw [h0, P.pow_zero]
  have hC1 : ∀ k ≥ 1, PowerSeries.coeff k C.1 = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      have hprev : ∀ j, 1 ≤ j → j < k → PowerSeries.coeff j C.1 = 0 :=
        fun j hj1 hjk => ih j hjk hj1
      have hcoeff := (pow_of_one_mod hk P C hprev m).2
      rw [hCm] at hcoeff
      have h0 : PowerSeries.coeff k (oneSeries R).1 = 0 := by
        change PowerSeries.coeff k (1 : PowerSeries R) = 0
        rw [PowerSeries.coeff_one, if_neg (by omega)]
      rw [h0] at hcoeff
      exact hm _ hcoeff.symm
  have hC_eq : C = oneSeries R := by
    apply onePlus_ext
    intro n
    cases n with
    | zero => rw [coeff0_eq_one, coeff0_eq_one]
    | succ k =>
      rw [hC1 (k + 1) (by omega)]
      change 0 = PowerSeries.coeff (k + 1) (1 : PowerSeries R)
      rw [PowerSeries.coeff_one, if_neg (by omega)]
  calc B₁ = mulSeries B₁ (oneSeries R) := (mulSeries_one_right B₁).symm
    _ = mulSeries B₁ (mulSeries (invSeries B₂) B₂) := by rw [mulSeries_inv_left]
    _ = mulSeries C B₂ := (mulSeries_assoc B₁ (invSeries B₂) B₂).symm
    _ = mulSeries (oneSeries R) B₂ := by rw [hC_eq]
    _ = B₂ := mulSeries_one_left B₂

private lemma truncSeries_coeff (k : ℕ) (b : ℕ → R) (n : ℕ) :
    PowerSeries.coeff n (truncSeries k b).1 =
      if n = 0 then 1 else if n < k then b n else 0 := by
  dsimp only [truncSeries]
  exact PowerSeries.coeff_mk n _

private lemma exponent_characterization (P : PowerStructure R) (m : R)
    (A : OnePlusSeries R) :
    ((∃ B : OnePlusSeries R, P.pow B m = A) → m ∣ PowerSeries.coeff 1 A.1) ∧
    ((∃ B : OnePlusSeries R, P.pow B m = A) ↔
      ∃ b : ℕ → R, b 0 = 1 ∧
        ∀ k ≥ 1,
          PowerSeries.coeff k (mulSeries A (P.pow (truncSeries k b) (-m))).1 = m * b k) := by
  have hdiv : (∃ B : OnePlusSeries R, P.pow B m = A) → m ∣ PowerSeries.coeff 1 A.1 := by
    rintro ⟨B, rfl⟩
    refine ⟨PowerSeries.coeff 1 B.1, ?_⟩
    exact (pow_of_one_mod (le_refl 1) P B (fun j hj1 hj2 => by omega) m).2
  refine ⟨hdiv, ?_⟩
  constructor
  · rintro ⟨B, rfl⟩
    let b : ℕ → R := fun n => PowerSeries.coeff n B.1
    refine ⟨b, coeff0_eq_one B, fun k hk => ?_⟩
    set T : OnePlusSeries R := truncSeries k b
    set C : OnePlusSeries R := mulSeries B (invSeries T)
    have hBT : ∀ j < k, PowerSeries.coeff j B.1 = PowerSeries.coeff j T.1 := by
      intro j hj
      rw [truncSeries_coeff]
      by_cases hj0 : j = 0
      · subst hj0; rw [if_pos rfl, coeff0_eq_one]
      · rw [if_neg hj0, if_pos hj]
    have hC_lt : ∀ j, 1 ≤ j → j < k → PowerSeries.coeff j C.1 = 0 := by
      intro j hj1 hjk
      have hmul := mulSeries_congr (B := invSeries T) (B' := invSeries T) hBT (fun _ _ => rfl) j hjk
      rw [mulSeries_inv_right] at hmul
      rw [hmul]
      change PowerSeries.coeff j (1 : PowerSeries R) = 0
      rw [PowerSeries.coeff_one, if_neg (by omega)]
    have hC_k : PowerSeries.coeff k C.1 = b k := by
      have hrec := coeff_mulSeries_of_one_mod_eq hk (A := T) hC_lt
      have hTC : mulSeries T C = B := by
        dsimp only [C]
        rw [mulSeries_comm B (invSeries T), ← mulSeries_assoc, mulSeries_inv_right, mulSeries_one_left]
      rw [hTC] at hrec
      have hTk : PowerSeries.coeff k T.1 = 0 := by
        rw [truncSeries_coeff, if_neg (by omega), if_neg (lt_irrefl k)]
      rw [hTk, zero_add] at hrec
      exact hrec.symm
    have hEq : mulSeries (P.pow B m) (P.pow T (-m)) = P.pow C m := by
      dsimp only [C]
      rw [P.mul_pow, ← pow_neg_one_eq_inv P T, ← P.pow_mul]
      have h1 : (-1 : R) * m = -m := by ring
      rw [h1]
    rw [hEq, (pow_of_one_mod hk P C hC_lt m).2, hC_k]
  · rintro ⟨b, hb0, hb⟩
    let B : OnePlusSeries R := ⟨PowerSeries.mk b, by rw [PowerSeries.constantCoeff_mk, hb0]⟩
    refine ⟨B, ?_⟩
    have hB_coeff : ∀ n, PowerSeries.coeff n B.1 = b n := fun n => PowerSeries.coeff_mk n b
    have hind : ∀ N : ℕ, ∀ j ≤ N, PowerSeries.coeff j (P.pow B m).1 = PowerSeries.coeff j A.1 := by
      intro N
      induction N with
      | zero =>
        intro j hj
        have hj0 : j = 0 := by omega
        subst hj0
        rw [coeff0_eq_one, coeff0_eq_one]
      | succ N ih =>
        let k := N + 1
        have hk : 1 ≤ k := by omega
        set T : OnePlusSeries R := truncSeries k b
        set C : OnePlusSeries R := mulSeries B (invSeries T)
        set Rem : OnePlusSeries R := mulSeries A (P.pow T (-m))
        have hBT : ∀ j < k, PowerSeries.coeff j B.1 = PowerSeries.coeff j T.1 := by
          intro j hj
          rw [hB_coeff, truncSeries_coeff]
          by_cases hj0 : j = 0
          · subst hj0; rw [if_pos rfl, hb0]
          · rw [if_neg hj0, if_pos hj]
        have hC_lt : ∀ j, 1 ≤ j → j < k → PowerSeries.coeff j C.1 = 0 := by
          intro j hj1 hjk
          have hmul := mulSeries_congr (B := invSeries T) (B' := invSeries T) hBT (fun _ _ => rfl) j hjk
          rw [mulSeries_inv_right] at hmul
          rw [hmul]
          change PowerSeries.coeff j (1 : PowerSeries R) = 0
          rw [PowerSeries.coeff_one, if_neg (by omega)]
        have hC_k : PowerSeries.coeff k C.1 = b k := by
          have hrec := coeff_mulSeries_of_one_mod_eq hk (A := T) hC_lt
          have hTC : mulSeries T C = B := by
            dsimp only [C]
            rw [mulSeries_comm B (invSeries T), ← mulSeries_assoc, mulSeries_inv_right, mulSeries_one_left]
          rw [hTC, hB_coeff] at hrec
          have hTk : PowerSeries.coeff k T.1 = 0 := by
            rw [truncSeries_coeff, if_neg (by omega), if_neg (lt_irrefl k)]
          rw [hTk, zero_add] at hrec
          exact hrec.symm
        have hTmA : ∀ j < k, PowerSeries.coeff j (P.pow T m).1 = PowerSeries.coeff j A.1 := by
          intro j hj
          rw [← P.pow_congr k B T m hBT j hj, ih j (by omega)]
        have hRem_lt : ∀ j, 1 ≤ j → j < k → PowerSeries.coeff j Rem.1 = 0 := by
          intro j hj1 hjk
          dsimp only [Rem]
          have hmul := mulSeries_congr (B := P.pow T (-m)) (B' := P.pow T (-m)) (fun i hi => (hTmA i hi).symm) (fun _ _ => rfl) j hjk
          rw [← P.pow_add, add_neg_cancel, P.pow_zero] at hmul
          rw [hmul]
          change PowerSeries.coeff j (1 : PowerSeries R) = 0
          rw [PowerSeries.coeff_one, if_neg (by omega)]
        have hCm_eq : ∀ j < k + 1, PowerSeries.coeff j (P.pow C m).1 = PowerSeries.coeff j Rem.1 := by
          intro j hj
          by_cases hj0 : j = 0
          · subst hj0; rw [coeff0_eq_one, coeff0_eq_one]
          · by_cases hjk : j < k
            · rw [(pow_of_one_mod hk P C hC_lt m).1 j (by omega) hjk, hRem_lt j (by omega) hjk]
            · have hjeq : j = k := by omega
              subst hjeq
              rw [(pow_of_one_mod hk P C hC_lt m).2, hC_k, hb k hk]
        have hBm : P.pow B m = mulSeries (P.pow T m) (P.pow C m) := by
          rw [← P.mul_pow]
          have hTC : mulSeries T C = B := by
            dsimp only [C]
            rw [mulSeries_comm B (invSeries T), ← mulSeries_assoc, mulSeries_inv_right, mulSeries_one_left]
          rw [hTC]
        have hA_eq : A = mulSeries (P.pow T m) Rem := by
          dsimp only [Rem]
          rw [mulSeries_comm A (P.pow T (-m)), ← mulSeries_assoc, ← P.pow_add,
            add_neg_cancel, P.pow_zero, mulSeries_one_left]
        intro j hj
        rw [hBm, hA_eq]
        exact mulSeries_congr (A := P.pow T m) (A' := P.pow T m) (fun _ _ => rfl) hCm_eq j (by omega)
    apply onePlus_ext
    intro n
    exact hind n n (le_refl n)

end ExponentCharacterization

/-! ### Section 4: Canonical Power Structure on `ℤ` and Concrete Obstruction (Part 3) -/

section IntPowerStructure

private noncomputable def npowSeries {R : Type} [CommRing R]
    (A : OnePlusSeries R) : ℕ → OnePlusSeries R
  | 0 => oneSeries R
  | n + 1 => mulSeries (npowSeries A n) A

private noncomputable def zpowSeries {R : Type} [CommRing R]
    (A : OnePlusSeries R) : ℤ → OnePlusSeries R
  | Int.ofNat n => npowSeries A n
  | Int.negSucc n => invSeries (npowSeries A (n + 1))

private lemma npowSeries_add {R : Type} [CommRing R] (A : OnePlusSeries R) (m n : ℕ) :
    npowSeries A (m + n) = mulSeries (npowSeries A m) (npowSeries A n) := by
  induction n with
  | zero => rw [add_zero]; exact (mulSeries_one_right _).symm
  | succ n ih =>
    change mulSeries (npowSeries A (m + n)) A = mulSeries (npowSeries A m) (mulSeries (npowSeries A n) A)
    rw [ih, mulSeries_assoc]

private lemma mul_npowSeries {R : Type} [CommRing R] (A B : OnePlusSeries R) (n : ℕ) :
    npowSeries (mulSeries A B) n = mulSeries (npowSeries A n) (npowSeries B n) := by
  induction n with
  | zero => exact (mulSeries_one_right _).symm
  | succ n ih =>
    change mulSeries (npowSeries (mulSeries A B) n) (mulSeries A B) =
      mulSeries (mulSeries (npowSeries A n) A) (mulSeries (npowSeries B n) B)
    rw [ih]
    apply Subtype.ext
    change (npowSeries A n).1 * (npowSeries B n).1 * (A.1 * B.1) =
      (npowSeries A n).1 * A.1 * ((npowSeries B n).1 * B.1)
    ring

private lemma invSeries_mul {R : Type} [CommRing R] (A B : OnePlusSeries R) :
    invSeries (mulSeries A B) = mulSeries (invSeries A) (invSeries B) := by
  have h : mulSeries (mulSeries A B) (mulSeries (invSeries A) (invSeries B)) = oneSeries R := by
    apply Subtype.ext
    have hA : A.1 * (invSeries A).1 = 1 := congr_arg Subtype.val (mulSeries_inv_right A)
    have hB : B.1 * (invSeries B).1 = 1 := congr_arg Subtype.val (mulSeries_inv_right B)
    change A.1 * B.1 * ((invSeries A).1 * (invSeries B).1) = 1
    calc A.1 * B.1 * ((invSeries A).1 * (invSeries B).1)
        = (A.1 * (invSeries A).1) * (B.1 * (invSeries B).1) := by ring
      _ = 1 * 1 := by rw [hA, hB]
      _ = 1 := mul_one 1
  calc invSeries (mulSeries A B)
      = mulSeries (invSeries (mulSeries A B)) (oneSeries R) := (mulSeries_one_right _).symm
    _ = mulSeries (invSeries (mulSeries A B))
          (mulSeries (mulSeries A B) (mulSeries (invSeries A) (invSeries B))) := by rw [h]
    _ = mulSeries (mulSeries (invSeries (mulSeries A B)) (mulSeries A B))
          (mulSeries (invSeries A) (invSeries B)) := (mulSeries_assoc _ _ _).symm
    _ = mulSeries (oneSeries R) (mulSeries (invSeries A) (invSeries B)) := by rw [mulSeries_inv_left]
    _ = mulSeries (invSeries A) (invSeries B) := mulSeries_one_left _

private lemma invSeries_inv {R : Type} [CommRing R] (A : OnePlusSeries R) :
    invSeries (invSeries A) = A := by
  calc invSeries (invSeries A)
      = mulSeries (invSeries (invSeries A)) (oneSeries R) := (mulSeries_one_right _).symm
    _ = mulSeries (invSeries (invSeries A)) (mulSeries (invSeries A) A) := by rw [mulSeries_inv_left]
    _ = mulSeries (mulSeries (invSeries (invSeries A)) (invSeries A)) A := (mulSeries_assoc _ _ _).symm
    _ = mulSeries (oneSeries R) A := by rw [mulSeries_inv_left]
    _ = A := mulSeries_one_left _

private lemma invSeries_one {R : Type} [CommRing R] :
    invSeries (oneSeries R) = oneSeries R := by
  calc invSeries (oneSeries R)
      = mulSeries (oneSeries R) (invSeries (oneSeries R)) := (mulSeries_one_left _).symm
    _ = oneSeries R := mulSeries_inv_right _

private lemma npowSeries_inv {R : Type} [CommRing R] (A : OnePlusSeries R) (n : ℕ) :
    npowSeries (invSeries A) n = invSeries (npowSeries A n) := by
  induction n with
  | zero => exact invSeries_one.symm
  | succ n ih =>
    change mulSeries (npowSeries (invSeries A) n) (invSeries A) =
      invSeries (mulSeries (npowSeries A n) A)
    rw [ih, invSeries_mul]

private lemma npowSeries_mul {R : Type} [CommRing R] (A : OnePlusSeries R) (m n : ℕ) :
    npowSeries A (m * n) = npowSeries (npowSeries A m) n := by
  induction n with
  | zero => rw [mul_zero]; rfl
  | succ n ih =>
    rw [Nat.mul_succ, npowSeries_add, ih]
    rfl

private lemma zpowSeries_neg {R : Type} [CommRing R] (A : OnePlusSeries R) (m : ℤ) :
    zpowSeries A (-m) = invSeries (zpowSeries A m) := by
  cases m with
  | ofNat n =>
    cases n with
    | zero => exact invSeries_one.symm
    | succ k => rfl
  | negSucc k =>
    change npowSeries A (k + 1) = invSeries (invSeries (npowSeries A (k + 1)))
    exact (invSeries_inv _).symm

private lemma zpowSeries_ofNat {R : Type} [CommRing R] (A : OnePlusSeries R) (n : ℕ) :
    zpowSeries A (n : ℤ) = npowSeries A n := rfl

private lemma zpowSeries_add_nat_neg {R : Type} [CommRing R] (A : OnePlusSeries R) (m n : ℕ) :
    zpowSeries A ((m : ℤ) - (n : ℤ)) = mulSeries (npowSeries A m) (invSeries (npowSeries A n)) := by
  by_cases h : n ≤ m
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have hsub : ((n + d : ℕ) : ℤ) - (n : ℤ) = (d : ℤ) := by omega
    rw [hsub, zpowSeries_ofNat, npowSeries_add, mulSeries_comm (npowSeries A n),
      mulSeries_assoc, mulSeries_inv_right, mulSeries_one_right]
  · have hlt : m < n := by omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
    have hsub : (m : ℤ) - (n : ℤ) = Int.negSucc d := by omega
    rw [hsub]
    change invSeries (npowSeries A (d + 1)) = mulSeries (npowSeries A m) (invSeries (npowSeries A n))
    have hn : n = m + (d + 1) := by omega
    conv_rhs => rw [hn, npowSeries_add, invSeries_mul, ← mulSeries_assoc, mulSeries_inv_right, mulSeries_one_left]

private lemma zpowSeries_add {R : Type} [CommRing R] (A : OnePlusSeries R) (m n : ℤ) :
    zpowSeries A (m + n) = mulSeries (zpowSeries A m) (zpowSeries A n) := by
  cases m with
  | ofNat a =>
    cases n with
    | ofNat b => exact npowSeries_add A a b
    | negSucc b =>
      change zpowSeries A ((a : ℤ) + Int.negSucc b) = _
      have h : (a : ℤ) + Int.negSucc b = (a : ℤ) - ((b + 1 : ℕ) : ℤ) := by omega
      rw [h]
      exact zpowSeries_add_nat_neg A a (b + 1)
  | negSucc a =>
    cases n with
    | ofNat b =>
      change zpowSeries A (Int.negSucc a + (b : ℤ)) = _
      have h : Int.negSucc a + (b : ℤ) = (b : ℤ) - ((a + 1 : ℕ) : ℤ) := by omega
      rw [h, mulSeries_comm]
      exact zpowSeries_add_nat_neg A b (a + 1)
    | negSucc b =>
      have h : Int.negSucc a + Int.negSucc b = Int.negSucc (a + b + 1) := by omega
      rw [h]
      change invSeries (npowSeries A (a + b + 2)) =
        mulSeries (invSeries (npowSeries A (a + 1))) (invSeries (npowSeries A (b + 1)))
      have hnat : a + b + 2 = (a + 1) + (b + 1) := by omega
      rw [hnat, npowSeries_add, invSeries_mul]

private lemma mul_zpowSeries {R : Type} [CommRing R] (A B : OnePlusSeries R) (m : ℤ) :
    zpowSeries (mulSeries A B) m = mulSeries (zpowSeries A m) (zpowSeries B m) := by
  cases m with
  | ofNat n => exact mul_npowSeries A B n
  | negSucc n =>
    change invSeries (npowSeries (mulSeries A B) (n + 1)) =
      mulSeries (invSeries (npowSeries A (n + 1))) (invSeries (npowSeries B (n + 1)))
    rw [mul_npowSeries, invSeries_mul]

private lemma zpowSeries_mul {R : Type} [CommRing R] (A : OnePlusSeries R) (m n : ℤ) :
    zpowSeries A (m * n) = zpowSeries (zpowSeries A m) n := by
  cases n with
  | ofNat b =>
    induction b with
    | zero => change zpowSeries A (m * 0) = _; rw [mul_zero]; rfl
    | succ b ih =>
      change zpowSeries A (m * ((b + 1 : ℕ) : ℤ)) = _
      change zpowSeries A (m * (b : ℤ)) = zpowSeries (zpowSeries A m) (b : ℤ) at ih
      have h : m * ((b + 1 : ℕ) : ℤ) = m * (b : ℤ) + m := by push_cast; ring
      rw [h, zpowSeries_add, ih]
      rfl
  | negSucc b =>
    have h1 : m * Int.negSucc b = -(m * ((b + 1 : ℕ) : ℤ)) := by
      change m * -((b + 1 : ℕ) : ℤ) = -(m * ((b + 1 : ℕ) : ℤ))
      ring
    rw [h1, zpowSeries_neg]
    change invSeries (zpowSeries A (m * ((b + 1 : ℕ) : ℤ))) = invSeries (npowSeries (zpowSeries A m) (b + 1))
    congr 1
    induction b + 1 with
    | zero => change zpowSeries A (m * 0) = _; rw [mul_zero]; rfl
    | succ c ih =>
      have h : m * ((c + 1 : ℕ) : ℤ) = m * (c : ℤ) + m := by push_cast; ring
      rw [h, zpowSeries_add, ih]
      rfl

private lemma substPow_mul {R : Type} [CommRing R] (k : ℕ) (hk : 1 ≤ k) (A B : OnePlusSeries R) :
    substPow k (mulSeries A B) = mulSeries (substPow k A) (substPow k B) := by
  apply onePlus_ext
  intro n
  rw [substPow_coeff]
  change (if k ∣ n then PowerSeries.coeff (n / k) (A.1 * B.1) else 0) =
    PowerSeries.coeff n ((substPow k A).1 * (substPow k B).1)
  rw [PowerSeries.coeff_mul n (substPow k A).1 (substPow k B).1]
  split_ifs with hdvd
  · obtain ⟨m, rfl⟩ := hdvd
    rw [Nat.mul_div_cancel_left m (by omega), PowerSeries.coeff_mul]
    have hfilt : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (k * m),
          PowerSeries.coeff p.1 (substPow k A).1 * PowerSeries.coeff p.2 (substPow k B).1 =
        ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (k * m)).filter (fun p => k ∣ p.1 ∧ k ∣ p.2),
          PowerSeries.coeff p.1 (substPow k A).1 * PowerSeries.coeff p.2 (substPow k B).1 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot => ?_
      rw [Finset.mem_filter] at hnot
      push Not at hnot
      by_cases h1 : k ∣ p.1
      · have h2 : ¬ k ∣ p.2 := hnot hp h1
        rw [substPow_coeff k B p.2, if_neg h2, mul_zero]
      · rw [substPow_coeff, if_neg h1, zero_mul]
    rw [hfilt]
    symm
    refine Finset.sum_nbij' (fun p => (p.1 / k, p.2 / k)) (fun q => (k * q.1, k * q.2))
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp
      rcases hp with ⟨hp_eq, h1, h2⟩
      obtain ⟨a, ha⟩ := h1
      obtain ⟨b, hb⟩ := h2
      rw [Finset.HasAntidiagonal.mem_antidiagonal, ha, hb, Nat.mul_div_cancel_left a (by omega),
        Nat.mul_div_cancel_left b (by omega)]
      have hkm : k * (a + b) = k * m := by linarith
      exact Nat.eq_of_mul_eq_mul_left (by omega) hkm
    · intro q hq
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
      refine ⟨by rw [← mul_add, hq], dvd_mul_right k q.1, dvd_mul_right k q.2⟩
    · intro p hp
      rw [Finset.mem_filter] at hp
      rcases hp with ⟨_, h1, h2⟩
      ext
      · exact Nat.mul_div_cancel' h1
      · exact Nat.mul_div_cancel' h2
    · intro q _
      ext
      · exact Nat.mul_div_cancel_left q.1 (by omega)
      · exact Nat.mul_div_cancel_left q.2 (by omega)
    · intro p hp
      rw [Finset.mem_filter] at hp
      rcases hp with ⟨_, h1, h2⟩
      rw [substPow_coeff, substPow_coeff, if_pos h1, if_pos h2]
  · symm
    refine Finset.sum_eq_zero fun p hp => ?_
    have hp_eq : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    by_cases h1 : k ∣ p.1
    · have h2 : ¬ k ∣ p.2 := fun h2 => hdvd (by rw [← hp_eq]; exact dvd_add h1 h2)
      rw [substPow_coeff k B p.2, if_neg h2, mul_zero]
    · rw [substPow_coeff, if_neg h1, zero_mul]

private lemma substPow_one {R : Type} [CommRing R] (k : ℕ) (hk : 1 ≤ k) :
    substPow k (oneSeries R) = oneSeries R := by
  apply onePlus_ext
  intro n
  rw [substPow_coeff]
  cases n with
  | zero =>
    rw [if_pos (dvd_zero k), Nat.zero_div]
  | succ m =>
    change (if k ∣ m + 1 then PowerSeries.coeff ((m + 1) / k) (1 : PowerSeries R) else 0) =
      PowerSeries.coeff (m + 1) (1 : PowerSeries R)
    split_ifs with hdvd
    · have hpos : 0 < (m + 1) / k := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (by omega)
      rw [PowerSeries.coeff_one, PowerSeries.coeff_one, if_neg (by omega), if_neg (by omega)]
    · rw [PowerSeries.coeff_one, if_neg (by omega)]

private lemma substPow_inv {R : Type} [CommRing R] (k : ℕ) (hk : 1 ≤ k) (A : OnePlusSeries R) :
    substPow k (invSeries A) = invSeries (substPow k A) := by
  have h : mulSeries (substPow k A) (substPow k (invSeries A)) = oneSeries R := by
    rw [← substPow_mul k hk, mulSeries_inv_right, substPow_one k hk]
  calc substPow k (invSeries A)
      = mulSeries (oneSeries R) (substPow k (invSeries A)) := (mulSeries_one_left _).symm
    _ = mulSeries (mulSeries (invSeries (substPow k A)) (substPow k A)) (substPow k (invSeries A)) := by
        rw [mulSeries_inv_left]
    _ = mulSeries (invSeries (substPow k A)) (mulSeries (substPow k A) (substPow k (invSeries A))) :=
        mulSeries_assoc _ _ _
    _ = mulSeries (invSeries (substPow k A)) (oneSeries R) := by rw [h]
    _ = invSeries (substPow k A) := mulSeries_one_right _

private lemma npowSeries_substPow {R : Type} [CommRing R] (k : ℕ) (hk : 1 ≤ k)
    (A : OnePlusSeries R) (n : ℕ) :
    npowSeries (substPow k A) n = substPow k (npowSeries A n) := by
  induction n with
  | zero => exact (substPow_one k hk).symm
  | succ n ih =>
    change mulSeries (npowSeries (substPow k A) n) (substPow k A) =
      substPow k (mulSeries (npowSeries A n) A)
    rw [ih, substPow_mul k hk]

private lemma zpowSeries_substPow {R : Type} [CommRing R] (k : ℕ) (hk : 1 ≤ k)
    (A : OnePlusSeries R) (m : ℤ) :
    zpowSeries (substPow k A) m = substPow k (zpowSeries A m) := by
  cases m with
  | ofNat n => exact npowSeries_substPow k hk A n
  | negSucc n =>
    change invSeries (npowSeries (substPow k A) (n + 1)) =
      substPow k (invSeries (npowSeries A (n + 1)))
    rw [npowSeries_substPow k hk, substPow_inv k hk]

private lemma npowSeries_congr {R : Type} [CommRing R] {N : ℕ} {A B : OnePlusSeries R}
    (hAB : ∀ j < N, PowerSeries.coeff j A.1 = PowerSeries.coeff j B.1) (n : ℕ) :
    ∀ j < N, PowerSeries.coeff j (npowSeries A n).1 = PowerSeries.coeff j (npowSeries B n).1 := by
  induction n with
  | zero => intro _ _; rfl
  | succ n ih => exact mulSeries_congr ih hAB

private lemma zpowSeries_congr {R : Type} [CommRing R] {N : ℕ} {A B : OnePlusSeries R}
    (hAB : ∀ j < N, PowerSeries.coeff j A.1 = PowerSeries.coeff j B.1) (m : ℤ) :
    ∀ j < N, PowerSeries.coeff j (zpowSeries A m).1 = PowerSeries.coeff j (zpowSeries B m).1 := by
  cases m with
  | ofNat n => exact npowSeries_congr hAB n
  | negSucc n => exact invSeries_congr (npowSeries_congr hAB (n + 1))

private lemma oneSubX_zpow_neg_coeff1 (m : ℤ) :
    PowerSeries.coeff 1 (zpowSeries (oneSubX ℤ) (-m)).1 = m := by
  have hmul1 : ∀ A B : OnePlusSeries ℤ,
      PowerSeries.coeff 1 (mulSeries A B).1 = PowerSeries.coeff 1 A.1 + PowerSeries.coeff 1 B.1 :=
    fun A B => coeff_mulSeries_of_one_mod_eq (le_refl 1) (fun j hj1 hj2 => by omega)
  have h1 : PowerSeries.coeff 1 (oneSubX ℤ).1 = -1 := by
    change PowerSeries.coeff 1 (1 - PowerSeries.X : PowerSeries ℤ) = -1
    rw [map_sub, PowerSeries.coeff_one, if_neg (by decide), PowerSeries.coeff_X, if_pos rfl]
    norm_num
  have hinv1 : PowerSeries.coeff 1 (invSeries (oneSubX ℤ)).1 = 1 := by
    have h := hmul1 (oneSubX ℤ) (invSeries (oneSubX ℤ))
    rw [mulSeries_inv_right, h1] at h
    have h0 : PowerSeries.coeff 1 (oneSeries ℤ).1 = 0 := by
      change PowerSeries.coeff 1 (1 : PowerSeries ℤ) = 0
      rw [PowerSeries.coeff_one, if_neg (by decide)]
    rw [h0] at h
    omega
  have hnat : ∀ n : ℕ, PowerSeries.coeff 1 (npowSeries (oneSubX ℤ) n).1 = -(n : ℤ) := by
    intro n
    induction n with
    | zero =>
      change PowerSeries.coeff 1 (1 : PowerSeries ℤ) = 0
      rw [PowerSeries.coeff_one, if_neg (by decide)]
    | succ n ih =>
      change PowerSeries.coeff 1 (mulSeries (npowSeries (oneSubX ℤ) n) (oneSubX ℤ)).1 = _
      rw [hmul1, ih, h1]
      push_cast
      omega
  have hinv_nat : ∀ n : ℕ, PowerSeries.coeff 1 (invSeries (npowSeries (oneSubX ℤ) n)).1 = (n : ℤ) := by
    intro n
    have h := hmul1 (npowSeries (oneSubX ℤ) n) (invSeries (npowSeries (oneSubX ℤ) n))
    rw [mulSeries_inv_right, hnat n] at h
    have h0 : PowerSeries.coeff 1 (oneSeries ℤ).1 = 0 := by
      change PowerSeries.coeff 1 (1 : PowerSeries ℤ) = 0
      rw [PowerSeries.coeff_one, if_neg (by decide)]
    rw [h0] at h
    omega
  cases m with
  | ofNat n =>
    cases n with
    | zero =>
      change PowerSeries.coeff 1 (1 : PowerSeries ℤ) = 0
      rw [PowerSeries.coeff_one, if_neg (by decide)]
    | succ k =>
      change PowerSeries.coeff 1 (invSeries (npowSeries (oneSubX ℤ) (k + 1))).1 = ((k + 1 : ℕ) : ℤ)
      exact hinv_nat (k + 1)
  | negSucc k =>
    have hneg : -(Int.negSucc k) = ((k + 1 : ℕ) : ℤ) := by omega
    rw [hneg, zpowSeries_ofNat, hnat (k + 1)]
    omega

private noncomputable def intPowerStructure : PowerStructure ℤ where
  pow := zpowSeries
  pow_zero _ := rfl
  pow_one A := mulSeries_one_left A
  mul_pow := mul_zpowSeries
  pow_add := zpowSeries_add
  pow_mul := zpowSeries_mul
  oneSubX_neg_coeff1 := oneSubX_zpow_neg_coeff1
  pow_substPow := zpowSeries_substPow
  pow_congr _ _ _ m hAB := zpowSeries_congr hAB m

private lemma oneAddX_not_pow_int (m : ℤ) (hm : 2 ≤ |m|) :
    ¬ ∃ B : OnePlusSeries ℤ, intPowerStructure.pow B m = oneAddX ℤ := by
  intro hex
  have hdvd : m ∣ PowerSeries.coeff 1 (oneAddX ℤ).1 :=
    (exponent_characterization intPowerStructure m (oneAddX ℤ)).1 hex
  have h1 : PowerSeries.coeff 1 (oneAddX ℤ).1 = 1 := by
    change PowerSeries.coeff 1 (1 + PowerSeries.X : PowerSeries ℤ) = 1
    rw [map_add, PowerSeries.coeff_one, if_neg (by decide), PowerSeries.coeff_X, if_pos rfl,
      zero_add]
  rw [h1] at hdvd
  rcases hdvd with ⟨k, hk⟩
  have habs : |m| * |k| = 1 := by
    rw [← abs_mul, ← hk]
    norm_num
  have hk_nonneg : 0 ≤ |k| := abs_nonneg k
  have hk_ge : 1 ≤ |k| := by
    by_contra hlt
    have hk0 : |k| = 0 := by omega
    rw [hk0, mul_zero] at habs
    omega
  nlinarith

end IntPowerStructure

end OMA.P_mo_158629

/-! ### Section 5: Main Theorem Assembly -/

theorem OMA.solution : type_of% @OMA.S_mo_158629.main := by
  open OMA.S_mo_158629 OMA.P_mo_158629 in
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ P A
    exact euler_product_exists_unique P A
  · intro R _ P₁ P₂ hagree A m
    exact powerStructure_determined_by_oneSubX P₁ P₂ hagree A m
  · intro R _ P m hm
    exact bijective_of_isUnit P m hm
  · intro R _ P m hm
    exact ⟨injective_of_nonZeroDiv P m hm, fun A => exponent_characterization P m A⟩
  · refine ⟨intPowerStructure, oneAddX_not_pow_int, ?_, ?_⟩
    · intro A
      exact (bijective_of_isUnit intPowerStructure 1 isUnit_one).existsUnique A
    · intro A
      exact (bijective_of_isUnit intPowerStructure (-1) isUnit_one.neg).existsUnique A
