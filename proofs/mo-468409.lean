import OMAStatements.S_mo_468409
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OMA.S_mo_468409.Proof

/-! ### Elementary Sum Identities -/

private lemma sum_Ico_succ_top' {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℤ) :
    ∑ k ∈ Finset.Ico a (b + 1), f k = (∑ k ∈ Finset.Ico a b, f k) + f b := by
  have h1 : Finset.Ico a (b + 1) = insert b (Finset.Ico a b) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have h2 : b ∉ Finset.Ico a b := by simp
  rw [h1, Finset.sum_insert h2, add_comm]

private lemma sum_Ico_id (n : ℕ) (hn : 1 ≤ n) :
    2 * ∑ b ∈ Finset.Ico 1 n, (b : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases n with _ | n
    · simp
    · rw [sum_Ico_succ_top' (by omega), mul_add, ih (by omega)]
      push_cast
      ring

private lemma sum_Ico_sq (n : ℕ) (hn : 1 ≤ n) :
    6 * ∑ b ∈ Finset.Ico 1 n, (b : ℤ) ^ 2 =
      ((n : ℤ) - 1) * (n : ℤ) * (2 * (n : ℤ) - 1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases n with _ | n
    · simp
    · rw [sum_Ico_succ_top' (by omega), mul_add, ih (by omega)]
      push_cast
      ring

private lemma sum_Ico_from (m n : ℕ) (hmn : m < n) :
    2 * ∑ b ∈ Finset.Ico (m + 1) n, (b : ℤ) =
      (n : ℤ) * ((n : ℤ) - 1) - (m : ℤ) * ((m : ℤ) + 1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : m = n
    · subst h
      simp only [Finset.Ico_self, Finset.sum_empty, mul_zero]
      push_cast
      ring
    · rw [sum_Ico_succ_top' (by omega), mul_add, ih (by omega)]
      push_cast
      ring

/-! ### Modular Bijection and Symmetries of the Scaled Dedekind Sum -/

private lemma mul_mod_mem_Ico {q p b : ℕ} (hp : 1 ≤ p) (hcop : Nat.Coprime q p)
    (hb : b ∈ Finset.Ico 1 p) : b * q % p ∈ Finset.Ico 1 p := by
  rw [Finset.mem_Ico] at hb ⊢
  refine ⟨?_, Nat.mod_lt _ (by omega)⟩
  by_contra h0
  have hzero : b * q % p = 0 := by omega
  have hdvd : p ∣ b * q := Nat.dvd_of_mod_eq_zero hzero
  have hdvd_b : p ∣ b := hcop.symm.dvd_of_dvd_mul_right hdvd
  have hle : p ≤ b := Nat.le_of_dvd (by omega) hdvd_b
  omega

private lemma zmod_mul_inv_val {q p : ℕ} (hp : 1 ≤ p) (hcop : Nat.Coprime q p) :
    ∃ r : ℕ, (q * r) % p = 1 % p ∧ Nat.Coprime r p := by
  have : NeZero p := ⟨by omega⟩
  let u : (ZMod p)ˣ := ZMod.unitOfCoprime q hcop
  let r : ℕ := ((u⁻¹ : (ZMod p)ˣ) : ZMod p).val
  have hqr : ((q * r : ℕ) : ZMod p) = (1 : ZMod p) := by
    have h1 : (q : ZMod p) = (u : ZMod p) := by simp [u]
    have h2 : (r : ZMod p) = ((u⁻¹ : (ZMod p)ˣ) : ZMod p) := ZMod.natCast_zmod_val _
    rw [Nat.cast_mul, h1, h2]
    exact u.mul_inv
  have hmod : (q * r) % p = 1 % p := by
    have h3 : ((q * r : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using hqr
    exact (ZMod.natCast_eq_natCast_iff' (q * r) 1 p).mp h3
  have hrcop : Nat.Coprime r p := by
    rcases p with _ | p'
    · omega
    · rcases p' with _ | p''
      · simp
      · have hmod1 : (q * r) % (p'' + 2) = 1 := by
          rw [hmod, Nat.mod_eq_of_lt (by omega)]
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        have hd1 : Nat.gcd r (p'' + 2) ∣ r := Nat.gcd_dvd_left _ _
        have hd2 : Nat.gcd r (p'' + 2) ∣ (p'' + 2) := Nat.gcd_dvd_right _ _
        have hd3 : Nat.gcd r (p'' + 2) ∣ q * r := dvd_mul_of_dvd_right hd1 q
        have hdiv : q * r = (p'' + 2) * (q * r / (p'' + 2)) + 1 := by
          have := Nat.div_add_mod (q * r) (p'' + 2)
          omega
        have hd4 : Nat.gcd r (p'' + 2) ∣ 1 := by
          have hsub : Nat.gcd r (p'' + 2) ∣ (p'' + 2) * (q * r / (p'' + 2)) :=
            dvd_mul_of_dvd_left hd2 _
          exact (Nat.dvd_add_right hsub).mp (hdiv ▸ hd3)
        exact hne (Nat.dvd_one.mp hd4)
  exact ⟨r, hmod, hrcop⟩

private lemma sum_Ico_mul_mod {q p : ℕ} (hp : 1 ≤ p) (hcop : Nat.Coprime q p) (f : ℕ → ℤ) :
    ∑ b ∈ Finset.Ico 1 p, f (b * q % p) = ∑ b ∈ Finset.Ico 1 p, f b := by
  obtain ⟨r, hqr, hrcop⟩ := zmod_mul_inv_val hp hcop
  refine Finset.sum_nbij' (fun b => b * q % p) (fun b => b * r % p) ?_ ?_ ?_ ?_ ?_
  · intro b hb; exact mul_mod_mem_Ico hp hcop hb
  · intro b hb; exact mul_mod_mem_Ico hp hrcop hb
  · intro b hb
    rw [Finset.mem_Ico] at hb
    calc
      b * q % p * r % p = (b * (q * r)) % p := by
        rw [Nat.mod_mul_mod, mul_assoc]
      _ = (b * ((q * r) % p)) % p := by rw [Nat.mul_mod_mod]
      _ = (b * (1 % p)) % p := by rw [hqr]
      _ = b % p := by rw [Nat.mul_mod_mod, mul_one]
      _ = b := Nat.mod_eq_of_lt hb.2
  · intro b hb
    rw [Finset.mem_Ico] at hb
    calc
      b * r % p * q % p = (b * (q * r)) % p := by
        rw [Nat.mod_mul_mod, mul_assoc, mul_comm r q]
      _ = (b * ((q * r) % p)) % p := by rw [Nat.mul_mod_mod]
      _ = (b * (1 % p)) % p := by rw [hqr]
      _ = b % p := by rw [Nat.mul_mod_mod, mul_one]
      _ = b := Nat.mod_eq_of_lt hb.2
  · intro b _; rfl

private lemma dedekindSumScaled_congr {p q₁ q₂ : ℕ} (heq : (q₁ : ZMod p) = (q₂ : ZMod p)) :
    dedekindSumScaled q₁ p = dedekindSumScaled q₂ p := by
  unfold dedekindSumScaled
  have hmod : q₁ % p = q₂ % p := (ZMod.natCast_eq_natCast_iff' q₁ q₂ p).mp heq
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Nat.mul_mod, hmod, ← Nat.mul_mod]

private lemma dedekindSumScaled_neg {p q₁ q₂ : ℕ} (hp : 1 ≤ p)
    (hcop₁ : Nat.Coprime q₁ p) (hneg : (q₂ : ZMod p) = -(q₁ : ZMod p)) :
    dedekindSumScaled q₂ p = -dedekindSumScaled q₁ p := by
  unfold dedekindSumScaled
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hmem : b * q₁ % p ∈ Finset.Ico 1 p := mul_mod_mem_Ico hp hcop₁ hb
  rw [Finset.mem_Ico] at hmem
  have hsum_zmod : ((b * q₁ + b * q₂ : ℕ) : ZMod p) = 0 := by
    push_cast
    rw [hneg]
    ring
  have hsum_mod : (b * q₁ + b * q₂) % p = 0 := by
    have : ((b * q₁ + b * q₂ : ℕ) : ZMod p) = ((0 : ℕ) : ZMod p) := by simpa using hsum_zmod
    have := (ZMod.natCast_eq_natCast_iff' (b * q₁ + b * q₂) 0 p).mp this
    simpa using this
  have hbq2 : b * q₂ % p = p - b * q₁ % p := by
    have h1 : (b * q₁ % p + b * q₂ % p) % p = 0 := by
      rw [← Nat.add_mod, hsum_mod]
    have hlt2 : b * q₂ % p < p := Nat.mod_lt _ (by omega)
    have hdvd : p ∣ b * q₁ % p + b * q₂ % p := Nat.dvd_of_mod_eq_zero h1
    rcases hdvd with ⟨k, hk⟩
    have hk1 : k = 1 := by
      rcases k with _ | _ | k
      · omega
      · rfl
      · have : p * (k + 1 + 1) = p * k + 2 * p := by ring
        omega
    subst hk1; omega
  rw [hbq2, Nat.cast_sub (le_of_lt hmem.2)]
  ring

private lemma dedekindSumScaled_inv {p q₁ q₂ : ℕ} (hp : 1 ≤ p)
    (hcop₁ : Nat.Coprime q₁ p) (hcop₂ : Nat.Coprime q₂ p)
    (hinv : (q₁ : ZMod p) * (q₂ : ZMod p) = 1) :
    dedekindSumScaled q₁ p = dedekindSumScaled q₂ p := by
  unfold dedekindSumScaled
  have hmod : (q₁ * q₂) % p = 1 % p := by
    have : ((q₁ * q₂ : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa [Nat.cast_mul] using hinv
    exact (ZMod.natCast_eq_natCast_iff' (q₁ * q₂) 1 p).mp this
  refine Finset.sum_nbij' (fun b => b * q₁ % p) (fun b => b * q₂ % p) ?_ ?_ ?_ ?_ ?_
  · intro b hb; exact mul_mod_mem_Ico hp hcop₁ hb
  · intro b hb; exact mul_mod_mem_Ico hp hcop₂ hb
  · intro b hb
    rw [Finset.mem_Ico] at hb
    calc
      b * q₁ % p * q₂ % p = (b * (q₁ * q₂)) % p := by rw [Nat.mod_mul_mod, mul_assoc]
      _ = (b * ((q₁ * q₂) % p)) % p := by rw [Nat.mul_mod_mod]
      _ = (b * (1 % p)) % p := by rw [hmod]
      _ = b % p := by rw [Nat.mul_mod_mod, mul_one]
      _ = b := Nat.mod_eq_of_lt hb.2
  · intro b hb
    rw [Finset.mem_Ico] at hb
    calc
      b * q₂ % p * q₁ % p = (b * (q₁ * q₂)) % p := by
        rw [Nat.mod_mul_mod, mul_assoc, mul_comm q₂ q₁]
      _ = (b * ((q₁ * q₂) % p)) % p := by rw [Nat.mul_mod_mod]
      _ = (b * (1 % p)) % p := by rw [hmod]
      _ = b % p := by rw [Nat.mul_mod_mod, mul_one]
      _ = b := Nat.mod_eq_of_lt hb.2
  · intro b hb
    rw [Finset.mem_Ico] at hb
    have hback : b * q₁ % p * q₂ % p = b := by
      calc
        b * q₁ % p * q₂ % p = (b * (q₁ * q₂)) % p := by rw [Nat.mod_mul_mod, mul_assoc]
        _ = (b * ((q₁ * q₂) % p)) % p := by rw [Nat.mul_mod_mod]
        _ = (b * (1 % p)) % p := by rw [hmod]
        _ = b % p := by rw [Nat.mul_mod_mod, mul_one]
        _ = b := Nat.mod_eq_of_lt hb.2
    rw [hback, mul_comm]

/-! ### Dedekind Sum Expansion, Integrality, and Reciprocity -/

private lemma dedekindSumScaled_eq_four_mul {q p : ℕ} (hp : 1 ≤ p) (hcop : Nat.Coprime q p) :
    dedekindSumScaled q p =
      4 * (∑ b ∈ Finset.Ico 1 p, (b : ℤ) * ((b * q % p : ℕ) : ℤ)) -
        (p : ℤ) ^ 2 * ((p : ℤ) - 1) := by
  unfold dedekindSumScaled
  have hexp : ∀ b : ℕ,
      (2 * (b : ℤ) - (p : ℤ)) * (2 * ((b * q % p : ℕ) : ℤ) - (p : ℤ)) =
        4 * ((b : ℤ) * ((b * q % p : ℕ) : ℤ)) - 2 * (p : ℤ) * (b : ℤ) -
          2 * (p : ℤ) * ((b * q % p : ℕ) : ℤ) + (p : ℤ) ^ 2 := fun b => by ring
  simp_rw [hexp]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have hmod_id : ∑ b ∈ Finset.Ico 1 p, ((b * q % p : ℕ) : ℤ) =
      ∑ b ∈ Finset.Ico 1 p, (b : ℤ) := sum_Ico_mul_mod hp hcop (fun b => (b : ℤ))
  rw [hmod_id]
  have hid := sum_Ico_id p hp
  have hcard : ∑ _b ∈ Finset.Ico 1 p, (p : ℤ) ^ 2 = ((p : ℤ) - 1) * (p : ℤ) ^ 2 := by
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hp, Nat.cast_one]
  rw [hcard]
  have h2p : 2 * (p : ℤ) * ∑ b ∈ Finset.Ico 1 p, (b : ℤ) =
      (p : ℤ) * (2 * ∑ b ∈ Finset.Ico 1 p, (b : ℤ)) := by ring
  rw [h2p, hid]
  ring

private lemma three_mul_dedekindSumScaled {q p : ℕ} (hp : 1 ≤ p) (hcop : Nat.Coprime q p) :
    3 * dedekindSumScaled q p =
      (p : ℤ) * (2 * (q : ℤ) * ((p : ℤ) - 1) * (2 * (p : ℤ) - 1) -
        12 * (∑ b ∈ Finset.Ico 1 p, (b : ℤ) * ((b * q / p : ℕ) : ℤ)) -
        3 * (p : ℤ) * ((p : ℤ) - 1)) := by
  rw [dedekindSumScaled_eq_four_mul hp hcop]
  have hmod_eq : ∀ b : ℕ, ((b * q % p : ℕ) : ℤ) =
      (b : ℤ) * (q : ℤ) - (p : ℤ) * ((b * q / p : ℕ) : ℤ) := by
    intro b
    have hdiv := Nat.div_add_mod (b * q) p
    have hdivz : (p : ℤ) * ((b * q / p : ℕ) : ℤ) + ((b * q % p : ℕ) : ℤ) =
        (b : ℤ) * (q : ℤ) := by
      exact_mod_cast hdiv
    exact eq_sub_of_add_eq' hdivz
  have hsum : ∑ b ∈ Finset.Ico 1 p, (b : ℤ) * ((b * q % p : ℕ) : ℤ) =
      (q : ℤ) * (∑ b ∈ Finset.Ico 1 p, (b : ℤ) ^ 2) -
        (p : ℤ) * (∑ b ∈ Finset.Ico 1 p, (b : ℤ) * ((b * q / p : ℕ) : ℤ)) := by
    have hterm : ∀ b : ℕ, (b : ℤ) * ((b * q % p : ℕ) : ℤ) =
        (q : ℤ) * (b : ℤ) ^ 2 - (p : ℤ) * ((b : ℤ) * ((b * q / p : ℕ) : ℤ)) := by
      intro b; rw [hmod_eq b]; ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hsum]
  have hsq := sum_Ico_sq p hp
  have h12 : 3 * (4 * ((q : ℤ) * ∑ b ∈ Finset.Ico 1 p, (b : ℤ) ^ 2 -
      (p : ℤ) * ∑ b ∈ Finset.Ico 1 p, (b : ℤ) * ((b * q / p : ℕ) : ℤ)) -
      (p : ℤ) ^ 2 * ((p : ℤ) - 1)) =
      2 * (q : ℤ) * (6 * ∑ b ∈ Finset.Ico 1 p, (b : ℤ) ^ 2) -
      12 * (p : ℤ) * (∑ b ∈ Finset.Ico 1 p, (b : ℤ) * ((b * q / p : ℕ) : ℤ)) -
      3 * (p : ℤ) ^ 2 * ((p : ℤ) - 1) := by ring
  rw [h12, hsq]
  ring

private lemma sum_floors_coprime {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hcop : Nat.Coprime q p) :
    2 * ∑ a ∈ Finset.Ico 1 q, ((a * p / q : ℕ) : ℤ) = ((p : ℤ) - 1) * ((q : ℤ) - 1) := by
  have hpair : ∀ a ∈ Finset.Ico 1 q,
      ((a * p / q : ℕ) : ℤ) + (((q - a) * p / q : ℕ) : ℤ) = (p : ℤ) - 1 := by
    intro a ha
    have hmem : a * p % q ∈ Finset.Ico 1 q := mul_mod_mem_Ico hq hcop.symm ha
    rw [Finset.mem_Ico] at ha hmem
    have h1 := Nat.div_add_mod (a * p) q
    have h2 := Nat.div_add_mod ((q - a) * p) q
    have hsum_nat : a * p + (q - a) * p = q * p := by
      rw [← Nat.add_mul, Nat.add_sub_of_le (le_of_lt ha.2)]
    have hmod_sum : a * p % q + (q - a) * p % q = q := by
      have hdvd : q ∣ a * p % q + (q - a) * p % q := by
        use p - a * p / q - (q - a) * p / q
        have hsum_div : q * (a * p / q) + q * ((q - a) * p / q) +
            (a * p % q + (q - a) * p % q) = q * p := by omega
        have hle_div : a * p / q + (q - a) * p / q ≤ p := by
          have : q * (a * p / q + (q - a) * p / q) ≤ q * p := by
            rw [Nat.mul_add]; omega
          exact Nat.le_of_mul_le_mul_left this (by omega)
        rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
        omega
      rcases hdvd with ⟨k, hk⟩
      have hlt2 : (q - a) * p % q < q := Nat.mod_lt _ (by omega)
      have hk1 : k = 1 := by
        rcases k with _ | _ | k
        · omega
        · rfl
        · have : q * (k + 1 + 1) = q * k + 2 * q := by ring
          omega
      subst hk1; omega
    have hdiv_sum : a * p / q + (q - a) * p / q = p - 1 := by
      have : q * (a * p / q + (q - a) * p / q + 1) = q * p := by
        rw [Nat.mul_add, Nat.mul_add, mul_one]; omega
      have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) this
      omega
    have hz : ((a * p / q + (q - a) * p / q : ℕ) : ℤ) = ((p - 1 : ℕ) : ℤ) := by
      exact_mod_cast hdiv_sum
    rw [Nat.cast_add, Nat.cast_sub hp, Nat.cast_one] at hz
    exact hz
  have hrev : ∑ a ∈ Finset.Ico 1 q, (((q - a) * p / q : ℕ) : ℤ) =
      ∑ a ∈ Finset.Ico 1 q, ((a * p / q : ℕ) : ℤ) := by
    refine Finset.sum_nbij' (fun a => q - a) (fun a => q - a) ?_ ?_ ?_ ?_ ?_
    · intro a ha; rw [Finset.mem_Ico] at ha ⊢; omega
    · intro a ha; rw [Finset.mem_Ico] at ha ⊢; omega
    · intro a ha; rw [Finset.mem_Ico] at ha; omega
    · intro a ha; rw [Finset.mem_Ico] at ha; omega
    · intro a _; rfl
  calc
    2 * ∑ a ∈ Finset.Ico 1 q, ((a * p / q : ℕ) : ℤ)
        = (∑ a ∈ Finset.Ico 1 q, ((a * p / q : ℕ) : ℤ)) +
            (∑ a ∈ Finset.Ico 1 q, (((q - a) * p / q : ℕ) : ℤ)) := by rw [hrev, two_mul]
    _ = ∑ a ∈ Finset.Ico 1 q, (((a * p / q : ℕ) : ℤ) + (((q - a) * p / q : ℕ) : ℤ)) := by
          rw [Finset.sum_add_distrib]
    _ = ∑ _a ∈ Finset.Ico 1 q, ((p : ℤ) - 1) := Finset.sum_congr rfl hpair
    _ = ((p : ℤ) - 1) * ((q : ℤ) - 1) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hq, Nat.cast_one, mul_comm]

private lemma double_count_floors {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hcop : Nat.Coprime q p) :
    2 * ∑ b ∈ Finset.Ico 1 p, (b : ℤ) * ((b * q / p : ℕ) : ℤ) =
      ((q : ℤ) - 1) * (p : ℤ) * ((p : ℤ) - 1) -
        (∑ a ∈ Finset.Ico 1 q, ((a * p / q : ℕ) : ℤ) ^ 2) -
        (∑ a ∈ Finset.Ico 1 q, ((a * p / q : ℕ) : ℤ)) := by
  have hinner_b : ∀ b ∈ Finset.Ico 1 p,
      (b : ℤ) * ((b * q / p : ℕ) : ℤ) =
        ∑ a ∈ Finset.Ico 1 q, if a * p < b * q then (b : ℤ) else 0 := by
    intro b hb
    rw [Finset.mem_Ico] at hb
    have hlt_q : b * q / p < q := by
      have : b * q < q * p := by
        rw [mul_comm q p]
        exact Nat.mul_lt_mul_of_pos_right hb.2 (by omega)
      exact Nat.div_lt_of_lt_mul (by rwa [mul_comm q p] at this)
    have hiff : ∀ a ∈ Finset.Ico 1 q, a * p < b * q ↔ a ∈ Finset.Ico 1 (b * q / p + 1) := by
      intro a ha
      rw [Finset.mem_Ico] at ha ⊢
      have hne : a * p ≠ b * q := by
        intro heq
        have hdvd : q ∣ a * p := ⟨b, by rw [heq, mul_comm]⟩
        have hdvd_a : q ∣ a := hcop.dvd_of_dvd_mul_right hdvd
        have := Nat.le_of_dvd (by omega) hdvd_a
        omega
      constructor
      · intro hlt
        refine ⟨ha.1, ?_⟩
        have hle : a ≤ b * q / p := by
          rw [Nat.le_div_iff_mul_le (by omega)]
          exact le_of_lt hlt
        omega
      · intro ⟨_, hle⟩
        have hle' : a * p ≤ b * q := (Nat.le_div_iff_mul_le (by omega)).mp (by omega)
        omega
    have hsum_eq : ∑ a ∈ Finset.Ico 1 q, (if a * p < b * q then (b : ℤ) else 0) =
        ∑ a ∈ Finset.Ico 1 (b * q / p + 1), (b : ℤ) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext a
      simp only [Finset.mem_filter]
      constructor
      · intro ⟨ha, hlt⟩; exact (hiff a ha).mp hlt
      · intro ha
        have haq : a ∈ Finset.Ico 1 q := by rw [Finset.mem_Ico] at ha ⊢; omega
        exact ⟨haq, (hiff a haq).mpr ha⟩
    rw [hsum_eq, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    simp [mul_comm]
  have hinner_a : ∀ a ∈ Finset.Ico 1 q,
      2 * ∑ b ∈ Finset.Ico 1 p, (if a * p < b * q then (b : ℤ) else 0) =
        (p : ℤ) * ((p : ℤ) - 1) - ((a * p / q : ℕ) : ℤ) ^ 2 - ((a * p / q : ℕ) : ℤ) := by
    intro a ha
    rw [Finset.mem_Ico] at ha
    have hlt_p : a * p / q < p := by
      have : a * p < p * q := by
        rw [mul_comm p q]
        exact Nat.mul_lt_mul_of_pos_right ha.2 (by omega)
      exact Nat.div_lt_of_lt_mul (by rwa [mul_comm p q] at this)
    have hiff : ∀ b ∈ Finset.Ico 1 p,
        a * p < b * q ↔ b ∈ Finset.Ico (a * p / q + 1) p := by
      intro b hb
      rw [Finset.mem_Ico] at hb ⊢
      have hdiv := Nat.div_add_mod (a * p) q
      have hmodlt : a * p % q < q := Nat.mod_lt _ (by omega)
      constructor
      · intro hlt
        refine ⟨?_, hb.2⟩
        by_contra hle
        have hb_le : b ≤ a * p / q := by omega
        have hmul1 : b * q ≤ (a * p / q) * q := Nat.mul_le_mul_right q hb_le
        rw [mul_comm (a * p / q) q] at hmul1
        omega
      · intro ⟨hge, _⟩
        have : (a * p / q + 1) * q ≤ b * q := Nat.mul_le_mul_right q hge
        rw [Nat.add_mul, one_mul] at this
        linarith
    have hsum_eq : ∑ b ∈ Finset.Ico 1 p, (if a * p < b * q then (b : ℤ) else 0) =
        ∑ b ∈ Finset.Ico (a * p / q + 1) p, (b : ℤ) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext b
      simp only [Finset.mem_filter]
      constructor
      · intro ⟨hb, hlt⟩; exact (hiff b hb).mp hlt
      · intro hb
        have hbp : b ∈ Finset.Ico 1 p := by
          rw [Finset.mem_Ico] at hb ⊢
          exact ⟨le_trans (Nat.succ_le_succ (Nat.zero_le _)) hb.1, hb.2⟩
        exact ⟨hbp, (hiff b hbp).mpr hb⟩
    rw [hsum_eq, sum_Ico_from (a * p / q) p hlt_p]
    ring
  calc
    2 * ∑ b ∈ Finset.Ico 1 p, (b : ℤ) * ((b * q / p : ℕ) : ℤ)
        = 2 * ∑ b ∈ Finset.Ico 1 p, ∑ a ∈ Finset.Ico 1 q,
            if a * p < b * q then (b : ℤ) else 0 := by
          rw [Finset.sum_congr rfl hinner_b]
    _ = 2 * ∑ a ∈ Finset.Ico 1 q, ∑ b ∈ Finset.Ico 1 p,
            if a * p < b * q then (b : ℤ) else 0 := by
          rw [Finset.sum_comm]
    _ = ∑ a ∈ Finset.Ico 1 q, 2 * ∑ b ∈ Finset.Ico 1 p,
            if a * p < b * q then (b : ℤ) else 0 := by
          rw [Finset.mul_sum]
    _ = ∑ a ∈ Finset.Ico 1 q,
            ((p : ℤ) * ((p : ℤ) - 1) - ((a * p / q : ℕ) : ℤ) ^ 2 - ((a * p / q : ℕ) : ℤ)) :=
          Finset.sum_congr rfl hinner_a
    _ = ((q : ℤ) - 1) * (p : ℤ) * ((p : ℤ) - 1) -
          (∑ a ∈ Finset.Ico 1 q, ((a * p / q : ℕ) : ℤ) ^ 2) -
          (∑ a ∈ Finset.Ico 1 q, ((a * p / q : ℕ) : ℤ)) := by
          rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico,
            nsmul_eq_mul, Nat.cast_sub hq, Nat.cast_one]
          ring

private lemma sum_floors_sq_coprime {p q : ℕ} (hq : 1 ≤ q) (hcop : Nat.Coprime q p) :
    6 * (q : ℤ) ^ 2 * ∑ a ∈ Finset.Ico 1 q, ((a * p / q : ℕ) : ℤ) ^ 2 =
      ((p : ℤ) ^ 2 + 1) * ((q : ℤ) - 1) * (q : ℤ) * (2 * (q : ℤ) - 1) -
        3 * (p : ℤ) * (dedekindSumScaled p q + (q : ℤ) ^ 2 * ((q : ℤ) - 1)) := by
  have hterm : ∀ a : ℕ, (q : ℤ) ^ 2 * ((a * p / q : ℕ) : ℤ) ^ 2 =
      (p : ℤ) ^ 2 * (a : ℤ) ^ 2 - 2 * (p : ℤ) * ((a : ℤ) * ((a * p % q : ℕ) : ℤ)) +
        ((a * p % q : ℕ) : ℤ) ^ 2 := by
    intro a
    have hdiv := Nat.div_add_mod (a * p) q
    have hdivz : (q : ℤ) * ((a * p / q : ℕ) : ℤ) =
        (a : ℤ) * (p : ℤ) - ((a * p % q : ℕ) : ℤ) := by
      have : (q : ℤ) * ((a * p / q : ℕ) : ℤ) + ((a * p % q : ℕ) : ℤ) = (a : ℤ) * (p : ℤ) := by
        exact_mod_cast hdiv
      exact eq_sub_of_add_eq this
    calc
      (q : ℤ) ^ 2 * ((a * p / q : ℕ) : ℤ) ^ 2 = ((q : ℤ) * ((a * p / q : ℕ) : ℤ)) ^ 2 := by ring
      _ = ((a : ℤ) * (p : ℤ) - ((a * p % q : ℕ) : ℤ)) ^ 2 := by rw [hdivz]
      _ = (p : ℤ) ^ 2 * (a : ℤ) ^ 2 - 2 * (p : ℤ) * ((a : ℤ) * ((a * p % q : ℕ) : ℤ)) +
            ((a * p % q : ℕ) : ℤ) ^ 2 := by ring
  have hsum : (q : ℤ) ^ 2 * ∑ a ∈ Finset.Ico 1 q, ((a * p / q : ℕ) : ℤ) ^ 2 =
      ((p : ℤ) ^ 2 + 1) * (∑ a ∈ Finset.Ico 1 q, (a : ℤ) ^ 2) -
        2 * (p : ℤ) * (∑ a ∈ Finset.Ico 1 q, (a : ℤ) * ((a * p % q : ℕ) : ℤ)) := by
    rw [Finset.mul_sum]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hmod_sq : ∑ a ∈ Finset.Ico 1 q, ((a * p % q : ℕ) : ℤ) ^ 2 =
        ∑ a ∈ Finset.Ico 1 q, (a : ℤ) ^ 2 :=
      sum_Ico_mul_mod hq hcop.symm (fun a => (a : ℤ) ^ 2)
    rw [hmod_sq]
    ring
  have hD := dedekindSumScaled_eq_four_mul hq hcop.symm
  have hsq := sum_Ico_sq q hq
  calc
    6 * (q : ℤ) ^ 2 * ∑ a ∈ Finset.Ico 1 q, ((a * p / q : ℕ) : ℤ) ^ 2
        = 6 * ((q : ℤ) ^ 2 * ∑ a ∈ Finset.Ico 1 q, ((a * p / q : ℕ) : ℤ) ^ 2) := by ring
    _ = ((p : ℤ) ^ 2 + 1) * (6 * ∑ a ∈ Finset.Ico 1 q, (a : ℤ) ^ 2) -
          3 * (p : ℤ) * (4 * ∑ a ∈ Finset.Ico 1 q, (a : ℤ) * ((a * p % q : ℕ) : ℤ)) := by
          rw [hsum]; ring
    _ = ((p : ℤ) ^ 2 + 1) * ((q : ℤ) - 1) * (q : ℤ) * (2 * (q : ℤ) - 1) -
          3 * (p : ℤ) * (dedekindSumScaled p q + (q : ℤ) ^ 2 * ((q : ℤ) - 1)) := by
          rw [hsq, hD]; ring

private lemma dedekind_reciprocity {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hcop : Nat.Coprime q p) :
    3 * (q : ℤ) ^ 2 * dedekindSumScaled q p + 3 * (p : ℤ) ^ 2 * dedekindSumScaled p q =
      (p : ℤ) * (q : ℤ) * ((p : ℤ) ^ 2 + (q : ℤ) ^ 2 + 1 - 3 * (p : ℤ) * (q : ℤ)) := by
  have h1 := three_mul_dedekindSumScaled hp hcop
  have h2 := double_count_floors hp hq hcop
  have h3 := sum_floors_coprime hp hq hcop
  have h4 := sum_floors_sq_coprime hq hcop
  have hstep : 3 * (q : ℤ) ^ 2 * dedekindSumScaled q p =
      (q : ℤ) ^ 2 * (3 * dedekindSumScaled q p) := by ring
  rw [hstep, h1]
  have hstep2 : (q : ℤ) ^ 2 * ((p : ℤ) * (2 * (q : ℤ) * ((p : ℤ) - 1) * (2 * (p : ℤ) - 1) -
      12 * (∑ b ∈ Finset.Ico 1 p, (b : ℤ) * ((b * q / p : ℕ) : ℤ)) -
      3 * (p : ℤ) * ((p : ℤ) - 1))) =
      (p : ℤ) * (2 * (q : ℤ) ^ 3 * ((p : ℤ) - 1) * (2 * (p : ℤ) - 1) -
        6 * (q : ℤ) ^ 2 * (2 * ∑ b ∈ Finset.Ico 1 p, (b : ℤ) * ((b * q / p : ℕ) : ℤ)) -
        3 * (p : ℤ) * (q : ℤ) ^ 2 * ((p : ℤ) - 1)) := by ring
  rw [hstep2, h2]
  have hstep3 : 6 * (q : ℤ) ^ 2 * (((q : ℤ) - 1) * (p : ℤ) * ((p : ℤ) - 1) -
      (∑ a ∈ Finset.Ico 1 q, ((a * p / q : ℕ) : ℤ) ^ 2) -
      (∑ a ∈ Finset.Ico 1 q, ((a * p / q : ℕ) : ℤ))) =
      6 * (q : ℤ) ^ 2 * ((q : ℤ) - 1) * (p : ℤ) * ((p : ℤ) - 1) -
      (6 * (q : ℤ) ^ 2 * ∑ a ∈ Finset.Ico 1 q, ((a * p / q : ℕ) : ℤ) ^ 2) -
      3 * (q : ℤ) ^ 2 * (2 * ∑ a ∈ Finset.Ico 1 q, ((a * p / q : ℕ) : ℤ)) := by ring
  rw [hstep3, h4, h3]
  ring

private lemma dedekindSumScaled_eq_zero_iff {p q : ℕ} (hp : 2 ≤ p) (hq : 1 ≤ q)
    (hcop : Nat.Coprime q p) :
    dedekindSumScaled q p = 0 ↔ (q : ZMod p) ^ 2 = -1 := by
  constructor
  · intro hzero
    have hrec := dedekind_reciprocity (by omega : 1 ≤ p) hq hcop
    rw [hzero, mul_zero, zero_add] at hrec
    have hdvd_q : (q : ℤ) ∣ 3 * dedekindSumScaled p q :=
      ⟨_, three_mul_dedekindSumScaled hq hcop.symm⟩
    rcases hdvd_q with ⟨t, ht⟩
    have hmul : (p : ℤ) * (q : ℤ) * ((p : ℤ) * t) =
        (p : ℤ) * (q : ℤ) * ((p : ℤ) ^ 2 + (q : ℤ) ^ 2 + 1 - 3 * (p : ℤ) * (q : ℤ)) := by
      calc
        (p : ℤ) * (q : ℤ) * ((p : ℤ) * t) = (p : ℤ) ^ 2 * ((q : ℤ) * t) := by ring
        _ = (p : ℤ) ^ 2 * (3 * dedekindSumScaled p q) := by rw [← ht]
        _ = 3 * (p : ℤ) ^ 2 * dedekindSumScaled p q := by ring
        _ = (p : ℤ) * (q : ℤ) * ((p : ℤ) ^ 2 + (q : ℤ) ^ 2 + 1 - 3 * (p : ℤ) * (q : ℤ)) := hrec
    have hpq_ne : (p : ℤ) * (q : ℤ) ≠ 0 := mul_ne_zero (by omega) (by omega)
    have hcancel := mul_left_cancel₀ hpq_ne hmul
    have hdvd_p : (p : ℤ) ∣ (q : ℤ) ^ 2 + 1 := by
      refine ⟨t - (p : ℤ) + 3 * (q : ℤ), ?_⟩
      linarith
    have hz : (((q : ℤ) ^ 2 + 1 : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd_p
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  · intro hsq
    have hlt : q % p < p := Nat.mod_lt _ (by omega)
    let q' : ℕ := p - q % p
    have hq'neg : (q' : ZMod p) = -(q : ZMod p) := by
      have h1 : ((q' + q % p : ℕ) : ZMod p) = 0 := by
        rw [Nat.sub_add_cancel (le_of_lt hlt), ZMod.natCast_self]
      push_cast at h1
      have hmod : ((q % p : ℕ) : ZMod p) = (q : ZMod p) := by
        exact (ZMod.natCast_eq_natCast_iff' (q % p) q p).mpr (Nat.mod_mod _ _)
      rw [hmod] at h1
      exact eq_neg_of_add_eq_zero_left h1
    have hcop' : Nat.Coprime q' p := by
      have hcop_mod : Nat.Coprime (q % p) p := by
        rw [Nat.coprime_iff_gcd_eq_one]
        have := Nat.gcd_rec p q
        rw [Nat.gcd_comm] at this
        rw [← this]
        exact hcop.gcd_eq_one
      rw [Nat.coprime_iff_gcd_eq_one]
      have hadd : q' + q % p = p := Nat.sub_add_cancel (le_of_lt hlt)
      have hgcd : Nat.gcd q' p = Nat.gcd (q % p) p := by
        have h2 : Nat.gcd q' (q % p + q') = Nat.gcd q' (q % p) := Nat.gcd_add_self_right q' (q % p)
        have h3 : Nat.gcd (q' + q % p) (q % p) = Nat.gcd q' (q % p) := Nat.gcd_add_self_left (q % p) q'
        rw [add_comm (q % p) q', hadd] at h2
        rw [hadd, Nat.gcd_comm] at h3
        rw [h2, ← h3]
      rw [hgcd]
      exact hcop_mod.gcd_eq_one
    have hinv : (q : ZMod p) * (q' : ZMod p) = 1 := by
      rw [hq'neg, mul_neg, ← sq, hsq, neg_neg]
    have heq1 : dedekindSumScaled q p = dedekindSumScaled q' p :=
      dedekindSumScaled_inv (by omega) hcop hcop' hinv
    have heq2 : dedekindSumScaled q' p = -dedekindSumScaled q p :=
      dedekindSumScaled_neg (by omega) hcop hq'neg
    omega

/-! ### Four Parts of the Main Theorem -/

private lemma unit_mul_left_cancel {p : ℕ} (u : (ZMod p)ˣ) {a b : ZMod p}
    (h : (u : ZMod p) * a = (u : ZMod p) * b) : a = b := by
  have h1 := congrArg (fun x => ((u⁻¹ : (ZMod p)ˣ) : ZMod p) * x) h
  simpa [← mul_assoc] using h1

private lemma part1_orient_homeo_iff (p q₁ q₂ : ℕ) (hp : 2 ≤ p)
    (hcop₁ : Nat.Coprime q₁ p) (hcop₂ : Nat.Coprime q₂ p) :
    (lensHomeo p (q₁ : ZMod p) (q₂ : ZMod p) ∧
        dedekindSumScaled q₁ p = dedekindSumScaled q₂ p) ↔
      lensOrientHomeo p (q₁ : ZMod p) (q₂ : ZMod p) := by
  have hq₁pos : 1 ≤ q₁ := by
    by_contra h0
    have hzero : q₁ = 0 := by omega
    subst hzero
    have : p = 1 := by simpa using hcop₁
    omega
  constructor
  · rintro ⟨hhomeo, hded⟩
    rcases hhomeo with h1 | h2 | h3 | h4
    · exact Or.inl h1
    · have hneg := dedekindSumScaled_neg (by omega : 1 ≤ p) hcop₁ h2
      have hzero : dedekindSumScaled q₁ p = 0 := by omega
      have hsq : (q₁ : ZMod p) ^ 2 = -1 :=
        (dedekindSumScaled_eq_zero_iff hp hq₁pos hcop₁).mp hzero
      right
      rw [h2, mul_neg, ← sq, hsq, neg_neg]
    · exact Or.inr h3
    · have : NeZero p := ⟨by omega⟩
      let u₁ : (ZMod p)ˣ := ZMod.unitOfCoprime q₁ hcop₁
      let q₁' : ℕ := ((u₁⁻¹ : (ZMod p)ˣ) : ZMod p).val
      have hq₁'_cast : (q₁' : ZMod p) = ((u₁⁻¹ : (ZMod p)ˣ) : ZMod p) :=
        ZMod.natCast_zmod_val _
      have hprod1 : (q₁ : ZMod p) * (q₁' : ZMod p) = 1 := by
        rw [hq₁'_cast]
        have hu : (q₁ : ZMod p) = (u₁ : ZMod p) := by simp [u₁]
        rw [hu]
        exact u₁.mul_inv
      have hq₂_neg : (q₂ : ZMod p) = -(q₁' : ZMod p) := by
        have hmul : (q₁ : ZMod p) * (q₂ : ZMod p) = (q₁ : ZMod p) * -(q₁' : ZMod p) := by
          rw [mul_neg, hprod1, h4]
        have hu : (q₁ : ZMod p) = (u₁ : ZMod p) := by simp [u₁]
        rw [hu] at hmul
        exact unit_mul_left_cancel u₁ hmul
      have hcop₁' : Nat.Coprime q₁' p := by
        have hlt : q₁' < p := ZMod.val_lt _
        obtain ⟨r, hqr, hrcop⟩ := zmod_mul_inv_val (by omega : 1 ≤ p) hcop₁
        have h1 : (q₁' : ZMod p) = (r : ZMod p) := by
          have hr : (q₁ : ZMod p) * (r : ZMod p) = 1 := by
            have : ((q₁ * r : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) :=
              (ZMod.natCast_eq_natCast_iff' (q₁ * r) 1 p).mpr hqr
            simpa [Nat.cast_mul] using this
          have hu : (q₁ : ZMod p) = (u₁ : ZMod p) := by simp [u₁]
          rw [hu] at hr hprod1
          exact unit_mul_left_cancel u₁ (hprod1.trans hr.symm)
        have hmod : q₁' % p = r % p := (ZMod.natCast_eq_natCast_iff' q₁' r p).mp h1
        rw [Nat.mod_eq_of_lt hlt] at hmod
        rw [hmod, Nat.coprime_iff_gcd_eq_one]
        have := Nat.gcd_rec p r
        rw [Nat.gcd_comm] at this
        rw [← this]
        exact hrcop.gcd_eq_one
      have hinv := dedekindSumScaled_inv (by omega : 1 ≤ p) hcop₁ hcop₁' hprod1
      have hneg := dedekindSumScaled_neg (by omega : 1 ≤ p) hcop₁' hq₂_neg
      have hzero : dedekindSumScaled q₁ p = 0 := by omega
      have hsq : (q₁ : ZMod p) ^ 2 = -1 :=
        (dedekindSumScaled_eq_zero_iff hp hq₁pos hcop₁).mp hzero
      left
      have hu : (q₁ : ZMod p) = (u₁ : ZMod p) := by simp [u₁]
      have hmul : (q₁ : ZMod p) * (q₂ : ZMod p) = (q₁ : ZMod p) * (q₁ : ZMod p) := by
        rw [h4, ← sq, hsq]
      rw [hu] at hmul
      exact unit_mul_left_cancel u₁ hmul
  · intro horient
    rcases horient with h1 | h2
    · exact ⟨Or.inl h1, dedekindSumScaled_congr h1.symm⟩
    · exact ⟨Or.inr (Or.inr (Or.inl h2)), dedekindSumScaled_inv (by omega) hcop₁ hcop₂ h2⟩

private lemma part2_reciprocity_and_vanishing (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hcop : Nat.Coprime q p) :
    3 * (q : ℤ) ^ 2 * dedekindSumScaled q p + 3 * (p : ℤ) ^ 2 * dedekindSumScaled p q =
      (p : ℤ) * (q : ℤ) * ((p : ℤ) ^ 2 + (q : ℤ) ^ 2 + 1 - 3 * (p : ℤ) * (q : ℤ)) ∧
    (p : ℤ) ∣ 3 * dedekindSumScaled q p ∧
    (2 ≤ p → (dedekindSumScaled q p = 0 ↔ (q : ZMod p) ^ 2 = -1)) :=
  ⟨dedekind_reciprocity hp hq hcop,
   ⟨_, three_mul_dedekindSumScaled hp hcop⟩,
   fun hp2 => dedekindSumScaled_eq_zero_iff hp2 hq hcop⟩

private lemma part3_no_sqrt_neg_one (p : ℕ) (q₁ q₂ : (ZMod p)ˣ)
    (hno : ¬ ∃ u : ZMod p, u ^ 2 = -1)
    (hhomeo : lensHomeo p (q₁ : ZMod p) (q₂ : ZMod p))
    (hhtpy : lensOrientHomotopy p (q₁ : ZMod p) (q₂ : ZMod p)) :
    lensOrientHomeo p (q₁ : ZMod p) (q₂ : ZMod p) := by
  rcases hhtpy with ⟨u, hu⟩
  rcases hhomeo with h1 | h2 | h3 | h4
  · exact Or.inl h1
  · exfalso
    apply hno
    refine ⟨(u : ZMod p) * ((q₁⁻¹ : (ZMod p)ˣ) : ZMod p), ?_⟩
    calc
      ((u : ZMod p) * ((q₁⁻¹ : (ZMod p)ˣ) : ZMod p)) ^ 2
          = (u : ZMod p) ^ 2 * (((q₁⁻¹ : (ZMod p)ˣ) : ZMod p) ^ 2) := by ring
      _ = ((q₁ : ZMod p) * (q₂ : ZMod p)) * (((q₁⁻¹ : (ZMod p)ˣ) : ZMod p) ^ 2) := by rw [← hu]
      _ = ((q₁ : ZMod p) * -(q₁ : ZMod p)) * (((q₁⁻¹ : (ZMod p)ˣ) : ZMod p) ^ 2) := by rw [h2]
      _ = -(((q₁ : ZMod p) * ((q₁⁻¹ : (ZMod p)ˣ) : ZMod p)) ^ 2) := by ring
      _ = -1 := by rw [q₁.mul_inv]; ring
  · exact Or.inr h3
  · exfalso
    apply hno
    exact ⟨(u : ZMod p), by rw [← hu, h4]⟩

private lemma part4_chiral_separation (p : ℕ) (hp : 5 ≤ p)
    (hsq : ∃ u : (ZMod p)ˣ, (u : ZMod p) ^ 2 = -1) :
    lensHomeo p (1 : ZMod p) ((p - 1 : ℕ) : ZMod p) ∧
    lensOrientHomotopy p (1 : ZMod p) ((p - 1 : ℕ) : ZMod p) ∧
    ¬ lensOrientHomeo p (1 : ZMod p) ((p - 1 : ℕ) : ZMod p) ∧
    dedekindSumScaled (p - 1) p < 0 ∧ 0 < dedekindSumScaled 1 p := by
  have hm1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
    have h1 : ((p - 1 + 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.sub_add_cancel (by omega), ZMod.natCast_self]
    push_cast at h1
    exact eq_neg_of_add_eq_zero_left h1
  have hhomeo : lensHomeo p (1 : ZMod p) ((p - 1 : ℕ) : ZMod p) :=
    Or.inr (Or.inl hm1)
  have hhtpy : lensOrientHomotopy p (1 : ZMod p) ((p - 1 : ℕ) : ZMod p) := by
    rcases hsq with ⟨u, hu⟩
    exact ⟨u, by rw [one_mul, hm1, hu]⟩
  have hnot : ¬ lensOrientHomeo p (1 : ZMod p) ((p - 1 : ℕ) : ZMod p) := by
    intro h
    have heq : (-1 : ZMod p) = 1 := by
      rcases h with h1 | h2
      · rw [hm1] at h1; exact h1
      · rw [hm1, one_mul] at h2; exact h2
    have h2 : ((2 : ℕ) : ZMod p) = ((0 : ℕ) : ZMod p) := by
      have hadd : (1 : ZMod p) + 1 = 0 := by
        have := congrArg (fun x : ZMod p => x + 1) heq
        simpa using this.symm
      rw [Nat.cast_ofNat, Nat.cast_zero, ← one_add_one_eq_two]
      exact hadd
    have hmod : 2 % p = 0 % p := (ZMod.natCast_eq_natCast_iff' 2 0 p).mp h2
    rw [Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at hmod
    omega
  have hpos : 0 < dedekindSumScaled 1 p := by
    unfold dedekindSumScaled
    have hterm : ∀ b ∈ Finset.Ico 1 p,
        (2 * (b : ℤ) - (p : ℤ)) * (2 * ((b * 1 % p : ℕ) : ℤ) - (p : ℤ)) =
          (2 * (b : ℤ) - (p : ℤ)) ^ 2 := by
      intro b hb
      rw [Finset.mem_Ico] at hb
      rw [mul_one, Nat.mod_eq_of_lt hb.2]
      ring
    rw [Finset.sum_congr rfl hterm]
    have h1mem : (1 : ℕ) ∈ Finset.Ico 1 p := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    have hle : (2 * ((1 : ℕ) : ℤ) - (p : ℤ)) ^ 2 ≤
        ∑ b ∈ Finset.Ico 1 p, (2 * (b : ℤ) - (p : ℤ)) ^ 2 :=
      Finset.single_le_sum (f := fun b : ℕ => (2 * (b : ℤ) - (p : ℤ)) ^ 2)
        (fun b _ => sq_nonneg _) h1mem
    have h1pos : 0 < (2 * ((1 : ℕ) : ℤ) - (p : ℤ)) ^ 2 := by
      have hlt : 2 * ((1 : ℕ) : ℤ) - (p : ℤ) < 0 := by omega
      nlinarith
    omega
  have hneg : dedekindSumScaled (p - 1) p < 0 := by
    have h1 : dedekindSumScaled (p - 1) p = -dedekindSumScaled 1 p :=
      dedekindSumScaled_neg (by omega) (Nat.coprime_one_left p) (by simpa using hm1)
    omega
  exact ⟨hhomeo, hhtpy, hnot, hneg, hpos⟩

end OMA.S_mo_468409.Proof

theorem OMA.solution : type_of% @OMA.S_mo_468409.main :=
  ⟨OMA.S_mo_468409.Proof.part1_orient_homeo_iff,
   OMA.S_mo_468409.Proof.part2_reciprocity_and_vanishing,
   OMA.S_mo_468409.Proof.part3_no_sqrt_neg_one,
   OMA.S_mo_468409.Proof.part4_chiral_separation⟩
