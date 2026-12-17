import OMAStatements.S_mo_268591

namespace OMA.S_mo_268591

/-! ### Modular 2x2 matrix arithmetic helpers -/

private theorem mat2Mul_mod_left (p : Nat) (M N : Mat2) :
    mat2Mul p (mat2Mod p M) N = mat2Mul p M N := by
  rcases M with ⟨a, b, c, d⟩
  rcases N with ⟨e, f, g, h⟩
  simp only [mat2Mul, mat2Mod, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Int.add_emod, Int.mul_emod]

private theorem mat2Mul_mod_right (p : Nat) (M N : Mat2) :
    mat2Mul p M (mat2Mod p N) = mat2Mul p M N := by
  rcases M with ⟨a, b, c, d⟩
  rcases N with ⟨e, f, g, h⟩
  simp only [mat2Mul, mat2Mod, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Int.add_emod, Int.mul_emod]

private theorem mat2Det_mod (p : Nat) (M : Mat2) :
    mat2Det p (mat2Mod p M) = mat2Det p M := by
  rcases M with ⟨a, b, c, d⟩
  simp only [mat2Det, mat2Mod]
  simp [Int.sub_emod, Int.mul_emod]

private theorem int_emod_eq_iff (p : Nat) (a b : Int) :
    a % (p : Int) = b % (p : Int) ↔ (p : Int) ∣ (a - b) := by
  constructor
  · intro h
    have h1 : (a - b) % (p : Int) = 0 := by
      rw [Int.sub_emod, h, Int.sub_self, Int.zero_emod]
    exact Int.dvd_of_emod_eq_zero h1
  · intro h
    rcases h with ⟨k, hk⟩
    have ha : a = b + (p : Int) * k := by omega
    rw [ha, Int.add_mul_emod_self_left]

private theorem one_emod_of_ge2 (p : Nat) (hp : 2 ≤ p) : (1 : Int) % (p : Int) = 1 := by
  exact Int.emod_eq_of_lt (by omega) (by omega)

/-! ### Prime divisibility helpers (fully constructive via Euclidean Bézout) -/

private theorem bezout_nat : ∀ (a b : Nat), ∃ u v : Int,
    (Nat.gcd a b : Int) = u * (a : Int) + v * (b : Int)
  | 0, b => ⟨0, 1, by simp⟩
  | a + 1, b => by
    have hlt : b % (a + 1) < a + 1 := Nat.mod_lt b (Nat.succ_pos a)
    rcases bezout_nat (b % (a + 1)) (a + 1) with ⟨u', v', huv⟩
    refine ⟨v' - u' * ((b / (a + 1) : Nat) : Int), u', ?_⟩
    rw [Nat.gcd_rec (a + 1) b, huv]
    have hdiv : (b : Int) = ((a + 1 : Nat) : Int) * ((b / (a + 1) : Nat) : Int) +
        ((b % (a + 1) : Nat) : Int) := by
      have hnat := (Nat.div_add_mod b (a + 1)).symm
      omega
    have hrem : ((b % (a + 1) : Nat) : Int) =
        (b : Int) - ((a + 1 : Nat) : Int) * ((b / (a + 1) : Nat) : Int) := by omega
    rw [hrem, Int.mul_sub, Int.sub_mul]
    have h1 : u' * (((a + 1 : Nat) : Int) * ((b / (a + 1) : Nat) : Int)) =
        u' * ((b / (a + 1) : Nat) : Int) * ((a + 1 : Nat) : Int) := by
      rw [Int.mul_comm ((a + 1 : Nat) : Int), Int.mul_assoc]
    rw [h1]
    omega
termination_by a _ => a

private theorem prime_dvd_mul_nat {p a b : Nat} (hp : IsPrimeNat p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  have hgd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 (Nat.gcd p a) hgd with h1 | hp'
  · right
    rcases bezout_nat p a with ⟨u, v, hbez⟩
    rw [h1] at hbez
    change (1 : Int) = u * (p : Int) + v * (a : Int) at hbez
    rcases h with ⟨k, hk⟩
    have hkab : (a : Int) * (b : Int) = (p : Int) * (k : Int) := by
      rw [← Int.natCast_mul, ← Int.natCast_mul, hk]
    have hbi : (b : Int) = (p : Int) * (u * (b : Int) + v * (k : Int)) := by
      calc (b : Int) = (1 : Int) * (b : Int) := (Int.one_mul _).symm
        _ = (u * (p : Int) + v * (a : Int)) * (b : Int) := by rw [← hbez]
        _ = (p : Int) * (u * (b : Int)) + v * ((a : Int) * (b : Int)) := by
            rw [Int.add_mul, Int.mul_comm u (p : Int), Int.mul_assoc, Int.mul_assoc]
        _ = (p : Int) * (u * (b : Int)) + v * ((p : Int) * (k : Int)) := by rw [hkab]
        _ = (p : Int) * (u * (b : Int) + v * (k : Int)) := by
            rw [Int.mul_left_comm v (p : Int) (k : Int), ← Int.mul_add]
    exact Int.ofNat_dvd.mp ⟨u * (b : Int) + v * (k : Int), hbi⟩
  · left
    rw [← hp']
    exact Nat.gcd_dvd_right p a

private theorem prime_dvd_mul_int {p : Nat} {a b : Int} (hp : IsPrimeNat p)
    (h : (p : Int) ∣ a * b) : (p : Int) ∣ a ∨ (p : Int) ∣ b := by
  have hnat : p ∣ a.natAbs * b.natAbs := by
    rw [← Int.natAbs_mul]
    exact Int.ofNat_dvd_left.mp h
  rcases prime_dvd_mul_nat hp hnat with ha | hb
  · left; exact Int.ofNat_dvd_left.mpr ha
  · right; exact Int.ofNat_dvd_left.mpr hb

private theorem prime_pow_dvd_sq {l : Nat} (hl : IsPrimeNat l) :
    ∀ (m : Nat) (B : Int), (l : Int) ^ (2 * m + 1) ∣ B * B → (l : Int) ^ (m + 1) ∣ B
  | 0, B, h => by
    simp only [Nat.mul_zero, Nat.zero_add, Int.pow_one] at h ⊢
    rcases prime_dvd_mul_int hl h with hB | hB <;> exact hB
  | m + 1, B, h => by
    have hlB2 : (l : Int) ∣ B * B := by
      have hsub : (l : Int) ∣ (l : Int) ^ (2 * (m + 1) + 1) := by
        refine ⟨(l : Int) ^ (2 * m + 2), ?_⟩
        have he : 2 * (m + 1) + 1 = (2 * m + 2) + 1 := by omega
        rw [he, Int.pow_succ']
      exact Int.dvd_trans hsub h
    have hlB : (l : Int) ∣ B := by
      rcases prime_dvd_mul_int hl hlB2 with h1 | h1 <;> exact h1
    rcases hlB with ⟨B', hB'⟩
    have hlne : (l : Int) ≠ 0 := by have := hl.1; omega
    have hred : (l : Int) ^ (2 * m + 1) ∣ B' * B' := by
      rcases h with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have hpow : (l : Int) ^ (2 * (m + 1) + 1) = (l : Int) * (l : Int) * (l : Int) ^ (2 * m + 1) := by
        have he : 2 * (m + 1) + 1 = ((2 * m + 1) + 1) + 1 := by omega
        rw [he, Int.pow_succ', Int.pow_succ', Int.mul_assoc]
      have heq : (l : Int) * ((l : Int) * (B' * B')) =
          (l : Int) * ((l : Int) * ((l : Int) ^ (2 * m + 1) * k)) := by
        calc (l : Int) * ((l : Int) * (B' * B'))
            = ((l : Int) * B') * ((l : Int) * B') := by
              rw [Int.mul_assoc, Int.mul_left_comm B' (l : Int) B', ← Int.mul_assoc]
          _ = B * B := by rw [← hB']
          _ = (l : Int) ^ (2 * (m + 1) + 1) * k := hk
          _ = ((l : Int) * (l : Int) * (l : Int) ^ (2 * m + 1)) * k := by rw [hpow]
          _ = (l : Int) * ((l : Int) * ((l : Int) ^ (2 * m + 1) * k)) := by
              rw [Int.mul_assoc, Int.mul_assoc]
      exact Int.eq_of_mul_eq_mul_left hlne (Int.eq_of_mul_eq_mul_left hlne heq)
    have hih := prime_pow_dvd_sq hl m B' hred
    rcases hih with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rw [hB', hc, ← Int.mul_assoc, ← Int.pow_succ']

private theorem prime_pow_dvd_cube {l : Nat} (hl : IsPrimeNat l) :
    ∀ (q : Nat) (A : Int), (l : Int) ^ (3 * q + 1) ∣ A * A * A → (l : Int) ^ (q + 1) ∣ A
  | 0, A, h => by
    simp only [Nat.mul_zero, Nat.zero_add, Int.pow_one] at h ⊢
    rcases prime_dvd_mul_int hl h with hA2 | hA
    · rcases prime_dvd_mul_int hl hA2 with hA | hA <;> exact hA
    · exact hA
  | q + 1, A, h => by
    have hlA3 : (l : Int) ∣ A * A * A := by
      have hsub : (l : Int) ∣ (l : Int) ^ (3 * (q + 1) + 1) := by
        refine ⟨(l : Int) ^ (3 * q + 3), ?_⟩
        have he : 3 * (q + 1) + 1 = (3 * q + 3) + 1 := by omega
        rw [he, Int.pow_succ']
      exact Int.dvd_trans hsub h
    have hlA : (l : Int) ∣ A := by
      rcases prime_dvd_mul_int hl hlA3 with hA2 | hA
      · rcases prime_dvd_mul_int hl hA2 with h1 | h1 <;> exact h1
      · exact hA
    rcases hlA with ⟨A', hA'⟩
    have hlne : (l : Int) ≠ 0 := by have := hl.1; omega
    have hred : (l : Int) ^ (3 * q + 1) ∣ A' * A' * A' := by
      rcases h with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have hpow : (l : Int) ^ (3 * (q + 1) + 1) =
          (l : Int) * ((l : Int) * ((l : Int) * (l : Int) ^ (3 * q + 1))) := by
        have he : 3 * (q + 1) + 1 = (((3 * q + 1) + 1) + 1) + 1 := by omega
        rw [he, Int.pow_succ', Int.pow_succ', Int.pow_succ']
      have hsq : (l : Int) * A' * ((l : Int) * A') = (l : Int) * ((l : Int) * (A' * A')) := by
        calc (l : Int) * A' * ((l : Int) * A')
            = (l : Int) * (A' * ((l : Int) * A')) := Int.mul_assoc (l : Int) A' ((l : Int) * A')
          _ = (l : Int) * ((l : Int) * (A' * A')) := by rw [Int.mul_left_comm A' (l : Int) A']
      have hcube : A * A * A = (l : Int) * ((l : Int) * ((l : Int) * (A' * A' * A'))) := by
        rw [hA', hsq]
        calc (l : Int) * ((l : Int) * (A' * A')) * ((l : Int) * A')
            = (l : Int) * (((l : Int) * (A' * A')) * ((l : Int) * A')) :=
                Int.mul_assoc (l : Int) ((l : Int) * (A' * A')) ((l : Int) * A')
          _ = (l : Int) * ((l : Int) * ((A' * A') * ((l : Int) * A'))) := by
                rw [Int.mul_assoc (l : Int) (A' * A') ((l : Int) * A')]
          _ = (l : Int) * ((l : Int) * ((l : Int) * (A' * A' * A'))) := by
                rw [Int.mul_left_comm (A' * A') (l : Int) A']
      have heq : (l : Int) * ((l : Int) * ((l : Int) * (A' * A' * A'))) =
          (l : Int) * ((l : Int) * ((l : Int) * ((l : Int) ^ (3 * q + 1) * k))) := by
        rw [← hcube, hk, hpow, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
      exact Int.eq_of_mul_eq_mul_left hlne
        (Int.eq_of_mul_eq_mul_left hlne (Int.eq_of_mul_eq_mul_left hlne heq))
    have hih := prime_pow_dvd_cube hl q A' hred
    rcases hih with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rw [hA', hc, ← Int.mul_assoc, ← Int.pow_succ']

/-! ### Part 1: Multiplicative reduction unipotent inertia order dichotomy -/

private theorem unipMat_det (p : Nat) (n : Int) (hp : IsPrimeNat p) :
    mat2Det p (unipMat p n) = 1 := by
  rw [unipMat, mat2Det_mod]
  simp only [mat2Det, Int.mul_one, Int.mul_zero, Int.sub_zero]
  exact one_emod_of_ge2 p hp.1

private theorem unipMat_pow (p : Nat) (n : Int) :
    ∀ k : Nat, mat2Pow p (unipMat p n) k = unipMat p ((k : Int) * n)
  | 0 => by
    simp only [mat2Pow, mat2Id, unipMat]
    simp
  | k + 1 => by
    rw [mat2Pow, unipMat_pow p n k, unipMat, unipMat, mat2Mul_mod_left, mat2Mul_mod_right]
    simp only [mat2Mul, mat2Mod, unipMat, Prod.mk.injEq]
    refine ⟨by simp, ?_, by simp, by simp⟩
    have hlin : (1 : Int) * ((k : Int) * n) + n * 1 = ((k + 1 : Nat) : Int) * n := by
      have : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
      rw [this, Int.add_mul, Int.one_mul, Int.one_mul, Int.mul_one, Int.add_comm]
    rw [hlin]

private theorem unipMat_eq_id_iff (p : Nat) (m : Int) :
    unipMat p m = mat2Id p ↔ (p : Int) ∣ m := by
  simp only [unipMat, mat2Id, mat2Mod, Prod.mk.injEq, true_and, and_true, Int.zero_emod]
  exact ⟨Int.dvd_of_emod_eq_zero, Int.emod_eq_zero_of_dvd⟩

private theorem unipMat_order_one (p : Nat) (n : Int)
    (hd : (p : Int) ∣ n) : HasExactOrder p (unipMat p n) 1 := by
  refine ⟨by omega, ?_, ?_⟩
  · rw [unipMat_pow, unipMat_eq_id_iff p]
    simpa using hd
  · intro k hk1 hk2; omega

private theorem unipMat_order_p (p : Nat) (n : Int) (hp : IsPrimeNat p)
    (hnd : ¬ ((p : Int) ∣ n)) : HasExactOrder p (unipMat p n) p := by
  refine ⟨by have := hp.1; omega, ?_, ?_⟩
  · rw [unipMat_pow, unipMat_eq_id_iff p]
    exact ⟨n, rfl⟩
  · intro k hk1 hk2 heq
    rw [unipMat_pow, unipMat_eq_id_iff p] at heq
    rcases prime_dvd_mul_int hp heq with hpk | hpn
    · have hk_dvd : p ∣ k := Int.ofNat_dvd.mp hpk
      have := Nat.le_of_dvd hk1 hk_dvd
      omega
    · exact hnd hpn

/-! ### Part 2: Minimal good-reduction extension index `12 / gcd(12, v)` -/

private theorem minGoodRedIndex_dvd_iff (v e : Nat) :
    12 ∣ e * v ↔ minGoodRedIndex v ∣ e := by
  have hgcd' : Nat.gcd 12 v = Nat.gcd (v % 12) 12 := Nat.gcd_rec 12 v
  have hmod : v = 12 * (v / 12) + v % 12 := (Nat.div_add_mod v 12).symm
  have hrem : v % 12 < 12 := Nat.mod_lt v (by omega)
  simp only [minGoodRedIndex, hgcd']
  have h12 : 12 ∣ e * v ↔ 12 ∣ e * (v % 12) := by
    have hmul : e * v = e * (12 * (v / 12)) + e * (v % 12) := by
      rw [← Nat.mul_add, ← hmod]
    rw [hmul]
    exact Nat.dvd_add_right ⟨e * (v / 12), by rw [← Nat.mul_assoc, Nat.mul_comm e 12, Nat.mul_assoc]⟩
  rw [h12]
  generalize v % 12 = r at hrem ⊢
  match r with
  | 0 =>
    have : 12 / Nat.gcd 0 12 = 1 := by decide
    rw [this]
    constructor <;> intro _
    · exact Nat.one_dvd e
    · exact ⟨0, by simp⟩
  | 1 =>
    have : 12 / Nat.gcd 1 12 = 12 := by decide
    rw [this]; simp
  | 2 =>
    have : 12 / Nat.gcd 2 12 = 6 := by decide
    rw [this]
    constructor <;> (rintro ⟨k, hk⟩; refine ⟨k, ?_⟩; omega)
  | 3 =>
    have : 12 / Nat.gcd 3 12 = 4 := by decide
    rw [this]
    constructor <;> (rintro ⟨k, hk⟩; refine ⟨k, ?_⟩; omega)
  | 4 =>
    have : 12 / Nat.gcd 4 12 = 3 := by decide
    rw [this]
    constructor <;> (rintro ⟨k, hk⟩; refine ⟨k, ?_⟩; omega)
  | 5 =>
    have : 12 / Nat.gcd 5 12 = 12 := by decide
    rw [this]
    constructor
    · rintro ⟨k, hk⟩; refine ⟨5 * k - 2 * e, ?_⟩; omega
    · rintro ⟨k, hk⟩; refine ⟨5 * k, ?_⟩; omega
  | 6 =>
    have : 12 / Nat.gcd 6 12 = 2 := by decide
    rw [this]
    constructor <;> (rintro ⟨k, hk⟩; refine ⟨k, ?_⟩; omega)
  | 7 =>
    have : 12 / Nat.gcd 7 12 = 12 := by decide
    rw [this]
    constructor
    · rintro ⟨k, hk⟩; refine ⟨7 * k - 4 * e, ?_⟩; omega
    · rintro ⟨k, hk⟩; refine ⟨7 * k, ?_⟩; omega
  | 8 =>
    have : 12 / Nat.gcd 8 12 = 3 := by decide
    rw [this]
    constructor
    · rintro ⟨k, hk⟩; refine ⟨e - k, ?_⟩; omega
    · rintro ⟨k, hk⟩; refine ⟨2 * k, ?_⟩; omega
  | 9 =>
    have : 12 / Nat.gcd 9 12 = 4 := by decide
    rw [this]
    constructor
    · rintro ⟨k, hk⟩; refine ⟨e - k, ?_⟩; omega
    · rintro ⟨k, hk⟩; refine ⟨3 * k, ?_⟩; omega
  | 10 =>
    have : 12 / Nat.gcd 10 12 = 6 := by decide
    rw [this]
    constructor
    · rintro ⟨k, hk⟩; refine ⟨e - k, ?_⟩; omega
    · rintro ⟨k, hk⟩; refine ⟨5 * k, ?_⟩; omega
  | 11 =>
    have : 12 / Nat.gcd 11 12 = 12 := by decide
    rw [this]
    constructor
    · rintro ⟨k, hk⟩; refine ⟨e - k, ?_⟩; omega
    · rintro ⟨k, hk⟩; refine ⟨11 * k, ?_⟩; omega
  | _ + 12 => omega

/-! ### Part 3: Potentially good reduction at `ℓ ≥ 5` forces `2 ∣ v ∨ 3 ∣ v` and `e ∈ {1,2,3,4,6}` -/

private theorem prime_pow_coprime_27 {l : Nat} (hl : IsPrimeNat l) (hl5 : 5 ≤ l) :
    ∀ (v : Nat) (x : Int), (l : Int) ^ v ∣ 27 * x → (l : Int) ^ v ∣ x
  | 0, x, _ => by simp
  | v + 1, x, h => by
    have hl27x : (l : Int) ∣ 27 * x :=
      Int.dvd_trans ⟨(l : Int) ^ v, by rw [← Int.pow_succ']⟩ h
    have hlx : (l : Int) ∣ x := by
      rcases prime_dvd_mul_int hl hl27x with h27 | hx
      · exfalso
        have hnat : l ∣ 27 := Int.ofNat_dvd.mp h27
        rcases hnat with ⟨q, hq⟩
        have hl3 : l ∣ 3 ∨ l ∣ 9 := prime_dvd_mul_nat hl (by show l ∣ 3 * 9; exact ⟨q, hq⟩)
        rcases hl3 with h3 | h9
        · have := Nat.le_of_dvd (by omega) h3; omega
        · rcases prime_dvd_mul_nat hl (by show l ∣ 3 * 3; exact h9) with h3 | h3 <;>
            (have := Nat.le_of_dvd (by omega) h3; omega)
      · exact hx
    rcases hlx with ⟨x', hx'⟩
    have hlne : (l : Int) ≠ 0 := by omega
    have hred : (l : Int) ^ v ∣ 27 * x' := by
      rcases h with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have heq : (l : Int) * (27 * x') = (l : Int) * ((l : Int) ^ v * k) := by
        calc (l : Int) * (27 * x') = 27 * ((l : Int) * x') := Int.mul_left_comm _ _ _
          _ = 27 * x := by rw [← hx']
          _ = (l : Int) ^ (v + 1) * k := hk
          _ = (l : Int) * ((l : Int) ^ v * k) := by rw [Int.pow_succ', Int.mul_assoc]
      exact Int.eq_of_mul_eq_mul_left hlne heq
    have hih := prime_pow_coprime_27 hl hl5 v x' hred
    rcases hih with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rw [hx', hc, Int.pow_succ', Int.mul_assoc]

private theorem int_mul_four_cube (A : Int) : 4 * A * A * A = 4 * (A * A * A) := by
  calc 4 * A * A * A = 4 * (A * A) * A := by rw [Int.mul_assoc 4 A A]
    _ = 4 * (A * A * A) := Int.mul_assoc 4 (A * A) A

private theorem int_mul_sq_pair (L c : Int) :
    L * c * (L * c) = L * L * (c * c) := by
  calc L * c * (L * c) = L * (c * (L * c)) := Int.mul_assoc L c (L * c)
    _ = L * (L * (c * c)) := by rw [Int.mul_left_comm c L c]
    _ = L * L * (c * c) := (Int.mul_assoc L L (c * c)).symm

private theorem int_mul_cube_pair (L c : Int) :
    L * c * (L * c) * (L * c) = L * L * L * (c * c * c) := by
  calc L * c * (L * c) * (L * c) = L * L * (c * c) * (L * c) := by rw [int_mul_sq_pair]
    _ = (L * L) * ((c * c) * (L * c)) := Int.mul_assoc (L * L) (c * c) (L * c)
    _ = (L * L) * (L * (c * c * c)) := by rw [Int.mul_left_comm (c * c) L c]
    _ = L * L * L * (c * c * c) := (Int.mul_assoc (L * L) L (c * c * c)).symm

private theorem pot_good_parity_and_index (l v : Nat) (A B : Int)
    (hl : IsPrimeNat l) (hl5 : 5 ≤ l)
    (hval : IsValAt l v (weierstrassD A B))
    (hA3 : (l : Int) ^ v ∣ A * A * A) :
    (2 ∣ v ∨ 3 ∣ v) ∧
    (minGoodRedIndex v = 1 ∨ minGoodRedIndex v = 2 ∨
     minGoodRedIndex v = 3 ∨ minGoodRedIndex v = 4 ∨ minGoodRedIndex v = 6) := by
  have h23 : 2 ∣ v ∨ 3 ∣ v := by
    rcases Decidable.em (2 ∣ v) with h2 | h2
    · exact Or.inl h2
    · rcases Decidable.em (3 ∣ v) with h3 | h3
      · exact Or.inr h3
      · exfalso
        have h4A3 : (l : Int) ^ v ∣ 4 * A * A * A := by
          rcases hA3 with ⟨c, hc⟩
          refine ⟨4 * c, ?_⟩
          calc 4 * A * A * A = 4 * (A * A * A) := int_mul_four_cube A
            _ = 4 * ((l : Int) ^ v * c) := by rw [hc]
            _ = (l : Int) ^ v * (4 * c) := Int.mul_left_comm _ _ _
        have h27B2 : (l : Int) ^ v ∣ 27 * (B * B) := by
          have hd : (l : Int) ^ v ∣ weierstrassD A B - 4 * A * A * A :=
            Int.dvd_sub hval.2.1 h4A3
          have heq : weierstrassD A B - 4 * A * A * A = 27 * (B * B) := by
            simp only [weierstrassD]
            calc 4 * A * A * A + 27 * B * B - 4 * A * A * A = 27 * B * B := by omega
              _ = 27 * (B * B) := Int.mul_assoc 27 B B
          rw [heq] at hd
          exact hd
        have hB2 : (l : Int) ^ v ∣ B * B := prime_pow_coprime_27 hl hl5 v (B * B) h27B2
        have hv2 : v = 2 * (v / 2) + 1 := by omega
        have hB1 : (l : Int) ^ (v / 2 + 1) ∣ B :=
          prime_pow_dvd_sq hl (v / 2) B (by rw [← hv2]; exact hB2)
        have hB2_next : (l : Int) ^ (v + 1) ∣ B * B := by
          rcases hB1 with ⟨c, hc⟩
          refine ⟨c * c, ?_⟩
          have hpow : (l : Int) ^ (v + 1) = (l : Int) ^ (v / 2 + 1) * (l : Int) ^ (v / 2 + 1) := by
            rw [← Int.pow_add]
            congr 1; omega
          rw [hc, hpow]
          exact int_mul_sq_pair ((l : Int) ^ (v / 2 + 1)) c
        have hA3_base : (l : Int) ^ (3 * (v / 3) + 1) ∣ A * A * A := by
          have hsub : (l : Int) ^ (3 * (v / 3) + 1) ∣ (l : Int) ^ v := by
            refine ⟨(l : Int) ^ (v - (3 * (v / 3) + 1)), ?_⟩
            rw [← Int.pow_add]
            congr 1; omega
          exact Int.dvd_trans hsub hA3
        have hA1 : (l : Int) ^ (v / 3 + 1) ∣ A := prime_pow_dvd_cube hl (v / 3) A hA3_base
        have hA3_next : (l : Int) ^ (v + 1) ∣ A * A * A := by
          rcases hA1 with ⟨c, hc⟩
          have hcube : (l : Int) ^ (3 * (v / 3 + 1)) ∣ A * A * A := by
            refine ⟨c * c * c, ?_⟩
            have hpow : (l : Int) ^ (3 * (v / 3 + 1)) =
                (l : Int) ^ (v / 3 + 1) * (l : Int) ^ (v / 3 + 1) * (l : Int) ^ (v / 3 + 1) := by
              rw [← Int.pow_add, ← Int.pow_add]
              congr 1; omega
            rw [hc, hpow]
            exact int_mul_cube_pair ((l : Int) ^ (v / 3 + 1)) c
          have hsub : (l : Int) ^ (v + 1) ∣ (l : Int) ^ (3 * (v / 3 + 1)) := by
            refine ⟨(l : Int) ^ (3 * (v / 3 + 1) - (v + 1)), ?_⟩
            rw [← Int.pow_add]
            congr 1; omega
          exact Int.dvd_trans hsub hcube
        have hD_next : (l : Int) ^ (v + 1) ∣ weierstrassD A B := by
          simp only [weierstrassD]
          have h1 : (l : Int) ^ (v + 1) ∣ 4 * A * A * A := by
            rcases hA3_next with ⟨c, hc⟩
            refine ⟨4 * c, ?_⟩
            calc 4 * A * A * A = 4 * (A * A * A) := int_mul_four_cube A
              _ = 4 * ((l : Int) ^ (v + 1) * c) := by rw [hc]
              _ = (l : Int) ^ (v + 1) * (4 * c) := Int.mul_left_comm _ _ _
          have h2 : (l : Int) ^ (v + 1) ∣ 27 * B * B := by
            rcases hB2_next with ⟨c, hc⟩
            refine ⟨27 * c, ?_⟩
            calc 27 * B * B = 27 * (B * B) := Int.mul_assoc _ _ _
              _ = 27 * ((l : Int) ^ (v + 1) * c) := by rw [hc]
              _ = (l : Int) ^ (v + 1) * (27 * c) := Int.mul_left_comm _ _ _
          exact Int.dvd_add h1 h2
        exact hval.2.2 hD_next
  refine ⟨h23, ?_⟩
  have hgcd' : Nat.gcd 12 v = Nat.gcd (v % 12) 12 := Nat.gcd_rec 12 v
  have hrem : v % 12 < 12 := Nat.mod_lt v (by omega)
  have h23r : 2 ∣ (v % 12) ∨ 3 ∣ (v % 12) := by omega
  simp only [minGoodRedIndex, hgcd']
  generalize v % 12 = r at hrem h23r ⊢
  match r with
  | 0 => left; decide
  | 1 => exfalso; omega
  | 2 => right; right; right; right; decide
  | 3 => right; right; right; left; decide
  | 4 => right; right; left; decide
  | 5 => exfalso; omega
  | 6 => right; left; decide
  | 7 => exfalso; omega
  | 8 => right; right; left; decide
  | 9 => right; right; right; left; decide
  | 10 => right; right; right; right; decide
  | 11 => exfalso; omega
  | _ + 12 => omega

/-! ### Part 4: Explicit `SL₂(ℤ/pℤ)` realizations of tame orders `2, 3, 4, 6` -/

private def mat2MulRaw (M N : Mat2) : Mat2 :=
  (M.1 * N.1 + M.2.1 * N.2.2.1,
   M.1 * N.2.1 + M.2.1 * N.2.2.2,
   M.2.2.1 * N.1 + M.2.2.2 * N.2.2.1,
   M.2.2.1 * N.2.1 + M.2.2.2 * N.2.2.2)

private def mat2PowRaw (M : Mat2) : Nat → Mat2
  | 0 => (1, 0, 0, 1)
  | k + 1 => mat2MulRaw M (mat2PowRaw M k)

private theorem mat2Pow_mod_eq (p : Nat) (M : Mat2) :
    ∀ k : Nat, mat2Pow p (mat2Mod p M) k = mat2Mod p (mat2PowRaw M k)
  | 0 => rfl
  | k + 1 => by
    simp only [mat2Pow, mat2PowRaw]
    rw [mat2Pow_mod_eq p M k, mat2Mul_mod_left, mat2Mul_mod_right]
    rfl

private theorem neg_one_emod_ne_one (p : Nat) (hp : 3 ≤ p) :
    (-1 : Int) % (p : Int) ≠ (1 : Int) % (p : Int) := by
  intro h
  have hd : (p : Int) ∣ (-1 : Int) - 1 := (int_emod_eq_iff p (-1) 1).mp h
  have h2 : p ∣ 2 := by
    have : ((-1 : Int) - 1).natAbs = 2 := by decide
    have hnat := Int.ofNat_dvd_left.mp hd
    rw [this] at hnat
    exact hnat
  have := Nat.le_of_dvd (by omega) h2
  omega

private theorem zero_emod_ne_one (p : Nat) (hp : 3 ≤ p) :
    (0 : Int) % (p : Int) ≠ (1 : Int) % (p : Int) := by
  rw [Int.zero_emod, one_emod_of_ge2 p (by omega)]
  omega

private theorem one_emod_ne_zero (p : Nat) (hp : 3 ≤ p) :
    (1 : Int) % (p : Int) ≠ (0 : Int) % (p : Int) :=
  (zero_emod_ne_one p hp).symm

private theorem tameMat2_spec (p : Nat) (hp : 3 ≤ p) :
    mat2Det p (tameMat2 p) = 1 ∧ HasExactOrder p (tameMat2 p) 2 := by
  refine ⟨?_, by omega, ?_, ?_⟩
  · rw [tameMat2, mat2Det_mod]
    simp only [mat2Det]
    exact one_emod_of_ge2 p (by omega)
  · rw [tameMat2, mat2Pow_mod_eq]; rfl
  · intro k hk1 hk2 heq
    have hk : k = 1 := by omega
    subst hk
    rw [tameMat2, mat2Pow_mod_eq] at heq
    simp only [mat2PowRaw, mat2MulRaw, mat2Id, mat2Mod, Prod.mk.injEq] at heq
    exact neg_one_emod_ne_one p hp heq.1

private theorem tameMat3_spec (p : Nat) (hp : 3 ≤ p) :
    mat2Det p (tameMat3 p) = 1 ∧ HasExactOrder p (tameMat3 p) 3 := by
  refine ⟨?_, by omega, ?_, ?_⟩
  · rw [tameMat3, mat2Det_mod]
    simp only [mat2Det]
    exact one_emod_of_ge2 p (by omega)
  · rw [tameMat3, mat2Pow_mod_eq]; rfl
  · intro k hk1 hk2 heq
    match k with
    | 1 =>
      rw [tameMat3, mat2Pow_mod_eq] at heq
      simp only [mat2PowRaw, mat2MulRaw, mat2Id, mat2Mod, Prod.mk.injEq] at heq
      exact zero_emod_ne_one p hp heq.1
    | 2 =>
      rw [tameMat3, mat2Pow_mod_eq] at heq
      simp only [mat2PowRaw, mat2MulRaw, mat2Id, mat2Mod, Prod.mk.injEq] at heq
      exact neg_one_emod_ne_one p hp heq.1
    | 0 | _ + 3 => omega

private theorem tameMat4_spec (p : Nat) (hp : 3 ≤ p) :
    mat2Det p (tameMat4 p) = 1 ∧ HasExactOrder p (tameMat4 p) 4 := by
  refine ⟨?_, by omega, ?_, ?_⟩
  · rw [tameMat4, mat2Det_mod]
    simp only [mat2Det]
    exact one_emod_of_ge2 p (by omega)
  · rw [tameMat4, mat2Pow_mod_eq]; rfl
  · intro k hk1 hk2 heq
    match k with
    | 1 =>
      rw [tameMat4, mat2Pow_mod_eq] at heq
      simp only [mat2PowRaw, mat2MulRaw, mat2Id, mat2Mod, Prod.mk.injEq] at heq
      exact zero_emod_ne_one p hp heq.1
    | 2 =>
      rw [tameMat4, mat2Pow_mod_eq] at heq
      simp only [mat2PowRaw, mat2MulRaw, mat2Id, mat2Mod, Prod.mk.injEq] at heq
      exact neg_one_emod_ne_one p hp heq.1
    | 3 =>
      rw [tameMat4, mat2Pow_mod_eq] at heq
      simp only [mat2PowRaw, mat2MulRaw, mat2Id, mat2Mod, Prod.mk.injEq] at heq
      exact zero_emod_ne_one p hp heq.1
    | 0 | _ + 4 => omega

private theorem tameMat6_spec (p : Nat) (hp : 3 ≤ p) :
    mat2Det p (tameMat6 p) = 1 ∧ HasExactOrder p (tameMat6 p) 6 := by
  refine ⟨?_, by omega, ?_, ?_⟩
  · rw [tameMat6, mat2Det_mod]
    simp only [mat2Det]
    exact one_emod_of_ge2 p (by omega)
  · rw [tameMat6, mat2Pow_mod_eq]; rfl
  · intro k hk1 hk2 heq
    match k with
    | 1 =>
      rw [tameMat6, mat2Pow_mod_eq] at heq
      simp only [mat2PowRaw, mat2MulRaw, mat2Id, mat2Mod, Prod.mk.injEq] at heq
      exact zero_emod_ne_one p hp heq.1
    | 2 =>
      rw [tameMat6, mat2Pow_mod_eq] at heq
      simp only [mat2PowRaw, mat2MulRaw, mat2Id, mat2Mod, Prod.mk.injEq] at heq
      exact neg_one_emod_ne_one p hp heq.1
    | 3 =>
      rw [tameMat6, mat2Pow_mod_eq] at heq
      simp only [mat2PowRaw, mat2MulRaw, mat2Id, mat2Mod, Prod.mk.injEq] at heq
      exact neg_one_emod_ne_one p hp heq.1
    | 4 =>
      rw [tameMat6, mat2Pow_mod_eq] at heq
      simp only [mat2PowRaw, mat2MulRaw, mat2Id, mat2Mod, Prod.mk.injEq] at heq
      exact zero_emod_ne_one p hp heq.1
    | 5 =>
      rw [tameMat6, mat2Pow_mod_eq] at heq
      simp only [mat2PowRaw, mat2MulRaw, mat2Id, mat2Mod, Prod.mk.injEq] at heq
      exact one_emod_ne_zero p hp heq.2.1
    | 0 | _ + 6 => omega

/-! ### Part 5: Concrete elliptic curve witnesses at `ℓ = 5` -/

private theorem prime_7 : IsPrimeNat 7 := by
  refine ⟨by omega, fun d hd => ?_⟩
  have hle : d ≤ 7 := Nat.le_of_dvd (by omega) hd
  rcases hd with ⟨q, hq⟩
  match d with
  | 0 => simp at hq
  | 1 => left; rfl
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => right; rfl
  | _ + 8 => omega

private theorem witness_mult :
    IsValAt 5 3 (weierstrassD (-3) 127) ∧ ¬ ((5 : Int) ∣ (-3 : Int)) ∧
    HasExactOrder 3 (unipMat 3 3) 1 ∧ HasExactOrder 7 (unipMat 7 3) 7 := by
  refine ⟨⟨by decide, ⟨3483, by decide⟩, ?_⟩, ?_,
    unipMat_order_one 3 3 ⟨1, by decide⟩,
    unipMat_order_p 7 3 prime_7 ?_⟩
  · rintro ⟨k, hk⟩; simp only [weierstrassD] at hk; omega
  · rintro ⟨k, hk⟩; omega
  · rintro ⟨k, hk⟩; omega

private theorem witness_additive :
    IsValAt 5 6 (weierstrassD (-25) 0) ∧ minGoodRedIndex 6 = 2 ∧
    IsValAt 5 4 (weierstrassD 0 25) ∧ minGoodRedIndex 4 = 3 ∧
    IsValAt 5 3 (weierstrassD 5 0) ∧ minGoodRedIndex 3 = 4 ∧
    IsValAt 5 2 (weierstrassD 0 5) ∧ minGoodRedIndex 2 = 6 := by
  refine ⟨⟨by decide, ⟨-4, by decide⟩, by rintro ⟨k, hk⟩; simp only [weierstrassD] at hk; omega⟩,
          by decide,
          ⟨by decide, ⟨27, by decide⟩, by rintro ⟨k, hk⟩; simp only [weierstrassD] at hk; omega⟩,
          by decide,
          ⟨by decide, ⟨4, by decide⟩, by rintro ⟨k, hk⟩; simp only [weierstrassD] at hk; omega⟩,
          by decide,
          ⟨by decide, ⟨27, by decide⟩, by rintro ⟨k, hk⟩; simp only [weierstrassD] at hk; omega⟩,
          by decide⟩

end OMA.S_mo_268591

theorem OMA.solution : type_of% @OMA.S_mo_268591.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p n hp
    exact ⟨OMA.S_mo_268591.unipMat_det p n hp,
           OMA.S_mo_268591.unipMat_pow p n,
           OMA.S_mo_268591.unipMat_order_one p n,
           OMA.S_mo_268591.unipMat_order_p p n hp⟩
  · exact OMA.S_mo_268591.minGoodRedIndex_dvd_iff
  · exact OMA.S_mo_268591.pot_good_parity_and_index
  · intro p _ hp3
    exact ⟨OMA.S_mo_268591.tameMat2_spec p hp3,
           OMA.S_mo_268591.tameMat3_spec p hp3,
           OMA.S_mo_268591.tameMat4_spec p hp3,
           OMA.S_mo_268591.tameMat6_spec p hp3⟩
  · exact ⟨OMA.S_mo_268591.witness_mult.1,
           OMA.S_mo_268591.witness_mult.2.1,
           OMA.S_mo_268591.witness_mult.2.2.1,
           OMA.S_mo_268591.witness_mult.2.2.2,
           OMA.S_mo_268591.witness_additive.1,
           OMA.S_mo_268591.witness_additive.2.1,
           OMA.S_mo_268591.witness_additive.2.2.1,
           OMA.S_mo_268591.witness_additive.2.2.2.1,
           OMA.S_mo_268591.witness_additive.2.2.2.2.1,
           OMA.S_mo_268591.witness_additive.2.2.2.2.2.1,
           OMA.S_mo_268591.witness_additive.2.2.2.2.2.2.1,
           OMA.S_mo_268591.witness_additive.2.2.2.2.2.2.2⟩
