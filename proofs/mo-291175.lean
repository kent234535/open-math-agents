import OMAStatements.S_mo_291175

namespace OMA.S_mo_291175

/-! ### Constructive Bézout and prime divisibility -/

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

private theorem int_emod_eq_iff (m : Nat) (a b : Int) :
    a % (m : Int) = b % (m : Int) ↔ (m : Int) ∣ (a - b) := by
  constructor
  · intro h
    have h1 : (a - b) % (m : Int) = 0 := by
      rw [Int.sub_emod, h, Int.sub_self, Int.zero_emod]
    exact Int.dvd_of_emod_eq_zero h1
  · intro h
    rcases h with ⟨k, hk⟩
    have ha : a = b + (m : Int) * k := by omega
    rw [ha, Int.add_mul_emod_self_left]

/-! ### Part 1a: `Φ_p(X + 1)` is `p`-Eisenstein -/

private theorem natChoose_self : ∀ n : Nat, natChoose n n = 1
  | 0 => rfl
  | n + 1 => by
    have hzero : ∀ m k : Nat, m < k → natChoose m k = 0 := by
      intro m
      induction m with
      | zero =>
        intro k hk
        cases k with
        | zero => omega
        | succ k' => rfl
      | succ m ih =>
        intro k hk
        cases k with
        | zero => omega
        | succ k' =>
          simp only [natChoose, ih k' (by omega), ih (k' + 1) (by omega)]
    simp only [natChoose, natChoose_self n, hzero n (n + 1) (by omega)]

private theorem natChoose_one : ∀ n : Nat, natChoose n 1 = n
  | 0 => rfl
  | n + 1 => by
    simp only [natChoose, natChoose_one n]
    omega

private theorem natChoose_mul_succ :
    ∀ (n k : Nat), (k + 1) * natChoose (n + 1) (k + 1) = (n + 1) * natChoose n k
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | n + 1, 0 => by
    change 1 * natChoose (n + 2) 1 = (n + 2) * natChoose (n + 1) 0
    rw [natChoose_one]
    simp [natChoose]
  | n + 1, k + 1 => by
    change (k + 2) * (natChoose (n + 1) (k + 1) + natChoose (n + 1) (k + 2)) =
      (n + 2) * natChoose (n + 1) (k + 1)
    have ih1 := natChoose_mul_succ n (k + 1)
    have ih2 := natChoose_mul_succ n k
    rw [Nat.mul_add, ih1]
    have hsplit : (k + 2) * natChoose (n + 1) (k + 1) =
        natChoose (n + 1) (k + 1) + (k + 1) * natChoose (n + 1) (k + 1) := by
      rw [Nat.succ_mul, Nat.add_comm]
    rw [hsplit, ih2]
    have hmul : (n + 1) * natChoose n k + (n + 1) * natChoose n (k + 1) =
        (n + 1) * natChoose (n + 1) (k + 1) := by
      rw [← Nat.mul_add]; rfl
    rw [Nat.add_assoc, hmul, Nat.add_comm, ← Nat.succ_mul]

private theorem cyclotomic_eisenstein (p : Nat) (hp : IsPrimeNat p) :
    cyclotomicShiftCoeff p (p - 1) = 1 ∧
    (∀ j : Nat, j + 1 < p → p ∣ cyclotomicShiftCoeff p j) ∧
    cyclotomicShiftCoeff p 0 = p ∧
    ¬ (p * p ∣ cyclotomicShiftCoeff p 0) := by
  have hp2 : 2 ≤ p := hp.1
  have hp_eq : p - 1 + 1 = p := by omega
  refine ⟨?_, ?_, natChoose_one p, ?_⟩
  · simp only [cyclotomicShiftCoeff, hp_eq, natChoose_self]
  · intro j hj
    cases hp_succ : p with
    | zero => omega
    | succ n =>
      rw [hp_succ] at hp hp2 hj
      have hmul : (j + 1) * natChoose (n + 1) (j + 1) = (n + 1) * natChoose n j :=
        natChoose_mul_succ n j
      have hdvd : (n + 1) ∣ (j + 1) * natChoose (n + 1) (j + 1) :=
        ⟨natChoose n j, hmul⟩
      rcases prime_dvd_mul_nat hp hdvd with hjl | hch
      · have := Nat.le_of_dvd (by omega) hjl
        omega
      · exact hch
  · simp only [cyclotomicShiftCoeff, Nat.zero_add, natChoose_one]
    intro h
    have hle := Nat.le_of_dvd (by omega) h
    have hlt : p < p * p := by
      have : p * 1 < p * p := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      simpa using this
    omega

/-! ### Part 1b: Distinct primes `p ≠ ℓ` yield `ℓ ∈ (ℤ/pℤ)ˣ` -/

private theorem distinct_primes_unit (p l : Nat) (hp : IsPrimeNat p) (hl : IsPrimeNat l)
    (hne : p ≠ l) :
    ¬ (p ∣ l) ∧ ∃ u : Int, ((l : Int) * u) % (p : Int) = (1 : Int) % (p : Int) := by
  have hnd : ¬ (p ∣ l) := by
    intro h
    rcases hl.2 p h with h1 | heq
    · have := hp.1; omega
    · exact hne heq
  refine ⟨hnd, ?_⟩
  have hgcd : Nat.gcd p l = 1 := by
    rcases hp.2 (Nat.gcd p l) (Nat.gcd_dvd_left p l) with h1 | hpeq
    · exact h1
    · exfalso
      rw [← hpeq] at hnd
      exact hnd (Nat.gcd_dvd_right p l)
  rcases bezout_nat p l with ⟨a, b, hbez⟩
  rw [hgcd] at hbez
  refine ⟨b, ?_⟩
  have hlin : (l : Int) * b = 1 + (p : Int) * (-a) := by
    change (1 : Int) = a * (p : Int) + b * (l : Int) at hbez
    rw [Int.mul_comm (l : Int) b, Int.mul_comm (p : Int) (-a), Int.neg_mul]
    omega
  rw [hlin, Int.add_mul_emod_self_left]

/-! ### Part 2: Weil-pairing determinant obstruction -/

private theorem mat2Det_mod (m : Nat) (M : Mat2) :
    mat2Det m (mat2Mod m M) = mat2Det m M := by
  rcases M with ⟨a, b, c, d⟩
  simp only [mat2Det, mat2Mod]
  simp [Int.sub_emod, Int.mul_emod]

private theorem weil_det_obstruction (p n : Nat) (hpn : 3 ≤ p ^ n) :
    ((-1 : Int) * (-1 : Int)) % ((p ^ n : Nat) : Int) = (1 : Int) % ((p ^ n : Nat) : Int) ∧
    (-1 : Int) % ((p ^ n : Nat) : Int) ≠ (1 : Int) % ((p ^ n : Nat) : Int) ∧
    ∀ M : Mat2,
      mat2Det (p ^ n) M = (-1 : Int) % ((p ^ n : Nat) : Int) →
      mat2Mod (p ^ n) M ≠ mat2Id (p ^ n) := by
  have hne : (-1 : Int) % ((p ^ n : Nat) : Int) ≠ (1 : Int) % ((p ^ n : Nat) : Int) := by
    intro h
    have hd : ((p ^ n : Nat) : Int) ∣ (-1 : Int) - 1 := (int_emod_eq_iff (p ^ n) (-1) 1).mp h
    have hnat : p ^ n ∣ 2 := by
      have h2 : ((-1 : Int) - 1).natAbs = 2 := by decide
      have h' := Int.ofNat_dvd_left.mp hd
      rwa [h2] at h'
    have := Nat.le_of_dvd (by omega) hnat
    omega
  refine ⟨rfl, hne, ?_⟩
  intro M hdet hmod
  have hdet_id : mat2Det (p ^ n) (mat2Id (p ^ n)) = (1 : Int) % ((p ^ n : Nat) : Int) := by
    rw [mat2Id, mat2Det_mod]
    simp [mat2Det]
  have h1 : mat2Det (p ^ n) M = (1 : Int) % ((p ^ n : Nat) : Int) := by
    rw [← mat2Det_mod, hmod, hdet_id]
  rw [hdet] at h1
  exact hne h1

/-! ### Part 3a & 3b: Good ordinary vs. good supersingular inertia actions -/

private theorem ord_inertia_spec (p : Nat) (hp : IsPrimeNat p) (hp3 : 3 ≤ p) (u : Int)
    (hu : u % (p : Int) ≠ (1 : Int) % (p : Int)) :
    mat2Det p (ordInertiaMat p u) = u % (p : Int) ∧
    (∀ x y : Int,
      mat2Act p (ordInertiaMat p u) (x, y) = (x % (p : Int), y % (p : Int)) ↔
      (p : Int) ∣ x) ∧
    mat2Act p (ordInertiaMat p u) (0, 1) = ((0 : Int) % (p : Int), (1 : Int) % (p : Int)) ∧
    mat2Act p (ordInertiaMat p u) (1, 0) ≠ ((1 : Int) % (p : Int), (0 : Int) % (p : Int)) := by
  have hnd : ¬ ((p : Int) ∣ (u - 1)) := by
    intro hd
    exact hu ((int_emod_eq_iff p u 1).mpr hd)
  have hdet : mat2Det p (ordInertiaMat p u) = u % (p : Int) := by
    rw [ordInertiaMat, mat2Det_mod]
    simp [mat2Det]
  have hfix : ∀ x y : Int,
      mat2Act p (ordInertiaMat p u) (x, y) = (x % (p : Int), y % (p : Int)) ↔ (p : Int) ∣ x := by
    intro x y
    simp only [ordInertiaMat, mat2Act, mat2Mod, Int.zero_emod, Int.zero_mul, Int.add_zero,
      Int.zero_add, Prod.mk.injEq]
    have hy : ((1 : Int) % (p : Int) * y) % (p : Int) = y % (p : Int) := by
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod, Int.one_mul]
    have hx : ((u % (p : Int) * x) % (p : Int)) = (u * x) % (p : Int) := by
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    simp only [hy, hx, and_true, int_emod_eq_iff]
    have hsub : u * x - x = (u - 1) * x := by rw [Int.sub_mul, Int.one_mul]
    rw [hsub]
    constructor
    · intro hd
      rcases prime_dvd_mul_int hp hd with h1 | h2
      · exact False.elim (hnd h1)
      · exact h2
    · intro hd
      exact Int.dvd_mul_of_dvd_right hd
  refine ⟨hdet, hfix, (hfix 0 1).mpr ⟨0, by simp⟩, ?_⟩
  intro h
  have h1 : (p : Int) ∣ 1 := (hfix 1 0).mp h
  have hnat : p ∣ 1 := Int.ofNat_dvd.mp h1
  have := Nat.le_of_dvd (by omega) hnat
  omega

private theorem ss_inertia_spec (p : Nat) (hp : IsPrimeNat p) (a b : Int)
    (hirr : ∀ t : Int, ¬ ((p : Int) ∣ t * t - a * t + b)) :
    mat2Det p (ssInertiaMat p a b) = b % (p : Int) ∧
    ∀ x y : Int,
      mat2Act p (ssInertiaMat p a b) (x, y) = (x % (p : Int), y % (p : Int)) ↔
      ((p : Int) ∣ x ∧ (p : Int) ∣ y) := by
  have hdet : mat2Det p (ssInertiaMat p a b) = b % (p : Int) := by
    rw [ssInertiaMat, mat2Det_mod]
    simp [mat2Det]
  refine ⟨hdet, fun x y => ?_⟩
  simp only [ssInertiaMat, mat2Act, mat2Mod, Int.zero_emod, Int.zero_mul, Int.zero_add,
    Prod.mk.injEq]
  have h1 : ((-b) % (p : Int) * y) % (p : Int) = (-b * y) % (p : Int) := by
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
  have h2 : ((1 : Int) % (p : Int) * x + a % (p : Int) * y) % (p : Int) =
      (x + a * y) % (p : Int) := by
    rw [Int.add_emod, Int.mul_emod ((1 : Int) % (p : Int)), Int.emod_emod, ← Int.mul_emod,
        Int.one_mul, Int.mul_emod (a % (p : Int)), Int.emod_emod, ← Int.mul_emod, ← Int.add_emod]
  rw [h1, h2, int_emod_eq_iff, int_emod_eq_iff]
  constructor
  · rintro ⟨hd1, hd2⟩
    have hdiff : (p : Int) ∣ ((x + a * y - y) + (-b * y - x)) := Int.dvd_add hd2 hd1
    have hsimp : (x + a * y - y) + (-b * y - x) = (a - 1 - b) * y := by
      rw [Int.sub_mul, Int.sub_mul, Int.one_mul, Int.neg_mul]
      omega
    rw [hsimp] at hdiff
    rcases prime_dvd_mul_int hp hdiff with hab | hy
    · exfalso
      have h1_neg : (p : Int) ∣ -(a - 1 - b) := Int.dvd_neg.mpr hab
      have heq : -(a - 1 - b) = 1 * 1 - a * 1 + b := by omega
      rw [heq] at h1_neg
      exact hirr 1 h1_neg
    · have hby : (p : Int) ∣ -b * y := Int.dvd_mul_of_dvd_right hy
      have hnegx : (p : Int) ∣ ((-b * y) - (-b * y - x)) := Int.dvd_sub hby hd1
      have hx : (-b * y) - (-b * y - x) = x := by omega
      rw [hx] at hnegx
      exact ⟨hnegx, hy⟩
  · rintro ⟨hx, hy⟩
    constructor
    · exact Int.dvd_sub (Int.dvd_mul_of_dvd_right hy) hx
    · exact Int.dvd_sub (Int.dvd_add hx (Int.dvd_mul_of_dvd_right hy)) hy

private theorem irr_mod_3 : ∀ t : Int, ¬ ((3 : Int) ∣ t * t - 0 * t + 1) := by
  intro t hd
  have hmod : (t * t + 1) % 3 = 0 := by
    have : t * t - 0 * t + 1 = t * t + 1 := by omega
    rw [this] at hd
    exact Int.emod_eq_zero_of_dvd hd
  have hr : ((t % 3) * (t % 3) + 1) % 3 = 0 := by
    rw [Int.add_emod, Int.mul_emod] at hmod
    rwa [Int.add_emod]
  have hlt : 0 ≤ t % 3 ∧ t % 3 < 3 := ⟨Int.emod_nonneg t (by omega), Int.emod_lt_of_pos t (by omega)⟩
  generalize t % 3 = r at hr hlt
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hcases with rfl | rfl | rfl <;> omega

private theorem irr_mod_5 : ∀ t : Int, ¬ ((5 : Int) ∣ t * t - 0 * t + 2) := by
  intro t hd
  have hmod : (t * t + 2) % 5 = 0 := by
    have : t * t - 0 * t + 2 = t * t + 2 := by omega
    rw [this] at hd
    exact Int.emod_eq_zero_of_dvd hd
  have hr : ((t % 5) * (t % 5) + 2) % 5 = 0 := by
    rw [Int.add_emod, Int.mul_emod] at hmod
    rwa [Int.add_emod]
  have hlt : 0 ≤ t % 5 ∧ t % 5 < 5 := ⟨Int.emod_nonneg t (by omega), Int.emod_lt_of_pos t (by omega)⟩
  generalize t % 5 = r at hr hlt
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl <;> omega

private theorem irr_mod_7 : ∀ t : Int, ¬ ((7 : Int) ∣ t * t - 0 * t + 1) := by
  intro t hd
  have hmod : (t * t + 1) % 7 = 0 := by
    have : t * t - 0 * t + 1 = t * t + 1 := by omega
    rw [this] at hd
    exact Int.emod_eq_zero_of_dvd hd
  have hr : ((t % 7) * (t % 7) + 1) % 7 = 0 := by
    rw [Int.add_emod, Int.mul_emod] at hmod
    rwa [Int.add_emod]
  have hlt : 0 ≤ t % 7 ∧ t % 7 < 7 := ⟨Int.emod_nonneg t (by omega), Int.emod_lt_of_pos t (by omega)⟩
  generalize t % 7 = r at hr hlt
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-! ### Part 4: Frobenius characteristic polynomial slope dichotomy -/

private theorem frob_poly_dichotomy (p : Nat) (hp : IsPrimeNat p) (a : Int) :
    (∀ x : Int, frobPoly p a x % (p : Int) = (x * (x - a)) % (p : Int)) ∧
    (¬ ((p : Int) ∣ a) →
      (p : Int) ∣ frobPoly p a 0 ∧ (p : Int) ∣ frobPoly p a a ∧
      a % (p : Int) ≠ (0 : Int) % (p : Int) ∧
      ∀ x : Int, (p : Int) ∣ frobPoly p a x →
        (p : Int) ∣ x ∨ (p : Int) ∣ (x - a)) ∧
    ((p : Int) ∣ a →
      ∀ x : Int, (p : Int) ∣ frobPoly p a x ↔ (p : Int) ∣ x) := by
  have hmod : ∀ x : Int, frobPoly p a x % (p : Int) = (x * (x - a)) % (p : Int) := by
    intro x
    have heq : frobPoly p a x = x * (x - a) + (p : Int) * 1 := by
      simp only [frobPoly]
      rw [Int.mul_sub, Int.mul_comm x a, Int.mul_one]
    rw [heq, Int.add_mul_emod_self_left]
  have hdvd_iff : ∀ x : Int, (p : Int) ∣ frobPoly p a x ↔ (p : Int) ∣ x * (x - a) := by
    intro x
    have h0 : (p : Int) ∣ frobPoly p a x ↔ frobPoly p a x % (p : Int) = 0 :=
      ⟨Int.emod_eq_zero_of_dvd, Int.dvd_of_emod_eq_zero⟩
    have h1 : (p : Int) ∣ x * (x - a) ↔ (x * (x - a)) % (p : Int) = 0 :=
      ⟨Int.emod_eq_zero_of_dvd, Int.dvd_of_emod_eq_zero⟩
    rw [h0, h1, hmod x]
  refine ⟨hmod, ?_, ?_⟩
  · intro hnd
    refine ⟨(hdvd_iff 0).mpr ⟨0, by simp⟩, (hdvd_iff a).mpr ⟨0, by simp⟩, ?_, ?_⟩
    · intro h
      rw [Int.zero_emod] at h
      exact hnd (Int.dvd_of_emod_eq_zero h)
    · intro x hx
      exact prime_dvd_mul_int hp ((hdvd_iff x).mp hx)
  · intro ha x
    rw [hdvd_iff x]
    constructor
    · intro hx
      rcases prime_dvd_mul_int hp hx with h1 | h2
      · exact h1
      · have hsum := Int.dvd_add h2 ha
        have : x - a + a = x := by omega
        rwa [this] at hsum
    · intro hx
      exact Int.dvd_mul_of_dvd_left hx

/-! ### Part 5: Concrete good-reduction elliptic curve witnesses -/

private theorem ec_witnesses :
    (¬ ((3 : Int) ∣ weierstrassD (-1) 0) ∧ ecFrobTrace 3 (-1) 0 = 0) ∧
    (¬ ((5 : Int) ∣ weierstrassD (-1) 0) ∧ ecFrobTrace 5 (-1) 0 = -2) ∧
    (¬ ((7 : Int) ∣ weierstrassD (-1) 0) ∧ ecFrobTrace 7 (-1) 0 = 0) ∧
    (¬ ((5 : Int) ∣ weierstrassD 0 1) ∧ ecFrobTrace 5 0 1 = 0) ∧
    (¬ ((7 : Int) ∣ weierstrassD 0 1) ∧ ecFrobTrace 7 0 1 = -4) := by
  refine ⟨⟨?_, by decide⟩, ⟨?_, by decide⟩, ⟨?_, by decide⟩, ⟨?_, by decide⟩, ⟨?_, by decide⟩⟩
  · rintro ⟨k, hk⟩; simp only [weierstrassD] at hk; omega
  · rintro ⟨k, hk⟩; simp only [weierstrassD] at hk; omega
  · rintro ⟨k, hk⟩; simp only [weierstrassD] at hk; omega
  · rintro ⟨k, hk⟩; simp only [weierstrassD] at hk; omega
  · rintro ⟨k, hk⟩; simp only [weierstrassD] at hk; omega

end OMA.S_mo_291175

theorem OMA.solution : type_of% @OMA.S_mo_291175.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.S_mo_291175.cyclotomic_eisenstein
  · exact OMA.S_mo_291175.distinct_primes_unit
  · intro p n _ _ hpn
    exact OMA.S_mo_291175.weil_det_obstruction p n hpn
  · exact OMA.S_mo_291175.ord_inertia_spec
  · exact OMA.S_mo_291175.ss_inertia_spec
  · exact ⟨OMA.S_mo_291175.irr_mod_3, OMA.S_mo_291175.irr_mod_5, OMA.S_mo_291175.irr_mod_7⟩
  · exact OMA.S_mo_291175.frob_poly_dichotomy
  · exact OMA.S_mo_291175.ec_witnesses
