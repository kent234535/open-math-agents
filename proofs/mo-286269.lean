import OMAStatements.S_mo_286269

open OMA.S_mo_286269

/-!
# Complete Constructive Proof of `mo-286269`

All helper lemmas and definitions are `private` and reachable from `OMA.solution`.
Zero `Classical.choice`, zero `Quot.sound`.
-/

/-! ## Section 1: Basic Integer and Dyadic Cauchy Real Infrastructure -/

private theorem pow2_natCast (n : Nat) : ((2 ^ n : Nat) : Int) = (2 ^ n : Int) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ, Int.pow_succ, Int.natCast_mul, ih]
    rfl

private theorem pow2_pos_int (n : Nat) : (0 : Int) < (2 ^ n : Int) := by
  rw [← pow2_natCast]
  have h : 0 < 2 ^ n := Nat.two_pow_pos n
  omega

private theorem pow2_add_int (a b : Nat) :
    (2 ^ (a + b) : Int) = (2 ^ a : Int) * (2 ^ b : Int) :=
  Int.pow_add 2 a b

private theorem cauchy_scale (x : CReal) (m d : Nat) :
    (x.approx m * (2 ^ d : Int) - x.approx (m + d)).natAbs ≤ 2 ^ d + 1 := by
  have hc := x.cauchy m (m + d)
  have hpow : (2 ^ (m + d) : Int) = (2 ^ m : Int) * (2 ^ d : Int) := pow2_add_int m d
  have h1 : (x.approx m * (2 ^ (m + d) : Int) - x.approx (m + d) * (2 ^ m : Int)) =
      (x.approx m * (2 ^ d : Int) - x.approx (m + d)) * (2 ^ m : Int) := by
    rw [hpow]
    have hmul : x.approx m * ((2 ^ m : Int) * (2 ^ d : Int)) =
        (x.approx m * (2 ^ d : Int)) * (2 ^ m : Int) := by
      rw [Int.mul_comm (2 ^ m : Int) (2 ^ d : Int), Int.mul_assoc]
    rw [hmul, Int.sub_mul]
  have h2 : (2 ^ (m + d) + 2 ^ m : Nat) = (2 ^ d + 1) * 2 ^ m := by
    rw [Nat.pow_add, Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ m) (2 ^ d)]
  rw [h1, h2] at hc
  have h3 : ((x.approx m * (2 ^ d : Int) - x.approx (m + d)) * (2 ^ m : Int)).natAbs =
      (x.approx m * (2 ^ d : Int) - x.approx (m + d)).natAbs * (2 ^ m) := by
    rw [Int.natAbs_mul, ← pow2_natCast m, Int.natAbs_natCast]
  rw [h3] at hc
  exact Nat.le_of_mul_le_mul_right hc (Nat.two_pow_pos m)

private theorem creal_le_iff (x y : CReal) :
    CReal.Le x y ↔ ∀ n : Nat, x.approx n - y.approx n ≤ 2 := by
  constructor
  · intro hle n
    rcases Decidable.em (x.approx n - y.approx n ≤ 2) with h | h
    · exact h
    · exfalso
      apply hle
      exact ⟨n, by omega⟩
  · intro h hlt
    rcases hlt with ⟨n, hn⟩
    have := h n
    omega

private theorem creal_equiv_of_le_le {x y : CReal}
    (h1 : CReal.Le x y) (h2 : CReal.Le y x) : CReal.Equiv x y := by
  intro n
  have a := (creal_le_iff x y).mp h1 n
  have b := (creal_le_iff y x).mp h2 n
  omega

private theorem creal_not_lt_of_equiv {x y : CReal}
    (heq : CReal.Equiv x y) : ¬ CReal.Lt x y := by
  intro ⟨n, hn⟩
  have h := heq n
  omega

private theorem creal_equiv_symm {x y : CReal}
    (h : CReal.Equiv x y) : CReal.Equiv y x := by
  intro n
  have hn := h n
  omega

private theorem creal_lt_cotrans (x y z : CReal) (h : CReal.Lt x z) :
    CReal.Lt x y ∨ CReal.Lt y z := by
  rcases h with ⟨n, hn⟩
  have hx := cauchy_scale x n 3
  have hz := cauchy_scale z n 3
  have h23 : (2 ^ 3 : Int) = 8 := by decide
  have h23n : (2 ^ 3 : Nat) = 8 := by decide
  rw [h23, h23n] at hx hz
  have hdiff : z.approx (n + 3) - x.approx (n + 3) ≥ 6 := by omega
  rcases Decidable.em (y.approx (n + 3) - x.approx (n + 3) ≥ 3) with hxy | hxy
  · exact Or.inl ⟨n + 3, hxy⟩
  · exact Or.inr ⟨n + 3, by omega⟩

private theorem creal_zero_lt_one : CReal.Lt CReal.zero CReal.one :=
  ⟨2, by decide⟩

private theorem pow2_ge_linear (k : Nat) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => decide
  | succ j ih =>
    rw [Nat.pow_succ]
    omega

private theorem creal_lt_scale {x y : CReal} (h : CReal.Lt x y) :
    ∀ B : Nat, ∃ N : Nat, ∀ m : Nat, N ≤ m → y.approx m - x.approx m ≥ (B : Int) := by
  rcases h with ⟨n, hn⟩
  intro B
  refine ⟨n + B + 4, ?_⟩
  intro m hm
  have hd : m = n + (m - n) := by omega
  rw [hd]
  have hx := cauchy_scale x n (m - n)
  have hz := cauchy_scale y n (m - n)
  have hpow_ge : B + 4 ≤ 2 ^ (m - n) := by
    have := pow2_ge_linear (m - n)
    omega
  have hpow_pos : (0 : Int) < (2 ^ (m - n) : Int) := pow2_pos_int (m - n)
  have h3 : (y.approx n - x.approx n) * (2 ^ (m - n) : Int) ≥ 3 * (2 ^ (m - n) : Int) := by
    have : (y.approx n - x.approx n - 3) * (2 ^ (m - n) : Int) ≥ 0 :=
      Int.mul_nonneg (by omega) (Int.le_of_lt hpow_pos)
    rw [Int.sub_mul] at this
    omega
  rw [Int.sub_mul, ← pow2_natCast (m - n)] at h3
  rw [← pow2_natCast (m - n)] at hx hz
  omega

/-! ## Section 2: Constructive Cantor Diagonalization (Parts 1 & 2) -/

private def cantorStep (f : Nat → UnitInterval) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    if (f k).val.approx (4 * k + 4) < (16 * (cantorStep f k : Int) + 8) then
      16 * cantorStep f k + 13
    else
      16 * cantorStep f k + 2

private theorem cantorStep_lt_pow (f : Nat → UnitInterval) (k : Nat) :
    cantorStep f k < 2 ^ (4 * k) := by
  induction k with
  | zero =>
    change 0 < 2 ^ (4 * 0)
    decide
  | succ j ih =>
    dsimp only [cantorStep]
    have hp : 2 ^ (4 * (j + 1)) = 16 * 2 ^ (4 * j) := by
      have : 4 * (j + 1) = 4 * j + 4 := by omega
      rw [this, Nat.pow_add]
      have : 2 ^ 4 = 16 := by decide
      rw [this, Nat.mul_comm]
    rw [hp]
    split <;> omega

private theorem cantorStep_step_bounds (f : Nat → UnitInterval) (k : Nat) :
    16 * cantorStep f k ≤ cantorStep f (k + 1) ∧
    cantorStep f (k + 1) + 1 ≤ 16 * (cantorStep f k + 1) := by
  dsimp only [cantorStep]
  split <;> omega

private theorem cantorStep_nested (f : Nat → UnitInterval) (m d : Nat) :
    cantorStep f m * 2 ^ (4 * d) ≤ cantorStep f (m + d) ∧
    cantorStep f (m + d) < (cantorStep f m + 1) * 2 ^ (4 * d) := by
  induction d with
  | zero =>
    simp
  | succ j ih =>
    have hstep := cantorStep_step_bounds f (m + j)
    have hpow : 2 ^ (4 * (j + 1)) = 2 ^ (4 * j) * 16 := by
      have : 4 * (j + 1) = 4 * j + 4 := by omega
      rw [this, Nat.pow_add]
    have h1 : m + (j + 1) = (m + j) + 1 := by omega
    rw [h1, hpow]
    constructor
    · calc
        cantorStep f m * (2 ^ (4 * j) * 16)
            = 16 * (cantorStep f m * 2 ^ (4 * j)) := by
              rw [Nat.mul_comm (2 ^ (4 * j)) 16, ← Nat.mul_assoc,
                Nat.mul_comm (cantorStep f m) 16, Nat.mul_assoc]
        _ ≤ 16 * cantorStep f (m + j) := Nat.mul_le_mul_left 16 ih.1
        _ ≤ cantorStep f (m + j + 1) := hstep.1
    · have hlt : cantorStep f (m + j) + 1 ≤ (cantorStep f m + 1) * 2 ^ (4 * j) := ih.2
      have hmul : 16 * (cantorStep f (m + j) + 1) ≤
          (cantorStep f m + 1) * (2 ^ (4 * j) * 16) := by
        have hEq : (cantorStep f m + 1) * (2 ^ (4 * j) * 16) =
            16 * ((cantorStep f m + 1) * 2 ^ (4 * j)) := by
          rw [Nat.mul_comm (2 ^ (4 * j)) 16, ← Nat.mul_assoc,
            Nat.mul_comm (cantorStep f m + 1) 16, Nat.mul_assoc]
        rw [hEq]
        exact Nat.mul_le_mul_left 16 hlt
      omega

private def cantorApproxNat (f : Nat → UnitInterval) (n : Nat) : Nat :=
  cantorStep f (n / 4 + 1) / 2 ^ (4 - n % 4)

private theorem cantorApproxNat_le_pow (f : Nat → UnitInterval) (n : Nat) :
    cantorApproxNat f n ≤ 2 ^ n := by
  unfold cantorApproxNat
  have hlt := cantorStep_lt_pow f (n / 4 + 1)
  have hEq : 4 * (n / 4 + 1) = n + (4 - n % 4) := by omega
  rw [hEq, Nat.pow_add] at hlt
  exact Nat.le_of_lt (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt))

private theorem cantorApproxNat_cauchy_le (f : Nat → UnitInterval) (m k : Nat) (hmk : m ≤ k) :
    ((cantorApproxNat f m : Int) * (2 ^ k : Int) -
      (cantorApproxNat f k : Int) * (2 ^ m : Int)).natAbs ≤ 2 ^ k + 2 ^ m := by
  let jm := m / 4 + 1
  let jk := k / 4 + 1
  let d := jk - jm
  have hjk_eq : jk = jm + d := by omega
  have hnest := cantorStep_nested f jm d
  rw [← hjk_eq] at hnest
  let sm := 4 - m % 4
  let sk := 4 - k % 4
  have hdiv_m_lo : cantorApproxNat f m * 2 ^ sm ≤ cantorStep f jm := by
    change (cantorStep f jm / 2 ^ sm) * 2 ^ sm ≤ cantorStep f jm
    rw [Nat.mul_comm]
    exact Nat.mul_div_le _ _
  have hdiv_m_hi : cantorStep f jm < (cantorApproxNat f m + 1) * 2 ^ sm := by
    change cantorStep f jm < (cantorStep f jm / 2 ^ sm + 1) * 2 ^ sm
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.lt_div_mul_add (a := cantorStep f jm) (Nat.two_pow_pos sm)
  have hdiv_k_lo : cantorApproxNat f k * 2 ^ sk ≤ cantorStep f jk := by
    change (cantorStep f jk / 2 ^ sk) * 2 ^ sk ≤ cantorStep f jk
    rw [Nat.mul_comm]
    exact Nat.mul_div_le _ _
  have hdiv_k_hi : cantorStep f jk < (cantorApproxNat f k + 1) * 2 ^ sk := by
    change cantorStep f jk < (cantorStep f jk / 2 ^ sk + 1) * 2 ^ sk
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.lt_div_mul_add (a := cantorStep f jk) (Nat.two_pow_pos sk)
  have hpow_eq : 2 ^ sm * 2 ^ (4 * d) * 2 ^ m = 2 ^ k * 2 ^ sk := by
    rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
    have hexp : sm + 4 * d + m = k + sk := by omega
    rw [hexp]
  have h1 : cantorApproxNat f m * 2 ^ k * 2 ^ sk ≤ cantorStep f jk * 2 ^ m := by
    calc
      cantorApproxNat f m * 2 ^ k * 2 ^ sk
          = cantorApproxNat f m * (2 ^ k * 2 ^ sk) := Nat.mul_assoc _ _ _
      _ = cantorApproxNat f m * (2 ^ sm * 2 ^ (4 * d) * 2 ^ m) := by rw [← hpow_eq]
      _ = (cantorApproxNat f m * 2 ^ sm) * 2 ^ (4 * d) * 2 ^ m := by
            rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      _ ≤ cantorStep f jm * 2 ^ (4 * d) * 2 ^ m :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hdiv_m_lo)
      _ ≤ cantorStep f jk * 2 ^ m := Nat.mul_le_mul_right _ hnest.1
  have h2 : cantorStep f jk * 2 ^ m ≤ (cantorApproxNat f m + 1) * 2 ^ k * 2 ^ sk := by
    have hlt1 : cantorStep f jk ≤ (cantorStep f jm + 1) * 2 ^ (4 * d) := Nat.le_of_lt hnest.2
    calc
      cantorStep f jk * 2 ^ m
          ≤ (cantorStep f jm + 1) * 2 ^ (4 * d) * 2 ^ m := Nat.mul_le_mul_right _ hlt1
      _ ≤ ((cantorApproxNat f m + 1) * 2 ^ sm) * 2 ^ (4 * d) * 2 ^ m :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hdiv_m_hi)
      _ = (cantorApproxNat f m + 1) * (2 ^ sm * 2 ^ (4 * d) * 2 ^ m) := by
            rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.mul_assoc (2 ^ sm)]
      _ = (cantorApproxNat f m + 1) * (2 ^ k * 2 ^ sk) := by rw [hpow_eq]
      _ = (cantorApproxNat f m + 1) * 2 ^ k * 2 ^ sk := by rw [Nat.mul_assoc]
  have h3 : cantorApproxNat f k * 2 ^ m * 2 ^ sk ≤ cantorStep f jk * 2 ^ m := by
    have hEq : cantorApproxNat f k * 2 ^ m * 2 ^ sk = (cantorApproxNat f k * 2 ^ sk) * 2 ^ m := by
      rw [Nat.mul_assoc, Nat.mul_comm (2 ^ m) (2 ^ sk), ← Nat.mul_assoc]
    rw [hEq]
    exact Nat.mul_le_mul_right _ hdiv_k_lo
  have h4 : cantorStep f jk * 2 ^ m ≤ (cantorApproxNat f k + 1) * 2 ^ m * 2 ^ sk := by
    have hEq : (cantorApproxNat f k + 1) * 2 ^ m * 2 ^ sk =
        ((cantorApproxNat f k + 1) * 2 ^ sk) * 2 ^ m := by
      rw [Nat.mul_assoc, Nat.mul_comm (2 ^ m) (2 ^ sk), ← Nat.mul_assoc]
    rw [hEq]
    exact Nat.mul_le_mul_right _ (Nat.le_of_lt hdiv_k_hi)
  have hsk_pos : 0 < 2 ^ sk := Nat.two_pow_pos sk
  have hAm_le : cantorApproxNat f m * 2 ^ k ≤ cantorApproxNat f k * 2 ^ m + 2 ^ m := by
    have hle : cantorApproxNat f m * 2 ^ k * 2 ^ sk ≤
        (cantorApproxNat f k * 2 ^ m + 2 ^ m) * 2 ^ sk := by
      have : (cantorApproxNat f k + 1) * 2 ^ m * 2 ^ sk =
          (cantorApproxNat f k * 2 ^ m + 2 ^ m) * 2 ^ sk := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [← this]
      exact Nat.le_trans h1 h4
    exact Nat.le_of_mul_le_mul_right hle hsk_pos
  have hAk_le : cantorApproxNat f k * 2 ^ m ≤ cantorApproxNat f m * 2 ^ k + 2 ^ k := by
    have hle : cantorApproxNat f k * 2 ^ m * 2 ^ sk ≤
        (cantorApproxNat f m * 2 ^ k + 2 ^ k) * 2 ^ sk := by
      have : (cantorApproxNat f m + 1) * 2 ^ k * 2 ^ sk =
          (cantorApproxNat f m * 2 ^ k + 2 ^ k) * 2 ^ sk := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [← this]
      exact Nat.le_trans h3 h2
    exact Nat.le_of_mul_le_mul_right hle hsk_pos
  rw [← pow2_natCast k, ← pow2_natCast m, ← Int.natCast_mul, ← Int.natCast_mul]
  have hfin : ∀ A B c d : Nat, A ≤ B + d → B ≤ A + c → ((A : Int) - (B : Int)).natAbs ≤ c + d := by
    intro A B c d hA hB; omega
  exact hfin _ _ _ _ hAm_le hAk_le

private def cantorDiag (f : Nat → UnitInterval) : UnitInterval where
  val := {
    approx := fun n => (cantorApproxNat f n : Int)
    cauchy := fun m k => by
      rcases Decidable.em (m ≤ k) with h | h
      · exact cantorApproxNat_cauchy_le f m k h
      · have hk : k ≤ m := by omega
        have hsym := cantorApproxNat_cauchy_le f k m hk
        have hneg : ((cantorApproxNat f m : Int) * (2 ^ k : Int) -
            (cantorApproxNat f k : Int) * (2 ^ m : Int)).natAbs =
            ((cantorApproxNat f k : Int) * (2 ^ m : Int) -
            (cantorApproxNat f m : Int) * (2 ^ k : Int)).natAbs := by
          omega
        rw [hneg, Nat.add_comm]
        exact hsym
  }
  lo := by
    rw [creal_le_iff]
    intro n
    change (0 : Int) - (cantorApproxNat f n : Int) ≤ 2
    omega
  hi := by
    rw [creal_le_iff]
    intro n
    have hle := cantorApproxNat_le_pow f n
    change (cantorApproxNat f n : Int) - (2 ^ n : Int) ≤ 2
    rw [← pow2_natCast n]
    omega

private theorem cantorApproxNat_at_4k4 (f : Nat → UnitInterval) (k : Nat) :
    cantorApproxNat f (4 * k + 4) = cantorStep f (k + 1) := by
  unfold cantorApproxNat
  have h1 : (4 * k + 4) / 4 + 1 = (k + 1) + 1 := by omega
  have h2 : 4 - (4 * k + 4) % 4 = 4 := by omega
  rw [h1, h2]
  have h16 : 2 ^ 4 = 16 := by decide
  rw [h16]
  have hstep := cantorStep_step_bounds f (k + 1)
  omega

private theorem no_surj_unitInterval (f : Nat → UnitInterval) :
    ¬ IsSurjectiveOnUnitInterval f := by
  intro hsurj
  rcases hsurj (cantorDiag f) with ⟨k, hk⟩
  have h4 := hk (4 * k + 4)
  have hz : (cantorDiag f).val.approx (4 * k + 4) = (cantorStep f (k + 1) : Int) := by
    change (cantorApproxNat f (4 * k + 4) : Int) = (cantorStep f (k + 1) : Int)
    rw [cantorApproxNat_at_4k4]
  rw [hz] at h4
  dsimp only [cantorStep] at h4
  rcases Decidable.em ((f k).val.approx (4 * k + 4) < 16 * (cantorStep f k : Int) + 8) with hlt | hlt
  · simp only [hlt, ↓reduceIte] at h4
    omega
  · simp only [hlt, ↓reduceIte] at h4
    omega

private theorem no_surj_hilbertCube (f : Nat → (Nat → UnitInterval)) :
    ¬ IsSurjectiveOnHilbertCube f := by
  intro hsurj
  apply no_surj_unitInterval (fun k => f k 0)
  intro y
  rcases hsurj (fun _ => y) with ⟨k, hk⟩
  exact ⟨k, hk 0⟩

/-! ## Section 3: Clamped Shift Endomorphism, Rigidity, Continuous Obstruction & LLPO -/

private theorem int_ediv4_bounds (s : Int) :
    -2 ≤ 4 * Int.ediv (s + 2) 4 - s ∧ 4 * Int.ediv (s + 2) 4 - s ≤ 2 := by
  have h1 : 4 * Int.ediv (s + 2) 4 + Int.emod (s + 2) 4 = s + 2 :=
    Int.mul_ediv_add_emod (s + 2) 4
  have h2 : 0 ≤ Int.emod (s + 2) 4 := Int.emod_nonneg (s + 2) (by decide)
  have h3 : Int.emod (s + 2) 4 < 4 := Int.emod_lt_of_pos (s + 2) (by decide)
  omega

private def crealAdd (x y : CReal) : CReal where
  approx n := Int.ediv (x.approx (n + 2) + y.approx (n + 2) + 2) 4
  cauchy m k := by
    have hx := x.cauchy (m + 2) (k + 2)
    have hy := y.cauchy (m + 2) (k + 2)
    have hpm : (2 ^ (m + 2) : Int) = 4 * (2 ^ m : Int) := by
      rw [Int.pow_add, Int.mul_comm]; rfl
    have hpk : (2 ^ (k + 2) : Int) = 4 * (2 ^ k : Int) := by
      rw [Int.pow_add, Int.mul_comm]; rfl
    have hpmN : 2 ^ (m + 2) = 4 * 2 ^ m := by
      rw [Nat.pow_add, Nat.mul_comm]
    have hpkN : 2 ^ (k + 2) = 4 * 2 ^ k := by
      rw [Nat.pow_add, Nat.mul_comm]
    rw [hpm, hpk, hpmN, hpkN] at hx hy
    let xm := x.approx (m + 2)
    let xk := x.approx (k + 2)
    let ym := y.approx (m + 2)
    let yk := y.approx (k + 2)
    have hx' : (xm * (2 ^ k : Int) - xk * (2 ^ m : Int)).natAbs ≤ 2 ^ k + 2 ^ m := by
      have hEq : xm * (4 * (2 ^ k : Int)) - xk * (4 * (2 ^ m : Int)) =
          4 * (xm * (2 ^ k : Int) - xk * (2 ^ m : Int)) := by
        rw [Int.mul_sub, Int.mul_left_comm xm 4, Int.mul_left_comm xk 4]
      have hx1 : (4 * (xm * (2 ^ k : Int) - xk * (2 ^ m : Int))).natAbs ≤ 4 * 2 ^ k + 4 * 2 ^ m := by
        rw [← hEq]; exact hx
      rw [Int.natAbs_mul] at hx1
      have h4 : (4 : Int).natAbs = 4 := by decide
      rw [h4] at hx1
      omega
    have hy' : (ym * (2 ^ k : Int) - yk * (2 ^ m : Int)).natAbs ≤ 2 ^ k + 2 ^ m := by
      have hEq : ym * (4 * (2 ^ k : Int)) - yk * (4 * (2 ^ m : Int)) =
          4 * (ym * (2 ^ k : Int) - yk * (2 ^ m : Int)) := by
        rw [Int.mul_sub, Int.mul_left_comm ym 4, Int.mul_left_comm yk 4]
      have hy1 : (4 * (ym * (2 ^ k : Int) - yk * (2 ^ m : Int))).natAbs ≤ 4 * 2 ^ k + 4 * 2 ^ m := by
        rw [← hEq]; exact hy
      rw [Int.natAbs_mul] at hy1
      have h4 : (4 : Int).natAbs = 4 := by decide
      rw [h4] at hy1
      omega
    have hrm := int_ediv4_bounds (xm + ym)
    have hrk := int_ediv4_bounds (xk + yk)
    let qm := Int.ediv (xm + ym + 2) 4
    let qk := Int.ediv (xk + yk + 2) 4
    have hpk_pos : (0 : Int) < (2 ^ k : Int) := pow2_pos_int k
    have hpm_pos : (0 : Int) < (2 ^ m : Int) := pow2_pos_int m
    have hdecomp : 4 * (qm * (2 ^ k : Int) - qk * (2 ^ m : Int)) =
        (4 * qm - (xm + ym)) * (2 ^ k : Int) - (4 * qk - (xk + yk)) * (2 ^ m : Int) +
        ((xm * (2 ^ k : Int) - xk * (2 ^ m : Int)) +
         (ym * (2 ^ k : Int) - yk * (2 ^ m : Int))) := by
      rw [Int.mul_sub, Int.sub_mul, Int.sub_mul, Int.add_mul, Int.add_mul,
        ← Int.mul_assoc, ← Int.mul_assoc]
      omega
    have hb1 : -2 * (2 ^ k : Int) ≤ (4 * qm - (xm + ym)) * (2 ^ k : Int) ∧
        (4 * qm - (xm + ym)) * (2 ^ k : Int) ≤ 2 * (2 ^ k : Int) :=
      ⟨Int.mul_le_mul_of_nonneg_right hrm.1 (Int.le_of_lt hpk_pos),
       Int.mul_le_mul_of_nonneg_right hrm.2 (Int.le_of_lt hpk_pos)⟩
    have hb2 : -2 * (2 ^ m : Int) ≤ (4 * qk - (xk + yk)) * (2 ^ m : Int) ∧
        (4 * qk - (xk + yk)) * (2 ^ m : Int) ≤ 2 * (2 ^ m : Int) :=
      ⟨Int.mul_le_mul_of_nonneg_right hrk.1 (Int.le_of_lt hpm_pos),
       Int.mul_le_mul_of_nonneg_right hrk.2 (Int.le_of_lt hpm_pos)⟩
    change (qm * (2 ^ k : Int) - qk * (2 ^ m : Int)).natAbs ≤ 2 ^ k + 2 ^ m
    rw [← pow2_natCast k] at hb1 hdecomp hx' hy' ⊢
    rw [← pow2_natCast m] at hb2 hdecomp hx' hy' ⊢
    omega

private theorem clamp_lipschitz (B a b : Int) :
    (max 0 (min B a) - max 0 (min B b)).natAbs ≤ (a - b).natAbs := by
  omega

private theorem clamp_mul_pos (B a c : Int) (hc : 0 < c) :
    max 0 (min B a) * c = max 0 (min (B * c) (a * c)) := by
  rcases Decidable.em (a ≤ B) with h1 | h1
  · have h1c : a * c ≤ B * c := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hc)
    rw [Int.min_eq_right h1, Int.min_eq_right h1c]
    rcases Decidable.em (0 ≤ a) with h2 | h2
    · have h2c : 0 ≤ a * c := Int.mul_nonneg h2 (Int.le_of_lt hc)
      rw [Int.max_eq_right h2, Int.max_eq_right h2c]
    · have h2c : a * c ≤ 0 := by
        have := Int.mul_le_mul_of_nonneg_right (show a ≤ 0 by omega) (Int.le_of_lt hc)
        simpa using this
      rw [Int.max_eq_left (by omega), Int.max_eq_left h2c, Int.zero_mul]
  · have h1c : B * c ≤ a * c := Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hc)
    rw [Int.min_eq_left (by omega), Int.min_eq_left h1c]
    rcases Decidable.em (0 ≤ B) with h2 | h2
    · have h2c : 0 ≤ B * c := Int.mul_nonneg h2 (Int.le_of_lt hc)
      rw [Int.max_eq_right h2, Int.max_eq_right h2c]
    · have h2c : B * c ≤ 0 := by
        have := Int.mul_le_mul_of_nonneg_right (show B ≤ 0 by omega) (Int.le_of_lt hc)
        simpa using this
      rw [Int.max_eq_left (by omega), Int.max_eq_left h2c, Int.zero_mul]

private def crealClamp01 (x : CReal) : UnitInterval where
  val := {
    approx := fun n => max 0 (min (2 ^ n : Int) (x.approx n))
    cauchy := fun m k => by
      have h1 := clamp_mul_pos (2 ^ m : Int) (x.approx m) (2 ^ k : Int) (pow2_pos_int k)
      have h2 := clamp_mul_pos (2 ^ k : Int) (x.approx k) (2 ^ m : Int) (pow2_pos_int m)
      rw [h1, h2]
      have hB : (2 ^ k : Int) * (2 ^ m : Int) = (2 ^ m : Int) * (2 ^ k : Int) :=
        Int.mul_comm _ _
      rw [hB]
      exact Nat.le_trans (clamp_lipschitz ((2 ^ m : Int) * (2 ^ k : Int)) _ _) (x.cauchy m k)
  }
  lo := by
    rw [creal_le_iff]
    intro n
    change (0 : Int) - max 0 (min (2 ^ n : Int) (x.approx n)) ≤ 2
    omega
  hi := by
    rw [creal_le_iff]
    intro n
    have hp : (0 : Int) ≤ (2 ^ n : Int) := Int.le_of_lt (pow2_pos_int n)
    change max 0 (min (2 ^ n : Int) (x.approx n)) - (2 ^ n : Int) ≤ 2
    omega

private theorem crealClamp01_add_close {d : Nat} {x y t : CReal}
    (hxy : CReal.Close (d + 3) x y) :
    CReal.Close d (crealClamp01 (crealAdd x t)).val (crealClamp01 (crealAdd y t)).val := by
  intro k
  have hlip := clamp_lipschitz (2 ^ (k + d) : Int)
    ((crealAdd x t).approx (k + d)) ((crealAdd y t).approx (k + d))
  refine Nat.le_trans hlip ?_
  change (Int.ediv (x.approx (k + d + 2) + t.approx (k + d + 2) + 2) 4 -
    Int.ediv (y.approx (k + d + 2) + t.approx (k + d + 2) + 2) 4).natAbs ≤ 2 ^ k + 2
  have hclose := hxy k
  have hidx : k + (d + 3) = (k + d + 2) + 1 := by omega
  rw [hidx] at hclose
  have hscx := cauchy_scale x (k + d + 2) 1
  have hscy := cauchy_scale y (k + d + 2) 1
  have h21 : (2 ^ 1 : Int) = 2 := by decide
  have h21n : (2 ^ 1 : Nat) = 2 := by decide
  rw [h21, h21n] at hscx hscy
  have hr1 := int_ediv4_bounds (x.approx (k + d + 2) + t.approx (k + d + 2))
  have hr2 := int_ediv4_bounds (y.approx (k + d + 2) + t.approx (k + d + 2))
  have hpk : 1 ≤ 2 ^ k := Nat.two_pow_pos k
  omega

private theorem crealClamp01_add_respects {x y t : CReal}
    (hxy : CReal.Equiv x y) :
    CReal.Equiv (crealClamp01 (crealAdd x t)).val (crealClamp01 (crealAdd y t)).val := by
  intro n
  have hlip := clamp_lipschitz (2 ^ n : Int)
    ((crealAdd x t).approx n) ((crealAdd y t).approx n)
  refine Nat.le_trans hlip ?_
  change (Int.ediv (x.approx (n + 2) + t.approx (n + 2) + 2) 4 -
    Int.ediv (y.approx (n + 2) + t.approx (n + 2) + 2) 4).natAbs ≤ 2
  have heq := hxy (n + 2)
  have hr1 := int_ediv4_bounds (x.approx (n + 2) + t.approx (n + 2))
  have hr2 := int_ediv4_bounds (y.approx (n + 2) + t.approx (n + 2))
  omega

private def clampShiftEnd (n : Nat) (hn : 0 < n) (t : CReal) : ContEnd n where
  toFun := fun x i =>
    if i.val = 0 then crealClamp01 (crealAdd (x ⟨0, hn⟩).val t) else x i
  respects := fun x y hxy i => by
    rcases Decidable.em (i.val = 0) with h0 | h0
    · simp only [h0, ↓reduceIte]
      exact crealClamp01_add_respects (hxy ⟨0, hn⟩)
    · simp only [h0, ↓reduceIte]
      exact hxy i
  ucont := fun ε => by
    refine ⟨ε + 3, fun x y hxy i => ?_⟩
    rcases Decidable.em (i.val = 0) with h0 | h0
    · simp only [h0, ↓reduceIte]
      exact crealClamp01_add_close (hxy ⟨0, hn⟩)
    · simp only [h0, ↓reduceIte]
      intro k
      have hk := hxy i k
      have hscale_x := cauchy_scale (x i).val (k + ε) 3
      have hscale_y := cauchy_scale (y i).val (k + ε) 3
      have hidx : k + (ε + 3) = k + ε + 3 := by omega
      rw [hidx] at hk
      have h23 : (2 ^ 3 : Int) = 8 := by decide
      have h23n : (2 ^ 3 : Nat) = 8 := by decide
      rw [h23, h23n] at hscale_x hscale_y
      have hpk : 1 ≤ 2 ^ k := Nat.two_pow_pos k
      omega

private theorem clampShift_fix_pos {n : Nat} (hn : 0 < n) {t : CReal}
    (ht : CReal.Lt CReal.zero t) {x : Cube n}
    (hfix : Cube.Equiv ((clampShiftEnd n hn t).toFun x) x) :
    CReal.Equiv (x ⟨0, hn⟩).val CReal.one := by
  let x0 := (x ⟨0, hn⟩).val
  have hle1 : CReal.Le x0 CReal.one := (x ⟨0, hn⟩).hi
  have hge0 : CReal.Le CReal.zero x0 := (x ⟨0, hn⟩).lo
  apply creal_equiv_of_le_le hle1
  intro hlt1
  rcases creal_lt_scale ht 40 with ⟨Nt, hNt⟩
  rcases creal_lt_scale hlt1 4 with ⟨Nx, hNx⟩
  let N := max Nt Nx
  have htN : t.approx (N + 2) ≥ 40 := by
    have := hNt (N + 2) (by omega)
    change t.approx (N + 2) - 0 ≥ (40 : Int) at this
    omega
  have hxN : (2 ^ N : Int) - x0.approx N ≥ 4 := hNx N (by omega)
  have hfixN := hfix ⟨0, hn⟩ N
  change (max 0 (min (2 ^ N : Int) (Int.ediv (x0.approx (N + 2) + t.approx (N + 2) + 2) 4)) -
    x0.approx N).natAbs ≤ 2 at hfixN
  have hsc := cauchy_scale x0 N 2
  have h22 : (2 ^ 2 : Int) = 4 := by decide
  have h22n : (2 ^ 2 : Nat) = 4 := by decide
  rw [h22, h22n] at hsc
  have hr := int_ediv4_bounds (x0.approx (N + 2) + t.approx (N + 2))
  have hx0_lo : -2 ≤ x0.approx N := by
    have := (creal_le_iff CReal.zero x0).mp hge0 N
    change (0 : Int) - x0.approx N ≤ 2 at this
    omega
  omega

private theorem clampShift_fix_neg {n : Nat} (hn : 0 < n) {t : CReal}
    (ht : CReal.Lt t CReal.zero) {x : Cube n}
    (hfix : Cube.Equiv ((clampShiftEnd n hn t).toFun x) x) :
    CReal.Equiv (x ⟨0, hn⟩).val CReal.zero := by
  let x0 := (x ⟨0, hn⟩).val
  have hle1 : CReal.Le x0 CReal.one := (x ⟨0, hn⟩).hi
  have hge0 : CReal.Le CReal.zero x0 := (x ⟨0, hn⟩).lo
  apply creal_equiv_of_le_le _ hge0
  intro hgt0
  rcases creal_lt_scale ht 40 with ⟨Nt, hNt⟩
  rcases creal_lt_scale hgt0 4 with ⟨Nx, hNx⟩
  let N := max Nt Nx
  have htN : t.approx (N + 2) ≤ -40 := by
    have := hNt (N + 2) (by omega)
    change (0 : Int) - t.approx (N + 2) ≥ (40 : Int) at this
    omega
  have hxN : x0.approx N ≥ 4 := by
    have := hNx N (by omega)
    change x0.approx N - 0 ≥ (4 : Int) at this
    omega
  have hfixN := hfix ⟨0, hn⟩ N
  change (max 0 (min (2 ^ N : Int) (Int.ediv (x0.approx (N + 2) + t.approx (N + 2) + 2) 4)) -
    x0.approx N).natAbs ≤ 2 at hfixN
  have hsc := cauchy_scale x0 N 2
  have h22 : (2 ^ 2 : Int) = 4 := by decide
  have h22n : (2 ^ 2 : Nat) = 4 := by decide
  rw [h22, h22n] at hsc
  have hr := int_ediv4_bounds (x0.approx (N + 2) + t.approx (N + 2))
  have hx0_hi : x0.approx N ≤ (2 ^ N : Int) + 2 := by
    have := (creal_le_iff x0 CReal.one).mp hle1 N
    change x0.approx N - (2 ^ N : Int) ≤ 2 at this
    omega
  omega

private theorem fix_implies_llpo (n : Nat) (hn : 0 < n)
    (hfix : ∃ fix : ContEnd n → Cube n, ∀ h : ContEnd n, Cube.Equiv (h.toFun (fix h)) (fix h)) :
    CauchyLLPO := by
  rcases hfix with ⟨fix, hIsFix⟩
  intro t _ _
  let h := clampShiftEnd n hn t
  let x := fix h
  have hx : Cube.Equiv (h.toFun x) x := hIsFix h
  cases creal_lt_cotrans CReal.zero (x ⟨0, hn⟩).val CReal.one creal_zero_lt_one with
  | inl hgt0 =>
    left
    intro htneg
    have h0 := clampShift_fix_neg hn htneg hx
    exact creal_not_lt_of_equiv (creal_equiv_symm h0) hgt0
  | inr hlt1 =>
    right
    intro htpos
    have h1 := clampShift_fix_pos hn htpos hx
    exact creal_not_lt_of_equiv h1 hlt1

private def dyadicPos (d : Nat) : CReal where
  approx n := if n ≥ d then (2 ^ (n - d) : Int) else 0
  cauchy m k := by
    rcases Decidable.em (m ≥ d) with hm | hm
    · rcases Decidable.em (k ≥ d) with hk | hk
      · simp only [hm, hk, ↓reduceIte]
        have h1 : (2 ^ (m - d) : Int) * (2 ^ k : Int) = (2 ^ (m - d + k) : Int) :=
          (Int.pow_add 2 (m - d) k).symm
        have h2 : (2 ^ (k - d) : Int) * (2 ^ m : Int) = (2 ^ (k - d + m) : Int) :=
          (Int.pow_add 2 (k - d) m).symm
        have h3 : m - d + k = k - d + m := by omega
        rw [h1, h2, h3, Int.sub_self]
        exact Nat.zero_le _
      · simp only [hm, hk, ↓reduceIte, Int.zero_mul, Int.sub_zero]
        have h1 : (2 ^ (m - d) : Int) * (2 ^ k : Int) = (2 ^ (m - d + k) : Int) :=
          (Int.pow_add 2 (m - d) k).symm
        rw [h1, ← pow2_natCast, Int.natAbs_natCast]
        have hle : m - d + k ≤ m := by omega
        have hp : 2 ^ (m - d + k) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hle
        exact Nat.le_trans hp (Nat.le_add_left _ _)
    · rcases Decidable.em (k ≥ d) with hk | hk
      · simp only [hm, hk, ↓reduceIte, Int.zero_mul, Int.zero_sub, Int.natAbs_neg]
        have h1 : (2 ^ (k - d) : Int) * (2 ^ m : Int) = (2 ^ (k - d + m) : Int) :=
          (Int.pow_add 2 (k - d) m).symm
        rw [h1, ← pow2_natCast, Int.natAbs_natCast]
        have hle : k - d + m ≤ k := by omega
        have hp : 2 ^ (k - d + m) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hle
        exact Nat.le_trans hp (Nat.le_add_right _ _)
      · simp only [hm, hk, ↓reduceIte, Int.zero_mul, Int.sub_self]
        exact Nat.zero_le _

private def dyadicNeg (d : Nat) : CReal where
  approx n := -(dyadicPos d).approx n
  cauchy m k := by
    have h := (dyadicPos d).cauchy m k
    have hneg : (-(dyadicPos d).approx m * (2 ^ k : Int) -
        -(dyadicPos d).approx k * (2 ^ m : Int)).natAbs =
        ((dyadicPos d).approx m * (2 ^ k : Int) -
        (dyadicPos d).approx k * (2 ^ m : Int)).natAbs := by
      rw [Int.neg_mul, Int.neg_mul]
      omega
    rw [hneg]
    exact h

private theorem dyadicPos_gt_zero (d : Nat) : CReal.Lt CReal.zero (dyadicPos d) := by
  refine ⟨d + 2, ?_⟩
  change (if d + 2 ≥ d then (2 ^ (d + 2 - d) : Int) else 0) - 0 ≥ 3
  have hge : d + 2 ≥ d := by omega
  have hsub : d + 2 - d = 2 := by omega
  simp only [hge, ↓reduceIte, hsub]
  decide

private theorem dyadicNeg_lt_zero (d : Nat) : CReal.Lt (dyadicNeg d) CReal.zero := by
  refine ⟨d + 2, ?_⟩
  change (0 : Int) - -(if d + 2 ≥ d then (2 ^ (d + 2 - d) : Int) else 0) ≥ 3
  have hge : d + 2 ≥ d := by omega
  have hsub : d + 2 - d = 2 := by omega
  simp only [hge, ↓reduceIte, hsub]
  decide

private theorem clampShift_supClose_zero (n : Nat) (hn : 0 < n) (d : Nat) (t : CReal)
    (ht : ∀ k : Nat, (t.approx (k + d + 2)).natAbs ≤ 2 ^ k) :
    ContEnd.SupClose d (clampShiftEnd n hn CReal.zero) (clampShiftEnd n hn t) := by
  intro x i k
  rcases Decidable.em (i.val = 0) with h0 | h0
  · simp only [clampShiftEnd, h0, ↓reduceIte]
    have hlip := clamp_lipschitz (2 ^ (k + d) : Int)
      ((crealAdd (x ⟨0, hn⟩).val CReal.zero).approx (k + d))
      ((crealAdd (x ⟨0, hn⟩).val t).approx (k + d))
    refine Nat.le_trans hlip ?_
    change (Int.ediv ((x ⟨0, hn⟩).val.approx (k + d + 2) + 0 + 2) 4 -
      Int.ediv ((x ⟨0, hn⟩).val.approx (k + d + 2) + t.approx (k + d + 2) + 2) 4).natAbs ≤ 2 ^ k + 2
    have hr1 := int_ediv4_bounds ((x ⟨0, hn⟩).val.approx (k + d + 2) + 0)
    have hr2 := int_ediv4_bounds ((x ⟨0, hn⟩).val.approx (k + d + 2) + t.approx (k + d + 2))
    have htk := ht k
    omega
  · simp only [clampShiftEnd, h0, ↓reduceIte]
    rw [Int.sub_self]
    exact Nat.zero_le _

private theorem no_continuous_fix (n : Nat) (hn : 0 < n) :
    ¬ Nonempty (ContinuousFixSelector n) := by
  intro ⟨S⟩
  rcases S.cont (clampShiftEnd n hn CReal.zero) 2 with ⟨δ, hδ⟩
  let tP := dyadicPos (δ + 2)
  let tN := dyadicNeg (δ + 2)
  have hcloseP : ContEnd.SupClose δ (clampShiftEnd n hn CReal.zero) (clampShiftEnd n hn tP) := by
    apply clampShift_supClose_zero n hn δ tP
    intro k
    change (if k + δ + 2 ≥ δ + 2 then (2 ^ (k + δ + 2 - (δ + 2)) : Int) else 0).natAbs ≤ 2 ^ k
    have hge : k + δ + 2 ≥ δ + 2 := by omega
    have hsub : k + δ + 2 - (δ + 2) = k := by omega
    simp only [hge, ↓reduceIte, hsub]
    rw [← pow2_natCast k, Int.natAbs_natCast]
    exact Nat.le_refl _
  have hcloseN : ContEnd.SupClose δ (clampShiftEnd n hn CReal.zero) (clampShiftEnd n hn tN) := by
    apply clampShift_supClose_zero n hn δ tN
    intro k
    change (-(if k + δ + 2 ≥ δ + 2 then (2 ^ (k + δ + 2 - (δ + 2)) : Int) else 0)).natAbs ≤ 2 ^ k
    have hge : k + δ + 2 ≥ δ + 2 := by omega
    have hsub : k + δ + 2 - (δ + 2) = k := by omega
    simp only [hge, ↓reduceIte, hsub, Int.natAbs_neg]
    rw [← pow2_natCast k, Int.natAbs_natCast]
    exact Nat.le_refl _
  have hP := hδ (clampShiftEnd n hn tP) hcloseP ⟨0, hn⟩ 4
  have hN := hδ (clampShiftEnd n hn tN) hcloseN ⟨0, hn⟩ 4
  have hfixP := clampShift_fix_pos hn (dyadicPos_gt_zero (δ + 2))
    (S.isFix (clampShiftEnd n hn tP)) 6
  have hfixN := clampShift_fix_neg hn (dyadicNeg_lt_zero (δ + 2))
    (S.isFix (clampShiftEnd n hn tN)) 6
  have h26 : (2 ^ 6 : Int) = 64 := by decide
  change (((S.fix (clampShiftEnd n hn CReal.zero)) ⟨0, hn⟩).val.approx 6 -
    ((S.fix (clampShiftEnd n hn tP)) ⟨0, hn⟩).val.approx 6).natAbs ≤ 18 at hP
  change (((S.fix (clampShiftEnd n hn CReal.zero)) ⟨0, hn⟩).val.approx 6 -
    ((S.fix (clampShiftEnd n hn tN)) ⟨0, hn⟩).val.approx 6).natAbs ≤ 18 at hN
  change (((S.fix (clampShiftEnd n hn tP)) ⟨0, hn⟩).val.approx 6 - (2 ^ 6 : Int)).natAbs ≤ 2 at hfixP
  change (((S.fix (clampShiftEnd n hn tN)) ⟨0, hn⟩).val.approx 6 - 0).natAbs ≤ 2 at hfixN
  rw [h26] at hfixP
  omega

/-! ## Section 4: Cantor Pairing, Gödel Coding, and `RecCode` Operational Semantics -/

private theorem tri_sum_step (w : Nat) :
    (w + 1) * (w + 2) / 2 = w * (w + 1) / 2 + (w + 1) := by
  have h1 : (w + 1) * (w + 2) = w * (w + 1) + 2 * (w + 1) := by
    have : (w + 1) * (w + 2) = (w + 1) * w + (w + 1) * 2 := Nat.mul_add (w + 1) w 2
    rw [this, Nat.mul_comm (w + 1) w, Nat.mul_comm (w + 1) 2]
  rw [h1, Nat.add_mul_div_left _ _ (by decide)]

private theorem triRootAux_spec (fuel acc n : Nat)
    (hlo : acc * (acc + 1) / 2 ≤ n)
    (hfuel : n < (acc + fuel + 1) * (acc + fuel + 2) / 2) :
    triRootAux fuel acc n * (triRootAux fuel acc n + 1) / 2 ≤ n ∧
    n < (triRootAux fuel acc n + 1) * (triRootAux fuel acc n + 2) / 2 := by
  induction fuel generalizing acc with
  | zero =>
    simpa [triRootAux] using And.intro hlo hfuel
  | succ f ih =>
    unfold triRootAux
    split
    · rename_i hle
      have hf' : n < (acc + 1 + f + 1) * (acc + 1 + f + 2) / 2 := by
        have hEq : acc + 1 + f = acc + (f + 1) := by omega
        rw [hEq]
        exact hfuel
      exact ih (acc + 1) hle hf'
    · rename_i hgt
      exact ⟨hlo, Nat.lt_of_not_ge hgt⟩

private theorem unpairNat_pairNat (a b : Nat) :
    unpairNat (pairNat a b) = (a, b) := by
  unfold unpairNat pairNat
  let n := (a + b) * (a + b + 1) / 2 + b
  have hfuel : n < (0 + n + 1) * (0 + n + 2) / 2 := by
    have h1 : (n + 1) * (n + 2) = 2 * n + (n * n + n + 2) := by
      have : (n + 1) * (n + 2) = n * n + 3 * n + 2 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        omega
      omega
    have h2 : 0 + n = n := Nat.zero_add n
    rw [h2, h1, Nat.mul_add_div (by decide)]
    omega
  have hspec := triRootAux_spec n 0 n (Nat.zero_le n) hfuel
  have hw_eq : triRootAux n 0 n = a + b := by
    have hlo1 : (a + b) * (a + b + 1) / 2 ≤ n := Nat.le_add_right _ _
    have hhi1 : n < (a + b + 1) * (a + b + 2) / 2 := by
      rw [tri_sum_step]
      omega
    have hmono : ∀ u v : Nat, u < v → (u + 1) * (u + 2) / 2 ≤ v * (v + 1) / 2 := by
      intro u v huv
      have h1 : (u + 1) * (u + 2) ≤ v * (v + 1) :=
        Nat.mul_le_mul huv (by omega)
      exact Nat.div_le_div_right h1
    rcases Decidable.em (triRootAux n 0 n < a + b) with hlt | hlt
    · have := hmono (triRootAux n 0 n) (a + b) hlt
      omega
    · rcases Decidable.em (a + b < triRootAux n 0 n) with hgt | hgt
      · have := hmono (a + b) (triRootAux n 0 n) hgt
        omega
      · omega
  change (triRootAux n 0 n - (n - triRootAux n 0 n * (triRootAux n 0 n + 1) / 2),
      n - triRootAux n 0 n * (triRootAux n 0 n + 1) / 2) = (a, b)
  rw [hw_eq]
  have hb : n - (a + b) * (a + b + 1) / 2 = b := Nat.add_sub_cancel_left _ _
  rw [hb]
  have ha : a + b - b = a := Nat.add_sub_cancel _ _
  rw [ha]

private theorem pairNat_gt_right (a b : Nat) (h : 0 < a) : b < pairNat a b := by
  unfold pairNat
  have h1 : 2 ≤ (a + b) * (a + b + 1) := by
    calc
      2 = 1 * 2 := by decide
      _ ≤ (a + b) * (a + b + 1) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : 1 ≤ (a + b) * (a + b + 1) / 2 := by
    have := Nat.div_le_div_right (c := 2) h1
    simpa using this
  omega

private theorem pairNat_ge_right (a b : Nat) : b ≤ pairNat a b := by
  unfold pairNat
  omega

private theorem pairNat_ge_left (a b : Nat) : a ≤ pairNat a b := by
  unfold pairNat
  rcases Decidable.em (a + b = 0) with h0 | h0
  · omega
  · have h1 : 2 * (a + b) ≤ (a + b) * (a + b + 1) := by
      rw [Nat.mul_comm 2 (a + b)]
      exact Nat.mul_le_mul_left (a + b) (by omega)
    have h2 : a + b ≤ (a + b) * (a + b + 1) / 2 := by
      have := Nat.div_le_div_right (c := 2) h1
      simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using this
    omega

/-- Gödel encoding `RecCode → ℕ`. -/
private def encodeCode : RecCode → Nat
  | .const k => pairNat 0 k
  | .id => pairNat 1 0
  | .fst => pairNat 2 0
  | .snd => pairNat 3 0
  | .pair f g => pairNat 4 (pairNat (encodeCode f) (encodeCode g))
  | .add => pairNat 5 0
  | .sub => pairNat 6 0
  | .mul => pairNat 7 0
  | .div2 => pairNat 8 0
  | .mod2 => pairNat 9 0
  | .pow2 => pairNat 10 0
  | .ifZero t e => pairNat 11 (pairNat (encodeCode t) (encodeCode e))
  | .comp g f => pairNat 12 (pairNat (encodeCode g) (encodeCode f))
  | .primRec b s => pairNat 13 (pairNat (encodeCode b) (encodeCode s))
  | .min p => pairNat 14 (encodeCode p)
  | .stepSim => pairNat 15 0

private theorem decodeCodeAux_encodeCode (c : RecCode) :
    ∀ fuel : Nat, encodeCode c < fuel → decodeCodeAux fuel (encodeCode c) = c := by
  induction c with
  | const k =>
    intro fuel hfuel
    cases fuel with
    | zero => omega
    | succ f => simp [decodeCodeAux, encodeCode, unpairNat_pairNat]
  | id =>
    intro fuel hfuel
    cases fuel with
    | zero => omega
    | succ f => simp [decodeCodeAux, encodeCode, unpairNat_pairNat]
  | fst =>
    intro fuel hfuel
    cases fuel with
    | zero => omega
    | succ f => simp [decodeCodeAux, encodeCode, unpairNat_pairNat]
  | snd =>
    intro fuel hfuel
    cases fuel with
    | zero => omega
    | succ f => simp [decodeCodeAux, encodeCode, unpairNat_pairNat]
  | pair f g ihf ihg =>
    intro fuel hfuel
    cases fuel with
    | zero => omega
    | succ fl =>
      simp only [encodeCode, decodeCodeAux, unpairNat_pairNat]
      have hgt : pairNat (encodeCode f) (encodeCode g) <
          pairNat 4 (pairNat (encodeCode f) (encodeCode g)) :=
        pairNat_gt_right 4 _ (by decide)
      have hfl : pairNat 4 (pairNat (encodeCode f) (encodeCode g)) < fl + 1 := hfuel
      have hf : encodeCode f < fl := by
        have := pairNat_ge_left (encodeCode f) (encodeCode g)
        omega
      have hg : encodeCode g < fl := by
        have := pairNat_ge_right (encodeCode f) (encodeCode g)
        omega
      rw [ihf fl hf, ihg fl hg]
  | add =>
    intro fuel hfuel
    cases fuel with
    | zero => omega
    | succ f => simp [decodeCodeAux, encodeCode, unpairNat_pairNat]
  | sub =>
    intro fuel hfuel
    cases fuel with
    | zero => omega
    | succ f => simp [decodeCodeAux, encodeCode, unpairNat_pairNat]
  | mul =>
    intro fuel hfuel
    cases fuel with
    | zero => omega
    | succ f => simp [decodeCodeAux, encodeCode, unpairNat_pairNat]
  | div2 =>
    intro fuel hfuel
    cases fuel with
    | zero => omega
    | succ f => simp [decodeCodeAux, encodeCode, unpairNat_pairNat]
  | mod2 =>
    intro fuel hfuel
    cases fuel with
    | zero => omega
    | succ f => simp [decodeCodeAux, encodeCode, unpairNat_pairNat]
  | pow2 =>
    intro fuel hfuel
    cases fuel with
    | zero => omega
    | succ f => simp [decodeCodeAux, encodeCode, unpairNat_pairNat]
  | ifZero t e iht ihe =>
    intro fuel hfuel
    cases fuel with
    | zero => omega
    | succ fl =>
      simp only [encodeCode, decodeCodeAux, unpairNat_pairNat]
      have hgt : pairNat (encodeCode t) (encodeCode e) <
          pairNat 11 (pairNat (encodeCode t) (encodeCode e)) :=
        pairNat_gt_right 11 _ (by decide)
      have hfl : pairNat 11 (pairNat (encodeCode t) (encodeCode e)) < fl + 1 := hfuel
      have ht : encodeCode t < fl := by
        have := pairNat_ge_left (encodeCode t) (encodeCode e)
        omega
      have he : encodeCode e < fl := by
        have := pairNat_ge_right (encodeCode t) (encodeCode e)
        omega
      rw [iht fl ht, ihe fl he]
  | comp g f ihg ihf =>
    intro fuel hfuel
    cases fuel with
    | zero => omega
    | succ fl =>
      simp only [encodeCode, decodeCodeAux, unpairNat_pairNat]
      have hgt : pairNat (encodeCode g) (encodeCode f) <
          pairNat 12 (pairNat (encodeCode g) (encodeCode f)) :=
        pairNat_gt_right 12 _ (by decide)
      have hfl : pairNat 12 (pairNat (encodeCode g) (encodeCode f)) < fl + 1 := hfuel
      have hg : encodeCode g < fl := by
        have := pairNat_ge_left (encodeCode g) (encodeCode f)
        omega
      have hf : encodeCode f < fl := by
        have := pairNat_ge_right (encodeCode g) (encodeCode f)
        omega
      rw [ihg fl hg, ihf fl hf]
  | primRec b s ihb ihs =>
    intro fuel hfuel
    cases fuel with
    | zero => omega
    | succ fl =>
      simp only [encodeCode, decodeCodeAux, unpairNat_pairNat]
      have hgt : pairNat (encodeCode b) (encodeCode s) <
          pairNat 13 (pairNat (encodeCode b) (encodeCode s)) :=
        pairNat_gt_right 13 _ (by decide)
      have hfl : pairNat 13 (pairNat (encodeCode b) (encodeCode s)) < fl + 1 := hfuel
      have hb : encodeCode b < fl := by
        have := pairNat_ge_left (encodeCode b) (encodeCode s)
        omega
      have hs : encodeCode s < fl := by
        have := pairNat_ge_right (encodeCode b) (encodeCode s)
        omega
      rw [ihb fl hb, ihs fl hs]
  | min p ihp =>
    intro fuel hfuel
    cases fuel with
    | zero => omega
    | succ fl =>
      simp only [encodeCode, decodeCodeAux, unpairNat_pairNat]
      have hgt : encodeCode p < pairNat 14 (encodeCode p) :=
        pairNat_gt_right 14 _ (by decide)
      have hfl : pairNat 14 (encodeCode p) < fl + 1 := hfuel
      rw [ihp fl (by omega)]
  | stepSim =>
    intro fuel hfuel
    cases fuel with
    | zero => omega
    | succ f => simp [decodeCodeAux, encodeCode, unpairNat_pairNat]

private theorem decodeCode_encodeCode (c : RecCode) :
    decodeCode (encodeCode c) = c :=
  decodeCodeAux_encodeCode c (encodeCode c + 1) (Nat.lt_succ_self _)

private theorem eval_and_evalMin_mono (fuel : Nat) :
    (∀ c x v fuel', eval c x fuel = some v → fuel ≤ fuel' → eval c x fuel' = some v) ∧
    (∀ p x k v fuel', evalMin p x k fuel = some v → fuel ≤ fuel' → evalMin p x k fuel' = some v) := by
  induction fuel with
  | zero =>
    constructor
    · intro c x v fuel' h; simp [eval] at h
    · intro p x k v fuel' h; simp [evalMin] at h
  | succ f ih =>
    rcases ih with ⟨ihEval, ihMin⟩
    constructor
    · intro c x v fuel' h hle
      cases fuel' with
      | zero => omega
      | succ f' =>
        have hff' : f ≤ f' := by omega
        cases c with
        | const k => simpa [eval] using h
        | id => simpa [eval] using h
        | fst => simpa [eval] using h
        | snd => simpa [eval] using h
        | add => simpa [eval] using h
        | sub => simpa [eval] using h
        | mul => simpa [eval] using h
        | div2 => simpa [eval] using h
        | mod2 => simpa [eval] using h
        | pow2 => simpa [eval] using h
        | pair c1 c2 =>
          simp only [eval] at h ⊢
          cases h1 : eval c1 x f with
          | none => simp [h1] at h
          | some a =>
            cases h2 : eval c2 x f with
            | none => simp [h1, h2] at h
            | some b =>
              simp only [h1, h2] at h
              rw [ihEval c1 x a f' h1 hff', ihEval c2 x b f' h2 hff']
              exact h
        | ifZero t e =>
          simp only [eval] at h ⊢
          rcases Decidable.em (((unpairNat x).1 == 0) = true) with hc | hc
          · simp only [hc, ↓reduceIte] at h ⊢
            exact ihEval t (unpairNat x).2 v f' h hff'
          · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
            exact ihEval e (unpairNat x).2 v f' h hff'
        | comp g h0 =>
          simp only [eval] at h ⊢
          cases hf : eval h0 x f with
          | none => simp [hf] at h
          | some y =>
            simp only [hf] at h
            rw [ihEval h0 x y f' hf hff']
            exact ihEval g y v f' h hff'
        | primRec b s =>
          simp only [eval] at h ⊢
          cases hn : (unpairNat x).2 with
          | zero =>
            simp only [hn] at h ⊢
            exact ihEval b (unpairNat x).1 v f' h hff'
          | succ m =>
            simp only [hn] at h ⊢
            cases hr : eval (.primRec b s) (pairNat (unpairNat x).1 m) f with
            | none => simp [hr] at h
            | some r =>
              simp only [hr] at h
              rw [ihEval (.primRec b s) (pairNat (unpairNat x).1 m) r f' hr hff']
              exact ihEval s (pairNat (unpairNat x).1 (pairNat m r)) v f' h hff'
        | min p =>
          simp only [eval] at h ⊢
          exact ihMin p x 0 v f' h hff'
        | stepSim =>
          simp only [eval] at h ⊢
          split at h
          · rename_i hlt
            have hlt' : (unpairNat (unpairNat x).2).2 < f' + 1 := by omega
            simp only [hlt', ↓reduceDIte]
            exact h
          · simp at h
    · intro p x k v fuel' h hle
      cases fuel' with
      | zero => omega
      | succ f' =>
        have hff' : f ≤ f' := by omega
        simp only [evalMin] at h ⊢
        cases hp : eval p (pairNat x k) f with
        | none => simp [hp] at h
        | some r =>
          simp only [hp] at h
          rw [ihEval p (pairNat x k) r f' hp hff']
          cases r with
          | zero => exact h
          | succ _ => exact ihMin p x (k + 1) v f' h hff'

private theorem eval_mono {c : RecCode} {x v f f' : Nat}
    (h : eval c x f = some v) (hle : f ≤ f') : eval c x f' = some v :=
  (eval_and_evalMin_mono f).1 c x v f' h hle

private theorem eval_det {c : RecCode} {x v1 v2 f1 f2 : Nat}
    (h1 : eval c x f1 = some v1) (h2 : eval c x f2 = some v2) : v1 = v2 := by
  have h1' := eval_mono h1 (Nat.le_max_left f1 f2)
  have h2' := eval_mono h2 (Nat.le_max_right f1 f2)
  rw [h1'] at h2'
  exact Option.some.inj h2'

private def Evaluates (c : RecCode) (x v : Nat) : Prop :=
  ∃ fuel : Nat, eval c x fuel = some v

private theorem evals_const (k x : Nat) : Evaluates (.const k) x k :=
  ⟨1, by simp [eval]⟩

private theorem evals_id (x : Nat) : Evaluates .id x x :=
  ⟨1, by simp [eval]⟩

private theorem evals_fst (x : Nat) : Evaluates .fst x (unpairNat x).1 :=
  ⟨1, by simp [eval]⟩

private theorem evals_snd (x : Nat) : Evaluates .snd x (unpairNat x).2 :=
  ⟨1, by simp [eval]⟩

private theorem evals_add (a b : Nat) : Evaluates .add (pairNat a b) (a + b) :=
  ⟨1, by simp [eval, unpairNat_pairNat]⟩

private theorem evals_sub (a b : Nat) : Evaluates .sub (pairNat a b) (a - b) :=
  ⟨1, by simp [eval, unpairNat_pairNat]⟩

private theorem evals_mul (a b : Nat) : Evaluates .mul (pairNat a b) (a * b) :=
  ⟨1, by simp [eval, unpairNat_pairNat]⟩

private theorem evals_div2 (x : Nat) : Evaluates .div2 x (x / 2) :=
  ⟨1, by simp [eval]⟩

private theorem evals_mod2 (x : Nat) : Evaluates .mod2 x (x % 2) :=
  ⟨1, by simp [eval]⟩

private theorem evals_pow2 (x : Nat) : Evaluates .pow2 x (2 ^ x) :=
  ⟨1, by simp [eval]⟩

private theorem evals_pair {f g : RecCode} {x a b : Nat}
    (hf : Evaluates f x a) (hg : Evaluates g x b) :
    Evaluates (.pair f g) x (pairNat a b) := by
  rcases hf with ⟨f1, h1⟩
  rcases hg with ⟨f2, h2⟩
  refine ⟨max f1 f2 + 1, ?_⟩
  simp only [eval]
  rw [eval_mono h1 (Nat.le_max_left f1 f2), eval_mono h2 (Nat.le_max_right f1 f2)]

private theorem evals_comp {g f : RecCode} {x y z : Nat}
    (hf : Evaluates f x y) (hg : Evaluates g y z) :
    Evaluates (.comp g f) x z := by
  rcases hf with ⟨f1, h1⟩
  rcases hg with ⟨f2, h2⟩
  refine ⟨max f1 f2 + 1, ?_⟩
  simp only [eval]
  rw [eval_mono h1 (Nat.le_max_left f1 f2)]
  exact eval_mono h2 (Nat.le_max_right f1 f2)

private theorem evals_ifZero_zero {t e : RecCode} {arg v : Nat}
    (ht : Evaluates t arg v) :
    Evaluates (.ifZero t e) (pairNat 0 arg) v := by
  rcases ht with ⟨f, hf⟩
  refine ⟨f + 1, ?_⟩
  simp [eval, unpairNat_pairNat, hf]

private theorem evals_ifZero_succ {t e : RecCode} {c arg v : Nat}
    (he : Evaluates e arg v) :
    Evaluates (.ifZero t e) (pairNat (c + 1) arg) v := by
  rcases he with ⟨f, hf⟩
  refine ⟨f + 1, ?_⟩
  simp [eval, unpairNat_pairNat, hf]

private theorem evals_stepSim (e arg k : Nat) :
    Evaluates .stepSim (pairNat e (pairNat arg k))
      (match eval (decodeCode e) arg k with | none => 0 | some v => v + 1) := by
  refine ⟨k + 1, ?_⟩
  simp only [eval, unpairNat_pairNat, Nat.lt_succ_self, ↓reduceDIte]
  cases eval (decodeCode e) arg k <;> rfl

private theorem evals_primRec {base step : RecCode} {arg : Nat} {fn : Nat → Nat}
    (hb : Evaluates base arg (fn 0))
    (hs : ∀ m : Nat, Evaluates step (pairNat arg (pairNat m (fn m))) (fn (m + 1))) :
    ∀ n : Nat, Evaluates (.primRec base step) (pairNat arg n) (fn n) := by
  intro n
  induction n with
  | zero =>
    rcases hb with ⟨f, hf⟩
    exact ⟨f + 1, by simp [eval, unpairNat_pairNat, hf]⟩
  | succ m ih =>
    rcases ih with ⟨f1, h1⟩
    rcases hs m with ⟨f2, h2⟩
    refine ⟨max f1 f2 + 1, ?_⟩
    simp only [eval, unpairNat_pairNat]
    rw [eval_mono h1 (Nat.le_max_left f1 f2)]
    exact eval_mono h2 (Nat.le_max_right f1 f2)

private theorem evalMin_from (p : RecCode) (x : Nat) :
    ∀ d k : Nat,
      (∀ j : Nat, k ≤ j → j < k + d → ∃ r, Evaluates p (pairNat x j) (r + 1)) →
      Evaluates p (pairNat x (k + d)) 0 →
      ∃ fuel : Nat, evalMin p x k fuel = some (k + d) := by
  intro d
  induction d with
  | zero =>
    intro k _ h0
    rcases h0 with ⟨f, hf⟩
    refine ⟨f + 1, ?_⟩
    simp only [evalMin, Nat.add_zero] at hf ⊢
    rw [hf]
  | succ d' ih =>
    intro k hlt h0
    rcases hlt k (Nat.le_refl k) (by omega) with ⟨r, f1, hf1⟩
    have hlt' : ∀ j : Nat, k + 1 ≤ j → j < (k + 1) + d' → ∃ r, Evaluates p (pairNat x j) (r + 1) := by
      intro j hj1 hj2
      exact hlt j (by omega) (by omega)
    have h0' : Evaluates p (pairNat x ((k + 1) + d')) 0 := by
      have hEq : (k + 1) + d' = k + (d' + 1) := by omega
      rw [hEq]
      exact h0
    rcases ih (k + 1) hlt' h0' with ⟨f2, hf2⟩
    refine ⟨max f1 f2 + 1, ?_⟩
    simp only [evalMin]
    rw [eval_mono hf1 (Nat.le_max_left f1 f2)]
    have hEq : (k + 1) + d' = k + (d' + 1) := by omega
    rw [← hEq]
    exact (eval_and_evalMin_mono f2).2 p x (k + 1) ((k + 1) + d') (max f1 f2) hf2
      (Nat.le_max_right f1 f2)

private theorem evals_min {p : RecCode} {x k : Nat}
    (hlt : ∀ j : Nat, j < k → ∃ r, Evaluates p (pairNat x j) (r + 1))
    (h0 : Evaluates p (pairNat x k) 0) :
    Evaluates (.min p) x k := by
  have h := evalMin_from p x k 0 (fun j _ hj => hlt j (by omega)) (by simpa using h0)
  rcases h with ⟨f, hf⟩
  refine ⟨f + 1, ?_⟩
  simp only [eval]
  simpa using hf

private def uEvalStepArg : RecCode :=
  .pair (.comp .fst .fst) (.pair (.comp .snd .fst) .snd)

private def uEvalPred : RecCode :=
  .comp (.ifZero (.const 1) (.const 0)) (.pair (.comp .stepSim uEvalStepArg) (.const 0))

private def uEval : RecCode :=
  .comp .sub
    (.pair
      (.comp (.comp .stepSim uEvalStepArg) (.pair .id (.min uEvalPred)))
      (.const 1))

private theorem find_least_fuel (c a : Nat) (h : ∃ f v, eval (decodeCode c) a f = some v) :
    ∃ k v, eval (decodeCode c) a k = some v ∧ ∀ j, j < k → eval (decodeCode c) a j = none := by
  rcases h with ⟨f, v, hf⟩
  have haux : ∀ n : Nat, (∃ v, eval (decodeCode c) a n = some v) →
      ∃ k v, eval (decodeCode c) a k = some v ∧ ∀ j, j < k → eval (decodeCode c) a j = none := by
    intro n
    induction n with
    | zero =>
      intro ⟨v0, hv0⟩
      exact ⟨0, v0, hv0, fun j hj => by omega⟩
    | succ m ih =>
      intro ⟨v0, hv0⟩
      cases hm : eval (decodeCode c) a m with
      | some vm => exact ih ⟨vm, hm⟩
      | none =>
        refine ⟨m + 1, v0, hv0, fun j hj => ?_⟩
        cases hj' : eval (decodeCode c) a j with
        | none => rfl
        | some vj =>
          have := eval_mono hj' (show j ≤ m by omega)
          rw [this] at hm
          cases hm
  exact haux f ⟨v, hf⟩

private theorem evals_uEval {c a v : Nat}
    (h : Evaluates (decodeCode c) a v) :
    Evaluates uEval (pairNat c a) v := by
  rcases h with ⟨f0, hf0⟩
  rcases find_least_fuel c a ⟨f0, v, hf0⟩ with ⟨k, v', hk, hnone⟩
  have hvv' : v' = v := eval_det hk hf0
  subst hvv'
  have hStep : ∀ j : Nat, Evaluates (.comp .stepSim uEvalStepArg) (pairNat (pairNat c a) j)
      (match eval (decodeCode c) a j with | none => 0 | some r => r + 1) := by
    intro j
    apply evals_comp
    · apply evals_pair
      · exact evals_comp (by simpa [unpairNat_pairNat] using evals_fst (pairNat (pairNat c a) j))
          (by simpa [unpairNat_pairNat] using evals_fst (pairNat c a))
      · apply evals_pair
        · exact evals_comp (by simpa [unpairNat_pairNat] using evals_fst (pairNat (pairNat c a) j))
            (by simpa [unpairNat_pairNat] using evals_snd (pairNat c a))
        · simpa [unpairNat_pairNat] using evals_snd (pairNat (pairNat c a) j)
    · exact evals_stepSim c a j
  have hPred_lt : ∀ j : Nat, j < k → ∃ r, Evaluates uEvalPred (pairNat (pairNat c a) j) (r + 1) := by
    intro j hj
    refine ⟨0, ?_⟩
    apply evals_comp
    · apply evals_pair
      · have hs := hStep j
        rw [hnone j hj] at hs
        exact hs
      · exact evals_const 0 _
    · exact evals_ifZero_zero (evals_const 1 0)
  have hPred_k : Evaluates uEvalPred (pairNat (pairNat c a) k) 0 := by
    apply evals_comp
    · apply evals_pair
      · have hs := hStep k
        rw [hk] at hs
        exact hs
      · exact evals_const 0 _
    · exact evals_ifZero_succ (evals_const 0 0)
  have hMin : Evaluates (.min uEvalPred) (pairNat c a) k := evals_min hPred_lt hPred_k
  apply evals_comp
  · apply evals_pair
    · apply evals_comp
      · exact evals_pair (evals_id _) hMin
      · have hs := hStep k
        rw [hk] at hs
        exact hs
    · exact evals_const 1 _
  · have := evals_sub (v' + 1) 1
    simpa using this

/-! ## Section 5: Rosser Cauchy Real, Uniform Realizer, and Effective Topos Obstruction (Part 4) -/

private def rosserScan (e : Nat) : Nat → Nat
  | 0 =>
    match eval (decodeCode e) e 0 with
    | some 0 => pairNat 1 0
    | some 1 => pairNat 2 0
    | _ => pairNat 0 0
  | m + 1 =>
    let prev := rosserScan e m
    if (unpairNat prev).1 = 0 then
      match eval (decodeCode e) e (m + 1) with
      | some 0 => pairNat 1 (m + 1)
      | some 1 => pairNat 2 (m + 1)
      | _ => pairNat 0 0
    else
      prev

private def rosserApprox (e m : Nat) : Int :=
  if (unpairNat (rosserScan e m)).1 = 1 then
    (2 ^ (m - (unpairNat (rosserScan e m)).2) : Int)
  else if (unpairNat (rosserScan e m)).1 = 2 then
    -(2 ^ (m - (unpairNat (rosserScan e m)).2) : Int)
  else
    0

private theorem rosserScan_spec (e m : Nat) :
    ((unpairNat (rosserScan e m)).1 = 0 ∧
      ∀ j ≤ m, eval (decodeCode e) e j ≠ some 0 ∧ eval (decodeCode e) e j ≠ some 1) ∨
    ((unpairNat (rosserScan e m)).1 = 1 ∧ (unpairNat (rosserScan e m)).2 ≤ m ∧
      eval (decodeCode e) e (unpairNat (rosserScan e m)).2 = some 0) ∨
    ((unpairNat (rosserScan e m)).1 = 2 ∧ (unpairNat (rosserScan e m)).2 ≤ m ∧
      eval (decodeCode e) e (unpairNat (rosserScan e m)).2 = some 1) := by
  induction m with
  | zero =>
    dsimp only [rosserScan]
    cases h0 : eval (decodeCode e) e 0 with
    | none =>
      left
      simp only [unpairNat_pairNat]
      refine ⟨trivial, fun j hj => ?_⟩
      have hj0 : j = 0 := by omega
      rw [hj0, h0]
      exact ⟨by decide, by decide⟩
    | some v =>
      cases v with
      | zero =>
        right; left
        simp only [unpairNat_pairNat]
        exact ⟨trivial, Nat.le_refl 0, h0⟩
      | succ v' =>
        cases v' with
        | zero =>
          right; right
          simp only [unpairNat_pairNat]
          exact ⟨trivial, Nat.le_refl 0, h0⟩
        | succ v'' =>
          left
          simp only [unpairNat_pairNat]
          refine ⟨trivial, fun j hj => ?_⟩
          have hj0 : j = 0 := by omega
          rw [hj0, h0]
          exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | succ m ih =>
    dsimp only [rosserScan]
    rcases ih with ⟨ht0, hall⟩ | ⟨ht1, hkm, hk0⟩ | ⟨ht2, hkm, hk1⟩
    · simp only [ht0, ↓reduceIte]
      cases hm : eval (decodeCode e) e (m + 1) with
      | none =>
        left
        simp only [unpairNat_pairNat]
        refine ⟨trivial, fun j hj => ?_⟩
        rcases Decidable.em (j ≤ m) with hjm | hjm
        · exact hall j hjm
        · have hj1 : j = m + 1 := by omega
          rw [hj1, hm]
          exact ⟨by decide, by decide⟩
      | some v =>
        cases v with
        | zero =>
          right; left
          simp only [unpairNat_pairNat]
          exact ⟨trivial, Nat.le_refl _, hm⟩
        | succ v' =>
          cases v' with
          | zero =>
            right; right
            simp only [unpairNat_pairNat]
            exact ⟨trivial, Nat.le_refl _, hm⟩
          | succ v'' =>
            left
            simp only [unpairNat_pairNat]
            refine ⟨trivial, fun j hj => ?_⟩
            rcases Decidable.em (j ≤ m) with hjm | hjm
            · exact hall j hjm
            · have hj1 : j = m + 1 := by omega
              rw [hj1, hm]
              exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
    · have hne : (unpairNat (rosserScan e m)).1 ≠ 0 := by omega
      simp only [hne, ↓reduceIte]
      right; left
      exact ⟨ht1, by omega, hk0⟩
    · have hne : (unpairNat (rosserScan e m)).1 ≠ 0 := by omega
      simp only [hne, ↓reduceIte]
      right; right
      exact ⟨ht2, by omega, hk1⟩

private theorem rosserScan_stable (e m : Nat) (h : (unpairNat (rosserScan e m)).1 ≠ 0) :
    ∀ k : Nat, m ≤ k → rosserScan e k = rosserScan e m := by
  intro k hmk
  induction k with
  | zero =>
    have : m = 0 := by omega
    subst this; rfl
  | succ k' ih =>
    rcases Decidable.em (m = k' + 1) with hEq | hEq
    · subst hEq; rfl
    · have hprev := ih (by omega)
      dsimp only [rosserScan]
      rw [hprev]
      simp only [h, ↓reduceIte]

private theorem rosserApprox_cauchy_le (e m k : Nat) (hmk : m ≤ k) :
    (rosserApprox e m * (2 ^ k : Int) - rosserApprox e k * (2 ^ m : Int)).natAbs ≤ 2 ^ k + 2 ^ m := by
  rcases rosserScan_spec e m with ⟨ht0, hall⟩ | ⟨ht1, hkm, _⟩ | ⟨ht2, hkm, _⟩
  · have hm0 : rosserApprox e m = 0 := by unfold rosserApprox; simp [ht0]
    rw [hm0, Int.zero_mul, Int.zero_sub, Int.natAbs_neg]
    rcases rosserScan_spec e k with ⟨kt0, _⟩ | ⟨kt1, hkk, hk0⟩ | ⟨kt2, hkk, hk1⟩
    · have hk_zero : rosserApprox e k = 0 := by unfold rosserApprox; simp [kt0]
      rw [hk_zero, Int.zero_mul]; exact Nat.zero_le _
    · have hjm : m < (unpairNat (rosserScan e k)).2 := by
        rcases Decidable.em ((unpairNat (rosserScan e k)).2 ≤ m) with hle | hle
        · exact absurd hk0 (hall _ hle).1
        · omega
      have hk_val : rosserApprox e k = (2 ^ (k - (unpairNat (rosserScan e k)).2) : Int) := by
        unfold rosserApprox; simp [kt1]
      rw [hk_val, ← Int.pow_add, ← pow2_natCast, Int.natAbs_natCast]
      have hle : k - (unpairNat (rosserScan e k)).2 + m ≤ k := by omega
      have hp : 2 ^ (k - (unpairNat (rosserScan e k)).2 + m) ≤ 2 ^ k :=
        Nat.pow_le_pow_right (by decide) hle
      exact Nat.le_trans hp (Nat.le_add_right _ _)
    · have hjm : m < (unpairNat (rosserScan e k)).2 := by
        rcases Decidable.em ((unpairNat (rosserScan e k)).2 ≤ m) with hle | hle
        · exact absurd hk1 (hall _ hle).2
        · omega
      have hk_val : rosserApprox e k = -(2 ^ (k - (unpairNat (rosserScan e k)).2) : Int) := by
        unfold rosserApprox; simp [kt2]
      rw [hk_val, Int.neg_mul, Int.natAbs_neg, ← Int.pow_add, ← pow2_natCast, Int.natAbs_natCast]
      have hle : k - (unpairNat (rosserScan e k)).2 + m ≤ k := by omega
      have hp : 2 ^ (k - (unpairNat (rosserScan e k)).2 + m) ≤ 2 ^ k :=
        Nat.pow_le_pow_right (by decide) hle
      exact Nat.le_trans hp (Nat.le_add_right _ _)
  · have hst := rosserScan_stable e m (by omega) k hmk
    have hm_val : rosserApprox e m = (2 ^ (m - (unpairNat (rosserScan e m)).2) : Int) := by
      unfold rosserApprox; simp [ht1]
    have hk_val : rosserApprox e k = (2 ^ (k - (unpairNat (rosserScan e m)).2) : Int) := by
      unfold rosserApprox; rw [hst]; simp [ht1]
    rw [hm_val, hk_val, ← Int.pow_add, ← Int.pow_add]
    have hEq : m - (unpairNat (rosserScan e m)).2 + k = k - (unpairNat (rosserScan e m)).2 + m := by
      omega
    rw [hEq, Int.sub_self]; exact Nat.zero_le _
  · have hst := rosserScan_stable e m (by omega) k hmk
    have hm_val : rosserApprox e m = -(2 ^ (m - (unpairNat (rosserScan e m)).2) : Int) := by
      unfold rosserApprox; simp [ht2]
    have hk_val : rosserApprox e k = -(2 ^ (k - (unpairNat (rosserScan e m)).2) : Int) := by
      unfold rosserApprox; rw [hst]; simp [ht2]
    rw [hm_val, hk_val, Int.neg_mul, Int.neg_mul, ← Int.pow_add, ← Int.pow_add]
    have hEq : m - (unpairNat (rosserScan e m)).2 + k = k - (unpairNat (rosserScan e m)).2 + m := by
      omega
    rw [hEq, Int.sub_self]; exact Nat.zero_le _

private def rosserReal (e : Nat) : CReal where
  approx m := rosserApprox e m
  cauchy m k := by
    rcases Decidable.em (m ≤ k) with h | h
    · exact rosserApprox_cauchy_le e m k h
    · have hk : k ≤ m := by omega
      have hsym := rosserApprox_cauchy_le e k m hk
      have hneg : (rosserApprox e m * (2 ^ k : Int) - rosserApprox e k * (2 ^ m : Int)).natAbs =
          (rosserApprox e k * (2 ^ m : Int) - rosserApprox e m * (2 ^ k : Int)).natAbs := by
        omega
      rw [hneg, Nat.add_comm]
      exact hsym

private theorem rosserReal_pos_of_zero {e k : Nat}
    (h0 : eval (decodeCode e) e k = some 0) :
    CReal.Lt CReal.zero (rosserReal e) := by
  rcases rosserScan_spec e k with ⟨_, hall⟩ | ⟨ht1, hjk, _⟩ | ⟨_, _, hk1⟩
  · exfalso; exact (hall k (Nat.le_refl k)).1 h0
  · refine ⟨k + 2, ?_⟩
    have hst := rosserScan_stable e k (by omega) (k + 2) (by omega)
    change rosserApprox e (k + 2) - 0 ≥ 3
    unfold rosserApprox
    rw [hst]
    simp only [ht1, ↓reduceIte]
    have hge : 2 ≤ k + 2 - (unpairNat (rosserScan e k)).2 := by omega
    have hp : 2 ^ 2 ≤ 2 ^ (k + 2 - (unpairNat (rosserScan e k)).2) :=
      Nat.pow_le_pow_right (by decide) hge
    rw [← pow2_natCast]
    have h4 : 2 ^ 2 = 4 := by decide
    omega
  · exfalso
    have := eval_det h0 hk1
    omega

private theorem rosserReal_neg_of_one {e k : Nat}
    (h1 : eval (decodeCode e) e k = some 1) :
    CReal.Lt (rosserReal e) CReal.zero := by
  rcases rosserScan_spec e k with ⟨_, hall⟩ | ⟨_, _, hk0⟩ | ⟨ht2, hjk, _⟩
  · exfalso; exact (hall k (Nat.le_refl k)).2 h1
  · exfalso
    have := eval_det h1 hk0
    omega
  · refine ⟨k + 2, ?_⟩
    have hst := rosserScan_stable e k (by omega) (k + 2) (by omega)
    change (0 : Int) - rosserApprox e (k + 2) ≥ 3
    unfold rosserApprox
    rw [hst]
    simp only [ht2, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
    have hge : 2 ≤ k + 2 - (unpairNat (rosserScan e k)).2 := by omega
    have hp : 2 ^ 2 ≤ 2 ^ (k + 2 - (unpairNat (rosserScan e k)).2) :=
      Nat.pow_le_pow_right (by decide) hge
    rw [← pow2_natCast]
    have h4 : 2 ^ 2 = 4 := by decide
    omega

/-! ### Explicit `RecCode` Programs for `rosserScan`, `clampShiftEnd`, and the Rosser Separator -/

private def rosserCheckAtCode : RecCode :=
  .comp
    (.ifZero
      (.const (pairNat 0 0))
      (.comp
        (.ifZero
          (.pair (.const 1) .snd)
          (.comp
            (.ifZero
              (.pair (.const 2) .id)
              (.const (pairNat 0 0)))
            (.pair (.comp .sub (.pair .fst (.const 1))) .snd)))
        (.pair (.comp .sub (.pair .fst (.const 1)))
          (.pair (.comp .sub (.pair .fst (.const 1))) .snd))))
    (.pair
      (.comp .stepSim (.pair .fst (.pair .fst .snd)))
      (.pair (.comp .stepSim (.pair .fst (.pair .fst .snd))) .snd))

private theorem evals_rosserCheckAtCode (e k : Nat) :
    Evaluates rosserCheckAtCode (pairNat e k)
      (match eval (decodeCode e) e k with
       | some 0 => pairNat 1 k
       | some 1 => pairNat 2 k
       | _ => pairNat 0 0) := by
  have hSim : Evaluates (.comp .stepSim (.pair .fst (.pair .fst .snd))) (pairNat e k)
      (match eval (decodeCode e) e k with | none => 0 | some v => v + 1) := by
    apply evals_comp
    · apply evals_pair
      · simpa [unpairNat_pairNat] using evals_fst (pairNat e k)
      · apply evals_pair
        · simpa [unpairNat_pairNat] using evals_fst (pairNat e k)
        · simpa [unpairNat_pairNat] using evals_snd (pairNat e k)
    · exact evals_stepSim e e k
  unfold rosserCheckAtCode
  apply evals_comp
  · exact evals_pair hSim (evals_pair hSim (by simpa [unpairNat_pairNat] using evals_snd (pairNat e k)))
  · cases he : eval (decodeCode e) e k with
    | none =>
      exact evals_ifZero_zero (evals_const _ _)
    | some v =>
      apply evals_ifZero_succ
      apply evals_comp
      · apply evals_pair
        · exact evals_comp
            (evals_pair (by simpa [unpairNat_pairNat] using evals_fst (pairNat (v + 1) k)) (evals_const 1 _))
            (by simpa using evals_sub (v + 1) 1)
        · apply evals_pair
          · exact evals_comp
              (evals_pair (by simpa [unpairNat_pairNat] using evals_fst (pairNat (v + 1) k)) (evals_const 1 _))
              (by simpa using evals_sub (v + 1) 1)
          · simpa [unpairNat_pairNat] using evals_snd (pairNat (v + 1) k)
      · cases v with
        | zero =>
          exact evals_ifZero_zero
            (evals_pair (evals_const 1 _) (by simpa [unpairNat_pairNat] using evals_snd (pairNat 0 k)))
        | succ v' =>
          apply evals_ifZero_succ
          apply evals_comp
          · apply evals_pair
            · exact evals_comp
                (evals_pair (by simpa [unpairNat_pairNat] using evals_fst (pairNat (v' + 1) k)) (evals_const 1 _))
                (by simpa using evals_sub (v' + 1) 1)
            · simpa [unpairNat_pairNat] using evals_snd (pairNat (v' + 1) k)
          · cases v' with
            | zero =>
              exact evals_ifZero_zero (evals_pair (evals_const 2 k) (evals_id k))
            | succ _ =>
              exact evals_ifZero_succ (evals_const _ _)

private def rosserScanCode : RecCode :=
  .primRec
    (.comp rosserCheckAtCode (.pair .id (.const 0)))
    (.comp
      (.ifZero
        (.comp rosserCheckAtCode
          (.pair .fst (.comp .add (.pair (.comp .fst .snd) (.const 1)))))
        (.comp .snd .snd))
      (.pair (.comp .fst (.comp .snd .snd)) .id))

private theorem evals_rosserScanCode (e m : Nat) :
    Evaluates rosserScanCode (pairNat e m) (rosserScan e m) := by
  apply evals_primRec (fn := rosserScan e)
  · apply evals_comp
    · exact evals_pair (evals_id e) (evals_const 0 e)
    · exact evals_rosserCheckAtCode e 0
  · intro j
    apply evals_comp
    · apply evals_pair
      · apply evals_comp
        · exact evals_comp
            (by simpa [unpairNat_pairNat] using evals_snd (pairNat e (pairNat j (rosserScan e j))))
            (by simpa [unpairNat_pairNat] using evals_snd (pairNat j (rosserScan e j)))
        · exact evals_fst (rosserScan e j)
      · exact evals_id _
    · cases ht : (unpairNat (rosserScan e j)).1 with
      | zero =>
        apply evals_ifZero_zero
        dsimp only [rosserScan]
        simp only [ht, ↓reduceIte]
        apply evals_comp
        · apply evals_pair
          · simpa [unpairNat_pairNat] using evals_fst (pairNat e (pairNat j (rosserScan e j)))
          · apply evals_comp
            · apply evals_pair
              · exact evals_comp
                  (by simpa [unpairNat_pairNat] using evals_snd (pairNat e (pairNat j (rosserScan e j))))
                  (by simpa [unpairNat_pairNat] using evals_fst (pairNat j (rosserScan e j)))
              · exact evals_const 1 _
            · exact evals_add j 1
        · exact evals_rosserCheckAtCode e (j + 1)
      | succ t' =>
        apply evals_ifZero_succ
        dsimp only [rosserScan]
        simp only [ht, show t' + 1 ≠ 0 by omega, ↓reduceIte]
        exact evals_comp
          (by simpa [unpairNat_pairNat] using evals_snd (pairNat e (pairNat j (rosserScan e j))))
          (by simpa [unpairNat_pairNat] using evals_snd (pairNat j (rosserScan e j)))

private theorem clamp_ediv4_nat (pos neg B : Nat) :
    max (0 : Int) (min (B : Int) (Int.ediv ((pos : Int) - (neg : Int)) 4)) =
      ((min B ((pos - neg) / 4) : Nat) : Int) := by
  rcases Decidable.em (neg ≤ pos) with h | h
  · have hsub : (pos : Int) - (neg : Int) = ((pos - neg : Nat) : Int) := by omega
    rw [hsub]
    have hed : Int.ediv ((pos - neg : Nat) : Int) 4 = (((pos - neg) / 4 : Nat) : Int) := rfl
    rw [hed]
    rcases Decidable.em ((pos - neg) / 4 ≤ B) with hB | hB
    · rw [Nat.min_eq_right hB]
      have hBi : (((pos - neg) / 4 : Nat) : Int) ≤ (B : Int) := Int.ofNat_le.mpr hB
      rw [Int.min_eq_right hBi, Int.max_eq_right (Int.natCast_nonneg _)]
    · rw [Nat.min_eq_left (by omega)]
      have hBi : (B : Int) ≤ (((pos - neg) / 4 : Nat) : Int) := Int.ofNat_le.mpr (by omega)
      rw [Int.min_eq_left hBi, Int.max_eq_right (Int.natCast_nonneg _)]
  · have hsub : pos - neg = 0 := by omega
    rw [hsub]
    simp only [Nat.zero_div, Nat.min_zero]
    have h1 : 4 * Int.ediv ((pos : Int) - (neg : Int)) 4 +
        Int.emod ((pos : Int) - (neg : Int)) 4 = (pos : Int) - (neg : Int) :=
      Int.mul_ediv_add_emod _ 4
    have h2 : 0 ≤ Int.emod ((pos : Int) - (neg : Int)) 4 := Int.emod_nonneg _ (by decide)
    have hmin : min (B : Int) (Int.ediv ((pos : Int) - (neg : Int)) 4) ≤ 0 := by omega
    rw [Int.max_eq_left hmin]
    rfl

private def decodeIntPos (k : Nat) : Nat := if k % 2 = 0 then k / 2 else 0
private def decodeIntNeg (k : Nat) : Nat := if k % 2 = 0 then 0 else k / 2 + 1

private theorem decodeIntPos_sub_neg (z : Int) :
    (decodeIntPos (encodeInt z) : Int) - (decodeIntNeg (encodeInt z) : Int) = z := by
  cases z with
  | ofNat n =>
    unfold encodeInt decodeIntPos decodeIntNeg
    have h1 : (2 * n) % 2 = 0 := by omega
    have h2 : (2 * n) / 2 = n := by omega
    simp [h1, h2]
  | negSucc n =>
    unfold encodeInt decodeIntPos decodeIntNeg
    have h1 : (2 * n + 1) % 2 ≠ 0 := by omega
    have h2 : (2 * n + 1) / 2 = n := by omega
    simp [h2]
    omega

private def natMinCode : RecCode :=
  .comp .sub (.pair .fst .sub)

private theorem evals_natMinCode (a b : Nat) :
    Evaluates natMinCode (pairNat a b) (min a b) := by
  apply evals_comp
  · exact evals_pair (by simpa [unpairNat_pairNat] using evals_fst (pairNat a b)) (evals_sub a b)
  · have := evals_sub a (a - b)
    have hEq : a - (a - b) = min a b := by omega
    rwa [hEq] at this

private def clampCombCode : RecCode :=
  let cEncX : RecCode := .fst
  let cScan : RecCode := .comp .fst .snd
  let cM : RecCode := .comp .snd .snd
  let cTag : RecCode := .comp .fst cScan
  let cK : RecCode := .comp .snd cScan
  let cPow : RecCode := .comp .pow2 (.comp .sub (.pair (.comp .add (.pair cM (.const 2))) cK))
  let cXPos : RecCode := .comp (.ifZero (.comp .div2 .id) (.const 0)) (.pair (.comp .mod2 cEncX) cEncX)
  let cXNeg : RecCode := .comp (.ifZero (.const 0) (.comp .add (.pair (.comp .div2 .id) (.const 1))))
    (.pair (.comp .mod2 cEncX) cEncX)
  let cTPos : RecCode := .comp (.ifZero (.const 0) (.comp (.ifZero .id (.const 0)) (.pair (.comp .sub (.pair .fst (.const 1))) .snd)))
    (.pair cTag (.pair cTag cPow))
  let cTNeg : RecCode := .comp (.ifZero (.const 0)
    (.comp (.ifZero (.const 0)
      (.comp (.ifZero .id (.const 0)) (.pair (.comp .sub (.pair .fst (.const 1))) .snd)))
      (.pair (.comp .sub (.pair .fst (.const 1))) (.pair (.comp .sub (.pair .fst (.const 1))) .snd))))
    (.pair cTag (.pair cTag cPow))
  let cPos : RecCode := .comp .add (.pair (.comp .add (.pair cXPos cTPos)) (.const 2))
  let cNeg : RecCode := .comp .add (.pair cXNeg cTNeg)
  let cQ : RecCode := .comp .div2 (.comp .div2 (.comp .sub (.pair cPos cNeg)))
  let cMin : RecCode := .comp natMinCode (.pair (.comp .pow2 cM) cQ)
  .comp .mul (.pair (.const 2) cMin)

private theorem evals_clampCombCode (z : Int) (e m : Nat) :
    Evaluates clampCombCode (pairNat (encodeInt z) (pairNat (rosserScan e (m + 2)) m))
      (encodeInt (max 0 (min (2 ^ m : Int) (Int.ediv (z + rosserApprox e (m + 2) + 2) 4)))) := by
  let encX := encodeInt z
  let scan := rosserScan e (m + 2)
  let inp := pairNat encX (pairNat scan m)
  let tag := (unpairNat scan).1
  let k := (unpairNat scan).2
  let p := 2 ^ (m + 2 - k)
  have hEncX : Evaluates .fst inp encX := by simpa [inp, unpairNat_pairNat] using evals_fst inp
  have hScan : Evaluates (.comp .fst .snd) inp scan :=
    evals_comp (by simpa [inp, unpairNat_pairNat] using evals_snd inp)
      (by simpa [unpairNat_pairNat] using evals_fst (pairNat scan m))
  have hM : Evaluates (.comp .snd .snd) inp m :=
    evals_comp (by simpa [inp, unpairNat_pairNat] using evals_snd inp)
      (by simpa [unpairNat_pairNat] using evals_snd (pairNat scan m))
  have hTag : Evaluates (.comp .fst (.comp .fst .snd)) inp tag := evals_comp hScan (evals_fst scan)
  have hK : Evaluates (.comp .snd (.comp .fst .snd)) inp k := evals_comp hScan (evals_snd scan)
  have hPow : Evaluates (.comp .pow2 (.comp .sub (.pair (.comp .add (.pair (.comp .snd .snd) (.const 2))) (.comp .snd (.comp .fst .snd))))) inp p :=
    evals_comp (evals_comp (evals_pair (evals_comp (evals_pair hM (evals_const 2 inp)) (evals_add m 2)) hK)
      (evals_sub (m + 2) k)) (evals_pow2 (m + 2 - k))
  have hXPos : Evaluates (.comp (.ifZero (.comp .div2 .id) (.const 0)) (.pair (.comp .mod2 .fst) .fst)) inp (decodeIntPos encX) := by
    apply evals_comp (evals_pair (evals_comp hEncX (evals_mod2 encX)) hEncX)
    unfold decodeIntPos
    cases hmod : encX % 2 with
    | zero =>
      simp only [↓reduceIte]
      exact evals_ifZero_zero (evals_comp (evals_id encX) (evals_div2 encX))
    | succ r =>
      simp only [show r + 1 ≠ 0 by omega, ↓reduceIte]
      exact evals_ifZero_succ (evals_const 0 encX)
  have hXNeg : Evaluates (.comp (.ifZero (.const 0) (.comp .add (.pair (.comp .div2 .id) (.const 1)))) (.pair (.comp .mod2 .fst) .fst)) inp (decodeIntNeg encX) := by
    apply evals_comp (evals_pair (evals_comp hEncX (evals_mod2 encX)) hEncX)
    unfold decodeIntNeg
    cases hmod : encX % 2 with
    | zero =>
      simp only [↓reduceIte]
      exact evals_ifZero_zero (evals_const 0 encX)
    | succ r =>
      simp only [show r + 1 ≠ 0 by omega, ↓reduceIte]
      exact evals_ifZero_succ (evals_comp (evals_pair (evals_comp (evals_id encX) (evals_div2 encX)) (evals_const 1 encX)) (evals_add (encX / 2) 1))
  let tPos := if tag = 1 then p else 0
  let tNeg := if tag = 2 then p else 0
  have hTPos : Evaluates
      (.comp (.ifZero (.const 0) (.comp (.ifZero .id (.const 0)) (.pair (.comp .sub (.pair .fst (.const 1))) .snd)))
        (.pair (.comp .fst (.comp .fst .snd)) (.pair (.comp .fst (.comp .fst .snd))
          (.comp .pow2 (.comp .sub (.pair (.comp .add (.pair (.comp .snd .snd) (.const 2))) (.comp .snd (.comp .fst .snd))))))))
      inp tPos := by
    apply evals_comp (evals_pair hTag (evals_pair hTag hPow))
    cases htag : tag with
    | zero =>
      have htPos0 : tPos = 0 := by simp [tPos, htag]
      rw [htPos0]
      exact evals_ifZero_zero (evals_const 0 _)
    | succ t1 =>
      apply evals_ifZero_succ
      apply evals_comp
      · exact evals_pair
          (evals_comp (evals_pair (by simpa [unpairNat_pairNat] using evals_fst (pairNat (t1 + 1) p)) (evals_const 1 _))
            (by simpa using evals_sub (t1 + 1) 1))
          (by simpa [unpairNat_pairNat] using evals_snd (pairNat (t1 + 1) p))
      · cases t1 with
        | zero =>
          have htPos1 : tPos = p := by simp [tPos, htag]
          rw [htPos1]
          exact evals_ifZero_zero (evals_id p)
        | succ t2 =>
          have htPos2 : tPos = 0 := by simp [tPos, htag]
          rw [htPos2]
          exact evals_ifZero_succ (evals_const 0 p)
  have hTNeg : Evaluates
      (.comp (.ifZero (.const 0)
        (.comp (.ifZero (.const 0)
          (.comp (.ifZero .id (.const 0)) (.pair (.comp .sub (.pair .fst (.const 1))) .snd)))
          (.pair (.comp .sub (.pair .fst (.const 1))) (.pair (.comp .sub (.pair .fst (.const 1))) .snd))))
        (.pair (.comp .fst (.comp .fst .snd)) (.pair (.comp .fst (.comp .fst .snd))
          (.comp .pow2 (.comp .sub (.pair (.comp .add (.pair (.comp .snd .snd) (.const 2))) (.comp .snd (.comp .fst .snd))))))))
      inp tNeg := by
    apply evals_comp (evals_pair hTag (evals_pair hTag hPow))
    cases htag : tag with
    | zero =>
      have htNeg0 : tNeg = 0 := by simp [tNeg, htag]
      rw [htNeg0]
      exact evals_ifZero_zero (evals_const 0 _)
    | succ t1 =>
      apply evals_ifZero_succ
      apply evals_comp
      · exact evals_pair
          (evals_comp (evals_pair (by simpa [unpairNat_pairNat] using evals_fst (pairNat (t1 + 1) p)) (evals_const 1 _))
            (by simpa using evals_sub (t1 + 1) 1))
          (evals_pair
            (evals_comp (evals_pair (by simpa [unpairNat_pairNat] using evals_fst (pairNat (t1 + 1) p)) (evals_const 1 _))
              (by simpa using evals_sub (t1 + 1) 1))
            (by simpa [unpairNat_pairNat] using evals_snd (pairNat (t1 + 1) p)))
      · cases t1 with
        | zero =>
          have htNeg1 : tNeg = 0 := by simp [tNeg, htag]
          rw [htNeg1]
          exact evals_ifZero_zero (evals_const 0 _)
        | succ t2 =>
          apply evals_ifZero_succ
          apply evals_comp
          · exact evals_pair
              (evals_comp (evals_pair (by simpa [unpairNat_pairNat] using evals_fst (pairNat (t2 + 1) p)) (evals_const 1 _))
                (by simpa using evals_sub (t2 + 1) 1))
              (by simpa [unpairNat_pairNat] using evals_snd (pairNat (t2 + 1) p))
          · cases t2 with
            | zero =>
              have htNeg2 : tNeg = p := by simp [tNeg, htag]
              rw [htNeg2]
              exact evals_ifZero_zero (evals_id p)
            | succ t3 =>
              have htNeg3 : tNeg = 0 := by simp [tNeg, htag]
              rw [htNeg3]
              exact evals_ifZero_succ (evals_const 0 p)
  have hPos : Evaluates _ inp (decodeIntPos encX + tPos + 2) :=
    evals_comp (evals_pair (evals_comp (evals_pair hXPos hTPos) (evals_add _ _)) (evals_const 2 inp))
      (evals_add _ 2)
  have hNeg : Evaluates _ inp (decodeIntNeg encX + tNeg) :=
    evals_comp (evals_pair hXNeg hTNeg) (evals_add _ _)
  have hQ : Evaluates _ inp ((decodeIntPos encX + tPos + 2 - (decodeIntNeg encX + tNeg)) / 2 / 2) :=
    evals_comp (evals_comp (evals_comp (evals_pair hPos hNeg) (evals_sub _ _)) (evals_div2 _)) (evals_div2 _)
  have hMin : Evaluates _ inp (min (2 ^ m) ((decodeIntPos encX + tPos + 2 - (decodeIntNeg encX + tNeg)) / 2 / 2)) :=
    evals_comp (evals_pair (evals_comp hM (evals_pow2 m)) hQ) (evals_natMinCode _ _)
  have hRes : Evaluates clampCombCode inp
      (2 * min (2 ^ m) ((decodeIntPos encX + tPos + 2 - (decodeIntNeg encX + tNeg)) / 2 / 2)) :=
    evals_comp (evals_pair (evals_const 2 inp) hMin) (evals_mul 2 _)
  have hdiv4 : (decodeIntPos encX + tPos + 2 - (decodeIntNeg encX + tNeg)) / 2 / 2 =
      (decodeIntPos encX + tPos + 2 - (decodeIntNeg encX + tNeg)) / 4 := by omega
  have hRos : ((tPos : Int) - (tNeg : Int)) = rosserApprox e (m + 2) := by
    unfold rosserApprox
    change ((if tag = 1 then p else 0 : Nat) : Int) - ((if tag = 2 then p else 0 : Nat) : Int) =
      if tag = 1 then (2 ^ (m + 2 - k) : Int) else if tag = 2 then -(2 ^ (m + 2 - k) : Int) else 0
    rcases Decidable.em (tag = 1) with h1 | h1
    · simp [h1, p]
    · rcases Decidable.em (tag = 2) with h2 | h2
      · simp [h2, p]
      · simp [h1, h2]
  have hSum : ((decodeIntPos encX + tPos + 2 : Nat) : Int) - ((decodeIntNeg encX + tNeg : Nat) : Int) =
      z + rosserApprox e (m + 2) + 2 := by
    have hz : (decodeIntPos encX : Int) - (decodeIntNeg encX : Int) = z := decodeIntPos_sub_neg z
    rw [Int.natCast_add, Int.natCast_add, Int.natCast_add]
    omega
  have hClamp := clamp_ediv4_nat (decodeIntPos encX + tPos + 2) (decodeIntNeg encX + tNeg) (2 ^ m)
  rw [hSum, pow2_natCast m] at hClamp
  rw [hClamp, ← hdiv4]
  exact hRes

private def clampShiftBodyCode : RecCode :=
  let cE : RecCode := .fst
  let cCx : RecCode := .comp .fst .snd
  let cIM : RecCode := .comp .snd .snd
  let cI : RecCode := .comp .fst cIM
  let cM : RecCode := .comp .snd cIM
  let cM2 : RecCode := .comp .add (.pair cM (.const 2))
  let cZeroBranch : RecCode :=
    let cEncX0 : RecCode := .comp uEval (.pair cCx (.pair (.const 0) cM2))
    let cScan : RecCode := .comp rosserScanCode (.pair cE cM2)
    .comp clampCombCode (.pair cEncX0 (.pair cScan cM))
  let cPosBranch : RecCode :=
    .comp uEval (.pair cCx cIM)
  .comp (.ifZero cZeroBranch cPosBranch) (.pair cI .id)

private def mkPointCode (e c_x : Nat) : RecCode :=
  .comp clampShiftBodyCode (.pair (.const e) (.pair (.const c_x) .id))

private def mkEndCode (e : Nat) : RecCode :=
  .pair (.const 12)
    (.pair (.const (encodeCode clampShiftBodyCode))
      (.pair (.const 4)
        (.pair (.const (pairNat 0 e))
          (.pair (.const 4)
            (.pair (.pair (.const 0) .id)
              (.const (encodeCode .id)))))))

private theorem evals_mkEndCode (e c_x : Nat) :
    Evaluates (mkEndCode e) c_x (encodeCode (mkPointCode e c_x)) := by
  unfold mkEndCode mkPointCode encodeCode
  apply evals_pair (evals_const 12 c_x)
  apply evals_pair (evals_const (encodeCode clampShiftBodyCode) c_x)
  apply evals_pair (evals_const 4 c_x)
  apply evals_pair (evals_const (pairNat 0 e) c_x)
  apply evals_pair (evals_const 4 c_x)
  apply evals_pair (evals_pair (evals_const 0 c_x) (evals_id c_x))
  exact evals_const (pairNat 1 0) c_x

private def codeOfMkEndCode : RecCode :=
  let cConst (k : Nat) : RecCode := .const (encodeCode (.const k))
  let cPairCode (a b : RecCode) : RecCode :=
    .pair (.const 4) (.pair a b)
  let cPair0e : RecCode := .pair (.const 0) (.pair (.const 0) .id)
  let cInner1 : RecCode :=
    cPairCode (cPairCode (cConst 0) (.const (encodeCode .id)))
      (.const (encodeCode (.const (encodeCode .id))))
  let cInner2 : RecCode := cPairCode (cConst 4) cInner1
  let cInner3 : RecCode := cPairCode cPair0e cInner2
  let cInner4 : RecCode := cPairCode (cConst 4) cInner3
  let cInner5 : RecCode := cPairCode (.const (encodeCode (.const (encodeCode clampShiftBodyCode)))) cInner4
  cPairCode (cConst 12) cInner5

private theorem evals_codeOfMkEndCode (e : Nat) :
    Evaluates codeOfMkEndCode e (encodeCode (mkEndCode e)) := by
  unfold codeOfMkEndCode mkEndCode encodeCode
  apply evals_pair (evals_const 4 e)
  apply evals_pair (evals_const _ e)
  apply evals_pair (evals_const 4 e)
  apply evals_pair (evals_const _ e)
  apply evals_pair (evals_const 4 e)
  apply evals_pair (evals_const _ e)
  apply evals_pair (evals_const 4 e)
  apply evals_pair (evals_pair (evals_const 0 e) (evals_pair (evals_const 0 e) (evals_id e)))
  apply evals_pair (evals_const 4 e)
  apply evals_pair (evals_const _ e)
  apply evals_pair (evals_const 4 e)
  apply evals_pair
    (evals_pair (evals_const 4 e) (evals_pair (evals_const _ e) (evals_const _ e)))
  exact evals_const _ e

private theorem mkEndCode_realizes (n : Nat) (hn : 0 < n) (e : Nat) :
    RealizesEnd n (encodeCode (mkEndCode e)) (clampShiftEnd n hn (rosserReal e)) := by
  intro x c_x hcx
  refine ⟨encodeCode (mkPointCode e c_x), ?_, ?_⟩
  · rw [decodeCode_encodeCode]
    exact evals_mkEndCode e c_x
  · intro i m
    rw [decodeCode_encodeCode]
    apply evals_comp
    · exact evals_pair (evals_const e _) (evals_pair (evals_const c_x _) (evals_id _))
    · unfold clampShiftBodyCode
      let w := pairNat e (pairNat c_x (pairNat i.val m))
      have hE : Evaluates .fst w e := by simpa [w, unpairNat_pairNat] using evals_fst w
      have hCx : Evaluates (.comp .fst .snd) w c_x :=
        evals_comp (by simpa [w, unpairNat_pairNat] using evals_snd w)
          (by simpa [unpairNat_pairNat] using evals_fst (pairNat c_x (pairNat i.val m)))
      have hIM : Evaluates (.comp .snd .snd) w (pairNat i.val m) :=
        evals_comp (by simpa [w, unpairNat_pairNat] using evals_snd w)
          (by simpa [unpairNat_pairNat] using evals_snd (pairNat c_x (pairNat i.val m)))
      have hI : Evaluates (.comp .fst (.comp .snd .snd)) w i.val :=
        evals_comp hIM (by simpa [unpairNat_pairNat] using evals_fst (pairNat i.val m))
      have hM : Evaluates (.comp .snd (.comp .snd .snd)) w m :=
        evals_comp hIM (by simpa [unpairNat_pairNat] using evals_snd (pairNat i.val m))
      apply evals_comp (evals_pair hI (evals_id w))
      cases hi : i.val with
      | zero =>
        apply evals_ifZero_zero
        have hM2 : Evaluates (.comp .add (.pair (.comp .snd (.comp .snd .snd)) (.const 2))) w (m + 2) :=
          evals_comp (evals_pair hM (evals_const 2 w)) (evals_add m 2)
        have hEncX0 : Evaluates _ w (encodeInt ((x ⟨0, hn⟩).val.approx (m + 2))) :=
          evals_comp (evals_pair hCx (evals_pair (evals_const 0 w) hM2))
            (evals_uEval (hcx ⟨0, hn⟩ (m + 2)))
        have hScan : Evaluates _ w (rosserScan e (m + 2)) :=
          evals_comp (evals_pair hE hM2) (evals_rosserScanCode e (m + 2))
        have hComb := evals_comp (evals_pair hEncX0 (evals_pair hScan hM))
          (evals_clampCombCode ((x ⟨0, hn⟩).val.approx (m + 2)) e m)
        simpa [clampShiftEnd, hi, crealClamp01, crealAdd, rosserReal] using hComb
      | succ i' =>
        apply evals_ifZero_succ
        have hPos : Evaluates (.comp uEval (.pair (.comp .fst .snd) (.comp .snd .snd))) w
            (encodeInt ((x i).val.approx m)) :=
          evals_comp (evals_pair hCx hIM) (evals_uEval (hcx i m))
        simpa [clampShiftEnd, hi] using hPos

private def rosserSeparatorCode (tracker : RecCode) : RecCode :=
  let cVal : RecCode :=
    .comp uEval (.pair (.comp tracker codeOfMkEndCode) (.const (pairNat 0 3)))
  .comp
    (.ifZero
      (.comp (.ifZero (.const 1) (.const 0))
        (.pair (.comp .sub (.pair (.const 4) (.comp .div2 .id))) (.const 0)))
      (.const 0))
    (.pair (.comp .mod2 cVal) cVal)

private theorem no_eff_fix (n : Nat) (hn : 0 < n) :
    ¬ Nonempty (EffFixSelector n) := by
  intro ⟨S⟩
  let sep := rosserSeparatorCode S.tracker
  let e := encodeCode sep
  rcases S.realizes (clampShiftEnd n hn (rosserReal e)) (encodeCode (mkEndCode e))
      (mkEndCode_realizes n hn e) with ⟨c_x, x, hTrack, hCx, hFix⟩
  let val := (x ⟨0, hn⟩).val.approx 3
  let enc := encodeInt val
  have hVal : Evaluates
      (.comp uEval (.pair (.comp S.tracker codeOfMkEndCode) (.const (pairNat 0 3)))) e enc := by
    apply evals_comp
    · apply evals_pair
      · exact evals_comp (evals_codeOfMkEndCode e) hTrack
      · exact evals_const (pairNat 0 3) e
    · exact evals_uEval (hCx ⟨0, hn⟩ 3)
  rcases Decidable.em (enc % 2 = 0 ∧ 4 ≤ enc / 2) with hcond | hcond
  · have hSep1 : Evaluates sep e 1 := by
      change Evaluates (rosserSeparatorCode S.tracker) e 1
      unfold rosserSeparatorCode
      apply evals_comp (evals_pair (evals_comp hVal (evals_mod2 enc)) hVal)
      rw [hcond.1]
      apply evals_ifZero_zero
      apply evals_comp
      · exact evals_pair
          (evals_comp (evals_pair (evals_const 4 enc) (evals_comp (evals_id enc) (evals_div2 enc)))
            (evals_sub 4 (enc / 2)))
          (evals_const 0 enc)
      · have hsub0 : 4 - enc / 2 = 0 := by omega
        rw [hsub0]
        exact evals_ifZero_zero (evals_const 1 0)
    rcases hSep1 with ⟨k, hk⟩
    have hk' : eval (decodeCode e) e k = some 1 := by
      change eval (decodeCode (encodeCode sep)) e k = some 1
      rw [decodeCode_encodeCode]; exact hk
    have hx0 := clampShift_fix_neg hn (rosserReal_neg_of_one hk') hFix 3
    change (val - 0).natAbs ≤ 2 at hx0
    have hval_ge : 4 ≤ val := by
      cases hv : val with
      | ofNat m =>
        have henc : enc = 2 * m := by
          change encodeInt val = 2 * m; rw [hv]; rfl
        have hvm : val = (m : Int) := hv
        omega
      | negSucc m =>
        have henc : enc = 2 * m + 1 := by
          change encodeInt val = 2 * m + 1; rw [hv]; rfl
        omega
    omega
  · have hSep0 : Evaluates sep e 0 := by
      change Evaluates (rosserSeparatorCode S.tracker) e 0
      unfold rosserSeparatorCode
      apply evals_comp (evals_pair (evals_comp hVal (evals_mod2 enc)) hVal)
      cases hmod : enc % 2 with
      | zero =>
        apply evals_ifZero_zero
        apply evals_comp
        · exact evals_pair
            (evals_comp (evals_pair (evals_const 4 enc) (evals_comp (evals_id enc) (evals_div2 enc)))
              (evals_sub 4 (enc / 2)))
            (evals_const 0 enc)
        · have hpos : 0 < 4 - enc / 2 := by omega
          cases hs : 4 - enc / 2 with
          | zero => omega
          | succ _ => exact evals_ifZero_succ (evals_const 0 0)
      | succ _ =>
        exact evals_ifZero_succ (evals_const 0 enc)
    rcases hSep0 with ⟨k, hk⟩
    have hk' : eval (decodeCode e) e k = some 0 := by
      change eval (decodeCode (encodeCode sep)) e k = some 0
      rw [decodeCode_encodeCode]; exact hk
    have hx1 := clampShift_fix_pos hn (rosserReal_pos_of_zero hk') hFix 3
    change (val - (2 ^ 3 : Int)).natAbs ≤ 2 at hx1
    have h23 : (2 ^ 3 : Int) = 8 := by decide
    rw [h23] at hx1
    cases hv : val with
    | ofNat m =>
      have henc : enc = 2 * m := by
        change encodeInt val = 2 * m; rw [hv]; rfl
      have hvm : val = (m : Int) := hv
      have : enc % 2 = 0 ∧ 4 ≤ enc / 2 := by omega
      exact hcond this
    | negSucc m =>
      have hvm : val = -((m : Int) + 1) := by rw [hv]; exact Int.negSucc_eq m
      omega

/-! ## Section 6: Final Assembly (`OMA.solution`) -/

theorem OMA.solution : type_of% @OMA.S_mo_286269.main := by
  exact ⟨no_surj_unitInterval, no_surj_hilbertCube, no_continuous_fix, no_eff_fix, fix_implies_llpo⟩
