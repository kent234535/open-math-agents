import OMAStatements.S_mo_60700

namespace OMA.P_mo_60700

open OMA.S_mo_60700

private theorem quad_fInt_zero (x1 x2 x3 x4 : Int) :
    (x1 + x2) * (x3 + x4) + (x1 + x3) * (x2 + x4) + (x1 + x4) * (x2 + x3) -
      x1 * (x2 + x3 + x4) - x2 * (x1 + x3 + x4) -
      x3 * (x1 + x2 + x4) - x4 * (x1 + x2 + x3) = 0 := by
  simp only [Int.add_mul, Int.mul_add]
  have h12 : x2 * x1 = x1 * x2 := Int.mul_comm _ _
  have h13 : x3 * x1 = x1 * x3 := Int.mul_comm _ _
  have h14 : x4 * x1 = x1 * x4 := Int.mul_comm _ _
  have h23 : x3 * x2 = x2 * x3 := Int.mul_comm _ _
  have h24 : x4 * x2 = x2 * x4 := Int.mul_comm _ _
  have h34 : x4 * x3 = x3 * x4 := Int.mul_comm _ _
  omega

private theorem sq_lin4_minus_lin3 (u12 u13 u14 u23 u24 u34 : Int) :
    (u13 + u14 + u23 + u24) * (u13 + u14 + u23 + u24) +
    (u12 + u14 + u23 + u34) * (u12 + u14 + u23 + u34) +
    (u12 + u13 + u24 + u34) * (u12 + u13 + u24 + u34) -
    (u12 + u13 + u14) * (u12 + u13 + u14) -
    (u12 + u23 + u24) * (u12 + u23 + u24) -
    (u13 + u23 + u34) * (u13 + u23 + u34) -
    (u14 + u24 + u34) * (u14 + u24 + u34) =
      4 * (u12 * u34) + 4 * (u13 * u24) + 4 * (u14 * u23) := by
  simp only [Int.add_mul, Int.mul_add]
  have c1 : u13 * u12 = u12 * u13 := Int.mul_comm _ _
  have c2 : u14 * u12 = u12 * u14 := Int.mul_comm _ _
  have c3 : u23 * u12 = u12 * u23 := Int.mul_comm _ _
  have c4 : u24 * u12 = u12 * u24 := Int.mul_comm _ _
  have c5 : u34 * u12 = u12 * u34 := Int.mul_comm _ _
  have c6 : u14 * u13 = u13 * u14 := Int.mul_comm _ _
  have c7 : u23 * u13 = u13 * u23 := Int.mul_comm _ _
  have c8 : u24 * u13 = u13 * u24 := Int.mul_comm _ _
  have c9 : u34 * u13 = u13 * u34 := Int.mul_comm _ _
  have c10 : u23 * u14 = u14 * u23 := Int.mul_comm _ _
  have c11 : u24 * u14 = u14 * u24 := Int.mul_comm _ _
  have c12 : u34 * u14 = u14 * u34 := Int.mul_comm _ _
  have c13 : u24 * u23 = u23 * u24 := Int.mul_comm _ _
  have c14 : u34 * u23 = u23 * u34 := Int.mul_comm _ _
  have c15 : u34 * u24 = u24 * u34 := Int.mul_comm _ _
  omega

private theorem quart_fInt_eq (x1 x2 x3 x4 : Int) :
    ((x1 + x2) * (x3 + x4)) * ((x1 + x2) * (x3 + x4)) +
    ((x1 + x3) * (x2 + x4)) * ((x1 + x3) * (x2 + x4)) +
    ((x1 + x4) * (x2 + x3)) * ((x1 + x4) * (x2 + x3)) -
    (x1 * (x2 + x3 + x4)) * (x1 * (x2 + x3 + x4)) -
    (x2 * (x1 + x3 + x4)) * (x2 * (x1 + x3 + x4)) -
    (x3 * (x1 + x2 + x4)) * (x3 * (x1 + x2 + x4)) -
    (x4 * (x1 + x2 + x3)) * (x4 * (x1 + x2 + x3)) =
      12 * x1 * x2 * x3 * x4 := by
  let u12 : Int := x1 * x2
  let u13 : Int := x1 * x3
  let u14 : Int := x1 * x4
  let u23 : Int := x2 * x3
  let u24 : Int := x2 * x4
  let u34 : Int := x3 * x4
  have h12 : (x1 + x2) * (x3 + x4) = u13 + u14 + u23 + u24 := by
    simp only [u13, u14, u23, u24, Int.add_mul, Int.mul_add]; omega
  have h13 : (x1 + x3) * (x2 + x4) = u12 + u14 + u23 + u34 := by
    simp only [u12, u14, u23, u34, Int.add_mul, Int.mul_add]
    have h : x3 * x2 = x2 * x3 := Int.mul_comm _ _
    omega
  have h14 : (x1 + x4) * (x2 + x3) = u12 + u13 + u24 + u34 := by
    simp only [u12, u13, u24, u34, Int.add_mul, Int.mul_add]
    have hc1 : x4 * x2 = x2 * x4 := Int.mul_comm _ _
    have hc2 : x4 * x3 = x3 * x4 := Int.mul_comm _ _
    omega
  have hp1 : x1 * (x2 + x3 + x4) = u12 + u13 + u14 := by
    simp only [u12, u13, u14, Int.mul_add]
  have hp2 : x2 * (x1 + x3 + x4) = u12 + u23 + u24 := by
    simp only [u12, u23, u24, Int.mul_add]
    have h : x2 * x1 = x1 * x2 := Int.mul_comm _ _
    omega
  have hp3 : x3 * (x1 + x2 + x4) = u13 + u23 + u34 := by
    simp only [u13, u23, u34, Int.mul_add]
    have hc1 : x3 * x1 = x1 * x3 := Int.mul_comm _ _
    have hc2 : x3 * x2 = x2 * x3 := Int.mul_comm _ _
    omega
  have hp4 : x4 * (x1 + x2 + x3) = u14 + u24 + u34 := by
    simp only [u14, u24, u34, Int.mul_add]
    have hc1 : x4 * x1 = x1 * x4 := Int.mul_comm _ _
    have hc2 : x4 * x2 = x2 * x4 := Int.mul_comm _ _
    have hc3 : x4 * x3 = x3 * x4 := Int.mul_comm _ _
    omega
  rw [h12, h13, h14, hp1, hp2, hp3, hp4]
  rw [sq_lin4_minus_lin3 u12 u13 u14 u23 u24 u34]
  have e1 : u12 * u34 = x1 * x2 * x3 * x4 := by
    simp only [u12, u34, Int.mul_assoc]
  have e2 : u13 * u24 = x1 * x2 * x3 * x4 := by
    simp only [u13, u24]
    rw [Int.mul_assoc, Int.mul_left_comm x3 x2 x4, ← Int.mul_assoc, ← Int.mul_assoc]
  have e3 : u14 * u23 = x1 * x2 * x3 * x4 := by
    simp only [u14, u23]
    rw [Int.mul_assoc, Int.mul_comm x4 (x2 * x3), ← Int.mul_assoc, ← Int.mul_assoc]
  have h12eq : 12 * x1 * x2 * x3 * x4 = 12 * (x1 * x2 * x3 * x4) := by
    simp only [Int.mul_assoc]
  rw [e1, e2, e3, h12eq]
  omega

private theorem uniqueness_from_fCurves (n : Nat) (hn : 4 ≤ n) (D : SymDivisor n)
    (hZero : ∀ a1 a2 a3 a4 : Nat,
      1 ≤ a1 → 1 ≤ a2 → 1 ≤ a3 → 1 ≤ a4 → a1 + a2 + a3 + a4 = n →
      fCurveInt n D a1 a2 a3 a4 = 0) :
    ∀ k, k ≤ n → D.coeff k = 0 := by
  have hStep : ∀ k, 2 ≤ k → k + 2 ≤ n →
      D.coeff (k + 1) = 2 * D.coeff k - D.coeff (k - 1) + D.coeff 2 := by
    intro k hk1 hk2
    have hf := hZero 1 1 (k - 1) (n - k - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
    unfold fCurveInt at hf
    have h11 : (1 + 1 : Nat) = 2 := rfl
    have h1 : 1 + (k - 1) = k := by omega
    have h2 : 1 + (n - k - 1) = n - k := by omega
    have hs1 : D.coeff (n - k) = D.coeff k := D.coeff_symm k (by omega)
    have hs2 : D.coeff (n - k - 1) = D.coeff (k + 1) := by
      have heq : n - k - 1 = n - (k + 1) := by omega
      rw [heq]
      exact D.coeff_symm (k + 1) (by omega)
    rw [h11, h1, h2, hs1, hs2, D.coeff_one] at hf
    omega
  have hQuad : ∀ k, 1 ≤ k → k + 1 ≤ n →
      2 * D.coeff k = D.coeff 2 * ((k : Int) * ((k : Int) - 1)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk1 hk2
      have hcases : k = 1 ∨ k = 2 ∨ 3 ≤ k := by omega
      rcases hcases with rfl | rfl | hk3
      · simp [D.coeff_one]
      · omega
      · have hm1 := ih (k - 1) (by omega) (by omega) (by omega)
        have hm2 := ih (k - 2) (by omega) (by omega) (by omega)
        have hs := hStep (k - 1) (by omega) (by omega)
        have hk_eq : k - 1 + 1 = k := by omega
        have hk_sub : k - 1 - 1 = k - 2 := by omega
        rw [hk_eq, hk_sub] at hs
        have hcast1 : ((k - 1 : Nat) : Int) = (k : Int) - 1 := by omega
        have hcast2 : ((k - 2 : Nat) : Int) = (k : Int) - 2 := by omega
        rw [hcast1] at hm1
        rw [hcast2] at hm2
        have hpoly : 2 * (((k : Int) - 1) * ((k : Int) - 1 - 1)) -
            ((k : Int) - 2) * ((k : Int) - 2 - 1) + 2 = (k : Int) * ((k : Int) - 1) := by
          have h1 : (k : Int) - 1 - 1 = (k : Int) - 2 := by omega
          have h2 : (k : Int) - 2 - 1 = (k : Int) - 3 := by omega
          rw [h1, h2]
          simp only [Int.mul_sub, Int.sub_mul, Int.mul_one]
          omega
        have halg : 2 * (D.coeff 2 * (((k : Int) - 1) * ((k : Int) - 1 - 1))) -
            D.coeff 2 * (((k : Int) - 2) * ((k : Int) - 2 - 1)) + 2 * D.coeff 2 =
            D.coeff 2 * ((k : Int) * ((k : Int) - 1)) := by
          rw [← hpoly, Int.mul_add (D.coeff 2), Int.mul_sub (D.coeff 2), Int.mul_comm (D.coeff 2) 2]
          have h2c : D.coeff 2 * (2 * (((k : Int) - 1) * ((k : Int) - 1 - 1))) =
              2 * (D.coeff 2 * (((k : Int) - 1) * ((k : Int) - 1 - 1))) := by
            rw [← Int.mul_assoc, Int.mul_comm (D.coeff 2) 2, Int.mul_assoc]
          rw [h2c]
        omega
  have hN1 := hQuad (n - 1) (by omega) (by omega)
  have hDn1 : D.coeff (n - 1) = 0 := by
    rw [D.coeff_symm 1 (by omega), D.coeff_one]
  rw [hDn1] at hN1
  have hcast : ((n - 1 : Nat) : Int) = (n : Int) - 1 := by omega
  rw [hcast] at hN1
  have hProdPos : 0 < ((n : Int) - 1) * ((n : Int) - 1 - 1) :=
    Int.mul_pos (by omega) (by omega)
  have hD2 : D.coeff 2 = 0 := by
    have hmul : D.coeff 2 * (((n : Int) - 1) * ((n : Int) - 1 - 1)) = 0 := by omega
    rcases Int.mul_eq_zero.mp hmul with hz | hpos
    · exact hz
    · omega
  intro k hk
  have hcases : k = 0 ∨ k = n ∨ (1 ≤ k ∧ k + 1 ≤ n) := by omega
  rcases hcases with hk0 | hkn | ⟨hk1, hk2⟩
  · subst hk0; exact D.coeff_zero
  · rw [hkn]
    have h0 := D.coeff_symm 0 (by omega)
    simp only [Nat.sub_zero, D.coeff_zero] at h0
    exact h0
  · have hqk := hQuad k hk1 hk2
    rw [hD2] at hqk
    simp only [Int.zero_mul] at hqk
    omega

private theorem git_coeff_decomp (n k : Nat) (hk : k ≤ n) :
    (kapranovGIT n).coeff k =
      ((n : Int) - 1) * ((min k (n - k) : Nat) : Int) - (k : Int) * ((n - k : Nat) : Int) := by
  unfold kapranovGIT
  dsimp only
  rw [if_pos hk]
  have hcases : k ≤ n - k ∨ n - k < k := by omega
  rcases hcases with hle | hlt
  · have hmin : min k (n - k) = k := Nat.min_eq_left hle
    rw [hmin]
    have hcast : ((n - k : Nat) : Int) = (n : Int) - (k : Int) := by omega
    rw [hcast, Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.mul_one, Int.one_mul]
    have hc : (n : Int) * (k : Int) = (k : Int) * (n : Int) := Int.mul_comm _ _
    omega
  · have hmin : min k (n - k) = n - k := Nat.min_eq_right (by omega)
    rw [hmin]
    have hcast : ((n - k : Nat) : Int) = (n : Int) - (k : Int) := by omega
    rw [hcast]
    simp only [Int.mul_sub, Int.sub_mul, Int.mul_one, Int.one_mul]
    have hc : (n : Int) * (k : Int) = (k : Int) * (n : Int) := Int.mul_comm _ _
    omega

private def minFInt (a1 a2 a3 a4 : Nat) : Int :=
  let n := a1 + a2 + a3 + a4
  ((min (a1 + a2) (n - (a1 + a2)) : Nat) : Int) +
  ((min (a1 + a3) (n - (a1 + a3)) : Nat) : Int) +
  ((min (a1 + a4) (n - (a1 + a4)) : Nat) : Int) -
  ((min a1 (n - a1) : Nat) : Int) -
  ((min a2 (n - a2) : Nat) : Int) -
  ((min a3 (n - a3) : Nat) : Int) -
  ((min a4 (n - a4) : Nat) : Int)

private theorem minFInt_swap12 (a1 a2 a3 a4 : Nat) :
    minFInt a1 a2 a3 a4 = minFInt a2 a1 a3 a4 := by
  unfold minFInt
  dsimp only
  have h1 : a2 + a1 + a3 + a4 = a1 + a2 + a3 + a4 := by omega
  have h2 : a2 + a1 = a1 + a2 := by omega
  have h3 : min (a1 + a3) (a1 + a2 + a3 + a4 - (a1 + a3)) =
      min (a2 + a4) (a1 + a2 + a3 + a4 - (a2 + a4)) := by omega
  have h4 : min (a1 + a4) (a1 + a2 + a3 + a4 - (a1 + a4)) =
      min (a2 + a3) (a1 + a2 + a3 + a4 - (a2 + a3)) := by omega
  rw [h1, h2, h3, h4]
  omega

private theorem minFInt_swap23 (a1 a2 a3 a4 : Nat) :
    minFInt a1 a2 a3 a4 = minFInt a1 a3 a2 a4 := by
  unfold minFInt
  dsimp only
  have h1 : a1 + a3 + a2 + a4 = a1 + a2 + a3 + a4 := by omega
  rw [h1]
  omega

private theorem minFInt_swap34 (a1 a2 a3 a4 : Nat) :
    minFInt a1 a2 a3 a4 = minFInt a1 a2 a4 a3 := by
  unfold minFInt
  dsimp only
  have h1 : a1 + a2 + a4 + a3 = a1 + a2 + a3 + a4 := by omega
  rw [h1]
  omega

private theorem minFInt_sorted (a1 a2 a3 a4 : Nat)
    (h12 : a1 ≤ a2) (h23 : a2 ≤ a3) (h34 : a3 ≤ a4) :
    let n := a1 + a2 + a3 + a4
    (n ≤ 2 * a4 → minFInt a1 a2 a3 a4 = 0) ∧
    (2 * a4 < n → minFInt a1 a2 a3 a4 = ((min (2 * a1) (n - 2 * a4) : Nat) : Int)) := by
  unfold minFInt
  dsimp only
  have hm1 : min a1 (a1 + a2 + a3 + a4 - a1) = a1 := by omega
  have hm2 : min a2 (a1 + a2 + a3 + a4 - a2) = a2 := by omega
  have hm3 : min a3 (a1 + a2 + a3 + a4 - a3) = a3 := by omega
  have hm12 : min (a1 + a2) (a1 + a2 + a3 + a4 - (a1 + a2)) = a1 + a2 := by omega
  have hm13 : min (a1 + a3) (a1 + a2 + a3 + a4 - (a1 + a3)) = a1 + a3 := by omega
  rw [hm1, hm2, hm3, hm12, hm13]
  constructor
  · intro hge
    have hm4 : min a4 (a1 + a2 + a3 + a4 - a4) = a1 + a2 + a3 := by omega
    have hm14 : min (a1 + a4) (a1 + a2 + a3 + a4 - (a1 + a4)) = a2 + a3 := by omega
    rw [hm4, hm14]
    omega
  · intro hlt
    have hm4 : min a4 (a1 + a2 + a3 + a4 - a4) = a4 := by omega
    rw [hm4]
    have hcases : a1 + a4 ≤ a2 + a3 ∨ a2 + a3 < a1 + a4 := by omega
    rcases hcases with hle | hgt
    · have hm14 : min (a1 + a4) (a1 + a2 + a3 + a4 - (a1 + a4)) = a1 + a4 := by omega
      have hmin : min (2 * a1) (a1 + a2 + a3 + a4 - 2 * a4) = 2 * a1 := by omega
      rw [hm14, hmin]
      omega
    · have hm14 : min (a1 + a4) (a1 + a2 + a3 + a4 - (a1 + a4)) = a2 + a3 := by omega
      have hmin : min (2 * a1) (a1 + a2 + a3 + a4 - 2 * a4) = a1 + a2 + a3 + a4 - 2 * a4 := by
        omega
      rw [hm14, hmin]
      omega

private theorem minFInt_general_aux (a1 a2 a3 a4 : Nat) :
    (a1 + a2 + a3 + a4 ≤ 2 * max4 a1 a2 a3 a4 → minFInt a1 a2 a3 a4 = 0) ∧
    (2 * max4 a1 a2 a3 a4 < a1 + a2 + a3 + a4 →
      minFInt a1 a2 a3 a4 =
        ((min (2 * min4 a1 a2 a3 a4) (a1 + a2 + a3 + a4 - 2 * max4 a1 a2 a3 a4) : Nat) : Int)) := by
  have hStep1 : ∀ b1 b2 b3 b4 : Nat, b1 ≤ b2 → b3 ≤ b4 →
      (b1 + b2 + b3 + b4 ≤ 2 * max4 b1 b2 b3 b4 → minFInt b1 b2 b3 b4 = 0) ∧
      (2 * max4 b1 b2 b3 b4 < b1 + b2 + b3 + b4 →
        minFInt b1 b2 b3 b4 =
          ((min (2 * min4 b1 b2 b3 b4) (b1 + b2 + b3 + b4 - 2 * max4 b1 b2 b3 b4) : Nat) : Int)) := by
    intro b1 b2 b3 b4 h12 h34
    have hStep2 : ∀ c1 c2 c3 c4 : Nat, c1 ≤ c2 → c1 ≤ c3 → c3 ≤ c4 →
        (c1 + c2 + c3 + c4 ≤ 2 * max4 c1 c2 c3 c4 → minFInt c1 c2 c3 c4 = 0) ∧
        (2 * max4 c1 c2 c3 c4 < c1 + c2 + c3 + c4 →
          minFInt c1 c2 c3 c4 =
            ((min (2 * min4 c1 c2 c3 c4) (c1 + c2 + c3 + c4 - 2 * max4 c1 c2 c3 c4) : Nat) : Int)) := by
      intro c1 c2 c3 c4 hc12 hc13 hc34
      have hStep3 : ∀ d1 d2 d3 d4 : Nat, d1 ≤ d2 → d2 ≤ d3 → d1 ≤ d4 → d2 ≤ d4 → d3 ≤ d4 →
          (d1 + d2 + d3 + d4 ≤ 2 * max4 d1 d2 d3 d4 → minFInt d1 d2 d3 d4 = 0) ∧
          (2 * max4 d1 d2 d3 d4 < d1 + d2 + d3 + d4 →
            minFInt d1 d2 d3 d4 =
              ((min (2 * min4 d1 d2 d3 d4) (d1 + d2 + d3 + d4 - 2 * max4 d1 d2 d3 d4) : Nat) : Int)) := by
        intro d1 d2 d3 d4 hd12 hd23 hd14 hd24 hd34
        have hs := minFInt_sorted d1 d2 d3 d4 hd12 hd23 hd34
        have hmin : min4 d1 d2 d3 d4 = d1 := by unfold min4; omega
        have hmax : max4 d1 d2 d3 d4 = d4 := by unfold max4; omega
        rw [hmin, hmax]
        exact hs
      have h23 : c2 ≤ c3 ∨ c3 < c2 := by omega
      rcases h23 with hle23 | hlt23
      · exact hStep3 c1 c2 c3 c4 hc12 hle23 (by omega) (by omega) hc34
      · have h24 : c2 ≤ c4 ∨ c4 < c2 := by omega
        rcases h24 with hle24 | hlt24
        · rw [minFInt_swap23 c1 c2 c3 c4]
          have hsum : c1 + c2 + c3 + c4 = c1 + c3 + c2 + c4 := by omega
          have hmin : min4 c1 c2 c3 c4 = min4 c1 c3 c2 c4 := by unfold min4; omega
          have hmax : max4 c1 c2 c3 c4 = max4 c1 c3 c2 c4 := by unfold max4; omega
          rw [hsum, hmin, hmax]
          exact hStep3 c1 c3 c2 c4 hc13 (by omega) (by omega) (by omega) hle24
        · rw [minFInt_swap23 c1 c2 c3 c4, minFInt_swap34 c1 c3 c2 c4]
          have hsum : c1 + c2 + c3 + c4 = c1 + c3 + c4 + c2 := by omega
          have hmin : min4 c1 c2 c3 c4 = min4 c1 c3 c4 c2 := by unfold min4; omega
          have hmax : max4 c1 c2 c3 c4 = max4 c1 c3 c4 c2 := by unfold max4; omega
          rw [hsum, hmin, hmax]
          exact hStep3 c1 c3 c4 c2 hc13 hc34 hc12 (by omega) (by omega)
    have h13 : b1 ≤ b3 ∨ b3 < b1 := by omega
    rcases h13 with hle13 | hlt13
    · exact hStep2 b1 b2 b3 b4 h12 hle13 h34
    · rw [minFInt_swap12 b1 b2 b3 b4, minFInt_swap23 b2 b1 b3 b4,
          minFInt_swap12 b2 b3 b1 b4, minFInt_swap23 b3 b2 b1 b4,
          minFInt_swap34 b3 b1 b2 b4]
      have hsum : b1 + b2 + b3 + b4 = b3 + b1 + b4 + b2 := by omega
      have hmin : min4 b1 b2 b3 b4 = min4 b3 b1 b4 b2 := by unfold min4; omega
      have hmax : max4 b1 b2 b3 b4 = max4 b3 b1 b4 b2 := by unfold max4; omega
      rw [hsum, hmin, hmax]
      -- Swap (b3, b1, b4, b2) -> (b3, b4, b1, b2) via swap23
      rw [minFInt_swap23 b3 b1 b4 b2]
      have hsum2 : b3 + b1 + b4 + b2 = b3 + b4 + b1 + b2 := by omega
      have hmin2 : min4 b3 b1 b4 b2 = min4 b3 b4 b1 b2 := by unfold min4; omega
      have hmax2 : max4 b3 b1 b4 b2 = max4 b3 b4 b1 b2 := by unfold max4; omega
      rw [hsum2, hmin2, hmax2]
      exact hStep2 b3 b4 b1 b2 h34 (by omega) h12
  have h12 : a1 ≤ a2 ∨ a2 < a1 := by omega
  have h34 : a3 ≤ a4 ∨ a4 < a3 := by omega
  rcases h12 with hle12 | hlt12 <;> rcases h34 with hle34 | hlt34
  · exact hStep1 a1 a2 a3 a4 hle12 hle34
  · rw [minFInt_swap34 a1 a2 a3 a4]
    have hsum : a1 + a2 + a3 + a4 = a1 + a2 + a4 + a3 := by omega
    have hmin : min4 a1 a2 a3 a4 = min4 a1 a2 a4 a3 := by unfold min4; omega
    have hmax : max4 a1 a2 a3 a4 = max4 a1 a2 a4 a3 := by unfold max4; omega
    rw [hsum, hmin, hmax]
    exact hStep1 a1 a2 a4 a3 hle12 (by omega)
  · rw [minFInt_swap12 a1 a2 a3 a4]
    have hsum : a1 + a2 + a3 + a4 = a2 + a1 + a3 + a4 := by omega
    have hmin : min4 a1 a2 a3 a4 = min4 a2 a1 a3 a4 := by unfold min4; omega
    have hmax : max4 a1 a2 a3 a4 = max4 a2 a1 a3 a4 := by unfold max4; omega
    rw [hsum, hmin, hmax]
    exact hStep1 a2 a1 a3 a4 (by omega) hle34
  · rw [minFInt_swap12 a1 a2 a3 a4, minFInt_swap34 a2 a1 a3 a4]
    have hsum : a1 + a2 + a3 + a4 = a2 + a1 + a4 + a3 := by omega
    have hmin : min4 a1 a2 a3 a4 = min4 a2 a1 a4 a3 := by unfold min4; omega
    have hmax : max4 a1 a2 a3 a4 = max4 a2 a1 a4 a3 := by unfold max4; omega
    rw [hsum, hmin, hmax]
    exact hStep1 a2 a1 a4 a3 (by omega) (by omega)

private theorem kapranovGIT_spec (n : Nat) (hn : 4 ≤ n) :
    (∀ a1 a2 a3 a4 : Nat,
      1 ≤ a1 → 1 ≤ a2 → 1 ≤ a3 → 1 ≤ a4 → a1 + a2 + a3 + a4 = n →
      (n ≤ 2 * max4 a1 a2 a3 a4 → fCurveInt n (kapranovGIT n) a1 a2 a3 a4 = 0) ∧
      (2 * max4 a1 a2 a3 a4 < n →
        fCurveInt n (kapranovGIT n) a1 a2 a3 a4 =
          ((n : Int) - 1) *
            ((min (2 * min4 a1 a2 a3 a4) (n - 2 * max4 a1 a2 a3 a4) : Nat) : Int))) ∧
    isFNef n (kapranovGIT n) ∧
    (isFAmple n (kapranovGIT n) ↔ n = 4 ∨ n = 5) := by
  have hFormula : ∀ a1 a2 a3 a4 : Nat,
      1 ≤ a1 → 1 ≤ a2 → 1 ≤ a3 → 1 ≤ a4 → a1 + a2 + a3 + a4 = n →
      fCurveInt n (kapranovGIT n) a1 a2 a3 a4 = ((n : Int) - 1) * minFInt a1 a2 a3 a4 := by
    intro a1 a2 a3 a4 _ _ _ _ hsum
    unfold fCurveInt minFInt
    rw [hsum,
        git_coeff_decomp n (a1 + a2) (by omega),
        git_coeff_decomp n (a1 + a3) (by omega),
        git_coeff_decomp n (a1 + a4) (by omega),
        git_coeff_decomp n a1 (by omega),
        git_coeff_decomp n a2 (by omega),
        git_coeff_decomp n a3 (by omega),
        git_coeff_decomp n a4 (by omega)]
    have hq := quad_fInt_zero (a1 : Int) (a2 : Int) (a3 : Int) (a4 : Int)
    have s12 : ((n - (a1 + a2) : Nat) : Int) = (a3 : Int) + (a4 : Int) := by omega
    have s13 : ((n - (a1 + a3) : Nat) : Int) = (a2 : Int) + (a4 : Int) := by omega
    have s14 : ((n - (a1 + a4) : Nat) : Int) = (a2 : Int) + (a3 : Int) := by omega
    have s1 : ((n - a1 : Nat) : Int) = (a2 : Int) + (a3 : Int) + (a4 : Int) := by omega
    have s2 : ((n - a2 : Nat) : Int) = (a1 : Int) + (a3 : Int) + (a4 : Int) := by omega
    have s3 : ((n - a3 : Nat) : Int) = (a1 : Int) + (a2 : Int) + (a4 : Int) := by omega
    have s4 : ((n - a4 : Nat) : Int) = (a1 : Int) + (a2 : Int) + (a3 : Int) := by omega
    rw [s12, s13, s14, s1, s2, s3, s4]
    simp only [Int.natCast_add]
    have hdist : ((n : Int) - 1) *
        (((min (a1 + a2) (n - (a1 + a2)) : Nat) : Int) +
         ((min (a1 + a3) (n - (a1 + a3)) : Nat) : Int) +
         ((min (a1 + a4) (n - (a1 + a4)) : Nat) : Int) -
         ((min a1 (n - a1) : Nat) : Int) -
         ((min a2 (n - a2) : Nat) : Int) -
         ((min a3 (n - a3) : Nat) : Int) -
         ((min a4 (n - a4) : Nat) : Int)) =
        ((n : Int) - 1) * ((min (a1 + a2) (n - (a1 + a2)) : Nat) : Int) +
        ((n : Int) - 1) * ((min (a1 + a3) (n - (a1 + a3)) : Nat) : Int) +
        ((n : Int) - 1) * ((min (a1 + a4) (n - (a1 + a4)) : Nat) : Int) -
        ((n : Int) - 1) * ((min a1 (n - a1) : Nat) : Int) -
        ((n : Int) - 1) * ((min a2 (n - a2) : Nat) : Int) -
        ((n : Int) - 1) * ((min a3 (n - a3) : Nat) : Int) -
        ((n : Int) - 1) * ((min a4 (n - a4) : Nat) : Int) := by
      simp only [Int.mul_sub, Int.mul_add]
    rw [hdist]
    omega
  have hMain : ∀ a1 a2 a3 a4 : Nat,
      1 ≤ a1 → 1 ≤ a2 → 1 ≤ a3 → 1 ≤ a4 → a1 + a2 + a3 + a4 = n →
      (n ≤ 2 * max4 a1 a2 a3 a4 → fCurveInt n (kapranovGIT n) a1 a2 a3 a4 = 0) ∧
      (2 * max4 a1 a2 a3 a4 < n →
        fCurveInt n (kapranovGIT n) a1 a2 a3 a4 =
          ((n : Int) - 1) *
            ((min (2 * min4 a1 a2 a3 a4) (n - 2 * max4 a1 a2 a3 a4) : Nat) : Int)) := by
    intro a1 a2 a3 a4 h1 h2 h3 h4 hsum
    rw [hFormula a1 a2 a3 a4 h1 h2 h3 h4 hsum]
    have hg := minFInt_general_aux a1 a2 a3 a4
    rw [hsum] at hg
    constructor
    · intro hge
      rw [hg.1 hge, Int.mul_zero]
    · intro hlt
      rw [hg.2 hlt]
  have hNef : isFNef n (kapranovGIT n) := by
    intro a1 a2 a3 a4 h1 h2 h3 h4 hsum
    have hpair := hMain a1 a2 a3 a4 h1 h2 h3 h4 hsum
    have hcases : n ≤ 2 * max4 a1 a2 a3 a4 ∨ 2 * max4 a1 a2 a3 a4 < n := by omega
    rcases hcases with hge | hlt
    · rw [hpair.1 hge]; decide
    · rw [hpair.2 hlt]
      exact Int.mul_nonneg (by omega) (by omega)
  refine ⟨hMain, hNef, ?_⟩
  constructor
  · intro hAmple
    have hcases : n = 4 ∨ n = 5 ∨ 6 ≤ n := by omega
    rcases hcases with h4 | h5 | h6
    · exact Or.inl h4
    · exact Or.inr h5
    · have hpos := hAmple 1 1 1 (n - 3) (by omega) (by omega) (by omega) (by omega) (by omega)
      have hz := (hMain 1 1 1 (n - 3) (by omega) (by omega) (by omega) (by omega) (by omega)).1 (by
        unfold max4; omega)
      omega
  · intro h45 a1 a2 a3 a4 h1 h2 h3 h4 hsum
    have hlt : 2 * max4 a1 a2 a3 a4 < n := by
      unfold max4; omega
    rw [(hMain a1 a2 a3 a4 h1 h2 h3 h4 hsum).2 hlt]
    have hpos2 : 0 < ((min (2 * min4 a1 a2 a3 a4) (n - 2 * max4 a1 a2 a3 a4) : Nat) : Int) := by
      unfold min4 max4; omega
    exact Int.mul_pos (by omega) hpos2

private theorem psi_coeff_decomp (n k : Nat) (hk1 : 1 ≤ k) (hk2 : k + 2 ≤ n) :
    (kapranovPsi n).coeff k =
      (k : Int) * ((n - k : Nat) : Int) - (if k = 1 then (n : Int) - 1 else 0) := by
  unfold kapranovPsi
  have hcases : k = 1 ∨ 2 ≤ k := by omega
  rcases hcases with rfl | hk2'
  · have hcast : ((n - 1 : Nat) : Int) = (n : Int) - 1 := by omega
    simp [hcast]
  · have hne : k ≠ 1 := by omega
    have hcond : 2 ≤ k ∧ k + 2 ≤ n := ⟨hk2', hk2⟩
    simp [hcond, hne]

private theorem kapranovPsi_spec (n : Nat) (hn : 4 ≤ n) :
    (∀ a1 a2 a3 a4 : Nat,
      1 ≤ a1 → 1 ≤ a2 → 1 ≤ a3 → 1 ≤ a4 → a1 + a2 + a3 + a4 = n →
      fCurveInt n (kapranovPsi n) a1 a2 a3 a4 =
        ((n : Int) - 1) * countOnes a1 a2 a3 a4) ∧
    isFNef n (kapranovPsi n) ∧
    (isFAmple n (kapranovPsi n) ↔ n ≤ 7) := by
  have hMain : ∀ a1 a2 a3 a4 : Nat,
      1 ≤ a1 → 1 ≤ a2 → 1 ≤ a3 → 1 ≤ a4 → a1 + a2 + a3 + a4 = n →
      fCurveInt n (kapranovPsi n) a1 a2 a3 a4 =
        ((n : Int) - 1) * countOnes a1 a2 a3 a4 := by
    intro a1 a2 a3 a4 h1 h2 h3 h4 hsum
    unfold fCurveInt countOnes
    rw [psi_coeff_decomp n (a1 + a2) (by omega) (by omega),
        psi_coeff_decomp n (a1 + a3) (by omega) (by omega),
        psi_coeff_decomp n (a1 + a4) (by omega) (by omega),
        psi_coeff_decomp n a1 (by omega) (by omega),
        psi_coeff_decomp n a2 (by omega) (by omega),
        psi_coeff_decomp n a3 (by omega) (by omega),
        psi_coeff_decomp n a4 (by omega) (by omega)]
    have hne12 : a1 + a2 ≠ 1 := by omega
    have hne13 : a1 + a3 ≠ 1 := by omega
    have hne14 : a1 + a4 ≠ 1 := by omega
    simp only [hne12, hne13, hne14, ↓reduceIte, Int.sub_zero]
    have hq := quad_fInt_zero (a1 : Int) (a2 : Int) (a3 : Int) (a4 : Int)
    have s12 : ((n - (a1 + a2) : Nat) : Int) = (a3 : Int) + (a4 : Int) := by omega
    have s13 : ((n - (a1 + a3) : Nat) : Int) = (a2 : Int) + (a4 : Int) := by omega
    have s14 : ((n - (a1 + a4) : Nat) : Int) = (a2 : Int) + (a3 : Int) := by omega
    have s1 : ((n - a1 : Nat) : Int) = (a2 : Int) + (a3 : Int) + (a4 : Int) := by omega
    have s2 : ((n - a2 : Nat) : Int) = (a1 : Int) + (a3 : Int) + (a4 : Int) := by omega
    have s3 : ((n - a3 : Nat) : Int) = (a1 : Int) + (a2 : Int) + (a4 : Int) := by omega
    have s4 : ((n - a4 : Nat) : Int) = (a1 : Int) + (a2 : Int) + (a3 : Int) := by omega
    rw [s12, s13, s14, s1, s2, s3, s4]
    simp only [Int.natCast_add]
    have hdist : ((n : Int) - 1) *
        ((if a1 = 1 then (1 : Int) else 0) + (if a2 = 1 then 1 else 0) +
         (if a3 = 1 then 1 else 0) + (if a4 = 1 then 1 else 0)) =
        (if a1 = 1 then (n : Int) - 1 else 0) + (if a2 = 1 then (n : Int) - 1 else 0) +
        (if a3 = 1 then (n : Int) - 1 else 0) + (if a4 = 1 then (n : Int) - 1 else 0) := by
      simp only [Int.mul_add]
      split <;> split <;> split <;> split <;> simp
    rw [hdist]
    omega
  have hNef : isFNef n (kapranovPsi n) := by
    intro a1 a2 a3 a4 h1 h2 h3 h4 hsum
    rw [hMain a1 a2 a3 a4 h1 h2 h3 h4 hsum]
    have hc : 0 ≤ countOnes a1 a2 a3 a4 := by
      unfold countOnes; split <;> split <;> split <;> split <;> omega
    exact Int.mul_nonneg (by omega) hc
  refine ⟨hMain, hNef, ?_⟩
  constructor
  · intro hAmple
    have hcases : n ≤ 7 ∨ 8 ≤ n := by omega
    rcases hcases with hle | hge
    · exact hle
    · have hpos := hAmple 2 2 2 (n - 6) (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [hMain 2 2 2 (n - 6) (by omega) (by omega) (by omega) (by omega) (by omega)] at hpos
      have hc : countOnes 2 2 2 (n - 6) = 0 := by
        unfold countOnes
        have hne : n - 6 ≠ 1 := by omega
        simp [hne]
      rw [hc, Int.mul_zero] at hpos
      omega
  · intro hle a1 a2 a3 a4 h1 h2 h3 h4 hsum
    rw [hMain a1 a2 a3 a4 h1 h2 h3 h4 hsum]
    have hc : 0 < countOnes a1 a2 a3 a4 := by
      unfold countOnes
      have hone : a1 = 1 ∨ a2 = 1 ∨ a3 = 1 ∨ a4 = 1 := by omega
      split <;> split <;> split <;> split <;> omega
    exact Int.mul_pos (by omega) hc

private theorem kapranovChow_spec (n : Nat) (_hn : 4 ≤ n) :
    (∀ a1 a2 a3 a4 : Nat,
      1 ≤ a1 → 1 ≤ a2 → 1 ≤ a3 → 1 ≤ a4 → a1 + a2 + a3 + a4 = n →
      fCurveInt n (kapranovChow n) a1 a2 a3 a4 =
        12 * (a1 : Int) * (a2 : Int) * (a3 : Int) * (a4 : Int)) ∧
    (∀ k, 2 ≤ k → k + 2 ≤ n → 0 < (kapranovChow n).coeff k) ∧
    isFAmple n (kapranovChow n) := by
  have hMain : ∀ a1 a2 a3 a4 : Nat,
      1 ≤ a1 → 1 ≤ a2 → 1 ≤ a3 → 1 ≤ a4 → a1 + a2 + a3 + a4 = n →
      fCurveInt n (kapranovChow n) a1 a2 a3 a4 =
        12 * (a1 : Int) * (a2 : Int) * (a3 : Int) * (a4 : Int) := by
    intro a1 a2 a3 a4 h1 h2 h3 h4 hsum
    unfold fCurveInt kapranovChow
    dsimp only
    have c12 : 1 ≤ a1 + a2 ∧ a1 + a2 + 1 ≤ n := by omega
    have c13 : 1 ≤ a1 + a3 ∧ a1 + a3 + 1 ≤ n := by omega
    have c14 : 1 ≤ a1 + a4 ∧ a1 + a4 + 1 ≤ n := by omega
    have c1 : 1 ≤ a1 ∧ a1 + 1 ≤ n := by omega
    have c2 : 1 ≤ a2 ∧ a2 + 1 ≤ n := by omega
    have c3 : 1 ≤ a3 ∧ a3 + 1 ≤ n := by omega
    have c4 : 1 ≤ a4 ∧ a4 + 1 ≤ n := by omega
    rw [if_pos c12, if_pos c13, if_pos c14, if_pos c1, if_pos c2, if_pos c3, if_pos c4]
    have s12 : ((n - (a1 + a2) : Nat) : Int) = (a3 : Int) + (a4 : Int) := by omega
    have s13 : ((n - (a1 + a3) : Nat) : Int) = (a2 : Int) + (a4 : Int) := by omega
    have s14 : ((n - (a1 + a4) : Nat) : Int) = (a2 : Int) + (a3 : Int) := by omega
    have s1 : ((n - a1 : Nat) : Int) = (a2 : Int) + (a3 : Int) + (a4 : Int) := by omega
    have s2 : ((n - a2 : Nat) : Int) = (a1 : Int) + (a3 : Int) + (a4 : Int) := by omega
    have s3 : ((n - a3 : Nat) : Int) = (a1 : Int) + (a2 : Int) + (a4 : Int) := by omega
    have s4 : ((n - a4 : Nat) : Int) = (a1 : Int) + (a2 : Int) + (a3 : Int) := by omega
    rw [s12, s13, s14, s1, s2, s3, s4]
    simp only [Int.natCast_add]
    have hq := quad_fInt_zero (a1 : Int) (a2 : Int) (a3 : Int) (a4 : Int)
    have h4eq := quart_fInt_eq (a1 : Int) (a2 : Int) (a3 : Int) (a4 : Int)
    have hmul0 : ((a1 + a2) * (a3 + a4) + (a1 + a3) * (a2 + a4) + (a1 + a4) * (a2 + a3) -
        a1 * (a2 + a3 + a4) - a2 * (a1 + a3 + a4) -
        a3 * (a1 + a2 + a4) - a4 * (a1 + a2 + a3)) * ((n : Int) - 1) = 0 := by
      rw [hq, Int.zero_mul]
    repeat (first | rw [Int.sub_mul _ _ ((n : Int) - 1)] at hmul0 | rw [Int.add_mul _ _ ((n : Int) - 1)] at hmul0)
    have hexp : ∀ q : Int, q * (q - ((n : Int) - 1)) = q * q - q * ((n : Int) - 1) :=
      fun q => Int.mul_sub q q ((n : Int) - 1)
    rw [hexp, hexp, hexp, hexp, hexp, hexp, hexp]
    omega
  have hCoeffPos : ∀ k, 2 ≤ k → k + 2 ≤ n → 0 < (kapranovChow n).coeff k := by
    intro k hk1 hk2
    unfold kapranovChow
    dsimp only
    have hc : 1 ≤ k ∧ k + 1 ≤ n := by omega
    rw [if_pos hc]
    have hqPos : 0 < (k : Int) * ((n - k : Nat) : Int) :=
      Int.mul_pos (by omega) (by omega)
    have hdiff : (k : Int) * ((n - k : Nat) : Int) - ((n : Int) - 1) =
        ((k : Int) - 1) * (((n - k : Nat) : Int) - 1) := by
      have hcast : ((n - k : Nat) : Int) = (n : Int) - (k : Int) := by omega
      rw [hcast]
      simp only [Int.mul_sub, Int.sub_mul, Int.one_mul, Int.mul_one]
      omega
    rw [hdiff]
    exact Int.mul_pos hqPos (Int.mul_pos (by omega) (by omega))
  have hAmple : isFAmple n (kapranovChow n) := by
    intro a1 a2 a3 a4 h1 h2 h3 h4 hsum
    rw [hMain a1 a2 a3 a4 h1 h2 h3 h4 hsum]
    have p1 : 0 < 12 * (a1 : Int) := Int.mul_pos (by decide) (by omega)
    have p2 : 0 < 12 * (a1 : Int) * (a2 : Int) := Int.mul_pos p1 (by omega)
    have p3 : 0 < 12 * (a1 : Int) * (a2 : Int) * (a3 : Int) := Int.mul_pos p2 (by omega)
    exact Int.mul_pos p3 (by omega)
  exact ⟨hMain, hCoeffPos, hAmple⟩

private theorem polarization_cone_ample (n : Nat) (hn : 4 ≤ n)
    (c1 c2 c3 : Int) (hc1 : 0 < c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3) :
    isFAmple n (linCombDiv n c1 c2 c3 (kapranovChow n) (kapranovPsi n) (kapranovGIT n)) := by
  intro a1 a2 a3 a4 h1 h2 h3 h4 hsum
  have hLin : fCurveInt n
      (linCombDiv n c1 c2 c3 (kapranovChow n) (kapranovPsi n) (kapranovGIT n)) a1 a2 a3 a4 =
      c1 * fCurveInt n (kapranovChow n) a1 a2 a3 a4 +
      c2 * fCurveInt n (kapranovPsi n) a1 a2 a3 a4 +
      c3 * fCurveInt n (kapranovGIT n) a1 a2 a3 a4 := by
    unfold fCurveInt linCombDiv
    simp only [Int.mul_sub, Int.mul_add]
    omega
  rw [hLin]
  have hA := (kapranovChow_spec n hn).2.2 a1 a2 a3 a4 h1 h2 h3 h4 hsum
  have hN1 := (kapranovPsi_spec n hn).2.1 a1 a2 a3 a4 h1 h2 h3 h4 hsum
  have hN2 := (kapranovGIT_spec n hn).2.1 a1 a2 a3 a4 h1 h2 h3 h4 hsum
  have t1 : 0 < c1 * fCurveInt n (kapranovChow n) a1 a2 a3 a4 := Int.mul_pos hc1 hA
  have t2 : 0 ≤ c2 * fCurveInt n (kapranovPsi n) a1 a2 a3 a4 := Int.mul_nonneg hc2 hN1
  have t3 : 0 ≤ c3 * fCurveInt n (kapranovGIT n) a1 a2 a3 a4 := Int.mul_nonneg hc3 hN2
  omega

end OMA.P_mo_60700

theorem OMA.solution : type_of% @OMA.S_mo_60700.main :=
  ⟨OMA.P_mo_60700.uniqueness_from_fCurves,
   OMA.P_mo_60700.kapranovGIT_spec,
   OMA.P_mo_60700.kapranovPsi_spec,
   OMA.P_mo_60700.kapranovChow_spec,
   OMA.P_mo_60700.polarization_cone_ample⟩
