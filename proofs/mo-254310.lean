import OMAStatements.S_mo_254310

open OMA.S_mo_254310

/-!
# Proof of `mo-254310`: Strict Canonical Singularity with No Crepant Resolution

1. Multilinearity, alternating swap laws, permutation invariance of `|det4|`,
   and exact integer Cramer's rule for 4-dimensional simplicial cones.
2. Forward theorem: any singular Q-factorial 4-fold toric cone admitting a
   toric crepant resolution is canonical and not terminal.
3. Explicit isolated 4-fold counterexample `sigma5 = C^4 / (1/5)(1, 1, 1, 2)`:
   Q-factorial, isolated singularity, canonical, not terminal, unique interior
   crepant lattice point `u1 = (1, 1, 1, 2)`, no toric crepant resolution
   (obstructed by `p = (1, 1, 1, 1)`), and its crepant star subdivision into
   three smooth charts `tau0, tau1, tau2` plus the isolated Q-factorial
   terminal singularity `sigma2 = C^4 / (1/2)(1, 1, 1, 1)`.
-/

/-! ## Section 1: Multilinearity and alternating laws of `det4` -/

private theorem det2_swap (a00 a01 a10 a11 : Int) :
    det2 a10 a11 a00 a01 = - det2 a00 a01 a10 a11 := by
  unfold det2
  rw [Int.neg_sub, Int.mul_comm a10 a01, Int.mul_comm a11 a00]

private theorem det3_swap_12 (a0 a1 a2 b0 b1 b2 c0 c1 c2 : Int) :
    det3 a0 a1 a2 c0 c1 c2 b0 b1 b2 = - det3 a0 a1 a2 b0 b1 b2 c0 c1 c2 := by
  unfold det3
  rw [det2_swap b1 b2 c1 c2, det2_swap b0 b2 c0 c2, det2_swap b0 b1 c0 c1]
  rw [Int.mul_neg, Int.mul_neg, Int.mul_neg]
  omega

private theorem det3_swap_01 (a0 a1 a2 b0 b1 b2 c0 c1 c2 : Int) :
    det3 b0 b1 b2 a0 a1 a2 c0 c1 c2 = - det3 a0 a1 a2 b0 b1 b2 c0 c1 c2 := by
  unfold det3 det2
  have h1 : b0 * (a1 * c2 - a2 * c1) - b1 * (a0 * c2 - a2 * c0) + b2 * (a0 * c1 - a1 * c0) +
      (a0 * (b1 * c2 - b2 * c1) - a1 * (b0 * c2 - b2 * c0) + a2 * (b0 * c1 - b1 * c0)) = 0 := by
    rw [Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
    have t1 : b0 * (a1 * c2) = a1 * (b0 * c2) := by
      rw [← Int.mul_assoc, Int.mul_comm b0 a1, Int.mul_assoc]
    have t2 : b0 * (a2 * c1) = a2 * (b0 * c1) := by
      rw [← Int.mul_assoc, Int.mul_comm b0 a2, Int.mul_assoc]
    have t3 : b1 * (a0 * c2) = a0 * (b1 * c2) := by
      rw [← Int.mul_assoc, Int.mul_comm b1 a0, Int.mul_assoc]
    have t4 : b1 * (a2 * c0) = a2 * (b1 * c0) := by
      rw [← Int.mul_assoc, Int.mul_comm b1 a2, Int.mul_assoc]
    have t5 : b2 * (a0 * c1) = a0 * (b2 * c1) := by
      rw [← Int.mul_assoc, Int.mul_comm b2 a0, Int.mul_assoc]
    have t6 : b2 * (a1 * c0) = a1 * (b2 * c0) := by
      rw [← Int.mul_assoc, Int.mul_comm b2 a1, Int.mul_assoc]
    omega
  omega

private theorem det4_swap_12 (a b c d : Vec4) :
    det4 a c b d = - det4 a b c d := by
  unfold det4
  rw [det3_swap_01 b.x1 b.x2 b.x3 c.x1 c.x2 c.x3 d.x1 d.x2 d.x3,
      det3_swap_01 b.x0 b.x2 b.x3 c.x0 c.x2 c.x3 d.x0 d.x2 d.x3,
      det3_swap_01 b.x0 b.x1 b.x3 c.x0 c.x1 c.x3 d.x0 d.x1 d.x3,
      det3_swap_01 b.x0 b.x1 b.x2 c.x0 c.x1 c.x2 d.x0 d.x1 d.x2]
  rw [Int.mul_neg, Int.mul_neg, Int.mul_neg, Int.mul_neg]
  omega

private theorem det4_swap_23 (a b c d : Vec4) :
    det4 a b d c = - det4 a b c d := by
  unfold det4
  rw [det3_swap_12 b.x1 b.x2 b.x3 c.x1 c.x2 c.x3 d.x1 d.x2 d.x3,
      det3_swap_12 b.x0 b.x2 b.x3 c.x0 c.x2 c.x3 d.x0 d.x2 d.x3,
      det3_swap_12 b.x0 b.x1 b.x3 c.x0 c.x1 c.x3 d.x0 d.x1 d.x3,
      det3_swap_12 b.x0 b.x1 b.x2 c.x0 c.x1 c.x2 d.x0 d.x1 d.x2]
  rw [Int.mul_neg, Int.mul_neg, Int.mul_neg, Int.mul_neg]
  omega

private theorem det4_swap_01 (a b c d : Vec4) :
    det4 b a c d = - det4 a b c d := by
  unfold det4 det3
  let D23 := det2 c.x2 c.x3 d.x2 d.x3
  let D13 := det2 c.x1 c.x3 d.x1 d.x3
  let D12 := det2 c.x1 c.x2 d.x1 d.x2
  let D03 := det2 c.x0 c.x3 d.x0 d.x3
  let D02 := det2 c.x0 c.x2 d.x0 d.x2
  let D01 := det2 c.x0 c.x1 d.x0 d.x1
  change
    b.x0 * (a.x1 * D23 - a.x2 * D13 + a.x3 * D12)
    - b.x1 * (a.x0 * D23 - a.x2 * D03 + a.x3 * D02)
    + b.x2 * (a.x0 * D13 - a.x1 * D03 + a.x3 * D01)
    - b.x3 * (a.x0 * D12 - a.x1 * D02 + a.x2 * D01) =
    - (a.x0 * (b.x1 * D23 - b.x2 * D13 + b.x3 * D12)
    - a.x1 * (b.x0 * D23 - b.x2 * D03 + b.x3 * D02)
    + a.x2 * (b.x0 * D13 - b.x1 * D03 + b.x3 * D01)
    - a.x3 * (b.x0 * D12 - b.x1 * D02 + b.x2 * D01))
  have hsum :
      (b.x0 * (a.x1 * D23 - a.x2 * D13 + a.x3 * D12)
      - b.x1 * (a.x0 * D23 - a.x2 * D03 + a.x3 * D02)
      + b.x2 * (a.x0 * D13 - a.x1 * D03 + a.x3 * D01)
      - b.x3 * (a.x0 * D12 - a.x1 * D02 + a.x2 * D01)) +
      (a.x0 * (b.x1 * D23 - b.x2 * D13 + b.x3 * D12)
      - a.x1 * (b.x0 * D23 - b.x2 * D03 + b.x3 * D02)
      + a.x2 * (b.x0 * D13 - b.x1 * D03 + b.x3 * D01)
      - a.x3 * (b.x0 * D12 - b.x1 * D02 + b.x2 * D01)) = 0 := by
    rw [Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_sub,
        Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_sub,
        Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_sub,
        Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_sub]
    have e01 : b.x0 * (a.x1 * D23) = a.x1 * (b.x0 * D23) := by
      rw [← Int.mul_assoc, Int.mul_comm b.x0 a.x1, Int.mul_assoc]
    have e02 : b.x0 * (a.x2 * D13) = a.x2 * (b.x0 * D13) := by
      rw [← Int.mul_assoc, Int.mul_comm b.x0 a.x2, Int.mul_assoc]
    have e03 : b.x0 * (a.x3 * D12) = a.x3 * (b.x0 * D12) := by
      rw [← Int.mul_assoc, Int.mul_comm b.x0 a.x3, Int.mul_assoc]
    have e10 : b.x1 * (a.x0 * D23) = a.x0 * (b.x1 * D23) := by
      rw [← Int.mul_assoc, Int.mul_comm b.x1 a.x0, Int.mul_assoc]
    have e12 : b.x1 * (a.x2 * D03) = a.x2 * (b.x1 * D03) := by
      rw [← Int.mul_assoc, Int.mul_comm b.x1 a.x2, Int.mul_assoc]
    have e13 : b.x1 * (a.x3 * D02) = a.x3 * (b.x1 * D02) := by
      rw [← Int.mul_assoc, Int.mul_comm b.x1 a.x3, Int.mul_assoc]
    have e20 : b.x2 * (a.x0 * D13) = a.x0 * (b.x2 * D13) := by
      rw [← Int.mul_assoc, Int.mul_comm b.x2 a.x0, Int.mul_assoc]
    have e21 : b.x2 * (a.x1 * D03) = a.x1 * (b.x2 * D03) := by
      rw [← Int.mul_assoc, Int.mul_comm b.x2 a.x1, Int.mul_assoc]
    have e23 : b.x2 * (a.x3 * D01) = a.x3 * (b.x2 * D01) := by
      rw [← Int.mul_assoc, Int.mul_comm b.x2 a.x3, Int.mul_assoc]
    have e30 : b.x3 * (a.x0 * D12) = a.x0 * (b.x3 * D12) := by
      rw [← Int.mul_assoc, Int.mul_comm b.x3 a.x0, Int.mul_assoc]
    have e31 : b.x3 * (a.x1 * D02) = a.x1 * (b.x3 * D02) := by
      rw [← Int.mul_assoc, Int.mul_comm b.x3 a.x1, Int.mul_assoc]
    have e32 : b.x3 * (a.x2 * D01) = a.x2 * (b.x3 * D01) := by
      rw [← Int.mul_assoc, Int.mul_comm b.x3 a.x2, Int.mul_assoc]
    omega
  omega

private theorem det4_swap_02 (a b c d : Vec4) :
    det4 c b a d = - det4 a b c d := by
  rw [det4_swap_01 b c a d, det4_swap_12 b a c d, det4_swap_01 a b c d]
  omega

private theorem det4_swap_03 (a b c d : Vec4) :
    det4 d b c a = - det4 a b c d := by
  rw [det4_swap_02 c b d a, det4_swap_23 c b a d, det4_swap_02 a b c d]
  omega

private theorem det4_swap_13 (a b c d : Vec4) :
    det4 a d c b = - det4 a b c d := by
  rw [det4_swap_12 a c d b, det4_swap_23 a c b d, det4_swap_12 a b c d]
  omega

private theorem det4_self_01 (a c d : Vec4) : det4 a a c d = 0 := by
  have h := det4_swap_01 a a c d; omega

private theorem det4_self_02 (a b d : Vec4) : det4 a b a d = 0 := by
  have h := det4_swap_02 a b a d; omega

private theorem det4_self_03 (a b c : Vec4) : det4 a b c a = 0 := by
  have h := det4_swap_03 a b c a; omega

private theorem det4_self_12 (a b d : Vec4) : det4 a b b d = 0 := by
  have h := det4_swap_12 a b b d; omega

private theorem det4_self_13 (a b c : Vec4) : det4 a b c b = 0 := by
  have h := det4_swap_13 a b c b; omega

private theorem det4_self_23 (a b c : Vec4) : det4 a b c c = 0 := by
  have h := det4_swap_23 a b c c; omega

private theorem det4_add_0 (u v b c d : Vec4) :
    det4 (vecAdd u v) b c d = det4 u b c d + det4 v b c d := by
  unfold det4 vecAdd
  rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
  omega

private theorem det4_smul_0 (k : Int) (u b c d : Vec4) :
    det4 (vecSmul k u) b c d = k * det4 u b c d := by
  unfold det4 vecSmul
  rw [Int.mul_sub, Int.mul_add, Int.mul_sub,
      Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]

private theorem det4_add_1 (a u v c d : Vec4) :
    det4 a (vecAdd u v) c d = det4 a u c d + det4 a v c d := by
  rw [det4_swap_01 (vecAdd u v) a c d, det4_add_0,
      det4_swap_01 u a c d, det4_swap_01 v a c d]
  omega

private theorem det4_smul_1 (k : Int) (a u c d : Vec4) :
    det4 a (vecSmul k u) c d = k * det4 a u c d := by
  rw [det4_swap_01 (vecSmul k u) a c d, det4_smul_0, det4_swap_01 u a c d, Int.mul_neg]

private theorem det4_add_2 (a b u v d : Vec4) :
    det4 a b (vecAdd u v) d = det4 a b u d + det4 a b v d := by
  rw [det4_swap_02 (vecAdd u v) b a d, det4_add_0,
      det4_swap_02 u b a d, det4_swap_02 v b a d]
  omega

private theorem det4_smul_2 (k : Int) (a b u d : Vec4) :
    det4 a b (vecSmul k u) d = k * det4 a b u d := by
  rw [det4_swap_02 (vecSmul k u) b a d, det4_smul_0, det4_swap_02 u b a d, Int.mul_neg]

private theorem det4_add_3 (a b c u v : Vec4) :
    det4 a b c (vecAdd u v) = det4 a b c u + det4 a b c v := by
  rw [det4_swap_03 (vecAdd u v) b c a, det4_add_0,
      det4_swap_03 u b c a, det4_swap_03 v b c a]
  omega

private theorem det4_smul_3 (k : Int) (a b c u : Vec4) :
    det4 a b c (vecSmul k u) = k * det4 a b c u := by
  rw [det4_swap_03 (vecSmul k u) b c a, det4_smul_0, det4_swap_03 u b c a, Int.mul_neg]

private theorem det4_zero_0 (b c d : Vec4) : det4 vecZero b c d = 0 := by
  unfold det4 vecZero; simp

/-! ## Section 2: Exact integer Cramer's rule and permutation determinant bound -/

private theorem cramer0_linear (σ : SimpCone4) (m c0 c1 c2 c3 : Int) (u : Vec4)
    (heq : vecSmul m u =
      vecAdd (vecAdd (vecSmul c0 σ.r0) (vecSmul c1 σ.r1))
             (vecAdd (vecSmul c2 σ.r2) (vecSmul c3 σ.r3))) :
    m * cramer0 σ u = c0 * coneDet σ := by
  unfold cramer0 coneDet
  rw [← det4_smul_0, heq, det4_add_0, det4_add_0, det4_add_0,
      det4_smul_0, det4_smul_0, det4_smul_0, det4_smul_0,
      det4_self_01, det4_self_02, det4_self_03]
  simp

private theorem cramer1_linear (σ : SimpCone4) (m c0 c1 c2 c3 : Int) (u : Vec4)
    (heq : vecSmul m u =
      vecAdd (vecAdd (vecSmul c0 σ.r0) (vecSmul c1 σ.r1))
             (vecAdd (vecSmul c2 σ.r2) (vecSmul c3 σ.r3))) :
    m * cramer1 σ u = c1 * coneDet σ := by
  unfold cramer1 coneDet
  rw [← det4_smul_1, heq, det4_add_1, det4_add_1, det4_add_1,
      det4_smul_1, det4_smul_1, det4_smul_1, det4_smul_1,
      det4_self_01, det4_self_12, det4_self_13]
  simp

private theorem cramer2_linear (σ : SimpCone4) (m c0 c1 c2 c3 : Int) (u : Vec4)
    (heq : vecSmul m u =
      vecAdd (vecAdd (vecSmul c0 σ.r0) (vecSmul c1 σ.r1))
             (vecAdd (vecSmul c2 σ.r2) (vecSmul c3 σ.r3))) :
    m * cramer2 σ u = c2 * coneDet σ := by
  unfold cramer2 coneDet
  rw [← det4_smul_2, heq, det4_add_2, det4_add_2, det4_add_2,
      det4_smul_2, det4_smul_2, det4_smul_2, det4_smul_2,
      det4_self_02, det4_self_12, det4_self_23]
  simp

private theorem cramer3_linear (σ : SimpCone4) (m c0 c1 c2 c3 : Int) (u : Vec4)
    (heq : vecSmul m u =
      vecAdd (vecAdd (vecSmul c0 σ.r0) (vecSmul c1 σ.r1))
             (vecAdd (vecSmul c2 σ.r2) (vecSmul c3 σ.r3))) :
    m * cramer3 σ u = c3 * coneDet σ := by
  unfold cramer3 coneDet
  rw [← det4_smul_3, heq, det4_add_3, det4_add_3, det4_add_3,
      det4_smul_3, det4_smul_3, det4_smul_3, det4_smul_3,
      det4_self_03, det4_self_13, det4_self_23]
  simp

private theorem reidSum_add (σ : SimpCone4) (u v : Vec4) :
    reidSum σ (vecAdd u v) = reidSum σ u + reidSum σ v := by
  unfold reidSum cramer0 cramer1 cramer2 cramer3
  rw [det4_add_0, det4_add_1, det4_add_2, det4_add_3]
  omega

private theorem reidSum_smul (σ : SimpCone4) (k : Int) (u : Vec4) :
    reidSum σ (vecSmul k u) = k * reidSum σ u := by
  unfold reidSum cramer0 cramer1 cramer2 cramer3
  rw [det4_smul_0, det4_smul_1, det4_smul_2, det4_smul_3]
  rw [Int.mul_add, Int.mul_add, Int.mul_add]

private theorem reidSum_zero (σ : SimpCone4) : reidSum σ vecZero = 0 := by
  unfold reidSum cramer0 cramer1 cramer2 cramer3
  rw [det4_zero_0, det4_swap_01, det4_zero_0, det4_swap_02, det4_zero_0, det4_swap_03, det4_zero_0]
  simp

private theorem vecSmul_cancel (m : Int) (hm : m > 0) (u v : Vec4)
    (h : vecSmul m u = vecSmul m v) : u = v := by
  cases u; cases v
  unfold vecSmul at h
  injection h with h0 h1 h2 h3
  have hm0 : m ≠ 0 := by omega
  congr 1
  · exact Int.eq_of_mul_eq_mul_left hm0 h0
  · exact Int.eq_of_mul_eq_mul_left hm0 h1
  · exact Int.eq_of_mul_eq_mul_left hm0 h2
  · exact Int.eq_of_mul_eq_mul_left hm0 h3

private theorem int_mul_nonneg_of_pos {m x : Int} (hm : m > 0) (h : m * x ≥ 0) : x ≥ 0 := by
  apply Classical.byContradiction; intro hlt
  have hx : x ≤ -1 := by omega
  have hneg : m * x ≤ m * (-1) := Int.mul_le_mul_of_nonneg_left hx (by omega)
  omega

private theorem smooth_inCone_int_comb (τ : SimpCone4) (hsmooth : IsSmooth τ)
    (u : Vec4) (hu : InCone τ u) :
    ∃ k0 k1 k2 k3 : Int, k0 ≥ 0 ∧ k1 ≥ 0 ∧ k2 ≥ 0 ∧ k3 ≥ 0 ∧
      u = vecAdd (vecAdd (vecSmul k0 τ.r0) (vecSmul k1 τ.r1))
                 (vecAdd (vecSmul k2 τ.r2) (vecSmul k3 τ.r3)) := by
  rcases hu with ⟨m, c0, c1, c2, c3, hm, hc0, hc1, hc2, hc3, heq⟩
  have h0 := cramer0_linear τ m c0 c1 c2 c3 u heq
  have h1 := cramer1_linear τ m c0 c1 c2 c3 u heq
  have h2 := cramer2_linear τ m c0 c1 c2 c3 u heq
  have h3 := cramer3_linear τ m c0 c1 c2 c3 u heq
  let s := coneDet τ
  have hs2 : s * s = 1 := by
    rcases hsmooth with hpos | hneg
    · simp [s, hpos]
    · simp [s, hneg]
  let k0 := cramer0 τ u * s
  let k1 := cramer1 τ u * s
  let k2 := cramer2 τ u * s
  let k3 := cramer3 τ u * s
  have hm0 : m * k0 = c0 := by
    calc m * k0 = (m * cramer0 τ u) * s := by rw [Int.mul_assoc]
      _ = (c0 * s) * s := by rw [h0]
      _ = c0 * (s * s) := by rw [Int.mul_assoc]
      _ = c0 := by rw [hs2, Int.mul_one]
  have hm1 : m * k1 = c1 := by
    calc m * k1 = (m * cramer1 τ u) * s := by rw [Int.mul_assoc]
      _ = (c1 * s) * s := by rw [h1]
      _ = c1 * (s * s) := by rw [Int.mul_assoc]
      _ = c1 := by rw [hs2, Int.mul_one]
  have hm2 : m * k2 = c2 := by
    calc m * k2 = (m * cramer2 τ u) * s := by rw [Int.mul_assoc]
      _ = (c2 * s) * s := by rw [h2]
      _ = c2 * (s * s) := by rw [Int.mul_assoc]
      _ = c2 := by rw [hs2, Int.mul_one]
  have hm3 : m * k3 = c3 := by
    calc m * k3 = (m * cramer3 τ u) * s := by rw [Int.mul_assoc]
      _ = (c3 * s) * s := by rw [h3]
      _ = c3 * (s * s) := by rw [Int.mul_assoc]
      _ = c3 := by rw [hs2, Int.mul_one]
  refine ⟨k0, k1, k2, k3,
    int_mul_nonneg_of_pos hm (by omega),
    int_mul_nonneg_of_pos hm (by omega),
    int_mul_nonneg_of_pos hm (by omega),
    int_mul_nonneg_of_pos hm (by omega), ?_⟩
  apply vecSmul_cancel m hm
  rw [heq]
  have hsmul_add : ∀ a b : Vec4, vecSmul m (vecAdd a b) = vecAdd (vecSmul m a) (vecSmul m b) := by
    intro a b; cases a; cases b; unfold vecSmul vecAdd
    simp [Int.mul_add]
  have hsmul_smul : ∀ (k : Int) (a : Vec4), vecSmul m (vecSmul k a) = vecSmul (m * k) a := by
    intro k a; cases a; unfold vecSmul
    simp [Int.mul_assoc]
  rw [hsmul_add, hsmul_add, hsmul_add,
      hsmul_smul, hsmul_smul, hsmul_smul, hsmul_smul,
      hm0, hm1, hm2, hm3]

private theorem det4_perm_step2 (r0 r1 r2 r3 y2 y3 : Vec4)
    (h2 : y2 = r2 ∨ y2 = r3) (h3 : y3 = r2 ∨ y3 = r3) :
    det4 r0 r1 y2 y3 = 0 ∨ det4 r0 r1 y2 y3 = det4 r0 r1 r2 r3 ∨ det4 r0 r1 y2 y3 = - det4 r0 r1 r2 r3 := by
  rcases h2 with h2a | h2a <;> rcases h3 with h3a | h3a <;> rw [h2a, h3a]
  · left; exact det4_self_23 _ _ _
  · right; left; rfl
  · right; right; exact det4_swap_23 r0 r1 r2 r3
  · left; exact det4_self_23 _ _ _

private theorem det4_perm_step1 (r0 r1 r2 r3 x1 x2 x3 : Vec4)
    (h1 : x1 = r1 ∨ x1 = r2 ∨ x1 = r3)
    (h2 : x2 = r1 ∨ x2 = r2 ∨ x2 = r3)
    (h3 : x3 = r1 ∨ x3 = r2 ∨ x3 = r3) :
    det4 r0 x1 x2 x3 = 0 ∨ det4 r0 x1 x2 x3 = det4 r0 r1 r2 r3 ∨ det4 r0 x1 x2 x3 = - det4 r0 r1 r2 r3 := by
  by_cases e1 : x1 = r1
  · rw [e1]
    rcases h2 with h2a | h2'
    · rw [h2a]; left; exact det4_self_12 _ _ _
    · rcases h3 with h3a | h3'
      · rw [h3a]; left; exact det4_self_13 _ _ _
      · exact det4_perm_step2 r0 r1 r2 r3 x2 x3 h2' h3'
  · by_cases e2 : x2 = r1
    · rw [e2, det4_swap_12 r0 r1 x1 x3]
      rcases h1 with h1a | h1'
      · exact absurd h1a e1
      · rcases h3 with h3a | h3'
        · rw [h3a]; left; rw [det4_self_13]; omega
        · rcases det4_perm_step2 r0 r1 r2 r3 x1 x3 h1' h3' with h | h | h <;> omega
    · by_cases e3 : x3 = r1
      · rw [e3, det4_swap_13 r0 r1 x2 x1]
        rcases h1 with h1a | h1'
        · exact absurd h1a e1
        · rcases h2 with h2a | h2'
          · exact absurd h2a e2
          · rcases det4_perm_step2 r0 r1 r2 r3 x2 x1 h2' h1' with h | h | h <;> omega
      · -- None of x1, x2, x3 is r1, so all 3 lie in {r2, r3}, forcing a duplicate
        rcases h1 with h | rfl | rfl
        · exact absurd h e1
        · rcases h2 with h | rfl | rfl
          · exact absurd h e2
          · left; exact det4_self_12 _ _ _
          · rcases h3 with h | rfl | rfl
            · exact absurd h e3
            · left; exact det4_self_13 _ _ _
            · left; exact det4_self_23 _ _ _
        · rcases h2 with h | rfl | rfl
          · exact absurd h e2
          · rcases h3 with h | rfl | rfl
            · exact absurd h e3
            · left; exact det4_self_23 _ _ _
            · left; exact det4_self_13 _ _ _
          · left; exact det4_self_12 _ _ _

private theorem det4_subset_rays_val (σ : SimpCone4) (a b c d : Vec4)
    (ha : IsRayGenerator σ a) (hb : IsRayGenerator σ b)
    (hc : IsRayGenerator σ c) (hd : IsRayGenerator σ d) :
    det4 a b c d = 0 ∨ det4 a b c d = coneDet σ ∨ det4 a b c d = - coneDet σ := by
  unfold coneDet
  by_cases e0 : a = σ.r0
  · subst e0
    rcases hb with rfl | hb'
    · left; exact det4_self_01 _ _ _
    · rcases hc with rfl | hc'
      · left; exact det4_self_02 _ _ _
      · rcases hd with rfl | hd'
        · left; exact det4_self_03 _ _ _
        · exact det4_perm_step1 σ.r0 σ.r1 σ.r2 σ.r3 b c d hb' hc' hd'
  · by_cases e1 : b = σ.r0
    · subst e1
      rw [det4_swap_01 σ.r0 a c d]
      rcases ha with rfl | ha'
      · exact absurd rfl e0
      · rcases hc with rfl | hc'
        · left; rw [det4_self_02]; omega
        · rcases hd with rfl | hd'
          · left; rw [det4_self_03]; omega
          · rcases det4_perm_step1 σ.r0 σ.r1 σ.r2 σ.r3 a c d ha' hc' hd' with h | h | h <;> omega
    · by_cases e2 : c = σ.r0
      · subst e2
        rw [det4_swap_02 σ.r0 b a d]
        rcases ha with rfl | ha'
        · exact absurd rfl e0
        · rcases hb with rfl | hb'
          · exact absurd rfl e1
          · rcases hd with rfl | hd'
            · left; rw [det4_self_03]; omega
            · rcases det4_perm_step1 σ.r0 σ.r1 σ.r2 σ.r3 b a d hb' ha' hd' with h | h | h <;> omega
      · by_cases e3 : d = σ.r0
        · subst e3
          rw [det4_swap_03 σ.r0 b c a]
          rcases ha with rfl | ha'
          · exact absurd rfl e0
          · rcases hb with rfl | hb'
            · exact absurd rfl e1
            · rcases hc with rfl | hc'
              · exact absurd rfl e2
              · rcases det4_perm_step1 σ.r0 σ.r1 σ.r2 σ.r3 b c a hb' hc' ha' with h | h | h <;> omega
        · -- None of a, b, c, d is r0, so all 4 lie in {r1, r2, r3}, forcing a duplicate
          have ha' : a = σ.r1 ∨ a = σ.r2 ∨ a = σ.r3 := ha.resolve_left e0
          have hb' : b = σ.r1 ∨ b = σ.r2 ∨ b = σ.r3 := hb.resolve_left e1
          have hc' : c = σ.r1 ∨ c = σ.r2 ∨ c = σ.r3 := hc.resolve_left e2
          have hd' : d = σ.r1 ∨ d = σ.r2 ∨ d = σ.r3 := hd.resolve_left e3
          by_cases h12 : a = b
          · subst h12; left; exact det4_self_01 _ _ _
          by_cases h13 : a = c
          · subst h13; left; exact det4_self_02 _ _ _
          by_cases h14 : a = d
          · subst h14; left; exact det4_self_03 _ _ _
          by_cases h23 : b = c
          · subst h23; left; exact det4_self_12 _ _ _
          by_cases h24 : b = d
          · subst h24; left; exact det4_self_13 _ _ _
          by_cases h34 : c = d
          · subst h34; left; exact det4_self_23 _ _ _
          exfalso
          rcases ha' with rfl | rfl | rfl <;>
          (rcases hb' with h | h | h <;> try exact h12 h.symm) <;>
          (subst h; rcases hc' with h' | h' | h' <;> try (first | exact h13 h'.symm | exact h23 h'.symm)) <;>
          (subst h'; rcases hd' with h'' | h'' | h'' <;> first | exact h14 h''.symm | exact h24 h''.symm | exact h34 h''.symm)

/-! ## Section 3: Forward theorem (crepant resolution implies canonical and not terminal) -/

private theorem inCone_r0 (σ : SimpCone4) : InCone σ σ.r0 := by
  refine ⟨1, 1, 0, 0, 0, by omega, by omega, by omega, by omega, by omega, ?_⟩
  cases σ.r0; cases σ.r1; cases σ.r2; cases σ.r3
  unfold vecSmul vecAdd; simp

private theorem crepant_resolution_implies_canonical_not_terminal
    (σ : SimpCone4) (fan : List SimpCone4)
    (hqf : IsQFactorial σ) (hsing : ¬ IsSmooth σ)
    (hres : IsToricCrepantResolution σ fan) :
    IsCanonical σ ∧ ¬ IsTerminal σ := by
  rcases hqf with ⟨hdet, _⟩
  rcases hres with ⟨hcones, hcov⟩
  constructor
  · -- Part 1a: IsCanonical σ
    refine ⟨hdet, ?_⟩
    intro u hu hu0
    rcases hcov u hu with ⟨τ, hτmem, huτ⟩
    rcases hcones τ hτmem with ⟨hτsm, hr0, hr1, hr2, hr3⟩
    rcases smooth_inCone_int_comb τ hτsm u huτ with
      ⟨k0, k1, k2, k3, hk0, hk1, hk2, hk3, hu_eq⟩
    have hsum_pos : k0 + k1 + k2 + k3 ≥ 1 := by
      apply Classical.byContradiction; intro hle
      have h0 : k0 = 0 := by omega
      have h1 : k1 = 0 := by omega
      have h2 : k2 = 0 := by omega
      have h3 : k3 = 0 := by omega
      subst h0; subst h1; subst h2; subst h3
      have hzero : u = vecZero := by
        rw [hu_eq]
        cases τ.r0; cases τ.r1; cases τ.r2; cases τ.r3
        unfold vecSmul vecAdd vecZero; simp
      exact hu0 hzero
    have hreid : reidSum σ u = (k0 + k1 + k2 + k3) * coneDet σ := by
      rw [hu_eq, reidSum_add, reidSum_add, reidSum_add,
          reidSum_smul, reidSum_smul, reidSum_smul, reidSum_smul,
          hr0.2, hr1.2, hr2.2, hr3.2]
      rw [Int.add_mul, Int.add_mul, Int.add_mul]; omega
    rw [hreid, Int.mul_assoc]
    have hsq : coneDet σ * coneDet σ ≥ 0 := by
      by_cases hp : coneDet σ ≥ 0
      · exact Int.mul_nonneg hp hp
      · have hn : - coneDet σ ≥ 0 := by omega
        have hpos := Int.mul_nonneg hn hn
        rw [Int.neg_mul_neg] at hpos
        exact hpos
    have hle := Int.mul_le_mul_of_nonneg_right hsum_pos hsq
    rw [Int.one_mul] at hle
    exact hle
  · -- Part 1b: ¬ IsTerminal σ
    intro hterm
    rcases hcov σ.r0 (inCone_r0 σ) with ⟨τ, hτmem, _⟩
    rcases hcones τ hτmem with ⟨hτsm, hr0, hr1, hr2, hr3⟩
    have hex : ∃ u : Vec4, IsCrepantPoint σ u ∧ ¬ IsRayGenerator σ u := by
      by_cases h0 : IsRayGenerator σ τ.r0
      · by_cases h1 : IsRayGenerator σ τ.r1
        · by_cases h2 : IsRayGenerator σ τ.r2
          · by_cases h3 : IsRayGenerator σ τ.r3
            · exfalso
              have hv := det4_subset_rays_val σ τ.r0 τ.r1 τ.r2 τ.r3 h0 h1 h2 h3
              change coneDet τ = 0 ∨ coneDet τ = coneDet σ ∨ coneDet τ = - coneDet σ at hv
              rcases hτsm with hpos | hneg <;> rcases hv with h | h | h
              · omega
              · exact hsing (Or.inl (by omega))
              · exact hsing (Or.inr (by omega))
              · omega
              · exact hsing (Or.inr (by omega))
              · exact hsing (Or.inl (by omega))
            · exact ⟨τ.r3, hr3, h3⟩
          · exact ⟨τ.r2, hr2, h2⟩
        · exact ⟨τ.r1, hr1, h1⟩
      · exact ⟨τ.r0, hr0, h0⟩
    rcases hex with ⟨u, hcrep, hnotray⟩
    have hu0 : u ≠ vecZero := by
      intro heq
      have h2 := hcrep.2
      rw [heq, reidSum_zero] at h2
      exact hdet h2.symm
    have hgt := hterm.2 u hcrep.1 hu0 hnotray
    rw [hcrep.2] at hgt
    omega

/-! ## Section 4: Explicit counterexample `C^4 / (1/5)(1, 1, 1, 2)` and its crepant blowup -/

private def v0 : Vec4 := ⟨1, 0, 0, 0⟩
private def v1 : Vec4 := ⟨0, 1, 0, 0⟩
private def v2 : Vec4 := ⟨0, 0, 1, 0⟩
private def v3 : Vec4 := ⟨2, 2, 2, 5⟩
private def u1 : Vec4 := ⟨1, 1, 1, 2⟩

private def sigma5 : SimpCone4 := ⟨v0, v1, v2, v3⟩
private def tau0 : SimpCone4 := ⟨u1, v1, v2, v3⟩
private def tau1 : SimpCone4 := ⟨v0, u1, v2, v3⟩
private def tau2 : SimpCone4 := ⟨v0, v1, u1, v3⟩
private def sigma2 : SimpCone4 := ⟨v0, v1, v2, u1⟩

private theorem int_not_mul_eq_one {d k : Int} (hd : d > 1) (h : d * k = 1) : False := by
  have hk0 : k ≠ 0 := by intro hk0; rw [hk0, Int.mul_zero] at h; omega
  by_cases hkp : k > 0
  · have : d * k ≥ d * 1 := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  · have : d * k ≤ d * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega

private theorem prim_v0 : IsPrimitive v0 := by
  refine ⟨by decide, fun d hd h => ?_⟩
  rcases h.1 with ⟨k, hk⟩
  exact int_not_mul_eq_one hd hk.symm

private theorem prim_v1 : IsPrimitive v1 := by
  refine ⟨by decide, fun d hd h => ?_⟩
  rcases h.2.1 with ⟨k, hk⟩
  exact int_not_mul_eq_one hd hk.symm

private theorem prim_v2 : IsPrimitive v2 := by
  refine ⟨by decide, fun d hd h => ?_⟩
  rcases h.2.2.1 with ⟨k, hk⟩
  exact int_not_mul_eq_one hd hk.symm

private theorem prim_v3 : IsPrimitive v3 := by
  refine ⟨by decide, fun d hd h => ?_⟩
  rcases h.1 with ⟨k0, hk0⟩
  rcases h.2.2.2 with ⟨k3, hk3⟩
  have h1 : d * (k3 - 2 * k0) = 1 := by
    rw [Int.mul_sub, ← hk3, ← Int.mul_assoc, Int.mul_comm d 2, Int.mul_assoc, ← hk0]
    rfl
  exact int_not_mul_eq_one hd h1

private theorem prim_u1 : IsPrimitive u1 := by
  refine ⟨by decide, fun d hd h => ?_⟩
  rcases h.1 with ⟨k, hk⟩
  exact int_not_mul_eq_one hd hk.symm

private theorem coneDet_sigma5 : coneDet sigma5 = 5 := by decide
private theorem coneDet_tau0 : coneDet tau0 = 1 := by decide
private theorem coneDet_tau1 : coneDet tau1 = 1 := by decide
private theorem coneDet_tau2 : coneDet tau2 = 1 := by decide
private theorem coneDet_sigma2 : coneDet sigma2 = 2 := by decide

private theorem sigma5_qfactorial : IsQFactorial sigma5 :=
  ⟨by rw [coneDet_sigma5]; omega, prim_v0, prim_v1, prim_v2, prim_v3⟩

private theorem sigma5_isolated : IsIsolatedSingularity sigma5 := by
  refine ⟨?_, ⟨⟨1, 0, 0, 2⟩, by decide⟩, ⟨⟨0, 1, 0, 2⟩, by decide⟩,
          ⟨⟨0, 0, 1, 2⟩, by decide⟩, ⟨⟨0, 0, 0, 1⟩, by decide⟩⟩
  unfold IsSmooth; rw [coneDet_sigma5]; omega

private theorem sigma2_qfactorial : IsQFactorial sigma2 :=
  ⟨by rw [coneDet_sigma2]; omega, prim_v0, prim_v1, prim_v2, prim_u1⟩

private theorem sigma2_isolated : IsIsolatedSingularity sigma2 := by
  refine ⟨?_, ⟨⟨1, 0, 0, 1⟩, by decide⟩, ⟨⟨0, 1, 0, 1⟩, by decide⟩,
          ⟨⟨0, 0, 1, 1⟩, by decide⟩, ⟨⟨0, 0, 0, 1⟩, by decide⟩⟩
  unfold IsSmooth; rw [coneDet_sigma2]; omega

private theorem cramer0_sigma5 (u : Vec4) : cramer0 sigma5 u = 5 * u.x0 - 2 * u.x3 := by
  cases u; unfold cramer0 sigma5 v0 v1 v2 v3 det4 det3 det2; dsimp only; omega

private theorem cramer1_sigma5 (u : Vec4) : cramer1 sigma5 u = 5 * u.x1 - 2 * u.x3 := by
  cases u; unfold cramer1 sigma5 v0 v1 v2 v3 det4 det3 det2; dsimp only; omega

private theorem cramer2_sigma5 (u : Vec4) : cramer2 sigma5 u = 5 * u.x2 - 2 * u.x3 := by
  cases u; unfold cramer2 sigma5 v0 v1 v2 v3 det4 det3 det2; dsimp only; omega

private theorem cramer3_sigma5 (u : Vec4) : cramer3 sigma5 u = u.x3 := by
  cases u; unfold cramer3 sigma5 v0 v1 v2 v3 det4 det3 det2; dsimp only; omega

private theorem reidSum_sigma5 (u : Vec4) :
    reidSum sigma5 u = 5 * (u.x0 + u.x1 + u.x2 - u.x3) := by
  unfold reidSum
  rw [cramer0_sigma5, cramer1_sigma5, cramer2_sigma5, cramer3_sigma5]
  omega

private theorem inCone_sigma5_iff (u : Vec4) :
    InCone sigma5 u ↔
      5 * u.x0 ≥ 2 * u.x3 ∧ 5 * u.x1 ≥ 2 * u.x3 ∧ 5 * u.x2 ≥ 2 * u.x3 ∧ u.x3 ≥ 0 := by
  constructor
  · rintro ⟨m, c0, c1, c2, c3, hm, hc0, hc1, hc2, hc3, heq⟩
    have h0 := cramer0_linear sigma5 m c0 c1 c2 c3 u heq
    have h1 := cramer1_linear sigma5 m c0 c1 c2 c3 u heq
    have h2 := cramer2_linear sigma5 m c0 c1 c2 c3 u heq
    have h3 := cramer3_linear sigma5 m c0 c1 c2 c3 u heq
    rw [coneDet_sigma5, cramer0_sigma5] at h0
    rw [coneDet_sigma5, cramer1_sigma5] at h1
    rw [coneDet_sigma5, cramer2_sigma5] at h2
    rw [coneDet_sigma5, cramer3_sigma5] at h3
    have g0 := int_mul_nonneg_of_pos hm (by omega : m * (5 * u.x0 - 2 * u.x3) ≥ 0)
    have g1 := int_mul_nonneg_of_pos hm (by omega : m * (5 * u.x1 - 2 * u.x3) ≥ 0)
    have g2 := int_mul_nonneg_of_pos hm (by omega : m * (5 * u.x2 - 2 * u.x3) ≥ 0)
    have g3 := int_mul_nonneg_of_pos hm (by omega : m * u.x3 ≥ 0)
    omega
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨5, 5 * u.x0 - 2 * u.x3, 5 * u.x1 - 2 * u.x3, 5 * u.x2 - 2 * u.x3, u.x3,
      by omega, by omega, by omega, by omega, by omega, ?_⟩
    cases u; unfold vecSmul vecAdd sigma5 v0 v1 v2 v3; dsimp only; congr 1 <;> omega

private theorem sigma5_canonical : IsCanonical sigma5 := by
  refine ⟨by rw [coneDet_sigma5]; omega, ?_⟩
  intro u hu hu0
  rw [inCone_sigma5_iff] at hu
  rw [reidSum_sigma5, coneDet_sigma5]
  cases u with | mk x0 x1 x2 x3 =>
  dsimp only at hu ⊢
  have hne : x0 ≠ 0 ∨ x1 ≠ 0 ∨ x2 ≠ 0 ∨ x3 ≠ 0 := by
    apply Classical.byContradiction; intro hall
    apply hu0
    unfold vecZero
    congr 1 <;> omega
  omega

private theorem sigma5_crepant_iff (u : Vec4) :
    IsCrepantPoint sigma5 u ↔ u = v0 ∨ u = v1 ∨ u = v2 ∨ u = v3 ∨ u = u1 := by
  unfold IsCrepantPoint
  rw [inCone_sigma5_iff, reidSum_sigma5, coneDet_sigma5]
  constructor
  · intro ⟨⟨h0, h1, h2, h3⟩, hsum⟩
    cases u with | mk x0 x1 x2 x3 =>
    dsimp only at h0 h1 h2 h3 hsum
    unfold v0 v1 v2 v3 u1
    by_cases hx3 : x3 = 0
    · have : (x0 = 1 ∧ x1 = 0 ∧ x2 = 0) ∨ (x0 = 0 ∧ x1 = 1 ∧ x2 = 0) ∨ (x0 = 0 ∧ x1 = 0 ∧ x2 = 1) := by omega
      rcases this with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · left; subst hx3; rfl
      · right; left; subst hx3; rfl
      · right; right; left; subst hx3; rfl
    · by_cases hx32 : x3 = 2
      · have : x0 = 1 ∧ x1 = 1 ∧ x2 = 1 := by omega
        rcases this with ⟨rfl, rfl, rfl⟩
        right; right; right; right; subst hx32; rfl
      · have : x3 = 5 ∧ x0 = 2 ∧ x1 = 2 ∧ x2 = 2 := by omega
        rcases this with ⟨rfl, rfl, rfl, rfl⟩
        right; right; right; left; rfl
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> decide

private theorem u1_crepant_not_ray : IsCrepantPoint sigma5 u1 ∧ ¬ IsRayGenerator sigma5 u1 := by
  refine ⟨(sigma5_crepant_iff u1).mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), ?_⟩
  unfold IsRayGenerator sigma5 v0 v1 v2 v3 u1
  decide

private theorem sigma5_not_terminal : ¬ IsTerminal sigma5 := by
  intro hterm
  have hgt := hterm.2 u1 u1_crepant_not_ray.1.1 (by decide) u1_crepant_not_ray.2
  rw [u1_crepant_not_ray.1.2] at hgt
  omega

private theorem sigma5_unique_crepant (v : Vec4) (hv : IsCrepantPoint sigma5 v)
    (hnotray : ¬ IsRayGenerator sigma5 v) : v = u1 := by
  have h5 := (sigma5_crepant_iff v).mp hv
  rcases h5 with rfl | rfl | rfl | rfl | rfl
  · exact absurd (Or.inl rfl) hnotray
  · exact absurd (Or.inr (Or.inl rfl)) hnotray
  · exact absurd (Or.inr (Or.inr (Or.inl rfl))) hnotray
  · exact absurd (Or.inr (Or.inr (Or.inr rfl))) hnotray
  · rfl

private theorem cramer0_sigma2 (u : Vec4) : cramer0 sigma2 u = 2 * u.x0 - u.x3 := by
  cases u; unfold cramer0 sigma2 v0 v1 v2 u1 det4 det3 det2; dsimp only; omega

private theorem cramer1_sigma2 (u : Vec4) : cramer1 sigma2 u = 2 * u.x1 - u.x3 := by
  cases u; unfold cramer1 sigma2 v0 v1 v2 u1 det4 det3 det2; dsimp only; omega

private theorem cramer2_sigma2 (u : Vec4) : cramer2 sigma2 u = 2 * u.x2 - u.x3 := by
  cases u; unfold cramer2 sigma2 v0 v1 v2 u1 det4 det3 det2; dsimp only; omega

private theorem cramer3_sigma2 (u : Vec4) : cramer3 sigma2 u = u.x3 := by
  cases u; unfold cramer3 sigma2 v0 v1 v2 u1 det4 det3 det2; dsimp only; omega

private theorem reidSum_sigma2 (u : Vec4) :
    reidSum sigma2 u = 2 * (u.x0 + u.x1 + u.x2 - u.x3) := by
  unfold reidSum
  rw [cramer0_sigma2, cramer1_sigma2, cramer2_sigma2, cramer3_sigma2]
  omega

private theorem inCone_sigma2_iff (u : Vec4) :
    InCone sigma2 u ↔
      2 * u.x0 ≥ u.x3 ∧ 2 * u.x1 ≥ u.x3 ∧ 2 * u.x2 ≥ u.x3 ∧ u.x3 ≥ 0 := by
  constructor
  · rintro ⟨m, c0, c1, c2, c3, hm, hc0, hc1, hc2, hc3, heq⟩
    have h0 := cramer0_linear sigma2 m c0 c1 c2 c3 u heq
    have h1 := cramer1_linear sigma2 m c0 c1 c2 c3 u heq
    have h2 := cramer2_linear sigma2 m c0 c1 c2 c3 u heq
    have h3 := cramer3_linear sigma2 m c0 c1 c2 c3 u heq
    rw [coneDet_sigma2, cramer0_sigma2] at h0
    rw [coneDet_sigma2, cramer1_sigma2] at h1
    rw [coneDet_sigma2, cramer2_sigma2] at h2
    rw [coneDet_sigma2, cramer3_sigma2] at h3
    have g0 := int_mul_nonneg_of_pos hm (by omega : m * (2 * u.x0 - u.x3) ≥ 0)
    have g1 := int_mul_nonneg_of_pos hm (by omega : m * (2 * u.x1 - u.x3) ≥ 0)
    have g2 := int_mul_nonneg_of_pos hm (by omega : m * (2 * u.x2 - u.x3) ≥ 0)
    have g3 := int_mul_nonneg_of_pos hm (by omega : m * u.x3 ≥ 0)
    omega
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨2, 2 * u.x0 - u.x3, 2 * u.x1 - u.x3, 2 * u.x2 - u.x3, u.x3,
      by omega, by omega, by omega, by omega, by omega, ?_⟩
    cases u; unfold vecSmul vecAdd sigma2 v0 v1 v2 u1; dsimp only; congr 1 <;> omega

private theorem sigma2_terminal : IsTerminal sigma2 := by
  refine ⟨by rw [coneDet_sigma2]; omega, ?_⟩
  intro u hu hu0 hnotray
  rw [inCone_sigma2_iff] at hu
  rw [reidSum_sigma2, coneDet_sigma2]
  cases u with | mk x0 x1 x2 x3 =>
  dsimp only at hu ⊢
  apply Classical.byContradiction; intro hle
  have hsum : x0 + x1 + x2 - x3 ≤ 1 := by omega
  by_cases hx30 : x3 = 0
  · by_cases hz : x0 = 0 ∧ x1 = 0 ∧ x2 = 0
    · apply hu0; unfold vecZero; congr 1 <;> omega
    · have : (x0 = 1 ∧ x1 = 0 ∧ x2 = 0) ∨ (x0 = 0 ∧ x1 = 1 ∧ x2 = 0) ∨ (x0 = 0 ∧ x1 = 0 ∧ x2 = 1) := by omega
      rcases this with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact hnotray (Or.inl (by subst hx30; rfl))
      · exact hnotray (Or.inr (Or.inl (by subst hx30; rfl)))
      · exact hnotray (Or.inr (Or.inr (Or.inl (by subst hx30; rfl))))
  · have : x3 = 2 ∧ x0 = 1 ∧ x1 = 1 ∧ x2 = 1 := by omega
    rcases this with ⟨rfl, rfl, rfl, rfl⟩
    exact hnotray (Or.inr (Or.inr (Or.inr rfl)))

private theorem p_not_in_cone_of_ineq (τ : SimpCone4)
    (h0 : τ.r0.x3 ≥ 2 * τ.r0.x0) (h1 : τ.r1.x3 ≥ 2 * τ.r1.x0)
    (h2 : τ.r2.x3 ≥ 2 * τ.r2.x0) (h3 : τ.r3.x3 ≥ 2 * τ.r3.x0) :
    ¬ InCone τ ⟨1, 1, 1, 1⟩ := by
  rintro ⟨m, c0, c1, c2, c3, hm, hc0, hc1, hc2, hc3, heq⟩
  unfold vecSmul vecAdd at heq
  injection heq with hx0 _ _ hx3
  dsimp only at hx0 hx3
  have a0 : c0 * τ.r0.x3 ≥ c0 * (2 * τ.r0.x0) := Int.mul_le_mul_of_nonneg_left h0 hc0
  have a1 : c1 * τ.r1.x3 ≥ c1 * (2 * τ.r1.x0) := Int.mul_le_mul_of_nonneg_left h1 hc1
  have a2 : c2 * τ.r2.x3 ≥ c2 * (2 * τ.r2.x0) := Int.mul_le_mul_of_nonneg_left h2 hc2
  have a3 : c3 * τ.r3.x3 ≥ c3 * (2 * τ.r3.x0) := Int.mul_le_mul_of_nonneg_left h3 hc3
  have b0 : c0 * (2 * τ.r0.x0) = 2 * (c0 * τ.r0.x0) := by
    rw [← Int.mul_assoc, Int.mul_comm c0 2, Int.mul_assoc]
  have b1 : c1 * (2 * τ.r1.x0) = 2 * (c1 * τ.r1.x0) := by
    rw [← Int.mul_assoc, Int.mul_comm c1 2, Int.mul_assoc]
  have b2 : c2 * (2 * τ.r2.x0) = 2 * (c2 * τ.r2.x0) := by
    rw [← Int.mul_assoc, Int.mul_comm c2 2, Int.mul_assoc]
  have b3 : c3 * (2 * τ.r3.x0) = 2 * (c3 * τ.r3.x0) := by
    rw [← Int.mul_assoc, Int.mul_comm c3 2, Int.mul_assoc]
  omega

private theorem p_not_in_cone_of_ineq1 (τ : SimpCone4)
    (h0 : τ.r0.x3 ≥ 2 * τ.r0.x1) (h1 : τ.r1.x3 ≥ 2 * τ.r1.x1)
    (h2 : τ.r2.x3 ≥ 2 * τ.r2.x1) (h3 : τ.r3.x3 ≥ 2 * τ.r3.x1) :
    ¬ InCone τ ⟨1, 1, 1, 1⟩ := by
  rintro ⟨m, c0, c1, c2, c3, hm, hc0, hc1, hc2, hc3, heq⟩
  unfold vecSmul vecAdd at heq
  injection heq with _ hx1 _ hx3
  dsimp only at hx1 hx3
  have a0 : c0 * τ.r0.x3 ≥ c0 * (2 * τ.r0.x1) := Int.mul_le_mul_of_nonneg_left h0 hc0
  have a1 : c1 * τ.r1.x3 ≥ c1 * (2 * τ.r1.x1) := Int.mul_le_mul_of_nonneg_left h1 hc1
  have a2 : c2 * τ.r2.x3 ≥ c2 * (2 * τ.r2.x1) := Int.mul_le_mul_of_nonneg_left h2 hc2
  have a3 : c3 * τ.r3.x3 ≥ c3 * (2 * τ.r3.x1) := Int.mul_le_mul_of_nonneg_left h3 hc3
  have b0 : c0 * (2 * τ.r0.x1) = 2 * (c0 * τ.r0.x1) := by
    rw [← Int.mul_assoc, Int.mul_comm c0 2, Int.mul_assoc]
  have b1 : c1 * (2 * τ.r1.x1) = 2 * (c1 * τ.r1.x1) := by
    rw [← Int.mul_assoc, Int.mul_comm c1 2, Int.mul_assoc]
  have b2 : c2 * (2 * τ.r2.x1) = 2 * (c2 * τ.r2.x1) := by
    rw [← Int.mul_assoc, Int.mul_comm c2 2, Int.mul_assoc]
  have b3 : c3 * (2 * τ.r3.x1) = 2 * (c3 * τ.r3.x1) := by
    rw [← Int.mul_assoc, Int.mul_comm c3 2, Int.mul_assoc]
  omega

private theorem p_not_in_cone_of_ineq2 (τ : SimpCone4)
    (h0 : τ.r0.x3 ≥ 2 * τ.r0.x2) (h1 : τ.r1.x3 ≥ 2 * τ.r1.x2)
    (h2 : τ.r2.x3 ≥ 2 * τ.r2.x2) (h3 : τ.r3.x3 ≥ 2 * τ.r3.x2) :
    ¬ InCone τ ⟨1, 1, 1, 1⟩ := by
  rintro ⟨m, c0, c1, c2, c3, hm, hc0, hc1, hc2, hc3, heq⟩
  unfold vecSmul vecAdd at heq
  injection heq with _ _ hx2 hx3
  dsimp only at hx2 hx3
  have a0 : c0 * τ.r0.x3 ≥ c0 * (2 * τ.r0.x2) := Int.mul_le_mul_of_nonneg_left h0 hc0
  have a1 : c1 * τ.r1.x3 ≥ c1 * (2 * τ.r1.x2) := Int.mul_le_mul_of_nonneg_left h1 hc1
  have a2 : c2 * τ.r2.x3 ≥ c2 * (2 * τ.r2.x2) := Int.mul_le_mul_of_nonneg_left h2 hc2
  have a3 : c3 * τ.r3.x3 ≥ c3 * (2 * τ.r3.x2) := Int.mul_le_mul_of_nonneg_left h3 hc3
  have b0 : c0 * (2 * τ.r0.x2) = 2 * (c0 * τ.r0.x2) := by
    rw [← Int.mul_assoc, Int.mul_comm c0 2, Int.mul_assoc]
  have b1 : c1 * (2 * τ.r1.x2) = 2 * (c1 * τ.r1.x2) := by
    rw [← Int.mul_assoc, Int.mul_comm c1 2, Int.mul_assoc]
  have b2 : c2 * (2 * τ.r2.x2) = 2 * (c2 * τ.r2.x2) := by
    rw [← Int.mul_assoc, Int.mul_comm c2 2, Int.mul_assoc]
  have b3 : c3 * (2 * τ.r3.x2) = 2 * (c3 * τ.r3.x2) := by
    rw [← Int.mul_assoc, Int.mul_comm c3 2, Int.mul_assoc]
  omega

private theorem five_omits_one (r0 r1 r2 r3 : Vec4) :
    (r0 ≠ v0 ∧ r1 ≠ v0 ∧ r2 ≠ v0 ∧ r3 ≠ v0) ∨
    (r0 ≠ v1 ∧ r1 ≠ v1 ∧ r2 ≠ v1 ∧ r3 ≠ v1) ∨
    (r0 ≠ v2 ∧ r1 ≠ v2 ∧ r2 ≠ v2 ∧ r3 ≠ v2) ∨
    (r0 ≠ v3 ∧ r1 ≠ v3 ∧ r2 ≠ v3 ∧ r3 ≠ v3) ∨
    (r0 ≠ u1 ∧ r1 ≠ u1 ∧ r2 ≠ u1 ∧ r3 ≠ u1) := by
  by_cases h0 : r0 ≠ v0 ∧ r1 ≠ v0 ∧ r2 ≠ v0 ∧ r3 ≠ v0
  · exact Or.inl h0
  by_cases h1 : r0 ≠ v1 ∧ r1 ≠ v1 ∧ r2 ≠ v1 ∧ r3 ≠ v1
  · exact Or.inr (Or.inl h1)
  by_cases h2 : r0 ≠ v2 ∧ r1 ≠ v2 ∧ r2 ≠ v2 ∧ r3 ≠ v2
  · exact Or.inr (Or.inr (Or.inl h2))
  by_cases h3 : r0 ≠ v3 ∧ r1 ≠ v3 ∧ r2 ≠ v3 ∧ r3 ≠ v3
  · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
  by_cases h4 : r0 ≠ u1 ∧ r1 ≠ u1 ∧ r2 ≠ u1 ∧ r3 ≠ u1
  · exact Or.inr (Or.inr (Or.inr (Or.inr h4)))
  exfalso
  have hv0 : r0 = v0 ∨ r1 = v0 ∨ r2 = v0 ∨ r3 = v0 := by
    apply Classical.byContradiction; intro hc; apply h0; exact ⟨fun e => hc (Or.inl e), fun e => hc (Or.inr (Or.inl e)),
      fun e => hc (Or.inr (Or.inr (Or.inl e))), fun e => hc (Or.inr (Or.inr (Or.inr e)))⟩
  have hv1 : r0 = v1 ∨ r1 = v1 ∨ r2 = v1 ∨ r3 = v1 := by
    apply Classical.byContradiction; intro hc; apply h1; exact ⟨fun e => hc (Or.inl e), fun e => hc (Or.inr (Or.inl e)),
      fun e => hc (Or.inr (Or.inr (Or.inl e))), fun e => hc (Or.inr (Or.inr (Or.inr e)))⟩
  have hv2 : r0 = v2 ∨ r1 = v2 ∨ r2 = v2 ∨ r3 = v2 := by
    apply Classical.byContradiction; intro hc; apply h2; exact ⟨fun e => hc (Or.inl e), fun e => hc (Or.inr (Or.inl e)),
      fun e => hc (Or.inr (Or.inr (Or.inl e))), fun e => hc (Or.inr (Or.inr (Or.inr e)))⟩
  have hv3 : r0 = v3 ∨ r1 = v3 ∨ r2 = v3 ∨ r3 = v3 := by
    apply Classical.byContradiction; intro hc; apply h3; exact ⟨fun e => hc (Or.inl e), fun e => hc (Or.inr (Or.inl e)),
      fun e => hc (Or.inr (Or.inr (Or.inl e))), fun e => hc (Or.inr (Or.inr (Or.inr e)))⟩
  have hu1 : r0 = u1 ∨ r1 = u1 ∨ r2 = u1 ∨ r3 = u1 := by
    apply Classical.byContradiction; intro hc; apply h4; exact ⟨fun e => hc (Or.inl e), fun e => hc (Or.inr (Or.inl e)),
      fun e => hc (Or.inr (Or.inr (Or.inl e))), fun e => hc (Or.inr (Or.inr (Or.inr e)))⟩
  rcases hv0 with rfl | rfl | rfl | rfl <;>
  (rcases hv1 with h1 | h1 | h1 | h1 <;> try exact absurd h1 (by decide)) <;>
  (subst h1; rcases hv2 with h2 | h2 | h2 | h2 <;> try exact absurd h2 (by decide)) <;>
  (subst h2; rcases hv3 with h3 | h3 | h3 | h3 <;> try exact absurd h3 (by decide)) <;>
  (subst h3; rcases hu1 with h4 | h4 | h4 | h4 <;> exact absurd h4 (by decide))

private theorem sigma5_no_crepant_resolution (fan : List SimpCone4) :
    ¬ IsToricCrepantResolution sigma5 fan := by
  rintro ⟨hcones, hcov⟩
  have hp : InCone sigma5 ⟨1, 1, 1, 1⟩ := by
    rw [inCone_sigma5_iff]; dsimp only; omega
  rcases hcov ⟨1, 1, 1, 1⟩ hp with ⟨τ, hτmem, hpτ⟩
  rcases hcones τ hτmem with ⟨hτsm, hr0, hr1, hr2, hr3⟩
  have h50 := (sigma5_crepant_iff τ.r0).mp hr0
  have h51 := (sigma5_crepant_iff τ.r1).mp hr1
  have h52 := (sigma5_crepant_iff τ.r2).mp hr2
  have h53 := (sigma5_crepant_iff τ.r3).mp hr3
  rcases five_omits_one τ.r0 τ.r1 τ.r2 τ.r3 with
    ⟨n0, n1, n2, n3⟩ | ⟨n0, n1, n2, n3⟩ | ⟨n0, n1, n2, n3⟩ | ⟨n0, n1, n2, n3⟩ | ⟨n0, n1, n2, n3⟩
  · -- v0 omitted: every ray satisfies x3 ≥ 2 * x0
    have hi : ∀ r, (r = v0 ∨ r = v1 ∨ r = v2 ∨ r = v3 ∨ r = u1) → r ≠ v0 → r.x3 ≥ 2 * r.x0 := by
      intro r hr hn; rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hn
      · decide
      · decide
      · decide
      · decide
    exact p_not_in_cone_of_ineq τ (hi _ h50 n0) (hi _ h51 n1) (hi _ h52 n2) (hi _ h53 n3) hpτ
  · -- v1 omitted: every ray satisfies x3 ≥ 2 * x1
    have hi : ∀ r, (r = v0 ∨ r = v1 ∨ r = v2 ∨ r = v3 ∨ r = u1) → r ≠ v1 → r.x3 ≥ 2 * r.x1 := by
      intro r hr hn; rcases hr with rfl | rfl | rfl | rfl | rfl
      · decide
      · exact absurd rfl hn
      · decide
      · decide
      · decide
    exact p_not_in_cone_of_ineq1 τ (hi _ h50 n0) (hi _ h51 n1) (hi _ h52 n2) (hi _ h53 n3) hpτ
  · -- v2 omitted: every ray satisfies x3 ≥ 2 * x2
    have hi : ∀ r, (r = v0 ∨ r = v1 ∨ r = v2 ∨ r = v3 ∨ r = u1) → r ≠ v2 → r.x3 ≥ 2 * r.x2 := by
      intro r hr hn; rcases hr with rfl | rfl | rfl | rfl | rfl
      · decide
      · decide
      · exact absurd rfl hn
      · decide
      · decide
    exact p_not_in_cone_of_ineq2 τ (hi _ h50 n0) (hi _ h51 n1) (hi _ h52 n2) (hi _ h53 n3) hpτ
  · -- v3 omitted: all rays are generators of sigma2, so |det τ| ∈ {0, 2}, not smooth
    have hg : ∀ r, (r = v0 ∨ r = v1 ∨ r = v2 ∨ r = v3 ∨ r = u1) → r ≠ v3 → IsRayGenerator sigma2 r := by
      intro r hr hn; rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact absurd rfl hn
      · exact Or.inr (Or.inr (Or.inr rfl))
    have hv := det4_subset_rays_val sigma2 τ.r0 τ.r1 τ.r2 τ.r3
      (hg _ h50 n0) (hg _ h51 n1) (hg _ h52 n2) (hg _ h53 n3)
    change coneDet τ = 0 ∨ coneDet τ = coneDet sigma2 ∨ coneDet τ = - coneDet sigma2 at hv
    rw [coneDet_sigma2] at hv
    rcases hτsm with hpos | hneg <;> omega
  · -- u1 omitted: all rays are generators of sigma5, so |det τ| ∈ {0, 5}, not smooth
    have hg : ∀ r, (r = v0 ∨ r = v1 ∨ r = v2 ∨ r = v3 ∨ r = u1) → r ≠ u1 → IsRayGenerator sigma5 r := by
      intro r hr hn; rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact absurd rfl hn
    have hv := det4_subset_rays_val sigma5 τ.r0 τ.r1 τ.r2 τ.r3
      (hg _ h50 n0) (hg _ h51 n1) (hg _ h52 n2) (hg _ h53 n3)
    change coneDet τ = 0 ∨ coneDet τ = coneDet sigma5 ∨ coneDet τ = - coneDet sigma5 at hv
    rw [coneDet_sigma5] at hv
    rcases hτsm with hpos | hneg <;> omega

private theorem sigma5_star_subdivision_covers (w : Vec4) (hw : InCone sigma5 w) :
    InCone tau0 w ∨ InCone tau1 w ∨ InCone tau2 w ∨ InCone sigma2 w := by
  rw [inCone_sigma5_iff] at hw
  rcases hw with ⟨h0, h1, h2, h3⟩
  by_cases hs : 2 * w.x0 ≥ w.x3 ∧ 2 * w.x1 ≥ w.x3 ∧ 2 * w.x2 ≥ w.x3
  · right; right; right
    rw [inCone_sigma2_iff]
    exact ⟨hs.1, hs.2.1, hs.2.2, h3⟩
  · by_cases m0 : w.x0 ≤ w.x1 ∧ w.x0 ≤ w.x2
    · left
      refine ⟨1, 5 * w.x0 - 2 * w.x3, w.x1 - w.x0, w.x2 - w.x0, w.x3 - 2 * w.x0,
        by omega, by omega, by omega, by omega, by omega, ?_⟩
      cases w; unfold vecSmul vecAdd tau0 u1 v1 v2 v3; dsimp only; congr 1 <;> omega
    · by_cases m1 : w.x1 ≤ w.x0 ∧ w.x1 ≤ w.x2
      · right; left
        refine ⟨1, w.x0 - w.x1, 5 * w.x1 - 2 * w.x3, w.x2 - w.x1, w.x3 - 2 * w.x1,
          by omega, by omega, by omega, by omega, by omega, ?_⟩
        cases w; unfold vecSmul vecAdd tau1 v0 u1 v2 v3; dsimp only; congr 1 <;> omega
      · right; right; left
        refine ⟨1, w.x0 - w.x2, w.x1 - w.x2, 5 * w.x2 - 2 * w.x3, w.x3 - 2 * w.x2,
          by omega, by omega, by omega, by omega, by omega, ?_⟩
        cases w; unfold vecSmul vecAdd tau2 v0 v1 u1 v3; dsimp only; congr 1 <;> omega

/-! ## Section 5: Main solution -/

theorem OMA.solution : type_of% @OMA.S_mo_254310.main := by
  refine ⟨crepant_resolution_implies_canonical_not_terminal, ?_⟩
  refine ⟨sigma5, u1, tau0, tau1, tau2, sigma2,
    sigma5_qfactorial,
    sigma5_isolated,
    sigma5_canonical,
    sigma5_not_terminal,
    u1_crepant_not_ray.1,
    u1_crepant_not_ray.2,
    sigma5_unique_crepant,
    sigma5_no_crepant_resolution,
    Or.inl coneDet_tau0,
    Or.inl coneDet_tau1,
    Or.inl coneDet_tau2,
    sigma2_qfactorial,
    sigma2_isolated,
    sigma2_terminal,
    sigma5_star_subdivision_covers⟩
