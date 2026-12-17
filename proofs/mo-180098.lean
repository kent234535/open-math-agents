import OMAStatements.S_mo_180098

open OMA.S_mo_180098

-- ============================================================================
-- Section 1: Commutative Ring, Ordered Ring, and Sign Helpers
-- ============================================================================

private theorem r_add_zero {R : Type} {z o : R} {add mul : R → R → R} {neg : R → R}
    (hR : IsCommRing R z o add mul neg) (a : R) : add a z = a := by
  rw [hR.2.1, hR.2.2.1]

private theorem r_add_neg {R : Type} {z o : R} {add mul : R → R → R} {neg : R → R}
    (hR : IsCommRing R z o add mul neg) (a : R) : add a (neg a) = z := by
  rw [hR.2.1, hR.2.2.2.1]

private theorem r_neg_unique {R : Type} {z o : R} {add mul : R → R → R} {neg : R → R}
    (hR : IsCommRing R z o add mul neg) {a b : R} (h : add a b = z) : b = neg a := by
  have h1 : add (neg a) (add a b) = add (neg a) z := congrArg (add (neg a)) h
  rw [← hR.1, hR.2.2.2.1, hR.2.2.1, r_add_zero hR] at h1
  exact h1

private theorem r_neg_neg {R : Type} {z o : R} {add mul : R → R → R} {neg : R → R}
    (hR : IsCommRing R z o add mul neg) (a : R) : neg (neg a) = a :=
  (r_neg_unique hR (hR.2.2.2.1 a)).symm

private theorem r_neg_add {R : Type} {z o : R} {add mul : R → R → R} {neg : R → R}
    (hR : IsCommRing R z o add mul neg) (a b : R) : neg (add a b) = add (neg a) (neg b) := by
  symm
  apply r_neg_unique hR
  rw [hR.1 a b, ← hR.1 b (neg a) (neg b), hR.2.1 b (neg a), hR.1 (neg a) b (neg b),
      r_add_neg hR, r_add_zero hR, r_add_neg hR]

private theorem r_mul_one {R : Type} {z o : R} {add mul : R → R → R} {neg : R → R}
    (hR : IsCommRing R z o add mul neg) (a : R) : mul a o = a := by
  rw [hR.2.2.2.2.2.1, hR.2.2.2.2.2.2.1]

private theorem r_mul_zero {R : Type} {z o : R} {add mul : R → R → R} {neg : R → R}
    (hR : IsCommRing R z o add mul neg) (a : R) : mul a z = z := by
  have h1 : add (mul a z) (mul a z) = mul a z := by
    rw [← hR.2.2.2.2.2.2.2, hR.2.2.1]
  have h2 := congrArg (add (neg (mul a z))) h1
  rw [← hR.1, hR.2.2.2.1, hR.2.2.1] at h2
  exact h2

private theorem r_add_mul {R : Type} {z o : R} {add mul : R → R → R} {neg : R → R}
    (hR : IsCommRing R z o add mul neg) (a b c : R) :
    mul (add a b) c = add (mul a c) (mul b c) := by
  rw [hR.2.2.2.2.2.1 (add a b) c, hR.2.2.2.2.2.2.2, hR.2.2.2.2.2.1 c a, hR.2.2.2.2.2.1 c b]

private theorem r_mul_neg {R : Type} {z o : R} {add mul : R → R → R} {neg : R → R}
    (hR : IsCommRing R z o add mul neg) (a b : R) : mul a (neg b) = neg (mul a b) := by
  apply r_neg_unique hR
  rw [← hR.2.2.2.2.2.2.2, r_add_neg hR, r_mul_zero hR]

private theorem r_neg_mul {R : Type} {z o : R} {add mul : R → R → R} {neg : R → R}
    (hR : IsCommRing R z o add mul neg) (a b : R) : mul (neg a) b = neg (mul a b) := by
  rw [hR.2.2.2.2.2.1 (neg a) b, r_mul_neg hR, hR.2.2.2.2.2.1 b a]

private theorem r_neg_one_mul {R : Type} {z o : R} {add mul : R → R → R} {neg : R → R}
    (hR : IsCommRing R z o add mul neg) (a : R) : mul (neg o) a = neg a := by
  rw [r_neg_mul hR, hR.2.2.2.2.2.2.1]

private theorem r_mul_comm_left {R : Type} {z o : R} {add mul : R → R → R} {neg : R → R}
    (hR : IsCommRing R z o add mul neg) (a b c : R) :
    mul a (mul b c) = mul b (mul a c) := by
  rw [← hR.2.2.2.2.1 a b c, hR.2.2.2.2.2.1 a b, hR.2.2.2.2.1 b a c]

private theorem r_mul4 {R : Type} {z o : R} {add mul : R → R → R} {neg : R → R}
    (hR : IsCommRing R z o add mul neg) (a b c d : R) :
    mul (mul a b) (mul c d) = mul (mul a c) (mul b d) := by
  rw [hR.2.2.2.2.1 a b, r_mul_comm_left hR b c d, ← hR.2.2.2.2.1 a c]

private theorem rSign_mod2 {R : Type} {o : R} {neg : R → R} {a b : Nat}
    (h : a % 2 = b % 2) : rSign o neg a = rSign o neg b := by
  simp only [rSign, h]

private theorem rSign_add {R : Type} {z o : R} {add mul : R → R → R} {neg : R → R}
    (hR : IsCommRing R z o add mul neg) (a b : Nat) :
    rSign o neg (a + b) = mul (rSign o neg a) (rSign o neg b) := by
  simp only [rSign]
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
  rcases Nat.mod_two_eq_zero_or_one b with hb | hb
  · have hab : (a + b) % 2 = 0 := by omega
    rw [ha, hb, hab]; simp only [ite_true]; exact (hR.2.2.2.2.2.2.1 o).symm
  · have hab : (a + b) % 2 = 1 := by omega
    rw [ha, hb, hab]; simp only [ite_true, Nat.one_ne_zero, ite_false]
    exact (hR.2.2.2.2.2.2.1 (neg o)).symm
  · have hab : (a + b) % 2 = 1 := by omega
    rw [ha, hb, hab]; simp only [ite_true, Nat.one_ne_zero, ite_false]
    exact (r_mul_one hR (neg o)).symm
  · have hab : (a + b) % 2 = 0 := by omega
    rw [ha, hb, hab]; simp only [ite_true, Nat.one_ne_zero, ite_false]
    rw [r_neg_one_mul hR, r_neg_neg hR]

private theorem rSign_sq {R : Type} {z o : R} {add mul : R → R → R} {neg : R → R}
    (hR : IsCommRing R z o add mul neg) (k : Nat) :
    mul (rSign o neg k) (rSign o neg k) = o := by
  rw [← rSign_add hR k k]
  have hk : (k + k) % 2 = 0 := by omega
  simp only [rSign, hk, ite_true]

private theorem rPow_neg {R : Type} {z o : R} {add mul : R → R → R} {neg : R → R}
    (hR : IsCommRing R z o add mul neg) (a : R) :
    ∀ k : Nat, rPow o mul (neg a) k = mul (rSign o neg k) (rPow o mul a k)
  | 0 => by simp only [rPow, rSign]; exact (hR.2.2.2.2.2.2.1 o).symm
  | k + 1 => by
    simp only [rPow]
    rw [rPow_neg hR a k, r_neg_mul hR, ← r_neg_one_mul hR (mul a _),
        ← hR.2.2.2.2.1 (neg o) a, r_mul4 hR]
    have h1 : neg o = rSign o neg 1 := by simp only [rSign]; rfl
    rw [h1, ← rSign_add hR 1 k, Nat.add_comm 1 k]

private theorem rPow_pos {R : Type} {z o : R} {add mul : R → R → R} {neg : R → R}
    {pos : R → Prop} (hPos : IsPosCone R z o add mul neg pos) {a : R} (ha : pos a) :
    ∀ k : Nat, pos (rPow o mul a k)
  | 0 => hPos.1
  | k + 1 => hPos.2.2.1 a (rPow o mul a k) ha (rPow_pos hPos ha k)

-- ============================================================================
-- Section 2: Quantum Integers & Weyl Quantum Dimension Sign Law (Part 1)
-- ============================================================================

private theorem qInt_inv_symm {R : Type} {z o : R} {add mul : R → R → R} {neg : R → R}
    (hR : IsCommRing R z o add mul neg) (q qInv : R) :
    ∀ m : Nat, qInt z o add mul qInv q m = qInt z o add mul q qInv m
  | 0 => rfl
  | 1 => rfl
  | m + 2 => by
    simp only [qInt]
    rw [hR.2.1 (rPow o mul qInv (m + 1)) (rPow o mul q (m + 1)), qInt_inv_symm hR q qInv m]

private theorem qInt_neg_parity {R : Type} {z o : R} {add mul : R → R → R} {neg : R → R}
    (hR : IsCommRing R z o add mul neg) (q qInv : R) :
    ∀ m : Nat, qInt z o add mul (neg q) (neg qInv) (m + 1) =
               mul (rSign o neg m) (qInt z o add mul q qInv (m + 1))
  | 0 => by simp only [qInt, rSign]; exact (hR.2.2.2.2.2.2.1 o).symm
  | 1 => by
    simp only [qInt, rPow]
    have hS1 : rSign o neg 1 = neg o := rfl
    rw [hS1, r_mul_one hR, r_mul_one hR, r_mul_one hR, r_mul_one hR,
        r_add_zero hR, r_add_zero hR, r_neg_one_mul hR, r_neg_add hR]
  | m + 2 => by
    simp only [qInt]
    rw [rPow_neg hR q (m + 2), rPow_neg hR qInv (m + 2), qInt_neg_parity hR q qInv m]
    have hm : (m + 2) % 2 = m % 2 := by omega
    rw [rSign_mod2 hm, ← hR.2.2.2.2.2.2.2, ← hR.2.2.2.2.2.2.2]

private theorem qInt_telescope {R : Type} {z o : R} {add mul : R → R → R} {neg : R → R}
    (hR : IsCommRing R z o add mul neg) {q qInv : R} (hInv : mul q qInv = o) :
    ∀ m : Nat, mul (add q (neg qInv)) (qInt z o add mul q qInv m) =
               add (rPow o mul q m) (neg (rPow o mul qInv m))
  | 0 => by
    simp only [qInt, rPow]
    rw [r_mul_zero hR, r_add_neg hR]
  | 1 => by
    simp only [qInt, rPow]
    rw [r_mul_one hR, r_mul_one hR, r_mul_one hR]
  | m + 2 => by
    simp only [qInt]
    rw [hR.2.2.2.2.2.2.2, qInt_telescope hR hInv m, hR.2.2.2.2.2.2.2,
        r_add_mul hR q (neg qInv) (rPow o mul q (m + 1)),
        r_add_mul hR q (neg qInv) (rPow o mul qInv (m + 1))]
    have h1 : mul (neg qInv) (rPow o mul q (m + 1)) = neg (rPow o mul q m) := by
      simp only [rPow]
      rw [r_neg_mul hR, ← hR.2.2.2.2.1 qInv q, hR.2.2.2.2.2.1 qInv q, hInv, hR.2.2.2.2.2.2.1]
    have h2 : mul q (rPow o mul qInv (m + 1)) = rPow o mul qInv m := by
      simp only [rPow]
      rw [← hR.2.2.2.2.1 q qInv, hInv, hR.2.2.2.2.2.2.1]
    have h3 : mul (neg qInv) (rPow o mul qInv (m + 1)) = neg (rPow o mul qInv (m + 2)) := by
      rw [r_neg_mul hR]; rfl
    have h4 : mul q (rPow o mul q (m + 1)) = rPow o mul q (m + 2) := rfl
    rw [h1, h2, h3, h4]
    have hTele : ∀ a b c d : R,
        add (add (add a (neg b)) (add c (neg d))) (add b (neg c)) = add a (neg d) := by
      intro a b c d
      have hMid : add (add c (neg d)) (add b (neg c)) = add b (neg d) := by
        rw [hR.2.1 c (neg d), hR.1 (neg d) c, hR.2.1 b (neg c),
            ← hR.1 c (neg c) b, r_add_neg hR, hR.2.2.1, hR.2.1]
      rw [hR.1 (add a (neg b)), hMid, hR.1 a (neg b), ← hR.1 (neg b) b (neg d),
          hR.2.2.2.1, hR.2.2.1]
    exact hTele _ _ _ _

private theorem qInt_pos {R : Type} {z o : R} {add mul : R → R → R} {neg : R → R}
    {pos : R → Prop} (hR : IsCommRing R z o add mul neg)
    (hPos : IsPosCone R z o add mul neg pos) {q qInv : R}
    (hq : pos q) (hqInv : pos qInv) :
    ∀ m : Nat, 0 < m → pos (qInt z o add mul q qInv m)
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | 1, _ => hPos.1
  | 2, _ => by
    simp only [qInt, rPow]
    rw [r_mul_one hR, r_mul_one hR, r_add_zero hR]
    exact hPos.2.1 q qInv hq hqInv
  | m + 3, _ => by
    simp only [qInt]
    exact hPos.2.1 _ _
      (hPos.2.1 _ _ (rPow_pos hPos hq (m + 2)) (rPow_pos hPos hqInv (m + 2)))
      (qInt_pos hR hPos hq hqInv (m + 1) (Nat.zero_lt_succ m))

private theorem weylNum_inv_symm {R : Type} {z o : R} {add mul : R → R → R} {neg : R → R}
    (hR : IsCommRing R z o add mul neg) (q qInv : R) :
    ∀ {Npos : Nat} (lamPair rhoPair : Fin Npos → Nat),
      weylNum z o add mul qInv q lamPair rhoPair = weylNum z o add mul q qInv lamPair rhoPair
  | 0, _, _ => rfl
  | _ + 1, lamPair, rhoPair => by
    change mul (qInt z o add mul qInv q (lamPair ⟨0, Nat.zero_lt_succ _⟩ + rhoPair ⟨0, Nat.zero_lt_succ _⟩))
               (weylNum z o add mul qInv q (fun i => lamPair ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
                                           (fun i => rhoPair ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) =
           mul (qInt z o add mul q qInv (lamPair ⟨0, Nat.zero_lt_succ _⟩ + rhoPair ⟨0, Nat.zero_lt_succ _⟩))
               (weylNum z o add mul q qInv (fun i => lamPair ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
                                           (fun i => rhoPair ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩))
    rw [qInt_inv_symm hR, weylNum_inv_symm hR]

private theorem weylNum_neg_factor {R : Type} {z o : R} {add mul : R → R → R} {neg : R → R}
    (hR : IsCommRing R z o add mul neg) (q qInv : R) :
    ∀ {Npos : Nat} (lamPair rhoPair : Fin Npos → Nat), (∀ α, 0 < rhoPair α) →
      weylNum z o add mul (neg q) (neg qInv) lamPair rhoPair =
      mul (rSign o neg (natSum lamPair + natSum (fun α => rhoPair α - 1)))
          (weylNum z o add mul q qInv lamPair rhoPair)
  | 0, _, _, _ => by
    simp only [weylNum, finProd, natSum, rSign]
    exact (hR.2.2.2.2.2.2.1 o).symm
  | _ + 1, lamPair, rhoPair, hRho => by
    change mul (qInt z o add mul (neg q) (neg qInv) (lamPair ⟨0, Nat.zero_lt_succ _⟩ + rhoPair ⟨0, Nat.zero_lt_succ _⟩))
               (weylNum z o add mul (neg q) (neg qInv) (fun i => lamPair ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
                                                       (fun i => rhoPair ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) =
           mul (rSign o neg (natSum lamPair + natSum (fun α => rhoPair α - 1)))
               (mul (qInt z o add mul q qInv (lamPair ⟨0, Nat.zero_lt_succ _⟩ + rhoPair ⟨0, Nat.zero_lt_succ _⟩))
                    (weylNum z o add mul q qInv (fun i => lamPair ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
                                                (fun i => rhoPair ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)))
    have h0 : 0 < rhoPair ⟨0, Nat.zero_lt_succ _⟩ := hRho ⟨0, Nat.zero_lt_succ _⟩
    have hEq0 : lamPair ⟨0, Nat.zero_lt_succ _⟩ + rhoPair ⟨0, Nat.zero_lt_succ _⟩ =
        (lamPair ⟨0, Nat.zero_lt_succ _⟩ + (rhoPair ⟨0, Nat.zero_lt_succ _⟩ - 1)) + 1 := by omega
    rw [hEq0, qInt_neg_parity hR q qInv,
        weylNum_neg_factor hR q qInv (fun i => lamPair ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
          (fun i => rhoPair ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
          (fun i => hRho ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩),
        r_mul4 hR, ← rSign_add hR]
    have hSum : lamPair ⟨0, Nat.zero_lt_succ _⟩ + (rhoPair ⟨0, Nat.zero_lt_succ _⟩ - 1) +
        (natSum (fun i => lamPair ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) +
         natSum (fun i => rhoPair ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ - 1)) =
        natSum lamPair + natSum (fun α => rhoPair α - 1) := by
      simp only [natSum]; omega
    rw [hSum]

private theorem weylDen_neg_factor {R : Type} {z o : R} {add mul : R → R → R} {neg : R → R}
    (hR : IsCommRing R z o add mul neg) (q qInv : R) :
    ∀ {Npos : Nat} (rhoPair : Fin Npos → Nat), (∀ α, 0 < rhoPair α) →
      weylDen z o add mul (neg q) (neg qInv) rhoPair =
      mul (rSign o neg (natSum (fun α => rhoPair α - 1)))
          (weylDen z o add mul q qInv rhoPair)
  | 0, _, _ => by
    simp only [weylDen, finProd, natSum, rSign]
    exact (hR.2.2.2.2.2.2.1 o).symm
  | _ + 1, rhoPair, hRho => by
    change mul (qInt z o add mul (neg q) (neg qInv) (rhoPair ⟨0, Nat.zero_lt_succ _⟩))
               (weylDen z o add mul (neg q) (neg qInv) (fun i => rhoPair ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) =
           mul (rSign o neg (natSum (fun α => rhoPair α - 1)))
               (mul (qInt z o add mul q qInv (rhoPair ⟨0, Nat.zero_lt_succ _⟩))
                    (weylDen z o add mul q qInv (fun i => rhoPair ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)))
    have h0 : 0 < rhoPair ⟨0, Nat.zero_lt_succ _⟩ := hRho ⟨0, Nat.zero_lt_succ _⟩
    have hEq0 : rhoPair ⟨0, Nat.zero_lt_succ _⟩ = (rhoPair ⟨0, Nat.zero_lt_succ _⟩ - 1) + 1 := by omega
    rw [hEq0, qInt_neg_parity hR q qInv,
        weylDen_neg_factor hR q qInv
          (fun i => rhoPair ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
          (fun i => hRho ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩),
        r_mul4 hR, ← rSign_add hR]
    rfl

private theorem weyl_sign_law {R : Type} {z o : R} {add mul : R → R → R} {neg : R → R}
    (hR : IsCommRing R z o add mul neg) (q qInv : R)
    {Npos : Nat} (lamPair rhoPair : Fin Npos → Nat) (hRho : ∀ α, 0 < rhoPair α) :
    mul (weylNum z o add mul (neg q) (neg qInv) lamPair rhoPair)
        (weylDen z o add mul q qInv rhoPair) =
    mul (rSign o neg (natSum lamPair))
        (mul (weylNum z o add mul q qInv lamPair rhoPair)
             (weylDen z o add mul (neg q) (neg qInv) rhoPair)) := by
  rw [weylNum_neg_factor hR q qInv lamPair rhoPair hRho,
      weylDen_neg_factor hR q qInv rhoPair hRho,
      rSign_add hR,
      hR.2.2.2.2.1 (rSign o neg (natSum lamPair)),
      hR.2.2.2.2.1 (rSign o neg (natSum lamPair)),
      hR.2.2.2.2.1 (rSign o neg (natSum (fun α => rhoPair α - 1))),
      r_mul_comm_left hR (rSign o neg (natSum (fun α => rhoPair α - 1)))
        (weylNum z o add mul q qInv lamPair rhoPair)]

private theorem weylNum_pos {R : Type} {z o : R} {add mul : R → R → R} {neg : R → R}
    {pos : R → Prop} (hR : IsCommRing R z o add mul neg)
    (hPos : IsPosCone R z o add mul neg pos) {q qInv : R}
    (hq : pos q) (hqInv : pos qInv) :
    ∀ {Npos : Nat} (lamPair rhoPair : Fin Npos → Nat), (∀ α, 0 < rhoPair α) →
      pos (weylNum z o add mul q qInv lamPair rhoPair)
  | 0, _, _, _ => hPos.1
  | _ + 1, lamPair, rhoPair, hRho => by
    simp only [weylNum, finProd]
    have h0 : 0 < lamPair ⟨0, Nat.zero_lt_succ _⟩ + rhoPair ⟨0, Nat.zero_lt_succ _⟩ := by
      have := hRho ⟨0, Nat.zero_lt_succ _⟩; omega
    exact hPos.2.2.1 _ _
      (qInt_pos hR hPos hq hqInv _ h0)
      (weylNum_pos hR hPos hq hqInv
        (fun i => lamPair ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
        (fun i => rhoPair ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
        (fun i => hRho ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩))

private theorem weylDen_pos {R : Type} {z o : R} {add mul : R → R → R} {neg : R → R}
    {pos : R → Prop} (hR : IsCommRing R z o add mul neg)
    (hPos : IsPosCone R z o add mul neg pos) {q qInv : R}
    (hq : pos q) (hqInv : pos qInv) :
    ∀ {Npos : Nat} (rhoPair : Fin Npos → Nat), (∀ α, 0 < rhoPair α) →
      pos (weylDen z o add mul q qInv rhoPair)
  | 0, _, _ => hPos.1
  | _ + 1, rhoPair, hRho => by
    simp only [weylDen, finProd]
    exact hPos.2.2.1 _ _
      (qInt_pos hR hPos hq hqInv _ (hRho ⟨0, Nat.zero_lt_succ _⟩))
      (weylDen_pos hR hPos hq hqInv
        (fun i => rhoPair ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
        (fun i => hRho ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩))

private theorem weyl_neg_obstruction {R : Type} {z o : R} {add mul : R → R → R} {neg : R → R}
    {pos : R → Prop} (hR : IsCommRing R z o add mul neg)
    (hPos : IsPosCone R z o add mul neg pos) {q qInv : R}
    (hq : pos q) (hqInv : pos qInv)
    {Npos : Nat} (lamPair rhoPair : Fin Npos → Nat) (hRho : ∀ α, 0 < rhoPair α)
    (hOdd : natSum lamPair % 2 = 1) :
    pos (neg (mul (weylNum z o add mul (neg q) (neg qInv) lamPair rhoPair)
                  (weylDen z o add mul (neg q) (neg qInv) rhoPair))) := by
  rw [weylNum_neg_factor hR q qInv lamPair rhoPair hRho,
      weylDen_neg_factor hR q qInv rhoPair hRho,
      r_mul4 hR, rSign_add hR,
      hR.2.2.2.2.1 (rSign o neg (natSum lamPair)),
      rSign_sq hR, r_mul_one hR]
  have hS : rSign o neg (natSum lamPair) = neg o := by
    simp only [rSign, hOdd, Nat.one_ne_zero, ite_false]
  rw [hS, r_neg_one_mul hR, r_neg_neg hR]
  exact hPos.2.2.1 _ _ (weylNum_pos hR hPos hq hqInv lamPair rhoPair hRho)
                       (weylDen_pos hR hPos hq hqInv rhoPair hRho)

-- ============================================================================
-- Section 3: Universal Sign-Twist & Bicharacter Drinfeld Twist (Part 2)
-- ============================================================================

private theorem intSum_congr {k : Nat} {f g : Fin k → Int} (h : ∀ i, f i = g i) :
    intSum f = intSum g := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [intSum]
    rw [h ⟨0, Nat.zero_lt_succ m⟩,
        ih (f := fun i => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
           (g := fun i => g ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
           (fun i => h ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)]

private theorem intSum_mul_left {k : Nat} (c : Int) (f : Fin k → Int) :
    intSum (fun i => c * f i) = c * intSum f := by
  induction k with
  | zero => simp only [intSum, Int.mul_zero]
  | succ m ih =>
    simp only [intSum]
    rw [ih (fun i => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩), Int.mul_add]

private theorem part2a_universal {R : Type} {z o : R} {add mul : R → R → R} {neg : R → R}
    {r : Nat} {A : Fin r → Fin r → Int} {d c : Fin r → Nat}
    (hR : IsCommRing R z o add mul neg) (hC : IsCartanDatum A d) (hRho : IsTwoRhoCoeffs A c) :
    (∀ (i j : Fin r) (k : Nat),
      ((d i : Int) * (k : Int) * (1 - A i j - (k : Int)) - (d i : Int) * A i j * (k : Int)) % 2 = 0) ∧
    (∀ i : Fin r, dynkinTau o neg A d i i = o) ∧
    (∀ i j : Fin r, i ≠ j →
      mul (dynkinTau o neg A d i j) (dynkinTau o neg A d j i) =
      rSignInt o neg ((d i : Int) * A i j)) ∧
    (∀ i : Fin r, sigmaSign o neg d i (simpleRootCoord A i) = o) ∧
    (∀ i j : Fin r, sigmaSign o neg d i (simpleRootCoord A j) =
      rSignInt o neg ((d i : Int) * A i j)) ∧
    (∀ k : Fin r, twoRhoPair d c (simpleRootCoord A k) % 2 = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j k
    have hFactor :
        (d i : Int) * (k : Int) * (1 - A i j - (k : Int)) - (d i : Int) * A i j * (k : Int) =
        (d i : Int) * ((k : Int) * (1 - (k : Int)) - 2 * (A i j * (k : Int))) := by
      rw [Int.mul_assoc (d i : Int) (k : Int), Int.mul_assoc (d i : Int) (A i j) (k : Int),
          ← Int.mul_sub]
      congr 1
      rw [Int.mul_sub, Int.mul_sub, Int.mul_sub (k : Int) 1 (k : Int),
          Int.mul_one, Int.mul_comm (A i j) (k : Int)]
      omega
    rw [hFactor]
    have hEvenK : ((k : Int) * (1 - (k : Int))) % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk
      · have hk' : (k : Int) = 2 * ((k / 2 : Nat) : Int) := by omega
        rw [hk', Int.mul_assoc]; omega
      · have hk' : (k : Int) = 2 * ((k / 2 : Nat) : Int) + 1 := by omega
        have h1k : 1 - (k : Int) = 2 * (-((k / 2 : Nat) : Int)) := by omega
        rw [h1k, ← Int.mul_assoc, Int.mul_comm (k : Int) 2, Int.mul_assoc]; omega
    have hSub : ((k : Int) * (1 - (k : Int)) - 2 * (A i j * (k : Int))) % 2 = 0 := by omega
    have hMul : ∀ (x y : Int), y % 2 = 0 → (x * y) % 2 = 0 := by
      intro x y hy
      have hy' : y = 2 * (y / 2) := by omega
      rw [hy', ← Int.mul_assoc, Int.mul_comm x 2, Int.mul_assoc]; omega
    exact hMul (d i : Int) _ hSub
  · intro i
    simp only [dynkinTau, Nat.lt_irrefl, ite_false]
  · intro i j hij
    simp only [dynkinTau]
    have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hnot : ¬ (j.1 < i.1) := by omega
      rw [if_pos hlt, if_neg hnot, r_mul_one hR]
    · have hnot : ¬ (i.1 < j.1) := by omega
      rw [if_neg hnot, if_pos hgt, hR.2.2.2.2.2.2.1, hC.2.2.2 j i]
  · intro i
    have h2 : weightRootPair d (simpleRootCoord A i) i % 2 = 0 := by
      simp only [weightRootPair, simpleRootCoord, hC.2.1 i]; omega
    simp only [sigmaSign, rSignInt, h2, ite_true]
  · intro i j
    rfl
  · intro k
    simp only [twoRhoPair, simpleRootCoord]
    have hEq : intSum (fun j => (c j : Int) * (d j : Int) * A j k) =
        intSum (fun j => (d k : Int) * (A k j * (c j : Int))) := by
      apply intSum_congr
      intro j
      have hSym := hC.2.2.2 j k
      rw [Int.mul_assoc (c j : Int) (d j : Int) (A j k), hSym,
          Int.mul_comm (c j : Int) ((d k : Int) * A k j),
          Int.mul_assoc (d k : Int) (A k j) (c j : Int)]
    rw [hEq, intSum_mul_left, hRho k]
    omega

private theorem int_mod2_cases (x : Int) : x % 2 = 0 ∨ x % 2 = 1 := by omega

private theorem bSign_xor {R : Type} {z o : R} {add mul : R → R → R} {neg : R → R}
    (hR : IsCommRing R z o add mul neg) (a b : Bool) :
    bSign o neg (xor a b) = mul (bSign o neg a) (bSign o neg b) := by
  cases a <;> cases b
  · change o = mul o o; exact (hR.2.2.2.2.2.2.1 o).symm
  · change neg o = mul o (neg o); exact (hR.2.2.2.2.2.2.1 (neg o)).symm
  · change neg o = mul (neg o) o; exact (r_mul_one hR (neg o)).symm
  · change o = mul (neg o) (neg o); rw [r_neg_one_mul hR, r_neg_neg hR]

private theorem bSign_rSignInt {R : Type} {o : R} {neg : R → R} (x : Int) :
    bSign o neg (x % 2 != 0) = rSignInt o neg x := by
  simp only [bSign, rSignInt]
  rcases int_mod2_cases x with hx | hx
  · rw [hx]; rfl
  · rw [hx]; rfl

private theorem int_add_mod2_ne (x y : Int) :
    ((x + y) % 2 != 0) = xor (x % 2 != 0) (y % 2 != 0) := by
  rcases int_mod2_cases x with hx | hx <;>
  rcases int_mod2_cases y with hy | hy
  · have hxy : (x + y) % 2 = 0 := by omega
    rw [hx, hy, hxy]; rfl
  · have hxy : (x + y) % 2 = 1 := by omega
    rw [hx, hy, hxy]; rfl
  · have hxy : (x + y) % 2 = 1 := by omega
    rw [hx, hy, hxy]; rfl
  · have hxy : (x + y) % 2 = 0 := by omega
    rw [hx, hy, hxy]; rfl

private theorem int_neg_mod2_ne (x : Int) :
    ((-x) % 2 != 0) = (x % 2 != 0) := by
  rcases int_mod2_cases x with hx | hx
  · have hnx : (-x) % 2 = 0 := by omega
    rw [hx, hnx]
  · have hnx : (-x) % 2 = 1 := by omega
    rw [hx, hnx]

private theorem boolRowSum_xor :
    ∀ {k : Nat} (f g : Fin k → Bool),
      boolBilin.rowSum (fun i => xor (f i) (g i)) =
      xor (boolBilin.rowSum f) (boolBilin.rowSum g)
  | 0, _, _ => rfl
  | _ + 1, f, g => by
    simp only [boolBilin.rowSum]
    rw [boolRowSum_xor (fun i => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
                       (fun i => g ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)]
    cases f ⟨0, Nat.zero_lt_succ _⟩ <;> cases g ⟨0, Nat.zero_lt_succ _⟩ <;>
      cases boolBilin.rowSum (fun i => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) <;>
      cases boolBilin.rowSum (fun i => g ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) <;> rfl

private theorem boolRowSum_congr :
    ∀ {k : Nat} {f g : Fin k → Bool}, (∀ i, f i = g i) →
      boolBilin.rowSum f = boolBilin.rowSum g
  | 0, _, _, _ => rfl
  | _ + 1, f, g, h => by
    simp only [boolBilin.rowSum]
    rw [h ⟨0, Nat.zero_lt_succ _⟩,
        boolRowSum_congr (fun i => h ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)]

private theorem boolBilin_add_left {r : Nat} (M : Fin r → Fin r → Bool)
    (lam1 lam2 mu : Fin r → Int) :
    boolBilin M (fun i => lam1 i + lam2 i) mu =
    xor (boolBilin M lam1 mu) (boolBilin M lam2 mu) := by
  simp only [boolBilin]
  rw [← boolRowSum_xor]
  apply boolRowSum_congr
  intro a
  rw [← boolRowSum_xor]
  apply boolRowSum_congr
  intro b
  rw [int_add_mod2_ne]
  cases M a b <;> cases (lam1 a % 2 != 0) <;> cases (lam2 a % 2 != 0) <;>
    cases (mu b % 2 != 0) <;> rfl

private theorem boolBilin_add_right {r : Nat} (M : Fin r → Fin r → Bool)
    (lam mu1 mu2 : Fin r → Int) :
    boolBilin M lam (fun i => mu1 i + mu2 i) =
    xor (boolBilin M lam mu1) (boolBilin M lam mu2) := by
  simp only [boolBilin]
  rw [← boolRowSum_xor]
  apply boolRowSum_congr
  intro a
  rw [← boolRowSum_xor]
  apply boolRowSum_congr
  intro b
  rw [int_add_mod2_ne]
  cases M a b <;> cases (lam a % 2 != 0) <;> cases (mu1 b % 2 != 0) <;>
    cases (mu2 b % 2 != 0) <;> rfl

private theorem boolBilin_neg_left {r : Nat} (M : Fin r → Fin r → Bool)
    (lam mu : Fin r → Int) :
    boolBilin M (fun i => -lam i) mu = boolBilin M lam mu := by
  simp only [boolBilin]
  apply boolRowSum_congr; intro a
  apply boolRowSum_congr; intro b
  rw [int_neg_mod2_ne]

private theorem boolBilin_neg_right {r : Nat} (M : Fin r → Fin r → Bool)
    (lam mu : Fin r → Int) :
    boolBilin M lam (fun i => -mu i) = boolBilin M lam mu := by
  simp only [boolBilin]
  apply boolRowSum_congr; intro a
  apply boolRowSum_congr; intro b
  rw [int_neg_mod2_ne]

private theorem part2b_drinfeld_twist {R : Type} {z o : R} {add mul : R → R → R} {neg : R → R}
    {r : Nat} {A : Fin r → Fin r → Int} {d : Fin r → Nat} {M : Fin r → Fin r → Bool}
    (hR : IsCommRing R z o add mul neg) :
    (∀ lam mu nu,
      mul (bSign o neg (boolBilin M lam mu))
          (bSign o neg (boolBilin M (fun i => lam i + mu i) nu)) =
      mul (bSign o neg (boolBilin M mu nu))
          (bSign o neg (boolBilin M lam (fun i => mu i + nu i)))) ∧
    (∀ lam, bSign o neg (boolBilin M lam (fun i => -lam i)) =
            bSign o neg (boolBilin M (fun i => -lam i) lam)) ∧
    (IsDrinfeldTwistMatrix A d M →
      ∀ (lam mu : Fin r → Int) (i : Fin r),
        mul (bSign o neg (boolBilin M (fun k => lam k + simpleRootCoord A i k) mu))
            (bSign o neg (boolBilin M lam mu)) =
        mul (bSign o neg (boolBilin M (fun k => lam k + mu k) (simpleRootCoord A i)))
            (mul (bSign o neg (boolBilin M lam (simpleRootCoord A i)))
                 (sigmaSign o neg d i mu))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro lam mu nu
    rw [← bSign_xor hR, ← bSign_xor hR, boolBilin_add_left, boolBilin_add_right]
    congr 1
    cases boolBilin M lam mu <;> cases boolBilin M lam nu <;> cases boolBilin M mu nu <;> rfl
  · intro lam
    rw [boolBilin_neg_right, boolBilin_neg_left]
  · intro hM lam mu i
    simp only [sigmaSign]
    rw [← bSign_rSignInt, ← bSign_xor hR, ← bSign_xor hR, ← bSign_xor hR,
        boolBilin_add_left, boolBilin_add_left, ← hM.1 mu i]
    congr 1
    cases boolBilin M lam mu <;> cases boolBilin M (simpleRootCoord A i) mu <;>
      cases boolBilin M lam (simpleRootCoord A i) <;>
      cases boolBilin M mu (simpleRootCoord A i) <;> rfl

-- ============================================================================
-- Section 4: Sparse intSum Helpers & Infinite Families A_n, B_n, C_n, D_n (Part 3a)
-- ============================================================================

private theorem intSum_zero : ∀ {k : Nat} (f : Fin k → Int), (∀ i, f i = 0) → intSum f = 0
  | 0, _, _ => rfl
  | _ + 1, f, hf => by
    simp only [intSum]
    rw [hf ⟨0, Nat.zero_lt_succ _⟩,
        intSum_zero (fun i => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
          (fun i => hf ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩),
        Int.zero_add]

private theorem intSum_extract :
    ∀ {k : Nat} (a : Fin k) (f : Fin k → Int),
      intSum f = f a + intSum (fun j => if j = a then 0 else f j)
  | 0, a, _ => absurd a.2 (Nat.not_lt_zero a.1)
  | m + 1, ⟨0, _⟩, f => by
    simp only [intSum, ite_true, Int.zero_add]
    exact congrArg (f ⟨0, Nat.zero_lt_succ m⟩ + ·) (intSum_congr (fun j => by
      have hne : (⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ : Fin (m + 1)) ≠ ⟨0, Nat.zero_lt_succ m⟩ := by
        intro h; cases h
      rw [if_neg hne]))
  | m + 1, ⟨a + 1, ha⟩, f => by
    simp only [intSum]
    have hne0 : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) ≠ ⟨a + 1, ha⟩ := by
      intro h; cases h
    rw [if_neg hne0]
    have ih := intSum_extract ⟨a, Nat.lt_of_succ_lt_succ ha⟩
      (fun j : Fin m => f ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)
    rw [ih]
    have hCongr : intSum (fun j : Fin m =>
        if j = ⟨a, Nat.lt_of_succ_lt_succ ha⟩ then 0 else f ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) =
      intSum (fun j : Fin m =>
        if (⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ : Fin (m + 1)) = ⟨a + 1, ha⟩ then 0
        else f ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) := by
      apply intSum_congr
      intro j
      rcases Decidable.em (j.1 = a) with hj | hj
      · have h1 : j = ⟨a, Nat.lt_of_succ_lt_succ ha⟩ := Fin.ext hj
        have h2 : (⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ : Fin (m + 1)) = ⟨a + 1, ha⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [if_pos h1, if_pos h2]
      · have h1 : j ≠ ⟨a, Nat.lt_of_succ_lt_succ ha⟩ := fun h => hj (congrArg Fin.val h)
        have h2 : (⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ : Fin (m + 1)) ≠ ⟨a + 1, ha⟩ := by
          intro h; exact hj (by have := congrArg Fin.val h; dsimp only at this; omega)
        rw [if_neg h1, if_neg h2]
    rw [hCongr, ← Int.add_assoc, Int.add_comm (f ⟨0, Nat.zero_lt_succ m⟩), Int.add_assoc]

private theorem intSum_single {k : Nat} (a : Fin k) (f : Fin k → Int)
    (h : ∀ j, j ≠ a → f j = 0) : intSum f = f a := by
  rw [intSum_extract a f, intSum_zero _ (fun j => by
    rcases Decidable.em (j = a) with rfl | hne
    · simp only [ite_true]
    · simp only [hne, ite_false]; exact h j hne)]
  omega

private theorem intSum_pair {k : Nat} (a b : Fin k) (hab : a ≠ b) (f : Fin k → Int)
    (h : ∀ j, j ≠ a → j ≠ b → f j = 0) : intSum f = f a + f b := by
  rw [intSum_extract a f, intSum_single b _ (fun j hjb => by
    rcases Decidable.em (j = a) with rfl | hja
    · simp only [ite_true]
    · simp only [hja, ite_false]; exact h j hja hjb)]
  rw [if_neg hab.symm]

private theorem intSum_triple {k : Nat} (a b c : Fin k) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (f : Fin k → Int) (h : ∀ j, j ≠ a → j ≠ b → j ≠ c → f j = 0) :
    intSum f = f a + f b + f c := by
  rw [intSum_extract a f, intSum_pair b c hbc _ (fun j hjb hjc => by
    rcases Decidable.em (j = a) with rfl | hja
    · simp only [ite_true]
    · simp only [hja, ite_false]; exact h j hja hjb hjc)]
  rw [if_neg hab.symm, if_neg hac.symm]; omega

private theorem intSum_quad {k : Nat} (a b c d : Fin k)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (f : Fin k → Int) (h : ∀ j, j ≠ a → j ≠ b → j ≠ c → j ≠ d → f j = 0) :
    intSum f = f a + f b + f c + f d := by
  rw [intSum_extract a f, intSum_triple b c d hbc hbd hcd _ (fun j hjb hjc hjd => by
    rcases Decidable.em (j = a) with rfl | hja
    · simp only [ite_true]
    · simp only [hja, ite_false]; exact h j hja hjb hjc hjd)]
  rw [if_neg hab.symm, if_neg hac.symm, if_neg had.symm]; omega

private theorem family_A (n : Nat) (hn : 1 ≤ n) :
    IsCartanDatum (cartanA n) (symmA n) ∧
    IsTwoRhoCoeffs (cartanA n) (twoRhoA n) ∧
    (IsPivotalNegQInvariant (symmA n) (twoRhoA n) ↔ n % 2 = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun _ => Nat.zero_lt_one, fun i => by simp only [cartanA, ite_true], ?_, ?_⟩
    · intro i j hij
      have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
      simp only [cartanA, hne, ite_false]
      split <;> omega
    · intro i j
      simp only [symmA, cartanA]
      rcases Decidable.em (i.1 = j.1) with heq | hne
      · simp only [heq, ite_true]
      · have hne' : j.1 ≠ i.1 := fun h => hne h.symm
        simp only [hne, hne', ite_false]
        rcases Decidable.em (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) with hadj | hnadj
        · have hadj' : j.1 + 1 = i.1 ∨ i.1 + 1 = j.1 := hadj.symm
          rw [if_pos hadj, if_pos hadj']
        · have hnadj' : ¬ (j.1 + 1 = i.1 ∨ i.1 + 1 = j.1) := fun h => hnadj h.symm
          rw [if_neg hnadj, if_neg hnadj']
  · intro i
    rcases Decidable.em (n = 1) with rfl | hn2
    · rw [intSum_single i _ (fun j hji => absurd (Fin.ext (by have := i.2; have := j.2; omega)) hji)]
      simp only [cartanA, twoRhoA, ite_true]
      have : i.1 = 0 := by omega
      rw [this]; rfl
    · rcases Decidable.em (i.1 = 0) with hi0 | hi0
      · have hi1 : 1 < n := by omega
        rw [intSum_pair i ⟨1, hi1⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega) _
          (fun j hji hj1 => by
            have h1 : j.1 ≠ i.1 := fun h => hji (Fin.ext h)
            have h2 : j.1 ≠ 1 := fun h => hj1 (Fin.ext h)
            simp only [cartanA]
            rw [if_neg (by omega), if_neg (by omega), Int.zero_mul])]
        simp only [cartanA, twoRhoA, hi0, ite_true, true_or]
        have h01 : ¬ ((0 : Nat) = 1) := by omega
        rw [if_neg h01]
        omega
      · rcases Decidable.em (i.1 + 1 = n) with hilast | hilast
        · have hip : i.1 - 1 < n := by omega
          rw [intSum_pair i ⟨i.1 - 1, hip⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega) _
            (fun j hji hjp => by
              have h1 : j.1 ≠ i.1 := fun h => hji (Fin.ext h)
              have h2 : j.1 ≠ i.1 - 1 := fun h => hjp (Fin.ext h)
              simp only [cartanA]
              rw [if_neg (by omega), if_neg (by omega), Int.zero_mul])]
          simp only [cartanA, twoRhoA, ite_true]
          rw [if_neg (by omega : ¬ (i.1 = i.1 - 1)), if_pos (by omega : i.1 + 1 = i.1 - 1 ∨ i.1 - 1 + 1 = i.1)]
          have hSub1 : n - i.1 = 1 := by omega
          have hSub2 : n - (i.1 - 1) = 2 := by omega
          have hPred : i.1 - 1 + 1 = i.1 := by omega
          rw [hSub1, hSub2, hPred]; omega
        · have hip : i.1 - 1 < n := by omega
          have hin : i.1 + 1 < n := by omega
          rw [intSum_triple i ⟨i.1 - 1, hip⟩ ⟨i.1 + 1, hin⟩
            (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
            (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
            (fun h => by have := congrArg Fin.val h; dsimp only at this; omega) _
            (fun j hji hjp hjn => by
              have h1 : j.1 ≠ i.1 := fun h => hji (Fin.ext h)
              have h2 : j.1 ≠ i.1 - 1 := fun h => hjp (Fin.ext h)
              have h3 : j.1 ≠ i.1 + 1 := fun h => hjn (Fin.ext h)
              simp only [cartanA]
              rw [if_neg (by omega), if_neg (by omega), Int.zero_mul])]
          simp only [cartanA, twoRhoA, ite_true, true_or]
          rw [if_neg (by omega : ¬ (i.1 = i.1 - 1)),
              if_pos (by omega : i.1 + 1 = i.1 - 1 ∨ i.1 - 1 + 1 = i.1),
              if_neg (by omega : ¬ (i.1 = i.1 + 1)),
              ]
          have hPred : i.1 - 1 + 1 = i.1 := by omega
          have hSubP : n - (i.1 - 1) = (n - i.1) + 1 := by omega
          have hSubN : n - i.1 = (n - (i.1 + 1)) + 1 := by omega
          rw [hPred, hSubP, hSubN]
          push_cast
          have hAlg : ∀ (x y : Int),
              2 * ((x + 1) * (y + 1)) + -1 * (x * (y + 1 + 1)) + -1 * ((x + 1 + 1) * y) = 2 := by
            intro x y
            have : (x + 1) * (y + 1) = x * y + x + y + 1 := by
              rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]; omega
            have : x * (y + 1 + 1) = x * y + 2 * x := by
              rw [Int.mul_add, Int.mul_add, Int.mul_one]; omega
            have : (x + 1 + 1) * y = x * y + 2 * y := by
              rw [Int.add_mul, Int.add_mul, Int.one_mul]; omega
            omega
          exact hAlg (i.1 : Int) ((n - (i.1 + 1) : Nat) : Int)
  · constructor
    · intro hInv
      have h0 := hInv ⟨0, by omega⟩
      simp only [twoRhoA, symmA, Nat.zero_add, Nat.sub_zero, Nat.one_mul, Nat.mul_one] at h0
      exact h0
    · intro hEven j
      simp only [twoRhoA, symmA, Nat.mul_one]
      rcases Nat.mod_two_eq_zero_or_one j.1 with hj | hj
      · have hSub : (n - j.1) % 2 = 0 := by omega
        have hEq : n - j.1 = 2 * ((n - j.1) / 2) := by omega
        rw [hEq, ← Nat.mul_assoc, Nat.mul_comm (j.1 + 1) 2, Nat.mul_assoc]; omega
      · have hEq : j.1 + 1 = 2 * ((j.1 + 1) / 2) := by omega
        rw [hEq, Nat.mul_assoc]; omega

private theorem family_B (n : Nat) (hn : 2 ≤ n) :
    IsCartanDatum (cartanB n) (symmB n) ∧
    IsTwoRhoCoeffs (cartanB n) (twoRhoB n) ∧
    (IsPivotalNegQInvariant (symmB n) (twoRhoB n) ↔ n % 2 = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun i => by simp only [symmB]; split <;> omega,
            fun i => by simp only [cartanB, ite_true], ?_, ?_⟩
    · intro i j hij
      have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
      simp only [cartanB, hne, ite_false]
      split <;> omega
    · intro i j
      simp only [symmB, cartanB]
      rcases Decidable.em (i.1 = j.1) with heq | hne
      · simp only [heq, ite_true]
      · have hne' : j.1 ≠ i.1 := fun h => hne h.symm
        simp only [hne, hne', ite_false]
        rcases Decidable.em (i.1 + 1 = n ∧ j.1 + 2 = n) with h1 | h1
        · rw [if_pos h1.1, if_pos h1, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
          rfl
        · rcases Decidable.em (j.1 + 1 = n ∧ i.1 + 2 = n) with h2 | h2
          · rw [if_neg (by omega), if_neg h1, if_pos (by omega), if_pos h2.1, if_pos h2]
            rfl
          · rw [if_neg h1, if_neg h2]
            rcases Decidable.em (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) with hadj | hnadj
            · have hiN : ¬ (i.1 + 1 = n) := by omega
              have hjN : ¬ (j.1 + 1 = n) := by omega
              rw [if_neg hiN, if_neg hjN, if_pos hadj, if_pos hadj.symm]
            · have hnadj' : ¬ (j.1 + 1 = i.1 ∨ i.1 + 1 = j.1) := fun h => hnadj h.symm
              rw [if_neg hnadj, if_neg hnadj', Int.mul_zero, Int.mul_zero]
  · intro i
    rcases Decidable.em (i.1 = 0) with hi0 | hi0
    · have hi1 : 1 < n := by omega
      rw [intSum_pair i ⟨1, hi1⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega) _
        (fun j hji hj1 => by
          have h1 : j.1 ≠ i.1 := fun h => hji (Fin.ext h)
          have h2 : j.1 ≠ 1 := fun h => hj1 (Fin.ext h)
          simp only [cartanB]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), Int.zero_mul])]
      simp only [cartanB, twoRhoB, hi0, ite_true, true_or]
      rw [if_neg (by omega : ¬ ((0 : Nat) = 1)),
          if_neg (by omega : ¬ (0 + 1 = n ∧ 1 + 2 = n))]
      omega
    · rcases Decidable.em (i.1 + 1 = n) with hilast | hilast
      · have hip : i.1 - 1 < n := by omega
        rw [intSum_pair i ⟨i.1 - 1, hip⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega) _
          (fun j hji hjp => by
            have h1 : j.1 ≠ i.1 := fun h => hji (Fin.ext h)
            have h2 : j.1 ≠ i.1 - 1 := fun h => hjp (Fin.ext h)
            simp only [cartanB]
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), Int.zero_mul])]
        simp only [cartanB, twoRhoB, ite_true]
        rw [if_neg (by omega : ¬ (i.1 = i.1 - 1)),
            if_pos (by omega : i.1 + 1 = n ∧ i.1 - 1 + 2 = n)]
        have h1 : i.1 + 1 = n := hilast
        have h2 : 2 * n - 1 - i.1 = n := by omega
        have h3 : i.1 - 1 + 1 = n - 1 := by omega
        have h4 : 2 * n - 1 - (i.1 - 1) = n + 1 := by omega
        rw [h1, h2, h3, h4]
        have hNm1 : ((n - 1 : Nat) : Int) = (n : Int) - 1 := by omega
        push_cast; rw [hNm1]
        have hAlg : ∀ x : Int, 2 * (x * x) + -2 * ((x - 1) * (x + 1)) = 2 := by
          intro x
          have : (x - 1) * (x + 1) = x * x - 1 := by
            rw [Int.sub_mul, Int.mul_add, Int.mul_one, Int.one_mul]; omega
          omega
        exact hAlg (n : Int)
      · have hip : i.1 - 1 < n := by omega
        have hin : i.1 + 1 < n := by omega
        rw [intSum_triple i ⟨i.1 - 1, hip⟩ ⟨i.1 + 1, hin⟩
          (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
          (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
          (fun h => by have := congrArg Fin.val h; dsimp only at this; omega) _
          (fun j hji hjp hjn => by
            have h1 : j.1 ≠ i.1 := fun h => hji (Fin.ext h)
            have h2 : j.1 ≠ i.1 - 1 := fun h => hjp (Fin.ext h)
            have h3 : j.1 ≠ i.1 + 1 := fun h => hjn (Fin.ext h)
            simp only [cartanB]
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), Int.zero_mul])]
        simp only [cartanB, twoRhoB, ite_true, true_or]
        rw [if_neg (by omega : ¬ (i.1 = i.1 - 1)),
            if_neg (by omega : ¬ (i.1 + 1 = n ∧ i.1 - 1 + 2 = n)),
            if_pos (by omega : i.1 + 1 = i.1 - 1 ∨ i.1 - 1 + 1 = i.1),
            if_neg (by omega : ¬ (i.1 = i.1 + 1)),
            if_neg (by omega : ¬ (i.1 + 1 = n ∧ i.1 + 1 + 2 = n)),
            ]
        have hPred : i.1 - 1 + 1 = i.1 := by omega
        have hSubP : 2 * n - 1 - (i.1 - 1) = (2 * n - 1 - i.1) + 1 := by omega
        have hSubN : 2 * n - 1 - i.1 = (2 * n - 1 - (i.1 + 1)) + 1 := by omega
        rw [hPred, hSubP, hSubN]
        push_cast
        have hAlg : ∀ (x y : Int),
            2 * ((x + 1) * (y + 1)) + -1 * (x * (y + 1 + 1)) + -1 * ((x + 1 + 1) * y) = 2 := by
          intro x y
          have : (x + 1) * (y + 1) = x * y + x + y + 1 := by
            rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]; omega
          have : x * (y + 1 + 1) = x * y + 2 * x := by
            rw [Int.mul_add, Int.mul_add, Int.mul_one]; omega
          have : (x + 1 + 1) * y = x * y + 2 * y := by
            rw [Int.add_mul, Int.add_mul, Int.one_mul]; omega
          omega
        exact hAlg (i.1 : Int) ((2 * n - 1 - (i.1 + 1) : Nat) : Int)
  · constructor
    · intro hInv
      have hLast := hInv ⟨n - 1, by omega⟩
      simp only [twoRhoB, symmB] at hLast
      rw [if_pos (by omega : n - 1 + 1 = n)] at hLast
      have h1 : n - 1 + 1 = n := by omega
      have h2 : 2 * n - 1 - (n - 1) = n := by omega
      rw [h1, h2, Nat.mul_one] at hLast
      rcases Nat.mod_two_eq_zero_or_one n with he | ho
      · exact he
      · let q := n / 2
        have hEq : n = 2 * q + 1 := by omega
        have hOdd : (n * n) % 2 = 1 := by
          rw [hEq, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one,
              Nat.mul_assoc 2 q (2 * q)]; omega
        omega
    · intro hEven j
      simp only [twoRhoB, symmB]
      rcases Decidable.em (j.1 + 1 = n) with hj | hj
      · rw [if_pos hj, Nat.mul_one]
        have h1 : 2 * n - 1 - j.1 = n := by omega
        rw [hj, h1]
        have hEq : n = 2 * (n / 2) := by omega
        rw [hEq, Nat.mul_assoc]; omega
      · rw [if_neg hj]; omega

private theorem family_C (n : Nat) (hn : 2 ≤ n) :
    IsCartanDatum (cartanC n) (symmC n) ∧
    IsTwoRhoCoeffs (cartanC n) (twoRhoC n) ∧
    IsPivotalNegQInvariant (symmC n) (twoRhoC n) := by
  have hTriEven : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
    rcases Nat.mod_two_eq_zero_or_one n with he | ho
    · have hEq : n = 2 * (n / 2) := by omega
      rw [hEq, Nat.mul_assoc]; omega
    · have hEq : n + 1 = 2 * ((n + 1) / 2) := by omega
      rw [hEq, ← Nat.mul_assoc, Nat.mul_comm n 2, Nat.mul_assoc]; omega
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun i => by simp only [symmC]; split <;> omega,
            fun i => by simp only [cartanC, ite_true], ?_, ?_⟩
    · intro i j hij
      have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
      simp only [cartanC, hne, ite_false]
      split <;> omega
    · intro i j
      simp only [symmC, cartanC]
      rcases Decidable.em (i.1 = j.1) with heq | hne
      · simp only [heq, ite_true]
      · have hne' : j.1 ≠ i.1 := fun h => hne h.symm
        simp only [hne, hne', ite_false]
        rcases Decidable.em (i.1 + 2 = n ∧ j.1 + 1 = n) with h1 | h1
        · rw [if_neg (by omega), if_pos h1, if_pos h1.2, if_neg (by omega), if_pos (by omega)]
          rfl
        · rcases Decidable.em (j.1 + 2 = n ∧ i.1 + 1 = n) with h2 | h2
          · rw [if_pos h2.2, if_neg h1, if_pos (by omega), if_neg (by omega), if_pos h2]
            rfl
          · rw [if_neg h1, if_neg h2]
            rcases Decidable.em (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) with hadj | hnadj
            · have hiN : ¬ (i.1 + 1 = n) := by omega
              have hjN : ¬ (j.1 + 1 = n) := by omega
              rw [if_neg hiN, if_neg hjN, if_pos hadj, if_pos hadj.symm]
            · have hnadj' : ¬ (j.1 + 1 = i.1 ∨ i.1 + 1 = j.1) := fun h => hnadj h.symm
              rw [if_neg hnadj, if_neg hnadj', Int.mul_zero, Int.mul_zero]
  · intro i
    rcases Decidable.em (i.1 + 1 = n) with hilast | hilast
    · have hip : i.1 - 1 < n := by omega
      rw [intSum_pair i ⟨i.1 - 1, hip⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega) _
        (fun j hji hjp => by
          have h1 : j.1 ≠ i.1 := fun h => hji (Fin.ext h)
          have h2 : j.1 ≠ i.1 - 1 := fun h => hjp (Fin.ext h)
          simp only [cartanC]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), Int.zero_mul])]
      have hPred : i.1 - 1 + 1 = i.1 := by omega
      simp only [cartanC, twoRhoC, ite_true, hilast]
      rw [if_neg (by omega : ¬ (i.1 = i.1 - 1)),
          if_neg (by omega : ¬ (i.1 + 2 = n ∧ i.1 - 1 + 1 = n)),
          if_pos (Or.inr hPred),
          if_neg (by omega : ¬ (i.1 - 1 + 1 = n))]
      have h1 : i.1 - 1 + 1 = n - 1 := by omega
      have h2 : 2 * n - (i.1 - 1) = n + 2 := by omega
      rw [h1, h2]
      have hTriInt : 2 * ((n * (n + 1) / 2 : Nat) : Int) = (n : Int) * ((n : Int) + 1) := by
        have := congrArg (fun k : Nat => (k : Int)) hTriEven
        push_cast at this; exact this
      have hNm1 : ((n - 1 : Nat) : Int) = (n : Int) - 1 := by omega
      rw [hTriInt]; push_cast; rw [hNm1]
      have hAlg : ∀ x : Int, x * (x + 1) + -1 * ((x - 1) * (x + 2)) = 2 := by
        intro x
        have : x * (x + 1) = x * x + x := by rw [Int.mul_add, Int.mul_one]
        have : (x - 1) * (x + 2) = x * x + x - 2 := by
          rw [Int.sub_mul, Int.mul_add, Int.one_mul]; omega
        omega
      exact hAlg (n : Int)
    · rcases Decidable.em (i.1 = 0) with hi0 | hi0
      · have hi1 : 1 < n := by omega
        rw [intSum_pair i ⟨1, hi1⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega) _
          (fun j hji hj1 => by
            have h1 : j.1 ≠ i.1 := fun h => hji (Fin.ext h)
            have h2 : j.1 ≠ 1 := fun h => hj1 (Fin.ext h)
            simp only [cartanC]
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), Int.zero_mul])]
        simp only [cartanC, twoRhoC, hi0, ite_true]
        rcases Decidable.em (n = 2) with rfl | hn3
        · rfl
        · simp only [true_or, ite_true]
          rw [if_neg (by omega : ¬ ((0 : Nat) + 1 = n)),
              if_neg (by omega : ¬ ((0 : Nat) = 1)),
              if_neg (by omega : ¬ (0 + 2 = n ∧ 1 + 1 = n)),
              if_neg (by omega : ¬ (1 + 1 = n))]
          omega
      · have hip : i.1 - 1 < n := by omega
        have hin : i.1 + 1 < n := by omega
        rw [intSum_triple i ⟨i.1 - 1, hip⟩ ⟨i.1 + 1, hin⟩
          (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
          (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
          (fun h => by have := congrArg Fin.val h; dsimp only at this; omega) _
          (fun j hji hjp hjn => by
            have h1 : j.1 ≠ i.1 := fun h => hji (Fin.ext h)
            have h2 : j.1 ≠ i.1 - 1 := fun h => hjp (Fin.ext h)
            have h3 : j.1 ≠ i.1 + 1 := fun h => hjn (Fin.ext h)
            simp only [cartanC]
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), Int.zero_mul])]
        simp only [cartanC, twoRhoC, ite_true, hilast, ite_false, true_or]
        rw [if_neg (by omega : ¬ (i.1 = i.1 - 1)),
            if_neg (by omega : ¬ (i.1 + 2 = n ∧ i.1 - 1 + 1 = n)),
            if_pos (by omega : i.1 + 1 = i.1 - 1 ∨ i.1 - 1 + 1 = i.1),
            if_neg (by omega : ¬ (i.1 - 1 + 1 = n)),
            if_neg (by omega : ¬ (i.1 = i.1 + 1))]
        rcases Decidable.em (i.1 + 2 = n) with hi2 | hi2
        · rw [if_pos (by omega : i.1 + 2 = n ∧ i.1 + 1 + 1 = n),
              if_pos (by omega : i.1 + 1 + 1 = n)]
          have h1 : i.1 + 1 = n - 1 := by omega
          have h2 : 2 * n - i.1 = n + 2 := by omega
          have h3 : i.1 - 1 + 1 = n - 2 := by omega
          have h4 : 2 * n - (i.1 - 1) = n + 3 := by omega
          rw [h1, h2, h3, h4]
          have hTriInt : -2 * ((n * (n + 1) / 2 : Nat) : Int) = -((n : Int) * ((n : Int) + 1)) := by
            have h1 : 2 * ((n * (n + 1) / 2 : Nat) : Int) = (n : Int) * ((n : Int) + 1) := by
              have h0 := congrArg (fun k : Nat => (k : Int)) hTriEven
              push_cast at h0; exact h0
            omega
          have hNm1 : ((n - 1 : Nat) : Int) = (n : Int) - 1 := by omega
          have hNm2 : ((n - 2 : Nat) : Int) = (n : Int) - 2 := by omega
          rw [hTriInt]; push_cast; rw [hNm1, hNm2]
          have hAlg : ∀ x : Int,
              2 * ((x - 1) * (x + 2)) + -1 * ((x - 2) * (x + 3)) + -(x * (x + 1)) = 2 := by
            intro x
            have : (x - 1) * (x + 2) = x * x + x - 2 := by
              rw [Int.sub_mul, Int.mul_add, Int.one_mul]; omega
            have : (x - 2) * (x + 3) = x * x + x - 6 := by
              rw [Int.sub_mul, Int.mul_add]; omega
            have : x * (x + 1) = x * x + x := by rw [Int.mul_add, Int.mul_one]
            omega
          exact hAlg (n : Int)
        · rw [if_neg (by omega : ¬ (i.1 + 2 = n ∧ i.1 + 1 + 1 = n)),
                            if_neg (by omega : ¬ (i.1 + 1 + 1 = n))]
          have hPred : i.1 - 1 + 1 = i.1 := by omega
          have hSubP : 2 * n - (i.1 - 1) = (2 * n - i.1) + 1 := by omega
          have hSubN : 2 * n - i.1 = (2 * n - (i.1 + 1)) + 1 := by omega
          rw [hPred, hSubP, hSubN]
          push_cast
          have hAlg : ∀ (x y : Int),
              2 * ((x + 1) * (y + 1)) + -1 * (x * (y + 1 + 1)) + -1 * ((x + 1 + 1) * y) = 2 := by
            intro x y
            have : (x + 1) * (y + 1) = x * y + x + y + 1 := by
              rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]; omega
            have : x * (y + 1 + 1) = x * y + 2 * x := by
              rw [Int.mul_add, Int.mul_add, Int.mul_one]; omega
            have : (x + 1 + 1) * y = x * y + 2 * y := by
              rw [Int.add_mul, Int.add_mul, Int.one_mul]; omega
            omega
          exact hAlg (i.1 : Int) ((2 * n - (i.1 + 1) : Nat) : Int)
  · intro j
    simp only [twoRhoC, symmC]
    rcases Decidable.em (j.1 + 1 = n) with hj | hj
    · rw [if_pos hj, if_pos hj]; omega
    · rw [if_neg hj, if_neg hj, Nat.mul_one]
      rcases Nat.mod_two_eq_zero_or_one j.1 with he | ho
      · have hEq : 2 * n - j.1 = 2 * ((2 * n - j.1) / 2) := by omega
        rw [hEq, ← Nat.mul_assoc, Nat.mul_comm (j.1 + 1) 2, Nat.mul_assoc]; omega
      · have hEq : j.1 + 1 = 2 * ((j.1 + 1) / 2) := by omega
        rw [hEq, Nat.mul_assoc]; omega

private theorem family_D (n : Nat) (hn : 4 ≤ n) :
    IsCartanDatum (cartanD n) (symmD n) ∧
    IsTwoRhoCoeffs (cartanD n) (twoRhoD n) ∧
    (IsPivotalNegQInvariant (symmD n) (twoRhoD n) ↔ n % 4 = 0 ∨ n % 4 = 1) := by
  have hTriEven : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
    rcases Nat.mod_two_eq_zero_or_one n with he | ho
    · have hEq : n = 2 * (n / 2) := by omega
      rw [hEq, Nat.mul_assoc]; omega
    · have hEq : n - 1 = 2 * ((n - 1) / 2) := by omega
      rw [hEq, ← Nat.mul_assoc, Nat.mul_comm n 2, Nat.mul_assoc]; omega
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun _ => Nat.zero_lt_one, fun i => by simp only [cartanD, ite_true], ?_, ?_⟩
    · intro i j hij
      have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
      simp only [cartanD, hne, ite_false]
      split <;> omega
    · intro i j
      simp only [symmD, cartanD]
      rcases Decidable.em (i.1 = j.1) with heq | hne
      · simp only [heq, ite_true]
      · have hne' : j.1 ≠ i.1 := fun h => hne h.symm
        simp only [hne, hne', ite_false]
        rcases Decidable.em ((i.1 + 3 = n ∧ j.1 + 1 = n) ∨ (j.1 + 3 = n ∧ i.1 + 1 = n)) with h1 | h1
        · rw [if_pos h1, if_pos h1.symm]
        · have h1' : ¬ ((j.1 + 3 = n ∧ i.1 + 1 = n) ∨ (i.1 + 3 = n ∧ j.1 + 1 = n)) := fun h => h1 h.symm
          rw [if_neg h1, if_neg h1']
          rcases Decidable.em ((i.1 + 2 = n ∧ j.1 + 1 = n) ∨ (j.1 + 2 = n ∧ i.1 + 1 = n)) with h2 | h2
          · rw [if_pos h2, if_pos h2.symm]
          · have h2' : ¬ ((j.1 + 2 = n ∧ i.1 + 1 = n) ∨ (i.1 + 2 = n ∧ j.1 + 1 = n)) := fun h => h2 h.symm
            rw [if_neg h2, if_neg h2']
            rcases Decidable.em (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) with h3 | h3
            · rw [if_pos h3, if_pos h3.symm]
            · have h3' : ¬ (j.1 + 1 = i.1 ∨ i.1 + 1 = j.1) := fun h => h3 h.symm
              rw [if_neg h3, if_neg h3']
  · intro i
    rcases Decidable.em (i.1 + 1 = n) with hiLast | hiLast
    · -- Spinor node n - 1: adjacent only to n - 3
      have hFork : n - 3 < n := by omega
      rw [intSum_pair i ⟨n - 3, hFork⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega) _
        (fun j hji hjf => by
          have h1 : j.1 ≠ i.1 := fun h => hji (Fin.ext h)
          have h2 : j.1 ≠ n - 3 := fun h => hjf (Fin.ext h)
          simp only [cartanD]
          rw [if_neg (by omega), if_neg (by omega)]
          rcases Decidable.em ((i.1 + 2 = n ∧ j.1 + 1 = n) ∨ (j.1 + 2 = n ∧ i.1 + 1 = n)) with hsp | hsp
          · rw [if_pos hsp, Int.zero_mul]
          · rw [if_neg hsp, if_neg (by omega), Int.zero_mul])]
      simp only [cartanD, twoRhoD, ite_true]
      rw [if_pos (by omega : i.1 + 2 ≥ n),
          if_neg (by omega : ¬ (i.1 = n - 3)),
          if_pos (by omega : (i.1 + 3 = n ∧ n - 3 + 1 = n) ∨ (n - 3 + 3 = n ∧ i.1 + 1 = n)),
          if_neg (by omega : ¬ (n - 3 + 2 ≥ n))]
      have h1 : n - 3 + 1 = n - 2 := by omega
      have h2 : 2 * n - 2 - (n - 3) = n + 1 := by omega
      rw [h1, h2]
      have hTriInt : 2 * ((n * (n - 1) / 2 : Nat) : Int) = (n : Int) * ((n : Int) - 1) := by
        have h0 := congrArg (fun k : Nat => (k : Int)) hTriEven
        have hNm1 : ((n - 1 : Nat) : Int) = (n : Int) - 1 := by omega
        rw [Int.natCast_mul, Int.natCast_mul, hNm1] at h0; exact h0
      have hNm2 : ((n - 2 : Nat) : Int) = (n : Int) - 2 := by omega
      rw [hTriInt]; push_cast; rw [hNm2]
      have hAlg : ∀ x : Int, x * (x - 1) + -1 * ((x - 2) * (x + 1)) = 2 := by
        intro x
        have : x * (x - 1) = x * x - x := by rw [Int.mul_sub, Int.mul_one]
        have : (x - 2) * (x + 1) = x * x - x - 2 := by
          rw [Int.sub_mul, Int.mul_add, Int.mul_one]; omega
        omega
      exact hAlg (n : Int)
    · rcases Decidable.em (i.1 + 2 = n) with hiSpin | hiSpin
      · -- Spinor node n - 2: adjacent only to n - 3
        have hFork : n - 3 < n := by omega
        rw [intSum_pair i ⟨n - 3, hFork⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega) _
          (fun j hji hjf => by
            have h1 : j.1 ≠ i.1 := fun h => hji (Fin.ext h)
            have h2 : j.1 ≠ n - 3 := fun h => hjf (Fin.ext h)
            simp only [cartanD]
            rw [if_neg (by omega), if_neg (by omega)]
            rcases Decidable.em ((i.1 + 2 = n ∧ j.1 + 1 = n) ∨ (j.1 + 2 = n ∧ i.1 + 1 = n)) with hsp | hsp
            · rw [if_pos hsp, Int.zero_mul]
            · rw [if_neg hsp, if_neg (by omega), Int.zero_mul])]
        simp only [cartanD, twoRhoD, ite_true]
        rw [if_pos (by omega : i.1 + 2 ≥ n),
            if_neg (by omega : ¬ (i.1 = n - 3)),
            if_neg (by omega : ¬ ((i.1 + 3 = n ∧ n - 3 + 1 = n) ∨ (n - 3 + 3 = n ∧ i.1 + 1 = n))),
            if_neg (by omega : ¬ ((i.1 + 2 = n ∧ n - 3 + 1 = n) ∨ (n - 3 + 2 = n ∧ i.1 + 1 = n))),
            if_pos (by omega : i.1 + 1 = n - 3 ∨ n - 3 + 1 = i.1),
            if_neg (by omega : ¬ (n - 3 + 2 ≥ n))]
        have h1 : n - 3 + 1 = n - 2 := by omega
        have h2 : 2 * n - 2 - (n - 3) = n + 1 := by omega
        rw [h1, h2]
        have hTriInt : 2 * ((n * (n - 1) / 2 : Nat) : Int) = (n : Int) * ((n : Int) - 1) := by
          have h0 := congrArg (fun k : Nat => (k : Int)) hTriEven
          have hNm1 : ((n - 1 : Nat) : Int) = (n : Int) - 1 := by omega
          rw [Int.natCast_mul, Int.natCast_mul, hNm1] at h0; exact h0
        have hNm2 : ((n - 2 : Nat) : Int) = (n : Int) - 2 := by omega
        rw [hTriInt]; push_cast; rw [hNm2]
        have hAlg : ∀ x : Int, x * (x - 1) + -1 * ((x - 2) * (x + 1)) = 2 := by
          intro x
          have : x * (x - 1) = x * x - x := by rw [Int.mul_sub, Int.mul_one]
          have : (x - 2) * (x + 1) = x * x - x - 2 := by
            rw [Int.sub_mul, Int.mul_add, Int.mul_one]; omega
          omega
        exact hAlg (n : Int)
      · rcases Decidable.em (i.1 + 3 = n) with hiFork | hiFork
        · -- Fork node n - 3: adjacent to n - 4, n - 2, n - 1
          have hp : n - 4 < n := by omega
          have h1 : n - 2 < n := by omega
          have h2 : n - 1 < n := by omega
          rw [intSum_quad i ⟨n - 4, hp⟩ ⟨n - 2, h1⟩ ⟨n - 1, h2⟩
            (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
            (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
            (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
            (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
            (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
            (fun h => by have := congrArg Fin.val h; dsimp only at this; omega) _
            (fun j hji hjp hj1 hj2 => by
              have ha : j.1 ≠ i.1 := fun h => hji (Fin.ext h)
              have hb : j.1 ≠ n - 4 := fun h => hjp (Fin.ext h)
              have hc : j.1 ≠ n - 2 := fun h => hj1 (Fin.ext h)
              have hd : j.1 ≠ n - 1 := fun h => hj2 (Fin.ext h)
              simp only [cartanD]
              rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), Int.zero_mul])]
          simp only [cartanD, twoRhoD, ite_true]
          rw [if_neg (by omega : ¬ (i.1 + 2 ≥ n)),
              if_neg (by omega : ¬ (i.1 = n - 4)),
              if_neg (by omega : ¬ ((i.1 + 3 = n ∧ n - 4 + 1 = n) ∨ (n - 4 + 3 = n ∧ i.1 + 1 = n))),
              if_neg (by omega : ¬ ((i.1 + 2 = n ∧ n - 4 + 1 = n) ∨ (n - 4 + 2 = n ∧ i.1 + 1 = n))),
              if_pos (by omega : i.1 + 1 = n - 4 ∨ n - 4 + 1 = i.1),
              if_neg (by omega : ¬ (n - 4 + 2 ≥ n)),
              if_neg (by omega : ¬ (i.1 = n - 2)),
              if_neg (by omega : ¬ ((i.1 + 3 = n ∧ n - 2 + 1 = n) ∨ (n - 2 + 3 = n ∧ i.1 + 1 = n))),
              if_neg (by omega : ¬ ((i.1 + 2 = n ∧ n - 2 + 1 = n) ∨ (n - 2 + 2 = n ∧ i.1 + 1 = n))),
              if_pos (by omega : i.1 + 1 = n - 2 ∨ n - 2 + 1 = i.1),
              if_pos (by omega : n - 2 + 2 ≥ n),
              if_neg (by omega : ¬ (i.1 = n - 1)),
              if_pos (by omega : (i.1 + 3 = n ∧ n - 1 + 1 = n) ∨ (n - 1 + 3 = n ∧ i.1 + 1 = n)),
              if_pos (by omega : n - 1 + 2 ≥ n)]
          have ha : i.1 + 1 = n - 2 := by omega
          have hb : 2 * n - 2 - i.1 = n + 1 := by omega
          have hc : n - 4 + 1 = n - 3 := by omega
          have hd : 2 * n - 2 - (n - 4) = n + 2 := by omega
          rw [ha, hb, hc, hd]
          have hTriInt : -1 * ((n * (n - 1) / 2 : Nat) : Int) + -1 * ((n * (n - 1) / 2 : Nat) : Int) =
              -((n : Int) * ((n : Int) - 1)) := by
            have h0 := congrArg (fun k : Nat => (k : Int)) hTriEven
            have hNm1 : ((n - 1 : Nat) : Int) = (n : Int) - 1 := by omega
            rw [Int.natCast_mul, Int.natCast_mul, hNm1] at h0; omega
          have hNm2 : ((n - 2 : Nat) : Int) = (n : Int) - 2 := by omega
          have hNm3 : ((n - 3 : Nat) : Int) = (n : Int) - 3 := by omega
          have hSum2 : 2 * (((n - 2) * (n + 1) : Nat) : Int) +
              -1 * (((n - 3) * (n + 2) : Nat) : Int) +
              -1 * ((n * (n - 1) / 2 : Nat) : Int) +
              -1 * ((n * (n - 1) / 2 : Nat) : Int) =
              2 * (((n - 2) * (n + 1) : Nat) : Int) +
              -1 * (((n - 3) * (n + 2) : Nat) : Int) +
              (-1 * ((n * (n - 1) / 2 : Nat) : Int) + -1 * ((n * (n - 1) / 2 : Nat) : Int)) := by omega
          rw [hSum2, hTriInt]; push_cast; rw [hNm2, hNm3]
          have hAlg : ∀ x : Int,
              2 * ((x - 2) * (x + 1)) + -1 * ((x - 3) * (x + 2)) + -(x * (x - 1)) = 2 := by
            intro x
            have : (x - 2) * (x + 1) = x * x - x - 2 := by
              rw [Int.sub_mul, Int.mul_add, Int.mul_one]; omega
            have : (x - 3) * (x + 2) = x * x - x - 6 := by
              rw [Int.sub_mul, Int.mul_add]; omega
            have : x * (x - 1) = x * x - x := by rw [Int.mul_sub, Int.mul_one]
            omega
          exact hAlg (n : Int)
        · -- Interior / left-end chain node i < n - 3
          rcases Decidable.em (i.1 = 0) with hi0 | hi0
          · have hi1 : 1 < n := by omega
            rw [intSum_pair i ⟨1, hi1⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega) _
              (fun j hji hj1 => by
                have h1 : j.1 ≠ i.1 := fun h => hji (Fin.ext h)
                have h2 : j.1 ≠ 1 := fun h => hj1 (Fin.ext h)
                simp only [cartanD]
                rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), Int.zero_mul])]
            simp only [cartanD, twoRhoD, hi0, ite_true, true_or]
            rw [if_neg (by omega : ¬ (0 + 2 ≥ n)),
                if_neg (by omega : ¬ ((0 : Nat) = 1)),
                if_neg (by omega : ¬ ((0 + 3 = n ∧ 1 + 1 = n) ∨ (1 + 3 = n ∧ 0 + 1 = n))),
                if_neg (by omega : ¬ ((0 + 2 = n ∧ 1 + 1 = n) ∨ (1 + 2 = n ∧ 0 + 1 = n))),
                if_neg (by omega : ¬ (1 + 2 ≥ n))]
            omega
          · have hip : i.1 - 1 < n := by omega
            have hin : i.1 + 1 < n := by omega
            rw [intSum_triple i ⟨i.1 - 1, hip⟩ ⟨i.1 + 1, hin⟩
              (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
              (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
              (fun h => by have := congrArg Fin.val h; dsimp only at this; omega) _
              (fun j hji hjp hjn => by
                have h1 : j.1 ≠ i.1 := fun h => hji (Fin.ext h)
                have h2 : j.1 ≠ i.1 - 1 := fun h => hjp (Fin.ext h)
                have h3 : j.1 ≠ i.1 + 1 := fun h => hjn (Fin.ext h)
                simp only [cartanD]
                rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), Int.zero_mul])]
            simp only [cartanD, twoRhoD, ite_true, true_or]
            rw [if_neg (by omega : ¬ (i.1 + 2 ≥ n)),
                if_neg (by omega : ¬ (i.1 = i.1 - 1)),
                if_neg (by omega : ¬ ((i.1 + 3 = n ∧ i.1 - 1 + 1 = n) ∨ (i.1 - 1 + 3 = n ∧ i.1 + 1 = n))),
                if_neg (by omega : ¬ ((i.1 + 2 = n ∧ i.1 - 1 + 1 = n) ∨ (i.1 - 1 + 2 = n ∧ i.1 + 1 = n))),
                if_pos (by omega : i.1 + 1 = i.1 - 1 ∨ i.1 - 1 + 1 = i.1),
                if_neg (by omega : ¬ (i.1 - 1 + 2 ≥ n)),
                if_neg (by omega : ¬ (i.1 = i.1 + 1)),
                if_neg (by omega : ¬ ((i.1 + 3 = n ∧ i.1 + 1 + 1 = n) ∨ (i.1 + 1 + 3 = n ∧ i.1 + 1 = n))),
                if_neg (by omega : ¬ ((i.1 + 2 = n ∧ i.1 + 1 + 1 = n) ∨ (i.1 + 1 + 2 = n ∧ i.1 + 1 = n))),
                                if_neg (by omega : ¬ (i.1 + 1 + 2 ≥ n))]
            have hPred : i.1 - 1 + 1 = i.1 := by omega
            have hSubP : 2 * n - 2 - (i.1 - 1) = (2 * n - 2 - i.1) + 1 := by omega
            have hSubN : 2 * n - 2 - i.1 = (2 * n - 2 - (i.1 + 1)) + 1 := by omega
            rw [hPred, hSubP, hSubN]
            push_cast
            have hAlg : ∀ (x y : Int),
                2 * ((x + 1) * (y + 1)) + -1 * (x * (y + 1 + 1)) + -1 * ((x + 1 + 1) * y) = 2 := by
              intro x y
              have : (x + 1) * (y + 1) = x * y + x + y + 1 := by
                rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]; omega
              have : x * (y + 1 + 1) = x * y + 2 * x := by
                rw [Int.mul_add, Int.mul_add, Int.mul_one]; omega
              have : (x + 1 + 1) * y = x * y + 2 * y := by
                rw [Int.add_mul, Int.add_mul, Int.one_mul]; omega
              omega
            exact hAlg (i.1 : Int) ((2 * n - 2 - (i.1 + 1) : Nat) : Int)
  · constructor
    · intro hInv
      have hLast := hInv ⟨n - 1, by omega⟩
      simp only [twoRhoD, symmD, Nat.mul_one] at hLast
      rw [if_pos (by omega : n - 1 + 2 ≥ n)] at hLast
      have h4 : (n * (n - 1)) % 4 = 0 := by omega
      have hMod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
      rcases hMod with h0 | h1 | h2 | h3
      · exact Or.inl h0
      · exact Or.inr h1
      · let q := n / 4
        have hEq1 : n - 1 = 4 * q + 1 := by omega
        have hEq : n = 4 * q + 2 := by omega
        rw [hEq1, hEq, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one,
            Nat.mul_assoc 4 q (4 * q),
            ← Nat.mul_assoc 2 4 q, Nat.mul_comm 2 4, Nat.mul_assoc 4 2 q] at h4
        omega
      · let q := n / 4
        have hEq1 : n - 1 = 4 * q + 2 := by omega
        have hEq : n = 4 * q + 3 := by omega
        rw [hEq1, hEq, Nat.add_mul, Nat.mul_add, Nat.mul_add,
            Nat.mul_assoc 4 q (4 * q), Nat.mul_assoc 4 q 2,
            ← Nat.mul_assoc 3 4 q, Nat.mul_comm 3 4, Nat.mul_assoc 4 3 q] at h4
        omega
    · intro hMod j
      simp only [twoRhoD, symmD, Nat.mul_one]
      rcases Decidable.em (j.1 + 2 ≥ n) with hj | hj
      · rw [if_pos hj]
        rcases hMod with h0 | h1
        · let q := n / 4
          have hEq : n = 4 * q := by omega
          have hProd : n * (n - 1) = 4 * (q * (n - 1)) := by
            rw [← Nat.mul_assoc, ← hEq]
          omega
        · let q := (n - 1) / 4
          have hEq : n - 1 = 4 * q := by omega
          have hProd : n * (n - 1) = 4 * (n * q) := by
            rw [← Nat.mul_assoc, Nat.mul_comm 4 n, Nat.mul_assoc, ← hEq]
          omega
      · rw [if_neg hj]
        rcases Nat.mod_two_eq_zero_or_one j.1 with he | ho
        · have hEq : 2 * n - 2 - j.1 = 2 * ((2 * n - 2 - j.1) / 2) := by omega
          rw [hEq, ← Nat.mul_assoc, Nat.mul_comm (j.1 + 1) 2, Nat.mul_assoc]; omega
        · have hEq : j.1 + 1 = 2 * ((j.1 + 1) / 2) := by omega
          rw [hEq, Nat.mul_assoc]; omega

-- ============================================================================
-- Section 5: Exceptional Types E_6, E_7, E_8, F_4, G_2 & Rank-2 Twists (Part 3b–c)
-- ============================================================================

private theorem exc_E6 :
    IsCartanDatum (cartanE 6) (symmE 6) ∧ IsTwoRhoCoeffs (cartanE 6) twoRhoE6 ∧
    IsPivotalNegQInvariant (symmE 6) twoRhoE6 := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, by intro i; revert i; decide, by intro j; revert j; decide⟩

private theorem exc_E7 :
    IsCartanDatum (cartanE 7) (symmE 7) ∧ IsTwoRhoCoeffs (cartanE 7) twoRhoE7 ∧
    ¬ IsPivotalNegQInvariant (symmE 7) twoRhoE7 := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, by intro i; revert i; decide, ?_⟩
  intro h
  have h6 := h ⟨6, by decide⟩
  revert h6; decide

private theorem exc_E8 :
    IsCartanDatum (cartanE 8) (symmE 8) ∧ IsTwoRhoCoeffs (cartanE 8) twoRhoE8 ∧
    IsPivotalNegQInvariant (symmE 8) twoRhoE8 := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, by intro i; revert i; decide, by intro j; revert j; decide⟩

private theorem exc_F4 :
    IsCartanDatum cartanF4 symmF4 ∧ IsTwoRhoCoeffs cartanF4 twoRhoF4 ∧
    IsPivotalNegQInvariant symmF4 twoRhoF4 := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, by intro i; revert i; decide, by intro j; revert j; decide⟩

private theorem exc_G2 :
    IsCartanDatum cartanG2 symmG2 ∧ IsTwoRhoCoeffs cartanG2 twoRhoG2 ∧
    IsPivotalNegQInvariant symmG2 twoRhoG2 := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, by intro i; revert i; decide, by intro j; revert j; decide⟩

private theorem boolBilin_rank2 (lam mu : Fin 2 → Int) :
    boolBilin rank2TwistMat lam mu =
    ((lam ⟨0, by decide⟩ % 2 != 0) && (mu ⟨1, by decide⟩ % 2 != 0)) := by
  simp only [boolBilin, boolBilin.rowSum, rank2TwistMat]
  cases (lam ⟨0, by decide⟩ % 2 != 0) <;> cases (lam ⟨1, by decide⟩ % 2 != 0) <;>
    cases (mu ⟨0, by decide⟩ % 2 != 0) <;> cases (mu ⟨1, by decide⟩ % 2 != 0) <;> rfl

private theorem rank2_vs_sl2 :
    IsDrinfeldTwistMatrix (cartanA 2) (symmA 2) rank2TwistMat ∧
    IsDrinfeldTwistMatrix (cartanB 2) (symmB 2) rank2TwistMat ∧
    IsDrinfeldTwistMatrix cartanG2 symmG2 rank2TwistMat ∧
    ¬ IsPivotalNegQInvariant (symmA 1) (twoRhoA 1) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro mu ⟨i, hi⟩
    rw [boolBilin_rank2, boolBilin_rank2]
    match i, hi with
    | 0, _ => simp [simpleRootCoord, cartanA, weightRootPair, symmA]
    | 1, _ => simp [simpleRootCoord, cartanA, weightRootPair, symmA]
  · intro ⟨i, hi⟩
    rw [boolBilin_rank2]
    match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl
  · intro mu ⟨i, hi⟩
    rw [boolBilin_rank2, boolBilin_rank2]
    match i, hi with
    | 0, _ => simp [simpleRootCoord, cartanB, weightRootPair, symmB]
    | 1, _ => simp [simpleRootCoord, cartanB, weightRootPair, symmB]
  · intro ⟨i, hi⟩
    rw [boolBilin_rank2]
    match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl
  · intro mu ⟨i, hi⟩
    rw [boolBilin_rank2, boolBilin_rank2]
    match i, hi with
    | 0, _ => simp [simpleRootCoord, cartanG2, weightRootPair, symmG2]
    | 1, _ =>
      simp only [simpleRootCoord, cartanG2, weightRootPair, symmG2]
      have h3 : ((3 : Int) * mu ⟨1, by decide⟩) % 2 = mu ⟨1, by decide⟩ % 2 := by omega
      change xor ((mu ⟨0, by decide⟩ % 2 != 0) && false) (true && (mu ⟨1, by decide⟩ % 2 != 0)) =
             (((3 : Int) * mu ⟨1, by decide⟩) % 2 != 0)
      rw [h3]
      cases (mu ⟨0, by decide⟩ % 2 != 0) <;> cases (mu ⟨1, by decide⟩ % 2 != 0) <;> rfl
  · intro ⟨i, hi⟩
    rw [boolBilin_rank2]
    match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl
  · intro h
    have h0 := h ⟨0, by decide⟩
    revert h0; decide

-- ============================================================================
-- Main Solution
-- ============================================================================

theorem OMA.solution : type_of% @OMA.S_mo_180098.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_,
          family_A, family_B, family_C, family_D,
          exc_E6, exc_E7, exc_E8, exc_F4, exc_G2, rank2_vs_sl2⟩
  · intro R z o add mul neg q qInv hR hInv
    exact ⟨qInt_inv_symm hR q qInv, qInt_neg_parity hR q qInv, qInt_telescope hR hInv⟩
  · intro R z o add mul neg q qInv Npos lamPair rhoPair hR _ hRho
    exact ⟨weylNum_inv_symm hR q qInv lamPair rhoPair,
           weyl_sign_law hR q qInv lamPair rhoPair hRho⟩
  · intro R z o add mul neg pos q qInv Npos lamPair rhoPair hR hPos _ hq hqInv hRho
    exact ⟨weylNum_pos hR hPos hq hqInv lamPair rhoPair hRho,
           weylDen_pos hR hPos hq hqInv rhoPair hRho,
           weyl_neg_obstruction hR hPos hq hqInv lamPair rhoPair hRho⟩
  · intro R z o add mul neg r A d c hR hC hRho
    exact part2a_universal hR hC hRho
  · intro R z o add mul neg r A d M hR
    exact part2b_drinfeld_twist hR
