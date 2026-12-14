import OMAStatements.S_mo_271192

namespace OMA.S_mo_271192

/-! ## Part 1: General Rank-`n` Skew-Symmetric Quiver Mutation -/

private lemma sgnProd_comm (a b : Int) : sgnProd a b = sgnProd b a := by
  unfold sgnProd
  if h1 : 0 < a ∧ 0 < b then
    have h1' : 0 < b ∧ 0 < a := ⟨h1.2, h1.1⟩
    rw [if_pos h1, if_pos h1', Int.mul_comm]
  else if h2 : a < 0 ∧ b < 0 then
    have h1' : ¬(0 < b ∧ 0 < a) := by omega
    have h2' : b < 0 ∧ a < 0 := ⟨h2.2, h2.1⟩
    rw [if_neg h1, if_pos h2, if_neg h1', if_pos h2', Int.mul_comm]
  else
    have h1' : ¬(0 < b ∧ 0 < a) := by omega
    have h2' : ¬(b < 0 ∧ a < 0) := by omega
    simp [h1, h1', h2, h2']

private lemma sgnProd_neg_neg (a b : Int) : sgnProd (-a) (-b) = -sgnProd a b := by
  unfold sgnProd
  if h1 : 0 < a ∧ 0 < b then
    have h2 : ¬(0 < -a ∧ 0 < -b) := by omega
    have h3 : -a < 0 ∧ -b < 0 := by omega
    rw [if_neg h2, if_pos h3, if_pos h1, Int.neg_mul, Int.mul_neg, Int.neg_neg]
  else if h2 : a < 0 ∧ b < 0 then
    have h3 : 0 < -a ∧ 0 < -b := by omega
    rw [if_pos h3, if_neg h1, if_pos h2, Int.neg_mul, Int.mul_neg, Int.neg_neg]
  else
    have h3 : ¬(0 < -a ∧ 0 < -b) := by omega
    have h4 : ¬(-a < 0 ∧ -b < 0) := by omega
    rw [if_neg h3, if_neg h4, if_neg h1, if_neg h2]
    rfl

private lemma sgnProd_neg_swap (a b : Int) : sgnProd (-b) (-a) = -sgnProd a b := by
  rw [sgnProd_neg_neg, sgnProd_comm]

private lemma mutateMatrix_skew_and_invol {n : Nat} (B : Fin n → Fin n → Int) (k : Fin n)
    (hB : IsSkewSymm B) :
    IsSkewSymm (mutateMatrix B k) ∧ mutateMatrix (mutateMatrix B k) k = B := by
  constructor
  · intro i j
    unfold mutateMatrix
    if h : i = k ∨ j = k then
      have h' : j = k ∨ i = k := h.symm
      simp only [h, h', ↓reduceIte]
      rw [hB i j]
    else
      have h' : ¬(j = k ∨ i = k) := by intro hx; exact h hx.symm
      simp only [h, h', ↓reduceIte]
      have hij := hB i j
      have hik := hB i k
      have hkj := hB k j
      rw [hij, hik, hkj, sgnProd_neg_swap]
      omega
  · funext i j
    unfold mutateMatrix
    if h : i = k ∨ j = k then
      simp only [h, ↓reduceIte]
      omega
    else
      simp only [h, ↓reduceIte, or_true, true_or]
      rw [sgnProd_neg_neg]
      omega

/-! ## Part 2: Bivariate Laurent Polynomials, Equality Decision, and Evaluation -/

private lemma coeffOf_cons (p : (Int × Int) × Int) (L : Laur2) (a b : Int) :
    coeffOf (p :: L) a b = if p.1 == (a, b) then p.2 + coeffOf L a b else coeffOf L a b :=
  rfl

private lemma coeffOf_append (L1 L2 : Laur2) (a b : Int) :
    coeffOf (L1 ++ L2) a b = coeffOf L1 a b + coeffOf L2 a b := by
  induction L1 with
  | nil => simp [coeffOf]
  | cons p L1 ih =>
    simp only [List.cons_append, coeffOf_cons, ih]
    split <;> omega

private lemma coeffOf_eq_zero_of_not_mem (L : Laur2) (a b : Int)
    (h : ∀ p ∈ L, p.1 ≠ (a, b)) : coeffOf L a b = 0 := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rw [coeffOf_cons]
    have hp : p.1 ≠ (a, b) := h p List.mem_cons_self
    have hbeq : (p.1 == (a, b)) = false := by
      cases h' : (p.1 == (a, b))
      · rfl
      · exact False.elim (hp (beq_iff_eq.mp h'))
    rw [hbeq]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ih (fun q hq => h q (List.mem_cons_of_mem p hq))

private lemma laurEqBool_iff (L1 L2 : Laur2) :
    laurEqBool L1 L2 = true ↔ laurEq L1 L2 := by
  unfold laurEqBool laurEq
  rw [List.all_eq_true]
  constructor
  · intro h a b
    cases hany : (L1 ++ L2).any (fun p => p.1 == (a, b))
    · have hnot : ∀ p ∈ L1 ++ L2, p.1 ≠ (a, b) := by
        intro p hp heq
        have htrue : (L1 ++ L2).any (fun q => q.1 == (a, b)) = true :=
          List.any_eq_true.mpr ⟨p, hp, beq_iff_eq.mpr heq⟩
        rw [hany] at htrue
        cases htrue
      have h1 : coeffOf L1 a b = 0 :=
        coeffOf_eq_zero_of_not_mem L1 a b (fun p hp => hnot p (List.mem_append_left L2 hp))
      have h2 : coeffOf L2 a b = 0 :=
        coeffOf_eq_zero_of_not_mem L2 a b (fun p hp => hnot p (List.mem_append_right L1 hp))
      rw [h1, h2]
    · obtain ⟨p, hp, hpeq⟩ := List.any_eq_true.mp hany
      have hpeq' : p.1 = (a, b) := beq_iff_eq.mp hpeq
      have hres := beq_iff_eq.mp (h p hp)
      have ha : p.1.1 = a := congrArg Prod.fst hpeq'
      have hb : p.1.2 = b := congrArg Prod.snd hpeq'
      rw [ha, hb] at hres
      exact hres
  · intro h p _
    exact beq_iff_eq.mpr (h p.1.1 p.1.2)

private def eraseKey (k : Int × Int) (L : Laur2) : Laur2 :=
  L.filter (fun p => !(p.1 == k))

private lemma eval11_cons (p : (Int × Int) × Int) (L : Laur2) :
    eval11 (p :: L) = p.2 + eval11 L :=
  rfl

private lemma eval11_eq_coeffOf_add_eraseKey (k : Int × Int) (L : Laur2) :
    eval11 L = coeffOf L k.1 k.2 + eval11 (eraseKey k L) := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rw [eval11_cons, coeffOf_cons]
    unfold eraseKey
    cases hpk : (p.1 == k)
    · simp only [List.filter_cons, hpk, Bool.not_false, Bool.false_eq_true, ↓reduceIte, eval11_cons]
      change p.2 + eval11 L = coeffOf L k.1 k.2 + (p.2 + eval11 (eraseKey k L))
      omega
    · simp only [List.filter_cons, hpk, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      change p.2 + eval11 L = p.2 + coeffOf L k.1 k.2 + eval11 (eraseKey k L)
      omega

private lemma coeffOf_eraseKey (k : Int × Int) (L : Laur2) (a b : Int) :
    coeffOf (eraseKey k L) a b = if (a, b) == k then 0 else coeffOf L a b := by
  induction L with
  | nil =>
    simp [eraseKey, coeffOf]
  | cons p L ih =>
    unfold eraseKey
    cases hpk : (p.1 == k)
    · simp only [List.filter_cons, hpk, Bool.not_false, ↓reduceIte, coeffOf_cons]
      change (if p.1 == (a, b) then p.2 + coeffOf (eraseKey k L) a b
              else coeffOf (eraseKey k L) a b) =
             if (a, b) == k then 0
             else if p.1 == (a, b) then p.2 + coeffOf L a b else coeffOf L a b
      rw [ih]
      cases hab : ((a, b) == k)
      · simp only [Bool.false_eq_true, ↓reduceIte]
      · have hpab : (p.1 == (a, b)) = false := by
          cases h' : (p.1 == (a, b))
          · rfl
          · have h1 : p.1 = (a, b) := beq_iff_eq.mp h'
            have h2 : (a, b) = k := beq_iff_eq.mp hab
            have h3 : (p.1 == k) = true := beq_iff_eq.mpr (h1.trans h2)
            rw [hpk] at h3
            cases h3
        simp only [hpab, Bool.false_eq_true, ↓reduceIte]
    · simp only [List.filter_cons, hpk, Bool.not_true, Bool.false_eq_true, ↓reduceIte, coeffOf_cons]
      change coeffOf (eraseKey k L) a b =
             if (a, b) == k then 0
             else if p.1 == (a, b) then p.2 + coeffOf L a b else coeffOf L a b
      rw [ih]
      cases hab : ((a, b) == k)
      · have hpab : (p.1 == (a, b)) = false := by
          cases h' : (p.1 == (a, b))
          · rfl
          · have h1 : p.1 = (a, b) := beq_iff_eq.mp h'
            have h2 : p.1 = k := beq_iff_eq.mp hpk
            have h3 : ((a, b) == k) = true := beq_iff_eq.mpr (h1.symm.trans h2)
            rw [hab] at h3
            cases h3
        simp only [hpab, Bool.false_eq_true, ↓reduceIte]
      · simp only [↓reduceIte]

private lemma length_eraseKey_le (k : Int × Int) (L : Laur2) :
    (eraseKey k L).length ≤ L.length :=
  List.length_filter_le _ _

private lemma length_eraseKey_cons_lt (p : (Int × Int) × Int) (L : Laur2) :
    (eraseKey p.1 (p :: L)).length < (p :: L).length := by
  unfold eraseKey
  have hpp : (p.1 == p.1) = true := beq_iff_eq.mpr rfl
  simp only [List.filter_cons, hpp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons]
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private lemma eval11_eq_of_laurEq_aux :
    ∀ n (L1 L2 : Laur2), L1.length + L2.length ≤ n → laurEq L1 L2 → eval11 L1 = eval11 L2 := by
  intro n
  induction n with
  | zero =>
    intro L1 L2 hlen _
    cases L1 with
    | nil =>
      cases L2 with
      | nil => rfl
      | cons _ _ => simp at hlen
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro L1 L2 hlen heq
    cases L1 with
    | nil =>
      cases L2 with
      | nil => rfl
      | cons p L2' =>
        let k := p.1
        have hlen' : (eraseKey k []).length + (eraseKey k (p :: L2')).length ≤ n := by
          have h1 : (eraseKey k []).length = 0 := rfl
          have h2 : (eraseKey k (p :: L2')).length < (p :: L2').length :=
            length_eraseKey_cons_lt p L2'
          simp only [List.length_nil, Nat.zero_add] at hlen
          omega
        have heq' : laurEq (eraseKey k []) (eraseKey k (p :: L2')) := by
          intro a b
          rw [coeffOf_eraseKey, coeffOf_eraseKey]
          split
          · rfl
          · exact heq a b
        have hsub := ih (eraseKey k []) (eraseKey k (p :: L2')) hlen' heq'
        have h1 := eval11_eq_coeffOf_add_eraseKey k []
        have h2 := eval11_eq_coeffOf_add_eraseKey k (p :: L2')
        have hc := heq k.1 k.2
        omega
    | cons p L1' =>
      let k := p.1
      have hlen' : (eraseKey k (p :: L1')).length + (eraseKey k L2).length ≤ n := by
        have h1 : (eraseKey k (p :: L1')).length < (p :: L1').length :=
          length_eraseKey_cons_lt p L1'
        have h2 : (eraseKey k L2).length ≤ L2.length := length_eraseKey_le k L2
        omega
      have heq' : laurEq (eraseKey k (p :: L1')) (eraseKey k L2) := by
        intro a b
        rw [coeffOf_eraseKey, coeffOf_eraseKey]
        split
        · rfl
        · exact heq a b
      have hsub := ih (eraseKey k (p :: L1')) (eraseKey k L2) hlen' heq'
      have h1 := eval11_eq_coeffOf_add_eraseKey k (p :: L1')
      have h2 := eval11_eq_coeffOf_add_eraseKey k L2
      have hc := heq k.1 k.2
      omega

private lemma eval11_eq_of_laurEq (L1 L2 : Laur2) (h : laurEq L1 L2) :
    eval11 L1 = eval11 L2 :=
  eval11_eq_of_laurEq_aux (L1.length + L2.length) L1 L2 (Nat.le_refl _) h

/-! ## Part 3: Finite Dynkin `A_2` Cluster Algebra -/

private lemma a2Var_add_five (m : Int) : a2Var (m + 5) = a2Var m := by
  unfold a2Var
  have hmod : (m + 5 - 1) % 5 = (m - 1) % 5 := by
    have h1 : m + 5 - 1 = (m - 1) + 5 := by omega
    rw [h1, Int.add_emod_right]
  simp only [hmod]

private lemma a2Var_eq_cycle (m : Int) (r : Nat) (hr : r < 5) (hmod : (m - 1) % 5 = Int.ofNat r) :
    a2Var m = a2Cycle ⟨r, hr⟩ := by
  unfold a2Var
  have hto : ((m - 1) % 5).toNat % 5 = r := by
    rw [hmod]
    exact Nat.mod_eq_of_lt hr
  simp only [hto]

private lemma a2Var_exchange (m : Int) :
    laurEq (laurMul (a2Var (m - 1)) (a2Var (m + 1))) (laurAdd (a2Var m) laurOne) := by
  have h0 : 0 ≤ (m - 1) % 5 := Int.emod_nonneg (m - 1) (by decide)
  have h5 : (m - 1) % 5 < 5 := Int.emod_lt_of_pos (m - 1) (by decide)
  have hcases :
      (m - 1) % 5 = 0 ∨ (m - 1) % 5 = 1 ∨ (m - 1) % 5 = 2 ∨
      (m - 1) % 5 = 3 ∨ (m - 1) % 5 = 4 := by omega
  rcases hcases with h | h | h | h | h
  · have hm1 : (m - 1 - 1) % 5 = 4 := by omega
    have hp1 : (m + 1 - 1) % 5 = 1 := by omega
    rw [a2Var_eq_cycle (m - 1) 4 (by decide) hm1,
        a2Var_eq_cycle (m + 1) 1 (by decide) hp1,
        a2Var_eq_cycle m 0 (by decide) h]
    exact (laurEqBool_iff _ _).mp (by decide)
  · have hm1 : (m - 1 - 1) % 5 = 0 := by omega
    have hp1 : (m + 1 - 1) % 5 = 2 := by omega
    rw [a2Var_eq_cycle (m - 1) 0 (by decide) hm1,
        a2Var_eq_cycle (m + 1) 2 (by decide) hp1,
        a2Var_eq_cycle m 1 (by decide) h]
    exact (laurEqBool_iff _ _).mp (by decide)
  · have hm1 : (m - 1 - 1) % 5 = 1 := by omega
    have hp1 : (m + 1 - 1) % 5 = 3 := by omega
    rw [a2Var_eq_cycle (m - 1) 1 (by decide) hm1,
        a2Var_eq_cycle (m + 1) 3 (by decide) hp1,
        a2Var_eq_cycle m 2 (by decide) h]
    exact (laurEqBool_iff _ _).mp (by decide)
  · have hm1 : (m - 1 - 1) % 5 = 2 := by omega
    have hp1 : (m + 1 - 1) % 5 = 4 := by omega
    rw [a2Var_eq_cycle (m - 1) 2 (by decide) hm1,
        a2Var_eq_cycle (m + 1) 4 (by decide) hp1,
        a2Var_eq_cycle m 3 (by decide) h]
    exact (laurEqBool_iff _ _).mp (by decide)
  · have hm1 : (m - 1 - 1) % 5 = 3 := by omega
    have hp1 : (m + 1 - 1) % 5 = 0 := by omega
    rw [a2Var_eq_cycle (m - 1) 3 (by decide) hm1,
        a2Var_eq_cycle (m + 1) 0 (by decide) hp1,
        a2Var_eq_cycle m 4 (by decide) h]
    exact (laurEqBool_iff _ _).mp (by decide)

private lemma decideA2_iff (L : Laur2) :
    decideA2 L = true ↔ ∃ m : Int, laurEq L (a2Var m) := by
  unfold decideA2
  rw [List.any_eq_true]
  constructor
  · rintro ⟨k, _, hk⟩
    exact ⟨Int.ofNat k + 1, (laurEqBool_iff _ _).mp hk⟩
  · rintro ⟨m, hm⟩
    let k := ((m - 1) % 5).toNat
    have h0 : 0 ≤ (m - 1) % 5 := Int.emod_nonneg (m - 1) (by decide)
    have h5 : (m - 1) % 5 < 5 := Int.emod_lt_of_pos (m - 1) (by decide)
    have hklt : k < 5 := by omega
    have hvar : a2Var (Int.ofNat k + 1) = a2Var m := by
      unfold a2Var
      have hmod : (Int.ofNat k + 1 - 1) % 5 = (m - 1) % 5 := by
        simp only [Int.ofNat_eq_natCast]
        omega
      simp only [hmod]
    refine ⟨k, List.mem_range.mpr hklt, (laurEqBool_iff _ _).mpr ?_⟩
    rw [hvar]
    exact hm

/-! ## Part 5 (Proved First for Reuse in Part 4): Universal Rank-2 Search-Depth Bounds -/

private lemma int_pow_nonneg {x : Int} (hx : 0 ≤ x) : ∀ n : Nat, 0 ≤ x ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Int.pow_succ]
    exact Int.mul_nonneg (int_pow_nonneg hx n) hx

private lemma int_sq_le_pow {x : Int} {b : Nat} (hx : 1 ≤ x) (hb : 2 ≤ b) :
    x * x ≤ x ^ b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hb
  induction d with
  | zero =>
    simp only [Nat.add_zero, Int.pow_succ, Int.pow_zero, Int.one_mul]
    exact Int.le_refl _
  | succ d ih =>
    have hpow : 0 ≤ x ^ (2 + d) := int_pow_nonneg (by omega) (2 + d)
    have hstep : x ^ (2 + d) ≤ x ^ (2 + d) * x := by
      have hmul := Int.mul_le_mul_of_nonneg_left hx hpow
      simpa only [Int.mul_one] using hmul
    have hsucc : x ^ (2 + (d + 1)) = x ^ (2 + d) * x := by
      have heq : 2 + (d + 1) = (2 + d) + 1 := by omega
      rw [heq, Int.pow_succ]
    omega

private lemma strict_step {x y z : Int} (hx : 1 ≤ x) (hy : 1 ≤ y) (hxy : x ≤ y)
    (h : y * y + 1 ≤ x * z) : y < z := by
  have h1 : x * y ≤ y * y := Int.mul_le_mul_of_nonneg_right hxy (by omega)
  if hzy : y < z then
    exact hzy
  else
    have hle : z ≤ y := by omega
    have h2 : x * z ≤ x * y := Int.mul_le_mul_of_nonneg_left hle (by omega)
    omega

private lemma rank2_universal_bounds (b : Nat) (v : Int → Int)
    (hb : 2 ≤ b) (hv1 : v 1 = 1) (hv2 : v 2 = 1)
    (hpos : ∀ m : Int, 1 ≤ v m)
    (hrec : ∀ m : Int, v (m - 1) * v (m + 1) = (v m) ^ b + 1) :
    (∀ k : Nat, v (Int.ofNat k + 2) < v (Int.ofNat k + 3) ∧
                Int.ofNat k + 1 ≤ v (Int.ofNat k + 2)) ∧
    (∀ k : Nat, v (1 - Int.ofNat k) < v (-(Int.ofNat k)) ∧
                Int.ofNat k + 1 ≤ v (1 - Int.ofNat k)) ∧
    (∀ (m N : Int), v m = N → 1 - N ≤ m ∧ m ≤ N + 2) := by
  have hfwd : ∀ k : Nat, v (Int.ofNat k + 2) < v (Int.ofNat k + 3) ∧
                         Int.ofNat k + 1 ≤ v (Int.ofNat k + 2) := by
    intro k
    induction k with
    | zero =>
      have hstep := hrec 2
      have h2m : (2 : Int) - 1 = 1 := by omega
      have h2p : (2 : Int) + 1 = 3 := by omega
      rw [h2m, h2p, hv1, hv2, Int.one_mul, Int.one_pow] at hstep
      change v (0 + 2) < v (0 + 3) ∧ (0 : Int) + 1 ≤ v (0 + 2)
      simp only [Int.zero_add, hv2, hstep]
      omega
    | succ k ih =>
      have hmid : Int.ofNat (k + 1) + 2 = Int.ofNat k + 3 := by
        simp only [Int.ofNat_eq_natCast]; omega
      have hinc : Int.ofNat (k + 1) + 1 ≤ v (Int.ofNat (k + 1) + 2) := by
        rw [hmid]
        simp only [Int.ofNat_eq_natCast] at ih ⊢
        omega
      have hstep := hrec (Int.ofNat k + 3)
      have hm1 : (Int.ofNat k + 3) - 1 = Int.ofNat k + 2 := by omega
      have hp1 : (Int.ofNat k + 3) + 1 = Int.ofNat (k + 1) + 3 := by
        simp only [Int.ofNat_eq_natCast]; omega
      rw [hm1, hp1] at hstep
      have hsq : v (Int.ofNat k + 3) * v (Int.ofNat k + 3) ≤ (v (Int.ofNat k + 3)) ^ b :=
        int_sq_le_pow (hpos _) hb
      have hlt : v (Int.ofNat k + 3) < v (Int.ofNat (k + 1) + 3) :=
        strict_step (hpos (Int.ofNat k + 2)) (hpos (Int.ofNat k + 3)) (by omega) (by omega)
      rw [hmid]
      exact ⟨hlt, by rw [← hmid]; exact hinc⟩
  have hbwd : ∀ k : Nat, v (1 - Int.ofNat k) < v (-(Int.ofNat k)) ∧
                         Int.ofNat k + 1 ≤ v (1 - Int.ofNat k) := by
    intro k
    induction k with
    | zero =>
      have hstep := hrec 1
      have h1m : (1 : Int) - 1 = 0 := by omega
      have h1p : (1 : Int) + 1 = 2 := by omega
      rw [h1m, h1p, hv1, hv2, Int.mul_one, Int.one_pow] at hstep
      change v (1 - 0) < v (-0) ∧ (0 : Int) + 1 ≤ v (1 - 0)
      simp only [Int.sub_zero, Int.neg_zero, Int.zero_add, hv1, hstep]
      omega
    | succ k ih =>
      have hmid : 1 - Int.ofNat (k + 1) = -(Int.ofNat k) := by
        simp only [Int.ofNat_eq_natCast]; omega
      have hinc : Int.ofNat (k + 1) + 1 ≤ v (1 - Int.ofNat (k + 1)) := by
        rw [hmid]
        simp only [Int.ofNat_eq_natCast] at ih ⊢
        omega
      have hstep := hrec (-(Int.ofNat k))
      have hm1 : -(Int.ofNat k) - 1 = -(Int.ofNat (k + 1)) := by
        simp only [Int.ofNat_eq_natCast]; omega
      have hp1 : -(Int.ofNat k) + 1 = 1 - Int.ofNat k := by omega
      rw [hm1, hp1, Int.mul_comm] at hstep
      have hsq : v (-(Int.ofNat k)) * v (-(Int.ofNat k)) ≤ (v (-(Int.ofNat k))) ^ b :=
        int_sq_le_pow (hpos _) hb
      have hlt : v (-(Int.ofNat k)) < v (-(Int.ofNat (k + 1))) :=
        strict_step (hpos (1 - Int.ofNat k)) (hpos (-(Int.ofNat k))) (by omega) (by omega)
      rw [hmid]
      exact ⟨hlt, by rw [← hmid]; exact hinc⟩
  refine ⟨hfwd, hbwd, ?_⟩
  intro m N hmN
  have hN1 : 1 ≤ N := by rw [← hmN]; exact hpos m
  if hm : 2 ≤ m then
    let k := (m - 2).toNat
    have hk : Int.ofNat k + 2 = m := by
      simp only [Int.ofNat_eq_natCast]; omega
    have hbound := (hfwd k).2
    rw [hk, hmN] at hbound
    simp only [Int.ofNat_eq_natCast] at hbound
    omega
  else
    let k := (1 - m).toNat
    have hk : 1 - Int.ofNat k = m := by
      simp only [Int.ofNat_eq_natCast]; omega
    have hbound := (hbwd k).2
    rw [hk, hmN] at hbound
    simp only [Int.ofNat_eq_natCast] at hbound
    omega

/-! ## Part 4: Infinite Affine `A_1^(1)` (Kronecker) Cluster Algebra & Total Decision Procedure -/

private lemma coeffOf_laurAdd (L1 L2 : Laur2) (a b : Int) :
    coeffOf (laurAdd L1 L2) a b = coeffOf L1 a b + coeffOf L2 a b :=
  coeffOf_append L1 L2 a b

private lemma coeffOf_laurNeg (L : Laur2) (a b : Int) :
    coeffOf (laurNeg L) a b = -coeffOf L a b := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    simp only [laurNeg, List.map_cons, coeffOf_cons]
    change (if p.1 == (a, b) then -p.2 + coeffOf (laurNeg L) a b else coeffOf (laurNeg L) a b) =
           -(if p.1 == (a, b) then p.2 + coeffOf L a b else coeffOf L a b)
    rw [ih]
    split <;> omega

private lemma coeffOf_laurSub (L1 L2 : Laur2) (a b : Int) :
    coeffOf (laurSub L1 L2) a b = coeffOf L1 a b - coeffOf L2 a b := by
  unfold laurSub
  rw [coeffOf_laurAdd, coeffOf_laurNeg]
  omega

private lemma beq_shift_pair (p1 p2 q1 q2 a b : Int) :
    (((p1 + q1, p2 + q2) : Int × Int) == (a, b)) = (((q1, q2) : Int × Int) == (a - p1, b - p2)) := by
  cases h1 : (((p1 + q1, p2 + q2) : Int × Int) == (a, b))
  · cases h2 : (((q1, q2) : Int × Int) == (a - p1, b - p2))
    · rfl
    · have h2' := beq_iff_eq.mp h2
      have hq1 : q1 = a - p1 := congrArg Prod.fst h2'
      have hq2 : q2 = b - p2 := congrArg Prod.snd h2'
      have h1' : (((p1 + q1, p2 + q2) : Int × Int) == (a, b)) = true :=
        beq_iff_eq.mpr (Prod.ext (by omega) (by omega))
      rw [h1] at h1'
      cases h1'
  · have h1' := beq_iff_eq.mp h1
    have hp1 : p1 + q1 = a := congrArg Prod.fst h1'
    have hp2 : p2 + q2 = b := congrArg Prod.snd h1'
    symm
    exact beq_iff_eq.mpr (Prod.ext (by omega) (by omega))

private lemma coeffOf_mulTerm (p : (Int × Int) × Int) (L2 : Laur2) (a b : Int) :
    coeffOf (L2.map (fun q => ((p.1.1 + q.1.1, p.1.2 + q.1.2), p.2 * q.2))) a b =
      p.2 * coeffOf L2 (a - p.1.1) (b - p.1.2) := by
  induction L2 with
  | nil => simp [coeffOf]
  | cons q L2 ih =>
    simp only [List.map_cons, coeffOf_cons, ih]
    have hshift : (((p.1.1 + q.1.1, p.1.2 + q.1.2) : Int × Int) == (a, b)) =
                  (q.1 == (a - p.1.1, b - p.1.2)) := by
      cases q with
      | mk qk qc =>
        cases qk with
        | mk q1 q2 => exact beq_shift_pair p.1.1 p.1.2 q1 q2 a b
    rw [hshift]
    split
    · rw [Int.mul_add]
    · rfl

private lemma coeffOf_laurMul_cons (p : (Int × Int) × Int) (L1 L2 : Laur2) (a b : Int) :
    coeffOf (laurMul (p :: L1) L2) a b =
      p.2 * coeffOf L2 (a - p.1.1) (b - p.1.2) + coeffOf (laurMul L1 L2) a b := by
  unfold laurMul
  rw [List.flatMap_cons, coeffOf_append, coeffOf_mulTerm]

private lemma coeffOf_laurMul_nil_right (L1 : Laur2) (a b : Int) :
    coeffOf (laurMul L1 []) a b = 0 := by
  induction L1 with
  | nil => rfl
  | cons p L1 ih =>
    rw [coeffOf_laurMul_cons, ih]
    simp [coeffOf]

private lemma coeffOf_laurMul_singleton_right (L1 : Laur2) (q : (Int × Int) × Int) (a b : Int) :
    coeffOf (laurMul L1 [q]) a b = q.2 * coeffOf L1 (a - q.1.1) (b - q.1.2) := by
  induction L1 with
  | nil => simp [laurMul, coeffOf]
  | cons p L1 ih =>
    rw [coeffOf_laurMul_cons, ih]
    have h1 : coeffOf [q] (a - p.1.1) (b - p.1.2) =
              if q.1 == (a - p.1.1, b - p.1.2) then q.2 else 0 := by
      simp [coeffOf]
    rw [h1, coeffOf_cons]
    have hsym : (q.1 == (a - p.1.1, b - p.1.2)) = (p.1 == (a - q.1.1, b - q.1.2)) := by
      cases p with
      | mk pk pc =>
        cases pk with
        | mk p1 p2 =>
          cases q with
          | mk qk qc =>
            cases qk with
            | mk q1 q2 =>
              have hs1 := beq_shift_pair p1 p2 q1 q2 a b
              have hs2 := beq_shift_pair q1 q2 p1 p2 a b
              have hcomm : ((p1 + q1, p2 + q2) : Int × Int) = (q1 + p1, q2 + p2) :=
                Prod.ext (by omega) (by omega)
              rw [← hs1, hcomm, hs2]
    rw [hsym]
    split
    · rw [Int.mul_add, Int.mul_comm p.2 q.2]
    · simp

private lemma laurMul_add_right (L1 L2 L3 : Laur2) :
    laurEq (laurMul L1 (laurAdd L2 L3)) (laurAdd (laurMul L1 L2) (laurMul L1 L3)) := by
  intro a b
  induction L1 with
  | nil => simp [laurMul, laurAdd, coeffOf]
  | cons p L1 ih =>
    rw [coeffOf_laurMul_cons, coeffOf_laurAdd, coeffOf_laurAdd,
        coeffOf_laurMul_cons, coeffOf_laurMul_cons, Int.mul_add]
    rw [coeffOf_laurAdd] at ih
    omega

private lemma laurMul_neg_right (L1 L2 : Laur2) :
    laurEq (laurMul L1 (laurNeg L2)) (laurNeg (laurMul L1 L2)) := by
  intro a b
  induction L1 with
  | nil => simp [laurMul, laurNeg, coeffOf]
  | cons p L1 ih =>
    rw [coeffOf_laurMul_cons, coeffOf_laurNeg, coeffOf_laurNeg,
        coeffOf_laurMul_cons, Int.mul_neg]
    rw [coeffOf_laurNeg] at ih
    omega

private lemma laurMul_sub_right (L1 L2 L3 : Laur2) :
    laurEq (laurMul L1 (laurSub L2 L3)) (laurSub (laurMul L1 L2) (laurMul L1 L3)) := by
  intro a b
  unfold laurSub
  rw [laurMul_add_right L1 L2 (laurNeg L3) a b, coeffOf_laurAdd, coeffOf_laurAdd,
      laurMul_neg_right L1 L3 a b]

private lemma laurMul_comm (L1 L2 : Laur2) :
    laurEq (laurMul L1 L2) (laurMul L2 L1) := by
  intro a b
  induction L1 with
  | nil =>
    rw [coeffOf_laurMul_nil_right]
    rfl
  | cons p L1 ih =>
    rw [coeffOf_laurMul_cons]
    have hsplit : p :: L1 = laurAdd [p] L1 := rfl
    rw [hsplit, laurMul_add_right L2 [p] L1 a b, coeffOf_laurAdd,
        coeffOf_laurMul_singleton_right, ih]

private lemma coeffOf_laurMul_singleton_assoc (p : (Int × Int) × Int) (L2 L3 : Laur2) (a b : Int) :
    coeffOf (laurMul (laurMul [p] L2) L3) a b =
      p.2 * coeffOf (laurMul L2 L3) (a - p.1.1) (b - p.1.2) := by
  induction L2 with
  | nil => simp [laurMul, coeffOf]
  | cons q L2 ih =>
    have hstep : laurMul [p] (q :: L2) =
        ((p.1.1 + q.1.1, p.1.2 + q.1.2), p.2 * q.2) :: laurMul [p] L2 := by
      simp [laurMul]
    rw [hstep, coeffOf_laurMul_cons, ih, coeffOf_laurMul_cons, Int.mul_add, Int.mul_assoc]
    have hsub1 : a - (p.1.1 + q.1.1) = a - p.1.1 - q.1.1 := by omega
    have hsub2 : b - (p.1.2 + q.1.2) = b - p.1.2 - q.1.2 := by omega
    rw [hsub1, hsub2]

private lemma laurMul_assoc (L1 L2 L3 : Laur2) :
    laurEq (laurMul (laurMul L1 L2) L3) (laurMul L1 (laurMul L2 L3)) := by
  intro a b
  induction L1 with
  | nil => simp [laurMul, coeffOf]
  | cons p L1 ih =>
    have hsplit : laurMul (p :: L1) L2 = laurMul [p] L2 ++ laurMul L1 L2 := by
      simp [laurMul]
    have hflat : laurMul (laurMul [p] L2 ++ laurMul L1 L2) L3 =
                 laurMul (laurMul [p] L2) L3 ++ laurMul (laurMul L1 L2) L3 := by
      unfold laurMul
      exact List.flatMap_append
    rw [hsplit, hflat, coeffOf_append, coeffOf_laurMul_singleton_assoc, ih, coeffOf_laurMul_cons]

private lemma kronRec_exchange (u : Nat → Laur2)
    (hrec : ∀ n, u (n + 2) = laurSub (laurMul laurKronT (u (n + 1))) (u n))
    (hbase : laurEq (laurMul (u 0) (u 2)) (laurAdd (laurMul (u 1) (u 1)) laurOne)) :
    ∀ n, laurEq (laurMul (u n) (u (n + 2))) (laurAdd (laurMul (u (n + 1)) (u (n + 1))) laurOne) := by
  intro n
  induction n with
  | zero => exact hbase
  | succ n ih =>
    intro a b
    have hL : coeffOf (laurMul (u (n + 1)) (u (n + 3))) a b =
              coeffOf (laurMul (u (n + 1)) (laurMul laurKronT (u (n + 2)))) a b -
              coeffOf (laurMul (u (n + 1)) (u (n + 1))) a b := by
      rw [hrec (n + 1), laurMul_sub_right (u (n + 1)) (laurMul laurKronT (u (n + 2))) (u (n + 1)) a b,
          coeffOf_laurSub]
    have hR : coeffOf (laurMul (u (n + 2)) (u (n + 2))) a b =
              coeffOf (laurMul (u (n + 2)) (laurMul laurKronT (u (n + 1)))) a b -
              coeffOf (laurMul (u (n + 2)) (u n)) a b := by
      have hsub := laurMul_sub_right (u (n + 2)) (laurMul laurKronT (u (n + 1))) (u n) a b
      rw [← hrec n, coeffOf_laurSub] at hsub
      exact hsub
    have hcross : coeffOf (laurMul (u (n + 1)) (laurMul laurKronT (u (n + 2)))) a b =
                  coeffOf (laurMul (u (n + 2)) (laurMul laurKronT (u (n + 1)))) a b := by
      have h1 := (laurMul_assoc (u (n + 1)) laurKronT (u (n + 2)) a b).symm
      have h2 := laurMul_comm (laurMul (u (n + 1)) laurKronT) (u (n + 2)) a b
      have h3 := laurMul_assoc (u (n + 2)) (u (n + 1)) laurKronT a b
      have h4 : coeffOf (laurMul (u (n + 2)) (laurMul (u (n + 1)) laurKronT)) a b =
                coeffOf (laurMul (u (n + 2)) (laurMul laurKronT (u (n + 1)))) a b := by
        have hc := laurMul_comm (u (n + 1)) laurKronT
        have hcongr : ∀ L1 L2 L2', laurEq L2 L2' → laurEq (laurMul L1 L2) (laurMul L1 L2') := by
          intro L1 L2 L2' hEq x y
          induction L1 with
          | nil => rfl
          | cons p L1 ihL =>
            rw [coeffOf_laurMul_cons, coeffOf_laurMul_cons, ihL, hEq]
        exact hcongr (u (n + 2)) (laurMul (u (n + 1)) laurKronT) (laurMul laurKronT (u (n + 1))) hc a b
      omega
    have hcomm : coeffOf (laurMul (u (n + 2)) (u n)) a b =
                 coeffOf (laurMul (u n) (u (n + 2))) a b :=
      laurMul_comm (u (n + 2)) (u n) a b
    have hih := ih a b
    rw [coeffOf_laurAdd] at hih ⊢
    change coeffOf (laurMul (u (n + 1)) (u (n + 3))) a b =
           coeffOf (laurMul (u (n + 2)) (u (n + 2))) a b + coeffOf laurOne a b
    omega

private lemma kronVar_of_ge_two (n : Nat) : kronVar (Int.ofNat n + 2) = kronPos (n + 1) := by
  have heq : Int.ofNat n + 2 = Int.ofNat (n + 2) := by
    simp only [Int.ofNat_eq_natCast]; omega
  rw [heq]
  rfl

private lemma kronVar_of_sub_two (k : Nat) : kronVar (2 - Int.ofNat k) = kronNeg k := by
  match k with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | n + 3 =>
    have heq : (2 : Int) - Int.ofNat (n + 3) = Int.negSucc n := by
      simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
    rw [heq]
    rfl

private lemma kronVar_exchange (m : Int) :
    laurEq (laurMul (kronVar (m - 1)) (kronVar (m + 1)))
      (laurAdd (laurMul (kronVar m) (kronVar m)) laurOne) := by
  have hposEx : ∀ n, laurEq (laurMul (kronPos n) (kronPos (n + 2)))
      (laurAdd (laurMul (kronPos (n + 1)) (kronPos (n + 1))) laurOne) :=
    kronRec_exchange kronPos (fun _ => rfl) ((laurEqBool_iff _ _).mp (by decide))
  have hnegEx : ∀ n, laurEq (laurMul (kronNeg n) (kronNeg (n + 2)))
      (laurAdd (laurMul (kronNeg (n + 1)) (kronNeg (n + 1))) laurOne) :=
    kronRec_exchange kronNeg (fun _ => rfl) ((laurEqBool_iff _ _).mp (by decide))
  if hm : 2 ≤ m then
    let n := (m - 2).toNat
    have hm1 : m - 1 = Int.ofNat (n + 1) := by
      simp only [Int.ofNat_eq_natCast]; omega
    have hp1 : m + 1 = Int.ofNat (n + 1) + 2 := by
      simp only [Int.ofNat_eq_natCast]; omega
    have hm0 : m = Int.ofNat n + 2 := by
      simp only [Int.ofNat_eq_natCast]; omega
    rw [hm1, hp1, hm0, kronVar_of_ge_two n, kronVar_of_ge_two (n + 1)]
    exact hposEx n
  else
    let n := (1 - m).toNat
    have hm1 : m - 1 = 2 - Int.ofNat (n + 2) := by
      simp only [Int.ofNat_eq_natCast]; omega
    have hp1 : m + 1 = 2 - Int.ofNat n := by
      simp only [Int.ofNat_eq_natCast]; omega
    have hm0 : m = 2 - Int.ofNat (n + 1) := by
      simp only [Int.ofNat_eq_natCast]; omega
    rw [hm1, hp1, hm0, kronVar_of_sub_two (n + 2), kronVar_of_sub_two (n + 1),
        kronVar_of_sub_two n]
    intro a b
    rw [laurMul_comm (kronNeg (n + 2)) (kronNeg n) a b]
    exact hnegEx n a b

private lemma eval11_append (L1 L2 : Laur2) :
    eval11 (L1 ++ L2) = eval11 L1 + eval11 L2 := by
  induction L1 with
  | nil => simp [eval11]
  | cons p L1 ih =>
    simp only [List.cons_append, eval11_cons, ih]
    omega

private lemma eval11_laurNeg (L : Laur2) : eval11 (laurNeg L) = -eval11 L := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    simp only [laurNeg, List.map_cons, eval11_cons]
    change -p.2 + eval11 (laurNeg L) = -(p.2 + eval11 L)
    omega

private lemma eval11_laurSub (L1 L2 : Laur2) :
    eval11 (laurSub L1 L2) = eval11 L1 - eval11 L2 := by
  unfold laurSub laurAdd
  rw [eval11_append, eval11_laurNeg]
  omega

private lemma eval11_mulTerm (p : (Int × Int) × Int) (L2 : Laur2) :
    eval11 (L2.map (fun q => ((p.1.1 + q.1.1, p.1.2 + q.1.2), p.2 * q.2))) =
      p.2 * eval11 L2 := by
  induction L2 with
  | nil => simp [eval11]
  | cons q L2 ih =>
    simp only [List.map_cons, eval11_cons, ih, Int.mul_add]

private lemma eval11_laurMul (L1 L2 : Laur2) :
    eval11 (laurMul L1 L2) = eval11 L1 * eval11 L2 := by
  induction L1 with
  | nil => simp [laurMul, eval11]
  | cons p L1 ih =>
    unfold laurMul
    rw [List.flatMap_cons, eval11_append, eval11_mulTerm, eval11_cons, Int.add_mul]
    change p.2 * eval11 L2 + eval11 (laurMul L1 L2) = p.2 * eval11 L2 + eval11 L1 * eval11 L2
    rw [ih]

private lemma eval11_kronRec_pos (u : Nat → Laur2)
    (h0 : eval11 (u 0) = 1) (h1 : eval11 (u 1) = 1)
    (hrec : ∀ n, u (n + 2) = laurSub (laurMul laurKronT (u (n + 1))) (u n)) :
    ∀ n, 1 ≤ eval11 (u n) ∧ eval11 (u n) ≤ eval11 (u (n + 1)) := by
  intro n
  induction n with
  | zero =>
    rw [h0, h1]
    omega
  | succ n ih =>
    have hT : eval11 laurKronT = 3 := rfl
    have hstep : eval11 (u (n + 2)) = 3 * eval11 (u (n + 1)) - eval11 (u n) := by
      rw [hrec n, eval11_laurSub, eval11_laurMul, hT]
    change 1 ≤ eval11 (u (n + 1)) ∧ eval11 (u (n + 1)) ≤ eval11 (u (n + 2))
    omega

private lemma eval11_kronVar_pos (m : Int) : 1 ≤ eval11 (kronVar m) := by
  have hpos := eval11_kronRec_pos kronPos rfl rfl (fun _ => rfl)
  have hneg := eval11_kronRec_pos kronNeg rfl rfl (fun _ => rfl)
  match m with
  | Int.ofNat 0 => exact (hneg 2).1
  | Int.ofNat (n + 1) => exact (hpos n).1
  | Int.negSucc n => exact (hneg (n + 3)).1

private lemma eval11_kronVar_rec (m : Int) :
    eval11 (kronVar (m - 1)) * eval11 (kronVar (m + 1)) = (eval11 (kronVar m)) ^ 2 + 1 := by
  have heq := eval11_eq_of_laurEq _ _ (kronVar_exchange m)
  rw [eval11_laurMul] at heq
  change eval11 (kronVar (m - 1)) * eval11 (kronVar (m + 1)) =
         eval11 (laurAdd (laurMul (kronVar m) (kronVar m)) laurOne) at heq
  unfold laurAdd at heq
  rw [eval11_append, eval11_laurMul] at heq
  have hone : eval11 laurOne = 1 := rfl
  rw [hone] at heq
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
  exact heq

private lemma eval11_kronVar_strict_mono :
    ∀ i j : Nat, i < j → eval11 (kronVar (Int.ofNat i + 2)) < eval11 (kronVar (Int.ofNat j + 2)) := by
  have hbounds := rank2_universal_bounds 2 (fun m => eval11 (kronVar m))
    (by decide) rfl rfl eval11_kronVar_pos eval11_kronVar_rec
  have hstep := hbounds.1
  intro i j hij
  induction j with
  | zero => omega
  | succ j ih =>
    have hlt := (hstep j).1
    have heq : Int.ofNat (j + 1) + 2 = Int.ofNat j + 3 := by
      simp only [Int.ofNat_eq_natCast]; omega
    rw [heq]
    if h : i = j then
      rw [h]; exact hlt
    else
      exact Int.lt_trans (ih (by omega)) hlt

private lemma kronVar_infinite (i j : Nat) (hij : i ≠ j) :
    ¬ laurEq (kronVar (Int.ofNat i + 2)) (kronVar (Int.ofNat j + 2)) := by
  intro heq
  have heval := eval11_eq_of_laurEq _ _ heq
  if hlt : i < j then
    have h := eval11_kronVar_strict_mono i j hlt
    omega
  else
    have h := eval11_kronVar_strict_mono j i (by omega)
    omega

private lemma decideKronecker_iff (L : Laur2) :
    decideKronecker L = true ↔ ∃ m : Int, laurEq L (kronVar m) := by
  unfold decideKronecker
  simp only []
  rw [List.any_eq_true]
  constructor
  · rintro ⟨k, _, hk⟩
    exact ⟨Int.ofNat k - Int.ofNat (eval11 L).toNat - 1, (laurEqBool_iff _ _).mp hk⟩
  · rintro ⟨m, hm⟩
    have hbounds := rank2_universal_bounds 2 (fun t => eval11 (kronVar t))
      (by decide) rfl rfl eval11_kronVar_pos eval11_kronVar_rec
    have heval : eval11 (kronVar m) = eval11 L := (eval11_eq_of_laurEq _ _ hm).symm
    have hLpos : 1 ≤ eval11 L := by rw [← heval]; exact eval11_kronVar_pos m
    have hN : Int.ofNat (eval11 L).toNat = eval11 L := by
      simp only [Int.ofNat_eq_natCast]; omega
    have hwin := hbounds.2.2 m (eval11 L) heval
    let k := (m + Int.ofNat (eval11 L).toNat + 1).toNat
    have hklt : k < 2 * (eval11 L).toNat + 4 := by
      simp only [k, hN]; omega
    have hidx : Int.ofNat k - Int.ofNat (eval11 L).toNat - 1 = m := by
      simp only [k, Int.ofNat_eq_natCast]; omega
    refine ⟨k, List.mem_range.mpr hklt, (laurEqBool_iff _ _).mpr ?_⟩
    rw [hidx]
    exact hm

/-! ## Main Theorem -/

private theorem main_proof : type_of% @OMA.S_mo_271192.main :=
  ⟨fun _ B k hB => mutateMatrix_skew_and_invol B k hB,
   fun L1 L2 => ⟨laurEqBool_iff L1 L2, eval11_eq_of_laurEq L1 L2⟩,
   ⟨fun m => ⟨a2Var_add_five m, a2Var_exchange m⟩, decideA2_iff⟩,
   ⟨kronVar_exchange, kronVar_infinite, decideKronecker_iff⟩,
   rank2_universal_bounds⟩

end OMA.S_mo_271192

theorem OMA.solution : type_of% @OMA.S_mo_271192.main :=
  OMA.S_mo_271192.main_proof
