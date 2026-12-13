import OMAStatements.S_mo_301151

namespace OMA.P_mo_301151

open scoped BigOperators
open OMA.S_mo_301151

private lemma sum_mul_left {α : Type} [DecidableEq α] (t : Finset α) (c : ℤ) (f : α → ℤ) :
    c * ∑ x ∈ t, f x = ∑ x ∈ t, c * f x := by
  refine Finset.induction_on t ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.sum_insert ha, Int.mul_add, ih, Finset.sum_insert ha]

private lemma sum_mul_right {α : Type} [DecidableEq α] (t : Finset α) (f : α → ℤ) (c : ℤ) :
    (∑ x ∈ t, f x) * c = ∑ x ∈ t, f x * c := by
  rw [Int.mul_comm, sum_mul_left]
  refine Finset.sum_congr rfl fun x _ => Int.mul_comm c (f x)

private def decAt {n : ℕ} (e : Fin n → Fin 3) (i : Fin n) : Fin n → Fin 3 :=
  fun j => if j = i then ⟨(e i).1 - 1, by omega⟩ else e j

private lemma degExp_eq_zero_iff {n : ℕ} (e : Fin n → Fin 3) :
    degExp e = 0 ↔ ∀ i, e i = 0 := by
  dsimp only [degExp]
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h i
    exact Fin.ext (h i (Finset.mem_univ i))
  · intro h i _
    rw [h i]
    rfl

private lemma denomFact_eq_one_of_zero {n : ℕ} {e : Fin n → Fin 3} (h : ∀ i, e i = 0) :
    denomFact e = 1 := by
  dsimp only [denomFact]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [h i]
  rfl

private lemma degExp_decAt {n : ℕ} (e : Fin n → Fin 3) (i : Fin n) (hi : (e i).1 ≠ 0) :
    degExp e = degExp (decAt e i) + 1 := by
  dsimp only [degExp]
  rw [← Finset.add_sum_erase Finset.univ (fun j => (e j).1) (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun j => (decAt e i j).1) (Finset.mem_univ i)]
  have hrest : ∑ j ∈ Finset.univ.erase i, (e j).1 =
      ∑ j ∈ Finset.univ.erase i, (decAt e i j).1 := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    simp [decAt, hji]
  have hhead : (decAt e i i).1 = (e i).1 - 1 := by simp [decAt]
  rw [hrest, hhead]
  omega

private lemma natFact_eq_mul_pred (m : ℕ) (hm : m ≠ 0) :
    natFact m = m * natFact (m - 1) := by
  cases m with
  | zero => exact absurd rfl hm
  | succ k => rfl

private lemma denomFact_decAt {n : ℕ} (e : Fin n → Fin 3) (i : Fin n) (hi : (e i).1 ≠ 0) :
    denomFact e = (e i).1 * denomFact (decAt e i) := by
  dsimp only [denomFact]
  rw [← Finset.mul_prod_erase Finset.univ (fun j => natFact (e j).1) (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => natFact (decAt e i j).1) (Finset.mem_univ i)]
  have hrest : ∏ j ∈ Finset.univ.erase i, natFact (e j).1 =
      ∏ j ∈ Finset.univ.erase i, natFact (decAt e i j).1 := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    simp [decAt, hji]
  have hhead : (decAt e i i).1 = (e i).1 - 1 := by simp [decAt]
  rw [hrest, hhead, natFact_eq_mul_pred (e i).1 hi, Nat.mul_assoc]

private lemma symSumPow_multinomial (n : ℕ) :
    ∀ (k : ℕ) (e : Fin n → Fin 3),
      (denomFact e : ℤ) * symSumPow n k e = if degExp e = k then (natFact k : ℤ) else 0 := by
  intro k
  induction k with
  | zero =>
    intro e
    dsimp only [symSumPow, natFact]
    by_cases h0 : ∀ i, e i = 0
    · have hd : degExp e = 0 := (degExp_eq_zero_iff e).mpr h0
      rw [if_pos h0, if_pos hd, denomFact_eq_one_of_zero h0]
      simp
    · have hd : degExp e ≠ 0 := fun h => h0 ((degExp_eq_zero_iff e).mp h)
      rw [if_neg h0, if_neg hd]
      simp
  | succ k ih =>
    intro e
    dsimp only [symSumPow, mulSymSum]
    rw [sum_mul_left]
    have hterm : ∀ i : Fin n,
        (denomFact e : ℤ) * mulVar i (symSumPow n k) e =
          if degExp e = k + 1 then ((e i).1 : ℤ) * (natFact k : ℤ) else 0 := by
      intro i
      dsimp only [mulVar]
      by_cases hi : (e i).1 = 0
      · rw [if_pos hi, Int.mul_zero, hi]
        split_ifs <;> simp
      · rw [if_neg hi]
        change (denomFact e : ℤ) * symSumPow n k (decAt e i) = _
        rw [denomFact_decAt e i hi, Int.natCast_mul, Int.mul_assoc, ih (decAt e i)]
        have hdeg := degExp_decAt e i hi
        by_cases hdk : degExp e = k + 1
        · have hdk' : degExp (decAt e i) = k := by omega
          rw [if_pos hdk', if_pos hdk]
        · have hdk' : degExp (decAt e i) ≠ k := by omega
          rw [if_neg hdk', if_neg hdk, Int.mul_zero]
    trans (∑ i : Fin n, if degExp e = k + 1 then ((e i).1 : ℤ) * (natFact k : ℤ) else 0)
    · refine Finset.sum_congr rfl fun i _ => hterm i
    by_cases hdk : degExp e = k + 1
    · rw [if_pos hdk]
      trans (∑ i : Fin n, ((e i).1 : ℤ) * (natFact k : ℤ))
      · refine Finset.sum_congr rfl fun i _ => if_pos hdk
      rw [← sum_mul_right]
      have hsum : (∑ i : Fin n, ((e i).1 : ℤ)) = (degExp e : ℤ) := by
        dsimp only [degExp]
        refine Finset.induction_on (Finset.univ : Finset (Fin n)) (by simp) ?_
        intro a t ha iht
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Int.natCast_add, iht]
      rw [hsum, hdk]
      dsimp only [natFact]
      rw [Int.natCast_mul]
    · rw [if_neg hdk]
      refine Finset.sum_eq_zero fun i _ => if_neg hdk

private lemma fujiki_factorial_eq (n : ℕ) :
    2 ^ n * natFact n * fujikiConst n = natFact (2 * n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h2 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [h2]
    dsimp only [natFact, fujikiConst]
    rw [Nat.pow_succ, ← ih]
    have h2n : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
    calc
      2 ^ n * 2 * ((n + 1) * natFact n) * ((2 * n + 1) * fujikiConst n)
          = (2 * (n + 1)) * ((2 * n + 1) * (2 ^ n * natFact n * fujikiConst n)) := by ac_rfl
      _ = (2 * n + 1 + 1) * ((2 * n + 1) * (2 ^ n * natFact n * fujikiConst n)) := by rw [h2n]

private lemma degExp_topExp (n : ℕ) : degExp (topExp n) = 2 * n := by
  dsimp only [degExp, topExp]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm]

private lemma denomFact_topExp (n : ℕ) : denomFact (topExp n) = 2 ^ n := by
  dsimp only [denomFact, topExp]
  have hf2 : natFact 2 = 2 := rfl
  trans (∏ _ : Fin n, (2 : ℕ))
  · refine Finset.prod_congr rfl fun _ _ => hf2
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma symSumPow_topExp (n : ℕ) :
    symSumPow n (2 * n) (topExp n) = (natFact n : ℤ) * (fujikiConst n : ℤ) := by
  have hm := symSumPow_multinomial n (2 * n) (topExp n)
  rw [degExp_topExp, if_pos rfl, denomFact_topExp, ← fujiki_factorial_eq n,
    Int.natCast_mul, Int.natCast_mul, Int.mul_assoc] at hm
  have h2pos : (2 ^ n : ℕ) ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by omega))
  have h2z : ((2 ^ n : ℕ) : ℤ) ≠ 0 := by omega
  exact Int.eq_of_mul_eq_mul_left h2z hm

private lemma natFact_pos (n : ℕ) : 0 < natFact n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    dsimp only [natFact]
    exact Nat.mul_pos (by omega) ih

private lemma fujikiConst_pos (n : ℕ) : 0 < fujikiConst n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    dsimp only [fujikiConst]
    exact Nat.mul_pos (by omega) ih

private lemma bilin_add_right {P : Type} [AddCommGroup P] {B : P → P → ℤ}
    (hB : IsSymmBilinear B) (x y z : P) :
    B x (y + z) = B x y + B x z := by
  rw [hB.1 x (y + z), hB.2 y z x, hB.1 y x, hB.1 z x]

private lemma bilin_zero_left {P : Type} [AddCommGroup P] {B : P → P → ℤ}
    (hB : IsSymmBilinear B) (y : P) :
    B 0 y = 0 := by
  have h : B (0 + 0) y = B 0 y + B 0 y := hB.2 0 0 y
  rw [zero_add] at h
  omega

private lemma bilin_nsmul_left {P : Type} [AddCommGroup P] {B : P → P → ℤ}
    (hB : IsSymmBilinear B) (k : ℕ) (x y : P) :
    B (k • x) y = (k : ℤ) * B x y := by
  induction k with
  | zero =>
    rw [zero_nsmul, bilin_zero_left hB]
    simp
  | succ k ih =>
    rw [succ_nsmul, hB.2, ih, Int.natCast_succ, Int.add_mul, Int.one_mul]

private lemma bilin_nsmul_right {P : Type} [AddCommGroup P] {B : P → P → ℤ}
    (hB : IsSymmBilinear B) (k : ℕ) (x y : P) :
    B x (k • y) = (k : ℤ) * B x y := by
  rw [hB.1, bilin_nsmul_left hB, hB.1]

private lemma bilin_quad_expand {P : Type} [AddCommGroup P] {B : P → P → ℤ}
    (hB : IsSymmBilinear B) (k : ℕ) (H L : P) :
    B (k • H + L) (k • H + L) =
      (k : ℤ) * (k : ℤ) * B H H + 2 * (k : ℤ) * B H L + B L L := by
  rw [hB.2, bilin_add_right hB, bilin_add_right hB,
    bilin_nsmul_left hB, bilin_nsmul_right hB,
    bilin_nsmul_left hB, bilin_nsmul_right hB, hB.1 L H]
  have h1 : (k : ℤ) * ((k : ℤ) * B H H) = (k : ℤ) * (k : ℤ) * B H H := by
    rw [Int.mul_assoc]
  have h2 : (k : ℤ) * B H L + (k : ℤ) * B H L = 2 * (k : ℤ) * B H L := by
    rw [Int.mul_assoc, Int.two_mul]
  omega

private lemma int_pow_pos {a : ℤ} (ha : 0 < a) (n : ℕ) : 0 < a ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Int.pow_succ]
    exact Int.mul_pos ih ha

private lemma int_pow_lt_pow {a b : ℤ} (ha : 0 < a) (hab : a < b) :
    ∀ n : ℕ, 1 ≤ n → a ^ n < b ^ n := by
  intro n
  induction n with
  | zero =>
    intro h
    omega
  | succ n ih =>
    intro _
    cases n with
    | zero =>
      simp [hab]
    | succ m =>
      rw [Int.pow_succ a (m + 1), Int.pow_succ b (m + 1)]
      have h1 : a ^ (m + 1) < b ^ (m + 1) := ih (by omega)
      have h2 : a ^ (m + 1) * a < b ^ (m + 1) * a := Int.mul_lt_mul_of_pos_right h1 ha
      have hb : 0 < b ^ (m + 1) := int_pow_pos (by omega) (m + 1)
      have h3 : b ^ (m + 1) * a < b ^ (m + 1) * b := Int.mul_lt_mul_of_pos_left hab hb
      exact Int.lt_trans h2 h3

private lemma int_pow_pos_inj (n : ℕ) (hn : 1 ≤ n) {u v : ℤ}
    (hu : 0 < u) (hv : 0 < v) (h : u ^ n = v ^ n) : u = v := by
  if hlt : u < v then
    have := int_pow_lt_pow hu hlt n hn
    omega
  else if hgt : v < u then
    have := int_pow_lt_pow hv hgt n hn
    omega
  else
    omega

private lemma quad_pos_of_large {A B C : ℤ} (hA : 1 ≤ A) (k : ℕ)
    (hk : 2 * B.natAbs + C.natAbs + 1 ≤ k) :
    0 < (k : ℤ) * (k : ℤ) * A + 2 * (k : ℤ) * B + C := by
  have hk1 : (1 : ℤ) ≤ (k : ℤ) := by omega
  have hsq : (k : ℤ) * (k : ℤ) ≤ (k : ℤ) * (k : ℤ) * A := by
    have hkk : (0 : ℤ) ≤ (k : ℤ) * (k : ℤ) := Int.mul_nonneg (by omega) (by omega)
    have := Int.mul_le_mul_of_nonneg_left hA hkk
    rwa [Int.mul_one] at this
  have hkm : (k : ℤ) * (2 * (B.natAbs : ℤ) + (C.natAbs : ℤ) + 1) ≤ (k : ℤ) * (k : ℤ) := by
    apply Int.mul_le_mul_of_nonneg_left _ (by omega)
    omega
  have hB : -(B.natAbs : ℤ) ≤ B := by omega
  have hC : -(C.natAbs : ℤ) ≤ C := by omega
  have h2kB : -(2 * (k : ℤ) * (B.natAbs : ℤ)) ≤ 2 * (k : ℤ) * B := by
    have hmul := Int.mul_le_mul_of_nonneg_left hB (show (0 : ℤ) ≤ 2 * (k : ℤ) by omega)
    rw [Int.mul_neg] at hmul
    exact hmul
  have hCk : (C.natAbs : ℤ) ≤ (k : ℤ) * (C.natAbs : ℤ) := by
    have := Int.mul_le_mul_of_nonneg_right hk1 (show (0 : ℤ) ≤ (C.natAbs : ℤ) by omega)
    rwa [Int.one_mul] at this
  have hexp : (k : ℤ) * (2 * (B.natAbs : ℤ) + (C.natAbs : ℤ) + 1) =
      2 * (k : ℤ) * (B.natAbs : ℤ) + (k : ℤ) * (C.natAbs : ℤ) + (k : ℤ) := by
    rw [Int.mul_add, Int.mul_add, Int.mul_one, Int.mul_left_comm (k : ℤ) 2 (B.natAbs : ℤ),
      ← Int.mul_assoc 2 (k : ℤ)]
  omega

private lemma fujiki_uniqueness_from_product {P : Type} [AddCommGroup P] (n : ℕ) (hn : 1 ≤ n)
    {I q : P → P → ℤ} (hI : IsSymmBilinear I) (hq : IsSymmBilinear q)
    (hfuj : ∀ L : P, (natFact n : ℤ) * ((fujikiConst n : ℤ) * (q L L) ^ n) =
      symSumPow n (2 * n) (topExp n) * (I L L) ^ n)
    (hamp : ∃ H : P, 0 < I H H ∧ 0 < q H H) :
    ∀ L L' : P, q L L' = I L L' := by
  have hnf : (natFact n : ℤ) ≠ 0 := by
    have := natFact_pos n
    omega
  have hfc : (fujikiConst n : ℤ) ≠ 0 := by
    have := fujikiConst_pos n
    omega
  have hpow : ∀ L : P, (q L L) ^ n = (I L L) ^ n := by
    intro L
    have hL := hfuj L
    rw [symSumPow_topExp n, Int.mul_assoc] at hL
    exact Int.eq_of_mul_eq_mul_left hfc (Int.eq_of_mul_eq_mul_left hnf hL)
  rcases hamp with ⟨H, hIH, hqH⟩
  have hH_eq : q H H = I H H := int_pow_pos_inj n hn hqH hIH (hpow H)
  have hdiag : ∀ L : P, q L L = I L L := by
    intro L
    let M : ℕ := 2 * (q H L).natAbs + (q L L).natAbs + 2 * (I H L).natAbs + (I L L).natAbs + 1
    have hval : ∀ k : ℕ, M ≤ k → q (k • H + L) (k • H + L) = I (k • H + L) (k • H + L) := by
      intro k hk
      have hqpos : 0 < q (k • H + L) (k • H + L) := by
        rw [bilin_quad_expand hq k H L, hH_eq]
        exact quad_pos_of_large (by omega) k (by omega)
      have hIpos : 0 < I (k • H + L) (k • H + L) := by
        rw [bilin_quad_expand hI k H L]
        exact quad_pos_of_large (by omega) k (by omega)
      exact int_pow_pos_inj n hn hqpos hIpos (hpow (k • H + L))
    have hM := hval M (Nat.le_refl M)
    have hM1 := hval (M + 1) (Nat.le_succ M)
    rw [bilin_quad_expand hq M H L, bilin_quad_expand hI M H L, hH_eq] at hM
    rw [bilin_quad_expand hq (M + 1) H L, bilin_quad_expand hI (M + 1) H L, hH_eq] at hM1
    have hlinM : 2 * (M : ℤ) * q H L + q L L = 2 * (M : ℤ) * I H L + I L L := by omega
    have hlinM1 : 2 * ((M : ℤ) + 1) * q H L + q L L =
        2 * ((M : ℤ) + 1) * I H L + I L L := by
      rw [Int.natCast_succ] at hM1
      omega
    have hmulq : 2 * ((M : ℤ) + 1) * q H L = 2 * (M : ℤ) * q H L + 2 * q H L := by
      rw [Int.mul_add, Int.add_mul, Int.mul_one]
    have hmulI : 2 * ((M : ℤ) + 1) * I H L = 2 * (M : ℤ) * I H L + 2 * I H L := by
      rw [Int.mul_add, Int.add_mul, Int.mul_one]
    have hB : q H L = I H L := by omega
    rw [hB] at hlinM
    omega
  intro L L'
  have hsum := hdiag (L + L')
  rw [hI.2, bilin_add_right hI, bilin_add_right hI, hI.1 L' L,
    hq.2, bilin_add_right hq, bilin_add_right hq, hq.1 L' L,
    hdiag L, hdiag L'] at hsum
  omega

private lemma quadPow_gt (A B C : ℤ) :
    ∀ (n d : ℕ), 2 * n < d → quadPow A B C n d = 0 := by
  intro n
  induction n with
  | zero =>
    intro d hd
    dsimp only [quadPow]
    rw [if_neg (by omega)]
  | succ n ih =>
    intro d hd
    cases d with
    | zero => omega
    | succ d' =>
      cases d' with
      | zero => omega
      | succ d'' =>
        dsimp only [quadPow, mulQuad]
        rw [ih d'' (by omega), ih (d'' + 1) (by omega), ih (d'' + 2) (by omega)]
        simp

private lemma quadPow_top (A B C : ℤ) :
    ∀ (n : ℕ), quadPow A B C n (2 * n) = A ^ n := by
  intro n
  induction n with
  | zero => simp [quadPow]
  | succ n ih =>
    have h2 : 2 * (n + 1) = 2 * n + 2 := by omega
    rw [h2]
    dsimp only [quadPow, mulQuad]
    rw [ih, quadPow_gt A B C n (2 * n + 1) (by omega),
      quadPow_gt A B C n (2 * n + 2) (by omega), Int.pow_succ, Int.mul_comm]
    simp

private lemma quadPow_subtop (A B C : ℤ) :
    ∀ (n : ℕ), 1 ≤ n → quadPow A B C n (2 * n - 1) = 2 * (n : ℤ) * A ^ (n - 1) * B := by
  intro n
  induction n with
  | zero =>
    intro h
    omega
  | succ n ih =>
    intro _
    cases n with
    | zero =>
      dsimp only [quadPow, mulQuad]
      simp
    | succ m =>
      have h2 : 2 * (m + 1 + 1) - 1 = (2 * (m + 1) - 1) + 2 := by omega
      rw [h2]
      change mulQuad A B C (quadPow A B C (m + 1)) ((2 * (m + 1) - 1) + 2) = _
      dsimp only [mulQuad]
      have h1 : (2 * (m + 1) - 1) + 1 = 2 * (m + 1) := by omega
      have h3 : (2 * (m + 1) - 1) + 2 = 2 * (m + 1) + 1 := by omega
      rw [h1, h3, ih (by omega), quadPow_top A B C (m + 1),
        quadPow_gt A B C (m + 1) (2 * (m + 1) + 1) (by omega)]
      simp only [Nat.add_sub_cancel, Int.mul_zero, Int.add_zero]
      have hpow : A * (2 * ((m + 1 : ℕ) : ℤ) * A ^ m * B) =
          2 * ((m + 1 : ℕ) : ℤ) * A ^ (m + 1) * B := by
        rw [Int.pow_succ]
        ac_rfl
      have h2B : 2 * B * A ^ (m + 1) = 2 * A ^ (m + 1) * B := by ac_rfl
      rw [hpow, h2B, Int.natCast_succ (m + 1), Int.mul_add, Int.add_mul, Int.add_mul, Int.mul_one]

private lemma map_zero_of_add {P Q : Type} [AddCommGroup P] [AddCommGroup Q]
    {ι : P → Q} (hadd : ∀ x y, ι (x + y) = ι x + ι y) :
    ι 0 = 0 := by
  have h : ι (0 + 0) = ι 0 + ι 0 := hadd 0 0
  rw [zero_add] at h
  exact add_left_cancel (h.symm.trans (add_zero (ι 0)).symm)

private lemma map_nsmul_of_add {P Q : Type} [AddCommGroup P] [AddCommGroup Q]
    {ι : P → Q} (hadd : ∀ x y, ι (x + y) = ι x + ι y) (k : ℕ) (x : P) :
    ι (k • x) = k • ι x := by
  induction k with
  | zero =>
    rw [zero_nsmul, zero_nsmul, map_zero_of_add hadd]
  | succ k ih =>
    rw [succ_nsmul, succ_nsmul, hadd, ih]

private lemma exceptional_orthogonality {P Q : Type} [AddCommGroup P] [AddCommGroup Q]
    (n : ℕ) (hn : 1 ≤ n) (ι : P → Q) (q : Q → Q → ℤ) (E δ : Q)
    (hadd : ∀ x y, ι (x + y) = ι x + ι y) (hE : E = δ + δ)
    (hq : IsSymmBilinear q) (hamp : ∃ H : P, 0 < q (ι H) (ι H))
    (hvan : ∀ L : P, (fujikiConst n : ℤ) *
      quadPow (q (ι L) (ι L)) (q (ι L) E) (q E E) n (2 * n - 1) = 0) :
    ∀ L : P, q (ι L) E = 0 ∧ q (ι L) δ = 0 := by
  have hfc : (fujikiConst n : ℤ) ≠ 0 := by
    have := fujikiConst_pos n
    omega
  have horth_pos : ∀ x : P, 0 < q (ι x) (ι x) → q (ι x) E = 0 := by
    intro x hx
    have h0 := hvan x
    rw [quadPow_subtop _ _ _ n hn] at h0
    have h1 : 2 * (n : ℤ) * (q (ι x) (ι x)) ^ (n - 1) * q (ι x) E = 0 :=
      (Int.mul_eq_zero.mp h0).resolve_left hfc
    have h2n : (2 * (n : ℤ)) ≠ 0 := by omega
    have hpow : (q (ι x) (ι x)) ^ (n - 1) ≠ 0 :=
      Int.ne_of_gt (int_pow_pos hx (n - 1))
    have h2 : 2 * (n : ℤ) * (q (ι x) (ι x)) ^ (n - 1) ≠ 0 :=
      Int.mul_ne_zero h2n hpow
    exact (Int.mul_eq_zero.mp h1).resolve_left h2
  rcases hamp with ⟨H, hqH⟩
  have hHE : q (ι H) E = 0 := horth_pos H hqH
  let qP : P → P → ℤ := fun x y => q (ι x) (ι y)
  have hqP : IsSymmBilinear qP := by
    refine ⟨fun x y => hq.1 (ι x) (ι y), fun x y z => ?_⟩
    dsimp only [qP]
    rw [hadd, hq.2]
  intro L
  have hLE : q (ι L) E = 0 := by
    let M : ℕ := 2 * (qP H L).natAbs + (qP L L).natAbs + 1
    have hpos : 0 < q (ι (M • H + L)) (ι (M • H + L)) := by
      change 0 < qP (M • H + L) (M • H + L)
      rw [bilin_quad_expand hqP M H L]
      exact quad_pos_of_large (show 1 ≤ qP H H by dsimp only [qP]; omega) M (Nat.le_refl M)
    have hM := horth_pos (M • H + L) hpos
    rw [hadd, map_nsmul_of_add hadd, hq.2, bilin_nsmul_left hq, hHE] at hM
    omega
  refine ⟨hLE, ?_⟩
  rw [hE, bilin_add_right hq] at hLE
  omega

end OMA.P_mo_301151

theorem OMA.solution : type_of% @OMA.S_mo_301151.main := by
  refine ⟨OMA.P_mo_301151.symSumPow_multinomial, ?_, ?_, ?_⟩
  · intro n
    exact ⟨OMA.P_mo_301151.fujiki_factorial_eq n, OMA.P_mo_301151.symSumPow_topExp n⟩
  · intro P _ n hn I q hI hq hfuj hamp
    exact OMA.P_mo_301151.fujiki_uniqueness_from_product n hn hI hq hfuj hamp
  · refine ⟨fun n A B C => ⟨OMA.P_mo_301151.quadPow_top A B C n,
        fun hn => OMA.P_mo_301151.quadPow_subtop A B C n hn⟩, ?_⟩
    intro P Q _ _ n hn ι q E δ hadd hE hq hamp hvan
    exact OMA.P_mo_301151.exceptional_orthogonality n hn ι q E δ hadd hE hq hamp hvan
