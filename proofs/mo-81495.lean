import OMAStatements.S_mo_81495

namespace OMA.S_mo_81495

/-!
# Proof of mo-81495: Knot Polynomials and Representation Theory of Non-Crystallographic Coxeter Groups

Constructive, zero-`Classical.choice` proof structured into 4 sections matching `OMA.S_mo_81495.main`.
-/

/-! ## Section 1: Part 1 — Crystallographic Restriction for Integer Cartan Reflection Pairs -/

private def chebInt (t : Int) : Nat → Int
  | 0 => 0
  | 1 => 1
  | n + 2 => t * chebInt t (n + 1) - chebInt t n

private lemma cartanCoxInt_eq (a b : Int) :
    cartanCoxInt a b = ⟨a * b - 1, a, -b, -1⟩ := by
  simp only [cartanCoxInt, cartanS1Int, cartanS2Int, mat2MulInt]
  have h11 : (-1 : Int) * 1 + -a * -b = a * b - 1 := by
    rw [Int.neg_mul_neg]; omega
  have h12 : (-1 : Int) * 0 + -a * -1 = a := by
    rw [Int.neg_mul_neg, Int.mul_zero, Int.zero_add, Int.mul_one]
  have h21 : (0 : Int) * 1 + 1 * -b = -b := by
    rw [Int.zero_mul, Int.zero_add, Int.one_mul]
  have h22 : (0 : Int) * 0 + 1 * -1 = -1 := by decide
  rw [h11, h12, h21, h22]

private lemma mat2Pow_cartan_eq (a b : Int) (n : Nat) :
    mat2PowInt (cartanCoxInt a b) (n + 1) =
      ⟨chebInt (a * b - 2) (n + 1) * (a * b - 1) - chebInt (a * b - 2) n,
       chebInt (a * b - 2) (n + 1) * a,
       -(chebInt (a * b - 2) (n + 1) * b),
       -chebInt (a * b - 2) (n + 1) - chebInt (a * b - 2) n⟩ := by
  induction n with
  | zero =>
    simp only [mat2PowInt, mat2OneInt, cartanCoxInt_eq, mat2MulInt, chebInt]
    have h11 : (1 : Int) * (a * b - 1) + 0 * -b = 1 * (a * b - 1) - 0 := by
      rw [Int.zero_mul, Int.add_zero, Int.sub_zero]
    have h12 : (1 : Int) * a + 0 * -1 = 1 * a := by
      rw [Int.zero_mul, Int.add_zero]
    have h21 : (0 : Int) * (a * b - 1) + 1 * -b = -(1 * b) := by
      rw [Int.zero_mul, Int.zero_add, Int.one_mul, Int.one_mul]
    have h22 : (0 : Int) * a + 1 * -1 = -1 - 0 := by
      rw [Int.zero_mul, Int.zero_add, Int.one_mul, Int.sub_zero]
    rw [h11, h12, h21, h22]
  | succ n ih =>
    have hstep : mat2PowInt (cartanCoxInt a b) (n + 2) =
        mat2MulInt (mat2PowInt (cartanCoxInt a b) (n + 1)) (cartanCoxInt a b) := rfl
    rw [hstep, ih, cartanCoxInt_eq]
    simp only [mat2MulInt, chebInt]
    let u := chebInt (a * b - 2) (n + 1)
    let v := chebInt (a * b - 2) n
    let w := a * b
    change Mat2.mk
      ((u * (w - 1) - v) * (w - 1) + u * a * -b)
      ((u * (w - 1) - v) * a + u * a * -1)
      (-(u * b) * (w - 1) + (-u - v) * -b)
      (-(u * b) * a + (-u - v) * -1) =
      Mat2.mk
      (((w - 2) * u - v) * (w - 1) - u)
      (((w - 2) * u - v) * a)
      (-(((w - 2) * u - v) * b))
      (-((w - 2) * u - v) - u)
    have h11 : (u * (w - 1) - v) * (w - 1) + u * a * -b =
        ((w - 2) * u - v) * (w - 1) - u := by
      have hab : u * a * -b = -(u * w) := by rw [Int.mul_neg, Int.mul_assoc]
      rw [hab]
      simp only [Int.sub_mul, Int.mul_sub, Int.mul_one]
      rw [Int.mul_comm w u, Int.mul_assoc 2 u w]
      omega
    have h12 : (u * (w - 1) - v) * a + u * a * -1 = ((w - 2) * u - v) * a := by
      simp only [Int.sub_mul, Int.mul_sub, Int.mul_neg, Int.mul_one]
      rw [Int.mul_comm w u, Int.mul_assoc 2 u a]
      omega
    have h21 : -(u * b) * (w - 1) + (-u - v) * -b = -(((w - 2) * u - v) * b) := by
      simp only [Int.sub_mul, Int.mul_sub, Int.neg_mul, Int.mul_neg, Int.mul_one]
      rw [Int.mul_comm w u, Int.mul_assoc u b w, Int.mul_comm b w, ← Int.mul_assoc u w b,
          Int.mul_assoc 2 u b]
      omega
    have h22 : -(u * b) * a + (-u - v) * -1 = -((w - 2) * u - v) - u := by
      have hab : -(u * b) * a = -(u * w) := by rw [Int.neg_mul, Int.mul_assoc, Int.mul_comm b a]
      rw [hab]
      simp only [Int.sub_mul, Int.mul_neg, Int.mul_one]
      rw [Int.mul_comm w u]
      omega
    rw [h11, h12, h21, h22]

private lemma chebInt_ge_two (t : Int) (ht : 2 ≤ t) (n : Nat) :
    0 ≤ chebInt t n ∧ chebInt t n < chebInt t (n + 1) := by
  induction n with
  | zero =>
    simp only [chebInt]
    omega
  | succ n ih =>
    rcases ih with ⟨hnn, hlt⟩
    refine ⟨by omega, ?_⟩
    have hmul : 2 * chebInt t (n + 1) ≤ t * chebInt t (n + 1) :=
      Int.mul_le_mul_of_nonneg_right ht (by omega)
    change chebInt t (n + 1) < t * chebInt t (n + 1) - chebInt t n
    omega

private lemma chebInt_neg (s : Int) (n : Nat) :
    chebInt (-s) n = (if n % 2 = 1 then 1 else -1) * chebInt s n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [chebInt]
    | 1 => simp [chebInt]
    | k + 2 =>
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      have hstep1 : chebInt (-s) (k + 2) = (-s) * chebInt (-s) (k + 1) - chebInt (-s) k := rfl
      have hstep2 : chebInt s (k + 2) = s * chebInt s (k + 1) - chebInt s k := rfl
      rw [hstep1, hstep2, h1, h0]
      have hmod2 : (k + 2) % 2 = k % 2 := by omega
      rw [hmod2]
      by_cases hk : k % 2 = 1
      · have hk1 : (k + 1) % 2 ≠ 1 := by omega
        rw [if_pos hk, if_neg hk1]
        simp only [Int.one_mul, Int.neg_mul, Int.mul_neg, Int.neg_neg]
      · have hk1 : (k + 1) % 2 = 1 := by omega
        rw [if_neg hk, if_pos hk1]
        simp only [Int.one_mul, Int.neg_mul]
        omega

private lemma chebInt_ne_zero_of_abs_ge_two (t : Int) (ht : 2 ≤ t ∨ t ≤ -2) (n : Nat) :
    chebInt t (n + 1) ≠ 0 := by
  rcases ht with hpos | hneg
  · have h := chebInt_ge_two t hpos n
    omega
  · have hs : 2 ≤ -t := by omega
    have h := chebInt_ge_two (-t) hs n
    have hneg_eq : chebInt t (n + 1) = chebInt (-(-t)) (n + 1) := by rw [Int.neg_neg]
    rw [hneg_eq, chebInt_neg (-t) (n + 1)]
    by_cases hodd : (n + 1) % 2 = 1
    · rw [if_pos hodd, Int.one_mul]; omega
    · rw [if_neg hodd, Int.neg_mul, Int.one_mul]; omega

private lemma cartan_infinite_order (a b : Int)
    (h0 : a * b ≠ 0) (h1 : a * b ≠ 1) (h2 : a * b ≠ 2) (h3 : a * b ≠ 3)
    (n : Nat) (hn : 1 ≤ n) :
    mat2PowInt (cartanCoxInt a b) n ≠ mat2OneInt := by
  cases n with
  | zero => omega
  | succ k =>
    have ha : a ≠ 0 := by
      intro h; rw [h, Int.zero_mul] at h0; exact h0 rfl
    have ht : 2 ≤ a * b - 2 ∨ a * b - 2 ≤ -2 := by omega
    have hch : chebInt (a * b - 2) (k + 1) ≠ 0 := chebInt_ne_zero_of_abs_ge_two (a * b - 2) ht k
    intro heq
    rw [mat2Pow_cartan_eq a b k] at heq
    have ha12 : chebInt (a * b - 2) (k + 1) * a = 0 := congrArg Mat2.a12 heq
    rcases Int.mul_eq_zero.mp ha12 with hch0 | ha0
    · exact hch hch0
    · exact ha ha0

private lemma cartan_zero_asymmetric_infinite (a b : Int) (hab : a * b = 0)
    (hne : a ≠ 0 ∨ b ≠ 0) (n : Nat) (hn : 1 ≤ n) :
    mat2PowInt (cartanCoxInt a b) n ≠ mat2OneInt := by
  cases n with
  | zero => omega
  | succ k =>
    have hch : chebInt (-2) (k + 1) ≠ 0 :=
      chebInt_ne_zero_of_abs_ge_two (-2) (Or.inr (by omega)) k
    intro heq
    rw [mat2Pow_cartan_eq a b k, hab] at heq
    rcases hne with ha | hb
    · have ha12 : chebInt (0 - 2) (k + 1) * a = 0 := congrArg Mat2.a12 heq
      rcases Int.mul_eq_zero.mp ha12 with hch0 | ha0
      · exact hch hch0
      · exact ha ha0
    · have ha21 : -(chebInt (0 - 2) (k + 1) * b) = 0 := congrArg Mat2.a21 heq
      have hmul : chebInt (0 - 2) (k + 1) * b = 0 := by omega
      rcases Int.mul_eq_zero.mp hmul with hch0 | hb0
      · exact hch hch0
      · exact hb hb0

private lemma cartan_basic_props (a b : Int) :
    mat2PowInt (cartanS1Int a) 2 = mat2OneInt ∧
    mat2PowInt (cartanS2Int b) 2 = mat2OneInt ∧
    mat2TrInt (cartanCoxInt a b) = a * b - 2 ∧
    mat2DetInt (cartanCoxInt a b) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [mat2PowInt, mat2OneInt, cartanS1Int, mat2MulInt]
    have h1 : (1 : Int) * -1 + 0 * 0 = -1 := by decide
    have h2 : (1 : Int) * -a + 0 * 1 = -a := by rw [Int.one_mul, Int.zero_mul, Int.add_zero]
    have h3 : (0 : Int) * -1 + 1 * 0 = 0 := by decide
    have h4 : (0 : Int) * -a + 1 * 1 = 1 := by rw [Int.zero_mul, Int.zero_add, Int.one_mul]
    rw [h1, h2, h3, h4]
    have h12 : (-1 : Int) * -a + -a * 1 = 0 := by
      rw [Int.neg_mul_neg, Int.one_mul, Int.mul_one]; omega
    rw [h12]
    simp [Int.mul_zero, Int.zero_mul]
  · simp only [mat2PowInt, mat2OneInt, cartanS2Int, mat2MulInt]
    have h1 : (1 : Int) * 1 + 0 * -b = 1 := by rw [Int.one_mul, Int.zero_mul, Int.add_zero]
    have h2 : (1 : Int) * 0 + 0 * -1 = 0 := by decide
    have h3 : (0 : Int) * 1 + 1 * -b = -b := by rw [Int.zero_mul, Int.zero_add, Int.one_mul]
    have h4 : (0 : Int) * 0 + 1 * -1 = -1 := by decide
    rw [h1, h2, h3, h4]
    have h21 : (-b : Int) * 1 + -1 * -b = 0 := by
      rw [Int.mul_one, Int.neg_mul_neg, Int.one_mul]; omega
    rw [h21]
    simp [Int.mul_zero, Int.zero_mul]
  · rw [cartanCoxInt_eq]
    simp only [mat2TrInt]
    omega
  · rw [cartanCoxInt_eq]
    simp only [mat2DetInt]
    rw [Int.mul_neg, Int.mul_one, Int.mul_neg]
    omega

private lemma cartan_small_orders (a b : Int) (hsym : a = 0 ↔ b = 0) :
    (a * b = 0 → mat2PowInt (cartanCoxInt a b) 2 = mat2OneInt) ∧
    (a * b = 1 → mat2PowInt (cartanCoxInt a b) 3 = mat2OneInt ∧
                  mat2PowInt (cartanCoxInt a b) 2 ≠ mat2OneInt) ∧
    (a * b = 2 → mat2PowInt (cartanCoxInt a b) 4 = mat2OneInt ∧
                  mat2PowInt (cartanCoxInt a b) 2 ≠ mat2OneInt ∧
                  mat2PowInt (cartanCoxInt a b) 3 ≠ mat2OneInt) ∧
    (a * b = 3 → mat2PowInt (cartanCoxInt a b) 6 = mat2OneInt ∧
                  mat2PowInt (cartanCoxInt a b) 2 ≠ mat2OneInt ∧
                  mat2PowInt (cartanCoxInt a b) 3 ≠ mat2OneInt ∧
                  mat2PowInt (cartanCoxInt a b) 4 ≠ mat2OneInt ∧
                  mat2PowInt (cartanCoxInt a b) 5 ≠ mat2OneInt) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hab
    have h0 : a = 0 ∧ b = 0 := by
      rcases Int.mul_eq_zero.mp hab with ha | hb
      · exact ⟨ha, hsym.mp ha⟩
      · exact ⟨hsym.mpr hb, hb⟩
    rcases h0 with ⟨rfl, rfl⟩
    decide
  · intro hab
    have ha : a ≠ 0 := by intro h; rw [h, Int.zero_mul] at hab; omega
    constructor
    · rw [mat2Pow_cartan_eq a b 2, hab]
      have h3 : chebInt (1 - 2) 3 = 0 := by decide
      have h2 : chebInt (1 - 2) 2 = -1 := by decide
      rw [h3, h2]
      simp [mat2OneInt]
    · intro heq
      rw [mat2Pow_cartan_eq a b 1, hab] at heq
      have h2 : chebInt (1 - 2) 2 = -1 := by decide
      have ha12 : chebInt (1 - 2) 2 * a = 0 := congrArg Mat2.a12 heq
      rw [h2, Int.neg_mul, Int.one_mul] at ha12
      omega
  · intro hab
    have ha : a ≠ 0 := by intro h; rw [h, Int.zero_mul] at hab; omega
    refine ⟨?_, ?_, ?_⟩
    · rw [mat2Pow_cartan_eq a b 3, hab]
      have h4 : chebInt (2 - 2) 4 = 0 := by decide
      have h3 : chebInt (2 - 2) 3 = -1 := by decide
      rw [h4, h3]
      simp [mat2OneInt]
    · intro heq
      rw [mat2Pow_cartan_eq a b 1, hab] at heq
      have h2 : chebInt (2 - 2) 2 = 0 := by decide
      have h1 : chebInt (2 - 2) 1 = 1 := by decide
      have ha11 : chebInt (2 - 2) 2 * (2 - 1) - chebInt (2 - 2) 1 = 1 := congrArg Mat2.a11 heq
      rw [h2, h1] at ha11
      omega
    · intro heq
      rw [mat2Pow_cartan_eq a b 2, hab] at heq
      have h3 : chebInt (2 - 2) 3 = -1 := by decide
      have ha12 : chebInt (2 - 2) 3 * a = 0 := congrArg Mat2.a12 heq
      rw [h3, Int.neg_mul, Int.one_mul] at ha12
      omega
  · intro hab
    have ha : a ≠ 0 := by intro h; rw [h, Int.zero_mul] at hab; omega
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [mat2Pow_cartan_eq a b 5, hab]
      have h6 : chebInt (3 - 2) 6 = 0 := by decide
      have h5 : chebInt (3 - 2) 5 = -1 := by decide
      rw [h6, h5]
      simp [mat2OneInt]
    · intro heq
      rw [mat2Pow_cartan_eq a b 1, hab] at heq
      have h2 : chebInt (3 - 2) 2 = 1 := by decide
      have ha12 : chebInt (3 - 2) 2 * a = 0 := congrArg Mat2.a12 heq
      rw [h2, Int.one_mul] at ha12
      exact ha ha12
    · intro heq
      rw [mat2Pow_cartan_eq a b 2, hab] at heq
      have h3 : chebInt (3 - 2) 3 = 0 := by decide
      have h2 : chebInt (3 - 2) 2 = 1 := by decide
      have ha11 : chebInt (3 - 2) 3 * (3 - 1) - chebInt (3 - 2) 2 = 1 := congrArg Mat2.a11 heq
      rw [h3, h2] at ha11
      omega
    · intro heq
      rw [mat2Pow_cartan_eq a b 3, hab] at heq
      have h4 : chebInt (3 - 2) 4 = -1 := by decide
      have ha12 : chebInt (3 - 2) 4 * a = 0 := congrArg Mat2.a12 heq
      rw [h4, Int.neg_mul, Int.one_mul] at ha12
      omega
    · intro heq
      rw [mat2Pow_cartan_eq a b 4, hab] at heq
      have h5 : chebInt (3 - 2) 5 = -1 := by decide
      have ha12 : chebInt (3 - 2) 5 * a = 0 := congrArg Mat2.a12 heq
      rw [h5, Int.neg_mul, Int.one_mul] at ha12
      omega

private lemma cartan_exact_order_classification (a b : Int) (m : Nat) (hm : 1 ≤ m)
    (hne1 : cartanCoxInt a b ≠ mat2OneInt)
    (hpow : mat2PowInt (cartanCoxInt a b) m = mat2OneInt)
    (hmin : ∀ k : Nat, 1 ≤ k → k < m → mat2PowInt (cartanCoxInt a b) k ≠ mat2OneInt) :
    m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 6 := by
  have hm2 : 2 ≤ m := by
    by_cases h1 : m = 1
    · subst h1
      have hpow1 : mat2PowInt (cartanCoxInt a b) 1 = cartanCoxInt a b := by
        rw [mat2Pow_cartan_eq a b 0, cartanCoxInt_eq]
        simp only [chebInt, Int.one_mul, Int.sub_zero]
      rw [hpow1] at hpow
      exact False.elim (hne1 hpow)
    · omega
  by_cases h0 : a * b = 0
  · by_cases hab0 : a = 0 ∧ b = 0
    · have h2 : mat2PowInt (cartanCoxInt a b) 2 = mat2OneInt := by
        rcases hab0 with ⟨rfl, rfl⟩; decide
      by_cases hm_eq : m = 2
      · exact Or.inl hm_eq
      · exact False.elim (hmin 2 (by omega) (by omega) h2)
    · have hne0 : a ≠ 0 ∨ b ≠ 0 := by
        by_cases ha : a = 0
        · right; intro hb; exact hab0 ⟨ha, hb⟩
        · exact Or.inl ha
      exact False.elim (cartan_zero_asymmetric_infinite a b h0 hne0 m hm hpow)
  · by_cases h1 : a * b = 1
    · have hsym : a = 0 ↔ b = 0 := by
        constructor
        · intro ha; rw [ha, Int.zero_mul] at h1; omega
        · intro hb; rw [hb, Int.mul_zero] at h1; omega
      rcases (cartan_small_orders a b hsym).2.1 h1 with ⟨h3, h2ne⟩
      by_cases hm_eq : m = 3
      · exact Or.inr (Or.inl hm_eq)
      · by_cases hlt : m < 3
        · have hm2' : m = 2 := by omega
          subst hm2'
          exact False.elim (h2ne hpow)
        · exact False.elim (hmin 3 (by omega) (by omega) h3)
    · by_cases h2 : a * b = 2
      · have hsym : a = 0 ↔ b = 0 := by
          constructor
          · intro ha; rw [ha, Int.zero_mul] at h2; omega
          · intro hb; rw [hb, Int.mul_zero] at h2; omega
        rcases (cartan_small_orders a b hsym).2.2.1 h2 with ⟨h4, h2ne, h3ne⟩
        by_cases hm_eq : m = 4
        · exact Or.inr (Or.inr (Or.inl hm_eq))
        · by_cases hlt : m < 4
          · have hcases : m = 2 ∨ m = 3 := by omega
            rcases hcases with rfl | rfl
            · exact False.elim (h2ne hpow)
            · exact False.elim (h3ne hpow)
          · exact False.elim (hmin 4 (by omega) (by omega) h4)
      · by_cases h3 : a * b = 3
        · have hsym : a = 0 ↔ b = 0 := by
            constructor
            · intro ha; rw [ha, Int.zero_mul] at h3; omega
            · intro hb; rw [hb, Int.mul_zero] at h3; omega
          rcases (cartan_small_orders a b hsym).2.2.2 h3 with ⟨h6, h2ne, h3ne, h4ne, h5ne⟩
          by_cases hm_eq : m = 6
          · exact Or.inr (Or.inr (Or.inr hm_eq))
          · by_cases hlt : m < 6
            · have hcases : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
              rcases hcases with rfl | rfl | rfl | rfl
              · exact False.elim (h2ne hpow)
              · exact False.elim (h3ne hpow)
              · exact False.elim (h4ne hpow)
              · exact False.elim (h5ne hpow)
            · exact False.elim (hmin 6 (by omega) (by omega) h6)
        · exact False.elim (cartan_infinite_order a b h0 h1 h2 h3 m hm hpow)

private lemma i25_poly_no_rational_root :
    ∀ p q : Int, q ≠ 0 → p * p - 3 * p * q + q * q ≠ 0 := by
  have hstrong : ∀ s : Nat, ∀ p q : Int, p.natAbs + q.natAbs ≤ s → q ≠ 0 →
      p * p - 3 * p * q + q * q ≠ 0 := by
    intro s
    induction s with
    | zero =>
      intro p q hs hq
      omega
    | succ s ih =>
      intro p q hs hq heq
      let a := p / 2
      let b := q / 2
      have hpe : p % 2 = 0 ∧ q % 2 = 0 := by
        have hp2 : p = 2 * a ∨ p = 2 * a + 1 := by omega
        have hq2 : q = 2 * b ∨ q = 2 * b + 1 := by omega
        rcases hp2 with hp0 | hp1 <;> rcases hq2 with hq0 | hq1
        · omega
        · rw [hp0, hq1] at heq
          have h32a : 3 * (2 * a) = 2 * (3 * a) := by omega
          have h32ab : 3 * (2 * a) * (2 * b) = 2 * (3 * a * (2 * b)) := by
            rw [h32a, Int.mul_assoc]
          have hpar : (2 * a * (2 * a) - 3 * (2 * a) * (2 * b + 1) + (2 * b + 1) * (2 * b + 1)) % 2 = 1 := by
            simp only [Int.mul_add, Int.add_mul, Int.mul_one, Int.one_mul]
            rw [Int.mul_assoc 2 a, Int.mul_assoc 2 b, h32ab, h32a]
            omega
          rw [heq] at hpar; omega
        · rw [hp1, hq0] at heq
          have h32a : 3 * (2 * a) = 2 * (3 * a) := by omega
          have h32b : 3 * (2 * b) = 2 * (3 * b) := by omega
          have h32ab : 3 * (2 * a) * (2 * b) = 2 * (3 * a * (2 * b)) := by
            rw [h32a, Int.mul_assoc]
          have hpar : ((2 * a + 1) * (2 * a + 1) - 3 * (2 * a + 1) * (2 * b) + 2 * b * (2 * b)) % 2 = 1 := by
            simp only [Int.mul_add, Int.add_mul, Int.mul_one, Int.one_mul]
            rw [Int.mul_assoc 2 a, Int.mul_assoc 2 b, h32ab, h32b]
            omega
          rw [heq] at hpar; omega
        · rw [hp1, hq1] at heq
          have h32a : 3 * (2 * a) = 2 * (3 * a) := by omega
          have h32b : 3 * (2 * b) = 2 * (3 * b) := by omega
          have h32ab : 3 * (2 * a) * (2 * b) = 2 * (3 * a * (2 * b)) := by
            rw [h32a, Int.mul_assoc]
          have hpar : ((2 * a + 1) * (2 * a + 1) - 3 * (2 * a + 1) * (2 * b + 1) + (2 * b + 1) * (2 * b + 1)) % 2 = 1 := by
            simp only [Int.mul_add, Int.add_mul, Int.mul_one, Int.one_mul]
            rw [Int.mul_assoc 2 a, Int.mul_assoc 2 b, h32ab, h32a, h32b]
            omega
          rw [heq] at hpar; omega
      let p' := a
      let q' := b
      have hp : p = 2 * p' := by omega
      have hq' : q = 2 * q' := by omega
      have hq'ne : q' ≠ 0 := by omega
      have heq' : 4 * (p' * p' - 3 * p' * q' + q' * q') = 0 := by
        rw [hp, hq'] at heq
        have h1 : (2 * p') * (2 * p') = 4 * (p' * p') := by
          rw [Int.mul_assoc 2 p' (2 * p'), Int.mul_comm p' (2 * p'),
              Int.mul_assoc 2 p' p', ← Int.mul_assoc 2 2 (p' * p')]
          rfl
        have h2 : 3 * (2 * p') * (2 * q') = 4 * (3 * p' * q') := by
          rw [← Int.mul_assoc 3 2 p', Int.mul_comm 3 2, Int.mul_assoc 2 3 p',
              Int.mul_assoc 2 (3 * p') (2 * q'), Int.mul_comm (3 * p') (2 * q'),
              Int.mul_assoc 2 q' (3 * p'), ← Int.mul_assoc 2 2 (q' * (3 * p')),
              Int.mul_comm q' (3 * p')]
          rfl
        have h3 : (2 * q') * (2 * q') = 4 * (q' * q') := by
          rw [Int.mul_assoc 2 q' (2 * q'), Int.mul_comm q' (2 * q'),
              Int.mul_assoc 2 q' q', ← Int.mul_assoc 2 2 (q' * q')]
          rfl
        rw [h1, h2, h3] at heq
        rw [Int.mul_add, Int.mul_sub]
        exact heq
      have hzero' : p' * p' - 3 * p' * q' + q' * q' = 0 := by omega
      exact ih p' q' (by omega) hq'ne hzero'
  intro p q hq
  exact hstrong (p.natAbs + q.natAbs) p q (Nat.le_refl _) hq

/-! ## Section 2: Part 2 — Realization of `I_2(5)` over `Z[phi]` -/

private lemma part2_proof :
    mat2PowZPhi i25S1 2 = mat2OneZPhi ∧
    mat2PowZPhi i25S2 2 = mat2OneZPhi ∧
    mat2PowZPhi i25Cox 5 = mat2OneZPhi ∧
    mat2PowZPhi i25Cox 1 ≠ mat2OneZPhi ∧
    mat2PowZPhi i25Cox 2 ≠ mat2OneZPhi ∧
    mat2PowZPhi i25Cox 3 ≠ mat2OneZPhi ∧
    mat2PowZPhi i25Cox 4 ≠ mat2OneZPhi := by
  decide

/-! ## Section 3: Part 3 — Character Table and Tensor-Square Decomposition of `I_2(5) = D_5` -/

private lemma d5_mem_elems (x : D5) : x ∈ d5Elems := by
  rcases x with ⟨⟨k, hk⟩, r⟩
  cases r
  · match k, hk with
    | 0, _ => simp [d5Elems]
    | 1, _ => simp [d5Elems]
    | 2, _ => simp [d5Elems]
    | 3, _ => simp [d5Elems]
    | 4, _ => simp [d5Elems]
  · match k, hk with
    | 0, _ => simp [d5Elems]
    | 1, _ => simp [d5Elems]
    | 2, _ => simp [d5Elems]
    | 3, _ => simp [d5Elems]
    | 4, _ => simp [d5Elems]

private lemma d5_forall_of_elems (P : D5 → Prop) [DecidablePred P]
    (h : d5Elems.all (fun x => decide (P x)) = true) : ∀ x : D5, P x := by
  intro x
  have hmem := d5_mem_elems x
  have hdec := List.all_eq_true.mp h x hmem
  exact of_decide_eq_true hdec

private lemma part3_proof :
    d5Elems.length = 10 ∧
    (∀ x : D5, x ∈ d5Elems) ∧
    d5Mul d5S d5S = d5One ∧
    d5Mul d5R (d5Mul d5R (d5Mul d5R (d5Mul d5R d5R))) = d5One ∧
    d5Mul d5S (d5Mul d5R d5S) = d5Inv d5R ∧
    (∀ g x : D5,
       chiTriv (d5Mul (d5Mul g x) (d5Inv g)) = chiTriv x ∧
       chiSign (d5Mul (d5Mul g x) (d5Inv g)) = chiSign x ∧
       chiR1 (d5Mul (d5Mul g x) (d5Inv g)) = chiR1 x ∧
       chiR2 (d5Mul (d5Mul g x) (d5Inv g)) = chiR2 x) ∧
    (d5Inner chiTriv chiTriv = zphiOfInt 10 ∧ d5Inner chiSign chiSign = zphiOfInt 10 ∧
     d5Inner chiR1 chiR1 = zphiOfInt 10 ∧ d5Inner chiR2 chiR2 = zphiOfInt 10 ∧
     d5Inner chiTriv chiSign = zphiZero ∧ d5Inner chiTriv chiR1 = zphiZero ∧
     d5Inner chiTriv chiR2 = zphiZero ∧ d5Inner chiSign chiR1 = zphiZero ∧
     d5Inner chiSign chiR2 = zphiZero ∧ d5Inner chiR1 chiR2 = zphiZero) ∧
    (∀ x : D5,
       zphiMul (chiR1 x) (chiR1 x) = zphiAdd (zphiAdd (chiTriv x) (chiSign x)) (chiR2 x) ∧
       zphiMul (chiR2 x) (chiR2 x) = zphiAdd (zphiAdd (chiTriv x) (chiSign x)) (chiR1 x) ∧
       zphiMul (chiR1 x) (chiR2 x) = zphiAdd (chiR1 x) (chiR2 x)) := by
  refine ⟨by decide, d5_mem_elems, by decide, by decide, by decide, ?_, by decide, ?_⟩
  · intro g
    refine d5_forall_of_elems _ ?_
    revert g
    refine d5_forall_of_elems _ (by decide)
  · refine d5_forall_of_elems _ (by decide)

/-! ## Section 4: Part 4 — Temperley-Lieb Truncation & Fibonacci Modular Datum -/

private lemma fib_mul_assoc (x y z : FibRing) :
    fibMul (fibMul x y) z = fibMul x (fibMul y z) := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  rcases z with ⟨e, f⟩
  simp only [fibMul, FibRing.mk.injEq]
  constructor
  · have h1 : (a * c + b * d) * e = a * c * e + b * d * e := Int.add_mul _ _ _
    have h2 : (a * d + b * c + b * d) * f = a * d * f + b * c * f + b * d * f := by
      rw [Int.add_mul, Int.add_mul]
    have h3 : a * (c * e + d * f) = a * (c * e) + a * (d * f) := Int.mul_add _ _ _
    have h4 : b * (c * f + d * e + d * f) = b * (c * f) + b * (d * e) + b * (d * f) := by
      rw [Int.mul_add, Int.mul_add]
    rw [h1, h2, h3, h4, Int.mul_assoc a c e, Int.mul_assoc b d e, Int.mul_assoc a d f,
        Int.mul_assoc b c f, Int.mul_assoc b d f]
    omega
  · have h1 : (a * c + b * d) * f = a * c * f + b * d * f := Int.add_mul _ _ _
    have h2 : (a * d + b * c + b * d) * e = a * d * e + b * c * e + b * d * e := by
      rw [Int.add_mul, Int.add_mul]
    have h3 : (a * d + b * c + b * d) * f = a * d * f + b * c * f + b * d * f := by
      rw [Int.add_mul, Int.add_mul]
    have h4 : a * (c * f + d * e + d * f) = a * (c * f) + a * (d * e) + a * (d * f) := by
      rw [Int.mul_add, Int.mul_add]
    have h5 : b * (c * e + d * f) = b * (c * e) + b * (d * f) := Int.mul_add _ _ _
    have h6 : b * (c * f + d * e + d * f) = b * (c * f) + b * (d * e) + b * (d * f) := by
      rw [Int.mul_add, Int.mul_add]
    rw [h1, h2, h3, h4, h5, h6,
        Int.mul_assoc a c f, Int.mul_assoc b d f, Int.mul_assoc a d e,
        Int.mul_assoc b c e, Int.mul_assoc b d e, Int.mul_assoc a d f,
        Int.mul_assoc b c f]
    omega

private lemma part4_proof :
    chebU zphiPhi 0 = zphiOne ∧
    chebU zphiPhi 1 = zphiPhi ∧
    chebU zphiPhi 2 = zphiPhi ∧
    chebU zphiPhi 3 = zphiOne ∧
    chebU zphiPhi 4 = zphiZero ∧
    (∀ x y : FibRing,
       fibQDim (fibAdd x y) = zphiAdd (fibQDim x) (fibQDim y) ∧
       fibQDim (fibMul x y) = zphiMul (fibQDim x) (fibQDim y) ∧
       fibMul x y = fibMul y x) ∧
    (∀ x y z : FibRing, fibMul (fibMul x y) z = fibMul x (fibMul y z)) ∧
    mat2MulZPhi fibSMatrix fibSMatrix =
      ⟨zphiAdd zphiOne (zphiMul zphiPhi zphiPhi), zphiZero,
       zphiZero, zphiAdd zphiOne (zphiMul zphiPhi zphiPhi)⟩ := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, fib_mul_assoc, by decide⟩
  intro x y
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  refine ⟨rfl, rfl, ?_⟩
  simp only [fibMul, FibRing.mk.injEq]
  rw [Int.mul_comm a c, Int.mul_comm b d, Int.mul_comm a d, Int.mul_comm b c]
  exact ⟨rfl, by omega⟩

private theorem main_proof : type_of% @OMA.S_mo_81495.main :=
  ⟨⟨cartan_basic_props, cartan_small_orders, cartan_infinite_order,
    cartan_exact_order_classification, i25_poly_no_rational_root⟩,
   part2_proof, part3_proof, part4_proof⟩

end OMA.S_mo_81495

theorem OMA.solution : type_of% @OMA.S_mo_81495.main :=
  OMA.S_mo_81495.main_proof
