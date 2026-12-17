import OMAStatements.S_mo_173556

open OMA.S_mo_173556

private lemma conj_zero {E : Type*} [Field E] (σ : FieldInvolution E) : σ.conj 0 = 0 := by
  have hadd := σ.map_add 0 0
  rw [add_zero] at hadd
  exact add_left_cancel (hadd.symm.trans (add_zero _).symm)

private lemma conj_neg {E : Type*} [Field E] (σ : FieldInvolution E) (x : E) :
    σ.conj (-x) = -σ.conj x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← σ.map_add, neg_add_cancel, conj_zero]

private lemma weilMul_assoc {E : Type*} [Field E] (σ : FieldInvolution E)
    (g h k : WeilR E) :
    weilMul σ (weilMul σ g h) k = weilMul σ g (weilMul σ h k) := by
  rcases g with ⟨bg, ⟨zg, hzg⟩⟩
  rcases h with ⟨bh, ⟨zh, hzh⟩⟩
  rcases k with ⟨bk, ⟨zk, hzk⟩⟩
  cases bg <;> cases bh <;> cases bk <;>
    simp only [weilMul, Prod.mk.injEq, Subtype.mk.injEq, true_and]
  · rw [mul_assoc]
  · rw [σ.map_mul, mul_assoc]
  · rw [mul_assoc]
  · rw [σ.map_mul, σ.invol, mul_neg, mul_assoc]
  · rw [mul_assoc]
  · rw [σ.map_mul, mul_assoc]
  · rw [neg_mul, mul_assoc]
  · rw [conj_neg, σ.map_mul, σ.invol, neg_mul, mul_neg, mul_assoc]

private lemma indWeilParam_one {E F : Type*} [Field E] [Field F]
    (σ : FieldInvolution E) (χ : MultChar E F) :
    indWeilParam σ χ (false, ⟨1, one_ne_zero⟩) = ⟨1, 0, 0, 1⟩ := by
  dsimp only [indWeilParam]
  have h1 : conjUnit σ ⟨1, one_ne_zero⟩ = ⟨1, one_ne_zero⟩ := Subtype.ext σ.map_one
  rw [h1, χ.map_one]

private lemma conjUnit_mul {E : Type*} [Field E] (σ : FieldInvolution E)
    (u v : { z : E // z ≠ 0 }) :
    conjUnit σ ⟨u.1 * v.1, mul_ne_zero u.2 v.2⟩ =
      ⟨(conjUnit σ u).1 * (conjUnit σ v).1, mul_ne_zero (conjUnit σ u).2 (conjUnit σ v).2⟩ :=
  Subtype.ext (σ.map_mul u.1 v.1)

private lemma conjUnit_invol {E : Type*} [Field E] (σ : FieldInvolution E)
    (u : { z : E // z ≠ 0 }) :
    conjUnit σ (conjUnit σ u) = u :=
  Subtype.ext (σ.invol u.1)

private lemma indWeilParam_mul {E F : Type*} [Field E] [Field F]
    (σ : FieldInvolution E) (χ : MultChar E F) (g h : WeilR E) :
    indWeilParam σ χ (weilMul σ g h) =
      mat2Mul (indWeilParam σ χ g) (indWeilParam σ χ h) := by
  rcases g with ⟨bg, u⟩
  rcases h with ⟨bh, v⟩
  cases bg <;> cases bh
  · simp only [weilMul, indWeilParam, mat2Mul, mul_zero, zero_mul, add_zero, zero_add]
    congr 1
    · exact χ.map_mul u v
    · rw [conjUnit_mul, χ.map_mul]
  · simp only [weilMul, indWeilParam, mat2Mul, mul_zero, zero_mul, add_zero, zero_add]
    congr 1
    · have hc : conjUnit σ ⟨σ.conj u.1 * v.1, mul_ne_zero (conjUnit σ u).2 v.2⟩ =
          ⟨u.1 * (conjUnit σ v).1, mul_ne_zero u.2 (conjUnit σ v).2⟩ := by
        apply Subtype.ext
        change σ.conj (σ.conj u.1 * v.1) = u.1 * σ.conj v.1
        rw [σ.map_mul, σ.invol]
      rw [hc, χ.map_mul, mul_left_comm]
    · exact χ.map_mul (conjUnit σ u) v
  · simp only [weilMul, indWeilParam, mat2Mul, mul_zero, zero_mul, add_zero, zero_add]
    congr 1
    · rw [conjUnit_mul, χ.map_mul, mul_assoc]
    · exact χ.map_mul u v
  · simp only [weilMul, indWeilParam, mat2Mul, mul_zero, zero_mul, add_zero, zero_add]
    congr 1
    · let negOne : { z : E // z ≠ 0 } := ⟨-1, neg_ne_zero.mpr one_ne_zero⟩
      let uv : { z : E // z ≠ 0 } := ⟨(conjUnit σ u).1 * v.1, mul_ne_zero (conjUnit σ u).2 v.2⟩
      have heq : (⟨-(σ.conj u.1 * v.1),
          neg_ne_zero.mpr (mul_ne_zero (conjUnit σ u).2 v.2)⟩ : { z : E // z ≠ 0 }) =
          ⟨negOne.1 * uv.1, mul_ne_zero negOne.2 uv.2⟩ := by
        apply Subtype.ext
        change -(σ.conj u.1 * v.1) = (-1 : E) * (σ.conj u.1 * v.1)
        rw [neg_one_mul]
      rw [heq, χ.map_mul negOne uv, χ.map_mul (conjUnit σ u) v, mul_assoc]
    · let negOne : { z : E // z ≠ 0 } := ⟨-1, neg_ne_zero.mpr one_ne_zero⟩
      let negCv : { z : E // z ≠ 0 } :=
        ⟨negOne.1 * (conjUnit σ v).1, mul_ne_zero negOne.2 (conjUnit σ v).2⟩
      have heq : conjUnit σ ⟨-(σ.conj u.1 * v.1),
          neg_ne_zero.mpr (mul_ne_zero (conjUnit σ u).2 v.2)⟩ =
          ⟨u.1 * negCv.1, mul_ne_zero u.2 negCv.2⟩ := by
        apply Subtype.ext
        change σ.conj (-(σ.conj u.1 * v.1)) = u.1 * (-1 * σ.conj v.1)
        rw [conj_neg, σ.map_mul, σ.invol, neg_one_mul, mul_neg]
      rw [heq, χ.map_mul u negCv, χ.map_mul negOne (conjUnit σ v)]

private lemma irred_of_ne_conj {E F : Type*} [Field E] [Field F]
    (σ : FieldInvolution E) (χ : MultChar E F)
    (hsep : ∃ z : { z : E // z ≠ 0 }, χ.toFun z ≠ χ.toFun (conjUnit σ z)) :
    IsIrredWeilParam (indWeilParam σ χ) := by
  rcases hsep with ⟨z0, hz0⟩
  rintro ⟨a, b⟩ hne hall
  have h1 := hall (false, z0)
  simp only [indWeilParam, mat2Apply, zero_mul, add_zero, zero_add] at h1
  have hab : a * b * (χ.toFun (conjUnit σ z0) - χ.toFun z0) = 0 := by
    rw [mul_sub]
    have hl : a * (χ.toFun (conjUnit σ z0) * b) = a * b * χ.toFun (conjUnit σ z0) := by ac_rfl
    have hr : b * (χ.toFun z0 * a) = a * b * χ.toFun z0 := by ac_rfl
    rw [← hl, ← hr, h1, sub_self]
  have hdiff : χ.toFun (conjUnit σ z0) - χ.toFun z0 ≠ 0 :=
    sub_ne_zero.mpr hz0.symm
  have hab0 : a * b = 0 := (mul_eq_zero.mp hab).resolve_right hdiff
  have hj := hall (true, ⟨1, one_ne_zero⟩)
  simp only [indWeilParam, mat2Apply, zero_mul, add_zero, zero_add, χ.map_one, one_mul] at hj
  have hc1 : conjUnit σ ⟨1, one_ne_zero⟩ = ⟨1, one_ne_zero⟩ := Subtype.ext σ.map_one
  rw [hc1, χ.map_one, mul_one] at hj
  rcases mul_eq_zero.mp hab0 with ha | hb
  · have hbne : b ≠ 0 := fun hb0 => hne (Prod.ext ha hb0)
    rw [ha, zero_mul] at hj
    have hneg : b * (χ.toFun ⟨-1, neg_ne_zero.mpr one_ne_zero⟩ * b) = 0 := hj.symm
    have hcb : χ.toFun ⟨-1, neg_ne_zero.mpr one_ne_zero⟩ * b = 0 :=
      (mul_eq_zero.mp hneg).resolve_left hbne
    have hc0 : χ.toFun ⟨-1, neg_ne_zero.mpr one_ne_zero⟩ = 0 :=
      (mul_eq_zero.mp hcb).resolve_right hbne
    exact χ.ne_zero ⟨-1, neg_ne_zero.mpr one_ne_zero⟩ hc0
  · have hane : a ≠ 0 := fun ha0 => hne (Prod.ext ha0 hb)
    rw [hb, zero_mul] at hj
    exact hane ((mul_eq_zero.mp hj).elim id id)

private lemma not_irred_of_eq_conj {E F : Type*} [Field E] [Field F]
    (σ : FieldInvolution E) (χ : MultChar E F)
    (heq : ∀ z : { z : E // z ≠ 0 }, χ.toFun z = χ.toFun (conjUnit σ z))
    (hsq : ∃ s : F, s * s = χ.toFun ⟨-1, neg_ne_zero.mpr one_ne_zero⟩) :
    ¬ IsIrredWeilParam (indWeilParam σ χ) := by
  rcases hsq with ⟨s, hs⟩
  intro hirred
  apply hirred (s, 1) (fun h0 => one_ne_zero (congrArg Prod.snd h0))
  intro g
  rcases g with ⟨bg, z⟩
  cases bg
  · simp only [indWeilParam, mat2Apply, zero_mul, add_zero, zero_add, mul_one, one_mul]
    rw [← heq z, mul_comm]
  · simp only [indWeilParam, mat2Apply, zero_mul, add_zero, zero_add, mul_one, one_mul]
    rw [← heq z, ← hs]
    ac_rfl

private lemma base_change_restriction_and_twist {E F : Type*} [Field E] [Field F]
    (σ : FieldInvolution E) (χ : MultChar E F) :
    (∀ z : { z : E // z ≠ 0 },
      mat2Apply (indWeilParam σ χ (false, z)) (1, 0) = (χ.toFun z, 0) ∧
      mat2Apply (indWeilParam σ χ (false, z)) (0, 1) = (0, χ.toFun (conjUnit σ z))) ∧
    (∀ z : { z : E // z ≠ 0 },
      mat2Mul (indWeilParam σ χ (true, ⟨1, one_ne_zero⟩)) (indWeilParam σ χ (false, z)) =
      mat2Mul (indWeilParam σ χ (false, conjUnit σ z)) (indWeilParam σ χ (true, ⟨1, one_ne_zero⟩))) ∧
    (∀ g : WeilR E,
      mat2Mul (mat2Mul ⟨1, 0, 0, -1⟩ (indWeilParam σ χ g)) ⟨1, 0, 0, -1⟩ =
      mat2Scale (weilSgn g) (indWeilParam σ χ g)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z
    constructor
    · simp only [indWeilParam, mat2Apply, mul_one, mul_zero, add_zero]
    · simp only [indWeilParam, mat2Apply, mul_one, mul_zero, zero_add]
  · intro z
    have h1 : conjUnit σ ⟨1, one_ne_zero⟩ = ⟨1, one_ne_zero⟩ := Subtype.ext σ.map_one
    simp only [indWeilParam, mat2Mul, h1, χ.map_one, mul_one, one_mul,
      mul_zero, zero_mul, add_zero, zero_add, conjUnit_invol]
    congr 1
    rw [mul_comm]
  · intro g
    rcases g with ⟨bg, z⟩
    cases bg
    · simp only [indWeilParam, mat2Mul, mat2Scale, weilSgn, Bool.false_eq_true, ite_false,
        mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one, neg_mul, mul_neg, neg_neg,
        neg_zero]
    · simp only [indWeilParam, mat2Mul, mat2Scale, weilSgn, ite_true,
        mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one, neg_mul, mul_neg,
        neg_zero]

private lemma gaussMul_comm (u v : ℤ × ℤ) : gaussMul u v = gaussMul v u := by
  unfold gaussMul
  apply Prod.ext <;> dsimp only
  · rw [Int.mul_comm u.1 v.1, Int.mul_comm u.2 v.2]
  · rw [Int.mul_comm u.1 v.2, Int.mul_comm u.2 v.1, Int.add_comm]

private lemma gaussMul_assoc (u v w : ℤ × ℤ) :
    gaussMul (gaussMul u v) w = gaussMul u (gaussMul v w) := by
  unfold gaussMul
  apply Prod.ext <;> dsimp only
  · rw [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add]
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
    omega
  · rw [Int.sub_mul, Int.add_mul, Int.mul_add, Int.mul_sub]
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
    omega

private lemma gaussMul_one_right (u : ℤ × ℤ) : gaussMul u (1, 0) = u := by
  unfold gaussMul
  apply Prod.ext <;> dsimp only <;> omega

private lemma gaussPow_add (u : ℤ × ℤ) (m n : ℕ) :
    gaussPow u (m + n) = gaussMul (gaussPow u m) (gaussPow u n) := by
  induction m with
  | zero =>
    rw [Nat.zero_add]
    change gaussPow u n = gaussMul (1, 0) (gaussPow u n)
    rw [gaussMul_comm, gaussMul_one_right]
  | succ m ih =>
    rw [Nat.succ_add]
    change gaussMul u (gaussPow u (m + n)) = gaussMul (gaussMul u (gaussPow u m)) (gaussPow u n)
    rw [ih, gaussMul_assoc]

private lemma gaussConj_mul (u v : ℤ × ℤ) :
    gaussConj (gaussMul u v) = gaussMul (gaussConj u) (gaussConj v) := by
  unfold gaussConj gaussMul
  apply Prod.ext <;> dsimp only
  · rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
  · rw [Int.mul_neg, Int.neg_mul]
    omega

private lemma gaussPow_conj (u : ℤ × ℤ) (n : ℕ) :
    gaussPow (gaussConj u) n = gaussConj (gaussPow u n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change gaussMul (gaussConj u) (gaussPow (gaussConj u) n) =
      gaussConj (gaussMul u (gaussPow u n))
    rw [ih, gaussConj_mul]

private lemma gaussPow_34_mod5 (n : ℕ) :
    (gaussPow (3, 4) (n + 1)).1 % 5 = 3 ∧ (gaussPow (3, 4) (n + 1)).2 % 5 = 4 := by
  induction n with
  | zero =>
    change (3 * 1 - 4 * 0) % 5 = 3 ∧ (3 * 0 + 4 * 1) % 5 = 4
    omega
  | succ n ih =>
    rcases ih with ⟨hre, him⟩
    change (3 * (gaussPow (3, 4) (n + 1)).1 - 4 * (gaussPow (3, 4) (n + 1)).2) % 5 = 3 ∧
      (3 * (gaussPow (3, 4) (n + 1)).2 + 4 * (gaussPow (3, 4) (n + 1)).1) % 5 = 4
    omega

private lemma gaussPow_34_prod_conj (k : ℕ) :
    gaussMul (gaussPow (3, 4) k) (gaussPow (3, -4) k) = ((25 : ℤ) ^ k, 0) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change gaussMul (gaussMul (3, 4) (gaussPow (3, 4) k))
      (gaussMul (3, -4) (gaussPow (3, -4) k)) = ((25 : ℤ) ^ (k + 1), 0)
    have hstep : gaussMul (gaussMul (3, 4) (gaussPow (3, 4) k))
        (gaussMul (3, -4) (gaussPow (3, -4) k)) =
        gaussMul (gaussMul (3, 4) (3, -4))
          (gaussMul (gaussPow (3, 4) k) (gaussPow (3, -4) k)) := by
      rw [gaussMul_assoc, ← gaussMul_assoc (gaussPow (3, 4) k) (3, -4),
        gaussMul_comm (gaussPow (3, 4) k) (3, -4), gaussMul_assoc, ← gaussMul_assoc]
    rw [hstep, ih]
    have h25 : gaussMul (3, 4) (3, -4) = (25, 0) := rfl
    rw [h25]
    unfold gaussMul
    apply Prod.ext <;> dsimp only
    · rw [Int.mul_zero, Int.sub_zero, Int.pow_succ, Int.mul_comm]
    · rw [Int.mul_zero, Int.zero_mul, Int.add_zero]

private lemma gauss_34_ne_conj_pow (d : ℕ) :
    gaussPow (3, 4) (d + 1) ≠ gaussPow (3, -4) (d + 1) := by
  intro heq
  have hconj : gaussPow (3, -4) (d + 1) = gaussConj (gaussPow (3, 4) (d + 1)) :=
    gaussPow_conj (3, 4) (d + 1)
  rw [hconj] at heq
  have him : (gaussPow (3, 4) (d + 1)).2 = -(gaussPow (3, 4) (d + 1)).2 :=
    congrArg Prod.snd heq
  have hmod := (gaussPow_34_mod5 d).2
  omega

private lemma int_pow25_ne_zero (k : ℕ) : (25 : ℤ) ^ k ≠ 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Int.pow_succ]
    intro h
    rcases Int.mul_eq_zero.mp h with h1 | h2
    · exact ih h1
    · omega

private lemma gauss_char_sep (p q : ℕ) :
    (∀ z : ℤ × ℤ, z ≠ (0, 0) →
      gaussMul (gaussPow z p) (gaussPow (gaussConj z) q) =
      gaussMul (gaussPow z q) (gaussPow (gaussConj z) p)) ↔ p = q := by
  constructor
  · intro hall
    have h34 := hall (3, 4) (by intro h; have := congrArg Prod.fst h; omega)
    by_cases hpq : p = q
    · exact hpq
    · exfalso
      have hlt_or : p < q ∨ q < p := Nat.lt_or_gt_of_ne hpq
      rcases hlt_or with hlt | hgt
      · obtain ⟨d, rfl⟩ : ∃ d, q = p + (d + 1) := ⟨q - p - 1, by omega⟩
        rw [gaussPow_add (gaussConj (3, 4)) p (d + 1), gaussPow_add (3, 4) p (d + 1)] at h34
        have hL : gaussMul (gaussPow (3, 4) p)
            (gaussMul (gaussPow (gaussConj (3, 4)) p) (gaussPow (gaussConj (3, 4)) (d + 1))) =
            gaussMul ((25 : ℤ) ^ p, 0) (gaussPow (3, -4) (d + 1)) := by
          rw [← gaussMul_assoc]
          change gaussMul (gaussMul (gaussPow (3, 4) p) (gaussPow (3, -4) p))
            (gaussPow (3, -4) (d + 1)) = _
          rw [gaussPow_34_prod_conj p]
        have hR : gaussMul (gaussMul (gaussPow (3, 4) p) (gaussPow (3, 4) (d + 1)))
            (gaussPow (gaussConj (3, 4)) p) =
            gaussMul ((25 : ℤ) ^ p, 0) (gaussPow (3, 4) (d + 1)) := by
          rw [gaussMul_assoc, gaussMul_comm (gaussPow (3, 4) (d + 1)), ← gaussMul_assoc]
          change gaussMul (gaussMul (gaussPow (3, 4) p) (gaussPow (3, -4) p))
            (gaussPow (3, 4) (d + 1)) = _
          rw [gaussPow_34_prod_conj p]
        rw [hL, hR] at h34
        have h25ne : (25 : ℤ) ^ p ≠ 0 := int_pow25_ne_zero p
        have h1 : (25 : ℤ) ^ p * (gaussPow (3, -4) (d + 1)).1 =
            (25 : ℤ) ^ p * (gaussPow (3, 4) (d + 1)).1 := by
          have := congrArg Prod.fst h34
          dsimp only [gaussMul] at this
          rw [Int.zero_mul, Int.zero_mul, Int.sub_zero, Int.sub_zero] at this
          exact this
        have h2 : (25 : ℤ) ^ p * (gaussPow (3, -4) (d + 1)).2 =
            (25 : ℤ) ^ p * (gaussPow (3, 4) (d + 1)).2 := by
          have := congrArg Prod.snd h34
          dsimp only [gaussMul] at this
          rw [Int.zero_mul, Int.zero_mul, Int.add_zero, Int.add_zero] at this
          exact this
        exact gauss_34_ne_conj_pow d
          (Prod.ext (Int.eq_of_mul_eq_mul_left h25ne h1).symm
            (Int.eq_of_mul_eq_mul_left h25ne h2).symm)
      · obtain ⟨d, rfl⟩ : ∃ d, p = q + (d + 1) := ⟨p - q - 1, by omega⟩
        rw [gaussPow_add (3, 4) q (d + 1), gaussPow_add (gaussConj (3, 4)) q (d + 1)] at h34
        have hL : gaussMul (gaussMul (gaussPow (3, 4) q) (gaussPow (3, 4) (d + 1)))
            (gaussPow (gaussConj (3, 4)) q) =
            gaussMul ((25 : ℤ) ^ q, 0) (gaussPow (3, 4) (d + 1)) := by
          rw [gaussMul_assoc, gaussMul_comm (gaussPow (3, 4) (d + 1)), ← gaussMul_assoc]
          change gaussMul (gaussMul (gaussPow (3, 4) q) (gaussPow (3, -4) q))
            (gaussPow (3, 4) (d + 1)) = _
          rw [gaussPow_34_prod_conj q]
        have hR : gaussMul (gaussPow (3, 4) q)
            (gaussMul (gaussPow (gaussConj (3, 4)) q) (gaussPow (gaussConj (3, 4)) (d + 1))) =
            gaussMul ((25 : ℤ) ^ q, 0) (gaussPow (3, -4) (d + 1)) := by
          rw [← gaussMul_assoc]
          change gaussMul (gaussMul (gaussPow (3, 4) q) (gaussPow (3, -4) q))
            (gaussPow (3, -4) (d + 1)) = _
          rw [gaussPow_34_prod_conj q]
        rw [hL, hR] at h34
        have h25ne : (25 : ℤ) ^ q ≠ 0 := int_pow25_ne_zero q
        have h1 : (25 : ℤ) ^ q * (gaussPow (3, 4) (d + 1)).1 =
            (25 : ℤ) ^ q * (gaussPow (3, -4) (d + 1)).1 := by
          have := congrArg Prod.fst h34
          dsimp only [gaussMul] at this
          rw [Int.zero_mul, Int.zero_mul, Int.sub_zero, Int.sub_zero] at this
          exact this
        have h2 : (25 : ℤ) ^ q * (gaussPow (3, 4) (d + 1)).2 =
            (25 : ℤ) ^ q * (gaussPow (3, -4) (d + 1)).2 := by
          have := congrArg Prod.snd h34
          dsimp only [gaussMul] at this
          rw [Int.zero_mul, Int.zero_mul, Int.add_zero, Int.add_zero] at this
          exact this
        exact gauss_34_ne_conj_pow d
          (Prod.ext (Int.eq_of_mul_eq_mul_left h25ne h1)
            (Int.eq_of_mul_eq_mul_left h25ne h2))
  · rintro rfl _ _
    rfl

theorem OMA.solution : type_of% @OMA.S_mo_173556.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro E F _ _ σ χ
    exact ⟨weilMul_assoc σ, indWeilParam_one σ χ, indWeilParam_mul σ χ⟩
  · intro E F _ _ σ χ
    exact ⟨irred_of_ne_conj σ χ, not_irred_of_eq_conj σ χ⟩
  · intro E F _ _ σ χ
    exact base_change_restriction_and_twist σ χ
  · exact gauss_char_sep
