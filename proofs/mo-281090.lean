import OMAStatements.S_mo_281090

namespace OMA.S_mo_281090

/-!
# Proof of mo-281090 (Component Identification for Kodaira Type I_{2n}^*)

All auxiliary definitions and lemmas are private and constructive (zero
Classical.choice).
-/

/-! ## Section 1: Field and Discrete Valuation Algebra -/

private theorem f_add_zero (F : DVField) (a : F.K) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

private theorem f_add_right_neg (F : DVField) (a : F.K) : F.add a (F.neg a) = F.zero := by
  rw [F.add_comm, F.add_left_neg]

private theorem f_mul_one (F : DVField) (a : F.K) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

private theorem f_right_distrib (F : DVField) (a b c : F.K) :
    F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

private theorem f_mul_zero (F : DVField) (a : F.K) : F.mul a F.zero = F.zero := by
  have hd := F.left_distrib a F.zero F.zero
  rw [F.zero_add] at hd
  have h1 := congrArg (F.add (F.neg (F.mul a F.zero))) hd
  rw [F.add_left_neg, ← F.add_assoc, F.add_left_neg, F.zero_add] at h1
  exact h1.symm

private theorem f_zero_mul (F : DVField) (a : F.K) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, f_mul_zero]

private theorem f_neg_eq_of_add_zero (F : DVField) (a b : F.K) (h : F.add a b = F.zero) :
    a = F.neg b := by
  have h1 := congrArg (fun z => F.add z (F.neg b)) h
  rw [F.zero_add, F.add_assoc, f_add_right_neg, f_add_zero] at h1
  exact h1

private theorem f_neg_neg (F : DVField) (a : F.K) : F.neg (F.neg a) = a :=
  (f_neg_eq_of_add_zero F a (F.neg a) (f_add_right_neg F a)).symm

private theorem f_mul_neg (F : DVField) (a b : F.K) : F.mul a (F.neg b) = F.neg (F.mul a b) := by
  apply f_neg_eq_of_add_zero
  rw [← F.left_distrib, F.add_left_neg, f_mul_zero]

private theorem f_neg_mul (F : DVField) (a b : F.K) : F.mul (F.neg a) b = F.neg (F.mul a b) := by
  rw [F.mul_comm, f_mul_neg, F.mul_comm]

private theorem f_neg_add (F : DVField) (a b : F.K) :
    F.neg (F.add a b) = F.add (F.neg a) (F.neg b) := by
  symm
  apply f_neg_eq_of_add_zero
  have : Std.Associative F.add := ⟨F.add_assoc⟩
  have : Std.Commutative F.add := ⟨F.add_comm⟩
  have h1 : F.add (F.add (F.neg a) (F.neg b)) (F.add a b) =
      F.add (F.add (F.neg a) a) (F.add (F.neg b) b) := by ac_rfl
  rw [h1, F.add_left_neg, F.add_left_neg, F.zero_add]

private theorem f_sub_self (F : DVField) (a : F.K) : fSub F a a = F.zero :=
  f_add_right_neg F a

private theorem f_zero_sub (F : DVField) (a : F.K) : fSub F F.zero a = F.neg a := by
  unfold fSub; exact F.zero_add (F.neg a)

private theorem f_sub_add_cancel (F : DVField) (a b : F.K) : F.add (fSub F a b) b = a := by
  unfold fSub; rw [F.add_assoc, F.add_left_neg, f_add_zero]

private theorem f_add_sub_cancel (F : DVField) (a b : F.K) : fSub F (F.add a b) b = a := by
  unfold fSub; rw [F.add_assoc, f_add_right_neg, f_add_zero]

private theorem f_neg_sub (F : DVField) (a b : F.K) : F.neg (fSub F a b) = fSub F b a := by
  unfold fSub; rw [f_neg_add, f_neg_neg, F.add_comm]

private theorem f_mul_sub (F : DVField) (a b c : F.K) :
    F.mul a (fSub F b c) = fSub F (F.mul a b) (F.mul a c) := by
  unfold fSub; rw [F.left_distrib, f_mul_neg]

private theorem f_sub_mul (F : DVField) (a b c : F.K) :
    F.mul (fSub F a b) c = fSub F (F.mul a c) (F.mul b c) := by
  unfold fSub; rw [f_right_distrib, f_neg_mul]

private theorem f_sub_eq_zero_iff (F : DVField) (a b : F.K) : fSub F a b = F.zero ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun z => F.add z b) h
    rw [f_sub_add_cancel, F.zero_add] at h1
    exact h1
  · intro h; rw [h, f_sub_self]

private theorem f_inv_mul_cancel (F : DVField) (a : F.K) (ha : a ≠ F.zero) :
    F.mul (F.inv a) a = F.one := by
  rw [F.mul_comm]; exact F.mul_inv_cancel a ha

private theorem f_eq_zero_of_mul_eq_zero_left (F : DVField) (a b : F.K)
    (ha : a ≠ F.zero) (h : F.mul a b = F.zero) : b = F.zero := by
  have h1 := congrArg (F.mul (F.inv a)) h
  rw [← F.mul_assoc, f_inv_mul_cancel F a ha, F.one_mul, f_mul_zero] at h1
  exact h1

private theorem f_ne_zero_of_val (F : DVField) (a : F.K) (k : Int) (h : F.val a = some k) :
    a ≠ F.zero := by
  intro h0
  rw [h0, F.val_zero] at h
  cases h

private theorem f_val_one (F : DVField) : F.val F.one = some 0 := by
  rcases F.val_ne_zero F.one F.one_ne_zero with ⟨k, hk⟩
  have hm := F.val_mul F.one F.one k k hk hk
  rw [F.one_mul, hk] at hm
  have h0 : k = 0 := by
    have : k = k + k := Option.some.inj hm
    omega
  rw [← h0]; exact hk

private theorem f_val_inv (F : DVField) (a : F.K) (k : Int) (ha : F.val a = some k) :
    F.val (F.inv a) = some (-k) := by
  have hne := f_ne_zero_of_val F a k ha
  have hinv_ne : F.inv a ≠ F.zero := by
    intro h0
    have h1 := F.mul_inv_cancel a hne
    rw [h0, f_mul_zero] at h1
    exact F.one_ne_zero h1.symm
  rcases F.val_ne_zero (F.inv a) hinv_ne with ⟨m, hm⟩
  have hmul := F.val_mul a (F.inv a) k m ha hm
  rw [F.mul_inv_cancel a hne, f_val_one] at hmul
  have heq : 0 = k + m := Option.some.inj hmul
  have hm_eq : m = -k := by omega
  rw [hm, hm_eq]

private theorem f_val_pow (F : DVField) (a : F.K) (k : Int) (ha : F.val a = some k) (m : Nat) :
    F.val (fPow F a m) = some ((m : Int) * k) := by
  induction m with
  | zero =>
    simp only [fPow, Int.ofNat_zero, Int.zero_mul]
    exact f_val_one F
  | succ r ih =>
    simp only [fPow]
    have hmul := F.val_mul (fPow F a r) a ((r : Int) * k) k ih ha
    rw [hmul]
    congr 1
    have hcast : ((r + 1 : Nat) : Int) = (r : Int) + 1 := by omega
    rw [hcast, Int.add_mul, Int.one_mul]

private theorem f_val_pow_pi (F : DVField) (m : Nat) :
    F.val (fPow F F.pi m) = some (m : Int) := by
  have h := f_val_pow F F.pi 1 F.val_pi m
  rw [Int.mul_one] at h
  exact h

private theorem f_pow_add (F : DVField) (a : F.K) (m n : Nat) :
    fPow F a (m + n) = F.mul (fPow F a m) (fPow F a n) := by
  induction n with
  | zero => simp only [Nat.add_zero, fPow, f_mul_one]
  | succ k ih =>
    have hs : m + (k + 1) = (m + k) + 1 := by omega
    rw [hs]
    simp only [fPow]
    rw [ih, F.mul_assoc]

private theorem vGe_zero (F : DVField) (k : Int) : vGe F k F.zero := by
  intro m hm; rw [F.val_zero] at hm; cases hm

private theorem vGe_of_val (F : DVField) (k m : Int) (a : F.K)
    (ha : F.val a = some m) (hkm : k ≤ m) : vGe F k a := by
  intro m' hm'
  rw [ha] at hm'
  have : m = m' := Option.some.inj hm'
  omega

private theorem vGe_mono (F : DVField) (k1 k2 : Int) (a : F.K)
    (hle : k1 ≤ k2) (h : vGe F k2 a) : vGe F k1 a := by
  intro m hm; have := h m hm; omega

private theorem vGe_add (F : DVField) (k : Int) (a b : F.K)
    (ha : vGe F k a) (hb : vGe F k b) : vGe F k (F.add a b) :=
  F.val_add_ge a b k ha hb

private theorem vGe_neg (F : DVField) (k : Int) (a : F.K) (ha : vGe F k a) :
    vGe F k (F.neg a) := by
  intro m hm; rw [F.val_neg] at hm; exact ha m hm

private theorem vGe_sub (F : DVField) (k : Int) (a b : F.K)
    (ha : vGe F k a) (hb : vGe F k b) : vGe F k (fSub F a b) :=
  vGe_add F k a (F.neg b) ha (vGe_neg F k b hb)

private theorem vGe_mul (F : DVField) (k1 k2 : Int) (a b : F.K)
    (ha : vGe F k1 a) (hb : vGe F k2 b) : vGe F (k1 + k2) (F.mul a b) := by
  intro m hm
  cases hva : F.val a with
  | none =>
    exfalso
    have hne : a ≠ F.zero := fun h0 => by rw [h0, f_zero_mul, F.val_zero] at hm; cases hm
    rcases F.val_ne_zero a hne with ⟨ka, hka⟩
    rw [hva] at hka; cases hka
  | some ka =>
    cases hvb : F.val b with
    | none =>
      exfalso
      have hne : b ≠ F.zero := fun h0 => by rw [h0, f_mul_zero, F.val_zero] at hm; cases hm
      rcases F.val_ne_zero b hne with ⟨kb, hkb⟩
      rw [hvb] at hkb; cases hkb
    | some kb =>
      have hmul := F.val_mul a b ka kb hva hvb
      rw [hmul] at hm
      have heq : ka + kb = m := Option.some.inj hm
      have h1 := ha ka hva
      have h2 := hb kb hvb
      omega

private theorem vGe_of_mul_ge (F : DVField) (ka m : Int) (a b : F.K)
    (ha : F.val a = some ka) (hm : vGe F m (F.mul a b)) : vGe F (m - ka) b := by
  intro kb hkb
  have hmul := F.val_mul a b ka kb ha hkb
  have hge := hm (ka + kb) hmul
  omega

private theorem vGe_of_sq_ge (F : DVField) (k : Int) (y : F.K)
    (h : vGe F (2 * k - 1) (F.mul y y)) : vGe F k y := by
  intro ky hky
  have hmul := F.val_mul y y ky ky hky hky
  have hge := h (ky + ky) hmul
  omega

private theorem val_add_of_lt (F : DVField) (ka : Int) (a b : F.K)
    (ha : F.val a = some ka) (hb : vGe F (ka + 1) b) : F.val (F.add a b) = some ka := by
  have hge_ab : vGe F ka (F.add a b) :=
    vGe_add F ka a b (vGe_of_val F ka ka a ha (by omega)) (vGe_mono F ka (ka + 1) b (by omega) hb)
  cases hab : F.val (F.add a b) with
  | none =>
    exfalso
    have hge_a : vGe F (ka + 1) a := by
      have heq : a = F.add (F.add a b) (F.neg b) := by
        rw [F.add_assoc, f_add_right_neg, f_add_zero]
      rw [heq]
      exact vGe_add F (ka + 1) (F.add a b) (F.neg b)
        (fun m hm => by rw [hab] at hm; cases hm) (vGe_neg F (ka + 1) b hb)
    have := hge_a ka ha
    omega
  | some m =>
    have hm1 : ka ≤ m := hge_ab m hab
    by_cases hgt : ka + 1 ≤ m
    · exfalso
      have heq : a = F.add (F.add a b) (F.neg b) := by
        rw [F.add_assoc, f_add_right_neg, f_add_zero]
      have hge_a : vGe F (ka + 1) a := by
        rw [heq]
        exact vGe_add F (ka + 1) (F.add a b) (F.neg b)
          (vGe_of_val F (ka + 1) m (F.add a b) hab hgt) (vGe_neg F (ka + 1) b hb)
      have := hge_a ka ha
      omega
    · have hmeq : m = ka := by omega
      rw [hmeq]

private theorem val_add_of_gt (F : DVField) (kb : Int) (a b : F.K)
    (ha : vGe F (kb + 1) a) (hb : F.val b = some kb) : F.val (F.add a b) = some kb := by
  rw [F.add_comm]
  exact val_add_of_lt F kb b a hb ha

private theorem val_sub_of_lt (F : DVField) (ka : Int) (a b : F.K)
    (ha : F.val a = some ka) (hb : vGe F (ka + 1) b) : F.val (fSub F a b) = some ka := by
  unfold fSub
  exact val_add_of_lt F ka a (F.neg b) ha (vGe_neg F (ka + 1) b hb)

private theorem val_sub_of_gt (F : DVField) (kb : Int) (a b : F.K)
    (ha : vGe F (kb + 1) a) (hb : F.val b = some kb) : F.val (fSub F a b) = some kb := by
  unfold fSub
  have hnb : F.val (F.neg b) = some kb := by rw [F.val_neg]; exact hb
  exact val_add_of_gt F kb a (F.neg b) ha hnb

private theorem val_sq_even (F : DVField) (y : F.K) (m : Int) (h : F.val (F.mul y y) = some m) :
    ∃ ky : Int, m = 2 * ky := by
  have hne : y ≠ F.zero := by
    intro h0; rw [h0, f_zero_mul, F.val_zero] at h; cases h
  rcases F.val_ne_zero y hne with ⟨ky, hky⟩
  have hm := F.val_mul y y ky ky hky hky
  rw [hm] at h
  have heq : ky + ky = m := Option.some.inj h
  exact ⟨ky, by omega⟩

private theorem val_le_zero_of_not_vGe1 (F : DVField) (x : F.K) (h : ¬ vGe F 1 x) :
    ∃ k : Int, F.val x = some k ∧ k ≤ 0 := by
  cases hx : F.val x with
  | none =>
    exfalso
    apply h
    intro m hm; rw [hx] at hm; cases hm
  | some k =>
    by_cases hk : 1 ≤ k
    · exfalso
      apply h
      exact vGe_of_val F 1 k x hx hk
    · exact ⟨k, rfl, by omega⟩

/-! ## Section 2: I_{2n}^* Coefficient Valuations and Point Classification -/

private theorem val_coeffA2 {F : DVField} (C : I2nStarCurve F) :
    F.val (coeffA2 C) = some 1 := by
  unfold coeffA2
  exact F.val_mul F.pi C.alpha 1 0 F.val_pi C.val_alpha

private theorem vGe_coeffA4 {F : DVField} (C : I2nStarCurve F) :
    vGe F ((C.n : Int) + 2) (coeffA4 C) := by
  unfold coeffA4
  have hpi := f_val_pow_pi F (C.n + 2)
  have h := vGe_mul F ((C.n + 2 : Nat) : Int) 0 (fPow F F.pi (C.n + 2)) C.beta
    (vGe_of_val F _ _ _ hpi (by omega)) C.beta_int
  exact vGe_mono F ((C.n : Int) + 2) _ _ (by omega) h

private theorem vGe_coeffA6 {F : DVField} (C : I2nStarCurve F) :
    vGe F (2 * (C.n : Int) + 3) (coeffA6 C) := by
  unfold coeffA6
  have hpi := f_val_pow_pi F (2 * C.n + 3)
  have h := vGe_mul F ((2 * C.n + 3 : Nat) : Int) 0 (fPow F F.pi (2 * C.n + 3)) C.gamma
    (vGe_of_val F _ _ _ hpi (by omega)) C.gamma_int
  exact vGe_mono F (2 * (C.n : Int) + 3) _ _ (by omega) h

private theorem valuation_gap (F : DVField) (C : I2nStarCurve F) (x y : F.K) (k : Int)
    (hcurve : F.mul y y = weierRHS C x) (hx : F.val x = some k) :
    ¬ (2 ≤ k ∧ k ≤ (C.n : Int)) := by
  rintro ⟨hk1, hk2⟩
  have hx2 : F.val (F.mul x x) = some (k + k) := F.val_mul x x k k hx hx
  have hx3 : F.val (F.mul (F.mul x x) x) = some (k + k + k) :=
    F.val_mul (F.mul x x) x (k + k) k hx2 hx
  have ha2x2 : F.val (F.mul (coeffA2 C) (F.mul x x)) = some (1 + (k + k)) :=
    F.val_mul (coeffA2 C) (F.mul x x) 1 (k + k) (val_coeffA2 C) hx2
  have ht1 : F.val (F.add (F.mul (F.mul x x) x) (F.mul (coeffA2 C) (F.mul x x))) =
      some (1 + (k + k)) :=
    val_add_of_gt F (1 + (k + k)) _ _
      (vGe_of_val F _ _ _ hx3 (by omega)) ha2x2
  have ha4x : vGe F (1 + (k + k) + 1) (F.mul (coeffA4 C) x) :=
    vGe_mono F _ (((C.n : Int) + 2) + k) _ (by omega)
      (vGe_mul F ((C.n : Int) + 2) k (coeffA4 C) x (vGe_coeffA4 C) (vGe_of_val F k k x hx (by omega)))
  have ht2 : F.val (F.add (F.add (F.mul (F.mul x x) x) (F.mul (coeffA2 C) (F.mul x x)))
      (F.mul (coeffA4 C) x)) = some (1 + (k + k)) :=
    val_add_of_lt F (1 + (k + k)) _ _ ht1 ha4x
  have ha6 : vGe F (1 + (k + k) + 1) (coeffA6 C) :=
    vGe_mono F _ (2 * (C.n : Int) + 3) _ (by omega) (vGe_coeffA6 C)
  have hrhs : F.val (weierRHS C x) = some (1 + (k + k)) :=
    val_add_of_lt F (1 + (k + k)) _ _ ht2 ha6
  rw [← hcurve] at hrhs
  rcases val_sq_even F y (1 + (k + k)) hrhs with ⟨ky, hky⟩
  omega

private theorem near_comp_char (F : DVField) (C : I2nStarCurve F) (x y : F.K)
    (hcurve : F.mul y y = weierRHS C x) (hx : F.val x = some 1) :
    vGe F 2 (F.add x (coeffA2 C)) ∧ vGe F 2 y := by
  have hn := C.n_pos
  have hx1 : vGe F 1 x := vGe_of_val F 1 1 x hx (by omega)
  have hx2 : F.val (F.mul x x) = some 2 := F.val_mul x x 1 1 hx hx
  have hx3 : vGe F 3 (F.mul (F.mul x x) x) :=
    vGe_mono F 3 (2 + 1) _ (by omega) (vGe_mul F 2 1 _ _ (vGe_of_val F 2 2 _ hx2 (by omega)) hx1)
  have ha2x2 : vGe F 3 (F.mul (coeffA2 C) (F.mul x x)) :=
    vGe_mono F 3 (1 + 2) _ (by omega)
      (vGe_mul F 1 2 _ _ (vGe_of_val F 1 1 _ (val_coeffA2 C) (by omega)) (vGe_of_val F 2 2 _ hx2 (by omega)))
  have ha4x : vGe F 4 (F.mul (coeffA4 C) x) :=
    vGe_mono F 4 (((C.n : Int) + 2) + 1) _ (by omega)
      (vGe_mul F ((C.n : Int) + 2) 1 (coeffA4 C) x (vGe_coeffA4 C) hx1)
  have ha6 : vGe F 4 (coeffA6 C) :=
    vGe_mono F 4 (2 * (C.n : Int) + 3) _ (by omega) (vGe_coeffA6 C)
  have hrhs3 : vGe F 3 (weierRHS C x) := by
    unfold weierRHS
    exact vGe_add F 3 _ _
      (vGe_add F 3 _ _ (vGe_add F 3 _ _ hx3 ha2x2) (vGe_mono F 3 4 _ (by omega) ha4x))
      (vGe_mono F 3 4 _ (by omega) ha6)
  rw [← hcurve] at hrhs3
  have hy2 : vGe F 2 y := vGe_of_sq_ge F 2 y hrhs3
  have hy2sq : vGe F 4 (F.mul y y) :=
    vGe_mono F 4 (2 + 2) _ (by omega) (vGe_mul F 2 2 y y hy2 hy2)
  rw [hcurve] at hy2sq
  have hsum_eq : F.mul (F.mul x x) (F.add x (coeffA2 C)) =
      fSub F (fSub F (weierRHS C x) (coeffA6 C)) (F.mul (coeffA4 C) x) := by
    unfold weierRHS
    rw [f_add_sub_cancel, f_add_sub_cancel, F.left_distrib, F.mul_comm (F.mul x x) (coeffA2 C)]
  have hsum4 : vGe F 4 (F.mul (F.mul x x) (F.add x (coeffA2 C))) := by
    rw [hsum_eq]
    exact vGe_sub F 4 _ _ (vGe_sub F 4 _ _ hy2sq ha6) ha4x
  have hxa2 : vGe F 2 (F.add x (coeffA2 C)) :=
    vGe_mono F 2 (4 - 2) _ (by omega) (vGe_of_mul_ge F 2 4 (F.mul x x) _ hx2 hsum4)
  exact ⟨hxa2, hy2⟩

private theorem far_comp_char (F : DVField) (C : I2nStarCurve F) (x y : F.K)
    (hcurve : F.mul y y = weierRHS C x) (hx : vGe F ((C.n : Int) + 1) x) :
    vGe F ((C.n : Int) + 2) y ∧
    (vGe F ((C.n : Int) + 2) (fSub F x (F.mul (fPow F F.pi (C.n + 1)) C.r1)) ∨
     vGe F ((C.n : Int) + 2) (fSub F x (F.mul (fPow F F.pi (C.n + 1)) C.r2))) := by
  have : Std.Associative F.add := ⟨F.add_assoc⟩
  have : Std.Commutative F.add := ⟨F.add_comm⟩
  have : Std.Associative F.mul := ⟨F.mul_assoc⟩
  have : Std.Commutative F.mul := ⟨F.mul_comm⟩
  have hn := C.n_pos
  have hx2 : vGe F (2 * (C.n : Int) + 2) (F.mul x x) :=
    vGe_mono F _ (((C.n : Int) + 1) + ((C.n : Int) + 1)) _ (by omega) (vGe_mul F _ _ x x hx hx)
  have hx3 : vGe F (2 * (C.n : Int) + 4) (F.mul (F.mul x x) x) :=
    vGe_mono F _ ((2 * (C.n : Int) + 2) + ((C.n : Int) + 1)) _ (by omega) (vGe_mul F _ _ _ x hx2 hx)
  have ha2x2 : vGe F (2 * (C.n : Int) + 3) (F.mul (coeffA2 C) (F.mul x x)) :=
    vGe_mono F _ (1 + (2 * (C.n : Int) + 2)) _ (by omega)
      (vGe_mul F 1 _ _ _ (vGe_of_val F 1 1 _ (val_coeffA2 C) (by omega)) hx2)
  have ha4x : vGe F (2 * (C.n : Int) + 3) (F.mul (coeffA4 C) x) :=
    vGe_mono F _ (((C.n : Int) + 2) + ((C.n : Int) + 1)) _ (by omega)
      (vGe_mul F _ _ _ x (vGe_coeffA4 C) hx)
  have ha6 := vGe_coeffA6 C
  have hrhs_ge : vGe F (2 * (C.n : Int) + 3) (weierRHS C x) := by
    unfold weierRHS
    exact vGe_add F _ _ _
      (vGe_add F _ _ _ (vGe_add F _ _ _ (vGe_mono F _ _ _ (by omega) hx3) ha2x2) ha4x) ha6
  rw [← hcurve] at hrhs_ge
  have hy : vGe F ((C.n : Int) + 2) y :=
    vGe_of_sq_ge F ((C.n : Int) + 2) y (vGe_mono F _ (2 * (C.n : Int) + 3) _ (by omega) hrhs_ge)
  have hy2 : vGe F (2 * (C.n : Int) + 4) (F.mul y y) :=
    vGe_mono F _ (((C.n : Int) + 2) + ((C.n : Int) + 2)) _ (by omega) (vGe_mul F _ _ y y hy hy)
  rw [hcurve] at hy2
  let pn1 := fPow F F.pi (C.n + 1)
  have hpn1 : F.val pn1 = some ((C.n + 1 : Nat) : Int) := f_val_pow_pi F (C.n + 1)
  have hpn1_ne : pn1 ≠ F.zero := f_ne_zero_of_val F pn1 _ hpn1
  have hpn1_inv : F.val (F.inv pn1) = some (-((C.n + 1 : Nat) : Int)) := f_val_inv F pn1 _ hpn1
  let u := F.mul x (F.inv pn1)
  have hu0 : vGe F 0 u :=
    vGe_mono F 0 (((C.n : Int) + 1) + (-((C.n + 1 : Nat) : Int))) _ (by omega)
      (vGe_mul F _ _ x (F.inv pn1) hx (vGe_of_val F _ _ _ hpn1_inv (by omega)))
  have hxu : x = F.mul pn1 u := by
    show x = F.mul pn1 (F.mul x (F.inv pn1))
    rw [F.mul_comm x (F.inv pn1), ← F.mul_assoc, F.mul_inv_cancel pn1 hpn1_ne, F.one_mul]
  let pn23 := fPow F F.pi (2 * C.n + 3)
  have hpn23 : F.val pn23 = some ((2 * C.n + 3 : Nat) : Int) := f_val_pow_pi F (2 * C.n + 3)
  have hquad_eq :
      F.add (F.add (F.mul (coeffA2 C) (F.mul x x)) (F.mul (coeffA4 C) x)) (coeffA6 C) =
      F.mul pn23 (F.add (F.add (F.mul C.alpha (F.mul u u)) (F.mul C.beta u)) C.gamma) := by
    have hpow1 : pn23 = F.mul F.pi (F.mul pn1 pn1) := by
      show fPow F F.pi (2 * C.n + 3) = F.mul F.pi (F.mul (fPow F F.pi (C.n + 1)) (fPow F F.pi (C.n + 1)))
      have he : 2 * C.n + 3 = 1 + ((C.n + 1) + (C.n + 1)) := by omega
      rw [he, f_pow_add, f_pow_add]
      have hp1 : fPow F F.pi 1 = F.pi := by simp only [fPow, F.one_mul]
      rw [hp1]
    have hpow2 : pn23 = F.mul (fPow F F.pi (C.n + 2)) pn1 := by
      show fPow F F.pi (2 * C.n + 3) = F.mul (fPow F F.pi (C.n + 2)) (fPow F F.pi (C.n + 1))
      have he : 2 * C.n + 3 = (C.n + 2) + (C.n + 1) := by omega
      rw [he, f_pow_add]
    rw [F.left_distrib, F.left_distrib]
    congr 1
    · congr 1
      · unfold coeffA2; rw [hxu, hpow1]; ac_rfl
      · unfold coeffA4; rw [hxu, hpow2]; ac_rfl
  have hquad_ge : vGe F (2 * (C.n : Int) + 4)
      (F.mul pn23 (F.add (F.add (F.mul C.alpha (F.mul u u)) (F.mul C.beta u)) C.gamma)) := by
    rw [← hquad_eq]
    have hrearr :
        F.add (F.add (F.mul (coeffA2 C) (F.mul x x)) (F.mul (coeffA4 C) x)) (coeffA6 C) =
        fSub F (weierRHS C x) (F.mul (F.mul x x) x) := by
      unfold weierRHS
      have h1 : F.add (F.add (F.add (F.mul (F.mul x x) x) (F.mul (coeffA2 C) (F.mul x x)))
          (F.mul (coeffA4 C) x)) (coeffA6 C) =
          F.add (F.add (F.add (F.mul (coeffA2 C) (F.mul x x)) (F.mul (coeffA4 C) x)) (coeffA6 C))
            (F.mul (F.mul x x) x) := by ac_rfl
      rw [h1, f_add_sub_cancel]
    rw [hrearr]
    exact vGe_sub F _ _ _ hy2 hx3
  have hQ1 : vGe F 1 (F.add (F.add (F.mul C.alpha (F.mul u u)) (F.mul C.beta u)) C.gamma) :=
    vGe_mono F 1 ((2 * (C.n : Int) + 4) - ((2 * C.n + 3 : Nat) : Int)) _ (by omega)
      (vGe_of_mul_ge F _ _ pn23 _ hpn23 hquad_ge)
  have hdiff_id :
      fSub F (F.add (F.add (F.mul C.alpha (F.mul u u)) (F.mul C.beta u)) C.gamma)
        (F.mul C.alpha (F.mul (fSub F u C.r1) (fSub F u C.r2))) =
      F.add (F.mul (F.add C.beta (F.mul C.alpha (F.add C.r1 C.r2))) u)
        (fSub F C.gamma (F.mul (F.mul C.alpha C.r1) C.r2)) := by
    have hexp : F.mul (fSub F u C.r1) (fSub F u C.r2) =
        F.add (fSub F (F.mul u u) (F.mul (F.add C.r1 C.r2) u)) (F.mul C.r1 C.r2) := by
      rw [f_sub_mul, f_mul_sub, f_mul_sub, f_right_distrib]
      unfold fSub; simp only [f_neg_add, f_neg_neg]
      have hcm : F.mul u C.r2 = F.mul C.r2 u := F.mul_comm u C.r2
      rw [hcm]; ac_rfl
    rw [hexp, F.left_distrib C.alpha, f_mul_sub F C.alpha, f_right_distrib F C.beta (F.mul C.alpha (F.add C.r1 C.r2)) u]
    unfold fSub; simp only [f_neg_add, f_neg_neg]
    have ha1 : F.mul C.alpha (F.mul (F.add C.r1 C.r2) u) =
        F.mul (F.mul C.alpha (F.add C.r1 C.r2)) u := by ac_rfl
    have ha2 : F.mul C.alpha (F.mul C.r1 C.r2) =
        F.mul (F.mul C.alpha C.r1) C.r2 := by ac_rfl
    rw [ha1, ha2]
    have hstep1 :
        F.add (F.add (F.add (F.mul C.alpha (F.mul u u)) (F.mul C.beta u)) C.gamma)
          (F.add (F.add (F.neg (F.mul C.alpha (F.mul u u))) (F.mul (F.mul C.alpha (F.add C.r1 C.r2)) u))
            (F.neg (F.mul (F.mul C.alpha C.r1) C.r2))) =
        F.add (F.add (F.mul C.alpha (F.mul u u)) (F.neg (F.mul C.alpha (F.mul u u))))
          (F.add (F.add (F.mul C.beta u) (F.mul (F.mul C.alpha (F.add C.r1 C.r2)) u))
            (F.add C.gamma (F.neg (F.mul (F.mul C.alpha C.r1) C.r2)))) := by ac_rfl
    rw [hstep1, f_add_right_neg, F.zero_add]
  have hdiff1 : vGe F 1
      (fSub F (F.add (F.add (F.mul C.alpha (F.mul u u)) (F.mul C.beta u)) C.gamma)
        (F.mul C.alpha (F.mul (fSub F u C.r1) (fSub F u C.r2)))) := by
    rw [hdiff_id]
    exact vGe_add F 1 _ _
      (vGe_mono F 1 (1 + 0) _ (by omega) (vGe_mul F 1 0 _ u C.quad_sum hu0))
      C.quad_prod
  have hfact1 : vGe F 1 (F.mul C.alpha (F.mul (fSub F u C.r1) (fSub F u C.r2))) := by
    have heq : F.mul C.alpha (F.mul (fSub F u C.r1) (fSub F u C.r2)) =
        fSub F (F.add (F.add (F.mul C.alpha (F.mul u u)) (F.mul C.beta u)) C.gamma)
          (fSub F (F.add (F.add (F.mul C.alpha (F.mul u u)) (F.mul C.beta u)) C.gamma)
            (F.mul C.alpha (F.mul (fSub F u C.r1) (fSub F u C.r2)))) := by
      unfold fSub; rw [f_neg_add, f_neg_neg, ← F.add_assoc, f_add_right_neg, F.zero_add]
    rw [heq]
    exact vGe_sub F 1 _ _ hQ1 hdiff1
  have hprod1 : vGe F 1 (F.mul (fSub F u C.r1) (fSub F u C.r2)) :=
    vGe_mono F 1 (1 - 0) _ (by omega) (vGe_of_mul_ge F 0 1 C.alpha _ C.val_alpha hfact1)
  have hu_root : vGe F 1 (fSub F u C.r1) ∨ vGe F 1 (fSub F u C.r2) := by
    cases h1 : F.val (fSub F u C.r1) with
    | none => exact Or.inl (fun m hm => by rw [h1] at hm; cases hm)
    | some k1 =>
      by_cases hk1 : 1 ≤ k1
      · exact Or.inl (vGe_of_val F 1 k1 _ h1 hk1)
      · right
        have h1_ge0 : 0 ≤ k1 := (vGe_sub F 0 u C.r1 hu0 C.r1_int) k1 h1
        have hk1_0 : k1 = 0 := by omega
        rw [hk1_0] at h1
        exact vGe_mono F 1 (1 - 0) _ (by omega) (vGe_of_mul_ge F 0 1 (fSub F u C.r1) _ h1 hprod1)
  refine ⟨hy, ?_⟩
  rcases hu_root with hr1 | hr2
  · left
    have hmul_eq : fSub F x (F.mul pn1 C.r1) = F.mul pn1 (fSub F u C.r1) := by
      rw [hxu, f_mul_sub]
    rw [hmul_eq]
    exact vGe_mono F ((C.n : Int) + 2) (((C.n + 1 : Nat) : Int) + 1) _ (by omega)
      (vGe_mul F _ 1 pn1 _ (vGe_of_val F _ _ _ hpn1 (by omega)) hr1)
  · right
    have hmul_eq : fSub F x (F.mul pn1 C.r2) = F.mul pn1 (fSub F u C.r2) := by
      rw [hxu, f_mul_sub]
    rw [hmul_eq]
    exact vGe_mono F ((C.n : Int) + 2) (((C.n + 1 : Nat) : Int) + 1) _ (by omega)
      (vGe_mul F _ 1 pn1 _ (vGe_of_val F _ _ _ hpn1 (by omega)) hr2)

private theorem far_x_vGe {F : DVField} (C : I2nStarCurve F) (x r : F.K)
    (hr : vGe F 0 r) (hfar : vGe F ((C.n : Int) + 2) (fSub F x (F.mul (fPow F F.pi (C.n + 1)) r))) :
    vGe F ((C.n : Int) + 1) x := by
  have hpi := f_val_pow_pi F (C.n + 1)
  have hpr : vGe F ((C.n : Int) + 1) (F.mul (fPow F F.pi (C.n + 1)) r) :=
    vGe_mono F _ (((C.n + 1 : Nat) : Int) + 0) _ (by omega)
      (vGe_mul F _ 0 _ r (vGe_of_val F _ _ _ hpi (by omega)) hr)
  have heq : x = F.add (fSub F x (F.mul (fPow F F.pi (C.n + 1)) r))
      (F.mul (fPow F F.pi (C.n + 1)) r) := (f_sub_add_cancel F _ _).symm
  rw [heq]
  exact vGe_add F _ _ _ (vGe_mono F _ ((C.n : Int) + 2) _ (by omega) hfar) hpr

private theorem inComp_exists_unique (F : DVField) (C : I2nStarCurve F) (P : Point C) :
    (∃ c : Comp, InComp C P c) ∧
    (∀ c1 c2 : Comp, InComp C P c1 → InComp C P c2 → c1 = c2) := by
  have hn := C.n_pos
  constructor
  · cases P with
    | O => exact ⟨(false, false), trivial⟩
    | affine x y hcurve =>
      cases hx : F.val x with
      | none =>
        have hfar := (far_comp_char F C x y hcurve (fun m hm => by rw [hx] at hm; cases hm)).2
        rcases hfar with h1 | h2
        · exact ⟨(true, false), h1⟩
        · exact ⟨(true, true), h2⟩
      | some k =>
        by_cases hk0 : k ≤ 0
        · refine ⟨(false, false), ?_⟩
          intro h1
          have := h1 k hx
          omega
        · by_cases hk1 : k = 1
          · rw [hk1] at hx
            exact ⟨(false, true), hx⟩
          · have hge : (C.n : Int) + 1 ≤ k := by
              by_cases hle : k ≤ (C.n : Int)
              · exact absurd ⟨by omega, hle⟩ (valuation_gap F C x y k hcurve hx)
              · omega
            have hfar := (far_comp_char F C x y hcurve (vGe_of_val F _ k x hx hge)).2
            rcases hfar with h1 | h2
            · exact ⟨(true, false), h1⟩
            · exact ⟨(true, true), h2⟩
  · intro c1 c2 h1 h2
    cases P with
    | O =>
      rcases c1 with ⟨a1, b1⟩; rcases c2 with ⟨a2, b2⟩
      cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> first | rfl | exact False.elim h1 | exact False.elim h2
    | affine x y _ =>
      have : Std.Associative F.add := ⟨F.add_assoc⟩
      have : Std.Commutative F.add := ⟨F.add_comm⟩
      have hfar_not_near : ∀ r : F.K, vGe F 0 r →
          vGe F ((C.n : Int) + 2) (fSub F x (F.mul (fPow F F.pi (C.n + 1)) r)) →
          vGe F 1 x ∧ F.val x ≠ some 1 := by
        intro r hr hfar
        have hxn := far_x_vGe C x r hr hfar
        refine ⟨vGe_mono F 1 _ x (by omega) hxn, ?_⟩
        intro hx1
        have := hxn 1 hx1
        omega
      have hfar_disj :
          vGe F ((C.n : Int) + 2) (fSub F x (F.mul (fPow F F.pi (C.n + 1)) C.r1)) →
          vGe F ((C.n : Int) + 2) (fSub F x (F.mul (fPow F F.pi (C.n + 1)) C.r2)) → False := by
        intro hr1 hr2
        have hsub : fSub F (fSub F x (F.mul (fPow F F.pi (C.n + 1)) C.r2))
            (fSub F x (F.mul (fPow F F.pi (C.n + 1)) C.r1)) =
            F.mul (fPow F F.pi (C.n + 1)) (fSub F C.r1 C.r2) := by
          rw [f_mul_sub]
          unfold fSub; simp only [f_neg_add, f_neg_neg]
          have h1' : F.add (F.add x (F.neg (F.mul (fPow F F.pi (C.n + 1)) C.r2)))
              (F.add (F.neg x) (F.mul (fPow F F.pi (C.n + 1)) C.r1)) =
              F.add (F.add x (F.neg x))
                (F.add (F.mul (fPow F F.pi (C.n + 1)) C.r1)
                  (F.neg (F.mul (fPow F F.pi (C.n + 1)) C.r2))) := by ac_rfl
          rw [h1', f_add_right_neg, F.zero_add]
        have hge : vGe F ((C.n : Int) + 2) (F.mul (fPow F F.pi (C.n + 1)) (fSub F C.r1 C.r2)) := by
          rw [← hsub]; exact vGe_sub F _ _ _ hr2 hr1
        have hval := F.val_mul (fPow F F.pi (C.n + 1)) (fSub F C.r1 C.r2)
          ((C.n + 1 : Nat) : Int) 0 (f_val_pow_pi F (C.n + 1)) C.r1_ne_r2
        have hle := hge _ hval
        omega
      rcases c1 with ⟨a1, b1⟩; rcases c2 with ⟨a2, b2⟩
      cases a1 <;> cases b1 <;> cases a2 <;> cases b2
      · rfl
      · exfalso; exact h1 (vGe_of_val F 1 1 x h2 (by omega))
      · exfalso; exact h1 (hfar_not_near C.r1 C.r1_int h2).1
      · exfalso; exact h1 (hfar_not_near C.r2 C.r2_int h2).1
      · exfalso; exact h2 (vGe_of_val F 1 1 x h1 (by omega))
      · rfl
      · exfalso; exact (hfar_not_near C.r1 C.r1_int h2).2 h1
      · exfalso; exact (hfar_not_near C.r2 C.r2_int h2).2 h1
      · exfalso; exact h2 (hfar_not_near C.r1 C.r1_int h1).1
      · exfalso; exact (hfar_not_near C.r1 C.r1_int h1).2 h2
      · rfl
      · exfalso; exact hfar_disj h1 h2
      · exfalso; exact h2 (hfar_not_near C.r2 C.r2_int h1).1
      · exfalso; exact (hfar_not_near C.r2 C.r2_int h1).2 h2
      · exfalso; exact hfar_disj h2 h1
      · rfl

/-! ## Section 3: Elliptic Curve Group Law and Vieta Identities -/

private def InFar {F : DVField} (C : I2nStarCurve F) (P : Point C) (r : F.K) : Prop :=
  match P with
  | Point.O => False
  | Point.affine x _ _ => vGe F ((C.n : Int) + 2) (fSub F x (F.mul (fPow F F.pi (C.n + 1)) r))

private theorem inComp_far1_iff {F : DVField} (C : I2nStarCurve F) (P : Point C) :
    InComp C P (true, false) ↔ InFar C P C.r1 := by
  cases P <;> exact Iff.rfl

private theorem inComp_far2_iff {F : DVField} (C : I2nStarCurve F) (P : Point C) :
    InComp C P (true, true) ↔ InFar C P C.r2 := by
  cases P <;> exact Iff.rfl

private theorem negPt_inComp {F : DVField} (C : I2nStarCurve F) (P : Point C) (c : Comp)
    (h : InComp C P c) : InComp C (negPt C P) c := by
  cases P with
  | O => exact h
  | affine _ _ _ =>
    rcases c with ⟨a, b⟩
    cases a <;> cases b <;> exact h

private theorem isSum_comm {F : DVField} (C : I2nStarCurve F) (P1 P2 P3 : Point C)
    (h : IsSum C P1 P2 P3) : IsSum C P2 P1 P3 := by
  have : Std.Associative F.add := ⟨F.add_assoc⟩
  have : Std.Commutative F.add := ⟨F.add_comm⟩
  cases P1 with
  | O =>
    cases P2 with
    | O => exact h
    | affine _ _ _ => exact h
  | affine x1 y1 hc1 =>
    cases P2 with
    | O => exact h
    | affine x2 y2 hc2 =>
      cases P3 with
      | O => exact ⟨h.1.symm, by rw [F.add_comm]; exact h.2⟩
      | affine x3 y3 hc3 =>
        rcases h with ⟨hne, hx3, hy3⟩ | ⟨heq, hyq, hy0, hx3, hy3⟩
        · left
          have hlam_eq :
              F.mul (fSub F y1 y2) (F.inv (fSub F x1 x2)) =
              F.mul (fSub F y2 y1) (F.inv (fSub F x2 x1)) := by
            have hne1 : fSub F x2 x1 ≠ F.zero := fun h0 => hne ((f_sub_eq_zero_iff F x2 x1).mp h0).symm
            have hne2 : fSub F x1 x2 ≠ F.zero := fun h0 => hne ((f_sub_eq_zero_iff F x1 x2).mp h0)
            have hinv_neg : F.inv (fSub F x1 x2) = F.neg (F.inv (fSub F x2 x1)) := by
              have hm : F.mul (fSub F x1 x2) (F.neg (F.inv (fSub F x2 x1))) = F.one := by
                rw [← f_neg_sub F x2 x1, f_neg_mul, f_mul_neg, f_neg_neg, F.mul_inv_cancel _ hne1]
              have h1 := congrArg (F.mul (F.inv (fSub F x1 x2))) hm
              rw [← F.mul_assoc, f_inv_mul_cancel F _ hne2, F.one_mul, f_mul_one] at h1
              exact h1.symm
            rw [← f_neg_sub F y2 y1, hinv_neg, f_neg_mul, f_mul_neg, f_neg_neg]
          refine ⟨hne.symm, ?_, ?_⟩
          · show x3 = fSub F (fSub F (fSub F (F.mul (F.mul (fSub F y1 y2) (F.inv (fSub F x1 x2)))
              (F.mul (fSub F y1 y2) (F.inv (fSub F x1 x2)))) (coeffA2 C)) x2) x1
            rw [hlam_eq, hx3]
            unfold fSub; ac_rfl
          · show y3 = fSub F (F.mul (F.mul (fSub F y1 y2) (F.inv (fSub F x1 x2))) (fSub F x2 x3)) y2
            rw [hlam_eq, hy3]
            have hne1 : fSub F x2 x1 ≠ F.zero := fun h0 => hne ((f_sub_eq_zero_iff F x2 x1).mp h0).symm
            have hsec : F.mul (F.mul (fSub F y2 y1) (F.inv (fSub F x2 x1))) (fSub F x2 x1) =
                fSub F y2 y1 := by
              rw [F.mul_assoc, f_inv_mul_cancel F _ hne1, f_mul_one]
            have hdiff : fSub F x2 x3 = F.add (fSub F x2 x1) (fSub F x1 x3) := by
              unfold fSub
              have h1 : F.add (F.add x2 (F.neg x1)) (F.add x1 (F.neg x3)) =
                  F.add (F.add (F.neg x1) x1) (F.add x2 (F.neg x3)) := by ac_rfl
              rw [h1, F.add_left_neg, F.zero_add]
            rw [hdiff, F.left_distrib, hsec]
            unfold fSub
            have h1 : F.add (F.add (F.add y2 (F.neg y1))
                (F.mul (F.mul (fSub F y2 y1) (F.inv (fSub F x2 x1))) (F.add x1 (F.neg x3)))) (F.neg y2) =
                F.add (F.add y2 (F.neg y2))
                  (F.add (F.mul (F.mul (fSub F y2 y1) (F.inv (fSub F x2 x1))) (F.add x1 (F.neg x3))) (F.neg y1)) := by
              ac_rfl
            unfold fSub at h1
            rw [h1, f_add_right_neg, F.zero_add]
        · right
          subst heq; subst hyq
          exact ⟨rfl, rfl, hy0, hx3, hy3⟩

private theorem isSum_collinear_swap {F : DVField} (C : I2nStarCurve F)
    (x1 y1 x2 y2 x3 y3 : F.K)
    (hc1 : F.mul y1 y1 = weierRHS C x1)
    (hc2 : F.mul y2 y2 = weierRHS C x2)
    (hc3 : F.mul y3 y3 = weierRHS C x3)
    (hsum : IsSum C (Point.affine x1 y1 hc1) (Point.affine x2 y2 hc2) (Point.affine x3 y3 hc3))
    (hne13 : x1 ≠ x3) :
    IsSum C (Point.affine x1 y1 hc1) (negPt C (Point.affine x3 y3 hc3))
      (negPt C (Point.affine x2 y2 hc2)) := by
  have : Std.Associative F.add := ⟨F.add_assoc⟩
  have : Std.Commutative F.add := ⟨F.add_comm⟩
  have hne31 : fSub F x3 x1 ≠ F.zero := fun h0 => hne13 ((f_sub_eq_zero_iff F x3 x1).mp h0).symm
  have hlam_recover : ∀ lam : F.K,
      y3 = fSub F (F.mul lam (fSub F x1 x3)) y1 →
      F.mul (fSub F (F.neg y3) y1) (F.inv (fSub F x3 x1)) = lam := by
    intro lam hy3
    have hnum : fSub F (F.neg y3) y1 = F.mul lam (fSub F x3 x1) := by
      rw [hy3, ← f_neg_sub F x1 x3, f_mul_neg]
      unfold fSub; rw [f_neg_add, f_neg_neg]
      have h1 : F.add (F.add (F.neg (F.mul lam (F.add x1 (F.neg x3)))) y1) (F.neg y1) =
          F.add (F.neg (F.mul lam (F.add x1 (F.neg x3)))) (F.add y1 (F.neg y1)) := by ac_rfl
      rw [h1, f_add_right_neg, f_add_zero]
    rw [hnum, F.mul_assoc, F.mul_inv_cancel _ hne31, f_mul_one]
  have hx_recover : ∀ (lam u : F.K),
      x3 = fSub F (fSub F (fSub F (F.mul lam lam) (coeffA2 C)) x1) u →
      u = fSub F (fSub F (fSub F (F.mul lam lam) (coeffA2 C)) x1) x3 := by
    intro lam u hx3
    rw [hx3]
    unfold fSub; simp only [f_neg_add, f_neg_neg]
    have h1 : F.add (F.add (F.add (F.mul lam lam) (F.neg (coeffA2 C))) (F.neg x1))
        (F.add (F.add (F.add (F.neg (F.mul lam lam)) (coeffA2 C)) x1) u) =
        F.add (F.add (F.add (F.mul lam lam) (F.neg (F.mul lam lam)))
          (F.add (F.neg (coeffA2 C)) (coeffA2 C)))
          (F.add (F.add (F.neg x1) x1) u) := by ac_rfl
    rw [h1, f_add_right_neg, F.add_left_neg, F.add_left_neg, F.zero_add, F.zero_add, F.zero_add]
  dsimp only [negPt, IsSum]
  left
  refine ⟨hne13, ?_, ?_⟩
  · rcases hsum with ⟨_, hx3, hy3⟩ | ⟨heq, hyq, _, hx3, hy3⟩
    · have hl := hlam_recover _ hy3
      change x2 = fSub F (fSub F (fSub F (F.mul (F.mul (fSub F (F.neg y3) y1) (F.inv (fSub F x3 x1)))
        (F.mul (fSub F (F.neg y3) y1) (F.inv (fSub F x3 x1)))) (coeffA2 C)) x1) x3
      rw [hl]
      exact hx_recover _ x2 hx3
    · subst heq; subst hyq
      have hl := hlam_recover _ hy3
      change x1 = fSub F (fSub F (fSub F (F.mul (F.mul (fSub F (F.neg y3) y1) (F.inv (fSub F x3 x1)))
        (F.mul (fSub F (F.neg y3) y1) (F.inv (fSub F x3 x1)))) (coeffA2 C)) x1) x3
      rw [hl]
      exact hx_recover _ x1 hx3
  · rcases hsum with ⟨hne12, _, hy3⟩ | ⟨heq, hyq, _, _, _⟩
    · have hl := hlam_recover _ hy3
      change F.neg y2 = fSub F (F.mul (F.mul (fSub F (F.neg y3) y1) (F.inv (fSub F x3 x1))) (fSub F x1 x2)) y1
      rw [hl]
      have hne21 : fSub F x2 x1 ≠ F.zero := fun h0 => hne12 ((f_sub_eq_zero_iff F x2 x1).mp h0).symm
      have hsec : F.mul (F.mul (fSub F y2 y1) (F.inv (fSub F x2 x1))) (fSub F x1 x2) = fSub F y1 y2 := by
        rw [← f_neg_sub F x2 x1, f_mul_neg, F.mul_assoc, f_inv_mul_cancel F _ hne21, f_mul_one, f_neg_sub]
      rw [hsec]
      unfold fSub
      have h1 : F.add (F.add y1 (F.neg y2)) (F.neg y1) = F.add (F.add y1 (F.neg y1)) (F.neg y2) := by ac_rfl
      rw [h1, f_add_right_neg, F.zero_add]
    · subst heq; subst hyq
      rw [f_sub_self, f_mul_zero, f_zero_sub]

private theorem vieta_identities {F : DVField} (C : I2nStarCurve F)
    (x1 y1 x2 y2 x3 : F.K)
    (hc1 : F.mul y1 y1 = weierRHS C x1)
    (hc2 : F.mul y2 y2 = weierRHS C x2)
    (hne : x1 ≠ x2) :
    let lam := F.mul (fSub F y2 y1) (F.inv (fSub F x2 x1))
    let nu := fSub F y1 (F.mul lam x1)
    let two := F.add F.one F.one
    x3 = fSub F (fSub F (fSub F (F.mul lam lam) (coeffA2 C)) x1) x2 →
    F.add (F.add (F.mul x1 x2) (F.mul x1 x3)) (F.mul x2 x3) =
      fSub F (coeffA4 C) (F.mul (F.mul two lam) nu) ∧
    F.mul (F.mul x1 x2) x3 = fSub F (F.mul nu nu) (coeffA6 C) := by
  have : Std.Associative F.add := ⟨F.add_assoc⟩
  have : Std.Commutative F.add := ⟨F.add_comm⟩
  have : Std.Associative F.mul := ⟨F.mul_assoc⟩
  have : Std.Commutative F.mul := ⟨F.mul_comm⟩
  intro lam nu two hx3
  have hne21 : fSub F x2 x1 ≠ F.zero := fun h0 => hne ((f_sub_eq_zero_iff F x2 x1).mp h0).symm
  have hline1 : F.add (F.mul lam x1) nu = y1 := by
    show F.add (F.mul lam x1) (fSub F y1 (F.mul lam x1)) = y1
    rw [F.add_comm, f_sub_add_cancel]
  have hline2 : F.add (F.mul lam x2) nu = y2 := by
    have hsec : F.mul lam (fSub F x2 x1) = fSub F y2 y1 := by
      show F.mul (F.mul (fSub F y2 y1) (F.inv (fSub F x2 x1))) (fSub F x2 x1) = fSub F y2 y1
      rw [F.mul_assoc, f_inv_mul_cancel F _ hne21, f_mul_one]
    have hx2_eq : x2 = F.add (fSub F x2 x1) x1 := (f_sub_add_cancel F x2 x1).symm
    rw [hx2_eq, F.left_distrib, hsec, F.add_assoc, hline1, f_sub_add_cancel]
  let A := fSub F (fSub F (coeffA4 C) (F.mul (F.mul two lam) nu))
    (F.add (F.add (F.mul x1 x2) (F.mul x1 x3)) (F.mul x2 x3))
  let B := F.add (fSub F (coeffA6 C) (F.mul nu nu)) (F.mul (F.mul x1 x2) x3)
  have hsum_roots : F.add (F.add x1 x2) x3 = fSub F (F.mul lam lam) (coeffA2 C) := by
    rw [hx3]
    unfold fSub
    have h1 : F.add (F.add x1 x2)
        (F.add (F.add (F.add (F.mul lam lam) (F.neg (coeffA2 C))) (F.neg x1)) (F.neg x2)) =
        F.add (F.add (F.add x1 (F.neg x1)) (F.add x2 (F.neg x2)))
          (F.add (F.mul lam lam) (F.neg (coeffA2 C))) := by ac_rfl
    rw [h1, f_add_right_neg, f_add_right_neg, F.zero_add, F.zero_add]
  have hpoly : ∀ t : F.K,
      fSub F (fSub F (weierRHS C t) (F.mul (F.add (F.mul lam t) nu) (F.add (F.mul lam t) nu)))
        (F.mul (F.mul (fSub F t x1) (fSub F t x2)) (fSub F t x3)) =
      F.add (F.mul A t) B := by
    intro t
    have hsq_lin : F.mul (F.add (F.mul lam t) nu) (F.add (F.mul lam t) nu) =
        F.add (F.add (F.mul (F.mul lam lam) (F.mul t t)) (F.mul (F.mul (F.mul two lam) nu) t))
          (F.mul nu nu) := by
      rw [F.left_distrib, f_right_distrib, f_right_distrib]
      have h1 : F.mul (F.mul lam t) (F.mul lam t) = F.mul (F.mul lam lam) (F.mul t t) := by ac_rfl
      have h2 : F.add (F.mul (F.mul lam t) nu) (F.mul nu (F.mul lam t)) =
          F.mul (F.mul (F.mul two lam) nu) t := by
        have h2a : F.mul (F.mul two lam) nu = F.add (F.mul lam nu) (F.mul lam nu) := by
          show F.mul (F.mul (F.add F.one F.one) lam) nu = _
          rw [f_right_distrib, F.one_mul, f_right_distrib]
        rw [h2a, f_right_distrib]
        have h3 : F.mul (F.mul lam t) nu = F.mul (F.mul lam nu) t := by ac_rfl
        have h4 : F.mul nu (F.mul lam t) = F.mul (F.mul lam nu) t := by ac_rfl
        rw [h3, h4]
      have hre :
          F.add (F.add (F.mul (F.mul lam lam) (F.mul t t)) (F.mul nu (F.mul lam t)))
            (F.add (F.mul (F.mul lam t) nu) (F.mul nu nu)) =
          F.add (F.add (F.mul (F.mul lam lam) (F.mul t t))
            (F.add (F.mul (F.mul lam t) nu) (F.mul nu (F.mul lam t)))) (F.mul nu nu) := by ac_rfl
      rw [h1, hre, h2]
    have hcub : F.mul (F.mul (fSub F t x1) (fSub F t x2)) (fSub F t x3) =
        fSub F (F.add (fSub F (F.mul (F.mul t t) t)
          (F.mul (F.add (F.add x1 x2) x3) (F.mul t t)))
          (F.mul (F.add (F.add (F.mul x1 x2) (F.mul x1 x3)) (F.mul x2 x3)) t))
          (F.mul (F.mul x1 x2) x3) := by
      simp only [f_sub_mul, f_mul_sub]
      have h_t1 : F.mul (F.mul t x2) t = F.mul x2 (F.mul t t) := by ac_rfl
      have h_t2 : F.mul (F.mul x1 t) t = F.mul x1 (F.mul t t) := by ac_rfl
      have h_t3 : F.mul (F.mul t t) x3 = F.mul x3 (F.mul t t) := by ac_rfl
      have h_t4 : F.mul (F.mul t x2) x3 = F.mul (F.mul x2 x3) t := by ac_rfl
      have h_t5 : F.mul (F.mul x1 t) x3 = F.mul (F.mul x1 x3) t := by ac_rfl
      rw [h_t1, h_t2, h_t3, h_t4, h_t5, f_right_distrib, f_right_distrib, f_right_distrib, f_right_distrib]
      unfold fSub; simp only [f_neg_add, f_neg_neg]
      ac_rfl
    rw [hcub, hsum_roots, hsq_lin]
    unfold weierRHS
    dsimp only [A, B]
    rw [f_sub_mul F (F.mul lam lam) (coeffA2 C) (F.mul t t),
        f_sub_mul F (fSub F (coeffA4 C) (F.mul (F.mul two lam) nu)) _ t,
        f_sub_mul F (coeffA4 C) (F.mul (F.mul two lam) nu) t]
    unfold fSub; simp only [f_neg_add, f_neg_neg]
    have hgroup :
        F.add
          (F.add (F.add (F.add (F.add (F.mul (F.mul t t) t) (F.mul (coeffA2 C) (F.mul t t))) (F.mul (coeffA4 C) t)) (coeffA6 C))
            (F.add (F.add (F.neg (F.mul (F.mul lam lam) (F.mul t t))) (F.neg (F.mul (F.mul (F.mul two lam) nu) t))) (F.neg (F.mul nu nu))))
          (F.add (F.add (F.add (F.neg (F.mul (F.mul t t) t)) (F.add (F.mul (F.mul lam lam) (F.mul t t)) (F.neg (F.mul (coeffA2 C) (F.mul t t)))))
            (F.neg (F.mul (F.add (F.add (F.mul x1 x2) (F.mul x1 x3)) (F.mul x2 x3)) t))) (F.mul (F.mul x1 x2) x3)) =
        F.add
          (F.add (F.add (F.mul (F.mul t t) t) (F.neg (F.mul (F.mul t t) t)))
            (F.add (F.add (F.mul (coeffA2 C) (F.mul t t)) (F.neg (F.mul (coeffA2 C) (F.mul t t))))
              (F.add (F.neg (F.mul (F.mul lam lam) (F.mul t t))) (F.mul (F.mul lam lam) (F.mul t t)))))
          (F.add (F.add (F.add (F.mul (coeffA4 C) t) (F.neg (F.mul (F.mul (F.mul two lam) nu) t)))
            (F.neg (F.mul (F.add (F.add (F.mul x1 x2) (F.mul x1 x3)) (F.mul x2 x3)) t)))
            (F.add (F.add (coeffA6 C) (F.neg (F.mul nu nu))) (F.mul (F.mul x1 x2) x3))) := by ac_rfl
    rw [hgroup, f_add_right_neg, f_add_right_neg, F.add_left_neg, F.zero_add, F.zero_add, F.zero_add]
  have heval1 : F.add (F.mul A x1) B = F.zero := by
    rw [← hpoly x1, hline1, ← hc1, f_sub_self, f_sub_self, f_zero_mul, f_zero_mul, f_sub_self]
  have heval2 : F.add (F.mul A x2) B = F.zero := by
    rw [← hpoly x2, hline2, ← hc2, f_sub_self, f_sub_self, f_mul_zero, f_zero_mul, f_sub_self]
  have hAdiff : F.mul A (fSub F x2 x1) = F.zero := by
    rw [f_mul_sub]
    have h1 : fSub F (F.add (F.mul A x2) B) (F.add (F.mul A x1) B) =
        fSub F (F.mul A x2) (F.mul A x1) := by
      unfold fSub; rw [f_neg_add]
      have h2 : F.add (F.add (F.mul A x2) B) (F.add (F.neg (F.mul A x1)) (F.neg B)) =
          F.add (F.add B (F.neg B)) (F.add (F.mul A x2) (F.neg (F.mul A x1))) := by ac_rfl
      rw [h2, f_add_right_neg, F.zero_add]
    rw [← h1, heval1, heval2, f_sub_self]
  have hA0 : A = F.zero := by
    rw [F.mul_comm] at hAdiff
    exact f_eq_zero_of_mul_eq_zero_left F (fSub F x2 x1) A hne21 hAdiff
  have hB0 : B = F.zero := by
    rw [hA0, f_zero_mul, F.zero_add] at heval1
    exact heval1
  constructor
  · exact ((f_sub_eq_zero_iff F _ _).mp hA0).symm
  · have hB' : fSub F (F.mul (F.mul x1 x2) x3) (fSub F (F.mul nu nu) (coeffA6 C)) = F.zero := by
      unfold fSub; rw [f_neg_add, f_neg_neg]
      have h1 : F.add (F.mul (F.mul x1 x2) x3) (F.add (F.neg (F.mul nu nu)) (coeffA6 C)) =
          F.add (F.add (coeffA6 C) (F.neg (F.mul nu nu))) (F.mul (F.mul x1 x2) x3) := by ac_rfl
      rw [h1]; exact hB0
    exact (f_sub_eq_zero_iff F _ _).mp hB'

/-! ## Section 4: The Six Component-Addition Lemmas -/

private theorem e0_val_parity {F : DVField} (C : I2nStarCurve F) (x y : F.K)
    (hcurve : F.mul y y = weierRHS C x) (hx0 : ¬ vGe F 1 x) :
    ∃ m : Int, m ≤ 0 ∧ F.val x = some (2 * m) ∧ F.val y = some (3 * m) := by
  rcases val_le_zero_of_not_vGe1 F x hx0 with ⟨k, hx, hk⟩
  have hn := C.n_pos
  have hx2 : F.val (F.mul x x) = some (k + k) := F.val_mul x x k k hx hx
  have hx3 : F.val (F.mul (F.mul x x) x) = some (k + k + k) :=
    F.val_mul (F.mul x x) x (k + k) k hx2 hx
  have ha2x2 : vGe F (k + k + k + 1) (F.mul (coeffA2 C) (F.mul x x)) :=
    vGe_mono F _ (1 + (k + k)) _ (by omega)
      (vGe_mul F 1 (k + k) _ _ (vGe_of_val F 1 1 _ (val_coeffA2 C) (by omega))
        (vGe_of_val F (k + k) (k + k) _ hx2 (by omega)))
  have ht1 : F.val (F.add (F.mul (F.mul x x) x) (F.mul (coeffA2 C) (F.mul x x))) =
      some (k + k + k) := val_add_of_lt F (k + k + k) _ _ hx3 ha2x2
  have ha4x : vGe F (k + k + k + 1) (F.mul (coeffA4 C) x) :=
    vGe_mono F _ (((C.n : Int) + 2) + k) _ (by omega)
      (vGe_mul F _ k _ x (vGe_coeffA4 C) (vGe_of_val F k k x hx (by omega)))
  have ht2 : F.val (F.add (F.add (F.mul (F.mul x x) x) (F.mul (coeffA2 C) (F.mul x x)))
      (F.mul (coeffA4 C) x)) = some (k + k + k) := val_add_of_lt F (k + k + k) _ _ ht1 ha4x
  have ha6 : vGe F (k + k + k + 1) (coeffA6 C) :=
    vGe_mono F _ (2 * (C.n : Int) + 3) _ (by omega) (vGe_coeffA6 C)
  have hrhs : F.val (weierRHS C x) = some (k + k + k) := val_add_of_lt F (k + k + k) _ _ ht2 ha6
  rw [← hcurve] at hrhs
  have hy_ne : y ≠ F.zero := by
    intro h0; rw [h0, f_zero_mul, F.val_zero] at hrhs; cases hrhs
  rcases F.val_ne_zero y hy_ne with ⟨ky, hky⟩
  have hysq := F.val_mul y y ky ky hky hky
  rw [hysq] at hrhs
  have h2ky : ky + ky = k + k + k := Option.some.inj hrhs
  let m : Int := ky - k
  have hm0 : m ≤ 0 := by omega
  have hkm : k = 2 * m := by omega
  have hkym : ky = 3 * m := by omega
  rw [hkm] at hx
  rw [hkym] at hky
  exact ⟨m, hm0, hx, hky⟩

private theorem sum_E0_near {F : DVField} (C : I2nStarCurve F) (P1 P2 P3 : Point C)
    (hsum : IsSum C P1 P2 P3)
    (h1 : InComp C P1 (false, false)) (h2 : InComp C P2 (false, true)) :
    InComp C P3 (false, true) := by
  have : Std.Associative F.add := ⟨F.add_assoc⟩
  have : Std.Commutative F.add := ⟨F.add_comm⟩
  cases P1 with
  | O => rw [hsum]; exact h2
  | affine x1 y1 hc1 =>
    cases P2 with
    | O => cases h2
    | affine x2 y2 hc2 =>
      rcases e0_val_parity C x1 y1 hc1 h1 with ⟨m, hm0, hx1, hy1⟩
      have hy2 : vGe F 2 y2 := (near_comp_char F C x2 y2 hc2 h2).2
      have hne12 : x1 ≠ x2 := by
        intro heq
        have h12 : F.val x1 = some 1 := by rw [heq]; exact h2
        rw [h12] at hx1
        have : (1 : Int) = 2 * m := Option.some.inj hx1
        omega
      cases P3 with
      | O => exact absurd hsum.1 hne12
      | affine x3 y3 hc3 =>
        rcases hsum with ⟨_, hx3, _⟩ | ⟨heq, _⟩
        · have hdx : F.val (fSub F x2 x1) = some (2 * m) :=
            val_sub_of_gt F (2 * m) x2 x1 (vGe_of_val F _ 1 x2 h2 (by omega)) hx1
          have hdy : F.val (fSub F y2 y1) = some (3 * m) :=
            val_sub_of_gt F (3 * m) y2 y1 (vGe_mono F _ 2 y2 (by omega) hy2) hy1
          let lam := F.mul (fSub F y2 y1) (F.inv (fSub F x2 x1))
          have hlam : F.val lam = some m := by
            have h := F.val_mul _ _ (3 * m) (-(2 * m)) hdy (f_val_inv F _ _ hdx)
            have he : 3 * m + -(2 * m) = m := by omega
            rw [he] at h; exact h
          let nu := fSub F y1 (F.mul lam x1)
          have hvieta := (vieta_identities C x1 y1 x2 y2 x3 hc1 hc2 hne12 hx3).2
          have hnu_eq : nu = fSub F y2 (F.mul lam x2) := by
            have hne21 : fSub F x2 x1 ≠ F.zero := f_ne_zero_of_val F _ _ hdx
            have hsec : F.mul lam (fSub F x2 x1) = fSub F y2 y1 := by
              show F.mul (F.mul (fSub F y2 y1) (F.inv (fSub F x2 x1))) (fSub F x2 x1) = fSub F y2 y1
              rw [F.mul_assoc, f_inv_mul_cancel F _ hne21, f_mul_one]
            rw [f_mul_sub] at hsec
            unfold fSub at hsec ⊢
            have hadd := congrArg (fun z => F.add z (F.add y1 (F.neg (F.mul lam x2)))) hsec
            have hl : F.add (F.add (F.mul lam x2) (F.neg (F.mul lam x1)))
                (F.add y1 (F.neg (F.mul lam x2))) = F.add y1 (F.neg (F.mul lam x1)) := by
              have h1' : F.add (F.add (F.mul lam x2) (F.neg (F.mul lam x1)))
                  (F.add y1 (F.neg (F.mul lam x2))) =
                  F.add (F.add (F.mul lam x2) (F.neg (F.mul lam x2)))
                    (F.add y1 (F.neg (F.mul lam x1))) := by ac_rfl
              rw [h1', f_add_right_neg, F.zero_add]
            have hr : F.add (F.add y2 (F.neg y1)) (F.add y1 (F.neg (F.mul lam x2))) =
                F.add y2 (F.neg (F.mul lam x2)) := by
              have h1' : F.add (F.add y2 (F.neg y1)) (F.add y1 (F.neg (F.mul lam x2))) =
                  F.add (F.add (F.neg y1) y1) (F.add y2 (F.neg (F.mul lam x2))) := by ac_rfl
              rw [h1', F.add_left_neg, F.zero_add]
            rw [hl, hr] at hadd
            exact hadd
          have hlamx2 : F.val (F.mul lam x2) = some (m + 1) := F.val_mul lam x2 m 1 hlam h2
          have hnu : F.val nu = some (m + 1) := by
            rw [hnu_eq]
            exact val_sub_of_gt F (m + 1) y2 (F.mul lam x2) (vGe_mono F _ 2 y2 (by omega) hy2) hlamx2
          have hnu2 : F.val (F.mul nu nu) = some (2 * m + 2) := by
            have h := F.val_mul nu nu (m + 1) (m + 1) hnu hnu
            have he : (m + 1) + (m + 1) = 2 * m + 2 := by omega
            rw [he] at h; exact h
          have hn := C.n_pos
          have hrhs_val : F.val (fSub F (F.mul nu nu) (coeffA6 C)) = some (2 * m + 2) :=
            val_sub_of_lt F (2 * m + 2) _ _ hnu2 (vGe_mono F _ (2 * (C.n : Int) + 3) _ (by omega) (vGe_coeffA6 C))
          rw [← hvieta] at hrhs_val
          have hx1x2 : F.val (F.mul x1 x2) = some (2 * m + 1) := F.val_mul x1 x2 (2 * m) 1 hx1 h2
          have hx3_ne : x3 ≠ F.zero := by
            intro h0; rw [h0, f_mul_zero, F.val_zero] at hrhs_val; cases hrhs_val
          rcases F.val_ne_zero x3 hx3_ne with ⟨k3, hk3⟩
          have hprod := F.val_mul (F.mul x1 x2) x3 (2 * m + 1) k3 hx1x2 hk3
          rw [hprod] at hrhs_val
          have heq : 2 * m + 1 + k3 = 2 * m + 2 := Option.some.inj hrhs_val
          have hk3_1 : k3 = 1 := by omega
          show F.val x3 = some 1
          rw [hk3, hk3_1]
        · exact absurd heq hne12

private theorem sum_E0_far_aux {F : DVField} (C : I2nStarCurve F) (P1 P2 P3 : Point C) (r : F.K)
    (hr : vGe F 0 r) (hsum : IsSum C P1 P2 P3)
    (h1 : InComp C P1 (false, false)) (h2 : InFar C P2 r) :
    InFar C P3 r := by
  have : Std.Associative F.add := ⟨F.add_assoc⟩
  have : Std.Commutative F.add := ⟨F.add_comm⟩
  have : Std.Associative F.mul := ⟨F.mul_assoc⟩
  have : Std.Commutative F.mul := ⟨F.mul_comm⟩
  cases P1 with
  | O => rw [hsum]; exact h2
  | affine x1 y1 hc1 =>
    cases P2 with
    | O => cases h2
    | affine x2 y2 hc2 =>
      have hn := C.n_pos
      rcases e0_val_parity C x1 y1 hc1 h1 with ⟨m, hm0, hx1, hy1⟩
      have hx2 : vGe F ((C.n : Int) + 1) x2 := far_x_vGe C x2 r hr h2
      have hy2 : vGe F ((C.n : Int) + 2) y2 := (far_comp_char F C x2 y2 hc2 hx2).1
      have hne12 : x1 ≠ x2 := by
        intro heq
        have hx2' : F.val x2 = some (2 * m) := by rw [← heq]; exact hx1
        have := hx2 (2 * m) hx2'
        omega
      cases P3 with
      | O => exact absurd hsum.1 hne12
      | affine x3 y3 hc3 =>
        rcases hsum with ⟨_, hx3, _⟩ | ⟨heq, _⟩
        · have hdx : F.val (fSub F x2 x1) = some (2 * m) :=
            val_sub_of_gt F (2 * m) x2 x1 (vGe_mono F _ ((C.n : Int) + 1) x2 (by omega) hx2) hx1
          have hdy : F.val (fSub F y2 y1) = some (3 * m) :=
            val_sub_of_gt F (3 * m) y2 y1 (vGe_mono F _ ((C.n : Int) + 2) y2 (by omega) hy2) hy1
          let lam := F.mul (fSub F y2 y1) (F.inv (fSub F x2 x1))
          have hlam : F.val lam = some m := by
            have h := F.val_mul _ _ (3 * m) (-(2 * m)) hdy (f_val_inv F _ _ hdx)
            have he : 3 * m + -(2 * m) = m := by omega
            rw [he] at h; exact h
          let nu := fSub F y1 (F.mul lam x1)
          have hvieta := (vieta_identities C x1 y1 x2 y2 x3 hc1 hc2 hne12 hx3).1
          have hnu_eq : nu = fSub F y2 (F.mul lam x2) := by
            have hne21 : fSub F x2 x1 ≠ F.zero := f_ne_zero_of_val F _ _ hdx
            have hsec : F.mul lam (fSub F x2 x1) = fSub F y2 y1 := by
              show F.mul (F.mul (fSub F y2 y1) (F.inv (fSub F x2 x1))) (fSub F x2 x1) = fSub F y2 y1
              rw [F.mul_assoc, f_inv_mul_cancel F _ hne21, f_mul_one]
            rw [f_mul_sub] at hsec
            unfold fSub at hsec ⊢
            have hadd := congrArg (fun z => F.add z (F.add y1 (F.neg (F.mul lam x2)))) hsec
            have hl : F.add (F.add (F.mul lam x2) (F.neg (F.mul lam x1)))
                (F.add y1 (F.neg (F.mul lam x2))) = F.add y1 (F.neg (F.mul lam x1)) := by
              have h1' : F.add (F.add (F.mul lam x2) (F.neg (F.mul lam x1)))
                  (F.add y1 (F.neg (F.mul lam x2))) =
                  F.add (F.add (F.mul lam x2) (F.neg (F.mul lam x2)))
                    (F.add y1 (F.neg (F.mul lam x1))) := by ac_rfl
              rw [h1', f_add_right_neg, F.zero_add]
            have hr' : F.add (F.add y2 (F.neg y1)) (F.add y1 (F.neg (F.mul lam x2))) =
                F.add y2 (F.neg (F.mul lam x2)) := by
              have h1' : F.add (F.add y2 (F.neg y1)) (F.add y1 (F.neg (F.mul lam x2))) =
                  F.add (F.add (F.neg y1) y1) (F.add y2 (F.neg (F.mul lam x2))) := by ac_rfl
              rw [h1', F.add_left_neg, F.zero_add]
            rw [hl, hr'] at hadd
            exact hadd
          have hdx_ne : fSub F x2 x1 ≠ F.zero := f_ne_zero_of_val F _ _ hdx
          have hlam2_diff : F.mul (fSub F (F.mul lam lam) x1) (F.mul (fSub F x2 x1) (fSub F x2 x1)) =
              fSub F (F.mul (fSub F y2 y1) (fSub F y2 y1))
                (F.mul x1 (F.mul (fSub F x2 x1) (fSub F x2 x1))) := by
            rw [f_sub_mul]
            congr 1
            have h1' : F.mul lam (fSub F x2 x1) = fSub F y2 y1 := by
              show F.mul (F.mul (fSub F y2 y1) (F.inv (fSub F x2 x1))) (fSub F x2 x1) = fSub F y2 y1
              rw [F.mul_assoc, f_inv_mul_cancel F _ hdx_ne, f_mul_one]
            have h2' : F.mul (F.mul lam lam) (F.mul (fSub F x2 x1) (fSub F x2 x1)) =
                F.mul (F.mul lam (fSub F x2 x1)) (F.mul lam (fSub F x2 x1)) := by ac_rfl
            rw [h2', h1']
          let two := F.add F.one F.one
          have hnum_exp :
              fSub F (F.mul (fSub F y2 y1) (fSub F y2 y1))
                (F.mul x1 (F.mul (fSub F x2 x1) (fSub F x2 x1))) =
              F.add (F.add (F.add (F.mul (coeffA2 C) (F.mul x1 x1)) (F.mul (coeffA4 C) x1)) (coeffA6 C))
                (F.add (fSub F (F.mul y2 y2) (F.mul two (F.mul y1 y2)))
                  (fSub F (F.mul two (F.mul (F.mul x1 x1) x2)) (F.mul x1 (F.mul x2 x2)))) := by
            have hy_sq : F.mul (fSub F y2 y1) (fSub F y2 y1) =
                F.add (fSub F (F.mul y2 y2) (F.mul two (F.mul y1 y2))) (F.mul y1 y1) := by
              rw [f_sub_mul, f_mul_sub, f_mul_sub]
              have h2y : F.mul two (F.mul y1 y2) = F.add (F.mul y2 y1) (F.mul y1 y2) := by
                show F.mul (F.add F.one F.one) (F.mul y1 y2) = _
                rw [f_right_distrib, F.one_mul, F.mul_comm y2 y1]
              rw [h2y]; unfold fSub; simp only [f_neg_add, f_neg_neg]; ac_rfl
            have hx_sq : F.mul x1 (F.mul (fSub F x2 x1) (fSub F x2 x1)) =
                F.add (fSub F (F.mul x1 (F.mul x2 x2)) (F.mul two (F.mul (F.mul x1 x1) x2)))
                  (F.mul (F.mul x1 x1) x1) := by
              rw [f_sub_mul F x2 x1 _, f_mul_sub F x1 _ _, f_mul_sub F x2 x2 x1,
                  f_mul_sub F x1 (F.mul x2 x2) _, f_mul_sub F x1 x2 x1, f_mul_sub F x1 (F.mul x1 x2) _]
              have h2x : F.mul two (F.mul (F.mul x1 x1) x2) =
                  F.add (F.mul x1 (F.mul x2 x1)) (F.mul x1 (F.mul x1 x2)) := by
                show F.mul (F.add F.one F.one) _ = _
                rw [f_right_distrib, F.one_mul]
                have ha : F.mul (F.mul x1 x1) x2 = F.mul x1 (F.mul x2 x1) := by ac_rfl
                have hb : F.mul (F.mul x1 x1) x2 = F.mul x1 (F.mul x1 x2) := by ac_rfl
                rw [ha]; congr 1; rw [← ha, hb]
              have hx3_eq : F.mul x1 (F.mul x1 x1) = F.mul (F.mul x1 x1) x1 := by ac_rfl
              rw [h2x, hx3_eq]; unfold fSub; simp only [f_neg_add, f_neg_neg]; ac_rfl
            rw [hy_sq, hx_sq, hc1]
            unfold weierRHS fSub; simp only [f_neg_add, f_neg_neg]
            have hcan :
                F.add (F.add (F.add (F.mul y2 y2) (F.neg (F.mul two (F.mul y1 y2))))
                  (F.add (F.add (F.add (F.mul (F.mul x1 x1) x1) (F.mul (coeffA2 C) (F.mul x1 x1))) (F.mul (coeffA4 C) x1)) (coeffA6 C)))
                  (F.add (F.add (F.neg (F.mul x1 (F.mul x2 x2))) (F.mul two (F.mul (F.mul x1 x1) x2))) (F.neg (F.mul (F.mul x1 x1) x1))) =
                F.add (F.add (F.mul (F.mul x1 x1) x1) (F.neg (F.mul (F.mul x1 x1) x1)))
                  (F.add (F.add (F.add (F.mul (coeffA2 C) (F.mul x1 x1)) (F.mul (coeffA4 C) x1)) (coeffA6 C))
                    (F.add (F.add (F.mul y2 y2) (F.neg (F.mul two (F.mul y1 y2))))
                      (F.add (F.mul two (F.mul (F.mul x1 x1) x2)) (F.neg (F.mul x1 (F.mul x2 x2)))))) := by ac_rfl
            rw [hcan, f_add_right_neg, F.zero_add]
          have htwo0 : vGe F 0 two := vGe_of_val F 0 0 two F.val_two (by omega)
          have hx1_ge : vGe F (2 * m) x1 := vGe_of_val F _ _ x1 hx1 (by omega)
          have hy1_ge : vGe F (3 * m) y1 := vGe_of_val F _ _ y1 hy1 (by omega)
          have hnum_ge : vGe F (6 * m + 1)
              (fSub F (F.mul (fSub F y2 y1) (fSub F y2 y1))
                (F.mul x1 (F.mul (fSub F x2 x1) (fSub F x2 x1)))) := by
            rw [hnum_exp]
            have t1 : vGe F (6 * m + 1) (F.mul (coeffA2 C) (F.mul x1 x1)) :=
              vGe_mono F _ (1 + (2 * m + 2 * m)) _ (by omega)
                (vGe_mul F 1 _ _ _ (vGe_of_val F 1 1 _ (val_coeffA2 C) (by omega)) (vGe_mul F _ _ x1 x1 hx1_ge hx1_ge))
            have t2 : vGe F (6 * m + 1) (F.mul (coeffA4 C) x1) :=
              vGe_mono F _ (((C.n : Int) + 2) + 2 * m) _ (by omega) (vGe_mul F _ _ _ x1 (vGe_coeffA4 C) hx1_ge)
            have t3 : vGe F (6 * m + 1) (coeffA6 C) :=
              vGe_mono F _ (2 * (C.n : Int) + 3) _ (by omega) (vGe_coeffA6 C)
            have t4 : vGe F (6 * m + 1) (F.mul y2 y2) :=
              vGe_mono F _ (((C.n : Int) + 2) + ((C.n : Int) + 2)) _ (by omega) (vGe_mul F _ _ y2 y2 hy2 hy2)
            have t5 : vGe F (6 * m + 1) (F.mul two (F.mul y1 y2)) :=
              vGe_mono F _ (0 + (3 * m + ((C.n : Int) + 2))) _ (by omega)
                (vGe_mul F 0 _ two _ htwo0 (vGe_mul F _ _ y1 y2 hy1_ge hy2))
            have t6 : vGe F (6 * m + 1) (F.mul two (F.mul (F.mul x1 x1) x2)) :=
              vGe_mono F _ (0 + ((2 * m + 2 * m) + ((C.n : Int) + 1))) _ (by omega)
                (vGe_mul F 0 _ two _ htwo0 (vGe_mul F _ _ _ x2 (vGe_mul F _ _ x1 x1 hx1_ge hx1_ge) hx2))
            have t7 : vGe F (6 * m + 1) (F.mul x1 (F.mul x2 x2)) :=
              vGe_mono F _ (2 * m + (((C.n : Int) + 1) + ((C.n : Int) + 1))) _ (by omega)
                (vGe_mul F _ _ x1 _ hx1_ge (vGe_mul F _ _ x2 x2 hx2 hx2))
            exact vGe_add F _ _ _ (vGe_add F _ _ _ (vGe_add F _ _ _ t1 t2) t3)
              (vGe_add F _ _ _ (vGe_sub F _ _ _ t4 t5) (vGe_sub F _ _ _ t6 t7))
          rw [← hlam2_diff] at hnum_ge
          have hdx2 : F.val (F.mul (fSub F x2 x1) (fSub F x2 x1)) = some (4 * m) := by
            have h := F.val_mul _ _ (2 * m) (2 * m) hdx hdx
            have he : 2 * m + 2 * m = 4 * m := by omega
            rw [he] at h; exact h
          have hlam2_x1 : vGe F (2 * m + 1) (fSub F (F.mul lam lam) x1) := by
            rw [F.mul_comm] at hnum_ge
            exact vGe_mono F (2 * m + 1) ((6 * m + 1) - 4 * m) _ (by omega)
              (vGe_of_mul_ge F (4 * m) (6 * m + 1) _ _ hdx2 hnum_ge)
          have hkey_id :
              F.mul (fSub F x3 x2) (F.add x1 x2) =
              F.add (fSub F (F.mul two (F.mul x2 (fSub F (F.mul lam lam) x1))) (F.mul x2 x2))
                (fSub F (coeffA4 C) (F.mul (F.mul two lam) y2)) := by
            have hv : F.add (F.add (F.mul x1 x2) (F.mul x1 x3)) (F.mul x2 x3) =
                fSub F (coeffA4 C) (F.mul (F.mul two lam) nu) := hvieta
            rw [hnu_eq, f_mul_sub F (F.mul two lam) y2 (F.mul lam x2)] at hv
            have hlhs : F.mul (fSub F x3 x2) (F.add x1 x2) =
                fSub F (fSub F (F.add (F.add (F.mul x1 x2) (F.mul x1 x3)) (F.mul x2 x3))
                  (F.mul two (F.mul x2 x1))) (F.mul x2 x2) := by
              rw [f_sub_mul, F.left_distrib, F.left_distrib]
              have h2x2x1 : F.mul two (F.mul x2 x1) = F.add (F.mul x1 x2) (F.mul x2 x1) := by
                show F.mul (F.add F.one F.one) _ = _
                rw [f_right_distrib, F.one_mul, F.mul_comm x1 x2]
              rw [h2x2x1, F.mul_comm x3 x1, F.mul_comm x3 x2]
              unfold fSub; simp only [f_neg_add]
              have hcan :
                  F.add (F.add (F.add (F.add (F.mul x1 x2) (F.mul x1 x3)) (F.mul x2 x3))
                    (F.add (F.neg (F.mul x1 x2)) (F.neg (F.mul x2 x1)))) (F.neg (F.mul x2 x2)) =
                  F.add (F.add (F.mul x1 x2) (F.neg (F.mul x1 x2)))
                    (F.add (F.add (F.mul x1 x3) (F.mul x2 x3))
                      (F.add (F.neg (F.mul x2 x1)) (F.neg (F.mul x2 x2)))) := by ac_rfl
              rw [hcan, f_add_right_neg, F.zero_add]
            rw [hlhs, hv, f_mul_sub F x2 (F.mul lam lam) x1, f_mul_sub F two (F.mul x2 (F.mul lam lam)) (F.mul x2 x1)]
            have h2l : F.mul (F.mul two lam) (F.mul lam x2) =
                F.mul two (F.mul x2 (F.mul lam lam)) := by ac_rfl
            rw [h2l]
            unfold fSub; simp only [f_neg_add, f_neg_neg]; ac_rfl
          have hrhs_ge : vGe F (2 * m + (C.n : Int) + 2) (F.mul (fSub F x3 x2) (F.add x1 x2)) := by
            rw [hkey_id]
            have s1 : vGe F (2 * m + (C.n : Int) + 2)
                (F.mul two (F.mul x2 (fSub F (F.mul lam lam) x1))) :=
              vGe_mono F _ (0 + (((C.n : Int) + 1) + (2 * m + 1))) _ (by omega)
                (vGe_mul F 0 _ two _ htwo0 (vGe_mul F _ _ x2 _ hx2 hlam2_x1))
            have s2 : vGe F (2 * m + (C.n : Int) + 2) (F.mul x2 x2) :=
              vGe_mono F _ (((C.n : Int) + 1) + ((C.n : Int) + 1)) _ (by omega) (vGe_mul F _ _ x2 x2 hx2 hx2)
            have s3 : vGe F (2 * m + (C.n : Int) + 2) (coeffA4 C) :=
              vGe_mono F _ ((C.n : Int) + 2) _ (by omega) (vGe_coeffA4 C)
            have s4 : vGe F (2 * m + (C.n : Int) + 2) (F.mul (F.mul two lam) y2) :=
              vGe_mono F _ ((0 + m) + ((C.n : Int) + 2)) _ (by omega)
                (vGe_mul F _ _ _ y2 (vGe_mul F 0 m two lam htwo0 (vGe_of_val F m m lam hlam (by omega))) hy2)
            exact vGe_add F _ _ _ (vGe_sub F _ _ _ s1 s2) (vGe_sub F _ _ _ s3 s4)
          have hx1x2 : F.val (F.add x1 x2) = some (2 * m) :=
            val_add_of_lt F (2 * m) x1 x2 hx1 (vGe_mono F _ ((C.n : Int) + 1) x2 (by omega) hx2)
          rw [F.mul_comm] at hrhs_ge
          have hx32 : vGe F ((C.n : Int) + 2) (fSub F x3 x2) :=
            vGe_mono F ((C.n : Int) + 2) ((2 * m + (C.n : Int) + 2) - 2 * m) _ (by omega)
              (vGe_of_mul_ge F (2 * m) _ _ _ hx1x2 hrhs_ge)
          have hfin : fSub F x3 (F.mul (fPow F F.pi (C.n + 1)) r) =
              F.add (fSub F x3 x2) (fSub F x2 (F.mul (fPow F F.pi (C.n + 1)) r)) := by
            unfold fSub
            have h1' : F.add (F.add x3 (F.neg x2)) (F.add x2 (F.neg (F.mul (fPow F F.pi (C.n + 1)) r))) =
                F.add (F.add (F.neg x2) x2) (F.add x3 (F.neg (F.mul (fPow F F.pi (C.n + 1)) r))) := by ac_rfl
            rw [h1', F.add_left_neg, F.zero_add]
          show vGe F ((C.n : Int) + 2) (fSub F x3 (F.mul (fPow F F.pi (C.n + 1)) r))
          rw [hfin]
          exact vGe_add F ((C.n : Int) + 2) _ _ hx32 h2
        · exact absurd heq hne12

private theorem sum_E0_E0 {F : DVField} (C : I2nStarCurve F) (P1 P2 P3 : Point C)
    (hsum : IsSum C P1 P2 P3)
    (h1 : InComp C P1 (false, false)) (h2 : InComp C P2 (false, false)) :
    InComp C P3 (false, false) := by
  cases P1 with
  | O => rw [hsum]; exact h2
  | affine x1 y1 hc1 =>
    cases P2 with
    | O => rw [hsum]; exact h1
    | affine x2 y2 hc2 =>
      cases P3 with
      | O => trivial
      | affine x3 y3 hc3 =>
        rcases (inComp_exists_unique F C (Point.affine x3 y3 hc3)).1 with ⟨c3, hc3_in⟩
        rcases c3 with ⟨a3, b3⟩
        cases a3
        · cases b3
          · exact hc3_in
          · exfalso
            have hne13 : x1 ≠ x3 := by
              intro heq
              apply h1
              rw [heq]
              exact vGe_of_val F 1 1 x3 hc3_in (by omega)
            have hswap := isSum_collinear_swap C x1 y1 x2 y2 x3 y3 hc1 hc2 hc3 hsum hne13
            have hneg2 := sum_E0_near C (Point.affine x1 y1 hc1)
              (negPt C (Point.affine x3 y3 hc3)) (negPt C (Point.affine x2 y2 hc2))
              hswap h1 (negPt_inComp C _ (false, true) hc3_in)
            exact h2 (vGe_of_val F 1 1 x2 hneg2 (by omega))
        · cases b3
          · exfalso
            have hx3_ge := far_x_vGe C x3 C.r1 C.r1_int hc3_in
            have hne13 : x1 ≠ x3 := by
              intro heq
              apply h1
              rw [heq]
              have hn := C.n_pos
              exact vGe_mono F 1 _ x3 (by omega) hx3_ge
            have hswap := isSum_collinear_swap C x1 y1 x2 y2 x3 y3 hc1 hc2 hc3 hsum hne13
            have hneg2 := sum_E0_far_aux C (Point.affine x1 y1 hc1)
              (negPt C (Point.affine x3 y3 hc3)) (negPt C (Point.affine x2 y2 hc2))
              C.r1 C.r1_int hswap h1 ((inComp_far1_iff C _).mp (negPt_inComp C _ (true, false) hc3_in))
            have hn := C.n_pos
            exact h2 (vGe_mono F 1 _ x2 (by omega) (far_x_vGe C x2 C.r1 C.r1_int hneg2))
          · exfalso
            have hx3_ge := far_x_vGe C x3 C.r2 C.r2_int hc3_in
            have hne13 : x1 ≠ x3 := by
              intro heq
              apply h1
              rw [heq]
              have hn := C.n_pos
              exact vGe_mono F 1 _ x3 (by omega) hx3_ge
            have hswap := isSum_collinear_swap C x1 y1 x2 y2 x3 y3 hc1 hc2 hc3 hsum hne13
            have hneg2 := sum_E0_far_aux C (Point.affine x1 y1 hc1)
              (negPt C (Point.affine x3 y3 hc3)) (negPt C (Point.affine x2 y2 hc2))
              C.r2 C.r2_int hswap h1 ((inComp_far2_iff C _).mp (negPt_inComp C _ (true, true) hc3_in))
            have hn := C.n_pos
            exact h2 (vGe_mono F 1 _ x2 (by omega) (far_x_vGe C x2 C.r2 C.r2_int hneg2))

private theorem secant_slope_identity {F : DVField} (C : I2nStarCurve F)
    (x1 y1 x2 y2 : F.K)
    (hc1 : F.mul y1 y1 = weierRHS C x1)
    (hc2 : F.mul y2 y2 = weierRHS C x2)
    (hne : x1 ≠ x2) :
    let lam := F.mul (fSub F y2 y1) (F.inv (fSub F x2 x1))
    F.mul lam (F.add y2 y1) =
      F.add (F.add (F.add (F.add (F.mul x2 x2) (F.mul x1 x2)) (F.mul x1 x1))
        (F.mul (coeffA2 C) (F.add x2 x1))) (coeffA4 C) := by
  have : Std.Associative F.add := ⟨F.add_assoc⟩
  have : Std.Commutative F.add := ⟨F.add_comm⟩
  have : Std.Associative F.mul := ⟨F.mul_assoc⟩
  have : Std.Commutative F.mul := ⟨F.mul_comm⟩
  intro lam
  have hne21 : fSub F x2 x1 ≠ F.zero := fun h0 => hne ((f_sub_eq_zero_iff F x2 x1).mp h0).symm
  have hdiff_y : F.mul (fSub F y2 y1) (F.add y2 y1) = fSub F (weierRHS C x2) (weierRHS C x1) := by
    rw [f_sub_mul, F.left_distrib, F.left_distrib, ← hc1, ← hc2]
    unfold fSub; rw [f_neg_add, F.mul_comm y1 y2]
    have h1 : F.add (F.add (F.mul y2 y2) (F.mul y2 y1)) (F.add (F.neg (F.mul y2 y1)) (F.neg (F.mul y1 y1))) =
        F.add (F.add (F.mul y2 y1) (F.neg (F.mul y2 y1))) (F.add (F.mul y2 y2) (F.neg (F.mul y1 y1))) := by ac_rfl
    rw [h1, f_add_right_neg, F.zero_add]
  have hdiff_rhs : fSub F (weierRHS C x2) (weierRHS C x1) =
      F.mul (fSub F x2 x1)
        (F.add (F.add (F.add (F.add (F.mul x2 x2) (F.mul x1 x2)) (F.mul x1 x1))
          (F.mul (coeffA2 C) (F.add x2 x1))) (coeffA4 C)) := by
    have hcub : fSub F (F.mul (F.mul x2 x2) x2) (F.mul (F.mul x1 x1) x1) =
        F.mul (fSub F x2 x1) (F.add (F.add (F.mul x2 x2) (F.mul x1 x2)) (F.mul x1 x1)) := by
      rw [f_sub_mul, F.left_distrib, F.left_distrib, F.left_distrib, F.left_distrib]
      have h1 : F.mul x2 (F.mul x2 x2) = F.mul (F.mul x2 x2) x2 := by ac_rfl
      have h2 : F.mul x1 (F.mul x1 x1) = F.mul (F.mul x1 x1) x1 := by ac_rfl
      have h3 : F.mul x2 (F.mul x1 x2) = F.mul x1 (F.mul x2 x2) := by ac_rfl
      have h4 : F.mul x2 (F.mul x1 x1) = F.mul x1 (F.mul x1 x2) := by ac_rfl
      rw [h1, h2, h3, h4]
      unfold fSub; simp only [f_neg_add]
      have hcan :
          F.add (F.add (F.add (F.mul (F.mul x2 x2) x2) (F.mul x1 (F.mul x2 x2))) (F.mul x1 (F.mul x1 x2)))
            (F.add (F.add (F.neg (F.mul x1 (F.mul x2 x2))) (F.neg (F.mul x1 (F.mul x1 x2)))) (F.neg (F.mul (F.mul x1 x1) x1))) =
          F.add (F.add (F.add (F.mul x1 (F.mul x2 x2)) (F.neg (F.mul x1 (F.mul x2 x2))))
            (F.add (F.mul x1 (F.mul x1 x2)) (F.neg (F.mul x1 (F.mul x1 x2)))))
            (F.add (F.mul (F.mul x2 x2) x2) (F.neg (F.mul (F.mul x1 x1) x1))) := by ac_rfl
      rw [hcan, f_add_right_neg, f_add_right_neg, F.zero_add, F.zero_add]
    have hsq : fSub F (F.mul (coeffA2 C) (F.mul x2 x2)) (F.mul (coeffA2 C) (F.mul x1 x1)) =
        F.mul (fSub F x2 x1) (F.mul (coeffA2 C) (F.add x2 x1)) := by
      rw [← f_mul_sub, ← F.mul_assoc, F.mul_comm (fSub F x2 x1) (coeffA2 C), F.mul_assoc]
      congr 1
      rw [f_sub_mul, F.left_distrib, F.left_distrib, F.mul_comm x1 x2]
      unfold fSub; rw [f_neg_add]
      have hcan :
          F.add (F.add (F.mul x2 x2) (F.mul x2 x1)) (F.add (F.neg (F.mul x2 x1)) (F.neg (F.mul x1 x1))) =
          F.add (F.add (F.mul x2 x1) (F.neg (F.mul x2 x1))) (F.add (F.mul x2 x2) (F.neg (F.mul x1 x1))) := by ac_rfl
      rw [hcan, f_add_right_neg, F.zero_add]
    have hlin : fSub F (F.mul (coeffA4 C) x2) (F.mul (coeffA4 C) x1) =
        F.mul (fSub F x2 x1) (coeffA4 C) := by
      rw [← f_mul_sub, F.mul_comm]
    rw [F.left_distrib, F.left_distrib, ← hcub, ← hsq, ← hlin]
    unfold weierRHS fSub; simp only [f_neg_add]
    have hcan :
        F.add (F.add (F.add (F.add (F.mul (F.mul x2 x2) x2) (F.mul (coeffA2 C) (F.mul x2 x2))) (F.mul (coeffA4 C) x2)) (coeffA6 C))
          (F.add (F.add (F.add (F.neg (F.mul (F.mul x1 x1) x1)) (F.neg (F.mul (coeffA2 C) (F.mul x1 x1)))) (F.neg (F.mul (coeffA4 C) x1))) (F.neg (coeffA6 C))) =
        F.add (F.add (coeffA6 C) (F.neg (coeffA6 C)))
          (F.add (F.add (F.add (F.mul (F.mul x2 x2) x2) (F.neg (F.mul (F.mul x1 x1) x1)))
            (F.add (F.mul (coeffA2 C) (F.mul x2 x2)) (F.neg (F.mul (coeffA2 C) (F.mul x1 x1)))))
            (F.add (F.mul (coeffA4 C) x2) (F.neg (F.mul (coeffA4 C) x1)))) := by ac_rfl
    rw [hcan, f_add_right_neg, F.zero_add]
  have hmul := congrArg (F.mul (F.inv (fSub F x2 x1))) (hdiff_y.trans hdiff_rhs)
  rw [← F.mul_assoc, F.mul_comm (F.inv (fSub F x2 x1)) (fSub F y2 y1)] at hmul
  rw [← F.mul_assoc, f_inv_mul_cancel F _ hne21, F.one_mul] at hmul
  exact hmul

private theorem sum_near_near {F : DVField} (C : I2nStarCurve F) (P1 P2 P3 : Point C)
    (hsum : IsSum C P1 P2 P3)
    (h1 : InComp C P1 (false, true)) (h2 : InComp C P2 (false, true)) :
    InComp C P3 (false, false) := by
  have : Std.Associative F.add := ⟨F.add_assoc⟩
  have : Std.Commutative F.add := ⟨F.add_comm⟩
  have : Std.Associative F.mul := ⟨F.mul_assoc⟩
  have : Std.Commutative F.mul := ⟨F.mul_comm⟩
  cases P1 with
  | O => cases h1
  | affine x1 y1 hc1 =>
    cases P2 with
    | O => cases h2
    | affine x2 y2 hc2 =>
      cases P3 with
      | O => trivial
      | affine x3 y3 hc3 =>
        have hn := C.n_pos
        have ⟨hxa1, hy1⟩ := near_comp_char F C x1 y1 hc1 h1
        have ⟨hxa2, hy2⟩ := near_comp_char F C x2 y2 hc2 h2
        have ha2 := val_coeffA2 C
        let e1 := F.add x1 (coeffA2 C)
        let e2 := F.add x2 (coeffA2 C)
        have hx1_eq : x1 = fSub F e1 (coeffA2 C) := (f_add_sub_cancel F x1 (coeffA2 C)).symm
        have hx2_eq : x2 = fSub F e2 (coeffA2 C) := (f_add_sub_cancel F x2 (coeffA2 C)).symm
        have ha2_ge1 : vGe F 1 (coeffA2 C) := vGe_of_val F 1 1 _ ha2 (by omega)
        have ha2sq : F.val (F.mul (coeffA2 C) (coeffA2 C)) = some 2 := F.val_mul _ _ 1 1 ha2 ha2
        have hM_val : F.val (F.add (F.add (F.add (F.add (F.mul x2 x2) (F.mul x1 x2)) (F.mul x1 x1))
            (F.mul (coeffA2 C) (F.add x2 x1))) (coeffA4 C)) = some 2 := by
          have hrew : F.add (F.add (F.add (F.mul x2 x2) (F.mul x1 x2)) (F.mul x1 x1))
              (F.mul (coeffA2 C) (F.add x2 x1)) =
              F.add (F.mul (coeffA2 C) (coeffA2 C))
                (F.add (F.add (F.mul x1 e1) (F.mul x2 e2))
                  (F.add (F.mul e1 e2) (F.neg (F.mul (coeffA2 C) (F.add e1 e2))))) := by
            have h12 : F.mul x1 x2 = F.add (F.mul (coeffA2 C) (coeffA2 C))
                (F.add (F.mul e1 e2) (F.neg (F.mul (coeffA2 C) (F.add e1 e2)))) := by
              rw [hx1_eq, hx2_eq, f_sub_mul F e1 (coeffA2 C) _,
                  f_mul_sub F e1 e2 (coeffA2 C), f_mul_sub F (coeffA2 C) e2 (coeffA2 C),
                  F.left_distrib (coeffA2 C) e1 e2]
              unfold fSub; simp only [f_neg_add, f_neg_neg]
              have hcm : F.mul e1 (coeffA2 C) = F.mul (coeffA2 C) e1 := F.mul_comm _ _
              rw [hcm]; ac_rfl
            have hxe : F.add (F.mul x1 e1) (F.mul x2 e2) =
                F.add (F.add (F.mul x1 x1) (F.mul x2 x2)) (F.mul (coeffA2 C) (F.add x2 x1)) := by
              dsimp only [e1, e2]
              rw [F.left_distrib, F.left_distrib, F.left_distrib]
              have hc1' : F.mul x1 (coeffA2 C) = F.mul (coeffA2 C) x1 := F.mul_comm _ _
              have hc2' : F.mul x2 (coeffA2 C) = F.mul (coeffA2 C) x2 := F.mul_comm _ _
              rw [hc1', hc2']; ac_rfl
            have hre :
                F.add (F.mul (coeffA2 C) (coeffA2 C))
                  (F.add (F.add (F.mul x1 e1) (F.mul x2 e2))
                    (F.add (F.mul e1 e2) (F.neg (F.mul (coeffA2 C) (F.add e1 e2))))) =
                F.add (F.add (F.mul (coeffA2 C) (coeffA2 C))
                    (F.add (F.mul e1 e2) (F.neg (F.mul (coeffA2 C) (F.add e1 e2)))))
                  (F.add (F.mul x1 e1) (F.mul x2 e2)) := by ac_rfl
            rw [hre, ← h12, hxe]; ac_rfl
          rw [hrew]
          have hx1_ge : vGe F 1 x1 := vGe_of_val F 1 1 x1 h1 (by omega)
          have hx2_ge : vGe F 1 x2 := vGe_of_val F 1 1 x2 h2 (by omega)
          have hrem3 : vGe F 3
              (F.add (F.add (F.mul x1 e1) (F.mul x2 e2))
                (F.add (F.mul e1 e2) (F.neg (F.mul (coeffA2 C) (F.add e1 e2))))) :=
            vGe_add F 3 _ _
              (vGe_add F 3 _ _ (vGe_mono F 3 (1 + 2) _ (by omega) (vGe_mul F 1 2 x1 e1 hx1_ge hxa1))
                (vGe_mono F 3 (1 + 2) _ (by omega) (vGe_mul F 1 2 x2 e2 hx2_ge hxa2)))
              (vGe_add F 3 _ _ (vGe_mono F 3 (2 + 2) _ (by omega) (vGe_mul F 2 2 e1 e2 hxa1 hxa2))
                (vGe_neg F 3 _ (vGe_mono F 3 (1 + 2) _ (by omega) (vGe_mul F 1 2 _ _ ha2_ge1 (vGe_add F 2 e1 e2 hxa1 hxa2)))))
          have ht := val_add_of_lt F 2 _ _ ha2sq hrem3
          exact val_add_of_lt F 2 _ _ ht (vGe_mono F 3 ((C.n : Int) + 2) _ (by omega) (vGe_coeffA4 C))
        have hlam_le0 : ∀ lam : F.K,
            x3 = fSub F (fSub F (fSub F (F.mul lam lam) (coeffA2 C)) x1) x2 →
            (∃ k : Int, F.val lam = some k ∧ k ≤ 0) → ¬ vGe F 1 x3 := by
          intro lam hx3 ⟨kl, hkl, hle0⟩
          have hl2 : F.val (F.mul lam lam) = some (kl + kl) := F.val_mul lam lam kl kl hkl hkl
          have h1' : F.val (fSub F (F.mul lam lam) (coeffA2 C)) = some (kl + kl) :=
            val_sub_of_lt F (kl + kl) _ _ hl2 (vGe_mono F _ 1 _ (by omega) ha2_ge1)
          have h2' : F.val (fSub F (fSub F (F.mul lam lam) (coeffA2 C)) x1) = some (kl + kl) :=
            val_sub_of_lt F (kl + kl) _ _ h1' (vGe_of_val F _ 1 x1 h1 (by omega))
          have h3' : F.val x3 = some (kl + kl) := by
            rw [hx3]
            exact val_sub_of_lt F (kl + kl) _ _ h2' (vGe_of_val F _ 1 x2 h2 (by omega))
          intro hge1
          have := hge1 (kl + kl) h3'
          omega
        rcases hsum with ⟨hne, hx3, _⟩ | ⟨heq, hyq, hy0, hx3, _⟩
        · let lam := F.mul (fSub F y2 y1) (F.inv (fSub F x2 x1))
          have hsec := secant_slope_identity C x1 y1 x2 y2 hc1 hc2 hne
          change F.mul lam (F.add y2 y1) = _ at hsec
          rw [← hsec] at hM_val
          have hlam_ne : lam ≠ F.zero := by
            intro h0; rw [h0, f_zero_mul, F.val_zero] at hM_val; cases hM_val
          have hy_ne : F.add y2 y1 ≠ F.zero := by
            intro h0; rw [h0, f_mul_zero, F.val_zero] at hM_val; cases hM_val
          rcases F.val_ne_zero lam hlam_ne with ⟨kl, hkl⟩
          rcases F.val_ne_zero (F.add y2 y1) hy_ne with ⟨ky, hky⟩
          have hmul := F.val_mul lam (F.add y2 y1) kl ky hkl hky
          rw [hmul] at hM_val
          have hsum2 : kl + ky = 2 := Option.some.inj hM_val
          have hky2 : 2 ≤ ky := (vGe_add F 2 y2 y1 hy2 hy1) ky hky
          exact hlam_le0 lam hx3 ⟨kl, hkl, by omega⟩
        · subst heq; subst hyq
          let lam := F.mul (weierDeriv C x1) (F.inv (F.mul (F.add F.one F.one) y1))
          have hderiv_eq : weierDeriv C x1 =
              F.add (F.add (F.add (F.add (F.mul x1 x1) (F.mul x1 x1)) (F.mul x1 x1))
                (F.mul (coeffA2 C) (F.add x1 x1))) (coeffA4 C) := by
            unfold weierDeriv; dsimp only
            congr 1; congr 1
            · rw [f_right_distrib, f_right_distrib, F.one_mul]
            · rw [f_right_distrib, F.one_mul, f_right_distrib, F.left_distrib]
          rw [← hderiv_eq] at hM_val
          rcases F.val_ne_zero y1 hy0 with ⟨ky, hky⟩
          have h2y_val : F.val (F.mul (F.add F.one F.one) y1) = some ky := by
            have h := F.val_mul _ y1 0 ky F.val_two hky
            have he : 0 + ky = ky := by omega
            rw [he] at h; exact h
          have hlam_val : F.val lam = some (2 + -ky) :=
            F.val_mul _ _ 2 (-ky) hM_val (f_val_inv F _ ky h2y_val)
          have hky2 : 2 ≤ ky := hy1 ky hky
          exact hlam_le0 lam hx3 ⟨2 + -ky, hlam_val, by omega⟩

private theorem sum_far_same_aux {F : DVField} (C : I2nStarCurve F) (P1 P2 P3 : Point C) (r r' : F.K)
    (hr : vGe F 0 r)
    (hdiff_r : F.val (fSub F r r') = some 0)
    (hquad_sum : vGe F 1 (F.add C.beta (F.mul C.alpha (F.add r r'))))
    (hsum : IsSum C P1 P2 P3)
    (h1 : InFar C P1 r) (h2 : InFar C P2 r) :
    InComp C P3 (false, false) := by
  have : Std.Associative F.add := ⟨F.add_assoc⟩
  have : Std.Commutative F.add := ⟨F.add_comm⟩
  have : Std.Associative F.mul := ⟨F.mul_assoc⟩
  have : Std.Commutative F.mul := ⟨F.mul_comm⟩
  cases P1 with
  | O => cases h1
  | affine x1 y1 hc1 =>
    cases P2 with
    | O => cases h2
    | affine x2 y2 hc2 =>
      cases P3 with
      | O => trivial
      | affine x3 y3 hc3 =>
        have hn := C.n_pos
        have hx1 := far_x_vGe C x1 r hr h1
        have hx2 := far_x_vGe C x2 r hr h2
        have hy1 := (far_comp_char F C x1 y1 hc1 hx1).1
        have hy2 := (far_comp_char F C x2 y2 hc2 hx2).1
        have ha2 := val_coeffA2 C
        let pn1 := fPow F F.pi (C.n + 1)
        let pn2 := fPow F F.pi (C.n + 2)
        have hpn2 : F.val pn2 = some ((C.n + 2 : Nat) : Int) := f_val_pow_pi F (C.n + 2)
        have hpn_step : pn2 = F.mul F.pi pn1 := by
          show fPow F F.pi (C.n + 2) = F.mul F.pi (fPow F F.pi (C.n + 1))
          have he : C.n + 2 = 1 + (C.n + 1) := by omega
          rw [he, f_pow_add]
          have hp1 : fPow F F.pi 1 = F.pi := by simp only [fPow, F.one_mul]
          rw [hp1]
        have hlead : F.val (F.mul pn2 (F.mul C.alpha (fSub F r r'))) = some ((C.n : Int) + 2) := by
          have h1' := F.val_mul C.alpha (fSub F r r') 0 0 C.val_alpha hdiff_r
          have h2' := F.val_mul pn2 _ ((C.n + 2 : Nat) : Int) (0 + 0) hpn2 h1'
          have he : ((C.n + 2 : Nat) : Int) + (0 + 0) = (C.n : Int) + 2 := by omega
          rw [he] at h2'; exact h2'
        let e1 := fSub F x1 (F.mul pn1 r)
        let e2 := fSub F x2 (F.mul pn1 r)
        have hM_val : F.val (F.add (F.add (F.add (F.add (F.mul x2 x2) (F.mul x1 x2)) (F.mul x1 x1))
            (F.mul (coeffA2 C) (F.add x2 x1))) (coeffA4 C)) = some ((C.n : Int) + 2) := by
          have hlin_eq : F.add (F.mul (coeffA2 C) (F.add x2 x1)) (coeffA4 C) =
              F.add (F.mul pn2 (F.mul C.alpha (fSub F r r')))
                (F.add (F.mul (coeffA2 C) (F.add e2 e1))
                  (F.mul pn2 (F.add C.beta (F.mul C.alpha (F.add r r'))))) := by
            have hx1_e : x1 = F.add (F.mul pn1 r) e1 := by
              rw [F.add_comm]; exact (f_sub_add_cancel F x1 (F.mul pn1 r)).symm
            have hx2_e : x2 = F.add (F.mul pn1 r) e2 := by
              rw [F.add_comm]; exact (f_sub_add_cancel F x2 (F.mul pn1 r)).symm
            have hsum_x : F.add x2 x1 = F.add (F.mul pn1 (F.add r r)) (F.add e2 e1) := by
              rw [hx2_e, hx1_e, F.left_distrib]; ac_rfl
            have ha2_rr : F.mul (coeffA2 C) (F.mul pn1 (F.add r r)) =
                F.mul pn2 (F.mul C.alpha (F.add r r)) := by
              unfold coeffA2; rw [hpn_step]; ac_rfl
            have hrr : F.mul C.alpha (F.add r r) =
                F.add (F.mul C.alpha (fSub F r r')) (F.mul C.alpha (F.add r r')) := by
              rw [← F.left_distrib]
              congr 1
              unfold fSub
              have h1' : F.add (F.add r (F.neg r')) (F.add r r') =
                  F.add (F.add (F.neg r') r') (F.add r r) := by ac_rfl
              rw [h1', F.add_left_neg, F.zero_add]
            rw [hsum_x, F.left_distrib, ha2_rr, hrr, F.left_distrib]
            unfold coeffA4
            change F.add (F.add (F.add (F.mul pn2 (F.mul C.alpha (fSub F r r')))
              (F.mul pn2 (F.mul C.alpha (F.add r r')))) (F.mul (coeffA2 C) (F.add e2 e1)))
              (F.mul pn2 C.beta) = _
            rw [F.left_distrib pn2 C.beta]; ac_rfl
          have hlin_val : F.val (F.add (F.mul (coeffA2 C) (F.add x2 x1)) (coeffA4 C)) =
              some ((C.n : Int) + 2) := by
            rw [hlin_eq]
            have he_ge : vGe F ((C.n : Int) + 3) (F.mul (coeffA2 C) (F.add e2 e1)) :=
              vGe_mono F _ (1 + ((C.n : Int) + 2)) _ (by omega)
                (vGe_mul F 1 _ _ _ (vGe_of_val F 1 1 _ ha2 (by omega)) (vGe_add F _ e2 e1 h2 h1))
            have hq_ge : vGe F ((C.n : Int) + 3) (F.mul pn2 (F.add C.beta (F.mul C.alpha (F.add r r')))) :=
              vGe_mono F _ (((C.n + 2 : Nat) : Int) + 1) _ (by omega)
                (vGe_mul F _ 1 pn2 _ (vGe_of_val F _ _ _ hpn2 (by omega)) hquad_sum)
            exact val_add_of_lt F ((C.n : Int) + 2) _ _ hlead (vGe_add F _ _ _ he_ge hq_ge)
          have hquad_ge : vGe F ((C.n : Int) + 3)
              (F.add (F.add (F.mul x2 x2) (F.mul x1 x2)) (F.mul x1 x1)) :=
            vGe_add F _ _ _
              (vGe_add F _ _ _
                (vGe_mono F _ (((C.n : Int) + 1) + ((C.n : Int) + 1)) _ (by omega) (vGe_mul F _ _ x2 x2 hx2 hx2))
                (vGe_mono F _ (((C.n : Int) + 1) + ((C.n : Int) + 1)) _ (by omega) (vGe_mul F _ _ x1 x2 hx1 hx2)))
              (vGe_mono F _ (((C.n : Int) + 1) + ((C.n : Int) + 1)) _ (by omega) (vGe_mul F _ _ x1 x1 hx1 hx1))
          have hrearr :
              F.add (F.add (F.add (F.add (F.mul x2 x2) (F.mul x1 x2)) (F.mul x1 x1))
                (F.mul (coeffA2 C) (F.add x2 x1))) (coeffA4 C) =
              F.add (F.add (F.add (F.mul x2 x2) (F.mul x1 x2)) (F.mul x1 x1))
                (F.add (F.mul (coeffA2 C) (F.add x2 x1)) (coeffA4 C)) := by ac_rfl
          rw [hrearr]
          exact val_add_of_gt F ((C.n : Int) + 2) _ _ hquad_ge hlin_val
        have hlam_le0 : ∀ lam : F.K,
            x3 = fSub F (fSub F (fSub F (F.mul lam lam) (coeffA2 C)) x1) x2 →
            (∃ k : Int, F.val lam = some k ∧ k ≤ 0) → ¬ vGe F 1 x3 := by
          intro lam hx3 ⟨kl, hkl, hle0⟩
          have hl2 : F.val (F.mul lam lam) = some (kl + kl) := F.val_mul lam lam kl kl hkl hkl
          have h1' : F.val (fSub F (F.mul lam lam) (coeffA2 C)) = some (kl + kl) :=
            val_sub_of_lt F (kl + kl) _ _ hl2 (vGe_of_val F _ 1 _ ha2 (by omega))
          have h2' : F.val (fSub F (fSub F (F.mul lam lam) (coeffA2 C)) x1) = some (kl + kl) :=
            val_sub_of_lt F (kl + kl) _ _ h1' (vGe_mono F _ ((C.n : Int) + 1) x1 (by omega) hx1)
          have h3' : F.val x3 = some (kl + kl) := by
            rw [hx3]
            exact val_sub_of_lt F (kl + kl) _ _ h2' (vGe_mono F _ ((C.n : Int) + 1) x2 (by omega) hx2)
          intro hge1
          have := hge1 (kl + kl) h3'
          omega
        rcases hsum with ⟨hne, hx3, _⟩ | ⟨heq, hyq, hy0, hx3, _⟩
        · let lam := F.mul (fSub F y2 y1) (F.inv (fSub F x2 x1))
          have hsec := secant_slope_identity C x1 y1 x2 y2 hc1 hc2 hne
          change F.mul lam (F.add y2 y1) = _ at hsec
          rw [← hsec] at hM_val
          have hlam_ne : lam ≠ F.zero := by
            intro h0; rw [h0, f_zero_mul, F.val_zero] at hM_val; cases hM_val
          have hy_ne : F.add y2 y1 ≠ F.zero := by
            intro h0; rw [h0, f_mul_zero, F.val_zero] at hM_val; cases hM_val
          rcases F.val_ne_zero lam hlam_ne with ⟨kl, hkl⟩
          rcases F.val_ne_zero (F.add y2 y1) hy_ne with ⟨ky, hky⟩
          have hmul := F.val_mul lam (F.add y2 y1) kl ky hkl hky
          rw [hmul] at hM_val
          have hsum_k : kl + ky = (C.n : Int) + 2 := Option.some.inj hM_val
          have hky_ge : (C.n : Int) + 2 ≤ ky := (vGe_add F _ y2 y1 hy2 hy1) ky hky
          exact hlam_le0 lam hx3 ⟨kl, hkl, by omega⟩
        · subst heq; subst hyq
          let lam := F.mul (weierDeriv C x1) (F.inv (F.mul (F.add F.one F.one) y1))
          have hderiv_eq : weierDeriv C x1 =
              F.add (F.add (F.add (F.add (F.mul x1 x1) (F.mul x1 x1)) (F.mul x1 x1))
                (F.mul (coeffA2 C) (F.add x1 x1))) (coeffA4 C) := by
            unfold weierDeriv; dsimp only
            congr 1; congr 1
            · rw [f_right_distrib, f_right_distrib, F.one_mul]
            · rw [f_right_distrib, F.one_mul, f_right_distrib, F.left_distrib]
          rw [← hderiv_eq] at hM_val
          rcases F.val_ne_zero y1 hy0 with ⟨ky, hky⟩
          have h2y_val : F.val (F.mul (F.add F.one F.one) y1) = some ky := by
            have h := F.val_mul _ y1 0 ky F.val_two hky
            have he : 0 + ky = ky := by omega
            rw [he] at h; exact h
          have hlam_val : F.val lam = some (((C.n : Int) + 2) + -ky) :=
            F.val_mul _ _ ((C.n : Int) + 2) (-ky) hM_val (f_val_inv F _ ky h2y_val)
          have hky_ge : (C.n : Int) + 2 ≤ ky := hy1 ky hky
          exact hlam_le0 lam hx3 ⟨((C.n : Int) + 2) + -ky, hlam_val, by omega⟩

private theorem sum_far_diff {F : DVField} (C : I2nStarCurve F) (P1 P2 P3 : Point C)
    (hsum : IsSum C P1 P2 P3)
    (h1 : InComp C P1 (true, false)) (h2 : InComp C P2 (true, true)) :
    InComp C P3 (false, true) := by
  have : Std.Associative F.add := ⟨F.add_assoc⟩
  have : Std.Commutative F.add := ⟨F.add_comm⟩
  cases P1 with
  | O => cases h1
  | affine x1 y1 hc1 =>
    cases P2 with
    | O => cases h2
    | affine x2 y2 hc2 =>
      have hn := C.n_pos
      have hx1 := far_x_vGe C x1 C.r1 C.r1_int h1
      have hx2 := far_x_vGe C x2 C.r2 C.r2_int h2
      have hy1 := (far_comp_char F C x1 y1 hc1 hx1).1
      have hy2 := (far_comp_char F C x2 y2 hc2 hx2).1
      let pn1 := fPow F F.pi (C.n + 1)
      have hdx_eq : fSub F x2 x1 =
          F.add (F.mul pn1 (fSub F C.r2 C.r1))
            (fSub F (fSub F x2 (F.mul pn1 C.r2)) (fSub F x1 (F.mul pn1 C.r1))) := by
        rw [f_mul_sub]
        unfold fSub; simp only [f_neg_add, f_neg_neg]
        have hcan :
            F.add (F.add (F.mul pn1 C.r2) (F.neg (F.mul pn1 C.r1)))
              (F.add (F.add x2 (F.neg (F.mul pn1 C.r2))) (F.add (F.neg x1) (F.mul pn1 C.r1))) =
            F.add (F.add (F.add (F.mul pn1 C.r2) (F.neg (F.mul pn1 C.r2)))
              (F.add (F.neg (F.mul pn1 C.r1)) (F.mul pn1 C.r1))) (F.add x2 (F.neg x1)) := by ac_rfl
        rw [hcan, f_add_right_neg, F.add_left_neg, F.zero_add, F.zero_add]
      have hr21 : F.val (fSub F C.r2 C.r1) = some 0 := by
        rw [← f_neg_sub F C.r1 C.r2, F.val_neg]; exact C.r1_ne_r2
      have hlead : F.val (F.mul pn1 (fSub F C.r2 C.r1)) = some ((C.n : Int) + 1) := by
        have h := F.val_mul pn1 _ ((C.n + 1 : Nat) : Int) 0 (f_val_pow_pi F (C.n + 1)) hr21
        have he : ((C.n + 1 : Nat) : Int) + 0 = (C.n : Int) + 1 := by omega
        rw [he] at h; exact h
      have hdx : F.val (fSub F x2 x1) = some ((C.n : Int) + 1) := by
        rw [hdx_eq]
        exact val_add_of_lt F ((C.n : Int) + 1) _ _ hlead (vGe_sub F _ _ _ h2 h1)
      have hne12 : x1 ≠ x2 := by
        intro heq
        have h0 : fSub F x2 x1 = F.zero := (f_sub_eq_zero_iff F x2 x1).mpr heq.symm
        rw [h0, F.val_zero] at hdx; cases hdx
      cases P3 with
      | O => exact absurd hsum.1 hne12
      | affine x3 y3 hc3 =>
        rcases hsum with ⟨_, hx3, _⟩ | ⟨heq, _⟩
        · let lam := F.mul (fSub F y2 y1) (F.inv (fSub F x2 x1))
          have hlam : vGe F 1 lam :=
            vGe_mono F 1 (((C.n : Int) + 2) + -((C.n : Int) + 1)) _ (by omega)
              (vGe_mul F _ _ _ _ (vGe_sub F _ y2 y1 hy2 hy1)
                (vGe_of_val F _ _ _ (f_val_inv F _ _ hdx) (by omega)))
          have hl2 : vGe F 2 (F.mul lam lam) := vGe_mul F 1 1 lam lam hlam hlam
          have h1' : F.val (fSub F (F.mul lam lam) (coeffA2 C)) = some 1 :=
            val_sub_of_gt F 1 _ _ hl2 (val_coeffA2 C)
          have h2' : F.val (fSub F (fSub F (F.mul lam lam) (coeffA2 C)) x1) = some 1 :=
            val_sub_of_lt F 1 _ _ h1' (vGe_mono F 2 _ x1 (by omega) hx1)
          show F.val x3 = some 1
          rw [hx3]
          exact val_sub_of_lt F 1 _ _ h2' (vGe_mono F 2 _ x2 (by omega) hx2)
        · exact absurd heq hne12

private theorem sum_far_near_aux {F : DVField} (C : I2nStarCurve F) (P1 P2 P3 : Point C) (r r' : F.K)
    (hr : vGe F 0 r)
    (hquad_sum : vGe F 1 (F.add C.beta (F.mul C.alpha (F.add r r'))))
    (hsum : IsSum C P1 P2 P3)
    (h1 : InFar C P1 r) (h2 : InComp C P2 (false, true)) :
    InFar C P3 r' := by
  have : Std.Associative F.add := ⟨F.add_assoc⟩
  have : Std.Commutative F.add := ⟨F.add_comm⟩
  have : Std.Associative F.mul := ⟨F.mul_assoc⟩
  have : Std.Commutative F.mul := ⟨F.mul_comm⟩
  cases P1 with
  | O => cases h1
  | affine x1 y1 hc1 =>
    cases P2 with
    | O => cases h2
    | affine x2 y2 hc2 =>
      have hn := C.n_pos
      have hx1 := far_x_vGe C x1 r hr h1
      have hy1 := (far_comp_char F C x1 y1 hc1 hx1).1
      have ⟨hxa2, hy2⟩ := near_comp_char F C x2 y2 hc2 h2
      have hne12 : x1 ≠ x2 := by
        intro heq
        have hx1' : F.val x1 = some 1 := by rw [heq]; exact h2
        have := hx1 1 hx1'
        omega
      cases P3 with
      | O => exact absurd hsum.1 hne12
      | affine x3 y3 hc3 =>
        rcases hsum with ⟨_, hx3, _⟩ | ⟨heq, _⟩
        · have hdx : F.val (fSub F x2 x1) = some 1 :=
            val_sub_of_lt F 1 x2 x1 h2 (vGe_mono F 2 _ x1 (by omega) hx1)
          let lam := F.mul (fSub F y2 y1) (F.inv (fSub F x2 x1))
          have hlam : vGe F 1 lam :=
            vGe_mono F 1 (2 + -1) _ (by omega)
              (vGe_mul F 2 (-1) _ _ (vGe_sub F 2 y2 y1 hy2 (vGe_mono F 2 _ y1 (by omega) hy1))
                (vGe_of_val F (-1) (-1) _ (f_val_inv F _ 1 hdx) (by omega)))
          have hx3_ge2 : vGe F 2 x3 := by
            rw [hx3]
            have hre : fSub F (fSub F (fSub F (F.mul lam lam) (coeffA2 C)) x1) x2 =
                fSub F (fSub F (F.mul lam lam) (F.add x2 (coeffA2 C))) x1 := by
              unfold fSub; rw [f_neg_add]; ac_rfl
            rw [hre]
            exact vGe_sub F 2 _ x1 (vGe_sub F 2 _ _ (vGe_mul F 1 1 lam lam hlam hlam) hxa2)
              (vGe_mono F 2 _ x1 (by omega) hx1)
          have hx3_ge : vGe F ((C.n : Int) + 1) x3 := by
            intro k3 hk3
            have hge2 := hx3_ge2 k3 hk3
            by_cases hle : k3 ≤ (C.n : Int)
            · exact absurd ⟨hge2, hle⟩ (valuation_gap F C x3 y3 k3 hc3 hk3)
            · omega
          let nu := fSub F y1 (F.mul lam x1)
          let two := F.add F.one F.one
          have hvieta := (vieta_identities C x1 y1 x2 y2 x3 hc1 hc2 hne12 hx3).1
          have hnu_ge : vGe F ((C.n : Int) + 2) nu :=
            vGe_sub F _ y1 (F.mul lam x1) hy1
              (vGe_mono F _ (1 + ((C.n : Int) + 1)) _ (by omega) (vGe_mul F 1 _ lam x1 hlam hx1))
          have h2lnu : vGe F ((C.n : Int) + 3) (F.mul (F.mul two lam) nu) :=
            vGe_mono F _ ((0 + 1) + ((C.n : Int) + 2)) _ (by omega)
              (vGe_mul F _ _ _ nu (vGe_mul F 0 1 two lam (vGe_of_val F 0 0 two F.val_two (by omega)) hlam) hnu_ge)
          have hx1x3 : vGe F ((C.n : Int) + 3) (F.mul x1 x3) :=
            vGe_mono F _ (((C.n : Int) + 1) + ((C.n : Int) + 1)) _ (by omega) (vGe_mul F _ _ x1 x3 hx1 hx3_ge)
          have hmid_eq : fSub F (F.mul x2 (F.add x1 x3)) (coeffA4 C) =
              fSub F (F.neg (F.mul (F.mul two lam) nu)) (F.mul x1 x3) := by
            have h1' : F.add (F.mul x2 (F.add x1 x3)) (F.mul x1 x3) =
                F.add (F.add (F.mul x1 x2) (F.mul x1 x3)) (F.mul x2 x3) := by
              rw [F.left_distrib, F.mul_comm x2 x1]; ac_rfl
            rw [← h1'] at hvieta
            have h2' := congrArg (fun z => fSub F (fSub F z (F.mul x1 x3)) (coeffA4 C)) hvieta
            rw [f_add_sub_cancel] at h2'
            rw [h2']
            unfold fSub
            have hcan : F.add (F.add (F.add (coeffA4 C) (F.neg (F.mul (F.mul two lam) nu)))
                (F.neg (F.mul x1 x3))) (F.neg (coeffA4 C)) =
                F.add (F.add (coeffA4 C) (F.neg (coeffA4 C)))
                  (F.add (F.neg (F.mul (F.mul two lam) nu)) (F.neg (F.mul x1 x3))) := by ac_rfl
            dsimp only [two, lam, nu] at hcan ⊢
            unfold fSub at hcan ⊢
            rw [hcan, f_add_right_neg, F.zero_add]
          have hmid_ge : vGe F ((C.n : Int) + 3) (fSub F (F.mul x2 (F.add x1 x3)) (coeffA4 C)) := by
            rw [hmid_eq]
            exact vGe_sub F _ _ _ (vGe_neg F _ _ h2lnu) hx1x3
          let e2 := F.add x2 (coeffA2 C)
          have hax_ge : vGe F ((C.n : Int) + 3) (F.add (F.mul (coeffA2 C) (F.add x1 x3)) (coeffA4 C)) := by
            have hrew : F.add (F.mul (coeffA2 C) (F.add x1 x3)) (coeffA4 C) =
                fSub F (F.mul e2 (F.add x1 x3)) (fSub F (F.mul x2 (F.add x1 x3)) (coeffA4 C)) := by
              dsimp only [e2]; rw [f_right_distrib]
              unfold fSub; rw [f_neg_add, f_neg_neg]
              have hcan :
                  F.add (F.add (F.mul x2 (F.add x1 x3)) (F.mul (coeffA2 C) (F.add x1 x3)))
                    (F.add (F.neg (F.mul x2 (F.add x1 x3))) (coeffA4 C)) =
                  F.add (F.add (F.mul x2 (F.add x1 x3)) (F.neg (F.mul x2 (F.add x1 x3))))
                    (F.add (F.mul (coeffA2 C) (F.add x1 x3)) (coeffA4 C)) := by ac_rfl
              rw [hcan, f_add_right_neg, F.zero_add]
            rw [hrew]
            exact vGe_sub F _ _ _
              (vGe_mono F _ (2 + ((C.n : Int) + 1)) _ (by omega)
                (vGe_mul F 2 _ e2 _ hxa2 (vGe_add F _ x1 x3 hx1 hx3_ge)))
              hmid_ge
          let pn1 := fPow F F.pi (C.n + 1)
          let pn2 := fPow F F.pi (C.n + 2)
          have hpn_step : pn2 = F.mul F.pi pn1 := by
            show fPow F F.pi (C.n + 2) = F.mul F.pi (fPow F F.pi (C.n + 1))
            have he : C.n + 2 = 1 + (C.n + 1) := by omega
            rw [he, f_pow_add]
            have hp1 : fPow F F.pi 1 = F.pi := by simp only [fPow, F.one_mul]
            rw [hp1]
          have htarget_eq :
              F.mul (coeffA2 C) (fSub F x3 (F.mul pn1 r')) =
              fSub F (fSub F (F.add (F.mul (coeffA2 C) (F.add x1 x3)) (coeffA4 C))
                (F.mul (coeffA2 C) (fSub F x1 (F.mul pn1 r))))
                (F.mul pn2 (F.add C.beta (F.mul C.alpha (F.add r r')))) := by
            have ha2_rr : F.mul pn2 (F.mul C.alpha (F.add r r')) =
                F.add (F.mul (coeffA2 C) (F.mul pn1 r)) (F.mul (coeffA2 C) (F.mul pn1 r')) := by
              unfold coeffA2
              rw [hpn_step, F.left_distrib C.alpha, F.left_distrib (F.mul F.pi pn1)]
              congr 1 <;> ac_rfl
            rw [F.left_distrib pn2, ha2_rr, F.left_distrib (coeffA2 C) x1 x3,
                f_mul_sub F (coeffA2 C) x1, f_mul_sub F (coeffA2 C) x3]
            unfold coeffA4 fSub
            change F.add (F.mul (coeffA2 C) x3) (F.neg (F.mul (coeffA2 C) (F.mul pn1 r'))) =
              F.add (F.add (F.add (F.add (F.mul (coeffA2 C) x1) (F.mul (coeffA2 C) x3)) (F.mul pn2 C.beta))
                (F.neg (F.add (F.mul (coeffA2 C) x1) (F.neg (F.mul (coeffA2 C) (F.mul pn1 r))))))
                (F.neg (F.add (F.mul pn2 C.beta)
                  (F.add (F.mul (coeffA2 C) (F.mul pn1 r)) (F.mul (coeffA2 C) (F.mul pn1 r')))))
            simp only [f_neg_add, f_neg_neg]
            have hcan :
                F.add (F.add (F.add (F.add (F.mul (coeffA2 C) x1) (F.mul (coeffA2 C) x3)) (F.mul pn2 C.beta))
                  (F.add (F.neg (F.mul (coeffA2 C) x1)) (F.mul (coeffA2 C) (F.mul pn1 r))))
                  (F.add (F.neg (F.mul pn2 C.beta))
                    (F.add (F.neg (F.mul (coeffA2 C) (F.mul pn1 r))) (F.neg (F.mul (coeffA2 C) (F.mul pn1 r'))))) =
                F.add (F.add (F.add (F.mul (coeffA2 C) x1) (F.neg (F.mul (coeffA2 C) x1)))
                  (F.add (F.add (F.mul pn2 C.beta) (F.neg (F.mul pn2 C.beta)))
                    (F.add (F.mul (coeffA2 C) (F.mul pn1 r)) (F.neg (F.mul (coeffA2 C) (F.mul pn1 r))))))
                  (F.add (F.mul (coeffA2 C) x3) (F.neg (F.mul (coeffA2 C) (F.mul pn1 r')))) := by ac_rfl
            rw [hcan, f_add_right_neg, f_add_right_neg, f_add_right_neg, F.zero_add, F.zero_add, F.zero_add]
          have htarget_ge : vGe F ((C.n : Int) + 3) (F.mul (coeffA2 C) (fSub F x3 (F.mul pn1 r'))) := by
            rw [htarget_eq]
            have t2 : vGe F ((C.n : Int) + 3) (F.mul (coeffA2 C) (fSub F x1 (F.mul pn1 r))) :=
              vGe_mono F _ (1 + ((C.n : Int) + 2)) _ (by omega)
                (vGe_mul F 1 _ _ _ (vGe_of_val F 1 1 _ (val_coeffA2 C) (by omega)) h1)
            have t3 : vGe F ((C.n : Int) + 3) (F.mul pn2 (F.add C.beta (F.mul C.alpha (F.add r r')))) :=
              vGe_mono F _ (((C.n + 2 : Nat) : Int) + 1) _ (by omega)
                (vGe_mul F _ 1 pn2 _ (vGe_of_val F _ _ _ (f_val_pow_pi F (C.n + 2)) (by omega)) hquad_sum)
            exact vGe_sub F _ _ _ (vGe_sub F _ _ _ hax_ge t2) t3
          exact vGe_mono F ((C.n : Int) + 2) (((C.n : Int) + 3) - 1) _ (by omega)
            (vGe_of_mul_ge F 1 _ (coeffA2 C) _ (val_coeffA2 C) htarget_ge)
        · exact absurd heq hne12

private theorem isSum_inComp {F : DVField} (C : I2nStarCurve F)
    (P1 P2 P3 : Point C) (c1 c2 : Comp)
    (hsum : IsSum C P1 P2 P3) (h1 : InComp C P1 c1) (h2 : InComp C P2 c2) :
    InComp C P3 (compAdd c1 c2) := by
  have hr21 : F.val (fSub F C.r2 C.r1) = some 0 := by
    rw [← f_neg_sub F C.r1 C.r2, F.val_neg]; exact C.r1_ne_r2
  have hq_sym : vGe F 1 (F.add C.beta (F.mul C.alpha (F.add C.r2 C.r1))) := by
    rw [F.add_comm C.r2 C.r1]; exact C.quad_sum
  rcases c1 with ⟨a1, b1⟩; rcases c2 with ⟨a2, b2⟩
  cases a1 <;> cases b1 <;> cases a2 <;> cases b2
  · exact sum_E0_E0 C P1 P2 P3 hsum h1 h2
  · exact sum_E0_near C P1 P2 P3 hsum h1 h2
  · exact (inComp_far1_iff C P3).mpr (sum_E0_far_aux C P1 P2 P3 C.r1 C.r1_int hsum h1 ((inComp_far1_iff C P2).mp h2))
  · exact (inComp_far2_iff C P3).mpr (sum_E0_far_aux C P1 P2 P3 C.r2 C.r2_int hsum h1 ((inComp_far2_iff C P2).mp h2))
  · exact sum_E0_near C P2 P1 P3 (isSum_comm C P1 P2 P3 hsum) h2 h1
  · exact sum_near_near C P1 P2 P3 hsum h1 h2
  · exact (inComp_far2_iff C P3).mpr (sum_far_near_aux C P2 P1 P3 C.r1 C.r2 C.r1_int C.quad_sum
      (isSum_comm C P1 P2 P3 hsum) ((inComp_far1_iff C P2).mp h2) h1)
  · exact (inComp_far1_iff C P3).mpr (sum_far_near_aux C P2 P1 P3 C.r2 C.r1 C.r2_int hq_sym
      (isSum_comm C P1 P2 P3 hsum) ((inComp_far2_iff C P2).mp h2) h1)
  · exact (inComp_far1_iff C P3).mpr (sum_E0_far_aux C P2 P1 P3 C.r1 C.r1_int
      (isSum_comm C P1 P2 P3 hsum) h2 ((inComp_far1_iff C P1).mp h1))
  · exact (inComp_far2_iff C P3).mpr (sum_far_near_aux C P1 P2 P3 C.r1 C.r2 C.r1_int C.quad_sum
      hsum ((inComp_far1_iff C P1).mp h1) h2)
  · exact sum_far_same_aux C P1 P2 P3 C.r1 C.r2 C.r1_int C.r1_ne_r2 C.quad_sum
      hsum ((inComp_far1_iff C P1).mp h1) ((inComp_far1_iff C P2).mp h2)
  · exact sum_far_diff C P1 P2 P3 hsum h1 h2
  · exact (inComp_far2_iff C P3).mpr (sum_E0_far_aux C P2 P1 P3 C.r2 C.r2_int
      (isSum_comm C P1 P2 P3 hsum) h2 ((inComp_far2_iff C P1).mp h1))
  · exact (inComp_far1_iff C P3).mpr (sum_far_near_aux C P1 P2 P3 C.r2 C.r1 C.r2_int hq_sym
      hsum ((inComp_far2_iff C P1).mp h1) h2)
  · exact sum_far_diff C P2 P1 P3 (isSum_comm C P1 P2 P3 hsum) h2 h1
  · exact sum_far_same_aux C P1 P2 P3 C.r2 C.r1 C.r2_int hr21 hq_sym
      hsum ((inComp_far2_iff C P1).mp h1) ((inComp_far2_iff C P2).mp h2)

/-! ## Section 5: Concrete Non-Vacuity Witness (Q, v_3) and y^2 = x^3 + 3x^2 - 3^(2n+3) -/

private def v3NatFuel : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if 0 < n ∧ n % 3 = 0 then 1 + v3NatFuel fuel (n / 3) else 0

private def v3Nat (n : Nat) : Nat :=
  v3NatFuel n n

private theorem v3NatFuel_eq_of_ge (fuel1 fuel2 n : Nat) (h1 : n ≤ fuel1) (h2 : n ≤ fuel2) :
    v3NatFuel fuel1 n = v3NatFuel fuel2 n := by
  induction fuel1 generalizing fuel2 n with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0
    cases fuel2 <;> rfl
  | succ f1 ih =>
    cases fuel2 with
    | zero =>
      have hn0 : n = 0 := by omega
      subst hn0; rfl
    | succ f2 =>
      simp only [v3NatFuel]
      by_cases hc : 0 < n ∧ n % 3 = 0
      · rw [if_pos hc, if_pos hc, ih f2 (n / 3) (by omega) (by omega)]
      · rw [if_neg hc, if_neg hc]

private theorem v3Nat_eq_zero_of_mod_ne (n : Nat) (h : n % 3 ≠ 0) : v3Nat n = 0 := by
  unfold v3Nat
  cases n with
  | zero => rfl
  | succ k =>
    simp only [v3NatFuel]
    have hnc : ¬ (0 < k + 1 ∧ (k + 1) % 3 = 0) := fun hc => h hc.2
    simp only [hnc, ↓reduceIte]

private theorem v3Nat_mul_three (n : Nat) (hn : 0 < n) : v3Nat (3 * n) = 1 + v3Nat n := by
  unfold v3Nat
  have heq : v3NatFuel (3 * n) (3 * n) = v3NatFuel ((3 * n - 1) + 1) (3 * n) := by
    have hstep : 3 * n = (3 * n - 1) + 1 := by omega
    rw [← hstep]
  rw [heq]
  simp only [v3NatFuel]
  have hc : 0 < 3 * n ∧ (3 * n) % 3 = 0 := ⟨by omega, by omega⟩
  rw [if_pos hc]
  have hdiv : 3 * n / 3 = n := by omega
  rw [hdiv, v3NatFuel_eq_of_ge (3 * n - 1) n n (by omega) (Nat.le_refl n)]


private theorem v3Nat_mul (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    v3Nat (a * b) = v3Nat a + v3Nat b := by
  suffices h : ∀ s a b : Nat, a + b ≤ s → 0 < a → 0 < b → v3Nat (a * b) = v3Nat a + v3Nat b from
    h (a + b) a b (Nat.le_refl _) ha hb
  intro s
  induction s with
  | zero => intro a b hs ha _; omega
  | succ t ih =>
    intro a b hs ha hb
    by_cases ha3 : a % 3 = 0
    · have ha' : a = 3 * (a / 3) := by omega
      have hpos : 0 < a / 3 := by omega
      have hmul : a * b = 3 * ((a / 3) * b) := by
        calc a * b = 3 * (a / 3) * b := congrArg (· * b) ha'
          _ = 3 * ((a / 3) * b) := Nat.mul_assoc 3 (a / 3) b
      have hva : v3Nat a = 1 + v3Nat (a / 3) := by
        have h1 := v3Nat_mul_three (a / 3) hpos
        rw [← ha'] at h1
        exact h1
      rw [hmul, v3Nat_mul_three _ (Nat.mul_pos hpos hb), ih (a / 3) b (by omega) hpos hb, hva]
      omega
    · by_cases hb3 : b % 3 = 0
      · have hb' : b = 3 * (b / 3) := by omega
        have hpos : 0 < b / 3 := by omega
        have hmul : a * b = 3 * (a * (b / 3)) := by
          calc a * b = a * (3 * (b / 3)) := congrArg (a * ·) hb'
            _ = a * 3 * (b / 3) := (Nat.mul_assoc a 3 (b / 3)).symm
            _ = 3 * a * (b / 3) := congrArg (· * (b / 3)) (Nat.mul_comm a 3)
            _ = 3 * (a * (b / 3)) := Nat.mul_assoc 3 a (b / 3)
        have hvb : v3Nat b = 1 + v3Nat (b / 3) := by
          have h1 := v3Nat_mul_three (b / 3) hpos
          rw [← hb'] at h1
          exact h1
        rw [hmul, v3Nat_mul_three _ (Nat.mul_pos ha hpos), ih a (b / 3) (by omega) ha hpos, hvb]
        omega
      · have hab3 : (a * b) % 3 ≠ 0 := by
          rw [Nat.mul_mod]
          have h1 : a % 3 = 1 ∨ a % 3 = 2 := by omega
          have h2 : b % 3 = 1 ∨ b % 3 = 2 := by omega
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> decide
        rw [v3Nat_eq_zero_of_mod_ne _ hab3, v3Nat_eq_zero_of_mod_ne _ ha3,
            v3Nat_eq_zero_of_mod_ne _ hb3]

private theorem v3Nat_pow3 (k : Nat) : v3Nat (3 ^ k) = k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    have hpow : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    have hpos : 0 < 3 ^ m := Nat.pow_pos (by decide)
    rw [hpow, v3Nat_mul_three _ hpos, ih]
    omega

private theorem pow3_dvd_of_le_v3Nat (k n : Nat) (hn : 0 < n) (hk : k ≤ v3Nat n) : 3 ^ k ∣ n := by
  induction k generalizing n with
  | zero => exact Nat.one_dvd n
  | succ m ih =>
    by_cases h3 : n % 3 = 0
    · have hn' : n = 3 * (n / 3) := by omega
      have hpos : 0 < n / 3 := by omega
      have hvn : v3Nat n = 1 + v3Nat (n / 3) := by
        have h1 := v3Nat_mul_three (n / 3) hpos
        rw [← hn'] at h1
        exact h1
      rw [hvn] at hk
      have hd := ih (n / 3) hpos (by omega)
      rcases hd with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      have hp : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
      calc n = 3 * (n / 3) := hn'
        _ = 3 * (3 ^ m * q) := congrArg (3 * ·) hq
        _ = 3 * 3 ^ m * q := (Nat.mul_assoc 3 (3 ^ m) q).symm
        _ = 3 ^ (m + 1) * q := congrArg (· * q) hp.symm
    · rw [v3Nat_eq_zero_of_mod_ne n h3] at hk
      omega

private theorem le_v3Nat_of_pow3_dvd (k n : Nat) (hn : 0 < n) (hd : 3 ^ k ∣ n) : k ≤ v3Nat n := by
  rcases hd with ⟨q, hq⟩
  have hq_pos : 0 < q := by
    by_cases h0 : q = 0
    · rw [h0, Nat.mul_zero] at hq; omega
    · omega
  have hp_pos : 0 < 3 ^ k := Nat.pow_pos (by decide)
  rw [hq, v3Nat_mul (3 ^ k) q hp_pos hq_pos, v3Nat_pow3]
  omega

private theorem nat_dvd_iff_int_dvd (m : Nat) (x : Int) : m ∣ x.natAbs ↔ (m : Int) ∣ x := by
  constructor
  · intro ⟨q, hq⟩
    cases x with
    | ofNat n =>
      refine ⟨(q : Int), ?_⟩
      have hn : n = m * q := hq
      have hcast : ((m * q : Nat) : Int) = (m : Int) * (q : Int) := Int.natCast_mul m q
      exact (congrArg (Int.ofNat) hn).trans hcast
    | negSucc n =>
      refine ⟨-(q : Int), ?_⟩
      have hn : n + 1 = m * q := hq
      have hcast : ((m * q : Nat) : Int) = (m : Int) * (q : Int) := Int.natCast_mul m q
      have hneg : Int.negSucc n = -(((n + 1 : Nat) : Int)) := rfl
      rw [hneg, hn, hcast, Int.mul_neg]
  · intro ⟨q, hq⟩
    refine ⟨q.natAbs, ?_⟩
    rw [hq, Int.natAbs_mul, Int.natAbs_natCast]

private theorem v3Nat_int_add_ge (k : Nat) (x y : Int)
    (hx : x ≠ 0 → k ≤ v3Nat x.natAbs) (hy : y ≠ 0 → k ≤ v3Nat y.natAbs)
    (hxy : x + y ≠ 0) : k ≤ v3Nat (x + y).natAbs := by
  have hd_x : ((3 ^ k : Nat) : Int) ∣ x := by
    by_cases hx0 : x = 0
    · rw [hx0]; exact Int.dvd_zero _
    · have hpos : 0 < x.natAbs := Int.natAbs_pos.mpr hx0
      exact (nat_dvd_iff_int_dvd (3 ^ k) x).mp (pow3_dvd_of_le_v3Nat k x.natAbs hpos (hx hx0))
  have hd_y : ((3 ^ k : Nat) : Int) ∣ y := by
    by_cases hy0 : y = 0
    · rw [hy0]; exact Int.dvd_zero _
    · have hpos : 0 < y.natAbs := Int.natAbs_pos.mpr hy0
      exact (nat_dvd_iff_int_dvd (3 ^ k) y).mp (pow3_dvd_of_le_v3Nat k y.natAbs hpos (hy hy0))
  have hd_xy : 3 ^ k ∣ (x + y).natAbs := (nat_dvd_iff_int_dvd (3 ^ k) (x + y)).mpr (Int.dvd_add hd_x hd_y)
  exact le_v3Nat_of_pow3_dvd k (x + y).natAbs (Int.natAbs_pos.mpr hxy) hd_xy

private def val3 (q : Rat) : Option Int :=
  if q.num = 0 then none
  else some ((v3Nat q.num.natAbs : Int) - (v3Nat q.den : Int))

private theorem val3_normalize (num : Int) (den : Nat) (hden : den ≠ 0) (hnum : num ≠ 0) :
    val3 (Rat.normalize num den hden) =
      some ((v3Nat num.natAbs : Int) - (v3Nat den : Int)) := by
  unfold Rat.normalize Rat.maybeNormalize val3
  by_cases hg1 : num.natAbs.gcd den = 1
  · simp only [hg1, ↓reduceDIte, hnum, ↓reduceIte]
  · simp only [hg1, ↓reduceDIte]
    let g := num.natAbs.gcd den
    have hg_dvd_num_nat : g ∣ num.natAbs := Nat.gcd_dvd_left num.natAbs den
    have hg_dvd_num : (g : Int) ∣ num := (nat_dvd_iff_int_dvd g num).mp hg_dvd_num_nat
    have hg_dvd_den : g ∣ den := Nat.gcd_dvd_right num.natAbs den
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right num.natAbs (Nat.pos_of_ne_zero hden)
    have hmul_num : num.divExact (g : Int) hg_dvd_num * (g : Int) = num :=
      Int.ediv_mul_cancel hg_dvd_num
    have hmul_den : den.divExact g hg_dvd_den * g = den :=
      Nat.div_mul_cancel hg_dvd_den
    have hqnum_ne : num.divExact (g : Int) hg_dvd_num ≠ 0 := by
      intro h0
      rw [h0, Int.zero_mul] at hmul_num
      exact hnum hmul_num.symm
    have hqden_pos : 0 < den.divExact g hg_dvd_den := by
      by_cases h0 : den.divExact g hg_dvd_den = 0
      · rw [h0, Nat.zero_mul] at hmul_den
        exact absurd hmul_den.symm hden
      · omega
    have hqnum_ne' : num.divExact (↑(num.natAbs.gcd den)) hg_dvd_num ≠ 0 := hqnum_ne
    rw [if_neg hqnum_ne']
    congr 1
    have hnum_abs : num.natAbs = (num.divExact (g : Int) hg_dvd_num).natAbs * g := by
      have h1 := congrArg Int.natAbs hmul_num.symm
      rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
      exact h1
    have hvnum : v3Nat num.natAbs =
        v3Nat (num.divExact (g : Int) hg_dvd_num).natAbs + v3Nat g := by
      have h := v3Nat_mul (num.divExact (g : Int) hg_dvd_num).natAbs g
        (Int.natAbs_pos.mpr hqnum_ne) hg_pos
      rw [← hnum_abs] at h
      exact h
    have hvden : v3Nat den = v3Nat (den.divExact g hg_dvd_den) + v3Nat g := by
      have h := v3Nat_mul (den.divExact g hg_dvd_den) g hqden_pos hg_pos
      rw [hmul_den] at h
      exact h
    dsimp only [g] at hvnum hvden
    omega

private def ratDVField : DVField where
  K := Rat
  zero := 0
  one := 1
  add := (· + ·)
  neg := (-·)
  mul := (· * ·)
  inv := (·⁻¹)
  add_assoc := Rat.add_assoc
  zero_add := Rat.zero_add
  add_comm := Rat.add_comm
  add_left_neg := Rat.neg_add_cancel
  mul_assoc := Rat.mul_assoc
  one_mul := Rat.one_mul
  mul_comm := Rat.mul_comm
  left_distrib := Rat.mul_add
  one_ne_zero := by decide
  mul_inv_cancel := Rat.mul_inv_cancel
  val := val3
  val_zero := rfl
  val_ne_zero := by
    intro a ha
    have hnum : a.num ≠ 0 := fun h0 => ha (Rat.num_eq_zero.mp h0)
    exact ⟨(v3Nat a.num.natAbs : Int) - (v3Nat a.den : Int), by unfold val3; simp [hnum]⟩
  val_mul := by
    intro a b ka kb ha hb
    have hna : a.num ≠ 0 := by
      intro h0; unfold val3 at ha; simp [h0] at ha
    have hnb : b.num ≠ 0 := by
      intro h0; unfold val3 at hb; simp [h0] at hb
    unfold val3 at ha hb
    simp only [hna, hnb, ↓reduceIte] at ha hb
    have hka : (v3Nat a.num.natAbs : Int) - (v3Nat a.den : Int) = ka := Option.some.inj ha
    have hkb : (v3Nat b.num.natAbs : Int) - (v3Nat b.den : Int) = kb := Option.some.inj hb
    rw [Rat.mul_def]
    have hmul_ne : a.num * b.num ≠ 0 := Int.mul_ne_zero hna hnb
    rw [val3_normalize _ _ _ hmul_ne]
    congr 1
    rw [Int.natAbs_mul,
        v3Nat_mul a.num.natAbs b.num.natAbs (Int.natAbs_pos.mpr hna) (Int.natAbs_pos.mpr hnb),
        v3Nat_mul a.den b.den a.den_pos b.den_pos]
    omega
  val_add_ge := by
    intro a b k ha hb kc hc
    rw [Rat.add_def] at hc
    by_cases hsum0 : a.num * (b.den : Int) + b.num * (a.den : Int) = 0
    · exfalso
      have hval0 : val3 (Rat.normalize (a.num * (b.den : Int) + b.num * (a.den : Int)) (a.den * b.den)
          (Nat.mul_ne_zero (Nat.ne_of_gt a.den_pos) (Nat.ne_of_gt b.den_pos))) = none := by
        rw [hsum0]
        have hnorm0 : (Rat.normalize 0 (a.den * b.den)
            (Nat.mul_ne_zero (Nat.ne_of_gt a.den_pos) (Nat.ne_of_gt b.den_pos))).num = 0 := by
          unfold Rat.normalize Rat.maybeNormalize
          split
          · rfl
          · exact Int.zero_ediv _
        unfold val3
        rw [if_pos hnorm0]
      rw [hval0] at hc
      cases hc
    · rw [val3_normalize _ _ _ hsum0] at hc
      have hkc : (v3Nat (a.num * (b.den : Int) + b.num * (a.den : Int)).natAbs : Int) -
          (v3Nat (a.den * b.den) : Int) = kc := Option.some.inj hc
      have hden_v : v3Nat (a.den * b.den) = v3Nat a.den + v3Nat b.den :=
        v3Nat_mul a.den b.den a.den_pos b.den_pos
      let target : Int := k + (v3Nat a.den : Int) + (v3Nat b.den : Int)
      by_cases ht0 : target ≤ 0
      · omega
      · let tNat : Nat := Int.toNat target
        have ht_eq : (tNat : Int) = target := Int.toNat_of_nonneg (by omega)
        have hle := v3Nat_int_add_ge tNat (a.num * (b.den : Int)) (b.num * (a.den : Int))
          (fun hx => by
            have hna : a.num ≠ 0 := fun h0 => hx (by rw [h0, Int.zero_mul])
            have hva := ha ((v3Nat a.num.natAbs : Int) - (v3Nat a.den : Int)) (by unfold val3; simp [hna])
            rw [Int.natAbs_mul, Int.natAbs_natCast,
                v3Nat_mul a.num.natAbs b.den (Int.natAbs_pos.mpr hna) b.den_pos]
            omega)
          (fun hy => by
            have hnb : b.num ≠ 0 := fun h0 => hy (by rw [h0, Int.zero_mul])
            have hvb := hb ((v3Nat b.num.natAbs : Int) - (v3Nat b.den : Int)) (by unfold val3; simp [hnb])
            rw [Int.natAbs_mul, Int.natAbs_natCast,
                v3Nat_mul b.num.natAbs a.den (Int.natAbs_pos.mpr hnb) a.den_pos]
            omega)
          hsum0
        omega
  val_neg := by
    intro a
    unfold val3
    rw [Rat.neg_num, Rat.neg_den, Int.natAbs_neg]
    by_cases h0 : a.num = 0
    · simp [h0]
    · have h0' : -a.num ≠ 0 := by omega
      simp [h0, h0']
  pi := (3 : Rat)
  val_pi := by decide
  val_two := by
    have h2 : (1 : Rat) + 1 = (2 : Rat) := by
      rw [Rat.add_def]
      rfl
    rw [h2]
    decide

private def concreteI2nStar (n : Nat) (hn : 1 ≤ n) : I2nStarCurve ratDVField where
  n := n
  n_pos := hn
  alpha := ratDVField.one
  beta := ratDVField.zero
  gamma := ratDVField.neg ratDVField.one
  r1 := ratDVField.one
  r2 := ratDVField.neg ratDVField.one
  val_alpha := by decide
  beta_int := vGe_zero ratDVField 0
  gamma_int := vGe_of_val ratDVField 0 0 (ratDVField.neg ratDVField.one) (by decide) (by omega)
  r1_int := vGe_of_val ratDVField 0 0 ratDVField.one (by decide) (by omega)
  r2_int := vGe_of_val ratDVField 0 0 (ratDVField.neg ratDVField.one) (by decide) (by omega)
  r1_ne_r2 := by
    change val3 ((1 : Rat) + (-(-(1 : Rat)))) = some 0
    have h2 : (1 : Rat) + (-(-(1 : Rat))) = (2 : Rat) := by
      rw [Rat.neg_neg, Rat.add_def]
      rfl
    rw [h2]
    decide
  quad_sum := by
    have h0 : ratDVField.add ratDVField.zero
        (ratDVField.mul ratDVField.one
          (ratDVField.add ratDVField.one (ratDVField.neg ratDVField.one))) =
        ratDVField.zero := by
      change (0 : Rat) + (1 : Rat) * ((1 : Rat) + (-(1 : Rat))) = (0 : Rat)
      rw [Rat.zero_add, Rat.one_mul, Rat.add_comm, Rat.neg_add_cancel]
    rw [h0]
    exact vGe_zero ratDVField 1
  quad_prod := by
    have h0 : fSub ratDVField (ratDVField.neg ratDVField.one)
        (ratDVField.mul (ratDVField.mul ratDVField.one ratDVField.one)
          (ratDVField.neg ratDVField.one)) =
        ratDVField.zero := by
      change (-(1 : Rat)) + (-(((1 : Rat) * (1 : Rat)) * (-(1 : Rat)))) = (0 : Rat)
      rw [Rat.one_mul, Rat.one_mul, Rat.neg_neg, Rat.neg_add_cancel]
    rw [h0]
    exact vGe_zero ratDVField 1

end OMA.S_mo_281090

theorem OMA.solution : type_of% @OMA.S_mo_281090.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.S_mo_281090.valuation_gap
  · exact OMA.S_mo_281090.near_comp_char
  · exact OMA.S_mo_281090.far_comp_char
  · exact OMA.S_mo_281090.inComp_exists_unique
  · exact fun F C =>
      ⟨trivial,
       OMA.S_mo_281090.negPt_inComp C,
       OMA.S_mo_281090.isSum_inComp C⟩
  · exact fun n hn => ⟨OMA.S_mo_281090.ratDVField, OMA.S_mo_281090.concreteI2nStar n hn, rfl⟩
