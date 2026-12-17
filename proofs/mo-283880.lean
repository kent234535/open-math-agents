import OMAStatements.S_mo_283880

open OMA.S_mo_283880

-- ============================================================
-- Part 1: General BaseField, Char2Ring & Milnor Symbol Identities
-- ============================================================

private lemma bf_add_zero {F : Type} (K : BaseField F) (a : F) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

private lemma bf_add_neg_cancel {F : Type} (K : BaseField F) (a : F) : K.add a (K.neg a) = K.zero := by
  rw [K.add_comm, K.neg_add_cancel]

private lemma bf_mul_one {F : Type} (K : BaseField F) (a : F) : K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

private lemma bf_mul_inv_cancel {F : Type} (K : BaseField F) (a : F) (ha : a ≠ K.zero) :
    K.mul a (K.inv a) = K.one := by
  rw [K.mul_comm, K.inv_mul_cancel a ha]

private lemma bf_add_left_cancel {F : Type} (K : BaseField F) (a b c : F)
    (h : K.add a b = K.add a c) : b = c := by
  have h1 := congrArg (K.add (K.neg a)) h
  rw [← K.add_assoc, K.neg_add_cancel, K.zero_add, ← K.add_assoc, K.neg_add_cancel, K.zero_add] at h1
  exact h1

private lemma bf_neg_unique {F : Type} (K : BaseField F) (a b : F)
    (h : K.add a b = K.zero) : b = K.neg a := by
  apply bf_add_left_cancel K a
  rw [h, bf_add_neg_cancel]

private lemma bf_mul_zero {F : Type} (K : BaseField F) (a : F) : K.mul a K.zero = K.zero := by
  apply bf_add_left_cancel K (K.mul a K.zero)
  rw [← K.left_distrib, K.zero_add, bf_add_zero]

private lemma bf_zero_mul {F : Type} (K : BaseField F) (a : F) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, bf_mul_zero]

private lemma bf_mul_neg {F : Type} (K : BaseField F) (a b : F) :
    K.mul a (K.neg b) = K.neg (K.mul a b) := by
  apply bf_neg_unique K (K.mul a b)
  rw [← K.left_distrib, bf_add_neg_cancel, bf_mul_zero]

private lemma bf_neg_mul {F : Type} (K : BaseField F) (a b : F) :
    K.mul (K.neg a) b = K.neg (K.mul a b) := by
  rw [K.mul_comm, bf_mul_neg, K.mul_comm]

private lemma bf_neg_neg {F : Type} (K : BaseField F) (a : F) : K.neg (K.neg a) = a :=
  (bf_neg_unique K (K.neg a) a (K.neg_add_cancel a)).symm

private lemma bf_neg_one_mul {F : Type} (K : BaseField F) (a : F) :
    K.mul (K.neg K.one) a = K.neg a := by
  rw [bf_neg_mul, K.one_mul]

private lemma bf_mul_ne_zero {F : Type} (K : BaseField F) (a b : F)
    (ha : a ≠ K.zero) (hb : b ≠ K.zero) : K.mul a b ≠ K.zero := by
  intro hab
  have h1 := congrArg (K.mul (K.inv a)) hab
  rw [← K.mul_assoc, K.inv_mul_cancel a ha, K.one_mul, bf_mul_zero] at h1
  exact hb h1

private lemma bf_inv_ne_zero {F : Type} (K : BaseField F) (a : F) (ha : a ≠ K.zero) :
    K.inv a ≠ K.zero := by
  intro hinv
  have h1 := K.inv_mul_cancel a ha
  rw [hinv, bf_zero_mul] at h1
  exact K.zero_ne_one h1

private lemma bf_neg_ne_zero {F : Type} (K : BaseField F) (a : F) (ha : a ≠ K.zero) :
    K.neg a ≠ K.zero := by
  intro hneg
  have h1 := bf_neg_neg K a
  rw [hneg] at h1
  have h0 : K.neg K.zero = K.zero := (bf_neg_unique K K.zero K.zero (K.zero_add K.zero)).symm
  rw [h0] at h1
  exact ha h1.symm

private lemma bf_one_ne_zero {F : Type} (K : BaseField F) : K.one ≠ K.zero :=
  Ne.symm K.zero_ne_one

private lemma c2_add_zero {A : Type} (R : Char2Ring A) (x : A) : R.add x R.zero = x := by
  rw [R.add_comm, R.zero_add]

private lemma c2_add_left_comm {A : Type} (R : Char2Ring A) (x y z : A) :
    R.add x (R.add y z) = R.add y (R.add x z) := by
  rw [← R.add_assoc, R.add_comm x y, R.add_assoc]

private lemma c2_add_left_cancel {A : Type} (R : Char2Ring A) (x y z : A)
    (h : R.add x y = R.add x z) : y = z := by
  have h1 := congrArg (R.add x) h
  rw [← R.add_assoc, R.add_self, R.zero_add, ← R.add_assoc, R.add_self, R.zero_add] at h1
  exact h1

private lemma c2_eq_of_add_eq_zero {A : Type} (R : Char2Ring A) (x y : A)
    (h : R.add x y = R.zero) : x = y := by
  have h1 := congrArg (R.add y) h
  rw [← R.add_assoc, R.add_comm y x, R.add_assoc, R.add_self, c2_add_zero, c2_add_zero] at h1
  exact h1

private lemma c2_zero_mul {A : Type} (R : Char2Ring A) (x : A) : R.mul R.zero x = R.zero := by
  apply c2_add_left_cancel R (R.mul R.zero x)
  rw [← R.right_distrib, R.zero_add, c2_add_zero]

private lemma milnor_sym_one {F A : Type} (K : BaseField F) (R : Char2Ring A)
    (M : MilnorSymbol K R) : M.sym K.one = R.zero := by
  have h := M.sym_mul K.one K.one (bf_one_ne_zero K) (bf_one_ne_zero K)
  rw [K.one_mul, R.add_self] at h
  exact h

private lemma milnor_sym_sq {F A : Type} (K : BaseField F) (R : Char2Ring A)
    (M : MilnorSymbol K R) (c : F) (hc : c ≠ K.zero) : M.sym (K.mul c c) = R.zero := by
  rw [M.sym_mul c c hc hc, R.add_self]

private lemma milnor_sym_inv {F A : Type} (K : BaseField F) (R : Char2Ring A)
    (M : MilnorSymbol K R) (a : F) (ha : a ≠ K.zero) : M.sym (K.inv a) = M.sym a := by
  have h := M.sym_mul (K.inv a) a (bf_inv_ne_zero K a ha) ha
  rw [K.inv_mul_cancel a ha, milnor_sym_one K R M] at h
  exact c2_eq_of_add_eq_zero R (M.sym (K.inv a)) (M.sym a) h.symm

private lemma milnor_sym_neg {F A : Type} (K : BaseField F) (R : Char2Ring A)
    (M : MilnorSymbol K R) (a : F) (ha : a ≠ K.zero) :
    M.sym (K.neg a) = R.add (M.sym (K.neg K.one)) (M.sym a) := by
  rw [← bf_neg_one_mul K a, M.sym_mul (K.neg K.one) a (bf_neg_ne_zero K K.one (bf_one_ne_zero K)) ha]

private lemma milnor_sym_mul_neg {F A : Type} (K : BaseField F) (R : Char2Ring A)
    (M : MilnorSymbol K R) (a : F) (ha : a ≠ K.zero) :
    R.mul (M.sym a) (M.sym (K.neg a)) = R.zero := by
  by_cases ha1 : a = K.one
  · subst ha1
    rw [milnor_sym_one K R M, c2_zero_mul]
  · have hinv_ne0 : K.inv a ≠ K.zero := bf_inv_ne_zero K a ha
    have hinv_ne1 : K.inv a ≠ K.one := by
      intro hinv1
      have h1 := K.inv_mul_cancel a ha
      rw [hinv1, K.one_mul] at h1
      exact ha1 h1
    have hsub_ne0 : K.add K.one (K.neg (K.inv a)) ≠ K.zero := by
      intro h0
      have h1 := bf_neg_unique K K.one (K.neg (K.inv a)) h0
      have h2 := congrArg K.neg h1
      rw [bf_neg_neg, bf_neg_neg] at h2
      exact hinv_ne1 h2
    have hfactor : K.add K.one (K.neg a) =
        K.mul (K.neg a) (K.add K.one (K.neg (K.inv a))) := by
      rw [K.left_distrib, bf_mul_one, bf_mul_neg, bf_neg_mul, bf_neg_neg,
          bf_mul_inv_cancel K a ha, K.add_comm]
    have hst1 := M.steinberg a ha ha1
    have hst2 := M.steinberg (K.inv a) hinv_ne0 hinv_ne1
    rw [milnor_sym_inv K R M a ha] at hst2
    rw [hfactor, M.sym_mul (K.neg a) (K.add K.one (K.neg (K.inv a)))
          (bf_neg_ne_zero K a ha) hsub_ne0,
        R.left_distrib, hst2, c2_add_zero] at hst1
    exact hst1

private lemma milnor_sym_sq_eq_neg_one {F A : Type} (K : BaseField F) (R : Char2Ring A)
    (M : MilnorSymbol K R) (a : F) (ha : a ≠ K.zero) :
    R.mul (M.sym a) (M.sym a) = R.mul (M.sym a) (M.sym (K.neg K.one)) := by
  have h := milnor_sym_mul_neg K R M a ha
  rw [milnor_sym_neg K R M a ha, R.left_distrib, R.add_comm] at h
  exact c2_eq_of_add_eq_zero R _ _ h

private lemma milnor_sym_comm {F A : Type} (K : BaseField F) (R : Char2Ring A)
    (M : MilnorSymbol K R) (a b : F) (ha : a ≠ K.zero) (hb : b ≠ K.zero) :
    R.mul (M.sym a) (M.sym b) = R.mul (M.sym b) (M.sym a) := by
  have hab : K.mul a b ≠ K.zero := bf_mul_ne_zero K a b ha hb
  have h := milnor_sym_mul_neg K R M (K.mul a b) hab
  rw [M.sym_mul a b ha hb, milnor_sym_neg K R M (K.mul a b) hab, M.sym_mul a b ha hb] at h
  rw [← R.add_assoc, R.right_distrib, R.left_distrib, R.left_distrib,
      R.left_distrib, R.left_distrib] at h
  have ha0 : R.add (R.mul (M.sym a) (M.sym (K.neg K.one))) (R.mul (M.sym a) (M.sym a)) = R.zero := by
    rw [← milnor_sym_sq_eq_neg_one K R M a ha, R.add_self]
  have hb0 : R.add (R.mul (M.sym b) (M.sym (K.neg K.one))) (R.mul (M.sym b) (M.sym b)) = R.zero := by
    rw [← milnor_sym_sq_eq_neg_one K R M b hb, R.add_self]
  rw [ha0, R.zero_add, R.add_assoc (R.mul (M.sym b) (M.sym (K.neg K.one))),
      R.add_comm (R.mul (M.sym b) (M.sym a)) (R.mul (M.sym b) (M.sym b)),
      ← R.add_assoc (R.mul (M.sym b) (M.sym (K.neg K.one))), hb0, R.zero_add] at h
  exact c2_eq_of_add_eq_zero R _ _ h

private lemma milnor_binary_sum {F A : Type} (K : BaseField F) (R : Char2Ring A)
    (M : MilnorSymbol K R) (a b : F) (ha : a ≠ K.zero) (hb : b ≠ K.zero)
    (hab : K.add a b ≠ K.zero) :
    R.mul (M.sym a) (M.sym b) =
      R.mul (M.sym (K.add a b)) (M.sym (K.mul (K.mul a b) (K.add a b))) := by
  let c := K.add a b
  have hc : c ≠ K.zero := hab
  have hcinv : K.inv c ≠ K.zero := bf_inv_ne_zero K c hc
  let u := K.mul a (K.inv c)
  let v := K.mul b (K.inv c)
  have hu0 : u ≠ K.zero := bf_mul_ne_zero K a (K.inv c) ha hcinv
  have hu1 : u ≠ K.one := by
    intro h1
    have hmul := congrArg (fun x => K.mul x c) h1
    dsimp only [u] at hmul
    rw [K.mul_assoc, K.inv_mul_cancel c hc, bf_mul_one, K.one_mul] at hmul
    have hcancel := bf_add_left_cancel K a K.zero b (by rw [bf_add_zero]; exact hmul)
    exact hb hcancel.symm
  have h1sub : K.add K.one (K.neg u) = v := by
    have hsum : K.add u v = K.one := by
      dsimp only [u, v]
      rw [K.mul_comm a, K.mul_comm b, ← K.left_distrib, K.inv_mul_cancel c hc]
    have h2 := congrArg (K.add (K.neg u)) hsum
    rw [← K.add_assoc, K.neg_add_cancel, K.zero_add, K.add_comm] at h2
    exact h2.symm
  have hst := M.steinberg u hu0 hu1
  rw [h1sub] at hst
  have hsu : M.sym u = R.add (M.sym a) (M.sym c) := by
    dsimp only [u]
    rw [M.sym_mul a (K.inv c) ha hcinv, milnor_sym_inv K R M c hc]
  have hsv : M.sym v = R.add (M.sym b) (M.sym c) := by
    dsimp only [v]
    rw [M.sym_mul b (K.inv c) hb hcinv, milnor_sym_inv K R M c hc]
  rw [hsu, hsv, R.right_distrib, R.left_distrib, R.left_distrib] at hst
  rw [milnor_sym_comm K R M a c ha hc, R.add_assoc, ← R.left_distrib, ← R.left_distrib,
      ← R.add_assoc (M.sym a)] at hst
  have hprod : M.sym (K.mul (K.mul a b) c) = R.add (R.add (M.sym a) (M.sym b)) (M.sym c) := by
    rw [M.sym_mul (K.mul a b) c (bf_mul_ne_zero K a b ha hb) hc, M.sym_mul a b ha hb]
  rw [← hprod] at hst
  exact c2_eq_of_add_eq_zero R _ _ hst

-- ============================================================
-- Part 2: Total Stiefel-Whitney Class, WittIso Invariance & Pfister Forms
-- ============================================================

private lemma totalSW_append {F A : Type} (K : BaseField F) (R : Char2Ring A)
    (M : MilnorSymbol K R) (q₁ q₂ : List F) :
    totalSW K R M (q₁ ++ q₂) = R.mul (totalSW K R M q₁) (totalSW K R M q₂) := by
  induction q₁ with
  | nil =>
    simp only [List.nil_append, totalSW, R.one_mul]
  | cons a qs ih =>
    simp only [List.cons_append, totalSW]
    rw [ih, R.mul_assoc]

private lemma totalSW_wittIso {F A : Type} (K : BaseField F) (R : Char2Ring A)
    (M : MilnorSymbol K R) {q₁ q₂ : List F} (h : WittIso K q₁ q₂) :
    totalSW K R M q₁ = totalSW K R M q₂ := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | congr_append _ _ ih1 ih2 =>
    rw [totalSW_append, totalSW_append, ih1, ih2]
  | scale c a hc ha =>
    simp only [totalSW, R.mul_one]
    rw [M.sym_mul (K.mul c c) a (bf_mul_ne_zero K c c hc hc) ha,
        milnor_sym_sq K R M c hc, R.zero_add]
  | swap a b ha hb =>
    simp only [totalSW, R.mul_one, R.right_distrib, R.left_distrib, R.one_mul]
    rw [milnor_sym_comm K R M a b ha hb,
        R.add_assoc R.one (M.sym b), R.add_assoc R.one (M.sym a),
        c2_add_left_comm R (M.sym b) (M.sym a)]
  | binary a b ha hb hab =>
    let c := K.add a b
    let d := K.mul (K.mul a b) c
    simp only [totalSW, R.mul_one, R.right_distrib, R.left_distrib, R.one_mul]
    have hsum : R.add (M.sym d) (M.sym c) = R.add (M.sym b) (M.sym a) := by
      dsimp only [d]
      rw [M.sym_mul (K.mul a b) c (bf_mul_ne_zero K a b ha hb) hab, M.sym_mul a b ha hb,
          R.add_assoc, R.add_self, c2_add_zero, R.add_comm]
    have hmul : R.mul (M.sym a) (M.sym b) = R.mul (M.sym c) (M.sym d) :=
      milnor_binary_sum K R M a b ha hb hab
    rw [R.add_assoc R.one (M.sym b), R.add_assoc R.one (M.sym d),
        ← R.add_assoc (M.sym b) (M.sym a), ← R.add_assoc (M.sym d) (M.sym c),
        hsum, hmul]

private lemma totalSW_pfister2 {F A : Type} (K : BaseField F) (R : Char2Ring A)
    (M : MilnorSymbol K R) (a b : F) (ha : a ≠ K.zero) (hb : b ≠ K.zero) :
    totalSW K R M [K.one, K.neg a, K.neg b, K.mul a b] =
      R.add R.one (R.add (R.mul (M.sym a) (M.sym b))
        (R.mul (M.sym (K.neg K.one)) (M.sym (K.neg K.one)))) := by
  let u := M.sym (K.neg K.one)
  let sa := M.sym a
  let sb := M.sym b
  let x := R.add u sa
  let y := R.add u sb
  let z := R.add sa sb
  have h1 : M.sym K.one = R.zero := milnor_sym_one K R M
  have hna : M.sym (K.neg a) = x := milnor_sym_neg K R M a ha
  have hnb : M.sym (K.neg b) = y := milnor_sym_neg K R M b hb
  have hab : M.sym (K.mul a b) = z := M.sym_mul a b ha hb
  have hxy : R.add x y = z := by
    dsimp only [x, y, z]
    rw [R.add_assoc, c2_add_left_comm R sa u sb, ← R.add_assoc, R.add_self, R.zero_add]
  have hcomm_ua : R.mul u sa = R.mul sa u :=
    milnor_sym_comm K R M (K.neg K.one) a (bf_neg_ne_zero K K.one (bf_one_ne_zero K)) ha
  have hsq_x : R.mul x x = R.mul x u := by
    rw [← hna]
    exact milnor_sym_sq_eq_neg_one K R M (K.neg a) (bf_neg_ne_zero K a ha)
  have hsq_y : R.mul y y = R.mul y u := by
    rw [← hnb]
    exact milnor_sym_sq_eq_neg_one K R M (K.neg b) (bf_neg_ne_zero K b hb)
  have hcomm_xy : R.mul x y = R.mul y x := by
    rw [← hna, ← hnb]
    exact milnor_sym_comm K R M (K.neg a) (K.neg b)
      (bf_neg_ne_zero K a ha) (bf_neg_ne_zero K b hb)
  have hcomm_xu : R.mul x u = R.mul u x := by
    rw [← hna]
    exact milnor_sym_comm K R M (K.neg a) (K.neg K.one)
      (bf_neg_ne_zero K a ha) (bf_neg_ne_zero K K.one (bf_one_ne_zero K))
  have hcomm_yu : R.mul y u = R.mul u y := by
    rw [← hnb]
    exact milnor_sym_comm K R M (K.neg b) (K.neg K.one)
      (bf_neg_ne_zero K b hb) (bf_neg_ne_zero K K.one (bf_one_ne_zero K))
  -- Expand totalSW [1, -a, -b, ab] = (1 + x)(1 + y)(1 + (x + y))
  simp only [totalSW, R.mul_one, h1, c2_add_zero, R.one_mul, hna, hnb, hab]
  rw [← hxy]
  -- (1 + y)(1 + (x + y)) = 1 + x + y*x + y^2
  have hstep1 : R.mul (R.add R.one y) (R.add R.one (R.add x y)) =
      R.add (R.add R.one x) (R.add (R.mul y x) (R.mul y y)) := by
    simp only [R.right_distrib, R.left_distrib, R.one_mul, R.mul_one]
    rw [← R.add_assoc (R.add R.one (R.add x y)) y,
        R.add_assoc R.one (R.add x y) y, R.add_assoc x y y, R.add_self, c2_add_zero]
  rw [hstep1]
  -- (1 + x) * ((1 + x) + (yx + y^2)) = (1 + x)(1 + x) + (1 + x)(yx + y^2)
  rw [R.left_distrib]
  have h1xsq : R.mul (R.add R.one x) (R.add R.one x) = R.add R.one (R.mul x x) := by
    simp only [R.right_distrib, R.left_distrib, R.one_mul, R.mul_one]
    rw [R.add_assoc R.one x, ← R.add_assoc x x, R.add_self, R.zero_add]
  rw [h1xsq, R.right_distrib R.one x (R.add (R.mul y x) (R.mul y y)), R.one_mul,
      R.left_distrib x (R.mul y x) (R.mul y y)]
  -- x * (y * x) = x * (x * y) = (x * x) * y = (x * u) * y = (u * x) * y = u * (x * y)
  have hxyx : R.mul x (R.mul y x) = R.mul u (R.mul x y) := by
    rw [← hcomm_xy, ← R.mul_assoc, hsq_x, hcomm_xu, R.mul_assoc]
  -- x * (y * y) = x * (u * y) = (x * u) * y = (u * x) * y = u * (x * y)
  have hxyy : R.mul x (R.mul y y) = R.mul u (R.mul x y) := by
    rw [hsq_y, hcomm_yu, ← R.mul_assoc, hcomm_xu, R.mul_assoc]
  rw [hxyx, hxyy, R.add_self, c2_add_zero]
  -- Now LHS is (1 + x^2) + (y*x + y^2) = 1 + (x^2 + y^2 + x*y)
  rw [R.add_assoc, ← hcomm_xy, R.add_comm (R.mul x y) (R.mul y y),
      ← R.add_assoc (R.mul x x) (R.mul y y)]
  -- Compute x^2 + y^2 + x*y = sa*sb + u*u
  have hmain : R.add (R.add (R.mul x x) (R.mul y y)) (R.mul x y) =
      R.add (R.mul sa sb) (R.mul u u) := by
    have hx2y2 : R.add (R.mul x x) (R.mul y y) = R.add (R.mul u sa) (R.mul u sb) := by
      rw [hsq_x, hsq_y, hcomm_xu, hcomm_yu, ← R.left_distrib, hxy, R.left_distrib]
    have hxy_exp : R.mul x y =
        R.add (R.add (R.mul u u) (R.mul u sb)) (R.add (R.mul u sa) (R.mul sa sb)) := by
      dsimp only [x, y]
      rw [R.right_distrib, R.left_distrib, R.left_distrib, hcomm_ua]
    rw [hx2y2, hxy_exp]
    rw [R.add_comm (R.mul u u) (R.mul u sb),
        R.add_assoc (R.mul u sa) (R.mul u sb),
        R.add_assoc (R.mul u sb) (R.mul u u),
        ← R.add_assoc (R.mul u sb) (R.mul u sb), R.add_self, R.zero_add,
        c2_add_left_comm R (R.mul u sa) (R.mul u u),
        ← R.add_assoc (R.mul u sa) (R.mul u sa), R.add_self, R.zero_add,
        R.add_comm]
  rw [hmain]

-- ============================================================
-- Part 3: Real Sign Milnor Symbol on Rat & Non-Isometries
-- ============================================================

private lemma rat_normalize_cross (n : Int) (d : Nat) (hd : d ≠ 0) :
    (Rat.normalize n d hd).num * (d : Int) = n * ((Rat.normalize n d hd).den : Int) := by
  have hg_dvd_n : (n.natAbs.gcd d : Int) ∣ n := by
    have h1 : n.natAbs.gcd d ∣ n.natAbs := Nat.gcd_dvd_left n.natAbs d
    rcases h1 with ⟨k, hk⟩
    have h2 : (n.natAbs : Int) = (n.natAbs.gcd d : Int) * (k : Int) := by
      exact_mod_cast hk
    by_cases hn : 0 ≤ n
    · refine ⟨(k : Int), ?_⟩
      have habs : (n.natAbs : Int) = n := Int.natAbs_of_nonneg hn
      omega
    · refine ⟨-(k : Int), ?_⟩
      have habs : (n.natAbs : Int) = -n := by omega
      have hmul : (n.natAbs.gcd d : Int) * -(k : Int) = -((n.natAbs.gcd d : Int) * (k : Int)) := by
        exact Int.mul_neg _ _
      omega
  have hg_dvd_d : n.natAbs.gcd d ∣ d := Nat.gcd_dvd_right n.natAbs d
  unfold Rat.normalize Rat.maybeNormalize
  split
  · rfl
  · dsimp only
    rw [Int.divExact_eq_ediv, Nat.divExact_eq_div]
    have hmul_n : n / (n.natAbs.gcd d : Int) * (n.natAbs.gcd d : Int) = n :=
      Int.ediv_mul_cancel hg_dvd_n
    have hmul_d : d / n.natAbs.gcd d * n.natAbs.gcd d = d :=
      Nat.div_mul_cancel hg_dvd_d
    have hmul_d_int : ((d / n.natAbs.gcd d : Nat) : Int) * (n.natAbs.gcd d : Int) = (d : Int) := by
      exact_mod_cast hmul_d
    calc n / (n.natAbs.gcd d : Int) * (d : Int)
        = n / (n.natAbs.gcd d : Int) * (((d / n.natAbs.gcd d : Nat) : Int) * (n.natAbs.gcd d : Int)) := by
            rw [hmul_d_int]
      _ = n / (n.natAbs.gcd d : Int) * ((n.natAbs.gcd d : Int) * ((d / n.natAbs.gcd d : Nat) : Int)) := by
            rw [Int.mul_comm ((d / n.natAbs.gcd d : Nat) : Int) (n.natAbs.gcd d : Int)]
      _ = (n / (n.natAbs.gcd d : Int) * (n.natAbs.gcd d : Int)) * ((d / n.natAbs.gcd d : Nat) : Int) := by
            rw [← Int.mul_assoc]
      _ = n * ((d / n.natAbs.gcd d : Nat) : Int) := by
            rw [hmul_n]

private lemma rat_mul_cross (a b : Rat) :
    (a * b).num * ((a.den * b.den : Nat) : Int) = (a.num * b.num) * ((a * b).den : Int) := by
  have hdef := Rat.mul_def a b
  rw [hdef]
  exact rat_normalize_cross (a.num * b.num) (a.den * b.den) (Nat.mul_ne_zero a.den_nz b.den_nz)

private lemma rat_one_sub_cross (a : Rat) :
    (1 + (-a)).num * (a.den : Int) = ((a.den : Int) - a.num) * ((1 + (-a)).den : Int) := by
  have hdef := Rat.add_def (1 : Rat) (-a)
  have h1num : (1 : Rat).num = 1 := rfl
  have h1den : (1 : Rat).den = 1 := rfl
  have hcross := rat_normalize_cross
    ((1 : Rat).num * ((-a).den : Int) + (-a).num * ((1 : Rat).den : Int))
    ((1 : Rat).den * (-a).den)
    (Nat.mul_ne_zero (1 : Rat).den_nz (-a).den_nz)
  rw [← hdef] at hcross
  have h1cast : ((1 : Nat) : Int) = 1 := rfl
  rw [h1num, h1den, Rat.neg_num, Rat.neg_den, Nat.one_mul, Int.one_mul, h1cast, Int.mul_one] at hcross
  have hsub : (a.den : Int) + -a.num = (a.den : Int) - a.num := by omega
  rw [hsub] at hcross
  exact hcross

private lemma int_lt_zero_of_cross {x y : Int} {dx dy : Nat}
    (hdx : 0 < dx) (hdy : 0 < dy) (h : x * (dy : Int) = y * (dx : Int)) :
    (x < 0) ↔ (y < 0) := by
  constructor
  · intro hx
    have h1 : x * (dy : Int) < 0 := Int.mul_neg_of_neg_of_pos hx (by omega)
    rw [h] at h1
    by_cases hy : y < 0
    · exact hy
    · exfalso
      have h2 : 0 ≤ y * (dx : Int) := Int.mul_nonneg (by omega) (by omega)
      omega
  · intro hy
    have h1 : y * (dx : Int) < 0 := Int.mul_neg_of_neg_of_pos hy (by omega)
    rw [← h] at h1
    by_cases hx : x < 0
    · exact hx
    · exfalso
      have h2 : 0 ≤ x * (dy : Int) := Int.mul_nonneg (by omega) (by omega)
      omega

private lemma realSignSym_mul (a b : Rat) (ha : a ≠ 0) (hb : b ≠ 0) :
    realSignSym (a * b) = f2pAdd (realSignSym a) (realSignSym b) := by
  unfold realSignSym f2pAdd
  simp only [Bool.false_xor, F2Poly4.mk.injEq, true_and, and_true]
  have hcross := rat_mul_cross a b
  have hiff := int_lt_zero_of_cross (a * b).den_pos (Nat.mul_pos a.den_pos b.den_pos) hcross
  have han : a.num ≠ 0 := fun h => ha (Rat.num_eq_zero.mp h)
  have hbn : b.num ≠ 0 := fun h => hb (Rat.num_eq_zero.mp h)
  by_cases ha' : a.num < 0 <;> by_cases hb' : b.num < 0
  · have hpos : 0 < a.num * b.num := Int.mul_pos_of_neg_of_neg ha' hb'
    have hnot : ¬ (a * b).num < 0 := by intro hlt; have := hiff.mp hlt; omega
    simp [ha', hb', hnot]
  · have hneg : a.num * b.num < 0 := Int.mul_neg_of_neg_of_pos ha' (by omega)
    have hlt : (a * b).num < 0 := hiff.mpr hneg
    simp [ha', hb', hlt]
  · have hneg : a.num * b.num < 0 := Int.mul_neg_of_pos_of_neg (by omega) hb'
    have hlt : (a * b).num < 0 := hiff.mpr hneg
    simp [ha', hb', hlt]
  · have hpos : 0 < a.num * b.num := Int.mul_pos (by omega) (by omega)
    have hnot : ¬ (a * b).num < 0 := by intro hlt; have := hiff.mp hlt; omega
    simp [ha', hb', hnot]

private lemma realSignSym_steinberg (a : Rat) (_ha0 : a ≠ 0) (_ha1 : a ≠ 1) :
    f2pMul (realSignSym a) (realSignSym (1 + (-a))) = realKRing.zero := by
  unfold realSignSym f2pMul realKRing
  simp only [Bool.false_and, Bool.and_false, Bool.false_xor, Bool.xor_false, F2Poly4.mk.injEq,
             true_and, and_true]
  by_cases ha : a.num < 0
  · have hcross := rat_one_sub_cross a
    have hiff := int_lt_zero_of_cross (1 + (-a)).den_pos a.den_pos hcross
    have hpos : ¬ ((a.den : Int) - a.num < 0) := by
      have hd := a.den_pos
      omega
    have hnot : ¬ (1 + (-a)).num < 0 := fun h => hpos (hiff.mp h)
    simp [ha, hnot]
  · simp [ha]

private def realMilnor : MilnorSymbol ratField realKRing where
  sym := realSignSym
  sym_mul := realSignSym_mul
  steinberg := realSignSym_steinberg

-- ============================================================
-- Part 4: 11-Adic Milnor Symbol on Rat & Non-Isometries
-- ============================================================

private lemma v11_spec (n : Nat) : n = 11 ^ (v11Nat n) * part11Nat n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [v11Nat, part11Nat]
    | succ m =>
      unfold v11Nat part11Nat
      by_cases h11 : (m + 1) % 11 = 0
      · simp only [h11, ↓reduceIte]
        have hlt : (m + 1) / 11 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
        have hsub := ih ((m + 1) / 11) hlt
        have hdiv : m + 1 = 11 * ((m + 1) / 11) := by omega
        rw [Nat.add_comm 1, Nat.pow_succ', Nat.mul_assoc, ← hsub]
        exact hdiv
      · simp only [h11, ↓reduceIte, Nat.pow_zero, Nat.one_mul]

private lemma part11_ndvd (n : Nat) (hn : n ≠ 0) : part11Nat n % 11 ≠ 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => exact absurd rfl hn
    | succ m =>
      unfold part11Nat
      by_cases h11 : (m + 1) % 11 = 0
      · simp only [h11, ↓reduceIte]
        have hlt : (m + 1) / 11 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
        have hnz : (m + 1) / 11 ≠ 0 := by omega
        exact ih ((m + 1) / 11) hlt hnz
      · simp only [h11, ↓reduceIte]
        exact h11

private lemma prime11_mul_ndvd (a b : Nat) (ha : a % 11 ≠ 0) (hb : b % 11 ≠ 0) :
    (a * b) % 11 ≠ 0 := by
  rw [Nat.mul_mod]
  have ha_lt : a % 11 < 11 := Nat.mod_lt a (by decide)
  have hb_lt : b % 11 < 11 := Nat.mod_lt b (by decide)
  have hcheck : ∀ x y : Fin 11, x.val ≠ 0 → y.val ≠ 0 → (x.val * y.val) % 11 ≠ 0 := by decide
  exact hcheck ⟨a % 11, ha_lt⟩ ⟨b % 11, hb_lt⟩ ha hb

private lemma v11_part11_unique (k₁ k₂ u₁ u₂ : Nat)
    (hu₁ : u₁ % 11 ≠ 0) (hu₂ : u₂ % 11 ≠ 0)
    (heq : 11 ^ k₁ * u₁ = 11 ^ k₂ * u₂) : k₁ = k₂ ∧ u₁ = u₂ := by
  induction k₁ generalizing k₂ with
  | zero =>
    cases k₂ with
    | zero =>
      simp only [Nat.pow_zero, Nat.one_mul] at heq
      exact ⟨rfl, heq⟩
    | succ k₂' =>
      exfalso
      simp only [Nat.pow_zero, Nat.one_mul, Nat.pow_succ', Nat.mul_assoc] at heq
      have hmod : u₁ % 11 = 0 := by rw [heq]; omega
      exact hu₁ hmod
  | succ k₁' ih =>
    cases k₂ with
    | zero =>
      exfalso
      simp only [Nat.pow_zero, Nat.one_mul, Nat.pow_succ', Nat.mul_assoc] at heq
      have hmod : u₂ % 11 = 0 := by rw [← heq]; omega
      exact hu₂ hmod
    | succ k₂' =>
      simp only [Nat.pow_succ', Nat.mul_assoc] at heq
      have hcancel : 11 ^ k₁' * u₁ = 11 ^ k₂' * u₂ := Nat.eq_of_mul_eq_mul_left (by decide) heq
      rcases ih k₂' hcancel with ⟨hk, hu⟩
      exact ⟨congrArg Nat.succ hk, hu⟩

private lemma v11_mul (a b : Nat) (ha : a ≠ 0) (hb : b ≠ 0) :
    v11Nat (a * b) = v11Nat a + v11Nat b ∧ part11Nat (a * b) = part11Nat a * part11Nat b := by
  have hab : a * b ≠ 0 := Nat.mul_ne_zero ha hb
  have heq : 11 ^ (v11Nat (a * b)) * part11Nat (a * b) =
      11 ^ (v11Nat a + v11Nat b) * (part11Nat a * part11Nat b) := by
    rw [← v11_spec (a * b), Nat.pow_add]
    calc a * b = (11 ^ v11Nat a * part11Nat a) * (11 ^ v11Nat b * part11Nat b) := by
            rw [← v11_spec a, ← v11_spec b]
      _ = 11 ^ v11Nat a * (part11Nat a * (11 ^ v11Nat b * part11Nat b)) := by rw [Nat.mul_assoc]
      _ = 11 ^ v11Nat a * (11 ^ v11Nat b * (part11Nat a * part11Nat b)) := by
            rw [← Nat.mul_assoc (part11Nat a), Nat.mul_comm (part11Nat a), Nat.mul_assoc]
      _ = 11 ^ v11Nat a * 11 ^ v11Nat b * (part11Nat a * part11Nat b) := by rw [Nat.mul_assoc]
  exact v11_part11_unique _ _ _ _
    (part11_ndvd (a * b) hab)
    (prime11_mul_ndvd _ _ (part11_ndvd a ha) (part11_ndvd b hb))
    heq

private lemma isNonSq11_mod (m : Nat) : isNonSq11 (m % 11) = isNonSq11 m := by
  unfold isNonSq11
  rw [Nat.mod_mod]

private lemma isNonSq11_mul (a b : Nat) (ha : a % 11 ≠ 0) (hb : b % 11 ≠ 0) :
    isNonSq11 (a * b) = xor (isNonSq11 a) (isNonSq11 b) := by
  rw [← isNonSq11_mod (a * b), Nat.mul_mod, ← isNonSq11_mod a, ← isNonSq11_mod b]
  have ha_lt : a % 11 < 11 := Nat.mod_lt a (by decide)
  have hb_lt : b % 11 < 11 := Nat.mod_lt b (by decide)
  have hcheck : ∀ x y : Fin 11, x.val ≠ 0 → y.val ≠ 0 →
      isNonSq11 ((x.val * y.val) % 11) = xor (isNonSq11 x.val) (isNonSq11 y.val) := by decide
  exact hcheck ⟨a % 11, ha_lt⟩ ⟨b % 11, hb_lt⟩ ha hb

private lemma q11Sym_of_cross (r : Rat) (n : Int) (d : Nat)
    (hn : n ≠ 0) (hd : 0 < d) (hcross : r.num * (d : Int) = n * (r.den : Int)) :
    q11Sym r =
      ⟨false,
       decide ((v11Nat n.natAbs + v11Nat d) % 2 = 1),
       xor (decide (n < 0)) (xor (isNonSq11 (part11Nat n.natAbs)) (isNonSq11 (part11Nat d))),
       false⟩ := by
  have hrn : r.num ≠ 0 := by
    intro h0
    rw [h0, Int.zero_mul] at hcross
    have hpos : (r.den : Int) ≠ 0 := by have := r.den_pos; omega
    rcases Int.mul_eq_zero.mp hcross.symm with h1 | h2
    · exact hn h1
    · exact hpos h2
  have habs_eq : r.num.natAbs * d = n.natAbs * r.den := by
    have h1 := congrArg Int.natAbs hcross
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h1
    exact h1
  have hrn_nz : r.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hrn
  have hn_nz : n.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn
  have hd_nz : d ≠ 0 := Nat.ne_of_gt hd
  have hmul1 := v11_mul r.num.natAbs d hrn_nz hd_nz
  have hmul2 := v11_mul n.natAbs r.den hn_nz r.den_nz
  rw [habs_eq] at hmul1
  have hv_eq : v11Nat r.num.natAbs + v11Nat d = v11Nat n.natAbs + v11Nat r.den :=
    hmul1.1.symm.trans hmul2.1
  have hp_eq : part11Nat r.num.natAbs * part11Nat d = part11Nat n.natAbs * part11Nat r.den :=
    hmul1.2.symm.trans hmul2.2
  have hpar : (v11Nat r.num.natAbs + v11Nat r.den) % 2 = (v11Nat n.natAbs + v11Nat d) % 2 := by
    omega
  have hnsq1 := isNonSq11_mul (part11Nat r.num.natAbs) (part11Nat d)
    (part11_ndvd _ hrn_nz) (part11_ndvd _ hd_nz)
  have hnsq2 := isNonSq11_mul (part11Nat n.natAbs) (part11Nat r.den)
    (part11_ndvd _ hn_nz) (part11_ndvd _ r.den_nz)
  rw [hp_eq] at hnsq1
  have hxor_eq : xor (isNonSq11 (part11Nat r.num.natAbs)) (isNonSq11 (part11Nat d)) =
      xor (isNonSq11 (part11Nat n.natAbs)) (isNonSq11 (part11Nat r.den)) :=
    hnsq1.symm.trans hnsq2
  have hunit : xor (isNonSq11 (part11Nat r.num.natAbs)) (isNonSq11 (part11Nat r.den)) =
      xor (isNonSq11 (part11Nat n.natAbs)) (isNonSq11 (part11Nat d)) := by
    generalize isNonSq11 (part11Nat r.num.natAbs) = b1 at hxor_eq ⊢
    generalize isNonSq11 (part11Nat d) = b2 at hxor_eq ⊢
    generalize isNonSq11 (part11Nat n.natAbs) = b3 at hxor_eq ⊢
    generalize isNonSq11 (part11Nat r.den) = b4 at hxor_eq ⊢
    cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> simp_all
  have hsign : decide (r.num < 0) = decide (n < 0) := by
    have hiff := int_lt_zero_of_cross r.den_pos hd hcross
    by_cases h1 : r.num < 0
    · simp [h1, hiff.mp h1]
    · have h2 : ¬ (n < 0) := fun h => h1 (hiff.mpr h)
      simp [h1, h2]
  unfold q11Sym
  simp only [hpar, hunit, hsign]

private lemma q11Sym_mul (a b : Rat) (ha : a ≠ 0) (hb : b ≠ 0) :
    q11Sym (a * b) = k11Add (q11Sym a) (q11Sym b) := by
  have han : a.num ≠ 0 := fun h => ha (Rat.num_eq_zero.mp h)
  have hbn : b.num ≠ 0 := fun h => hb (Rat.num_eq_zero.mp h)
  have habn : a.num * b.num ≠ 0 := Int.mul_ne_zero han hbn
  have hcross := rat_mul_cross a b
  rw [q11Sym_of_cross (a * b) (a.num * b.num) (a.den * b.den) habn
        (Nat.mul_pos a.den_pos b.den_pos) hcross]
  unfold q11Sym k11Add
  simp only [Bool.false_xor, K11Elem.mk.injEq, true_and, and_true]
  have han_nz : a.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr han
  have hbn_nz : b.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hbn
  have hv_num := v11_mul a.num.natAbs b.num.natAbs han_nz hbn_nz
  have hv_den := v11_mul a.den b.den a.den_nz b.den_nz
  rw [Int.natAbs_mul, hv_num.1, hv_num.2, hv_den.1, hv_den.2]
  constructor
  · have hmod : (v11Nat a.num.natAbs + v11Nat b.num.natAbs + (v11Nat a.den + v11Nat b.den)) % 2 =
        ((v11Nat a.num.natAbs + v11Nat a.den) % 2 + (v11Nat b.num.natAbs + v11Nat b.den) % 2) % 2 := by
      omega
    rw [hmod]
    have ha2 : (v11Nat a.num.natAbs + v11Nat a.den) % 2 = 0 ∨
               (v11Nat a.num.natAbs + v11Nat a.den) % 2 = 1 := by omega
    have hb2 : (v11Nat b.num.natAbs + v11Nat b.den) % 2 = 0 ∨
               (v11Nat b.num.natAbs + v11Nat b.den) % 2 = 1 := by omega
    rcases ha2 with ha2 | ha2 <;> rcases hb2 with hb2 | hb2 <;> simp [ha2, hb2]
  · rw [isNonSq11_mul _ _ (part11_ndvd _ han_nz) (part11_ndvd _ hbn_nz),
        isNonSq11_mul _ _ (part11_ndvd _ a.den_nz) (part11_ndvd _ b.den_nz)]
    have hsign : decide (a.num * b.num < 0) = xor (decide (a.num < 0)) (decide (b.num < 0)) := by
      by_cases ha' : a.num < 0 <;> by_cases hb' : b.num < 0
      · have hpos : 0 < a.num * b.num := Int.mul_pos_of_neg_of_neg ha' hb'
        have hnot : ¬ (a.num * b.num < 0) := by omega
        simp [ha', hb', hnot]
      · have hneg : a.num * b.num < 0 := Int.mul_neg_of_neg_of_pos ha' (by omega)
        simp [ha', hb', hneg]
      · have hneg : a.num * b.num < 0 := Int.mul_neg_of_pos_of_neg (by omega) hb'
        simp [ha', hb', hneg]
      · have hpos : 0 < a.num * b.num := Int.mul_pos (by omega) (by omega)
        have hnot : ¬ (a.num * b.num < 0) := by omega
        simp [ha', hb', hnot]
    rw [hsign]
    simp only [Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm]

private lemma isNonSq11_sub_mod (u v : Nat) (hmod : u % 11 = v % 11) :
    isNonSq11 u = isNonSq11 v := by
  unfold isNonSq11
  rw [hmod]

private lemma isNonSq11_neg_mod (u v : Nat) (hu : u % 11 ≠ 0) (hv : v % 11 ≠ 0)
    (hsum : (u + v) % 11 = 0) :
    isNonSq11 u = !(isNonSq11 v) := by
  rw [← isNonSq11_mod u, ← isNonSq11_mod v]
  have hsum' : (u % 11 + v % 11) % 11 = 0 := by omega
  have hu_lt : u % 11 < 11 := Nat.mod_lt u (by decide)
  have hv_lt : v % 11 < 11 := Nat.mod_lt v (by decide)
  have hcheck : ∀ x y : Fin 11, x.val ≠ 0 → y.val ≠ 0 → (x.val + y.val) % 11 = 0 →
      isNonSq11 x.val = !(isNonSq11 y.val) := by decide
  exact hcheck ⟨u % 11, hu_lt⟩ ⟨v % 11, hv_lt⟩ hu hv hsum'

private lemma q11Sym_steinberg (a : Rat) (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    k11Mul (q11Sym a) (q11Sym (1 + (-a))) = k11Ring.zero := by
  have han : a.num ≠ 0 := fun h => ha0 (Rat.num_eq_zero.mp h)
  have hsub_nz : (a.den : Int) - a.num ≠ 0 := by
    intro h0
    apply ha1
    rw [Rat.eq_iff_mul_eq_mul]
    have h1n : (1 : Rat).num = 1 := rfl
    have h1d : (1 : Rat).den = 1 := rfl
    rw [h1n, h1d]
    omega
  have hcross := rat_one_sub_cross a
  rw [q11Sym_of_cross (1 + (-a)) ((a.den : Int) - a.num) a.den hsub_nz a.den_pos hcross]
  unfold q11Sym k11Mul k11Ring
  simp only [Bool.false_and, Bool.and_false, Bool.false_xor, Bool.xor_false, K11Elem.mk.injEq,
             true_and]
  -- Goal: xor (vA && vB) (xor (vA && uB) (uA && vB)) = false
  let vn := v11Nat a.num.natAbs
  let vd := v11Nat a.den
  let un := part11Nat a.num.natAbs
  let ud := part11Nat a.den
  let s := (a.den : Int) - a.num
  have han_nz : a.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr han
  have hs_nz : s.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hsub_nz
  have hun : un % 11 ≠ 0 := part11_ndvd _ han_nz
  have hud : ud % 11 ≠ 0 := part11_ndvd _ a.den_nz
  -- Note: gcd(a.num.natAbs, a.den) = 1, so at most one of vn, vd is positive!
  have hcop : a.num.natAbs.Coprime a.den := a.reduced
  have hmin0 : vn = 0 ∨ vd = 0 := by
    by_cases hvn : vn = 0
    · exact Or.inl hvn
    · right
      by_cases hvd : vd = 0
      · exact hvd
      · exfalso
        have h11n : 11 ∣ a.num.natAbs := by
          have hsp := v11_spec a.num.natAbs
          cases hvn' : vn with
          | zero => exact absurd hvn' hvn
          | succ k =>
            refine ⟨11 ^ k * un, ?_⟩
            dsimp only [vn, un] at hvn' ⊢
            rw [hvn', Nat.pow_succ', Nat.mul_assoc] at hsp
            exact hsp
        have h11d : 11 ∣ a.den := by
          have hsp := v11_spec a.den
          cases hvd' : vd with
          | zero => exact absurd hvd' hvd
          | succ k =>
            refine ⟨11 ^ k * ud, ?_⟩
            dsimp only [vd, ud] at hvd' ⊢
            rw [hvd', Nat.pow_succ', Nat.mul_assoc] at hsp
            exact hsp
        have h11g : 11 ∣ a.num.natAbs.gcd a.den := Nat.dvd_gcd h11n h11d
        rw [hcop.gcd_eq_one] at h11g
        omega
  -- Case split on (vn > 0, vd > 0, both 0)
  by_cases hvn : 0 < vn
  · -- Case 1: vn > 0, so vd = 0, 11 | a.num, and 11 ∤ a.den, hence 11 ∤ s and s ≡ a.den (mod 11)
    have hvd0 : vd = 0 := by rcases hmin0 with h | h <;> omega
    have h11n : 11 ∣ a.num.natAbs := by
      have hsp := v11_spec a.num.natAbs
      cases hvn' : vn with
      | zero => omega
      | succ k =>
        refine ⟨11 ^ k * un, ?_⟩
        dsimp only [vn, un] at hvn' ⊢
        rw [hvn', Nat.pow_succ', Nat.mul_assoc] at hsp
        exact hsp
    have h11n_int : (11 : Int) ∣ a.num := by
      rcases h11n with ⟨k, hk⟩
      by_cases hneg : a.num < 0
      · exact ⟨-(k : Int), by omega⟩
      · exact ⟨(k : Int), by omega⟩
    have h11d_ndvd : a.den % 11 ≠ 0 := by
      have hsp := v11_spec a.den
      dsimp only [vd, ud] at hvd0 ⊢
      rw [hvd0, Nat.pow_zero, Nat.one_mul] at hsp
      rw [hsp]; exact hud
    have h11s_ndvd : s.natAbs % 11 ≠ 0 := by
      rcases h11n_int with ⟨k, hk⟩
      dsimp only [s]
      omega
    have hvs0 : v11Nat s.natAbs = 0 := by
      cases hs' : s.natAbs with
      | zero => exact absurd hs' hs_nz
      | succ m =>
        unfold v11Nat
        have hne : (m + 1) % 11 ≠ 0 := by rw [← hs']; exact h11s_ndvd
        simp [hne]
    have hps : part11Nat s.natAbs = s.natAbs := by
      have hsp := v11_spec s.natAbs
      rw [hvs0, Nat.pow_zero, Nat.one_mul] at hsp
      exact hsp.symm
    have hpd : ud = a.den := by
      have hsp := v11_spec a.den
      dsimp only [vd, ud] at hvd0 ⊢
      rw [hvd0, Nat.pow_zero, Nat.one_mul] at hsp
      exact hsp.symm
    have hvB_false : decide ((v11Nat s.natAbs + vd) % 2 = 1) = false := by
      rw [hvs0, hvd0]; decide
    have huB_false : xor (decide (s < 0)) (xor (isNonSq11 (part11Nat s.natAbs)) (isNonSq11 ud)) = false := by
      rw [hps, hpd]
      rcases h11n_int with ⟨k, hk⟩
      by_cases hsneg : s < 0
      · have hsum : (s.natAbs + a.den) % 11 = 0 := by
          dsimp only [s] at hsneg ⊢; omega
        have hneg_sq := isNonSq11_neg_mod s.natAbs a.den h11s_ndvd h11d_ndvd hsum
        rw [hneg_sq]
        cases isNonSq11 a.den <;> simp [hsneg]
      · have hmod : s.natAbs % 11 = a.den % 11 := by
          dsimp only [s] at hsneg ⊢; omega
        have heq_sq := isNonSq11_sub_mod s.natAbs a.den hmod
        rw [heq_sq]
        simp [hsneg]
    change xor (decide ((vn + vd) % 2 = 1) && decide ((v11Nat s.natAbs + vd) % 2 = 1))
      (xor (decide ((vn + vd) % 2 = 1) && xor (decide (s < 0)) (xor (isNonSq11 (part11Nat s.natAbs)) (isNonSq11 ud)))
           (xor (decide (a.num < 0)) (xor (isNonSq11 un) (isNonSq11 ud)) && decide ((v11Nat s.natAbs + vd) % 2 = 1))) = false
    rw [hvB_false, huB_false]
    simp
  · by_cases hvd : 0 < vd
    · -- Case 2: vd > 0, so vn = 0, 11 | a.den, 11 ∤ a.num, hence s ≡ -a.num (mod 11)
      have hvn0 : vn = 0 := by omega
      have h11d : 11 ∣ a.den := by
        have hsp := v11_spec a.den
        cases hvd' : vd with
        | zero => omega
        | succ k =>
          refine ⟨11 ^ k * ud, ?_⟩
          dsimp only [vd, ud] at hvd' ⊢
          rw [hvd', Nat.pow_succ', Nat.mul_assoc] at hsp
          exact hsp
      have h11n_ndvd : a.num.natAbs % 11 ≠ 0 := by
        have hsp := v11_spec a.num.natAbs
        dsimp only [vn, un] at hvn0 ⊢
        rw [hvn0, Nat.pow_zero, Nat.one_mul] at hsp
        rw [hsp]; exact hun
      have h11s_ndvd : s.natAbs % 11 ≠ 0 := by
        rcases h11d with ⟨k, hk⟩
        dsimp only [s]; omega
      have hvs0 : v11Nat s.natAbs = 0 := by
        cases hs' : s.natAbs with
        | zero => exact absurd hs' hs_nz
        | succ m =>
          unfold v11Nat
          have hne : (m + 1) % 11 ≠ 0 := by rw [← hs']; exact h11s_ndvd
          simp [hne]
      have hps : part11Nat s.natAbs = s.natAbs := by
        have hsp := v11_spec s.natAbs
        rw [hvs0, Nat.pow_zero, Nat.one_mul] at hsp
        exact hsp.symm
      have hpn : un = a.num.natAbs := by
        have hsp := v11_spec a.num.natAbs
        dsimp only [vn, un] at hvn0 ⊢
        rw [hvn0, Nat.pow_zero, Nat.one_mul] at hsp
        exact hsp.symm
      -- Show uB = !uA (since s ≡ -a.num mod 11) and vB = vA (since vn = v11Nat s.natAbs = 0)!
      have hv_same : decide ((v11Nat s.natAbs + vd) % 2 = 1) = decide ((vn + vd) % 2 = 1) := by
        rw [hvs0, hvn0]
      have hu_flip : xor (decide (s < 0)) (xor (isNonSq11 (part11Nat s.natAbs)) (isNonSq11 ud)) =
          !(xor (decide (a.num < 0)) (xor (isNonSq11 un) (isNonSq11 ud))) := by
        rw [hps, hpn]
        rcases h11d with ⟨k, hk⟩
        by_cases hneg_a : a.num < 0 <;> by_cases hneg_s : s < 0
        · -- a.num < 0 and s = a.den - a.num < 0 is impossible since a.den > 0
          have := a.den_pos
          dsimp only [s] at hneg_s
          omega
        · -- a.num < 0, s ≥ 0: s.natAbs = a.den + a.num.natAbs ≡ a.num.natAbs (mod 11)
          have hmod : s.natAbs % 11 = a.num.natAbs % 11 := by
            dsimp only [s] at hneg_s ⊢; omega
          rw [isNonSq11_sub_mod s.natAbs a.num.natAbs hmod]
          cases isNonSq11 a.num.natAbs <;> cases isNonSq11 ud <;> simp [hneg_a, hneg_s]
        · -- a.num ≥ 0, s < 0: s.natAbs = a.num.natAbs - a.den ≡ a.num.natAbs (mod 11)
          have hmod : s.natAbs % 11 = a.num.natAbs % 11 := by
            dsimp only [s] at hneg_s ⊢; omega
          rw [isNonSq11_sub_mod s.natAbs a.num.natAbs hmod]
          cases isNonSq11 a.num.natAbs <;> cases isNonSq11 ud <;> simp [hneg_a, hneg_s]
        · -- a.num ≥ 0, s ≥ 0: s.natAbs + a.num.natAbs = a.den ≡ 0 (mod 11)
          have hsum : (s.natAbs + a.num.natAbs) % 11 = 0 := by
            dsimp only [s] at hneg_s ⊢; omega
          rw [isNonSq11_neg_mod s.natAbs a.num.natAbs h11s_ndvd h11n_ndvd hsum]
          cases isNonSq11 a.num.natAbs <;> cases isNonSq11 ud <;> simp [hneg_a, hneg_s]
      change xor (decide ((vn + vd) % 2 = 1) && decide ((v11Nat s.natAbs + vd) % 2 = 1))
        (xor (decide ((vn + vd) % 2 = 1) && xor (decide (s < 0)) (xor (isNonSq11 (part11Nat s.natAbs)) (isNonSq11 ud)))
             (xor (decide (a.num < 0)) (xor (isNonSq11 un) (isNonSq11 ud)) && decide ((v11Nat s.natAbs + vd) % 2 = 1))) = false
      rw [hv_same, hu_flip]
      cases decide ((vn + vd) % 2 = 1) <;>
      cases xor (decide (a.num < 0)) (xor (isNonSq11 un) (isNonSq11 ud)) <;> rfl
    · -- Case 3: vn = 0 and vd = 0
      have hvn0 : vn = 0 := by omega
      have hvd0 : vd = 0 := by omega
      have hvA_false : decide ((vn + vd) % 2 = 1) = false := by
        rw [hvn0, hvd0]; decide
      change xor (decide ((vn + vd) % 2 = 1) && decide ((v11Nat s.natAbs + vd) % 2 = 1))
        (xor (decide ((vn + vd) % 2 = 1) && xor (decide (s < 0)) (xor (isNonSq11 (part11Nat s.natAbs)) (isNonSq11 ud)))
             (xor (decide (a.num < 0)) (xor (isNonSq11 un) (isNonSq11 ud)) && decide ((v11Nat s.natAbs + vd) % 2 = 1))) = false
      rw [hvA_false]
      simp only [Bool.false_and, Bool.false_xor]
      -- Goal: uA && vB = false
      by_cases h11s : s.natAbs % 11 = 0
      · -- 11 | (a.den - a.num), so a.num ≡ a.den (mod 11), hence uA = false!
        have hpn : un = a.num.natAbs := by
          have hsp := v11_spec a.num.natAbs
          dsimp only [vn, un] at hvn0 ⊢
          rw [hvn0, Nat.pow_zero, Nat.one_mul] at hsp
          exact hsp.symm
        have hpd : ud = a.den := by
          have hsp := v11_spec a.den
          dsimp only [vd, ud] at hvd0 ⊢
          rw [hvd0, Nat.pow_zero, Nat.one_mul] at hsp
          exact hsp.symm
        have h11n_ndvd : a.num.natAbs % 11 ≠ 0 := by rw [← hpn]; exact hun
        have h11d_ndvd : a.den % 11 ≠ 0 := by rw [← hpd]; exact hud
        have huA_false : xor (decide (a.num < 0)) (xor (isNonSq11 un) (isNonSq11 ud)) = false := by
          rw [hpn, hpd]
          by_cases hneg_a : a.num < 0
          · -- s = a.den + a.num.natAbs ≡ 0 (mod 11)
            have hsum : (a.num.natAbs + a.den) % 11 = 0 := by
              dsimp only [s] at h11s; omega
            rw [isNonSq11_neg_mod a.num.natAbs a.den h11n_ndvd h11d_ndvd hsum]
            cases isNonSq11 a.den <;> simp [hneg_a]
          · -- a.num ≥ 0, s = a.den - a.num ≡ 0 (mod 11) -> a.num.natAbs ≡ a.den (mod 11)
            have hmod : a.num.natAbs % 11 = a.den % 11 := by
              dsimp only [s] at h11s; omega
            rw [isNonSq11_sub_mod a.num.natAbs a.den hmod]
            simp [hneg_a]
        rw [huA_false, Bool.false_and]
      · -- 11 ∤ s, so v11Nat s.natAbs = 0, hence vB = false!
        have hvs0 : v11Nat s.natAbs = 0 := by
          cases hs' : s.natAbs with
          | zero => exact absurd hs' hs_nz
          | succ m =>
            unfold v11Nat
            have hne : (m + 1) % 11 ≠ 0 := by rw [← hs']; exact h11s
            simp [hne]
        have hvB_false : decide ((v11Nat s.natAbs + vd) % 2 = 1) = false := by
          rw [hvs0, hvd0]; decide
        rw [hvB_false, Bool.and_false]

private def k11Milnor : MilnorSymbol ratField k11Ring where
  sym := q11Sym
  sym_mul := q11Sym_mul
  steinberg := q11Sym_steinberg

-- ============================================================
-- Main Solution
-- ============================================================

theorem OMA.solution : type_of% @OMA.S_mo_283880.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F A K R M
    exact ⟨milnor_sym_one K R M, milnor_sym_sq K R M, milnor_sym_inv K R M,
      milnor_sym_mul_neg K R M, milnor_sym_sq_eq_neg_one K R M,
      milnor_sym_comm K R M, milnor_binary_sum K R M⟩
  · intro F A K R M
    exact ⟨totalSW_append K R M, fun _ _ h => totalSW_wittIso K R M h, totalSW_pfister2 K R M⟩
  · refine ⟨⟨realMilnor, rfl⟩, ?_, ?_, ?_⟩
    · intro h
      have heq := totalSW_wittIso ratField realKRing realMilnor h
      have hne : totalSW ratField realKRing realMilnor [1, 1, 1] ≠
                 totalSW ratField realKRing realMilnor [1, 1, -1] := by decide
      exact hne heq
    · intro h
      have heq := totalSW_wittIso ratField realKRing realMilnor h
      have hne : totalSW ratField realKRing realMilnor [1, 1, 1] ≠
                 totalSW ratField realKRing realMilnor [1, -1, -1] := by decide
      exact hne heq
    · intro h
      have heq := totalSW_wittIso ratField realKRing realMilnor h
      have hne : totalSW ratField realKRing realMilnor [1, 1, 1, 1] ≠
                 totalSW ratField realKRing realMilnor [1, -1, -1, 1] := by decide
      exact hne heq
  · have hq1 : q11Sym 1 = ⟨false, false, false, false⟩ := by
      unfold q11Sym
      have hv1 : v11Nat 1 = 0 := by unfold v11Nat; rfl
      have hp1 : part11Nat 1 = 1 := by unfold part11Nat; rfl
      change K11Elem.mk false (decide ((v11Nat 1 + v11Nat 1) % 2 = 1))
        (xor false (xor (isNonSq11 (part11Nat 1)) (isNonSq11 (part11Nat 1)))) false = _
      rw [hv1, hp1]; rfl
    have hqm1 : q11Sym (-1) = ⟨false, false, true, false⟩ := by
      unfold q11Sym
      have hv1 : v11Nat 1 = 0 := by unfold v11Nat; rfl
      have hp1 : part11Nat 1 = 1 := by unfold part11Nat; rfl
      change K11Elem.mk false (decide ((v11Nat 1 + v11Nat 1) % 2 = 1))
        (xor true (xor (isNonSq11 (part11Nat 1)) (isNonSq11 (part11Nat 1)))) false = _
      rw [hv1, hp1]; rfl
    have hq11 : q11Sym 11 = ⟨false, true, false, false⟩ := by
      unfold q11Sym
      have hv1 : v11Nat 1 = 0 := by unfold v11Nat; rfl
      have hv11 : v11Nat 11 = 1 := by unfold v11Nat; simp [hv1]
      have hp1 : part11Nat 1 = 1 := by unfold part11Nat; rfl
      have hp11 : part11Nat 11 = 1 := by unfold part11Nat; simp [hp1]
      change K11Elem.mk false (decide ((v11Nat 11 + v11Nat 1) % 2 = 1))
        (xor false (xor (isNonSq11 (part11Nat 11)) (isNonSq11 (part11Nat 1)))) false = _
      rw [hv11, hv1, hp11, hp1]; rfl
    have hqm11 : q11Sym (-11) = ⟨false, true, true, false⟩ := by
      unfold q11Sym
      have hv1 : v11Nat 1 = 0 := by unfold v11Nat; rfl
      have hv11 : v11Nat 11 = 1 := by unfold v11Nat; simp [hv1]
      have hp1 : part11Nat 1 = 1 := by unfold part11Nat; rfl
      have hp11 : part11Nat 11 = 1 := by unfold part11Nat; simp [hp1]
      change K11Elem.mk false (decide ((v11Nat 11 + v11Nat 1) % 2 = 1))
        (xor true (xor (isNonSq11 (part11Nat 11)) (isNonSq11 (part11Nat 1)))) false = _
      rw [hv11, hv1, hp11, hp1]; rfl
    refine ⟨⟨k11Milnor, rfl⟩, ?_, ?_⟩
    · intro h
      have heq := totalSW_wittIso ratField k11Ring k11Milnor h
      simp only [totalSW, k11Milnor, hq1, hq11, k11Ring, k11Add, k11Mul] at heq
      cases heq
    · intro h
      have heq := totalSW_wittIso ratField k11Ring k11Milnor h
      simp only [totalSW, k11Milnor, hq1, hqm1, hq11, hqm11, k11Ring, k11Add, k11Mul] at heq
      cases heq
