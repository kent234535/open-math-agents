import OMAStatements.S_mo_232243

namespace OMA.P_mo_232243

open OMA.S_mo_232243

/-! ### Basic field and augmented algebra lemmas -/

private theorem f_add_zero (K : FieldData) (a : K.Carrier) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

private theorem f_neg_add (K : FieldData) (a : K.Carrier) : K.add (K.neg a) a = K.zero := by
  rw [K.add_comm, K.add_neg]

private theorem f_add_left_cancel (K : FieldData) {a b c : K.Carrier}
    (h : K.add a b = K.add a c) : b = c := by
  have h1 := congrArg (K.add (K.neg a)) h
  rw [← K.add_assoc, ← K.add_assoc, f_neg_add, K.zero_add, K.zero_add] at h1
  exact h1

private theorem f_neg_eq (K : FieldData) {a b : K.Carrier}
    (h : K.add a b = K.zero) : K.neg a = b := by
  apply f_add_left_cancel K (a := a)
  rw [K.add_neg, h]

private theorem f_neg_neg (K : FieldData) (a : K.Carrier) : K.neg (K.neg a) = a :=
  f_neg_eq K (f_neg_add K a)

private theorem f_mul_one (K : FieldData) (a : K.Carrier) : K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

private theorem f_mul_zero (K : FieldData) (a : K.Carrier) : K.mul a K.zero = K.zero := by
  apply f_add_left_cancel K (a := K.mul a K.zero)
  rw [← K.left_distrib, K.zero_add, f_add_zero]

private theorem f_zero_mul (K : FieldData) (a : K.Carrier) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, f_mul_zero]

private theorem f_mul_neg (K : FieldData) (a b : K.Carrier) :
    K.mul a (K.neg b) = K.neg (K.mul a b) := by
  symm
  apply f_neg_eq
  rw [← K.left_distrib, K.add_neg, f_mul_zero]

private theorem f_neg_mul (K : FieldData) (a b : K.Carrier) :
    K.mul (K.neg a) b = K.neg (K.mul a b) := by
  rw [K.mul_comm, f_mul_neg, K.mul_comm]

private theorem a_add_zero {K : FieldData} (A : AugAlg K) (x : A.Carrier) :
    A.add x A.zero = x := by
  rw [A.add_comm, A.zero_add]

private theorem a_neg_add {K : FieldData} (A : AugAlg K) (x : A.Carrier) :
    A.add (A.neg x) x = A.zero := by
  rw [A.add_comm, A.add_neg]

private theorem a_add_left_cancel {K : FieldData} (A : AugAlg K) {x y z : A.Carrier}
    (h : A.add x y = A.add x z) : y = z := by
  have h1 := congrArg (A.add (A.neg x)) h
  rw [← A.add_assoc, ← A.add_assoc, a_neg_add, A.zero_add, A.zero_add] at h1
  exact h1

private theorem a_neg_eq {K : FieldData} (A : AugAlg K) {x y : A.Carrier}
    (h : A.add x y = A.zero) : A.neg x = y := by
  apply a_add_left_cancel A (x := x)
  rw [A.add_neg, h]

private theorem a_neg_add_distrib {K : FieldData} (A : AugAlg K) (x y : A.Carrier) :
    A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := by
  apply a_neg_eq
  rw [A.add_assoc, ← A.add_assoc y (A.neg x) (A.neg y), A.add_comm y (A.neg x),
    A.add_assoc (A.neg x) y (A.neg y), A.add_neg, a_add_zero, A.add_neg]

private theorem a_zero_smul {K : FieldData} (A : AugAlg K) (x : A.Carrier) :
    A.smul K.zero x = A.zero := by
  apply a_add_left_cancel A (x := A.smul K.zero x)
  rw [← A.add_smul, K.zero_add, a_add_zero]

private theorem a_smul_zero {K : FieldData} (A : AugAlg K) (c : K.Carrier) :
    A.smul c A.zero = A.zero := by
  apply a_add_left_cancel A (x := A.smul c A.zero)
  rw [← A.smul_add, A.zero_add, a_add_zero]

private theorem a_neg_smul {K : FieldData} (A : AugAlg K) (c : K.Carrier) (x : A.Carrier) :
    A.smul (K.neg c) x = A.neg (A.smul c x) := by
  symm
  apply a_neg_eq
  rw [← A.add_smul, K.add_neg, a_zero_smul]

private theorem a_zero_mul {K : FieldData} (A : AugAlg K) (x : A.Carrier) :
    A.mul A.zero x = A.zero := by
  apply a_add_left_cancel A (x := A.mul A.zero x)
  rw [← A.right_distrib, A.zero_add, a_add_zero]

private theorem a_mul_zero {K : FieldData} (A : AugAlg K) (x : A.Carrier) :
    A.mul x A.zero = A.zero := by
  apply a_add_left_cancel A (x := A.mul x A.zero)
  rw [← A.left_distrib, A.zero_add, a_add_zero]

private theorem a_mul_neg {K : FieldData} (A : AugAlg K) (x y : A.Carrier) :
    A.mul x (A.neg y) = A.neg (A.mul x y) := by
  symm
  apply a_neg_eq
  rw [← A.left_distrib, A.add_neg, a_mul_zero]

private theorem a_neg_mul {K : FieldData} (A : AugAlg K) (x y : A.Carrier) :
    A.mul (A.neg x) y = A.neg (A.mul x y) := by
  symm
  apply a_neg_eq
  rw [← A.right_distrib, A.add_neg, a_zero_mul]

private theorem a_aug_zero {K : FieldData} (A : AugAlg K) : A.aug A.zero = K.zero := by
  apply f_add_left_cancel K (a := A.aug A.zero)
  rw [← A.aug_add, A.zero_add, f_add_zero]

private theorem a_aug_neg {K : FieldData} (A : AugAlg K) (x : A.Carrier) :
    A.aug (A.neg x) = K.neg (A.aug x) := by
  symm
  apply f_neg_eq
  rw [← A.aug_add, A.add_neg, a_aug_zero]

/-! ### Part 2: Augmentation-ideal power filtration -/

private theorem inAugPower_mono {K : FieldData} (A : AugAlg K) :
    ∀ {p : Nat} {x : A.Carrier}, InAugPower A (p + 1) x → InAugPower A p x := by
  intro p x h
  match p with
  | 0 => exact InAugPower.zero x
  | p + 1 =>
    generalize hq : p + 2 = q at h
    induction h generalizing p with
    | zero _ => cases hq
    | zero_elem _ => exact InAugPower.zero_elem (p + 1)
    | @prod m a y ha hy ih =>
      injection hq with hm
      subst hm
      cases p with
      | zero => exact InAugPower.prod ha (InAugPower.zero y)
      | succ p' => exact InAugPower.prod ha (ih p' rfl)
    | add _ _ ih1 ih2 => exact InAugPower.add (ih1 p hq) (ih2 p hq)
    | smul c _ ih => exact InAugPower.smul c (ih p hq)

private theorem inAugPower_le {K : FieldData} (A : AugAlg K) {p q : Nat} {x : A.Carrier}
    (hle : p ≤ q) (hx : InAugPower A q x) : InAugPower A p x := by
  induction hle with
  | refl => exact hx
  | step _ ih => exact ih (inAugPower_mono A hx)

private theorem inAugPower_mul {K : FieldData} (A : AugAlg K) {p q : Nat} {x y : A.Carrier}
    (hx : InAugPower A p x) (hy : InAugPower A q y) :
    InAugPower A (p + q) (A.mul x y) := by
  induction hx with
  | zero u =>
    rw [Nat.zero_add]
    induction hy with
    | zero v => exact InAugPower.zero (A.mul u v)
    | zero_elem m => rw [a_mul_zero]; exact InAugPower.zero_elem m
    | @prod m a v ha hv _ =>
      rw [← A.mul_assoc]
      have hua : A.aug (A.mul u a) = K.zero := by rw [A.aug_mul, ha, f_mul_zero]
      exact InAugPower.prod hua hv
    | add _ _ ih1 ih2 => rw [A.left_distrib]; exact InAugPower.add ih1 ih2
    | smul c _ ih => rw [A.smul_mul_right]; exact InAugPower.smul c ih
  | zero_elem m => rw [a_zero_mul]; exact InAugPower.zero_elem (m + q)
  | @prod m a u ha hu ih =>
    rw [Nat.succ_add, A.mul_assoc]
    exact InAugPower.prod ha ih
  | add _ _ ih1 ih2 => rw [A.right_distrib]; exact InAugPower.add ih1 ih2
  | smul c _ ih => rw [A.smul_mul_left]; exact InAugPower.smul c ih

private theorem inAugPower_gr_mul {K : FieldData} (A : AugAlg K)
    (p q : Nat) (x₁ x₂ y₁ y₂ : A.Carrier)
    (_hx₁ : InAugPower A p x₁) (hx₂ : InAugPower A p x₂)
    (hy₁ : InAugPower A q y₁) (_hy₂ : InAugPower A q y₂)
    (hdx : InAugPower A (p + 1) (A.add x₁ (A.neg x₂)))
    (hdy : InAugPower A (q + 1) (A.add y₁ (A.neg y₂))) :
    InAugPower A (p + q + 1) (A.add (A.mul x₁ y₁) (A.neg (A.mul x₂ y₂))) := by
  have h1 : InAugPower A (p + q + 1) (A.mul (A.add x₁ (A.neg x₂)) y₁) := by
    have h := inAugPower_mul A hdx hy₁
    rw [Nat.succ_add] at h
    exact h
  have h2 : InAugPower A (p + q + 1) (A.mul x₂ (A.add y₁ (A.neg y₂))) := by
    have h := inAugPower_mul A hx₂ hdy
    rw [← Nat.add_assoc] at h
    exact h
  have hsum := InAugPower.add h1 h2
  have heq : A.add (A.mul (A.add x₁ (A.neg x₂)) y₁) (A.mul x₂ (A.add y₁ (A.neg y₂))) =
      A.add (A.mul x₁ y₁) (A.neg (A.mul x₂ y₂)) := by
    rw [A.right_distrib, A.left_distrib, a_neg_mul, a_mul_neg]
    rw [A.add_assoc, ← A.add_assoc (A.neg (A.mul x₂ y₁)) (A.mul x₂ y₁) (A.neg (A.mul x₂ y₂)),
      a_neg_add, A.zero_add]
  rw [heq] at hsum
  exact hsum

private theorem graded_augPower_vanish {K : FieldData} (G : GradedConnectedAlg K)
    (p : Nat) (x : G.Carrier) (hx : InAugPower G.toAugAlg p x) :
    ∀ d, d < p → G.proj d x = G.zero := by
  induction hx with
  | zero _ => intro d hd; exact absurd hd (Nat.not_lt_zero d)
  | zero_elem _ =>
    intro d _
    have h := G.proj_smul d K.zero G.zero
    rw [a_zero_smul G.toAugAlg, a_zero_smul G.toAugAlg] at h
    exact h
  | @prod m a y ha hy ih =>
    intro d hd
    have ha0 : ∀ d', d' < 1 → G.proj d' a = G.zero := by
      intro d' hd'
      have hd0 : d' = 0 := Nat.lt_one_iff.mp hd'
      subst hd0
      rw [G.proj_zero_eq, ha, a_zero_smul G.toAugAlg]
    have hm1 : 1 + m = m + 1 := Nat.add_comm 1 m
    rw [← hm1] at hd
    exact G.proj_mul_vanish 1 m a y ha0 ih d hd
  | add _ _ ih1 ih2 =>
    intro d hd
    rw [G.proj_add, ih1 d hd, ih2 d hd, G.zero_add]
  | smul c _ ih =>
    intro d hd
    rw [G.proj_smul, ih d hd, a_smul_zero G.toAugAlg]

private theorem part2 :
    (∀ (K : FieldData) (A : AugAlg K),
      (∀ p x, InAugPower A (p + 1) x → InAugPower A p x) ∧
      (∀ p q x y, InAugPower A p x → InAugPower A q y →
        InAugPower A (p + q) (A.mul x y)) ∧
      (∀ p q x₁ x₂ y₁ y₂,
        InAugPower A p x₁ → InAugPower A p x₂ →
        InAugPower A q y₁ → InAugPower A q y₂ →
        InAugPower A (p + 1) (A.add x₁ (A.neg x₂)) →
        InAugPower A (q + 1) (A.add y₁ (A.neg y₂)) →
        InAugPower A (p + q + 1) (A.add (A.mul x₁ y₁) (A.neg (A.mul x₂ y₂))))) ∧
    (∀ (K : FieldData) (G : GradedConnectedAlg K) (p : Nat) (x : G.Carrier),
      InAugPower G.toAugAlg p x → ∀ d, d < p → G.proj d x = G.zero) :=
  ⟨fun _ A => ⟨fun _ _ => inAugPower_mono A, fun _ _ _ _ => inAugPower_mul A, inAugPower_gr_mul A⟩,
   fun _ G => graded_augPower_vanish G⟩

/-! ### Part 1: Cobar–bar evaluation, `ker(ε) = im(d)`, and `F^p = \bar{A}^p` -/

private theorem wordProd_append {K : FieldData} (A : AugAlg K)
    (L R : List (AugElem A)) :
    wordProd A (L ++ R) = A.mul (wordProd A L) (wordProd A R) := by
  induction L with
  | nil => simp only [List.nil_append, wordProd, A.one_mul]
  | cons a L ih => simp only [List.cons_append, wordProd, ih, A.mul_assoc]

private theorem cobarEval_append {K : FieldData} (A : AugAlg K)
    (z₁ z₂ : Cobar0 K A) :
    cobarEval A (z₁ ++ z₂) = A.add (cobarEval A z₁) (cobarEval A z₂) := by
  induction z₁ with
  | nil => simp only [List.nil_append, cobarEval, A.zero_add]
  | cons t rest ih =>
    rcases t with ⟨c, w⟩
    simp only [List.cons_append, cobarEval, ih, A.add_assoc]

private theorem cobarEval_neg {K : FieldData} (A : AugAlg K) (z : Cobar0 K A) :
    cobarEval A (cobarNeg A z) = A.neg (cobarEval A z) := by
  induction z with
  | nil =>
    simp only [cobarNeg, cobarEval]
    exact (a_neg_eq A (A.zero_add A.zero)).symm
  | cons t rest ih =>
    rcases t with ⟨c, w⟩
    simp only [cobarNeg, cobarEval, ih, a_neg_smul, a_neg_add_distrib]

private theorem cobarNeg_append {K : FieldData} (A : AugAlg K)
    (z₁ z₂ : Cobar0 K A) :
    cobarNeg A (z₁ ++ z₂) = cobarNeg A z₁ ++ cobarNeg A z₂ := by
  induction z₁ with
  | nil => rfl
  | cons t rest ih =>
    rcases t with ⟨c, w⟩
    simp only [List.cons_append, cobarNeg, ih]

private theorem cobarNeg_neg {K : FieldData} (A : AugAlg K) (z : Cobar0 K A) :
    cobarNeg A (cobarNeg A z) = z := by
  induction z with
  | nil => rfl
  | cons t rest ih =>
    rcases t with ⟨c, w⟩
    simp only [cobarNeg, f_neg_neg, ih]

private theorem cobarEval_of_bdry {K : FieldData} (A : AugAlg K) {z : Cobar0 K A}
    (h : IsCobarBdry A z) : cobarEval A z = A.zero := by
  induction h with
  | nil => rfl
  | d_bar c L R a b hab =>
    simp only [cobarEval, a_add_zero, wordProd_append, wordProd, A.mul_assoc, a_neg_smul, A.add_neg]
  | lin_zero w =>
    simp only [cobarEval, a_zero_smul, A.zero_add]
  | lin_add c₁ c₂ w =>
    simp only [cobarEval, a_add_zero, ← A.add_assoc, ← A.add_smul, a_neg_smul, A.add_neg]
  | lin_zero_elem c L R hz =>
    simp only [cobarEval, a_add_zero, wordProd_append, wordProd, a_zero_mul, a_mul_zero, a_smul_zero]
  | lin_add_elem c L R a b hab =>
    simp only [cobarEval, a_add_zero, wordProd_append, wordProd, A.right_distrib, A.left_distrib,
      A.smul_add, a_neg_smul]
    rw [A.add_assoc, ← A.add_assoc (A.smul c _) (A.neg (A.smul c _)),
      A.add_comm (A.smul c (A.mul (wordProd A L) (A.mul b.val (wordProd A R)))),
      A.add_assoc (A.neg (A.smul c (A.mul (wordProd A L) (A.mul a.val (wordProd A R))))),
      A.add_neg, a_add_zero, A.add_neg]
  | lin_smul_elem c s L R a hsa =>
    simp only [cobarEval, a_add_zero, wordProd_append, wordProd, A.smul_mul_left, A.smul_mul_right,
      ← A.mul_smul, a_neg_smul, A.add_neg]
  | append _ _ ih1 ih2 =>
    rw [cobarEval_append, ih1, ih2, A.zero_add]
  | @swap_mid z₁ z₂ z₃ _ ih =>
    rw [cobarEval_append, cobarEval_append, A.add_assoc,
      A.add_comm (cobarEval A z₂) (cobarEval A z₃), ← A.add_assoc] at ih
    rw [cobarEval_append, cobarEval_append]
    exact ih
  | sub_cancel _ _ ih1 ih2 =>
    rw [cobarEval_append, cobarEval_neg, ih2] at ih1
    have hnz : A.neg A.zero = A.zero := a_neg_eq A (A.zero_add A.zero)
    rw [hnz, a_add_zero] at ih1
    exact ih1

private theorem bdry_swap {K : FieldData} (A : AugAlg K) {z₁ z₂ : Cobar0 K A}
    (h : IsCobarBdry A (z₁ ++ z₂)) : IsCobarBdry A (z₂ ++ z₁) := by
  have h1 : IsCobarBdry A ([] ++ z₁ ++ z₂) := by simpa only [List.nil_append] using h
  have h2 := IsCobarBdry.swap_mid h1
  simpa only [List.nil_append] using h2

private theorem bdry_swap_inner {K : FieldData} (A : AugAlg K) {u v w r : Cobar0 K A}
    (h : IsCobarBdry A (u ++ v ++ w ++ r)) : IsCobarBdry A (u ++ w ++ v ++ r) := by
  have h1 : IsCobarBdry A (r ++ (u ++ v ++ w)) := bdry_swap A h
  have h2 : IsCobarBdry A ((r ++ u) ++ v ++ w) := by simpa only [List.append_assoc] using h1
  have h3 : IsCobarBdry A ((r ++ u) ++ w ++ v) := IsCobarBdry.swap_mid h2
  have h4 : IsCobarBdry A (r ++ (u ++ w ++ v)) := by simpa only [List.append_assoc] using h3
  exact bdry_swap A h4

private def CobarEq {K : FieldData} (A : AugAlg K) (z₁ z₂ : Cobar0 K A) : Prop :=
  IsCobarBdry A (z₁ ++ cobarNeg A z₂)

private theorem cobarEq_single_refl {K : FieldData} (A : AugAlg K)
    (c : K.Carrier) (w : List (AugElem A)) :
    CobarEq A [(c, w)] [(c, w)] := by
  dsimp only [CobarEq, cobarNeg]
  have h1 : IsCobarBdry A ([(c, w), (K.neg c, w)] ++ cobarNeg A [(K.zero, w)]) := by
    have hlin := IsCobarBdry.lin_add (A := A) c (K.neg c) w
    rw [K.add_neg] at hlin
    exact hlin
  exact IsCobarBdry.sub_cancel h1 (IsCobarBdry.lin_zero w)

private theorem cobarEq_append {K : FieldData} (A : AugAlg K) {a₁ a₂ b₁ b₂ : Cobar0 K A}
    (ha : CobarEq A a₁ a₂) (hb : CobarEq A b₁ b₂) :
    CobarEq A (a₁ ++ b₁) (a₂ ++ b₂) := by
  dsimp only [CobarEq] at *
  rw [cobarNeg_append]
  have h1 : IsCobarBdry A ((a₁ ++ cobarNeg A a₂) ++ (b₁ ++ cobarNeg A b₂)) :=
    IsCobarBdry.append ha hb
  have h2 : IsCobarBdry A (a₁ ++ cobarNeg A a₂ ++ b₁ ++ cobarNeg A b₂) := by
    simpa only [List.append_assoc] using h1
  have h3 := bdry_swap_inner A h2
  simpa only [List.append_assoc] using h3

private theorem cobarEq_refl {K : FieldData} (A : AugAlg K) (z : Cobar0 K A) :
    CobarEq A z z := by
  induction z with
  | nil => exact IsCobarBdry.nil
  | cons t rest ih =>
    rcases t with ⟨c, w⟩
    exact cobarEq_append A (cobarEq_single_refl A c w) ih

private theorem cobarEq_trans {K : FieldData} (A : AugAlg K) {z₁ z₂ z₃ : Cobar0 K A}
    (h12 : CobarEq A z₁ z₂) (h23 : CobarEq A z₂ z₃) : CobarEq A z₁ z₃ := by
  dsimp only [CobarEq] at *
  have h1 := IsCobarBdry.append h12 h23
  have h2 : IsCobarBdry A (z₁ ++ (cobarNeg A z₂ ++ z₂) ++ cobarNeg A z₃) := by
    simpa only [List.append_assoc] using h1
  have h3 : IsCobarBdry A (z₁ ++ cobarNeg A z₃ ++ (cobarNeg A z₂ ++ z₂)) :=
    IsCobarBdry.swap_mid h2
  have h4 : IsCobarBdry A ((z₁ ++ cobarNeg A z₃) ++ cobarNeg A (z₂ ++ cobarNeg A z₂)) := by
    rw [cobarNeg_append, cobarNeg_neg]
    exact h3
  exact IsCobarBdry.sub_cancel h4 (cobarEq_refl A z₂)

private theorem cobarEq_term_reduce {K : FieldData} (A : AugAlg K)
    (c : K.Carrier) (w : List (AugElem A)) :
    ∃ (c₀ : K.Carrier) (a₀ : AugElem A),
      CobarEq A [(c, w)] [(c₀, []), (K.one, [a₀])] := by
  match w with
  | [] =>
    refine ⟨c, ⟨A.zero, a_aug_zero A⟩, ?_⟩
    dsimp only [CobarEq, cobarNeg]
    have h1 : IsCobarBdry A ([(c, []), (K.neg c, [])] ++ cobarNeg A [(K.one, [⟨A.zero, a_aug_zero A⟩])]) := by
      exact IsCobarBdry.append (cobarEq_single_refl A c [])
        (IsCobarBdry.lin_zero_elem (K.neg K.one) [] [] (a_aug_zero A))
    exact h1
  | [a] =>
    have hca : A.aug (A.smul c a.val) = K.zero := by rw [A.aug_smul, a.property, f_mul_zero]
    refine ⟨K.zero, ⟨A.smul c a.val, hca⟩, ?_⟩
    dsimp only [CobarEq, cobarNeg]
    have hsm : IsCobarBdry A [(c, [a]), (K.neg K.one, [⟨A.smul c a.val, hca⟩])] := by
      have h0 := IsCobarBdry.lin_smul_elem (A := A) (K.neg K.one) c [] [] a hca
      rw [f_neg_mul, K.one_mul, f_neg_neg] at h0
      exact bdry_swap A (z₁ := [(K.neg K.one, [⟨A.smul c a.val, hca⟩])]) (z₂ := [(c, [a])]) h0
    have hz : IsCobarBdry A [(K.neg K.zero, ([] : List (AugElem A)))] := by
      have hnz : K.neg K.zero = K.zero := f_neg_eq K (K.zero_add K.zero)
      rw [hnz]
      exact IsCobarBdry.lin_zero []
    have happ := IsCobarBdry.append hsm hz
    have hsw : IsCobarBdry A ([(c, [a])] ++ [(K.neg K.zero, [])] ++ [(K.neg K.one, [⟨A.smul c a.val, hca⟩])]) :=
      IsCobarBdry.swap_mid (z₁ := [(c, [a])])
        (z₂ := [(K.neg K.one, [⟨A.smul c a.val, hca⟩])]) (z₃ := [(K.neg K.zero, [])]) happ
    exact hsw
  | a :: b :: r =>
    have hab : A.aug (A.mul a.val b.val) = K.zero := by rw [A.aug_mul, a.property, f_zero_mul]
    have hstep : CobarEq A [(c, a :: b :: r)] [(c, ⟨A.mul a.val b.val, hab⟩ :: r)] := by
      dsimp only [CobarEq, cobarNeg]
      have hd := IsCobarBdry.d_bar (A := A) (K.neg c) [] r a b hab
      rw [f_neg_neg] at hd
      exact bdry_swap A (z₁ := [(K.neg c, ⟨A.mul a.val b.val, hab⟩ :: r)]) (z₂ := [(c, a :: b :: r)]) hd
    obtain ⟨c₀, a₀, ih⟩ := cobarEq_term_reduce A c (⟨A.mul a.val b.val, hab⟩ :: r)
    exact ⟨c₀, a₀, cobarEq_trans A hstep ih⟩

private theorem cobarEq_combine_nf {K : FieldData} (A : AugAlg K)
    (c₁ c₂ : K.Carrier) (a₁ a₂ : AugElem A) :
    ∃ (c₀ : K.Carrier) (a₀ : AugElem A),
      CobarEq A ([(c₁, []), (K.one, [a₁])] ++ [(c₂, []), (K.one, [a₂])])
        [(c₀, []), (K.one, [a₀])] := by
  have ha : A.aug (A.add a₁.val a₂.val) = K.zero := by
    rw [A.aug_add, a₁.property, a₂.property, K.zero_add]
  refine ⟨K.add c₁ c₂, ⟨A.add a₁.val a₂.val, ha⟩, ?_⟩
  dsimp only [CobarEq, cobarNeg]
  have hc : IsCobarBdry A [(c₁, []), (c₂, []), (K.neg (K.add c₁ c₂), [])] :=
    IsCobarBdry.lin_add c₁ c₂ []
  have hel : IsCobarBdry A [(K.one, [a₁]), (K.one, [a₂]), (K.neg K.one, [⟨A.add a₁.val a₂.val, ha⟩])] := by
    have h0 := IsCobarBdry.lin_add_elem (A := A) (K.neg K.one) [] [] a₁ a₂ ha
    rw [f_neg_neg] at h0
    exact bdry_swap A (z₁ := [(K.neg K.one, [⟨A.add a₁.val a₂.val, ha⟩])])
      (z₂ := [(K.one, [a₁]), (K.one, [a₂])]) h0
  have h1 := IsCobarBdry.append hc hel
  -- h1 : [(c1,[]), (c2,[]), (-(c1+c2),[])] ++ [(1,[a1]), (1,[a2]), (-1,[a1+a2])]
  -- Move (-(c1+c2),[]) past [(1,[a1]), (1,[a2])] to get [(c1,[]), (c2,[]), (1,[a1]), (1,[a2]), (-(c1+c2),[]), (-1,[a1+a2])]
  have h2 : IsCobarBdry A ([(c₁, []), (c₂, [])] ++ [(K.one, [a₁]), (K.one, [a₂])] ++
      [(K.neg (K.add c₁ c₂), [])] ++ [(K.neg K.one, [⟨A.add a₁.val a₂.val, ha⟩])]) :=
    bdry_swap_inner A (u := [(c₁, []), (c₂, [])]) (v := [(K.neg (K.add c₁ c₂), [])])
      (w := [(K.one, [a₁]), (K.one, [a₂])]) (r := [(K.neg K.one, [⟨A.add a₁.val a₂.val, ha⟩])]) h1
  -- Swap (c2,[]) and (1,[a1])
  have h3 : IsCobarBdry A ([(c₁, [])] ++ [(K.one, [a₁])] ++ [(c₂, [])] ++
      [(K.one, [a₂]), (K.neg (K.add c₁ c₂), []), (K.neg K.one, [⟨A.add a₁.val a₂.val, ha⟩])]) :=
    bdry_swap_inner A (u := [(c₁, [])]) (v := [(c₂, [])]) (w := [(K.one, [a₁])])
      (r := [(K.one, [a₂]), (K.neg (K.add c₁ c₂), []), (K.neg K.one, [⟨A.add a₁.val a₂.val, ha⟩])]) h2
  exact h3

private theorem cobarEq_normal_form {K : FieldData} (A : AugAlg K) (z : Cobar0 K A) :
    ∃ (c₀ : K.Carrier) (a₀ : AugElem A),
      CobarEq A z [(c₀, []), (K.one, [a₀])] := by
  induction z with
  | nil =>
    refine ⟨K.zero, ⟨A.zero, a_aug_zero A⟩, ?_⟩
    dsimp only [CobarEq, cobarNeg]
    have hnz : K.neg K.zero = K.zero := f_neg_eq K (K.zero_add K.zero)
    rw [hnz]
    exact IsCobarBdry.append (z₁ := [(K.zero, [])]) (IsCobarBdry.lin_zero [])
      (IsCobarBdry.lin_zero_elem (K.neg K.one) [] [] (a_aug_zero A))
  | cons t rest ih =>
    rcases t with ⟨c, w⟩
    obtain ⟨c₁, a₁, h1⟩ := cobarEq_term_reduce A c w
    obtain ⟨c₂, a₂, h2⟩ := ih
    obtain ⟨c₀, a₀, hc⟩ := cobarEq_combine_nf A c₁ c₂ a₁ a₂
    exact ⟨c₀, a₀, cobarEq_trans A (cobarEq_append A h1 h2) hc⟩

private theorem bdry_of_cobarEval_zero {K : FieldData} (A : AugAlg K) {z : Cobar0 K A}
    (hz : cobarEval A z = A.zero) : IsCobarBdry A z := by
  obtain ⟨c₀, a₀, heq⟩ := cobarEq_normal_form A z
  have heval := cobarEval_of_bdry A heq
  rw [cobarEval_append, cobarEval_neg, hz, A.zero_add] at heval
  have hnf_zero : cobarEval A [(c₀, []), (K.one, [a₀])] = A.zero := by
    have h := congrArg A.neg heval
    have hnn : ∀ u : A.Carrier, A.neg (A.neg u) = u := fun u => a_neg_eq A (a_neg_add A u)
    have hnz : A.neg A.zero = A.zero := a_neg_eq A (A.zero_add A.zero)
    rw [hnn, hnz] at h
    exact h
  dsimp only [cobarEval, wordProd] at hnf_zero
  rw [A.mul_one, A.one_smul, a_add_zero] at hnf_zero
  have hc0 : c₀ = K.zero := by
    have haug := congrArg A.aug hnf_zero
    rw [A.aug_add, A.aug_smul, A.aug_one, f_mul_one, a₀.property, f_add_zero, a_aug_zero] at haug
    exact haug
  have ha0 : a₀.val = A.zero := by
    rw [hc0, a_zero_smul, A.zero_add] at hnf_zero
    exact hnf_zero
  have hbdry_nf : IsCobarBdry A [(c₀, []), (K.one, [a₀])] := by
    rw [hc0]
    have ha_eq : a₀ = ⟨A.zero, a_aug_zero A⟩ := Subtype.ext ha0
    rw [ha_eq]
    exact IsCobarBdry.append (IsCobarBdry.lin_zero [])
      (IsCobarBdry.lin_zero_elem K.one [] [] (a_aug_zero A))
  exact IsCobarBdry.sub_cancel heq hbdry_nf

private theorem cobarEval_surj {K : FieldData} (A : AugAlg K) (x : A.Carrier) :
    ∃ z : Cobar0 K A, cobarEval A z = x := by
  let c := A.aug x
  let a := A.add x (A.neg (A.smul c A.one))
  have ha : A.aug a = K.zero := by
    dsimp only [a, c]
    rw [A.aug_add, a_aug_neg, A.aug_smul, A.aug_one, f_mul_one, K.add_neg]
  refine ⟨[(c, []), (K.one, [⟨a, ha⟩])], ?_⟩
  dsimp only [cobarEval, wordProd, a]
  rw [A.mul_one, A.one_smul, a_add_zero, A.add_comm (A.smul c A.one),
    A.add_assoc, a_neg_add, a_add_zero]

private theorem wordProd_inAugPower {K : FieldData} (A : AugAlg K) (w : List (AugElem A)) :
    InAugPower A w.length (wordProd A w) := by
  induction w with
  | nil => exact InAugPower.zero A.one
  | cons a w ih =>
    dsimp only [List.length_cons, wordProd]
    exact InAugPower.prod a.property ih

private theorem cobarFilt_iff_inAugPower {K : FieldData} (A : AugAlg K) (p : Nat) (x : A.Carrier) :
    (∃ z : Cobar0 K A, InCobarFilt p z ∧ cobarEval A z = x) ↔ InAugPower A p x := by
  constructor
  · rintro ⟨z, hfilt, rfl⟩
    induction z with
    | nil => exact InAugPower.zero_elem p
    | cons t rest ih =>
      rcases t with ⟨c, w⟩
      have hw : p ≤ w.length := hfilt (c, w) (List.Mem.head rest)
      have hrest : InCobarFilt p rest := fun s hs => hfilt s (List.Mem.tail _ hs)
      exact InAugPower.add (InAugPower.smul c (inAugPower_le A hw (wordProd_inAugPower A w))) (ih hrest)
  · intro hx
    induction hx with
    | zero u =>
      obtain ⟨z, hz⟩ := cobarEval_surj A u
      exact ⟨z, fun _ _ => Nat.zero_le _, hz⟩
    | zero_elem m =>
      exact ⟨[], fun _ h => (by cases h), rfl⟩
    | @prod m a y ha hy ih =>
      obtain ⟨z, hfilt, hval⟩ := ih
      refine ⟨z.map (fun t => (t.1, ⟨a, ha⟩ :: t.2)), ?_, ?_⟩
      · intro t ht
        rcases List.mem_map.mp ht with ⟨s, hs, rfl⟩
        exact Nat.succ_le_succ (hfilt s hs)
      · rw [← hval]
        clear hfilt hval hy
        induction z with
        | nil => simp only [List.map_nil, cobarEval, a_mul_zero]
        | cons s rest ihz =>
          rcases s with ⟨c, w⟩
          simp only [List.map_cons, cobarEval, wordProd, A.left_distrib, A.smul_mul_right, ihz]
    | add _ _ ih1 ih2 =>
      obtain ⟨z₁, hf1, hv1⟩ := ih1
      obtain ⟨z₂, hf2, hv2⟩ := ih2
      refine ⟨z₁ ++ z₂, ?_, ?_⟩
      · intro t ht
        rcases List.mem_append.mp ht with h | h
        · exact hf1 t h
        · exact hf2 t h
      · rw [cobarEval_append, hv1, hv2]
    | smul c _ ih =>
      obtain ⟨z, hfilt, hval⟩ := ih
      refine ⟨z.map (fun t => (K.mul c t.1, t.2)), ?_, ?_⟩
      · intro t ht
        rcases List.mem_map.mp ht with ⟨s, hs, rfl⟩
        exact hfilt s hs
      · rw [← hval]
        clear hfilt hval
        induction z with
        | nil => simp only [List.map_nil, cobarEval, a_smul_zero]
        | cons s rest ihz =>
          rcases s with ⟨d, w⟩
          simp only [List.map_cons, cobarEval, A.smul_add, A.mul_smul, ihz]

private theorem part1 :
    ∀ (K : FieldData) (A : AugAlg K),
      (∀ x : A.Carrier, ∃ z : Cobar0 K A, cobarEval A z = x) ∧
      (∀ z : Cobar0 K A, cobarEval A z = A.zero ↔ IsCobarBdry A z) ∧
      (∀ (p : Nat) (x : A.Carrier),
        (∃ z : Cobar0 K A, InCobarFilt p z ∧ cobarEval A z = x) ↔ InAugPower A p x) :=
  fun _ A =>
    ⟨cobarEval_surj A,
     fun _ => ⟨bdry_of_cobarEval_zero A, cobarEval_of_bdry A⟩,
     cobarFilt_iff_inAugPower A⟩

/-! ### Part 3: Explicit 5-dimensional weighted graded connected `F_2`-algebra witness -/

private def f2Field : FieldData where
  Carrier := Fin 2
  zero := 0
  one := 1
  add x y := x + y
  neg x := x
  mul x y := x * y
  inv x := x
  zero_ne_one := by decide
  add_assoc := by decide
  zero_add := by decide
  add_comm := by decide
  add_neg := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_comm := by decide
  left_distrib := by decide
  mul_inv := by decide

private def w5Add (a b : W5Carrier) : W5Carrier :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2.1 + b.2.2.2.1, a.2.2.2.2 + b.2.2.2.2)

private def w5Smul (c : Fin 2) (a : W5Carrier) : W5Carrier :=
  (c * a.1, c * a.2.1, c * a.2.2.1, c * a.2.2.2.1, c * a.2.2.2.2)

private def w5Proj (d : Nat) (a : W5Carrier) : W5Carrier :=
  match d with
  | 0 => (a.1, 0, 0, 0, 0)
  | 2 => (0, a.2.1, 0, 0, 0)
  | 3 => (0, 0, a.2.2.1, 0, 0)
  | 4 => (0, 0, 0, a.2.2.2.1, 0)
  | 6 => (0, 0, 0, 0, a.2.2.2.2)
  | _ => (0, 0, 0, 0, 0)

private theorem fin2_mul_assoc (a b c : Fin 2) : (a * b) * c = a * (b * c) := by
  revert a b c; decide
private theorem fin2_mul_left_comm (a b c : Fin 2) : a * (b * c) = b * (a * c) := by
  revert a b c; decide


private theorem fin2_add_assoc (a b c : Fin 2) : (a + b) + c = a + (b + c) := by
  revert a b c; decide

private theorem fin2_add_comm (a b : Fin 2) : a + b = b + a := by
  revert a b; decide
private instance : Std.Associative (α := Fin 2) (· + ·) := ⟨fin2_add_assoc⟩
private instance : Std.Commutative (α := Fin 2) (· + ·) := ⟨fin2_add_comm⟩

private theorem fin2_left_distrib (a b c : Fin 2) : a * (b + c) = a * b + a * c := by
  revert a b c; decide

private theorem fin2_right_distrib (a b c : Fin 2) : (a + b) * c = a * c + b * c := by
  revert a b c; decide

private theorem fin2_zero_add (a : Fin 2) : 0 + a = a := by revert a; decide
private theorem fin2_add_zero (a : Fin 2) : a + 0 = a := by revert a; decide
private theorem fin2_add_self (a : Fin 2) : a + a = 0 := by revert a; decide
private theorem fin2_one_mul (a : Fin 2) : 1 * a = a := by revert a; decide
private theorem fin2_mul_one (a : Fin 2) : a * 1 = a := by revert a; decide
private theorem fin2_zero_mul (a : Fin 2) : 0 * a = 0 := by revert a; decide
private theorem fin2_mul_zero (a : Fin 2) : a * 0 = 0 := by revert a; decide

private theorem w5_mul_assoc (x y z : W5Carrier) :
    w5Mul (w5Mul x y) z = w5Mul x (w5Mul y z) := by
  rcases x with ⟨x0, x1, x2, x3, x4⟩
  rcases y with ⟨y0, y1, y2, y3, y4⟩
  rcases z with ⟨z0, z1, z2, z3, z4⟩
  dsimp only [w5Mul]
  refine Prod.ext (fin2_mul_assoc x0 y0 z0) (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;>
    (dsimp only; simp only [fin2_left_distrib, fin2_right_distrib, fin2_mul_assoc]; ac_rfl)

private theorem w5_left_distrib (x y z : W5Carrier) :
    w5Mul x (w5Add y z) = w5Add (w5Mul x y) (w5Mul x z) := by
  rcases x with ⟨x0, x1, x2, x3, x4⟩
  rcases y with ⟨y0, y1, y2, y3, y4⟩
  rcases z with ⟨z0, z1, z2, z3, z4⟩
  dsimp only [w5Mul, w5Add]
  refine Prod.ext (fin2_left_distrib x0 y0 z0) (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;>
    (dsimp only; simp only [fin2_left_distrib]; ac_rfl)

private theorem w5_right_distrib (x y z : W5Carrier) :
    w5Mul (w5Add x y) z = w5Add (w5Mul x z) (w5Mul y z) := by
  rcases x with ⟨x0, x1, x2, x3, x4⟩
  rcases y with ⟨y0, y1, y2, y3, y4⟩
  rcases z with ⟨z0, z1, z2, z3, z4⟩
  dsimp only [w5Mul, w5Add]
  refine Prod.ext (fin2_right_distrib x0 y0 z0) (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;>
    (dsimp only; simp only [fin2_right_distrib]; ac_rfl)

private def w5Alg : GradedConnectedAlg f2Field where
  Carrier := W5Carrier
  zero := (0, 0, 0, 0, 0)
  one := (1, 0, 0, 0, 0)
  add := w5Add
  neg x := x
  mul := w5Mul
  smul := w5Smul
  aug x := x.1
  add_assoc := fun ⟨x0, x1, x2, x3, x4⟩ ⟨y0, y1, y2, y3, y4⟩ ⟨z0, z1, z2, z3, z4⟩ =>
    Prod.ext (fin2_add_assoc x0 y0 z0) (Prod.ext (fin2_add_assoc x1 y1 z1)
      (Prod.ext (fin2_add_assoc x2 y2 z2) (Prod.ext (fin2_add_assoc x3 y3 z3)
        (fin2_add_assoc x4 y4 z4))))
  zero_add := fun ⟨x0, x1, x2, x3, x4⟩ =>
    Prod.ext (fin2_zero_add x0) (Prod.ext (fin2_zero_add x1)
      (Prod.ext (fin2_zero_add x2) (Prod.ext (fin2_zero_add x3) (fin2_zero_add x4))))
  add_comm := fun ⟨x0, x1, x2, x3, x4⟩ ⟨y0, y1, y2, y3, y4⟩ =>
    Prod.ext (fin2_add_comm x0 y0) (Prod.ext (fin2_add_comm x1 y1)
      (Prod.ext (fin2_add_comm x2 y2) (Prod.ext (fin2_add_comm x3 y3) (fin2_add_comm x4 y4))))
  add_neg := fun ⟨x0, x1, x2, x3, x4⟩ =>
    Prod.ext (fin2_add_self x0) (Prod.ext (fin2_add_self x1)
      (Prod.ext (fin2_add_self x2) (Prod.ext (fin2_add_self x3) (fin2_add_self x4))))
  mul_assoc := w5_mul_assoc
  one_mul := fun ⟨x0, x1, x2, x3, x4⟩ => by
    dsimp only [w5Mul]
    simp only [fin2_one_mul, fin2_zero_mul, fin2_add_zero]
  mul_one := fun ⟨x0, x1, x2, x3, x4⟩ => by
    dsimp only [w5Mul]
    simp only [fin2_mul_one, fin2_mul_zero, fin2_zero_add, fin2_add_zero]
  left_distrib := w5_left_distrib
  right_distrib := w5_right_distrib
  one_smul := fun ⟨x0, x1, x2, x3, x4⟩ => by
    dsimp only [w5Smul, f2Field]; simp only [fin2_one_mul]
  mul_smul := fun c d ⟨x0, x1, x2, x3, x4⟩ =>
    Prod.ext (fin2_mul_assoc c d x0) (Prod.ext (fin2_mul_assoc c d x1)
      (Prod.ext (fin2_mul_assoc c d x2) (Prod.ext (fin2_mul_assoc c d x3) (fin2_mul_assoc c d x4))))
  smul_add := fun c ⟨x0, x1, x2, x3, x4⟩ ⟨y0, y1, y2, y3, y4⟩ =>
    Prod.ext (fin2_left_distrib c x0 y0) (Prod.ext (fin2_left_distrib c x1 y1)
      (Prod.ext (fin2_left_distrib c x2 y2) (Prod.ext (fin2_left_distrib c x3 y3)
        (fin2_left_distrib c x4 y4))))
  add_smul := fun c d ⟨x0, x1, x2, x3, x4⟩ =>
    Prod.ext (fin2_right_distrib c d x0) (Prod.ext (fin2_right_distrib c d x1)
      (Prod.ext (fin2_right_distrib c d x2) (Prod.ext (fin2_right_distrib c d x3)
        (fin2_right_distrib c d x4))))
  smul_mul_left := fun (c : Fin 2) ⟨x0, x1, x2, x3, x4⟩ ⟨y0, y1, y2, y3, y4⟩ => by
    dsimp only [w5Smul, w5Mul]
    refine Prod.ext (fin2_mul_assoc c x0 y0) (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;>
      (dsimp only; simp only [fin2_left_distrib, fin2_mul_assoc])
  smul_mul_right := fun (c : Fin 2) ⟨x0, x1, x2, x3, x4⟩ ⟨y0, y1, y2, y3, y4⟩ => by
    dsimp only [w5Smul, w5Mul]
    refine Prod.ext (fin2_mul_left_comm x0 c y0) (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;>
      (dsimp only; simp only [fin2_left_distrib, fin2_mul_left_comm _ c])
  aug_one := rfl
  aug_add _ _ := rfl
  aug_mul _ _ := rfl
  aug_smul _ _ := rfl
  proj := w5Proj
  proj_add d x y := by
    match d with
    | 0 => dsimp only [w5Proj, w5Add]; simp only [fin2_add_zero]
    | 2 => dsimp only [w5Proj, w5Add]; simp only [fin2_add_zero]
    | 3 => dsimp only [w5Proj, w5Add]; simp only [fin2_add_zero]
    | 4 => dsimp only [w5Proj, w5Add]; simp only [fin2_add_zero]
    | 6 => dsimp only [w5Proj, w5Add]; simp only [fin2_add_zero]
    | 1 | 5 | _ + 7 => rfl
  proj_smul d (c : Fin 2) x := by
    match d with
    | 0 => dsimp only [w5Proj, w5Smul]; simp only [fin2_mul_zero]
    | 2 => dsimp only [w5Proj, w5Smul]; simp only [fin2_mul_zero]
    | 3 => dsimp only [w5Proj, w5Smul]; simp only [fin2_mul_zero]
    | 4 => dsimp only [w5Proj, w5Smul]; simp only [fin2_mul_zero]
    | 6 => dsimp only [w5Proj, w5Smul]; simp only [fin2_mul_zero]
    | 1 | 5 | _ + 7 => dsimp only [w5Proj, w5Smul]; simp only [fin2_mul_zero]
  proj_zero_eq x := by
    dsimp only [w5Proj, w5Smul]
    simp only [fin2_mul_one, fin2_mul_zero]
  proj_mul_vanish p q x y hx hy d hd := by
    rcases x with ⟨x0, x1, x2, x3, x4⟩
    rcases y with ⟨y0, y1, y2, y3, y4⟩
    have hx0 : 0 < p → x0 = 0 := fun h => congrArg Prod.fst (hx 0 h)
    have hx1 : 2 < p → x1 = 0 := fun h => congrArg (fun t => t.2.1) (hx 2 h)
    have hx2 : 3 < p → x2 = 0 := fun h => congrArg (fun t => t.2.2.1) (hx 3 h)
    have hx3 : 4 < p → x3 = 0 := fun h => congrArg (fun t => t.2.2.2.1) (hx 4 h)
    have hx4 : 6 < p → x4 = 0 := fun h => congrArg (fun t => t.2.2.2.2) (hx 6 h)
    have hy0 : 0 < q → y0 = 0 := fun h => congrArg Prod.fst (hy 0 h)
    have hy1 : 2 < q → y1 = 0 := fun h => congrArg (fun t => t.2.1) (hy 2 h)
    have hy2 : 3 < q → y2 = 0 := fun h => congrArg (fun t => t.2.2.1) (hy 3 h)
    have hy3 : 4 < q → y3 = 0 := fun h => congrArg (fun t => t.2.2.2.1) (hy 4 h)
    have hy4 : 6 < q → y4 = 0 := fun h => congrArg (fun t => t.2.2.2.2) (hy 6 h)
    have hmul0 : ∀ a b : Fin 2, (a = 0 ∨ b = 0) → a * b = 0 := by
      intro a b h; rcases h with rfl | rfl; exact fin2_zero_mul b; exact fin2_mul_zero a
    match d with
    | 0 =>
      dsimp only [w5Proj, w5Mul]
      have h0 : x0 = 0 ∨ y0 = 0 := by
        by_cases hp : 0 < p
        · exact Or.inl (hx0 hp)
        · exact Or.inr (hy0 (by omega))
      rw [hmul0 _ _ h0]; rfl
    | 2 =>
      dsimp only [w5Proj, w5Mul]
      have h1 : x0 * y1 = 0 := hmul0 _ _ (if hp : 0 < p then Or.inl (hx0 hp) else Or.inr (hy1 (by omega)))
      have h2 : x1 * y0 = 0 := hmul0 _ _ (if hp : 2 < p then Or.inl (hx1 hp) else Or.inr (hy0 (by omega)))
      rw [h1, h2, fin2_add_zero]; rfl
    | 3 =>
      dsimp only [w5Proj, w5Mul]
      have h1 : x0 * y2 = 0 := hmul0 _ _ (if hp : 0 < p then Or.inl (hx0 hp) else Or.inr (hy2 (by omega)))
      have h2 : x2 * y0 = 0 := hmul0 _ _ (if hp : 3 < p then Or.inl (hx2 hp) else Or.inr (hy0 (by omega)))
      rw [h1, h2, fin2_add_zero]; rfl
    | 4 =>
      dsimp only [w5Proj, w5Mul]
      have h1 : x0 * y3 = 0 := hmul0 _ _ (if hp : 0 < p then Or.inl (hx0 hp) else Or.inr (hy3 (by omega)))
      have h2 : x1 * y1 = 0 := hmul0 _ _ (if hp : 2 < p then Or.inl (hx1 hp) else Or.inr (hy1 (by omega)))
      have h3 : x3 * y0 = 0 := hmul0 _ _ (if hp : 4 < p then Or.inl (hx3 hp) else Or.inr (hy0 (by omega)))
      rw [h1, h2, h3, fin2_add_zero, fin2_add_zero]; rfl
    | 6 =>
      dsimp only [w5Proj, w5Mul]
      have h1 : x0 * y4 = 0 := hmul0 _ _ (if hp : 0 < p then Or.inl (hx0 hp) else Or.inr (hy4 (by omega)))
      have h2 : x1 * y3 = 0 := hmul0 _ _ (if hp : 2 < p then Or.inl (hx1 hp) else Or.inr (hy3 (by omega)))
      have h3 : x2 * y2 = 0 := hmul0 _ _ (if hp : 3 < p then Or.inl (hx2 hp) else Or.inr (hy2 (by omega)))
      have h4 : x3 * y1 = 0 := hmul0 _ _ (if hp : 4 < p then Or.inl (hx3 hp) else Or.inr (hy1 (by omega)))
      have h5 : x4 * y0 = 0 := hmul0 _ _ (if hp : 6 < p then Or.inl (hx4 hp) else Or.inr (hy0 (by omega)))
      rw [h1, h2, h3, h4, h5, fin2_add_zero, fin2_add_zero, fin2_add_zero, fin2_add_zero]; rfl
    | 1 | 5 | _ + 7 => rfl

private def w5Fst (z : w5Alg.toAugAlg.Carrier) : Fin 2 := (z : W5Carrier).1
private def w5Snd (z : w5Alg.toAugAlg.Carrier) : Fin 2 := (z : W5Carrier).2.1
private def w5Thd (z : w5Alg.toAugAlg.Carrier) : Fin 2 := (z : W5Carrier).2.2.1

private theorem w5_inAugPower1_fst_aux {p : Nat} {z : w5Alg.toAugAlg.Carrier}
    (h : InAugPower w5Alg.toAugAlg p z) (hp : p = 1) : w5Fst z = 0 := by
  induction h with
  | zero _ => cases hp
  | zero_elem _ => rfl
  | @prod m a y ha _ _ =>
    change w5Fst a * w5Fst y = 0
    change w5Fst a = 0 at ha
    rw [ha, fin2_zero_mul]
  | add _ _ ih1 ih2 =>
    change w5Fst _ + w5Fst _ = (0 : Fin 2)
    rw [ih1 hp, ih2 hp, fin2_add_zero]
  | smul c _ ih =>
    let c' : Fin 2 := c
    change c' * w5Fst _ = (0 : Fin 2)
    rw [ih hp, fin2_mul_zero]

private theorem w5_inAugPower2_coords_aux {p : Nat} {z : w5Alg.toAugAlg.Carrier}
    (h : InAugPower w5Alg.toAugAlg p z) (hp : p = 2) :
    w5Fst z = 0 ∧ w5Snd z = 0 ∧ w5Thd z = 0 := by
  induction h with
  | zero _ => cases hp
  | zero_elem _ => exact ⟨rfl, rfl, rfl⟩
  | @prod m a y ha hy _ =>
    injection hp with hm
    have hy0 : w5Fst y = 0 := w5_inAugPower1_fst_aux hy hm
    have ha0 : w5Fst a = 0 := ha
    refine ⟨?_, ?_, ?_⟩
    · change w5Fst a * w5Fst y = 0; rw [ha0, fin2_zero_mul]
    · change w5Fst a * w5Snd y + w5Snd a * w5Fst y = 0; rw [ha0, hy0, fin2_zero_mul, fin2_mul_zero, fin2_add_zero]
    · change w5Fst a * w5Thd y + w5Thd a * w5Fst y = 0; rw [ha0, hy0, fin2_zero_mul, fin2_mul_zero, fin2_add_zero]
  | add _ _ ih1 ih2 =>
    obtain ⟨h10, h11, h12⟩ := ih1 hp
    obtain ⟨h20, h21, h22⟩ := ih2 hp
    refine ⟨?_, ?_, ?_⟩
    · change w5Fst _ + w5Fst _ = (0 : Fin 2); rw [h10, h20]; rfl
    · change w5Snd _ + w5Snd _ = (0 : Fin 2); rw [h11, h21]; rfl
    · change w5Thd _ + w5Thd _ = (0 : Fin 2); rw [h12, h22]; rfl
  | smul c _ ih =>
    obtain ⟨h0, h1, h2⟩ := ih hp
    let c' : Fin 2 := c
    refine ⟨?_, ?_, ?_⟩
    · change c' * w5Fst _ = (0 : Fin 2); rw [h0, fin2_mul_zero]
    · change c' * w5Snd _ = (0 : Fin 2); rw [h1, fin2_mul_zero]
    · change c' * w5Thd _ = (0 : Fin 2); rw [h2, fin2_mul_zero]

private theorem w5_inAugPower2_coords {z : w5Alg.toAugAlg.Carrier}
    (h : InAugPower w5Alg.toAugAlg 2 z) :
    w5Fst z = 0 ∧ w5Snd z = 0 ∧ w5Thd z = 0 :=
  w5_inAugPower2_coords_aux h rfl

private theorem w5_sq_zero_iff (a : W5Carrier) :
    w5Mul a a = (0, 0, 0, 0, 0) ↔
      a = (0, 0, 0, 0, 0) ∨ a = (0, 0, 0, 0, 1) ∨ a = (0, 0, 0, 1, 0) ∨ a = (0, 0, 0, 1, 1) := by
  rcases a with ⟨a0, a1, a2, a3, a4⟩
  revert a0 a1 a2 a3 a4
  decide

private theorem no_mul_bijection :
    ¬ ∃ f : W5Carrier → W5Carrier,
      (∀ a b, f a = f b → a = b) ∧
      (∀ y, ∃ a, f a = y) ∧
      (∀ a b, f (w5Mul a b) = grW5Mul (f a) (f b)) := by
  rintro ⟨f, hinj, hsurj, hmul⟩
  -- f preserves the unique absorbing element (0, 0, 0, 0, 0)
  have hf0 : f (0, 0, 0, 0, 0) = (0, 0, 0, 0, 0) := by
    have habs : ∀ y, grW5Mul (f (0, 0, 0, 0, 0)) y = f (0, 0, 0, 0, 0) := by
      intro y
      obtain ⟨b, rfl⟩ := hsurj y
      rw [← hmul]
      have h0 : w5Mul (0, 0, 0, 0, 0) b = (0, 0, 0, 0, 0) := by
        rcases b with ⟨b0, b1, b2, b3, b4⟩
        dsimp only [w5Mul]
        simp only [fin2_zero_mul, fin2_add_zero]
      rw [h0]
    have h1 := habs (0, 0, 0, 0, 0)
    have h2 : grW5Mul (f (0, 0, 0, 0, 0)) (0, 0, 0, 0, 0) = (0, 0, 0, 0, 0) := by
      rcases f (0, 0, 0, 0, 0) with ⟨c0, c1, c2, c3, c4⟩
      dsimp only [grW5Mul]
      simp only [fin2_mul_zero, fin2_add_zero]
    rw [h2] at h1
    exact h1.symm
  -- Five distinct square-zero elements in grW5Mul
  let b1 : W5Carrier := (0, 0, 0, 0, 0)
  let b2 : W5Carrier := (0, 0, 0, 0, 1)
  let b3 : W5Carrier := (0, 0, 0, 1, 0)
  let b4 : W5Carrier := (0, 0, 0, 1, 1)
  let b5 : W5Carrier := (0, 0, 1, 0, 0)
  obtain ⟨a1, ha1⟩ := hsurj b1
  obtain ⟨a2, ha2⟩ := hsurj b2
  obtain ⟨a3, ha3⟩ := hsurj b3
  obtain ⟨a4, ha4⟩ := hsurj b4
  obtain ⟨a5, ha5⟩ := hsurj b5
  have hsq : ∀ a b, f a = b → grW5Mul b b = (0, 0, 0, 0, 0) →
      a = (0, 0, 0, 0, 0) ∨ a = (0, 0, 0, 0, 1) ∨ a = (0, 0, 0, 1, 0) ∨ a = (0, 0, 0, 1, 1) := by
    intro a b hab hbb
    rw [← w5_sq_zero_iff]
    apply hinj
    rw [hmul, hab, hbb, hf0]
  have h1 := hsq a1 b1 ha1 rfl
  have h2 := hsq a2 b2 ha2 rfl
  have h3 := hsq a3 b3 ha3 rfl
  have h4 := hsq a4 b4 ha4 rfl
  have h5 := hsq a5 b5 ha5 rfl
  have hne : ∀ {x y : W5Carrier} {u v : W5Carrier}, f x = u → f y = v → u ≠ v → x ≠ y := by
    intro x y u v hxu hyv huv hxy
    subst hxy
    exact huv (hxu.symm.trans hyv)
  have h12 : a1 ≠ a2 := hne ha1 ha2 (by decide)
  have h13 : a1 ≠ a3 := hne ha1 ha3 (by decide)
  have h14 : a1 ≠ a4 := hne ha1 ha4 (by decide)
  have h15 : a1 ≠ a5 := hne ha1 ha5 (by decide)
  have h23 : a2 ≠ a3 := hne ha2 ha3 (by decide)
  have h24 : a2 ≠ a4 := hne ha2 ha4 (by decide)
  have h25 : a2 ≠ a5 := hne ha2 ha5 (by decide)
  have h34 : a3 ≠ a4 := hne ha3 ha4 (by decide)
  have h35 : a3 ≠ a5 := hne ha3 ha5 (by decide)
  have h45 : a4 ≠ a5 := hne ha4 ha5 (by decide)
  rcases h1 with rfl | rfl | rfl | rfl <;>
    rcases h2 with rfl | rfl | rfl | rfl <;>
    rcases h3 with rfl | rfl | rfl | rfl <;>
    rcases h4 with rfl | rfl | rfl | rfl <;>
    rcases h5 with rfl | rfl | rfl | rfl <;>
    first
    | exact h12 rfl | exact h13 rfl | exact h14 rfl | exact h15 rfl
    | exact h23 rfl | exact h24 rfl | exact h25 rfl
    | exact h34 rfl | exact h35 rfl | exact h45 rfl

private theorem part3 :
    ∃ (F2 : FieldData) (hF2 : F2.Carrier = Fin 2)
      (W : GradedConnectedAlg F2) (hW : W.Carrier = W5Carrier),
      (∀ x y : W.Carrier, cast hW (W.mul x y) = w5Mul (cast hW x) (cast hW y)) ∧
      (∀ x : W.Carrier, cast hF2 (W.aug x) = (cast hW x).1) ∧
      (∃ x : W.Carrier,
        cast hW x = (0, 0, 1, 0, 0) ∧
        InAugPower W.toAugAlg 1 x ∧
        ¬ InAugPower W.toAugAlg 2 x ∧
        W.mul x x ≠ W.zero ∧
        InAugPower W.toAugAlg 3 (W.mul x x)) ∧
      (¬ ∃ f : W5Carrier → W5Carrier,
        (∀ a b, f a = f b → a = b) ∧
        (∀ y, ∃ a, f a = y) ∧
        (∀ a b, f (w5Mul a b) = grW5Mul (f a) (f b))) := by
  refine ⟨f2Field, rfl, w5Alg, rfl, fun (_ _ : W5Carrier) => rfl, fun (_ : W5Carrier) => rfl, ?_, no_mul_bijection⟩
  refine ⟨(0, 0, 1, 0, 0), rfl, ?_, ?_, ?_, ?_⟩
  · have hx1 : w5Alg.mul (0, 0, 1, 0, 0) w5Alg.one = (0, 0, 1, 0, 0) :=
      w5Alg.mul_one (0, 0, 1, 0, 0)
    rw [← hx1]
    exact InAugPower.prod rfl (InAugPower.zero w5Alg.one)
  · intro h2
    have hc := (w5_inAugPower2_coords h2).2.2
    exact absurd hc (by decide)
  · show w5Mul (0, 0, 1, 0, 0) (0, 0, 1, 0, 0) ≠ (0, 0, 0, 0, 0)
    decide
  · have hy3 : w5Alg.mul (0, 0, 1, 0, 0) (0, 0, 1, 0, 0) =
        w5Alg.mul (0, 1, 0, 0, 0) (w5Alg.mul (0, 1, 0, 0, 0) (w5Alg.mul (0, 1, 0, 0, 0) w5Alg.one)) := rfl
    rw [hy3]
    exact InAugPower.prod rfl (InAugPower.prod rfl (InAugPower.prod rfl (InAugPower.zero w5Alg.one)))

end OMA.P_mo_232243

theorem OMA.solution : type_of% @OMA.S_mo_232243.main :=
  ⟨OMA.P_mo_232243.part1, OMA.P_mo_232243.part2, OMA.P_mo_232243.part3⟩
