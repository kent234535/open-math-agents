import OMAStatements.S_mo_449833

/-!
# Proof for mo-449833: Smooth Transition from Differential Graded Lie Algebras to `L_∞`-Algebras

Self-contained proof of `OMA.S_mo_449833.main`:
1. Bar coderivation theorem `π₁(D(D(xs))) = linfJacobi V b xs.length xs` via length analysis of
   `(i, n - i)`-unshuffles.
2. Exact `(i, j)`-unshuffle count `binom (i + j) i` via Pascal's recursion.
3. Exact DGLA specialization (`d² = 0`, graded Leibniz, graded Jacobi, and automatic vanishing
   for `n ≥ 4`) under truncation `b_k = 0` (`k ≥ 3`).
4. Explicit `n = 3` homotopy Jacobi identity for graded-symmetric `b₂, b₃`.
5. Concrete 4-generator graded `ℤ`-module `W4` with `(b₁, b₂, b₃, 0, ...)` satisfying `π₁ ∘ D² = 0`
   at all arities while `jacobiator W4 bW4 a a a = (0, 0, 0, 3) ≠ 0`.
-/

open OMA.S_mo_449833

-- ============================================================================
-- Section 1: Abelian Group, Sign, and List-Sum Lemmas
-- ============================================================================

private theorem dec_cases {P : Prop} [Decidable P] {Q : Prop}
    (h1 : P → Q) (h2 : ¬ P → Q) : Q :=
  if h : P then h1 h else h2 h

private theorem ab_add_zero (V : AbGrp) (x : V.Carrier) : V.add x V.zero = x := by
  rw [V.add_comm, V.zero_add]

private theorem ab_neg_zero (V : AbGrp) : V.neg V.zero = V.zero := by
  have h := V.add_neg V.zero
  rw [V.zero_add] at h
  exact h

private theorem ab_neg_neg (V : AbGrp) (x : V.Carrier) : V.neg (V.neg x) = x := by
  calc V.neg (V.neg x)
      = V.add V.zero (V.neg (V.neg x)) := (V.zero_add _).symm
    _ = V.add (V.add x (V.neg x)) (V.neg (V.neg x)) := by rw [V.add_neg]
    _ = V.add x (V.add (V.neg x) (V.neg (V.neg x))) := V.add_assoc _ _ _
    _ = V.add x V.zero := by rw [V.add_neg]
    _ = x := ab_add_zero V x

private theorem zsmulNat_zero (V : AbGrp) (n : Nat) : zsmulNat V n V.zero = V.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [zsmulNat]
    rw [ih, V.zero_add]

private theorem zsmul_zero_right (V : AbGrp) (k : Int) : zsmul V k V.zero = V.zero := by
  cases k with
  | ofNat n => exact zsmulNat_zero V n
  | negSucc n =>
    simp only [zsmul]
    rw [zsmulNat_zero, ab_neg_zero]

private theorem zsmul_one (V : AbGrp) (x : V.Carrier) : zsmul V 1 x = x := by
  change V.add V.zero x = x
  exact V.zero_add x

private theorem zsmul_neg_one (V : AbGrp) (x : V.Carrier) : zsmul V (-1) x = V.neg x := by
  change V.neg (V.add V.zero x) = V.neg x
  rw [V.zero_add]

private theorem signPow_eq_one_or_neg_one (k : Int) : signPow k = 1 ∨ signPow k = -1 := by
  simp only [signPow]
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem signPow_zero : signPow 0 = 1 := rfl

private theorem signPow_eq_of_mod2 (a b : Int) (h : a % 2 = b % 2) : signPow a = signPow b := by
  simp only [signPow, h]

private theorem signPow_add (a b : Int) : signPow (a + b) = signPow a * signPow b := by
  simp only [signPow]
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    have hab : (a + b) % 2 = 0 ∨ (a + b) % 2 = 1 := by omega
  · have h : (a + b) % 2 = 0 := by omega
    simp [ha, hb, h]
  · have h : (a + b) % 2 = 1 := by omega
    simp [ha, hb, h]
  · have h : (a + b) % 2 = 1 := by omega
    simp [ha, hb, h]
  · have h : (a + b) % 2 = 0 := by omega
    simp [ha, hb, h]

private theorem zsmul_sign_mul (V : AbGrp) {a b : Int}
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (x : V.Carrier) :
    zsmul V (a * b) x = zsmul V a (zsmul V b x) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · simp only [Int.mul_one, zsmul_one]
  · simp only [Int.one_mul, zsmul_one, zsmul_neg_one]
  · simp only [Int.mul_one, zsmul_one, zsmul_neg_one]
  · change zsmul V 1 x = zsmul V (-1) (zsmul V (-1) x)
    rw [zsmul_one, zsmul_neg_one, zsmul_neg_one, ab_neg_neg]

private theorem sumAb_append (V : AbGrp) (l1 l2 : List V.Carrier) :
    sumAb V (l1 ++ l2) = V.add (sumAb V l1) (sumAb V l2) := by
  induction l1 with
  | nil => exact (V.zero_add _).symm
  | cons x l1 ih =>
    simp only [List.cons_append, sumAb]
    rw [ih, V.add_assoc]

private theorem sumAb_zero_list (V : AbGrp) (l : List V.Carrier)
    (h : ∀ x ∈ l, x = V.zero) : sumAb V l = V.zero := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [sumAb]
    have hx : x = V.zero := h x (List.Mem.head l)
    have hl : sumAb V l = V.zero := ih (fun y hy => h y (List.Mem.tail x hy))
    rw [hx, hl, V.zero_add]

private theorem proj1_append (V : AbGrp) (w1 w2 : CoalgebraElem V) :
    proj1 V (w1 ++ w2) = V.add (proj1 V w1) (proj1 V w2) := by
  simp only [proj1, List.map_append, sumAb_append]

private theorem proj1_zero_of_len_ne_one (V : AbGrp) (w : CoalgebraElem V)
    (h : ∀ term ∈ w, term.2.length ≠ 1) : proj1 V w = V.zero := by
  simp only [proj1]
  refine sumAb_zero_list V _ (fun y hy => ?_)
  rcases List.mem_map.mp hy with ⟨term, hmem, rfl⟩
  have hne := h term hmem
  cases hlist : term.2 with
  | nil => rfl
  | cons a rest =>
    cases rest with
    | nil =>
      rw [hlist] at hne
      exact absurd rfl hne
    | cons b rest' => rfl

-- ============================================================================
-- Section 2: Unshuffle Properties and Exact Shuffle Count (Part 2)
-- ============================================================================

private theorem unshuffles_zero_right {α : Type} :
    ∀ (i : Nat) (xs : List (Int × α)), xs.length = i →
      unshuffles i 0 xs = [(1, xs, [])] := by
  intro i
  induction i with
  | zero =>
    intro xs hlen
    cases xs with
    | nil => rfl
    | cons _ _ => simp at hlen
  | succ i ih =>
    intro xs hlen
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      simp only [List.length_cons] at hlen
      simp only [unshuffles]
      rw [ih xs (by omega)]
      rfl

private theorem unshuffles_lens {α : Type} :
    ∀ (i j : Nat) (xs : List (Int × α)) (t : Int × List (Int × α) × List (Int × α)),
      t ∈ unshuffles i j xs → t.2.1.length = i ∧ t.2.2.length = j := by
  intro i
  induction i with
  | zero =>
    intro j
    induction j with
    | zero =>
      intro xs t ht
      cases xs with
      | nil =>
        simp only [unshuffles, List.mem_singleton] at ht
        subst ht
        exact ⟨rfl, rfl⟩
      | cons _ _ => simp [unshuffles] at ht
    | succ j ihj =>
      intro xs t ht
      cases xs with
      | nil => simp [unshuffles] at ht
      | cons x xs =>
        simp only [unshuffles, List.mem_map] at ht
        rcases ht with ⟨t0, ht0, rfl⟩
        have h := ihj xs t0 ht0
        exact ⟨h.1, by simp [h.2]⟩
  | succ i ihi =>
    intro j
    induction j with
    | zero =>
      intro xs t ht
      cases xs with
      | nil => simp [unshuffles] at ht
      | cons x xs =>
        simp only [unshuffles, List.mem_map] at ht
        rcases ht with ⟨t0, ht0, rfl⟩
        have h := ihi 0 xs t0 ht0
        exact ⟨by simp [h.1], h.2⟩
    | succ j ihj =>
      intro xs t ht
      cases xs with
      | nil => simp [unshuffles] at ht
      | cons x xs =>
        simp only [unshuffles, List.mem_append, List.mem_map] at ht
        rcases ht with ⟨t0, ht0, rfl⟩ | ⟨t0, ht0, rfl⟩
        · have h := ihi (j + 1) xs t0 ht0
          exact ⟨by simp [h.1], h.2⟩
        · have h := ihj xs t0 ht0
          exact ⟨h.1, by simp [h.2]⟩

private theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hgt : ∀ m k, m < k → binom m k = 0 := by
      intro m
      induction m with
      | zero =>
        intro k hk
        cases k with
        | zero => omega
        | succ k' => rfl
      | succ m ihm =>
        intro k hk
        cases k with
        | zero => omega
        | succ k' =>
          simp only [binom]
          rw [ihm k' (by omega), ihm (k' + 1) (by omega)]
    simp only [binom, ih, hgt n (n + 1) (by omega)]

private theorem unshuffles_length (α : Type) :
    ∀ (i j : Nat) (xs : List (Int × α)),
      xs.length = i + j → (unshuffles i j xs).length = binom (i + j) i := by
  intro i
  induction i with
  | zero =>
    intro j
    induction j with
    | zero =>
      intro xs hlen
      cases xs with
      | nil => rfl
      | cons _ _ => simp at hlen
    | succ j ihj =>
      intro xs hlen
      cases xs with
      | nil => simp at hlen
      | cons x xs =>
        simp only [List.length_cons] at hlen
        simp only [unshuffles, List.length_map]
        rw [ihj xs (by omega)]
        simp only [binom]
  | succ i ihi =>
    intro j
    induction j with
    | zero =>
      intro xs hlen
      rw [unshuffles_zero_right (i + 1) xs (by omega)]
      simp only [List.length_singleton, Nat.add_zero]
      exact (binom_self (i + 1)).symm
    | succ j ihj =>
      intro xs hlen
      cases xs with
      | nil => simp at hlen
      | cons x xs =>
        simp only [List.length_cons] at hlen
        simp only [unshuffles, List.length_append, List.length_map]
        have h1 := ihi (j + 1) xs (by omega)
        have h2 := ihj xs (by omega)
        rw [h1, h2]
        have hadd1 : i + (j + 1) = i + j + 1 := by omega
        have hadd2 : i + 1 + j = i + j + 1 := by omega
        have hadd3 : i + 1 + (j + 1) = (i + j + 1) + 1 := by omega
        rw [hadd1, hadd2, hadd3]
        simp only [binom]

-- ============================================================================
-- Section 3: Bar Coderivation Identity π₁(D(D(xs))) = linfJacobi (Part 1)
-- ============================================================================

private theorem mem_range1_lt {n i : Nat} (h : i ∈ range1 n) : 1 ≤ i ∧ i ≤ n := by
  induction n with
  | zero => simp [range1] at h
  | succ n ih =>
    simp only [range1, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · have := ih h; omega
    · omega

private theorem proj1_coderivWord_single (V : AbGrp) (b : OpFamily V) (c : Int)
    (w : List (DegElem V)) (hw : w.length ≥ 1) :
    proj1 V ((coderivWord V b w).map (fun out => (c * out.1, out.2))) =
      zsmul V c (b w.length w) := by
  cases hm : w.length with
  | zero => omega
  | succ m =>
    have hcw : coderivWord V b w =
        ((range1 m).flatMap (fun i =>
          (unshuffles i (m + 1 - i) w).map (fun t =>
            (t.1, (sumDeg t.2.1 + 1, b i t.2.1) :: t.2.2)))) ++
        ((unshuffles (m + 1) 0 w).map (fun t =>
          (t.1, (sumDeg t.2.1 + 1, b (m + 1) t.2.1) :: t.2.2))) := by
      simp only [coderivWord, hm, range1, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, Nat.sub_self]
    rw [hcw, List.map_append, proj1_append]
    have hfirst : proj1 V (((range1 m).flatMap (fun i =>
        (unshuffles i (m + 1 - i) w).map (fun t =>
          (t.1, (sumDeg t.2.1 + 1, b i t.2.1) :: t.2.2)))).map
        (fun out => (c * out.1, out.2))) = V.zero := by
      refine proj1_zero_of_len_ne_one V _ (fun term hterm => ?_)
      rcases List.mem_map.mp hterm with ⟨out, hout, rfl⟩
      rcases List.mem_flatMap.mp hout with ⟨i, hi, hout2⟩
      rcases List.mem_map.mp hout2 with ⟨t, ht, rfl⟩
      have hi_le := (mem_range1_lt hi).2
      have hlen := (unshuffles_lens i (m + 1 - i) w t ht).2
      simp only [List.length_cons]
      omega
    rw [hfirst, V.zero_add]
    rw [unshuffles_zero_right (m + 1) w hm]
    simp only [List.map_cons, List.map_nil, proj1, sumAb, Int.mul_one]
    exact ab_add_zero V (zsmul V c (b (m + 1) w))

private theorem proj1_coderiv_map (V : AbGrp) (b : OpFamily V) (terms : CoalgebraElem V)
    (hlen : ∀ term ∈ terms, term.2.length ≥ 1) :
    proj1 V (coderiv V b terms) =
      sumAb V (terms.map (fun term => zsmul V term.1 (b term.2.length term.2))) := by
  induction terms with
  | nil => rfl
  | cons term rest ih =>
    simp only [coderiv, List.flatMap_cons]
    rw [proj1_append]
    have h1 : proj1 V ((coderivWord V b term.2).map (fun out => (term.1 * out.1, out.2))) =
        zsmul V term.1 (b term.2.length term.2) :=
      proj1_coderivWord_single V b term.1 term.2 (hlen term (List.Mem.head rest))
    have h2 := ih (fun t ht => hlen t (List.Mem.tail term ht))
    change V.add _ (proj1 V (coderiv V b rest)) = _
    rw [h1, h2]
    rfl

private theorem bar_coderiv_eq_linfJacobi (V : AbGrp) (b : OpFamily V) (xs : List (DegElem V)) :
    proj1 V (coderiv V b (coderivWord V b xs)) = linfJacobi V b xs.length xs := by
  have hlen : ∀ term ∈ coderivWord V b xs, term.2.length ≥ 1 := by
    intro term hterm
    rcases List.mem_flatMap.mp hterm with ⟨i, _, hmem⟩
    rcases List.mem_map.mp hmem with ⟨t, _, rfl⟩
    simp
  rw [proj1_coderiv_map V b (coderivWord V b xs) hlen]
  simp only [coderivWord, linfJacobi, List.map_flatMap]
  congr 1
  have hcongr : ∀ (l : List Nat) (f g : Nat → List V.Carrier),
      (∀ i ∈ l, f i = g i) → l.flatMap f = l.flatMap g := by
    intro l f g hfg
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.flatMap_cons]
      rw [hfg a (List.Mem.head l), ih (fun i hi => hfg i (List.Mem.tail a hi))]
  refine hcongr (range1 xs.length) _ _ (fun i _ => ?_)
  rw [List.map_map]
  have hmap : ∀ (ts : List (Int × List (DegElem V) × List (DegElem V)))
      (f g : Int × List (DegElem V) × List (DegElem V) → V.Carrier),
      (∀ t ∈ ts, f t = g t) → ts.map f = ts.map g := by
    intro ts f g hfg
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      simp only [List.map_cons]
      rw [hfg t (List.Mem.head ts), ih (fun u hu => hfg u (List.Mem.tail t hu))]
  refine hmap (unshuffles i (xs.length - i) xs) _ _ (fun t ht => ?_)
  have htr : t.2.2.length = xs.length - i := (unshuffles_lens i (xs.length - i) xs t ht).2
  dsimp only [Function.comp_apply]
  have hlen_eq : ((sumDeg t.2.1 + 1, b i t.2.1) :: t.2.2).length = xs.length - i + 1 := by
    simp only [List.length_cons, htr]
  rw [hlen_eq]

-- ============================================================================
-- Section 4: DGLA Specialization (Part 3) and n = 3 Homotopy Jacobi (Part 4)
-- ============================================================================

private theorem signPow_leibniz (d1 d2 : Int) :
    signPow (d1 * d2) * signPow (d1 * (d2 + 1)) = signPow d1 := by
  rw [← signPow_add]
  refine signPow_eq_of_mod2 _ _ ?_
  have h : d1 * d2 + d1 * (d2 + 1) = 2 * (d1 * d2) + d1 := by
    rw [Int.mul_add, Int.mul_one]
    omega
  rw [h]
  omega

private theorem signPow_jacobi_mid (d1 d2 d3 : Int) :
    signPow (d2 * d3) * signPow (d1 * d3) = signPow (d3 * (d1 + d2)) := by
  rw [← signPow_add]
  refine signPow_eq_of_mod2 _ _ ?_
  have h : d2 * d3 + d1 * d3 = d3 * (d1 + d2) := by
    rw [Int.mul_add, Int.mul_comm d3 d1, Int.mul_comm d3 d2]
    omega
  rw [h]

private theorem signPow_homotopy_third (d1 d2 d3 : Int) :
    signPow (d2 * d3) * signPow (d1 * d3) * signPow (d1 * (d3 + 1)) * signPow (d2 * (d3 + 1)) =
    signPow (d1 + d2) := by
  rw [← signPow_add, ← signPow_add, ← signPow_add]
  refine signPow_eq_of_mod2 _ _ ?_
  have h : d2 * d3 + d1 * d3 + d1 * (d3 + 1) + d2 * (d3 + 1) =
      2 * (d1 * d3 + d2 * d3) + (d1 + d2) := by
    rw [Int.mul_add, Int.mul_add, Int.mul_one, Int.mul_one]
    omega
  rw [h]
  omega

private theorem linfJacobi_1 (V : AbGrp) (b : OpFamily V) (x : DegElem V) :
    linfJacobi V b 1 [x] = b 1 [(x.1 + 1, b 1 [x])] := by
  change V.add (zsmul V 1 (b 1 [(x.1 + 0 + 1, b 1 [x])])) V.zero = b 1 [(x.1 + 1, b 1 [x])]
  rw [Int.add_zero, zsmul_one, ab_add_zero]

private theorem linfJacobi_2 (V : AbGrp) (b : OpFamily V) (hsym2 : IsSym2 V b) (x y : DegElem V) :
    linfJacobi V b 2 [x, y] =
      V.add (V.add (b 2 [(x.1 + 1, b 1 [x]), y])
                   (zsmul V (signPow x.1) (b 2 [x, (y.1 + 1, b 1 [y])])))
            (b 1 [(x.1 + y.1 + 1, b 2 [x, y])]) := by
  change V.add (zsmul V 1 (b 2 [(x.1 + 0 + 1, b 1 [x]), y]))
    (V.add (zsmul V (1 * signPow (x.1 * (y.1 + 0))) (b 2 [(y.1 + 0 + 1, b 1 [y]), x]))
      (V.add (zsmul V 1 (b 1 [(x.1 + (y.1 + 0) + 1, b 2 [x, y])])) V.zero)) = _
  simp only [Int.add_zero, Int.one_mul, zsmul_one]
  rw [ab_add_zero, V.add_assoc]
  rw [hsym2 x (y.1 + 1, b 1 [y])]
  rw [← zsmul_sign_mul V (signPow_eq_one_or_neg_one _) (signPow_eq_one_or_neg_one _)]
  rw [signPow_leibniz x.1 y.1, ← V.add_assoc]

private theorem b2_zsmul_sign_left (V : AbGrp) (b : OpFamily V) (hneg2 : IsNegLin2 V b)
    {s : Int} (hs : s = 1 ∨ s = -1) (d : Int) (v : V.Carrier) (w : DegElem V) :
    b 2 [(d, zsmul V s v), w] = zsmul V s (b 2 [(d, v), w]) := by
  rcases hs with rfl | rfl
  · simp only [zsmul_one]
  · simp only [zsmul_neg_one]
    exact hneg2 d v w

private theorem ab_reassoc7 (V : AbGrp) (t1 t2 t3 t4 t5 t6 t7 : V.Carrier) :
    V.add t1 (V.add t2 (V.add t3 (V.add t4 (V.add t5 (V.add t6 t7))))) =
    V.add (V.add (V.add t1 (V.add t2 t3)) (V.add t4 (V.add t6 t5))) t7 := by
  have h567 : V.add t5 (V.add t6 t7) = V.add (V.add t6 t5) t7 := by
    rw [← V.add_assoc, V.add_comm t5 t6]
  rw [h567]
  rw [← V.add_assoc t4 (V.add t6 t5) t7]
  rw [← V.add_assoc t3 (V.add t4 (V.add t6 t5)) t7]
  rw [← V.add_assoc t2 (V.add t3 (V.add t4 (V.add t6 t5))) t7]
  rw [← V.add_assoc t1 (V.add t2 (V.add t3 (V.add t4 (V.add t6 t5)))) t7]
  congr 1
  rw [V.add_assoc t1 (V.add t2 t3) (V.add t4 (V.add t6 t5))]
  congr 1
  rw [V.add_assoc t2 t3 (V.add t4 (V.add t6 t5))]

private theorem linfJacobi_3_general (V : AbGrp) (b : OpFamily V)
    (hsym2 : IsSym2 V b) (hneg2 : IsNegLin2 V b) (hsym3 : IsSym3 V b) (x y z : DegElem V) :
    linfJacobi V b 3 [x, y, z] =
      V.add
        (V.add
          (V.add (b 3 [(x.1 + 1, b 1 [x]), y, z])
                 (V.add (zsmul V (signPow x.1) (b 3 [x, (y.1 + 1, b 1 [y]), z]))
                        (zsmul V (signPow (x.1 + y.1)) (b 3 [x, y, (z.1 + 1, b 1 [z])]))))
          (jacobiator V b x y z))
        (b 1 [(x.1 + y.1 + z.1 + 1, b 3 [x, y, z])]) := by
  change
    V.add (zsmul V 1 (b 3 [(x.1 + 0 + 1, b 1 [x]), y, z]))
      (V.add (zsmul V (1 * signPow (x.1 * (y.1 + 0))) (b 3 [(y.1 + 0 + 1, b 1 [y]), x, z]))
        (V.add (zsmul V (1 * signPow (y.1 * (z.1 + 0)) * signPow (x.1 * (z.1 + 0)))
                  (b 3 [(z.1 + 0 + 1, b 1 [z]), x, y]))
          (V.add (zsmul V 1 (b 2 [(x.1 + (y.1 + 0) + 1, b 2 [x, y]), z]))
            (V.add (zsmul V (1 * signPow (y.1 * (z.1 + 0))) (b 2 [(x.1 + (z.1 + 0) + 1, b 2 [x, z]), y]))
              (V.add (zsmul V (1 * signPow (x.1 * (y.1 + (z.1 + 0)))) (b 2 [(y.1 + (z.1 + 0) + 1, b 2 [y, z]), x]))
                (V.add (zsmul V 1 (b 1 [(x.1 + (y.1 + (z.1 + 0)) + 1, b 3 [x, y, z])])) V.zero)))))) = _
  simp only [Int.add_zero, Int.one_mul, zsmul_one]
  rw [ab_add_zero]
  have ht2 : zsmul V (signPow (x.1 * y.1)) (b 3 [(y.1 + 1, b 1 [y]), x, z]) =
      zsmul V (signPow x.1) (b 3 [x, (y.1 + 1, b 1 [y]), z]) := by
    rw [hsym3.1 x (y.1 + 1, b 1 [y]) z]
    rw [← zsmul_sign_mul V (signPow_eq_one_or_neg_one _) (signPow_eq_one_or_neg_one _)]
    rw [signPow_leibniz x.1 y.1]
  have ht3 : zsmul V (signPow (y.1 * z.1) * signPow (x.1 * z.1)) (b 3 [(z.1 + 1, b 1 [z]), x, y]) =
      zsmul V (signPow (x.1 + y.1)) (b 3 [x, y, (z.1 + 1, b 1 [z])]) := by
    rw [hsym3.1 x (z.1 + 1, b 1 [z]) y, hsym3.2 x y (z.1 + 1, b 1 [z])]
    have hs1 : signPow (y.1 * z.1) * signPow (x.1 * z.1) = 1 ∨
        signPow (y.1 * z.1) * signPow (x.1 * z.1) = -1 := by
      rcases signPow_eq_one_or_neg_one (y.1 * z.1) with h1 | h1 <;>
        rcases signPow_eq_one_or_neg_one (x.1 * z.1) with h2 | h2 <;> simp [h1, h2]
    rw [← zsmul_sign_mul V (signPow_eq_one_or_neg_one _) (signPow_eq_one_or_neg_one _)]
    have hs2 : signPow (x.1 * (z.1 + 1)) * signPow (y.1 * (z.1 + 1)) = 1 ∨
        signPow (x.1 * (z.1 + 1)) * signPow (y.1 * (z.1 + 1)) = -1 := by
      rcases signPow_eq_one_or_neg_one (x.1 * (z.1 + 1)) with h1 | h1 <;>
        rcases signPow_eq_one_or_neg_one (y.1 * (z.1 + 1)) with h2 | h2 <;> simp [h1, h2]
    rw [← zsmul_sign_mul V hs1 hs2]
    have hmul : signPow (y.1 * z.1) * signPow (x.1 * z.1) *
        (signPow (x.1 * (z.1 + 1)) * signPow (y.1 * (z.1 + 1))) =
        signPow (y.1 * z.1) * signPow (x.1 * z.1) *
        signPow (x.1 * (z.1 + 1)) * signPow (y.1 * (z.1 + 1)) := by
      rw [← Int.mul_assoc]
    rw [hmul, signPow_homotopy_third x.1 y.1 z.1]
  have ht5 : zsmul V (signPow (y.1 * z.1)) (b 2 [(x.1 + z.1 + 1, b 2 [x, z]), y]) =
      zsmul V (signPow (z.1 * (x.1 + y.1))) (b 2 [(z.1 + x.1 + 1, b 2 [z, x]), y]) := by
    rw [hsym2 z x, b2_zsmul_sign_left V b hneg2 (signPow_eq_one_or_neg_one _)]
    rw [← zsmul_sign_mul V (signPow_eq_one_or_neg_one _) (signPow_eq_one_or_neg_one _)]
    rw [Int.mul_comm z.1 x.1, signPow_jacobi_mid x.1 y.1 z.1, Int.add_comm x.1 z.1]
  have ht7 : b 1 [(x.1 + (y.1 + z.1) + 1, b 3 [x, y, z])] =
      b 1 [(x.1 + y.1 + z.1 + 1, b 3 [x, y, z])] := by
    rw [← Int.add_assoc]
  rw [ht2, ht3, ht5, ht7]
  simp only [jacobiator]
  exact ab_reassoc7 V _ _ _ _ _ _ _

private theorem linfJacobi_ge4_trunc (V : AbGrp) (b : OpFamily V)
    (hzero : VanishesOnZero V b) (htrunc : ∀ k, k ≥ 3 → ∀ l, b k l = V.zero)
    (n : Nat) (xs : List (DegElem V)) (hn : n ≥ 4) :
    linfJacobi V b n xs = V.zero := by
  simp only [linfJacobi]
  refine sumAb_zero_list V _ (fun y hy => ?_)
  rcases List.mem_flatMap.mp hy with ⟨i, hi, hy2⟩
  rcases List.mem_map.mp hy2 with ⟨t, _, rfl⟩
  have hi_bounds := mem_range1_lt hi
  refine dec_cases (P := n - i + 1 ≥ 3) (fun hbig => ?_) (fun hbig => ?_)
  · rw [htrunc (n - i + 1) hbig, zsmul_zero_right]
  · have hi3 : i ≥ 3 := by omega
    rw [htrunc i hi3]
    rw [hzero (n - i + 1) _ ⟨sumDeg t.2.1 + 1, List.Mem.head _⟩, zsmul_zero_right]

-- ============================================================================
-- Section 5: Concrete Non-DGLA L_∞-Algebra Witness (Part 5)
-- ============================================================================

private abbrev W4C := Int × Int × Int × Int

private abbrev W4 : AbGrp where
  Carrier := W4C
  zero := (0, 0, 0, 0)
  add := fun x y => (x.1 + y.1, x.2.1 + y.2.1, x.2.2.1 + y.2.2.1, x.2.2.2 + y.2.2.2)
  neg := fun x => (-x.1, -x.2.1, -x.2.2.1, -x.2.2.2)
  add_comm := fun x y => by simp [Int.add_comm]
  add_assoc := fun x y z => by simp [Int.add_assoc]
  zero_add := fun x => by simp
  add_neg := fun x => by simp [Int.add_right_neg]

private theorem zsmul_W4_zero (k : Int) : zsmul W4 k (0, 0, 0, 0) = (0, 0, 0, 0) :=
  zsmul_zero_right W4 k

private def bW4_1 (d : Int) (v : W4C) : W4C :=
  if d = 1 then (0, 0, 0, v.2.2.1) else (0, 0, 0, 0)

private def bW4_2 (d1 : Int) (v1 : W4C) (d2 : Int) (v2 : W4C) : W4C :=
  if d1 = 0 ∧ d2 = 0 then (0, v1.1 * v2.1, 0, 0)
  else if d1 = 0 ∧ d2 = 1 then (0, 0, 0, v1.1 * v2.2.1)
  else if d1 = 1 ∧ d2 = 0 then (0, 0, 0, v1.2.1 * v2.1)
  else (0, 0, 0, 0)

private def bW4_3 (d1 : Int) (v1 : W4C) (d2 : Int) (v2 : W4C) (d3 : Int) (v3 : W4C) : W4C :=
  if d1 = 0 ∧ d2 = 0 ∧ d3 = 0 then (0, 0, -3 * v1.1 * v2.1 * v3.1, 0)
  else (0, 0, 0, 0)

private def bW4 : OpFamily W4
  | 1, [x] => bW4_1 x.1 x.2
  | 2, [x, y] => bW4_2 x.1 x.2 y.1 y.2
  | 3, [x, y, z] => bW4_3 x.1 x.2 y.1 y.2 z.1 z.2
  | _, _ => (0, 0, 0, 0)

private theorem bW4_sym2 : IsSym2 W4 bW4 := by
  intro ⟨dx, ax, bx, ux, cx⟩ ⟨dy, ay, by_, uy, cy⟩
  let vx : W4C := (ax, bx, ux, cx); let vy : W4C := (ay, by_, uy, cy)
  change bW4_2 dy vy dx vx = zsmul W4 (signPow (dx * dy)) (bW4_2 dx vx dy vy)
  unfold bW4_2
  refine dec_cases (P := dx = 0 ∧ dy = 0) (fun h00 => ?_) (fun h00 => ?_)
  · rcases h00 with ⟨hx, hy⟩
    rw [if_pos ⟨hy, hx⟩, if_pos ⟨hx, hy⟩, hx, hy, Int.mul_zero, signPow_zero, zsmul_one, Int.mul_comm vy.1 vx.1]
  · refine dec_cases (P := dx = 0 ∧ dy = 1) (fun h01 => ?_) (fun h01 => ?_)
    · rcases h01 with ⟨hx, hy⟩
      have hn1 : ¬ (dy = 0 ∧ dx = 0) := by omega
      have hn2 : ¬ (dy = 0 ∧ dx = 1) := by omega
      rw [if_neg hn1, if_neg hn2, if_pos ⟨hy, hx⟩, if_neg h00, if_pos ⟨hx, hy⟩,
        hx, hy, Int.zero_mul, signPow_zero, zsmul_one, Int.mul_comm vy.2.1 vx.1]
    · refine dec_cases (P := dx = 1 ∧ dy = 0) (fun h10 => ?_) (fun h10 => ?_)
      · rcases h10 with ⟨hx, hy⟩
        have hn1 : ¬ (dy = 0 ∧ dx = 0) := by omega
        rw [if_neg hn1, if_pos ⟨hy, hx⟩, if_neg h00, if_neg h01, if_pos ⟨hx, hy⟩,
          hx, hy, Int.mul_zero, signPow_zero, zsmul_one, Int.mul_comm vy.1 vx.2.1]
      · have h00' : ¬ (dy = 0 ∧ dx = 0) := fun h => h00 ⟨h.2, h.1⟩
        have h01' : ¬ (dy = 0 ∧ dx = 1) := fun h => h10 ⟨h.2, h.1⟩
        have h10' : ¬ (dy = 1 ∧ dx = 0) := fun h => h01 ⟨h.2, h.1⟩
        rw [if_neg h00', if_neg h01', if_neg h10', if_neg h00, if_neg h01, if_neg h10]
        exact (zsmul_zero_right W4 _).symm

private theorem bW4_negLin2 : IsNegLin2 W4 bW4 := by
  intro d v ⟨dw, vw⟩
  change bW4_2 d (W4.neg v) dw vw = W4.neg (bW4_2 d v dw vw)
  unfold bW4_2
  refine dec_cases (P := d = 0 ∧ dw = 0) (fun h00 => ?_) (fun h00 => ?_)
  · rw [if_pos h00, if_pos h00]; simp only [Int.neg_zero, Int.neg_mul]
  · refine dec_cases (P := d = 0 ∧ dw = 1) (fun h01 => ?_) (fun h01 => ?_)
    · rw [if_neg h00, if_pos h01, if_neg h00, if_pos h01]; simp only [Int.neg_zero, Int.neg_mul]
    · refine dec_cases (P := d = 1 ∧ dw = 0) (fun h10 => ?_) (fun h10 => ?_)
      · rw [if_neg h00, if_neg h01, if_pos h10, if_neg h00, if_neg h01, if_pos h10]
        simp only [Int.neg_zero, Int.neg_mul]
      · rw [if_neg h00, if_neg h01, if_neg h10, if_neg h00, if_neg h01, if_neg h10]
        rfl

private theorem bW4_sym3 : IsSym3 W4 bW4 := by
  refine ⟨?_, ?_⟩
  · intro ⟨dx, ax, bx, ux, cx⟩ ⟨dy, ay, by_, uy, cy⟩ ⟨dz, az, bz, uz, cz⟩
    let vx : W4C := (ax, bx, ux, cx); let vy : W4C := (ay, by_, uy, cy); let vz : W4C := (az, bz, uz, cz)
    change bW4_3 dy vy dx vx dz vz = zsmul W4 (signPow (dx * dy)) (bW4_3 dx vx dy vy dz vz)
    unfold bW4_3
    refine dec_cases (P := dx = 0 ∧ dy = 0 ∧ dz = 0) (fun h => ?_) (fun h => ?_)
    · rcases h with ⟨hx, hy, hz⟩
      rw [if_pos ⟨hy, hx, hz⟩, if_pos ⟨hx, hy, hz⟩, hx, hy, Int.mul_zero, signPow_zero, zsmul_one]
      have hm : -3 * vy.1 * vx.1 * vz.1 = -3 * vx.1 * vy.1 * vz.1 := by
        rw [Int.mul_right_comm (-3) vy.1 vx.1]
      rw [hm]
    · have h' : ¬ (dy = 0 ∧ dx = 0 ∧ dz = 0) := fun ⟨hy, hx, hz⟩ => h ⟨hx, hy, hz⟩
      rw [if_neg h', if_neg h]
      exact (zsmul_zero_right W4 _).symm
  · intro ⟨dx, ax, bx, ux, cx⟩ ⟨dy, ay, by_, uy, cy⟩ ⟨dz, az, bz, uz, cz⟩
    let vx : W4C := (ax, bx, ux, cx); let vy : W4C := (ay, by_, uy, cy); let vz : W4C := (az, bz, uz, cz)
    change bW4_3 dx vx dz vz dy vy = zsmul W4 (signPow (dy * dz)) (bW4_3 dx vx dy vy dz vz)
    unfold bW4_3
    refine dec_cases (P := dx = 0 ∧ dy = 0 ∧ dz = 0) (fun h => ?_) (fun h => ?_)
    · rcases h with ⟨hx, hy, hz⟩
      rw [if_pos ⟨hx, hz, hy⟩, if_pos ⟨hx, hy, hz⟩, hy, hz, Int.mul_zero, signPow_zero, zsmul_one]
      have hm : -3 * vx.1 * vz.1 * vy.1 = -3 * vx.1 * vy.1 * vz.1 := by
        rw [Int.mul_right_comm (-3 * vx.1) vz.1 vy.1]
      rw [hm]
    · have h' : ¬ (dx = 0 ∧ dz = 0 ∧ dy = 0) := fun ⟨hx, hz, hy⟩ => h ⟨hx, hy, hz⟩
      rw [if_neg h', if_neg h]
      exact (zsmul_zero_right W4 _).symm

private theorem bW4_comp1 (k : Nat) (l : List (DegElem W4)) : (bW4 k l).1 = 0 := by
  cases k with
  | zero => rfl
  | succ k =>
    cases k with
    | zero =>
      cases l with
      | nil => rfl
      | cons x l1 =>
        cases l1 with
        | nil =>
          rcases x with ⟨dx, ax, bx, ux, cx⟩
          let vx : W4C := (ax, bx, ux, cx)
          change (bW4_1 dx vx).1 = 0; unfold bW4_1
          refine dec_cases (P := dx = 1) (fun h => by rw [if_pos h]) (fun h => by rw [if_neg h])
        | cons _ _ => rfl
    | succ k =>
      cases k with
      | zero =>
        cases l with
        | nil => rfl
        | cons x l1 =>
          cases l1 with
          | nil => rfl
          | cons y l2 =>
            cases l2 with
            | nil =>
              rcases x with ⟨dx, ax, bx, ux, cx⟩; rcases y with ⟨dy, ay, by_, uy, cy⟩
              let vx : W4C := (ax, bx, ux, cx); let vy : W4C := (ay, by_, uy, cy)
              change (bW4_2 dx vx dy vy).1 = 0; unfold bW4_2
              refine dec_cases (P := dx = 0 ∧ dy = 0) (fun h => by rw [if_pos h]) (fun h => ?_)
              rw [if_neg h]
              refine dec_cases (P := dx = 0 ∧ dy = 1) (fun h2 => by rw [if_pos h2]) (fun h2 => ?_)
              rw [if_neg h2]
              refine dec_cases (P := dx = 1 ∧ dy = 0) (fun h3 => by rw [if_pos h3]) (fun h3 => by rw [if_neg h3])
            | cons _ _ => rfl
      | succ k =>
        cases k with
        | zero =>
          cases l with
          | nil => rfl
          | cons x l1 =>
            cases l1 with
            | nil => rfl
            | cons y l2 =>
              cases l2 with
              | nil => rfl
              | cons z l3 =>
                cases l3 with
                | nil =>
                  rcases x with ⟨dx, ax, bx, ux, cx⟩; rcases y with ⟨dy, ay, by_, uy, cy⟩; rcases z with ⟨dz, az, bz, uz, cz⟩
                  let vx : W4C := (ax, bx, ux, cx); let vy : W4C := (ay, by_, uy, cy); let vz : W4C := (az, bz, uz, cz)
                  change (bW4_3 dx vx dy vy dz vz).1 = 0; unfold bW4_3
                  refine dec_cases (P := dx = 0 ∧ dy = 0 ∧ dz = 0)
                    (fun h => by rw [if_pos h]) (fun h => by rw [if_neg h])
                | cons _ _ => rfl
        | succ _ => rfl

private theorem bW4_comp2_of_ne2 (k : Nat) (l : List (DegElem W4)) (hk : k ≠ 2) :
    (bW4 k l).2.1 = 0 := by
  cases k with
  | zero => rfl
  | succ k =>
    cases k with
    | zero =>
      cases l with
      | nil => rfl
      | cons x l1 =>
        cases l1 with
        | nil =>
          rcases x with ⟨dx, ax, bx, ux, cx⟩
          let vx : W4C := (ax, bx, ux, cx)
          change (bW4_1 dx vx).2.1 = 0; unfold bW4_1
          refine dec_cases (P := dx = 1) (fun h => by rw [if_pos h]) (fun h => by rw [if_neg h])
        | cons _ _ => rfl
    | succ k =>
      cases k with
      | zero => exact absurd rfl hk
      | succ k =>
        cases k with
        | zero =>
          cases l with
          | nil => rfl
          | cons x l1 =>
            cases l1 with
            | nil => rfl
            | cons y l2 =>
              cases l2 with
              | nil => rfl
              | cons z l3 =>
                cases l3 with
                | nil =>
                  rcases x with ⟨dx, ax, bx, ux, cx⟩; rcases y with ⟨dy, ay, by_, uy, cy⟩; rcases z with ⟨dz, az, bz, uz, cz⟩
                  let vx : W4C := (ax, bx, ux, cx); let vy : W4C := (ay, by_, uy, cy); let vz : W4C := (az, bz, uz, cz)
                  change (bW4_3 dx vx dy vy dz vz).2.1 = 0; unfold bW4_3
                  refine dec_cases (P := dx = 0 ∧ dy = 0 ∧ dz = 0)
                    (fun h => by rw [if_pos h]) (fun h => by rw [if_neg h])
                | cons _ _ => rfl
        | succ _ => rfl

private theorem bW4_comp3_of_ne3 (k : Nat) (l : List (DegElem W4)) (hk : k ≠ 3) :
    (bW4 k l).2.2.1 = 0 := by
  cases k with
  | zero => rfl
  | succ k =>
    cases k with
    | zero =>
      cases l with
      | nil => rfl
      | cons x l1 =>
        cases l1 with
        | nil =>
          rcases x with ⟨dx, ax, bx, ux, cx⟩
          let vx : W4C := (ax, bx, ux, cx)
          change (bW4_1 dx vx).2.2.1 = 0; unfold bW4_1
          refine dec_cases (P := dx = 1) (fun h => by rw [if_pos h]) (fun h => by rw [if_neg h])
        | cons _ _ => rfl
    | succ k =>
      cases k with
      | zero =>
        cases l with
        | nil => rfl
        | cons x l1 =>
          cases l1 with
          | nil => rfl
          | cons y l2 =>
            cases l2 with
            | nil =>
              rcases x with ⟨dx, ax, bx, ux, cx⟩; rcases y with ⟨dy, ay, by_, uy, cy⟩
              let vx : W4C := (ax, bx, ux, cx); let vy : W4C := (ay, by_, uy, cy)
              change (bW4_2 dx vx dy vy).2.2.1 = 0; unfold bW4_2
              refine dec_cases (P := dx = 0 ∧ dy = 0) (fun h => by rw [if_pos h]) (fun h => ?_)
              rw [if_neg h]
              refine dec_cases (P := dx = 0 ∧ dy = 1) (fun h2 => by rw [if_pos h2]) (fun h2 => ?_)
              rw [if_neg h2]
              refine dec_cases (P := dx = 1 ∧ dy = 0) (fun h3 => by rw [if_pos h3]) (fun h3 => by rw [if_neg h3])
            | cons _ _ => rfl
      | succ k =>
        cases k with
        | zero => exact absurd rfl hk
        | succ _ => rfl

private theorem bW4_2_zero_of_first_a_b_zero (d : Int) (v : W4C) (w : DegElem W4)
    (ha : v.1 = 0) (hb : v.2.1 = 0) : bW4 2 [(d, v), w] = W4.zero := by
  rcases w with ⟨dw, vw⟩
  change bW4_2 d v dw vw = W4.zero
  unfold bW4_2
  refine dec_cases (P := d = 0 ∧ dw = 0) (fun h => by rw [if_pos h, ha, Int.zero_mul]) (fun h => ?_)
  rw [if_neg h]
  refine dec_cases (P := d = 0 ∧ dw = 1) (fun h2 => by rw [if_pos h2, ha, Int.zero_mul]) (fun h2 => ?_)
  rw [if_neg h2]
  refine dec_cases (P := d = 1 ∧ dw = 0)
    (fun h3 => by rw [if_pos h3, hb, Int.zero_mul])
    (fun h3 => by rw [if_neg h3])

private theorem bW4_3_zero_of_first_a_zero (d : Int) (v : W4C) (w1 w2 : DegElem W4)
    (ha : v.1 = 0) : bW4 3 [(d, v), w1, w2] = W4.zero := by
  rcases w1 with ⟨d1, v1⟩; rcases w2 with ⟨d2, v2⟩
  change bW4_3 d v d1 v1 d2 v2 = W4.zero
  unfold bW4_3
  refine dec_cases (P := d = 0 ∧ d1 = 0 ∧ d2 = 0)
    (fun h => by rw [if_pos h, ha, Int.mul_zero, Int.zero_mul, Int.zero_mul])
    (fun h => by rw [if_neg h])

private theorem bW4_1_zero_of_u_zero (d : Int) (v : W4C) (hu : v.2.2.1 = 0) :
    bW4 1 [(d, v)] = W4.zero := by
  change bW4_1 d v = W4.zero
  unfold bW4_1
  refine dec_cases (P := d = 1)
    (fun h => by rw [if_pos h, hu])
    (fun h => by rw [if_neg h])

private theorem bW4_linfJacobi_zero (xs : List (DegElem W4)) :
    linfJacobi W4 bW4 xs.length xs = W4.zero := by
  cases xs with
  | nil => rfl
  | cons x1 xs1 =>
    cases xs1 with
    | nil =>
      simp only [List.length_singleton, linfJacobi_1]
      exact bW4_1_zero_of_u_zero _ _ (bW4_comp3_of_ne3 1 [x1] (by omega))
    | cons x2 xs2 =>
      cases xs2 with
      | nil =>
        simp only [List.length_cons, List.length_nil]
        rw [linfJacobi_2 W4 bW4 bW4_sym2]
        have t1 : bW4 2 [(x1.1 + 1, bW4 1 [x1]), x2] = W4.zero :=
          bW4_2_zero_of_first_a_b_zero _ _ _ (bW4_comp1 1 [x1]) (bW4_comp2_of_ne2 1 [x1] (by omega))
        have t2 : bW4 2 [x1, (x2.1 + 1, bW4 1 [x2])] = W4.zero := by
          rw [bW4_sym2 (x2.1 + 1, bW4 1 [x2]) x1]
          rw [bW4_2_zero_of_first_a_b_zero _ _ _ (bW4_comp1 1 [x2]) (bW4_comp2_of_ne2 1 [x2] (by omega))]
          exact zsmul_zero_right W4 _
        have t3 : bW4 1 [(x1.1 + x2.1 + 1, bW4 2 [x1, x2])] = W4.zero :=
          bW4_1_zero_of_u_zero _ _ (bW4_comp3_of_ne3 2 [x1, x2] (by omega))
        rw [t1, t2, t3, zsmul_zero_right, W4.zero_add, W4.zero_add]
      | cons x3 xs3 =>
        cases xs3 with
        | nil =>
          simp only [List.length_cons, List.length_nil]
          rw [linfJacobi_3_general W4 bW4 bW4_sym2 bW4_negLin2 bW4_sym3]
          have h31 : bW4 3 [(x1.1 + 1, bW4 1 [x1]), x2, x3] = W4.zero :=
            bW4_3_zero_of_first_a_zero _ _ _ _ (bW4_comp1 1 [x1])
          have h32 : bW4 3 [x1, (x2.1 + 1, bW4 1 [x2]), x3] = W4.zero := by
            rw [bW4_sym3.1 (x2.1 + 1, bW4 1 [x2]) x1 x3]
            rw [bW4_3_zero_of_first_a_zero _ _ _ _ (bW4_comp1 1 [x2]), zsmul_zero_right]
          have h33 : bW4 3 [x1, x2, (x3.1 + 1, bW4 1 [x3])] = W4.zero := by
            rw [bW4_sym3.2 x1 (x3.1 + 1, bW4 1 [x3]) x2, bW4_sym3.1 (x3.1 + 1, bW4 1 [x3]) x1 x2]
            rw [bW4_3_zero_of_first_a_zero _ _ _ _ (bW4_comp1 1 [x3]), zsmul_zero_right, zsmul_zero_right]
          rw [h31, h32, h33]
          simp only [zsmul_W4_zero, Int.zero_add]
          rcases x1 with ⟨dx1, a1, b1, u1, c1⟩; rcases x2 with ⟨dx2, a2, b2, u2, c2⟩; rcases x3 with ⟨dx3, a3, b3, u3, c3⟩
          let vx1 : W4C := (a1, b1, u1, c1); let vx2 : W4C := (a2, b2, u2, c2); let vx3 : W4C := (a3, b3, u3, c3)
          refine dec_cases (P := dx1 = 0 ∧ dx2 = 0 ∧ dx3 = 0) (fun h000 => ?_) (fun h000 => ?_)
          · rcases h000 with ⟨hx1, hx2, hx3⟩
            subst hx1; subst hx2; subst hx3
            have h12 : bW4 2 [(0 + 0 + 1, bW4 2 [(0, vx1), (0, vx2)]), (0, vx3)] = (0, 0, 0, a1 * a2 * a3) := rfl
            have h23 : bW4 2 [(0 + 0 + 1, bW4 2 [(0, vx2), (0, vx3)]), (0, vx1)] = (0, 0, 0, a2 * a3 * a1) := rfl
            have h31' : bW4 2 [(0 + 0 + 1, bW4 2 [(0, vx3), (0, vx1)]), (0, vx2)] = (0, 0, 0, a3 * a1 * a2) := rfl
            have h123 : bW4 1 [(0 + 0 + 0 + 1, bW4 3 [(0, vx1), (0, vx2), (0, vx3)])] = (0, 0, 0, -3 * a1 * a2 * a3) := rfl
            simp only [jacobiator]
            rw [show signPow (0 * (0 + 0)) = 1 from rfl, zsmul_one, zsmul_one]
            change ((bW4 2 [(0 + 0 + 1, bW4 2 [(0, vx1), (0, vx2)]), (0, vx3)]).1 +
                ((bW4 2 [(0 + 0 + 1, bW4 2 [(0, vx2), (0, vx3)]), (0, vx1)]).1 +
                 (bW4 2 [(0 + 0 + 1, bW4 2 [(0, vx3), (0, vx1)]), (0, vx2)]).1) +
                (bW4 1 [(0 + 0 + 0 + 1, bW4 3 [(0, vx1), (0, vx2), (0, vx3)])]).1,
              (bW4 2 [(0 + 0 + 1, bW4 2 [(0, vx1), (0, vx2)]), (0, vx3)]).2.1 +
                ((bW4 2 [(0 + 0 + 1, bW4 2 [(0, vx2), (0, vx3)]), (0, vx1)]).2.1 +
                 (bW4 2 [(0 + 0 + 1, bW4 2 [(0, vx3), (0, vx1)]), (0, vx2)]).2.1) +
                (bW4 1 [(0 + 0 + 0 + 1, bW4 3 [(0, vx1), (0, vx2), (0, vx3)])]).2.1,
              (bW4 2 [(0 + 0 + 1, bW4 2 [(0, vx1), (0, vx2)]), (0, vx3)]).2.2.1 +
                ((bW4 2 [(0 + 0 + 1, bW4 2 [(0, vx2), (0, vx3)]), (0, vx1)]).2.2.1 +
                 (bW4 2 [(0 + 0 + 1, bW4 2 [(0, vx3), (0, vx1)]), (0, vx2)]).2.2.1) +
                (bW4 1 [(0 + 0 + 0 + 1, bW4 3 [(0, vx1), (0, vx2), (0, vx3)])]).2.2.1,
              (bW4 2 [(0 + 0 + 1, bW4 2 [(0, vx1), (0, vx2)]), (0, vx3)]).2.2.2 +
                ((bW4 2 [(0 + 0 + 1, bW4 2 [(0, vx2), (0, vx3)]), (0, vx1)]).2.2.2 +
                 (bW4 2 [(0 + 0 + 1, bW4 2 [(0, vx3), (0, vx1)]), (0, vx2)]).2.2.2) +
                (bW4 1 [(0 + 0 + 0 + 1, bW4 3 [(0, vx1), (0, vx2), (0, vx3)])]).2.2.2) = (0, 0, 0, 0)
            rw [h12, h23, h31', h123]
            have hp1 : a2 * a3 * a1 = a1 * a2 * a3 := by
              rw [Int.mul_comm (a2 * a3) a1, ← Int.mul_assoc]
            have hp2 : a3 * a1 * a2 = a1 * a2 * a3 := by
              rw [Int.mul_comm a3 a1, Int.mul_right_comm a1 a3 a2]
            rw [hp1, hp2]
            have hsum : a1 * a2 * a3 + (a1 * a2 * a3 + a1 * a2 * a3) + -3 * a1 * a2 * a3 = 0 := by
              have hneg : -3 * a1 * a2 * a3 = -(a1 * a2 * a3 + a1 * a2 * a3 + a1 * a2 * a3) := by
                have h3 : (-3 : Int) * a1 = -(a1 + a1 + a1) := by omega
                rw [h3, Int.neg_mul, Int.neg_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
              rw [hneg]; omega
            simp only [Int.add_zero, hsum]
          · have hb2_zero : ∀ (dp : Int) (vp : W4C) (dq : Int) (vq : W4C) (dr : Int) (vr : W4C),
                ¬ (dp = 0 ∧ dq = 0 ∧ dr = 0) →
                bW4 2 [(dp + dq + 1, bW4 2 [(dp, vp), (dq, vq)]), (dr, vr)] = W4.zero := by
              intro dp vp dq vq dr vr hnot
              refine dec_cases (P := dp = 0 ∧ dq = 0) (fun hpq => ?_) (fun hpq => ?_)
              · rcases hpq with ⟨hp, hq⟩
                have hr : dr ≠ 0 := fun h => hnot ⟨hp, hq, h⟩
                change bW4_2 (dp + dq + 1) (bW4_2 dp vp dq vq) dr vr = W4.zero
                unfold bW4_2
                have hn1 : ¬ (dp + dq + 1 = 0 ∧ dr = 0) := by omega
                have hn2 : ¬ (dp + dq + 1 = 0 ∧ dr = 1) := by omega
                have hn3 : ¬ (dp + dq + 1 = 1 ∧ dr = 0) := by omega
                rw [if_neg hn1, if_neg hn2, if_neg hn3]
              · have ha : (bW4 2 [(dp, vp), (dq, vq)]).1 = 0 := bW4_comp1 2 [(dp, vp), (dq, vq)]
                have hb : (bW4 2 [(dp, vp), (dq, vq)]).2.1 = 0 := by
                  change (bW4_2 dp vp dq vq).2.1 = 0
                  unfold bW4_2
                  rw [if_neg hpq]
                  refine dec_cases (P := dp = 0 ∧ dq = 1) (fun h2 => by rw [if_pos h2]) (fun h2 => ?_)
                  rw [if_neg h2]
                  refine dec_cases (P := dp = 1 ∧ dq = 0) (fun h3 => by rw [if_pos h3]) (fun h3 => by rw [if_neg h3])
                exact bW4_2_zero_of_first_a_b_zero _ _ _ ha hb
            have hj1 : bW4 2 [(dx1 + dx2 + 1, bW4 2 [(dx1, (a1, b1, u1, c1)), (dx2, (a2, b2, u2, c2))]), (dx3, (a3, b3, u3, c3))] = W4.zero :=
              hb2_zero dx1 (a1, b1, u1, c1) dx2 (a2, b2, u2, c2) dx3 (a3, b3, u3, c3) h000
            have hj2 : bW4 2 [(dx2 + dx3 + 1, bW4 2 [(dx2, (a2, b2, u2, c2)), (dx3, (a3, b3, u3, c3))]), (dx1, (a1, b1, u1, c1))] = W4.zero :=
              hb2_zero dx2 (a2, b2, u2, c2) dx3 (a3, b3, u3, c3) dx1 (a1, b1, u1, c1) (fun ⟨h2, h3, h1⟩ => h000 ⟨h1, h2, h3⟩)
            have hj3 : bW4 2 [(dx3 + dx1 + 1, bW4 2 [(dx3, (a3, b3, u3, c3)), (dx1, (a1, b1, u1, c1))]), (dx2, (a2, b2, u2, c2))] = W4.zero :=
              hb2_zero dx3 (a3, b3, u3, c3) dx1 (a1, b1, u1, c1) dx2 (a2, b2, u2, c2) (fun ⟨h3, h1, h2⟩ => h000 ⟨h1, h2, h3⟩)
            have hb13 : bW4 1 [(dx1 + dx2 + dx3 + 1, bW4 3 [(dx1, (a1, b1, u1, c1)), (dx2, (a2, b2, u2, c2)), (dx3, (a3, b3, u3, c3))])] = W4.zero := by
              have hu : (bW4 3 [(dx1, (a1, b1, u1, c1)), (dx2, (a2, b2, u2, c2)), (dx3, (a3, b3, u3, c3))]).2.2.1 = 0 := by
                change (bW4_3 dx1 (a1, b1, u1, c1) dx2 (a2, b2, u2, c2) dx3 (a3, b3, u3, c3)).2.2.1 = 0
                unfold bW4_3
                rw [if_neg h000]
              exact bW4_1_zero_of_u_zero _ _ hu
            simp only [jacobiator, hj1, hj2, hj3, hb13, zsmul_W4_zero, Int.add_zero]
        | cons x4 xs4 =>
          let xs' := x1 :: x2 :: x3 :: x4 :: xs4
          have hn : xs'.length ≥ 4 := by simp [xs']
          simp only [linfJacobi]
          refine sumAb_zero_list W4 _ (fun y hy => ?_)
          rcases List.mem_flatMap.mp hy with ⟨i, hi, hy2⟩
          rcases List.mem_map.mp hy2 with ⟨t, _, rfl⟩
          have hterm : bW4 (xs'.length - i + 1) ((sumDeg t.2.1 + 1, bW4 i t.2.1) :: t.2.2) = W4.zero := by
            have hj_eq : xs'.length - i + 1 = 1 ∨ xs'.length - i + 1 = 2 ∨
                xs'.length - i + 1 = 3 ∨ xs'.length - i + 1 ≥ 4 := by omega
            rcases hj_eq with hj1 | hj2 | hj3 | hj4
            · rw [hj1]
              have hi_ne3 : i ≠ 3 := by omega
              cases t.2.2 with
              | nil => exact bW4_1_zero_of_u_zero _ _ (bW4_comp3_of_ne3 i t.2.1 hi_ne3)
              | cons _ _ => rfl
            · rw [hj2]
              have hi_ne2 : i ≠ 2 := by omega
              cases t.2.2 with
              | nil => rfl
              | cons y1 rest =>
                cases rest with
                | nil =>
                  exact bW4_2_zero_of_first_a_b_zero _ _ _
                    (bW4_comp1 i t.2.1) (bW4_comp2_of_ne2 i t.2.1 hi_ne2)
                | cons _ _ => rfl
            · rw [hj3]
              cases t.2.2 with
              | nil => rfl
              | cons y1 rest1 =>
                cases rest1 with
                | nil => rfl
                | cons y2 rest2 =>
                  cases rest2 with
                  | nil =>
                    exact bW4_3_zero_of_first_a_zero _ _ _ _ (bW4_comp1 i t.2.1)
                  | cons _ _ => rfl
            · cases hj : xs'.length - i + 1 with
              | zero => omega
              | succ m1 =>
                cases m1 with
                | zero => omega
                | succ m2 =>
                  cases m2 with
                  | zero => omega
                  | succ m3 =>
                    cases m3 with
                    | zero => omega
                    | succ _ => rfl
          rw [hterm, zsmul_zero_right]

-- ============================================================================
-- Section 6: Main Theorem
-- ============================================================================

theorem OMA.solution : type_of% @OMA.S_mo_449833.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact bar_coderiv_eq_linfJacobi
  · exact unshuffles_length
  · intro V b hsym2 hneg2 hzero htrunc
    refine ⟨linfJacobi_1 V b, linfJacobi_2 V b hsym2, ?_, ?_⟩
    · intro x y z
      have hsym3 : IsSym3 V b := ⟨fun a c d => by rw [htrunc 3 (by omega), htrunc 3 (by omega), zsmul_zero_right],
        fun a c d => by rw [htrunc 3 (by omega), htrunc 3 (by omega), zsmul_zero_right]⟩
      rw [linfJacobi_3_general V b hsym2 hneg2 hsym3 x y z]
      rw [htrunc 3 (by omega), htrunc 3 (by omega), htrunc 3 (by omega), htrunc 3 (by omega)]
      rw [hzero 1 _ ⟨x.1 + y.1 + z.1 + 1, List.Mem.head _⟩]
      simp only [zsmul_zero_right, V.zero_add, ab_add_zero]
    · intro n xs hn _
      exact linfJacobi_ge4_trunc V b hzero htrunc n xs hn
  · exact linfJacobi_3_general
  · refine ⟨W4, bW4, (0, (1, 0, 0, 0)), bW4_sym2, bW4_negLin2, bW4_sym3, ?_, ?_⟩
    · intro xs
      rw [bar_coderiv_eq_linfJacobi, bW4_linfJacobi_zero]
    · intro h
      have : jacobiator W4 bW4 (0, (1, 0, 0, 0)) (0, (1, 0, 0, 0)) (0, (1, 0, 0, 0)) = (0, 0, 0, 3) := rfl
      rw [this] at h
      cases h
