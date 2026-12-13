import OMAStatements.S_mo_407134

namespace OMA.S_mo_407134

/-! ## 1. Basic Field Algebra -/

private theorem field_add_zero (F : FieldData) (a : F.Carrier) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

private theorem field_add_neg (F : FieldData) (a : F.Carrier) : F.add a (F.neg a) = F.zero := by
  rw [F.add_comm, F.neg_add]

private theorem field_add_left_cancel (F : FieldData) {a b c : F.Carrier}
    (h : F.add a b = F.add a c) : b = c := by
  have h1 : F.add (F.neg a) (F.add a b) = F.add (F.neg a) (F.add a c) := congrArg (F.add (F.neg a)) h
  rw [← F.add_assoc, ← F.add_assoc, F.neg_add, F.zero_add, F.zero_add] at h1
  exact h1

private theorem field_neg_unique (F : FieldData) {a b : F.Carrier}
    (h : F.add a b = F.zero) : b = F.neg a := by
  apply field_add_left_cancel F (a := a)
  rw [h, field_add_neg]

private theorem field_neg_zero (F : FieldData) : F.neg F.zero = F.zero :=
  (field_neg_unique F (F.zero_add F.zero)).symm

private theorem field_neg_neg (F : FieldData) (a : F.Carrier) : F.neg (F.neg a) = a :=
  (field_neg_unique F (F.neg_add a)).symm

private theorem field_neg_add_distrib (F : FieldData) (a b : F.Carrier) :
    F.neg (F.add a b) = F.add (F.neg a) (F.neg b) := by
  symm
  apply field_neg_unique F
  calc
    F.add (F.add a b) (F.add (F.neg a) (F.neg b))
        = F.add (F.add a (F.neg a)) (F.add b (F.neg b)) := by
          rw [F.add_assoc, ← F.add_assoc b (F.neg a) (F.neg b), F.add_comm b (F.neg a),
              F.add_assoc (F.neg a) b (F.neg b), ← F.add_assoc]
    _ = F.add F.zero F.zero := by rw [field_add_neg, field_add_neg]
    _ = F.zero := F.zero_add F.zero

private theorem field_mul_one (F : FieldData) (a : F.Carrier) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

private theorem field_right_distrib (F : FieldData) (a b c : F.Carrier) :
    F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

private theorem field_mul_zero (F : FieldData) (a : F.Carrier) : F.mul a F.zero = F.zero := by
  apply field_add_left_cancel F (a := F.mul a F.zero)
  rw [← F.left_distrib, F.zero_add, field_add_zero]

private theorem field_zero_mul (F : FieldData) (a : F.Carrier) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, field_mul_zero]

private theorem field_mul_neg (F : FieldData) (a b : F.Carrier) :
    F.mul a (F.neg b) = F.neg (F.mul a b) := by
  apply field_neg_unique F
  rw [← F.left_distrib, field_add_neg, field_mul_zero]

private theorem field_neg_mul (F : FieldData) (a b : F.Carrier) :
    F.mul (F.neg a) b = F.neg (F.mul a b) := by
  rw [F.mul_comm, field_mul_neg, F.mul_comm]

private theorem field_inv_mul (F : FieldData) {a : F.Carrier} (ha : a ≠ F.zero) :
    F.mul (F.inv a) a = F.one := by
  rw [F.mul_comm, F.mul_inv a ha]

private theorem field_mul_ne_zero (F : FieldData) {a b : F.Carrier}
    (ha : a ≠ F.zero) (hb : b ≠ F.zero) : F.mul a b ≠ F.zero := by
  intro hab
  have h1 : F.mul (F.inv a) (F.mul a b) = F.mul (F.inv a) F.zero :=
    congrArg (F.mul (F.inv a)) hab
  rw [← F.mul_assoc, field_inv_mul F ha, F.one_mul, field_mul_zero] at h1
  exact hb h1

private theorem field_inv_ne_zero (F : FieldData) {a : F.Carrier} (ha : a ≠ F.zero) :
    F.inv a ≠ F.zero := by
  intro hinv
  have h1 := F.mul_inv a ha
  rw [hinv, field_mul_zero] at h1
  exact F.one_ne_zero h1.symm

private theorem field_inv_unique (F : FieldData) {a b : F.Carrier}
    (ha : a ≠ F.zero) (h : F.mul a b = F.one) : b = F.inv a := by
  have h1 : F.mul (F.inv a) (F.mul a b) = F.mul (F.inv a) F.one :=
    congrArg (F.mul (F.inv a)) h
  rw [← F.mul_assoc, field_inv_mul F ha, F.one_mul, field_mul_one] at h1
  exact h1

private theorem field_inv_mul_eq (F : FieldData) {a b : F.Carrier}
    (ha : a ≠ F.zero) (hb : b ≠ F.zero) :
    F.inv (F.mul a b) = F.mul (F.inv a) (F.inv b) := by
  symm
  apply field_inv_unique F (field_mul_ne_zero F ha hb)
  calc
    F.mul (F.mul a b) (F.mul (F.inv a) (F.inv b))
        = F.mul (F.mul a (F.inv a)) (F.mul b (F.inv b)) := by
          rw [F.mul_assoc, ← F.mul_assoc b (F.inv a) (F.inv b), F.mul_comm b (F.inv a),
              F.mul_assoc (F.inv a) b (F.inv b), ← F.mul_assoc]
    _ = F.mul F.one F.one := by rw [F.mul_inv a ha, F.mul_inv b hb]
    _ = F.one := F.one_mul F.one

private theorem fieldNatPow_ne_zero (F : FieldData) {x : F.Carrier} (hx : x ≠ F.zero) :
    ∀ n : Nat, fieldNatPow F x n ≠ F.zero
  | 0 => F.one_ne_zero
  | n + 1 => field_mul_ne_zero F hx (fieldNatPow_ne_zero F hx n)

private theorem fieldZPow_ne_zero (F : FieldData) {x : F.Carrier} (hx : x ≠ F.zero) :
    ∀ n : Int, fieldZPow F x n ≠ F.zero
  | Int.ofNat n => fieldNatPow_ne_zero F hx n
  | Int.negSucc n => field_inv_ne_zero F (fieldNatPow_ne_zero F hx (n + 1))

/-! ## 2. Casts, Sums, and Field Embeddings -/

private theorem fieldIntCast_add_one (F : FieldData) (a : Int) :
    fieldIntCast F (a + 1) = F.add (fieldIntCast F a) F.one := by
  cases a with
  | ofNat n =>
    rfl
  | negSucc n =>
    cases n with
    | zero =>
      change fieldNatCast F 0 = F.add (F.neg (F.add F.zero F.one)) F.one
      simp only [fieldNatCast, F.zero_add, F.neg_add]
    | succ k =>
      change F.neg (fieldNatCast F (k + 1)) =
        F.add (F.neg (F.add (fieldNatCast F (k + 1)) F.one)) F.one
      rw [field_neg_add_distrib, F.add_assoc, F.neg_add, field_add_zero]

private theorem fieldIntCast_sub_one (F : FieldData) (a : Int) :
    fieldIntCast F (a - 1) = F.add (fieldIntCast F a) (F.neg F.one) := by
  have h := fieldIntCast_add_one F (a - 1)
  have ha : a - 1 + 1 = a := Int.sub_add_cancel a 1
  rw [ha] at h
  have h1 : F.add (fieldIntCast F a) (F.neg F.one) =
      F.add (F.add (fieldIntCast F (a - 1)) F.one) (F.neg F.one) :=
    congrArg (fun x => F.add x (F.neg F.one)) h
  rw [F.add_assoc, field_add_neg, field_add_zero] at h1
  exact h1.symm

private theorem fieldIntCast_add_ofNat (F : FieldData) (a : Int) :
    ∀ n : Nat, fieldIntCast F (a + (n : Int)) = F.add (fieldIntCast F a) (fieldNatCast F n)
  | 0 => by
    change fieldIntCast F (a + 0) = F.add (fieldIntCast F a) F.zero
    rw [Int.add_zero, field_add_zero]
  | n + 1 => by
    have h1 : a + ((n + 1 : Nat) : Int) = (a + (n : Int)) + 1 := by omega
    rw [h1, fieldIntCast_add_one, fieldIntCast_add_ofNat F a n]
    change F.add (F.add (fieldIntCast F a) (fieldNatCast F n)) F.one =
      F.add (fieldIntCast F a) (F.add (fieldNatCast F n) F.one)
    rw [F.add_assoc]

private theorem fieldIntCast_add_negSucc (F : FieldData) (a : Int) :
    ∀ n : Nat,
      fieldIntCast F (a + Int.negSucc n) = F.add (fieldIntCast F a) (F.neg (fieldNatCast F (n + 1)))
  | 0 => by
    have h1 : a + Int.negSucc 0 = a - 1 := by omega
    rw [h1, fieldIntCast_sub_one]
    change F.add (fieldIntCast F a) (F.neg F.one) =
      F.add (fieldIntCast F a) (F.neg (F.add F.zero F.one))
    rw [F.zero_add]
  | n + 1 => by
    have h1 : a + Int.negSucc (n + 1) = (a + Int.negSucc n) - 1 := by omega
    rw [h1, fieldIntCast_sub_one, fieldIntCast_add_negSucc F a n, F.add_assoc]
    change F.add (fieldIntCast F a) (F.add (F.neg (fieldNatCast F (n + 1))) (F.neg F.one)) =
      F.add (fieldIntCast F a) (F.neg (F.add (fieldNatCast F (n + 1)) F.one))
    rw [field_neg_add_distrib]

private theorem fieldIntCast_add (F : FieldData) (a b : Int) :
    fieldIntCast F (a + b) = F.add (fieldIntCast F a) (fieldIntCast F b) := by
  cases b with
  | ofNat n => exact fieldIntCast_add_ofNat F a n
  | negSucc n => exact fieldIntCast_add_negSucc F a n

private theorem fieldIntCast_neg (F : FieldData) (a : Int) :
    fieldIntCast F (-a) = F.neg (fieldIntCast F a) := by
  apply field_neg_unique F
  rw [← fieldIntCast_add, Int.add_right_neg]
  rfl

private theorem fieldIntCast_mul_ofNat (F : FieldData) (a : Int) :
    ∀ n : Nat, fieldIntCast F (a * (n : Int)) = F.mul (fieldIntCast F a) (fieldNatCast F n)
  | 0 => by
    change fieldIntCast F (a * 0) = F.mul (fieldIntCast F a) F.zero
    rw [Int.mul_zero, field_mul_zero]
    rfl
  | n + 1 => by
    have h1 : a * ((n + 1 : Nat) : Int) = a * (n : Int) + a := by
      have hn : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
      rw [hn, Int.mul_add, Int.mul_one]
    rw [h1, fieldIntCast_add, fieldIntCast_mul_ofNat F a n]
    change F.add (F.mul (fieldIntCast F a) (fieldNatCast F n)) (fieldIntCast F a) =
      F.mul (fieldIntCast F a) (F.add (fieldNatCast F n) F.one)
    rw [F.left_distrib, field_mul_one]

private theorem fieldIntCast_mul (F : FieldData) (a b : Int) :
    fieldIntCast F (a * b) = F.mul (fieldIntCast F a) (fieldIntCast F b) := by
  cases b with
  | ofNat n => exact fieldIntCast_mul_ofNat F a n
  | negSucc n =>
    have h1 : a * Int.negSucc n = -(a * ((n + 1 : Nat) : Int)) := by
      have hn : Int.negSucc n = -((n + 1 : Nat) : Int) := by omega
      rw [hn, Int.mul_neg]
    rw [h1, fieldIntCast_neg, fieldIntCast_mul_ofNat F a (n + 1)]
    change F.neg (F.mul (fieldIntCast F a) (fieldNatCast F (n + 1))) =
      F.mul (fieldIntCast F a) (F.neg (fieldNatCast F (n + 1)))
    rw [field_mul_neg]

private theorem fieldListSum_map_intCast (F : FieldData) :
    ∀ l : List Int, fieldListSum F (l.map (fieldIntCast F)) = fieldIntCast F (intListSum l)
  | [] => rfl
  | x :: xs => by
    simp only [List.map, fieldListSum, intListSum, fieldListSum_map_intCast F xs, fieldIntCast_add]

private theorem embed_neg {k : FieldData} (X : SmoothProjCurveData k) (a : k.Carrier) :
    X.embed (k.neg a) = X.K.neg (X.embed a) := by
  apply field_neg_unique X.K
  rw [← X.embed_add, field_add_neg, X.embed_zero]

private theorem embed_natCast {k : FieldData} (X : SmoothProjCurveData k) :
    ∀ n : Nat, X.embed (fieldNatCast k n) = fieldNatCast X.K n
  | 0 => X.embed_zero
  | n + 1 => by
    simp only [fieldNatCast, X.embed_add, X.embed_one, embed_natCast X n]

private theorem embed_intCast {k : FieldData} (X : SmoothProjCurveData k) :
    ∀ m : Int, X.embed (fieldIntCast k m) = fieldIntCast X.K m
  | Int.ofNat n => embed_natCast X n
  | Int.negSucc n => by
    simp only [fieldIntCast, embed_neg, embed_natCast]

/-! ## 3. Differential 1-Forms and Logarithmic Derivatives -/

private theorem omega_add_zero {k : FieldData} (X : SmoothProjCurveData k) (ω : X.Omega1) :
    X.Ωadd ω X.Ωzero = ω := by
  rw [X.Ωadd_comm, X.Ωzero_add]

private theorem omega_add_neg {k : FieldData} (X : SmoothProjCurveData k) (ω : X.Omega1) :
    X.Ωadd ω (X.Ωneg ω) = X.Ωzero := by
  rw [X.Ωadd_comm, X.Ωneg_add]

private theorem omega_add_left_cancel {k : FieldData} (X : SmoothProjCurveData k)
    {ω₁ ω₂ ω₃ : X.Omega1} (h : X.Ωadd ω₁ ω₂ = X.Ωadd ω₁ ω₃) : ω₂ = ω₃ := by
  have h1 := congrArg (X.Ωadd (X.Ωneg ω₁)) h
  rw [← X.Ωadd_assoc, ← X.Ωadd_assoc, X.Ωneg_add, X.Ωzero_add, X.Ωzero_add] at h1
  exact h1

private theorem omega_neg_unique {k : FieldData} (X : SmoothProjCurveData k)
    {ω₁ ω₂ : X.Omega1} (h : X.Ωadd ω₁ ω₂ = X.Ωzero) : ω₂ = X.Ωneg ω₁ := by
  apply omega_add_left_cancel X (ω₁ := ω₁)
  rw [h, omega_add_neg]

private theorem smul_zero_scalar {k : FieldData} (X : SmoothProjCurveData k) (ω : X.Omega1) :
    X.smul X.K.zero ω = X.Ωzero := by
  apply omega_add_left_cancel X (ω₁ := X.smul X.K.zero ω)
  rw [← X.add_smul, X.K.zero_add, omega_add_zero]

private theorem smul_zero_vec {k : FieldData} (X : SmoothProjCurveData k) (a : X.K.Carrier) :
    X.smul a X.Ωzero = X.Ωzero := by
  apply omega_add_left_cancel X (ω₁ := X.smul a X.Ωzero)
  rw [← X.smul_add, X.Ωzero_add, omega_add_zero]

private theorem smul_neg_scalar {k : FieldData} (X : SmoothProjCurveData k)
    (a : X.K.Carrier) (ω : X.Omega1) :
    X.smul (X.K.neg a) ω = X.Ωneg (X.smul a ω) := by
  apply omega_neg_unique X
  rw [← X.add_smul, field_add_neg, smul_zero_scalar]

private def dlog {k : FieldData} (X : SmoothProjCurveData k) (f : X.K.Carrier) : X.Omega1 :=
  X.smul (X.K.inv f) (X.d f)

private theorem dlog_one {k : FieldData} (X : SmoothProjCurveData k) :
    dlog X X.K.one = X.Ωzero := by
  simp only [dlog, X.d_one, smul_zero_vec]

private theorem dlog_mul {k : FieldData} (X : SmoothProjCurveData k)
    {f g : X.K.Carrier} (hf : f ≠ X.K.zero) (hg : g ≠ X.K.zero) :
    dlog X (X.K.mul f g) = X.Ωadd (dlog X f) (dlog X g) := by
  simp only [dlog]
  rw [X.d_mul, X.smul_add, field_inv_mul_eq X.K hf hg]
  have h1 : X.smul (X.K.mul (X.K.inv f) (X.K.inv g)) (X.smul f (X.d g)) =
      X.smul (X.K.inv g) (X.d g) := by
    rw [← X.smul_mul]
    have hc : X.K.mul (X.K.mul (X.K.inv f) (X.K.inv g)) f = X.K.inv g := by
      rw [X.K.mul_comm (X.K.inv f) (X.K.inv g), X.K.mul_assoc,
          field_inv_mul X.K hf, field_mul_one]
    rw [hc]
  have h2 : X.smul (X.K.mul (X.K.inv f) (X.K.inv g)) (X.smul g (X.d f)) =
      X.smul (X.K.inv f) (X.d f) := by
    rw [← X.smul_mul]
    have hc : X.K.mul (X.K.mul (X.K.inv f) (X.K.inv g)) g = X.K.inv f := by
      rw [X.K.mul_assoc, field_inv_mul X.K hg, field_mul_one]
    rw [hc]
  rw [h1, h2, X.Ωadd_comm]

private theorem dlog_inv {k : FieldData} (X : SmoothProjCurveData k)
    {f : X.K.Carrier} (hf : f ≠ X.K.zero) :
    dlog X (X.K.inv f) = X.Ωneg (dlog X f) := by
  apply omega_neg_unique X
  rw [← dlog_mul X hf (field_inv_ne_zero X.K hf), X.K.mul_inv f hf, dlog_one]

private theorem dlog_natPow {k : FieldData} (X : SmoothProjCurveData k)
    {t : X.K.Carrier} (ht : t ≠ X.K.zero) :
    ∀ n : Nat, dlog X (fieldNatPow X.K t n) = X.smul (fieldNatCast X.K n) (dlog X t)
  | 0 => by
    simp only [fieldNatPow, fieldNatCast, dlog_one, smul_zero_scalar]
  | n + 1 => by
    simp only [fieldNatPow, fieldNatCast]
    rw [dlog_mul X ht (fieldNatPow_ne_zero X.K ht n), dlog_natPow X ht n,
        X.add_smul, X.smul_one, X.Ωadd_comm]

private theorem dlog_zPow {k : FieldData} (X : SmoothProjCurveData k)
    {t : X.K.Carrier} (ht : t ≠ X.K.zero) (m : Int) :
    dlog X (fieldZPow X.K t m) = X.smul (X.embed (fieldIntCast k m)) (dlog X t) := by
  cases m with
  | ofNat n =>
    simp only [fieldZPow, fieldIntCast]
    rw [dlog_natPow X ht n, embed_natCast]
  | negSucc n =>
    simp only [fieldZPow, fieldIntCast]
    rw [dlog_inv X (fieldNatPow_ne_zero X.K ht (n + 1)), dlog_natPow X ht (n + 1),
        embed_neg, embed_natCast, smul_neg_scalar]

/-! ## 4. Residue Calculation and Universal Degree Identity -/

private theorem res_connForm {k : FieldData} (X : SmoothProjCurveData k)
    (L : LineBundleWithConnection X) (P : X.Point) :
    X.res P L.connForm = fieldIntCast k (L.order P * (X.ptDeg P : Int)) := by
  rcases L.local_regular P with ⟨u, η, hu, hη, heq⟩
  have hu0 : u ≠ X.K.zero := X.localUnit_ne_zero P u hu
  have ht0 : X.uniformizer P ≠ X.K.zero := X.uniformizer_ne_zero P
  have htp0 : fieldZPow X.K (X.uniformizer P) (L.order P) ≠ X.K.zero :=
    fieldZPow_ne_zero X.K ht0 (L.order P)
  have hdlog :
      dlog X (X.K.mul u (fieldZPow X.K (X.uniformizer P) (L.order P))) =
        X.Ωadd (dlog X u)
          (X.smul (X.embed (fieldIntCast k (L.order P))) (dlog X (X.uniformizer P))) := by
    rw [dlog_mul X hu0 htp0, dlog_zPow X ht0 (L.order P)]
  have hconn :
      L.connForm =
        X.Ωadd
          (X.Ωadd (dlog X u)
            (X.smul (X.embed (fieldIntCast k (L.order P))) (dlog X (X.uniformizer P))))
          η := by
    rw [← heq]
    exact congrArg (fun ω => X.Ωadd ω η) hdlog
  rw [hconn, X.res_add, X.res_add, X.res_regular P η hη,
      X.res_regular P (dlog X u) (X.regular_dlog_unit P u hu),
      X.res_smul_base, k.zero_add, field_add_zero]
  change k.mul (fieldIntCast k (L.order P))
      (X.res P (X.smul (X.K.inv (X.uniformizer P)) (X.d (X.uniformizer P)))) =
    fieldIntCast k (L.order P * (X.ptDeg P : Int))
  rw [X.res_dlog_uniformizer P, fieldIntCast_mul]
  rfl

private theorem universal_deg_cast_zero {k : FieldData} (X : SmoothProjCurveData k)
    (L : LineBundleWithConnection X) :
    fieldIntCast k (lineBundleDeg L) = k.zero := by
  have hout : ∀ P : X.Point, P ∉ L.support → X.res P L.connForm = k.zero := by
    intro P hP
    rw [res_connForm X L P, L.order_zero_outside P hP, Int.zero_mul]
    rfl
  have hres := X.residue_theorem L.connForm L.support L.support_nodup hout
  have hmap : L.support.map (X.res · L.connForm) =
      (L.support.map (fun P => L.order P * (X.ptDeg P : Int))).map (fieldIntCast k) := by
    rw [List.map_map]
    exact List.map_congr_left (fun P _ => res_connForm X L P)
  rw [hmap, fieldListSum_map_intCast] at hres
  exact hres

/-! ## 5. Sharpness on `P^1_k` and Grothendieck `D_X`-Divisibility -/

private theorem p1_connection_iff (k : FieldData) (m : Int) :
    hasP1Connection k m ↔ fieldIntCast k m = k.zero := by
  constructor
  · rintro ⟨f, g, h⟩
    exact (h (Int.negSucc 0)).symm
  · intro hm
    refine ⟨[], [], ?_⟩
    intro e
    cases e with
    | ofNat j =>
      rfl
    | negSucc n =>
      cases n with
      | zero => exact hm.symm
      | succ j =>
        change k.neg k.zero = k.zero
        exact field_neg_zero k

private theorem nat_lt_pow_of_two_le (p : Nat) (hp : 2 ≤ p) :
    ∀ n : Nat, n < p ^ n
  | 0 => by rw [Nat.pow_zero]; exact Nat.zero_lt_one
  | n + 1 => by
    have ih := nat_lt_pow_of_two_le p hp n
    have hpow : p ^ (n + 1) = p ^ n * p := Nat.pow_succ p n
    have hmul : p ^ n * 2 ≤ p ^ n * p := Nat.mul_le_mul_left (p ^ n) hp
    omega

private theorem int_eq_zero_of_all_pow_dvd (p : Nat) (hp : 2 ≤ p) (d : Int)
    (hd : ∀ e : Nat, ((p ^ e : Nat) : Int) ∣ d) : d = 0 := by
  rcases hd d.natAbs with ⟨q, hq⟩
  have habs : d.natAbs = p ^ d.natAbs * q.natAbs := by
    have h1 := congrArg Int.natAbs hq
    rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
    exact h1
  cases hq0 : q.natAbs with
  | zero =>
    rw [hq0, Nat.mul_zero] at habs
    exact Int.natAbs_eq_zero.mp habs
  | succ k =>
    have hlt := nat_lt_pow_of_two_le p hp d.natAbs
    have hge : p ^ d.natAbs ≤ p ^ d.natAbs * (k + 1) :=
      Nat.le_mul_of_pos_right (p ^ d.natAbs) (Nat.succ_pos k)
    rw [hq0] at habs
    omega

/-! ## 6. Main Proof Assembly -/

theorem main_proof :
    (∀ (k : FieldData) (X : SmoothProjCurveData k) (L : LineBundleWithConnection X),
      fieldIntCast k (lineBundleDeg L) = k.zero) ∧
    (∀ (k : FieldData), hasCharZero k →
      ∀ (X : SmoothProjCurveData k) (L : LineBundleWithConnection X),
        lineBundleDeg L = 0) ∧
    (∀ (k : FieldData) (p : Nat), hasCharPrime k p →
      ∀ (X : SmoothProjCurveData k) (L : LineBundleWithConnection X),
        ((p : Int) ∣ lineBundleDeg L)) ∧
    (∀ (k : FieldData) (m : Int),
      hasP1Connection k m ↔ fieldIntCast k m = k.zero) ∧
    (∀ (k : FieldData) (p : Nat), hasCharPrime k p →
      (p : Int) ≠ 0 ∧ hasP1Connection k (p : Int)) ∧
    (∀ (p : Nat), 2 ≤ p → ∀ (d : Int), (∀ e : Nat, ((p ^ e : Nat) : Int) ∣ d) → d = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k X L
    exact universal_deg_cast_zero X L
  · intro k hk X L
    exact hk (lineBundleDeg L) (universal_deg_cast_zero X L)
  · intro k p hp X L
    exact (hp.2 (lineBundleDeg L)).mp (universal_deg_cast_zero X L)
  · intro k m
    exact p1_connection_iff k m
  · intro k p hp
    refine ⟨?_, ?_⟩
    · have hp2 : 2 ≤ p := hp.1
      omega
    · refine (p1_connection_iff k (p : Int)).mpr ?_
      exact (hp.2 (p : Int)).mpr ⟨1, (Int.mul_one (p : Int)).symm⟩
  · intro p hp d hd
    exact int_eq_zero_of_all_pow_dvd p hp d hd

end OMA.S_mo_407134

theorem OMA.solution : type_of% @OMA.S_mo_407134.main := OMA.S_mo_407134.main_proof
