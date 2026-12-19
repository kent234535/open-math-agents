import OMAStatements.S_mo_298650

open OMA.S_mo_298650

private def quotLift2 {α β γ : Type} {ra : α → α → Prop} {rb : β → β → Prop}
    (f : α → β → γ)
    (hb : ∀ a b₁ b₂, rb b₁ b₂ → f a b₁ = f a b₂)
    (ha : ∀ a₁ a₂ b, ra a₁ a₂ → f a₁ b = f a₂ b) :
    Quot ra → Quot rb → γ :=
  Quot.lift (fun a => Quot.lift (f a) (hb a)) (by
    intro a₁ a₂ h
    funext qb
    induction qb using Quot.ind with
    | _ b => exact ha a₁ a₂ b h)

/-! ## Section 1: Basic Field, Ring, and Module Arithmetic -/

private theorem f_add_zero {K : Type} (F : BaseField K) (a : K) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

private theorem f_add_neg {K : Type} (F : BaseField K) (a : K) : F.add a (F.neg a) = F.zero := by
  rw [F.add_comm, F.neg_add_cancel]

private theorem f_add_left_cancel {K : Type} (F : BaseField K) {a b c : K}
    (h : F.add a b = F.add a c) : b = c := by
  have h1 := congrArg (F.add (F.neg a)) h
  rw [← F.add_assoc, ← F.add_assoc, F.neg_add_cancel, F.zero_add, F.zero_add] at h1
  exact h1

private theorem f_mul_zero {K : Type} (F : BaseField K) (a : K) : F.mul a F.zero = F.zero := by
  have h : F.add (F.mul a F.zero) (F.mul a F.zero) = F.add (F.mul a F.zero) F.zero := by
    rw [← F.mul_add, F.zero_add, f_add_zero]
  exact f_add_left_cancel F h

private theorem f_zero_mul {K : Type} (F : BaseField K) (a : K) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, f_mul_zero]

private theorem f_mul_one {K : Type} (F : BaseField K) (a : K) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

private theorem f_add_mul {K : Type} (F : BaseField K) (a b c : K) :
    F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.mul_add, F.mul_comm c a, F.mul_comm c b]

private theorem f_neg_eq_of_add_eq_zero {K : Type} (F : BaseField K) {a b : K}
    (h : F.add a b = F.zero) : b = F.neg a := by
  have h1 : F.add a b = F.add a (F.neg a) := by rw [h, f_add_neg]
  exact f_add_left_cancel F h1

private theorem f_neg_zero {K : Type} (F : BaseField K) : F.neg F.zero = F.zero :=
  (f_neg_eq_of_add_eq_zero F (F.zero_add F.zero)).symm

private theorem f_neg_neg {K : Type} (F : BaseField K) (a : K) : F.neg (F.neg a) = a :=
  (f_neg_eq_of_add_eq_zero F (F.neg_add_cancel a)).symm

private theorem f_neg_add {K : Type} (F : BaseField K) (a b : K) :
    F.neg (F.add a b) = F.add (F.neg a) (F.neg b) := by
  symm
  apply f_neg_eq_of_add_eq_zero F
  rw [F.add_assoc, F.add_comm b (F.add (F.neg a) (F.neg b)), F.add_assoc,
    F.add_comm (F.neg b) b, f_add_neg, f_add_zero, f_add_neg]

private theorem f_mul_neg {K : Type} (F : BaseField K) (a b : K) :
    F.mul a (F.neg b) = F.neg (F.mul a b) := by
  apply f_neg_eq_of_add_eq_zero F
  rw [← F.mul_add, f_add_neg, f_mul_zero]

private theorem f_neg_mul {K : Type} (F : BaseField K) (a b : K) :
    F.mul (F.neg a) b = F.neg (F.mul a b) := by
  rw [F.mul_comm, f_mul_neg, F.mul_comm]

private theorem f_mul_eq_zero_left {K : Type} (F : BaseField K) {a b : K}
    (ha : a ≠ F.zero) (h : F.mul a b = F.zero) : b = F.zero := by
  have h1 := congrArg (F.mul (F.inv a)) h
  rw [← F.mul_assoc, F.mul_comm (F.inv a) a, F.mul_inv_cancel a ha, F.one_mul, f_mul_zero] at h1
  exact h1

private theorem f_natCast_add {K : Type} (F : BaseField K) (m n : Nat) :
    natCast F (m + n) = F.add (natCast F m) (natCast F n) := by
  induction n with
  | zero => simp [natCast, f_add_zero]
  | succ k ih =>
      rw [Nat.add_succ, natCast, natCast, ih, F.add_assoc]

private theorem f_natCast_mul {K : Type} (F : BaseField K) (m n : Nat) :
    natCast F (m * n) = F.mul (natCast F m) (natCast F n) := by
  induction n with
  | zero => simp [natCast, f_mul_zero]
  | succ k ih =>
      rw [Nat.mul_succ, f_natCast_add, ih, natCast, F.mul_add, f_mul_one]

private theorem lm_add_zero {D : Type} {R : AssocRing D} {M : Type} (L : LeftMod R M) (x : M) :
    L.add x L.zero = x := by
  rw [L.add_comm, L.zero_add]

private theorem lm_add_neg {D : Type} {R : AssocRing D} {M : Type} (L : LeftMod R M) (x : M) :
    L.add x (L.neg x) = L.zero := by
  rw [L.add_comm, L.neg_add_cancel]

private theorem lm_add_left_cancel {D : Type} {R : AssocRing D} {M : Type} (L : LeftMod R M)
    {x y z : M} (h : L.add x y = L.add x z) : y = z := by
  have h1 := congrArg (L.add (L.neg x)) h
  rw [← L.add_assoc, ← L.add_assoc, L.neg_add_cancel, L.zero_add, L.zero_add] at h1
  exact h1

private theorem lm_smul_zero {D : Type} {R : AssocRing D} {M : Type} (L : LeftMod R M) (d : D) :
    L.smul d L.zero = L.zero := by
  have h : L.add (L.smul d L.zero) (L.smul d L.zero) = L.add (L.smul d L.zero) L.zero := by
    rw [← L.smul_add, L.zero_add, lm_add_zero]
  exact lm_add_left_cancel L h

private theorem lm_neg_zero {D : Type} {R : AssocRing D} {M : Type} (L : LeftMod R M) :
    L.neg L.zero = L.zero := by
  have h : L.add L.zero (L.neg L.zero) = L.add L.zero L.zero := by
    rw [lm_add_neg, L.zero_add]
  exact lm_add_left_cancel L h

private theorem lm_hom_zero {D : Type} {R : AssocRing D} {M₁ M₂ : Type}
    {L₁ : LeftMod R M₁} {L₂ : LeftMod R M₂} (f : LeftModHom L₁ L₂) :
    f.toFun L₁.zero = L₂.zero := by
  have h : L₂.add (f.toFun L₁.zero) (f.toFun L₁.zero) = L₂.add (f.toFun L₁.zero) L₂.zero := by
    rw [← f.map_add, L₁.zero_add, lm_add_zero]
  exact lm_add_left_cancel L₂ h

private theorem r_add_zero {D : Type} (R : AssocRing D) (a : D) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem r_add_neg {D : Type} (R : AssocRing D) (a : D) : R.add a (R.neg a) = R.zero := by
  rw [R.add_comm, R.neg_add_cancel]

private theorem rm_add_zero {D : Type} {R : AssocRing D} {N : Type} (RN : RightMod R N) (x : N) :
    RN.add x RN.zero = x := by
  rw [RN.add_comm, RN.zero_add]

private theorem rm_add_left_cancel {D : Type} {R : AssocRing D} {N : Type} (RN : RightMod R N)
    {x y z : N} (h : RN.add x y = RN.add x z) : y = z := by
  have h1 := congrArg (RN.add (RN.neg x)) h
  rw [← RN.add_assoc, ← RN.add_assoc, RN.neg_add_cancel, RN.zero_add, RN.zero_add] at h1
  exact h1

private theorem res_aug_zero {D : Type} {R : AssocRing D} {Ω : Type} {RΩ : RightMod R Ω}
    (res : TwoTermFreeRes RΩ) : res.aug R.zero = RΩ.zero := by
  have h : RΩ.add (res.aug R.zero) (res.aug R.zero) = RΩ.add (res.aug R.zero) RΩ.zero := by
    rw [← res.aug_add, R.zero_add, rm_add_zero]
  exact rm_add_left_cancel RΩ h

private theorem res_aug_neg {D : Type} {R : AssocRing D} {Ω : Type} {RΩ : RightMod R Ω}
    (res : TwoTermFreeRes RΩ) (d : D) : res.aug (R.neg d) = RΩ.neg (res.aug d) := by
  have h : RΩ.add (res.aug d) (res.aug (R.neg d)) = RΩ.add (res.aug d) (RΩ.neg (res.aug d)) := by
    rw [← res.aug_add, r_add_neg, res_aug_zero, RΩ.add_comm, RΩ.neg_add_cancel]
  exact rm_add_left_cancel RΩ h

/-! ## Section 2: Part 1 — General Derived-Functor Arrow from Any 0-Cocycle -/

private theorem tot0Cocycle_of_smul {D : Type} {R : AssocRing D} {Ω : Type} {RΩ : RightMod R Ω}
    (res : TwoTermFreeRes RΩ) (C : NonNegLeftComplex R) (s : C.obj 0) (hs : IsZeroCocycle C s)
    (d : D) : IsTot0Cocycle res C ((C.mod 0).smul d s, (C.mod 1).zero) := by
  constructor
  · rw [(C.diff 0).map_smul, hs, lm_smul_zero, lm_smul_zero, (C.mod 1).zero_add]
  · exact lm_hom_zero (C.diff 1)

private theorem totH0Mk_eq_of_aug_eq {D : Type} {R : AssocRing D} {Ω : Type} {RΩ : RightMod R Ω}
    (res : TwoTermFreeRes RΩ) (C : NonNegLeftComplex R) (s : C.obj 0) (hs : IsZeroCocycle C s)
    {d₁ d₂ : D} (haug : res.aug d₁ = res.aug d₂)
    (h₁ : IsTot0Cocycle res C ((C.mod 0).smul d₁ s, (C.mod 1).zero))
    (h₂ : IsTot0Cocycle res C ((C.mod 0).smul d₂ s, (C.mod 1).zero)) :
    totH0Mk res C ⟨((C.mod 0).smul d₁ s, (C.mod 1).zero), h₁⟩ =
    totH0Mk res C ⟨((C.mod 0).smul d₂ s, (C.mod 1).zero), h₂⟩ := by
  have hdiff : res.aug (R.add d₁ (R.neg d₂)) = RΩ.zero := by
    rw [res.aug_add, res_aug_neg, haug, RΩ.add_comm, RΩ.neg_add_cancel]
  obtain ⟨q, hq⟩ := (res.exact_zero (R.add d₁ (R.neg d₂))).mp hdiff
  have hd₁ : d₁ = R.add d₂ (R.mul res.gen q) := by
    calc d₁ = R.add d₁ R.zero := (r_add_zero R d₁).symm
      _ = R.add d₁ (R.add (R.neg d₂) d₂) := by rw [R.neg_add_cancel]
      _ = R.add (R.add d₁ (R.neg d₂)) d₂ := (R.add_assoc _ _ _).symm
      _ = R.add (R.mul res.gen q) d₂ := by rw [hq]
      _ = R.add d₂ (R.mul res.gen q) := R.add_comm _ _
  apply Quot.sound
  refine ⟨(C.mod 0).smul q s, ?_, ?_⟩
  · dsimp only
    rw [hd₁, (C.mod 0).add_smul, (C.mod 0).mul_smul]
  · dsimp only
    rw [(C.diff 0).map_smul, hs, lm_smul_zero, lm_neg_zero, (C.mod 1).zero_add]

private theorem derived_arrow_from_cocycle :
    ∀ (D : Type) (R : AssocRing D) (Ω : Type) (RΩ : RightMod R Ω)
      (res : TwoTermFreeRes RΩ) (C : NonNegLeftComplex R) (s : C.obj 0),
      IsZeroCocycle C s →
      ∃ Φ : Ω → TotH0 res C,
        (∀ d : D, ∃ h : IsTot0Cocycle res C ((C.mod 0).smul d s, (C.mod 1).zero),
          Φ (res.aug d) = totH0Mk res C ⟨((C.mod 0).smul d s, (C.mod 1).zero), h⟩) ∧
        (∀ d₁ d₂ : D,
          ∃ h : IsTot0Cocycle res C
            ((C.mod 0).add ((C.mod 0).smul d₁ s) ((C.mod 0).smul d₂ s), (C.mod 1).zero),
          Φ (RΩ.add (res.aug d₁) (res.aug d₂)) =
            totH0Mk res C
              ⟨((C.mod 0).add ((C.mod 0).smul d₁ s) ((C.mod 0).smul d₂ s), (C.mod 1).zero), h⟩) := by
  intro D R Ω RΩ res C s hs
  let Φ : Ω → TotH0 res C := fun ω =>
    totH0Mk res C ⟨((C.mod 0).smul (res.rep ω) s, (C.mod 1).zero),
      tot0Cocycle_of_smul res C s hs (res.rep ω)⟩
  refine ⟨Φ, ?_, ?_⟩
  · intro d
    refine ⟨tot0Cocycle_of_smul res C s hs d, ?_⟩
    exact totH0Mk_eq_of_aug_eq res C s hs (res.aug_rep (res.aug d)) _ _
  · intro d₁ d₂
    have hsum : (C.mod 0).add ((C.mod 0).smul d₁ s) ((C.mod 0).smul d₂ s) =
        (C.mod 0).smul (R.add d₁ d₂) s := ((C.mod 0).add_smul d₁ d₂ s).symm
    have hc : IsTot0Cocycle res C
        ((C.mod 0).add ((C.mod 0).smul d₁ s) ((C.mod 0).smul d₂ s), (C.mod 1).zero) := by
      rw [hsum]
      exact tot0Cocycle_of_smul res C s hs (R.add d₁ d₂)
    refine ⟨hc, ?_⟩
    have hstep : Φ (RΩ.add (res.aug d₁) (res.aug d₂)) =
        totH0Mk res C ⟨((C.mod 0).smul (R.add d₁ d₂) s, (C.mod 1).zero),
          tot0Cocycle_of_smul res C s hs (R.add d₁ d₂)⟩ := by
      rw [← res.aug_add]
      exact totH0Mk_eq_of_aug_eq res C s hs (res.aug_rep (res.aug (R.add d₁ d₂))) _ _
    rw [hstep]
    congr 1
    exact Subtype.ext (Prod.ext hsum.symm rfl)

/-! ## Section 3: Polynomial & Laurent Arithmetic and Part 2 (P^1 Obstruction) -/

private theorem polyEq_refl {K : Type} (F : BaseField K) (p : List K) : PolyEq F p p :=
  fun _ => rfl

private theorem polyEq_symm {K : Type} (F : BaseField K) {p q : List K}
    (h : PolyEq F p q) : PolyEq F q p :=
  fun n => (h n).symm

private theorem polyEq_trans {K : Type} (F : BaseField K) {p q r : List K}
    (h₁ : PolyEq F p q) (h₂ : PolyEq F q r) : PolyEq F p r :=
  fun n => (h₁ n).trans (h₂ n)

private def polyCoeffQ {K : Type} (F : BaseField K) : Poly F → Nat → K :=
  Quot.lift (polyCoeff F) (fun _ _ h => funext h)

private theorem polyEq_of_quot_eq {K : Type} (F : BaseField K) {p q : List K}
    (h : Quot.mk (PolyEq F) p = Quot.mk (PolyEq F) q) : PolyEq F p q :=
  fun n => congrArg (fun x => polyCoeffQ F x n) h

private def laurentCoeffQ {K : Type} (F : BaseField K) : Laurent F → Int → K :=
  Quot.lift (laurentCoeff F) (fun _ _ h => funext h)

private theorem laurentEq_of_quot_eq {K : Type} (F : BaseField K) {f g : List K × List K}
    (h : Quot.mk (LaurentEq F) f = Quot.mk (LaurentEq F) g) : LaurentEq F f g :=
  fun m => congrArg (fun x => laurentCoeffQ F x m) h

private theorem polyCoeff_add {K : Type} (F : BaseField K) (p q : List K) (n : Nat) :
    polyCoeff F (polyAddRaw F p q) n = F.add (polyCoeff F p n) (polyCoeff F q n) := by
  induction p generalizing q n with
  | nil => simp [polyAddRaw, polyCoeff, F.zero_add]
  | cons a ps ih =>
      cases q with
      | nil => simp [polyAddRaw, polyCoeff, f_add_zero]
      | cons b qs =>
          cases n with
          | zero => rfl
          | succ k => exact ih qs k

private theorem polyCoeff_neg {K : Type} (F : BaseField K) (p : List K) (n : Nat) :
    polyCoeff F (polyNegRaw F p) n = F.neg (polyCoeff F p n) := by
  induction p generalizing n with
  | nil => simp [polyNegRaw, polyCoeff, f_neg_zero]
  | cons a ps ih =>
      cases n with
      | zero => rfl
      | succ k => exact ih k

private theorem polyCoeff_smul {K : Type} (F : BaseField K) (c : K) (p : List K) (n : Nat) :
    polyCoeff F (polySmulRaw F c p) n = F.mul c (polyCoeff F p n) := by
  induction p generalizing n with
  | nil => simp [polySmulRaw, polyCoeff, f_mul_zero]
  | cons a ps ih =>
      cases n with
      | zero => rfl
      | succ k => exact ih k

private theorem polyCoeff_drop {K : Type} (F : BaseField K) (p : List K) (k n : Nat) :
    polyCoeff F (p.drop k) n = polyCoeff F p (k + n) := by
  induction k generalizing p with
  | zero => simp
  | succ m ih =>
      cases p with
      | nil => simp [polyCoeff]
      | cons a ps =>
          rw [List.drop_succ_cons, ih ps, Nat.succ_add, polyCoeff]

private theorem polyCoeff_tail {K : Type} (F : BaseField K) (p : List K) (n : Nat) :
    polyCoeff F p.tail n = polyCoeff F p (n + 1) := by
  cases p with
  | nil => rfl
  | cons a ps => rfl

private theorem cech_p1_h0_zero {K : Type} (F : BaseField K) (p q : List K)
    (h : LaurentEq F (cechDiffP1Raw F p q) ([], [])) :
    PolyEq F p [] ∧ PolyEq F q [] := by
  constructor
  · intro n
    have hn := h (Int.ofNat (n + 2))
    simpa [laurentCoeff, cechDiffP1Raw, polyCoeff] using hn
  · intro n
    cases n with
    | zero =>
        have h0 := h (Int.ofNat 0)
        simp only [laurentCoeff, cechDiffP1Raw, polyCoeff] at h0
        have h1 := congrArg F.neg h0
        rw [f_neg_neg, f_neg_zero] at h1
        exact h1
    | succ k =>
        have hk := h (Int.negSucc k)
        simp only [laurentCoeff, cechDiffP1Raw, polyCoeff_neg, polyCoeff_tail, polyCoeff] at hk
        have h1 := congrArg F.neg hk
        rw [f_neg_neg, f_neg_zero] at h1
        exact h1

private theorem cech_p1_obstruction :
    ∀ (K : Type) (F : BaseField K),
      (∀ p q : List K,
        LaurentEq F (cechDiffP1Raw F p q) ([], []) →
        PolyEq F p [] ∧ PolyEq F q []) ∧
      (∀ f : List K × List K,
        laurentCoeff F f 1 = F.zero ↔
        ∃ p q : List K, LaurentEq F (cechDiffP1Raw F p q) f) ∧
      (∀ c : K, ∃ f : List K × List K, laurentCoeff F f 1 = c) ∧
      (∀ φ : K → Poly F × Poly F,
        (∀ c : K, ∀ p q : List K,
          φ c = (Quot.mk (PolyEq F) p, Quot.mk (PolyEq F) q) →
          Quot.mk (LaurentEq F) (cechDiffP1Raw F p q) = Quot.mk (LaurentEq F) ([], [])) →
        ∀ c : K, φ c = (Quot.mk (PolyEq F) [], Quot.mk (PolyEq F) [])) := by
  intro K F
  refine ⟨cech_p1_h0_zero F, ?_, ?_, ?_⟩
  · intro f
    constructor
    · intro hf1
      refine ⟨f.1.drop 2, F.neg (polyCoeff F f.1 0) :: polyNegRaw F f.2, ?_⟩
      intro m
      cases m with
      | ofNat n =>
          cases n with
          | zero =>
              simp [laurentCoeff, cechDiffP1Raw, polyCoeff, f_neg_neg]
          | succ k =>
              cases k with
              | zero =>
                  simpa [laurentCoeff, cechDiffP1Raw, polyCoeff] using hf1.symm
              | succ r =>
                  simp only [laurentCoeff, cechDiffP1Raw, polyCoeff, polyCoeff_drop]
                  congr 1
                  omega
      | negSucc n =>
          simp [laurentCoeff, cechDiffP1Raw, polyCoeff_neg, f_neg_neg]
    · rintro ⟨p, q, hpq⟩
      have h1 := hpq (Int.ofNat 1)
      simpa [laurentCoeff, cechDiffP1Raw, polyCoeff] using h1.symm
  · intro c
    exact ⟨([F.zero, c], []), rfl⟩
  · intro φ hφ c
    rcases hpq : φ c with ⟨u, v⟩
    induction u using Quot.ind with
    | _ p =>
      induction v using Quot.ind with
      | _ q =>
        have hzero := hφ c p q hpq
        have hleq := laurentEq_of_quot_eq F hzero
        obtain ⟨hp, hq⟩ := cech_p1_h0_zero F p q hleq
        exact Prod.ext (Quot.sound hp) (Quot.sound hq)

/-! ## Section 4: Polynomial Ring & Derivative Identities, Weyl Algebra, Spencer Resolution, and Delta Module -/

private theorem polyAdd_congr {K : Type} (F : BaseField K) {p₁ p₂ q₁ q₂ : List K}
    (hp : PolyEq F p₁ p₂) (hq : PolyEq F q₁ q₂) :
    PolyEq F (polyAddRaw F p₁ q₁) (polyAddRaw F p₂ q₂) := by
  intro n
  rw [polyCoeff_add, polyCoeff_add, hp n, hq n]

private theorem polyNeg_congr {K : Type} (F : BaseField K) {p q : List K}
    (h : PolyEq F p q) : PolyEq F (polyNegRaw F p) (polyNegRaw F q) := by
  intro n
  rw [polyCoeff_neg, polyCoeff_neg, h n]

private theorem polySmul_congr {K : Type} (F : BaseField K) (c : K) {p q : List K}
    (h : PolyEq F p q) : PolyEq F (polySmulRaw F c p) (polySmulRaw F c q) := by
  intro n
  rw [polyCoeff_smul, polyCoeff_smul, h n]

private theorem polyAdd_zero_left {K : Type} (F : BaseField K) (p : List K) :
    PolyEq F (polyAddRaw F [] p) p :=
  fun _ => rfl

private theorem polyAdd_zero_right {K : Type} (F : BaseField K) (p : List K) :
    PolyEq F (polyAddRaw F p []) p := by
  intro n
  rw [polyCoeff_add, polyCoeff, f_add_zero]

private theorem polyAdd_comm {K : Type} (F : BaseField K) (p q : List K) :
    PolyEq F (polyAddRaw F p q) (polyAddRaw F q p) := by
  intro n
  rw [polyCoeff_add, polyCoeff_add, F.add_comm]

private theorem polyAdd_assoc {K : Type} (F : BaseField K) (p q r : List K) :
    PolyEq F (polyAddRaw F (polyAddRaw F p q) r) (polyAddRaw F p (polyAddRaw F q r)) := by
  intro n
  simp only [polyCoeff_add, F.add_assoc]

private theorem polyAdd_neg_left {K : Type} (F : BaseField K) (p : List K) :
    PolyEq F (polyAddRaw F (polyNegRaw F p) p) [] := by
  intro n
  rw [polyCoeff_add, polyCoeff_neg, F.neg_add_cancel, polyCoeff]

private theorem polyMul_zero_right {K : Type} (F : BaseField K) (p : List K) :
    PolyEq F (polyMulRaw F p []) [] := by
  induction p with
  | nil => exact polyEq_refl F []
  | cons a ps ih =>
      intro n
      rw [polyMulRaw, polyCoeff_add, polyCoeff_smul, polyCoeff, f_mul_zero, F.zero_add]
      cases n with
      | zero => rfl
      | succ k => exact ih k

private theorem polyMul_congr_right {K : Type} (F : BaseField K) (p : List K) {q₁ q₂ : List K}
    (hq : PolyEq F q₁ q₂) : PolyEq F (polyMulRaw F p q₁) (polyMulRaw F p q₂) := by
  induction p with
  | nil => exact polyEq_refl F []
  | cons a ps ih =>
      intro n
      rw [polyMulRaw, polyMulRaw, polyCoeff_add, polyCoeff_add,
        polyCoeff_smul, polyCoeff_smul, hq n]
      congr 1
      cases n with
      | zero => rfl
      | succ k => exact ih k

private theorem polyMul_congr_left {K : Type} (F : BaseField K) {p₁ p₂ : List K}
    (hp : PolyEq F p₁ p₂) (q : List K) : PolyEq F (polyMulRaw F p₁ q) (polyMulRaw F p₂ q) := by
  induction p₁ generalizing p₂ with
  | nil =>
      induction p₂ with
      | nil => exact polyEq_refl F []
      | cons b qs ih₂ =>
          have hb : b = F.zero := (hp 0).symm
          have hqs : PolyEq F [] qs := fun k => hp (k + 1)
          intro n
          rw [polyMulRaw, polyMulRaw, polyCoeff_add, polyCoeff_smul, hb, f_zero_mul, F.zero_add]
          cases n with
          | zero => rfl
          | succ k => exact ih₂ hqs k
  | cons a ps ih =>
      cases p₂ with
      | nil =>
          have ha : a = F.zero := hp 0
          have hps : PolyEq F ps [] := fun k => hp (k + 1)
          intro n
          rw [polyMulRaw, polyMulRaw, polyCoeff_add, polyCoeff_smul, ha, f_zero_mul, F.zero_add]
          cases n with
          | zero => rfl
          | succ k => exact ih hps k
      | cons b qs =>
          have hab : a = b := hp 0
          have hps : PolyEq F ps qs := fun k => hp (k + 1)
          intro n
          rw [polyMulRaw, polyMulRaw, polyCoeff_add, polyCoeff_add,
            polyCoeff_smul, polyCoeff_smul, hab]
          congr 1
          cases n with
          | zero => rfl
          | succ k => exact ih hps k

private theorem polyMul_add_left {K : Type} (F : BaseField K) (p q r : List K) :
    PolyEq F (polyMulRaw F (polyAddRaw F p q) r) (polyAddRaw F (polyMulRaw F p r) (polyMulRaw F q r)) := by
  induction p generalizing q with
  | nil =>
      intro n
      simp [polyAddRaw, polyMulRaw]
  | cons a ps ih =>
      cases q with
      | nil =>
          intro n
          simp [polyAddRaw, polyMulRaw, polyCoeff_add, polyCoeff, f_add_zero]
      | cons b qs =>
          intro n
          simp only [polyAddRaw, polyMulRaw, polyCoeff_add, polyCoeff_smul, f_add_mul]
          cases n with
          | zero =>
              simp only [polyCoeff, f_add_zero]
          | succ k =>
              simp only [polyCoeff]
              rw [ih qs k, polyCoeff_add]
              rw [F.add_assoc, F.add_assoc]
              congr 1
              rw [← F.add_assoc, F.add_comm (F.mul b (polyCoeff F r (k + 1))), F.add_assoc]

private theorem polyMul_add_right {K : Type} (F : BaseField K) (p q r : List K) :
    PolyEq F (polyMulRaw F p (polyAddRaw F q r)) (polyAddRaw F (polyMulRaw F p q) (polyMulRaw F p r)) := by
  induction p with
  | nil =>
      intro n
      simp [polyMulRaw, polyCoeff_add, polyCoeff, F.zero_add]
  | cons a ps ih =>
      intro n
      simp only [polyMulRaw, polyCoeff_add, polyCoeff_smul, F.mul_add]
      cases n with
      | zero =>
          simp only [polyCoeff, f_add_zero]
      | succ k =>
          simp only [polyCoeff]
          rw [ih k, polyCoeff_add]
          rw [F.add_assoc, F.add_assoc]
          congr 1
          rw [← F.add_assoc, F.add_comm (F.mul a (polyCoeff F r (k + 1))), F.add_assoc]

private theorem polyMul_smul_left {K : Type} (F : BaseField K) (c : K) (p q : List K) :
    PolyEq F (polyMulRaw F (polySmulRaw F c p) q) (polySmulRaw F c (polyMulRaw F p q)) := by
  induction p with
  | nil =>
      intro n
      simp [polySmulRaw, polyMulRaw, polyCoeff]
  | cons a ps ih =>
      intro n
      change polyCoeff F (polyMulRaw F (F.mul c a :: polySmulRaw F c ps) q) n =
        polyCoeff F (polySmulRaw F c (polyMulRaw F (a :: ps) q)) n
      rw [polyMulRaw, polyCoeff_smul, polyMulRaw, polyCoeff_add, polyCoeff_add,
        polyCoeff_smul, polyCoeff_smul, F.mul_add, F.mul_assoc]
      congr 1
      cases n with
      | zero => simp [polyCoeff, f_mul_zero]
      | succ k =>
          simpa [polyCoeff, polyCoeff_smul] using ih k

private theorem polyMul_cons_zero_left {K : Type} (F : BaseField K) (p q : List K) :
    PolyEq F (polyMulRaw F (F.zero :: p) q) (F.zero :: polyMulRaw F p q) := by
  intro n
  rw [polyMulRaw, polyCoeff_add, polyCoeff_smul, f_zero_mul, F.zero_add]

private theorem polyMul_assoc {K : Type} (F : BaseField K) (p q r : List K) :
    PolyEq F (polyMulRaw F (polyMulRaw F p q) r) (polyMulRaw F p (polyMulRaw F q r)) := by
  induction p with
  | nil => exact polyEq_refl F []
  | cons a ps ih =>
      apply polyEq_trans F (polyMul_add_left F _ _ _)
      apply polyAdd_congr F (polyMul_smul_left F a q r)
      apply polyEq_trans F (polyMul_cons_zero_left F _ _)
      intro n
      cases n with
      | zero => rfl
      | succ k => exact ih k

private theorem polyMul_one_left {K : Type} (F : BaseField K) (p : List K) :
    PolyEq F (polyMulRaw F [F.one] p) p := by
  intro n
  rw [polyMulRaw, polyCoeff_add, polyCoeff_smul, F.one_mul, polyMulRaw]
  cases n with
  | zero => simp [polyCoeff, f_add_zero]
  | succ k => simp [polyCoeff, f_add_zero]

private theorem polyMul_one_right {K : Type} (F : BaseField K) (p : List K) :
    PolyEq F (polyMulRaw F p [F.one]) p := by
  induction p with
  | nil => exact polyEq_refl F []
  | cons a ps ih =>
      intro n
      rw [polyMulRaw, polyCoeff_add, polyCoeff_smul]
      cases n with
      | zero => simp [polyCoeff, f_mul_one, f_add_zero]
      | succ k => simp [polyCoeff, f_mul_zero, F.zero_add, ih k]

private theorem polyCoeff_derivAux {K : Type} (F : BaseField K) (k : Nat) (p : List K) (n : Nat) :
    polyCoeff F (polyDerivAux F k p) n = F.mul (natCast F (k + n)) (polyCoeff F p n) := by
  induction p generalizing k n with
  | nil => simp [polyDerivAux, polyCoeff, f_mul_zero]
  | cons a ps ih =>
      cases n with
      | zero => simp [polyDerivAux, polyCoeff]
      | succ m =>
          rw [polyDerivAux, polyCoeff, ih (k + 1) m, polyCoeff]
          congr 2
          omega

private theorem polyCoeff_deriv {K : Type} (F : BaseField K) (p : List K) (n : Nat) :
    polyCoeff F (polyDerivRaw F p) n = F.mul (natCast F (n + 1)) (polyCoeff F p (n + 1)) := by
  cases p with
  | nil => simp [polyDerivRaw, polyCoeff, f_mul_zero]
  | cons a ps =>
      rw [polyDerivRaw, polyCoeff_derivAux, polyCoeff]
      congr 2
      omega

private theorem polyDeriv_congr {K : Type} (F : BaseField K) {p q : List K}
    (h : PolyEq F p q) : PolyEq F (polyDerivRaw F p) (polyDerivRaw F q) := by
  intro n
  rw [polyCoeff_deriv, polyCoeff_deriv, h (n + 1)]

private theorem polyDeriv_add {K : Type} (F : BaseField K) (p q : List K) :
    PolyEq F (polyDerivRaw F (polyAddRaw F p q)) (polyAddRaw F (polyDerivRaw F p) (polyDerivRaw F q)) := by
  intro n
  rw [polyCoeff_deriv, polyCoeff_add, polyCoeff_add, polyCoeff_deriv, polyCoeff_deriv, F.mul_add]

private theorem polyDeriv_neg {K : Type} (F : BaseField K) (p : List K) :
    PolyEq F (polyDerivRaw F (polyNegRaw F p)) (polyNegRaw F (polyDerivRaw F p)) := by
  intro n
  rw [polyCoeff_deriv, polyCoeff_neg, polyCoeff_neg, polyCoeff_deriv, f_mul_neg]

private theorem polyDeriv_smul {K : Type} (F : BaseField K) (c : K) (p : List K) :
    PolyEq F (polyDerivRaw F (polySmulRaw F c p)) (polySmulRaw F c (polyDerivRaw F p)) := by
  intro n
  rw [polyCoeff_deriv, polyCoeff_smul, polyCoeff_smul, polyCoeff_deriv,
    ← F.mul_assoc, F.mul_comm (natCast F (n + 1)) c, F.mul_assoc]

private theorem polyDeriv_cons_zero {K : Type} (F : BaseField K) (p : List K) :
    PolyEq F (polyDerivRaw F (F.zero :: p)) (polyAddRaw F p (F.zero :: polyDerivRaw F p)) := by
  intro n
  rw [polyCoeff_deriv, polyCoeff, polyCoeff_add]
  cases n with
  | zero =>
      simp [natCast, F.zero_add, F.one_mul, polyCoeff, f_add_zero]
  | succ k =>
      simp only [polyCoeff, polyCoeff_deriv, natCast]
      rw [f_add_mul, F.one_mul, F.add_comm]

private theorem polyDeriv_mul {K : Type} (F : BaseField K) (p q : List K) :
    PolyEq F (polyDerivRaw F (polyMulRaw F p q))
      (polyAddRaw F (polyMulRaw F (polyDerivRaw F p) q) (polyMulRaw F p (polyDerivRaw F q))) := by
  induction p with
  | nil =>
      intro n
      simp [polyMulRaw, polyDerivRaw, polyCoeff_add, polyCoeff, F.zero_add]
  | cons a ps ih =>
      have hL : PolyEq F (polyDerivRaw F (polyMulRaw F (a :: ps) q))
          (polyAddRaw F (polySmulRaw F a (polyDerivRaw F q))
            (polyAddRaw F (polyMulRaw F ps q)
              (F.zero :: polyAddRaw F (polyMulRaw F (polyDerivRaw F ps) q)
                (polyMulRaw F ps (polyDerivRaw F q))))) := by
        apply polyEq_trans F (polyDeriv_add F _ _)
        apply polyAdd_congr F (polyDeriv_smul F a q)
        apply polyEq_trans F (polyDeriv_cons_zero F _)
        apply polyAdd_congr F (polyEq_refl F _)
        intro n
        cases n with
        | zero => rfl
        | succ k => exact ih k
      have hderiv_cons : PolyEq F (polyDerivRaw F (a :: ps))
          (polyAddRaw F ps (F.zero :: polyDerivRaw F ps)) := by
        intro n
        rw [polyCoeff_deriv, polyCoeff, polyCoeff_add]
        cases n with
        | zero => simp [natCast, F.zero_add, F.one_mul, polyCoeff, f_add_zero]
        | succ k =>
            simp only [polyCoeff, polyCoeff_deriv, natCast]
            rw [f_add_mul, F.one_mul, F.add_comm]
      have hR : PolyEq F
          (polyAddRaw F (polyMulRaw F (polyDerivRaw F (a :: ps)) q)
            (polyMulRaw F (a :: ps) (polyDerivRaw F q)))
          (polyAddRaw F (polySmulRaw F a (polyDerivRaw F q))
            (polyAddRaw F (polyMulRaw F ps q)
              (F.zero :: polyAddRaw F (polyMulRaw F (polyDerivRaw F ps) q)
                (polyMulRaw F ps (polyDerivRaw F q))))) := by
        intro n
        rw [polyCoeff_add, polyMul_congr_left F hderiv_cons q n, polyMul_add_left F _ _ _ n,
          polyCoeff_add, polyMul_cons_zero_left F _ _ n, polyMulRaw, polyCoeff_add,
          polyCoeff_add, polyCoeff_add]
        cases n with
        | zero =>
            simp only [polyCoeff, f_add_zero]
            exact F.add_comm _ _
        | succ k =>
            simp only [polyCoeff, polyCoeff_add]
            let x := polyCoeff F (polyMulRaw F ps q) (k + 1)
            let y := polyCoeff F (polyMulRaw F (polyDerivRaw F ps) q) k
            let z := polyCoeff F (polySmulRaw F a (polyDerivRaw F q)) (k + 1)
            let w := polyCoeff F (polyMulRaw F ps (polyDerivRaw F q)) k
            change F.add (F.add x y) (F.add z w) = F.add z (F.add x (F.add y w))
            rw [F.add_comm (F.add x y) (F.add z w), F.add_assoc,
              F.add_comm w (F.add x y), F.add_assoc]
      exact polyEq_trans F hL (polyEq_symm F hR)

/-- Formal antiderivative `∫ g(y) dy` in characteristic zero. -/
private def polyIntegAux {K : Type} (F : BaseField K) (k : Nat) : List K → List K
  | [] => []
  | a :: ps => F.mul (F.inv (natCast F k)) a :: polyIntegAux F (k + 1) ps

private def polyIntegRaw {K : Type} (F : BaseField K) (g : List K) : List K :=
  F.zero :: polyIntegAux F 1 g

private theorem polyCoeff_integAux {K : Type} (F : BaseField K) (k : Nat) (g : List K) (n : Nat) :
    polyCoeff F (polyIntegAux F k g) n = F.mul (F.inv (natCast F (k + n))) (polyCoeff F g n) := by
  induction g generalizing k n with
  | nil => simp [polyIntegAux, polyCoeff, f_mul_zero]
  | cons a ps ih =>
      cases n with
      | zero => simp [polyIntegAux, polyCoeff]
      | succ m =>
          rw [polyIntegAux, polyCoeff, ih (k + 1) m, polyCoeff]
          have hk : k + 1 + m = k + (m + 1) := by omega
          rw [hk]

private theorem polyDeriv_integ {K : Type} (F : BaseField K) (h0 : IsCharZero F) (g : List K) :
    PolyEq F (polyDerivRaw F (polyIntegRaw F g)) g := by
  intro n
  rw [polyCoeff_deriv, polyIntegRaw, polyCoeff, polyCoeff_integAux, ← F.mul_assoc]
  have hk : 1 + n = n + 1 := by omega
  rw [hk, F.mul_inv_cancel (natCast F (n + 1)) (h0 n), F.one_mul]

/-- Faithful action of raw Weyl algebra elements on `K[y]`. -/
private def weylActPolyRaw {K : Type} (F : BaseField K) : List (List K) → List K → List K
  | [], _ => []
  | c :: rest, f => polyAddRaw F (polyMulRaw F c f) (weylActPolyRaw F rest (polyDerivRaw F f))

private theorem weylAct_congr_poly {K : Type} (F : BaseField K) (P : List (List K))
    {f₁ f₂ : List K} (hf : PolyEq F f₁ f₂) :
    PolyEq F (weylActPolyRaw F P f₁) (weylActPolyRaw F P f₂) := by
  induction P generalizing f₁ f₂ with
  | nil => exact polyEq_refl F []
  | cons c rest ih =>
      exact polyAdd_congr F (polyMul_congr_right F c hf) (ih (polyDeriv_congr F hf))

private theorem weylAct_zero_poly {K : Type} (F : BaseField K) (P : List (List K)) :
    PolyEq F (weylActPolyRaw F P []) [] := by
  induction P with
  | nil => exact polyEq_refl F []
  | cons c rest ih =>
      apply polyEq_trans F (polyAdd_congr F (polyMul_zero_right F c) ih)
      exact polyEq_refl F []

private theorem weylAct_congr_weyl {K : Type} (F : BaseField K) {P Q : List (List K)}
    (h : WeylEq F P Q) (f : List K) :
    PolyEq F (weylActPolyRaw F P f) (weylActPolyRaw F Q f) := by
  induction P generalizing Q f with
  | nil =>
      induction Q generalizing f with
      | nil => exact polyEq_refl F []
      | cons d rest ihQ =>
          have hd : PolyEq F [] d := fun i => h 0 i
          have hrest : WeylEq F [] rest := fun j i => h (j + 1) i
          apply polyEq_symm F
          apply polyEq_trans F (polyAdd_congr F
            (polyMul_congr_left F (polyEq_symm F hd) f)
            (polyEq_symm F (ihQ hrest (polyDerivRaw F f))))
          exact polyEq_refl F []
  | cons c rest ih =>
      cases Q with
      | nil =>
          have hc : PolyEq F c [] := fun i => h 0 i
          have hrest : WeylEq F rest [] := fun j i => h (j + 1) i
          apply polyEq_trans F (polyAdd_congr F
            (polyMul_congr_left F hc f)
            (ih hrest (polyDerivRaw F f)))
          exact polyEq_refl F []
      | cons d rest' =>
          have hcd : PolyEq F c d := fun i => h 0 i
          have hrest : WeylEq F rest rest' := fun j i => h (j + 1) i
          exact polyAdd_congr F (polyMul_congr_left F hcd f) (ih hrest (polyDerivRaw F f))

private theorem weylAct_add_weyl {K : Type} (F : BaseField K) (P Q : List (List K)) (f : List K) :
    PolyEq F (weylActPolyRaw F (weylAddRaw F P Q) f)
      (polyAddRaw F (weylActPolyRaw F P f) (weylActPolyRaw F Q f)) := by
  induction P generalizing Q f with
  | nil => exact polyEq_refl F _
  | cons c ps ih =>
      cases Q with
      | nil =>
          exact polyEq_symm F (polyAdd_zero_right F _)
      | cons d qs =>
          intro n
          simp only [weylAddRaw, weylActPolyRaw, polyCoeff_add]
          rw [polyMul_add_left F c d f n, ih qs (polyDerivRaw F f) n, polyCoeff_add, polyCoeff_add]
          rw [F.add_assoc, F.add_assoc]
          congr 1
          rw [← F.add_assoc, F.add_comm (polyCoeff F (polyMulRaw F d f) n), F.add_assoc]

private theorem weylAct_add_poly {K : Type} (F : BaseField K) (P : List (List K)) (f g : List K) :
    PolyEq F (weylActPolyRaw F P (polyAddRaw F f g))
      (polyAddRaw F (weylActPolyRaw F P f) (weylActPolyRaw F P g)) := by
  induction P generalizing f g with
  | nil => exact polyEq_refl F []
  | cons c rest ih =>
      intro n
      simp only [weylActPolyRaw, polyCoeff_add]
      rw [polyMul_add_right F c f g n,
        weylAct_congr_poly F rest (polyDeriv_add F f g) n,
        ih (polyDerivRaw F f) (polyDerivRaw F g) n, polyCoeff_add, polyCoeff_add]
      rw [F.add_assoc, F.add_assoc]
      congr 1
      rw [← F.add_assoc, F.add_comm (polyCoeff F (polyMulRaw F c g) n), F.add_assoc]

private theorem weylAct_mulPoly {K : Type} (F : BaseField K) (c : List K) (Q : List (List K))
    (f : List K) :
    PolyEq F (weylActPolyRaw F (weylMulPolyRaw F c Q) f)
      (polyMulRaw F c (weylActPolyRaw F Q f)) := by
  induction Q generalizing f with
  | nil => exact polyEq_symm F (polyMul_zero_right F c)
  | cons d qs ih =>
      apply polyEq_trans F (polyAdd_congr F (polyMul_assoc F c d f) (ih (polyDerivRaw F f)))
      exact polyEq_symm F (polyMul_add_right F c _ _)

private theorem weylAct_mulDLeft {K : Type} (F : BaseField K) (Q : List (List K)) (f : List K) :
    PolyEq F (weylActPolyRaw F (weylMulDLeftRaw F Q) f)
      (polyDerivRaw F (weylActPolyRaw F Q f)) := by
  induction Q generalizing f with
  | nil =>
      intro n
      simp [weylMulDLeftRaw, weylAddRaw, weylActPolyRaw, polyMulRaw, polyDerivRaw,
        polyCoeff_add, polyCoeff, F.zero_add]
  | cons d qs ih =>
      apply polyEq_trans F (weylAct_add_weyl F _ _ f)
      have h1 : PolyEq F (weylActPolyRaw F ((d :: qs).map (polyDerivRaw F)) f)
          (polyAddRaw F (polyMulRaw F (polyDerivRaw F d) f)
            (weylActPolyRaw F (qs.map (polyDerivRaw F)) (polyDerivRaw F f))) :=
        polyEq_refl F _
      have h2 : PolyEq F (weylActPolyRaw F ([] :: d :: qs) f)
          (polyAddRaw F (polyMulRaw F d (polyDerivRaw F f))
            (weylActPolyRaw F ([] :: qs) (polyDerivRaw F f))) := by
        intro n
        simp [weylActPolyRaw, polyMulRaw, polyCoeff_add, polyCoeff, F.zero_add]
      apply polyEq_trans F (polyAdd_congr F h1 h2)
      have h3 : PolyEq F
          (polyAddRaw F
            (polyAddRaw F (polyMulRaw F (polyDerivRaw F d) f)
              (weylActPolyRaw F (qs.map (polyDerivRaw F)) (polyDerivRaw F f)))
            (polyAddRaw F (polyMulRaw F d (polyDerivRaw F f))
              (weylActPolyRaw F ([] :: qs) (polyDerivRaw F f))))
          (polyAddRaw F
            (polyAddRaw F (polyMulRaw F (polyDerivRaw F d) f)
              (polyMulRaw F d (polyDerivRaw F f)))
            (polyAddRaw F
              (weylActPolyRaw F (qs.map (polyDerivRaw F)) (polyDerivRaw F f))
              (weylActPolyRaw F ([] :: qs) (polyDerivRaw F f)))) := by
        intro n
        simp only [polyCoeff_add]
        rw [F.add_assoc, F.add_assoc]
        congr 1
        rw [← F.add_assoc, F.add_comm (polyCoeff F (weylActPolyRaw F (qs.map (polyDerivRaw F)) (polyDerivRaw F f)) n),
          F.add_assoc]
      apply polyEq_trans F h3
      apply polyEq_trans F (polyAdd_congr F
        (polyEq_symm F (polyDeriv_mul F d f))
        (polyEq_trans F (polyEq_symm F (weylAct_add_weyl F _ _ (polyDerivRaw F f)))
          (ih (polyDerivRaw F f))))
      exact polyEq_symm F (polyDeriv_add F _ _)

private theorem weylAct_mul {K : Type} (F : BaseField K) (P Q : List (List K)) (f : List K) :
    PolyEq F (weylActPolyRaw F (weylMulRaw F P Q) f)
      (weylActPolyRaw F P (weylActPolyRaw F Q f)) := by
  induction P generalizing Q f with
  | nil => exact polyEq_refl F []
  | cons c rest ih =>
      apply polyEq_trans F (weylAct_add_weyl F _ _ f)
      apply polyAdd_congr F (weylAct_mulPoly F c Q f)
      apply polyEq_trans F (ih (weylMulDLeftRaw F Q) f)
      exact weylAct_congr_poly F rest (weylAct_mulDLeft F Q f)

private theorem weylAct_inj {K : Type} (F : BaseField K) (h0 : IsCharZero F)
    (P Q : List (List K))
    (h : ∀ f : List K, PolyEq F (weylActPolyRaw F P f) (weylActPolyRaw F Q f)) :
    WeylEq F P Q := by
  intro j
  induction j generalizing P Q with
  | zero =>
      have h1 := h [F.one]
      have hL : PolyEq F (weylActPolyRaw F P [F.one]) (P.headD []) := by
        cases P with
        | nil => exact polyEq_refl F []
        | cons c rest =>
            have hd : PolyEq F (polyDerivRaw F [F.one]) [] := by
              intro n; rfl
            apply polyEq_trans F (polyAdd_congr F (polyMul_one_right F c)
              (polyEq_trans F (weylAct_congr_poly F rest hd) (weylAct_zero_poly F rest)))
            exact polyAdd_zero_right F c
      have hR : PolyEq F (weylActPolyRaw F Q [F.one]) (Q.headD []) := by
        cases Q with
        | nil => exact polyEq_refl F []
        | cons d rest =>
            have hd : PolyEq F (polyDerivRaw F [F.one]) [] := by
              intro n; rfl
            apply polyEq_trans F (polyAdd_congr F (polyMul_one_right F d)
              (polyEq_trans F (weylAct_congr_poly F rest hd) (weylAct_zero_poly F rest)))
            exact polyAdd_zero_right F d
      have hhead := polyEq_trans F (polyEq_symm F hL) (polyEq_trans F h1 hR)
      intro i
      cases P <;> cases Q <;> exact hhead i
  | succ k ih =>
      have h0eq : PolyEq F (P.headD []) (Q.headD []) := by
        have h1 := h [F.one]
        have hL : PolyEq F (weylActPolyRaw F P [F.one]) (P.headD []) := by
          cases P with
          | nil => exact polyEq_refl F []
          | cons c rest =>
              have hd : PolyEq F (polyDerivRaw F [F.one]) [] := fun _ => rfl
              apply polyEq_trans F (polyAdd_congr F (polyMul_one_right F c)
                (polyEq_trans F (weylAct_congr_poly F rest hd) (weylAct_zero_poly F rest)))
              exact polyAdd_zero_right F c
        have hR : PolyEq F (weylActPolyRaw F Q [F.one]) (Q.headD []) := by
          cases Q with
          | nil => exact polyEq_refl F []
          | cons d rest =>
              have hd : PolyEq F (polyDerivRaw F [F.one]) [] := fun _ => rfl
              apply polyEq_trans F (polyAdd_congr F (polyMul_one_right F d)
                (polyEq_trans F (weylAct_congr_poly F rest hd) (weylAct_zero_poly F rest)))
              exact polyAdd_zero_right F d
        exact polyEq_trans F (polyEq_symm F hL) (polyEq_trans F h1 hR)
      have htail : ∀ g : List K,
          PolyEq F (weylActPolyRaw F P.tail g) (weylActPolyRaw F Q.tail g) := by
        intro g
        have hf := h (polyIntegRaw F g)
        have hP : PolyEq F (weylActPolyRaw F P (polyIntegRaw F g))
            (polyAddRaw F (polyMulRaw F (P.headD []) (polyIntegRaw F g))
              (weylActPolyRaw F P.tail g)) := by
          cases P with
          | nil => exact polyEq_refl F []
          | cons c rest =>
              exact polyAdd_congr F (polyEq_refl F _)
                (weylAct_congr_poly F rest (polyDeriv_integ F h0 g))
        have hQ : PolyEq F (weylActPolyRaw F Q (polyIntegRaw F g))
            (polyAddRaw F (polyMulRaw F (P.headD []) (polyIntegRaw F g))
              (weylActPolyRaw F Q.tail g)) := by
          cases Q with
          | nil =>
              apply polyEq_symm F
              apply polyEq_trans F (polyAdd_congr F
                (polyMul_congr_left F h0eq (polyIntegRaw F g)) (polyEq_refl F []))
              exact polyEq_refl F []
          | cons d rest =>
              apply polyAdd_congr F (polyMul_congr_left F (polyEq_symm F h0eq) (polyIntegRaw F g))
              exact weylAct_congr_poly F rest (polyDeriv_integ F h0 g)
        intro n
        have hn := polyEq_trans F (polyEq_symm F hP) (polyEq_trans F hf hQ) n
        rw [polyCoeff_add, polyCoeff_add] at hn
        exact f_add_left_cancel F hn
      intro i
      have hki := ih P.tail Q.tail htail i
      cases P <;> cases Q <;> exact hki

private theorem weylEq_refl {K : Type} (F : BaseField K) (P : List (List K)) : WeylEq F P P :=
  fun _ _ => rfl

private theorem weylEq_symm {K : Type} (F : BaseField K) {P Q : List (List K)}
    (h : WeylEq F P Q) : WeylEq F Q P :=
  fun j i => (h j i).symm

private theorem weylEq_trans {K : Type} (F : BaseField K) {P Q R : List (List K)}
    (h₁ : WeylEq F P Q) (h₂ : WeylEq F Q R) : WeylEq F P R :=
  fun j i => (h₁ j i).trans (h₂ j i)

private theorem weylCoeff_add {K : Type} (F : BaseField K) (P Q : List (List K)) (j i : Nat) :
    weylCoeff F (weylAddRaw F P Q) j i = F.add (weylCoeff F P j i) (weylCoeff F Q j i) := by
  induction P generalizing Q j with
  | nil => simp [weylAddRaw, weylCoeff, F.zero_add]
  | cons c ps ih =>
      cases Q with
      | nil => simp [weylAddRaw, weylCoeff, f_add_zero]
      | cons d qs =>
          cases j with
          | zero => exact polyCoeff_add F c d i
          | succ k => exact ih qs k

private def weylNegRaw {K : Type} (F : BaseField K) (P : List (List K)) : List (List K) :=
  P.map (polyNegRaw F)

private theorem weylCoeff_neg {K : Type} (F : BaseField K) (P : List (List K)) (j i : Nat) :
    weylCoeff F (weylNegRaw F P) j i = F.neg (weylCoeff F P j i) := by
  induction P generalizing j with
  | nil => simp [weylNegRaw, weylCoeff, f_neg_zero]
  | cons c ps ih =>
      cases j with
      | zero => exact polyCoeff_neg F c i
      | succ k => exact ih k

private def weylAddQ {K : Type} (F : BaseField K) : Weyl1 F → Weyl1 F → Weyl1 F :=
  quotLift2 (fun P Q => Quot.mk (WeylEq F) (weylAddRaw F P Q))
    (fun _ _ _ h => Quot.sound (fun j i => by rw [weylCoeff_add, weylCoeff_add, h j i]))
    (fun _ _ _ h => Quot.sound (fun j i => by rw [weylCoeff_add, weylCoeff_add, h j i]))

private def weylNegQ {K : Type} (F : BaseField K) : Weyl1 F → Weyl1 F :=
  Quot.lift (fun P => Quot.mk (WeylEq F) (weylNegRaw F P))
    (fun _ _ h => Quot.sound (fun j i => by rw [weylCoeff_neg, weylCoeff_neg, h j i]))

private def weylMulQ {K : Type} (F : BaseField K) (h0 : IsCharZero F) :
    Weyl1 F → Weyl1 F → Weyl1 F :=
  quotLift2 (fun P Q => Quot.mk (WeylEq F) (weylMulRaw F P Q))
    (fun P Q₁ Q₂ hQ => Quot.sound (weylAct_inj F h0 _ _ (fun f => by
      apply polyEq_trans F (weylAct_mul F P Q₁ f)
      apply polyEq_trans F (weylAct_congr_poly F P (weylAct_congr_weyl F hQ f))
      exact polyEq_symm F (weylAct_mul F P Q₂ f))))
    (fun P₁ P₂ Q hP => Quot.sound (weylAct_inj F h0 _ _ (fun f => by
      apply polyEq_trans F (weylAct_mul F P₁ Q f)
      apply polyEq_trans F (weylAct_congr_weyl F hP (weylActPolyRaw F Q f))
      exact polyEq_symm F (weylAct_mul F P₂ Q f))))

private def weyl1Ring {K : Type} (F : BaseField K) (h0 : IsCharZero F) : AssocRing (Weyl1 F) where
  zero := Quot.mk (WeylEq F) []
  one := Quot.mk (WeylEq F) [[F.one]]
  add := weylAddQ F
  neg := weylNegQ F
  mul := weylMulQ F h0
  add_assoc := fun a b c => by
    induction a using Quot.ind with | _ P =>
    induction b using Quot.ind with | _ Q =>
    induction c using Quot.ind with | _ S =>
    exact Quot.sound (fun j i => by simp only [weylCoeff_add, F.add_assoc])
  add_comm := fun a b => by
    induction a using Quot.ind with | _ P =>
    induction b using Quot.ind with | _ Q =>
    exact Quot.sound (fun j i => by simp only [weylCoeff_add, F.add_comm])
  zero_add := fun a => by
    induction a using Quot.ind with | _ P =>
    exact Quot.sound (weylEq_refl F P)
  neg_add_cancel := fun a => by
    induction a using Quot.ind with | _ P =>
    exact Quot.sound (fun j i => by rw [weylCoeff_add, weylCoeff_neg, F.neg_add_cancel, weylCoeff])
  mul_assoc := fun a b c => by
    induction a using Quot.ind with | _ P =>
    induction b using Quot.ind with | _ Q =>
    induction c using Quot.ind with | _ S =>
    exact Quot.sound (weylAct_inj F h0 _ _ (fun f => by
      apply polyEq_trans F (weylAct_mul F _ S f)
      apply polyEq_trans F (weylAct_mul F P Q (weylActPolyRaw F S f))
      apply polyEq_trans F (weylAct_congr_poly F P (polyEq_symm F (weylAct_mul F Q S f)))
      exact polyEq_symm F (weylAct_mul F P _ f)))
  one_mul := fun a => by
    induction a using Quot.ind with | _ P =>
    exact Quot.sound (weylAct_inj F h0 _ _ (fun f => by
      apply polyEq_trans F (weylAct_mul F [[F.one]] P f)
      apply polyEq_trans F (polyAdd_congr F (polyMul_one_left F _) (polyEq_refl F []))
      exact polyAdd_zero_right F _))
  mul_one := fun a => by
    induction a using Quot.ind with | _ P =>
    exact Quot.sound (weylAct_inj F h0 _ _ (fun f => by
      apply polyEq_trans F (weylAct_mul F P [[F.one]] f)
      apply weylAct_congr_poly F P
      apply polyEq_trans F (polyAdd_congr F (polyMul_one_left F f) (polyEq_refl F []))
      exact polyAdd_zero_right F f))
  mul_add := fun a b c => by
    induction a using Quot.ind with | _ P =>
    induction b using Quot.ind with | _ Q =>
    induction c using Quot.ind with | _ S =>
    exact Quot.sound (weylAct_inj F h0 _ _ (fun f => by
      apply polyEq_trans F (weylAct_mul F P _ f)
      apply polyEq_trans F (weylAct_congr_poly F P (weylAct_add_weyl F Q S f))
      apply polyEq_trans F (weylAct_add_poly F P _ _)
      apply polyEq_trans F (polyAdd_congr F (polyEq_symm F (weylAct_mul F P Q f))
        (polyEq_symm F (weylAct_mul F P S f)))
      exact polyEq_symm F (weylAct_add_weyl F _ _ f)))
  add_mul := fun a b c => by
    induction a using Quot.ind with | _ P =>
    induction b using Quot.ind with | _ Q =>
    induction c using Quot.ind with | _ S =>
    exact Quot.sound (weylAct_inj F h0 _ _ (fun f => by
      apply polyEq_trans F (weylAct_mul F _ S f)
      apply polyEq_trans F (weylAct_add_weyl F P Q (weylActPolyRaw F S f))
      apply polyEq_trans F (polyAdd_congr F (polyEq_symm F (weylAct_mul F P S f))
        (polyEq_symm F (weylAct_mul F Q S f)))
      exact polyEq_symm F (weylAct_add_weyl F _ _ f)))

/-- Spencer division `spencerDivRaw`: satisfies `P ≈ ∂ · (spencerDivRaw P) + [spencerAugRaw P]`. -/
private def spencerDivRaw {K : Type} (F : BaseField K) : List (List K) → List (List K)
  | [] => []
  | _ :: rest => spencerAugRaw F rest :: spencerDivRaw F rest

private theorem spencerAug_congr {K : Type} (F : BaseField K) {P Q : List (List K)}
    (h : WeylEq F P Q) : PolyEq F (spencerAugRaw F P) (spencerAugRaw F Q) := by
  induction P generalizing Q with
  | nil =>
      induction Q with
      | nil => exact polyEq_refl F []
      | cons d rest ihQ =>
          have hd : PolyEq F [] d := fun i => h 0 i
          have hrest : WeylEq F [] rest := fun j i => h (j + 1) i
          apply polyEq_symm F
          apply polyEq_trans F (polyAdd_congr F (polyEq_symm F hd)
            (polyNeg_congr F (polyDeriv_congr F (polyEq_symm F (ihQ hrest)))))
          intro n
          simp [spencerAugRaw, polyCoeff_add, polyCoeff_neg, polyDerivRaw, polyCoeff,
            f_neg_zero, F.zero_add]
  | cons c rest ih =>
      cases Q with
      | nil =>
          have hc : PolyEq F c [] := fun i => h 0 i
          have hrest : WeylEq F rest [] := fun j i => h (j + 1) i
          apply polyEq_trans F (polyAdd_congr F hc
            (polyNeg_congr F (polyDeriv_congr F (ih hrest))))
          intro n
          simp [spencerAugRaw, polyCoeff_add, polyCoeff_neg, polyDerivRaw, polyCoeff,
            f_neg_zero, F.zero_add]
      | cons d rest' =>
          have hcd : PolyEq F c d := fun i => h 0 i
          have hrest : WeylEq F rest rest' := fun j i => h (j + 1) i
          exact polyAdd_congr F hcd (polyNeg_congr F (polyDeriv_congr F (ih hrest)))

private theorem spencerAug_add {K : Type} (F : BaseField K) (P Q : List (List K)) :
    PolyEq F (spencerAugRaw F (weylAddRaw F P Q))
      (polyAddRaw F (spencerAugRaw F P) (spencerAugRaw F Q)) := by
  induction P generalizing Q with
  | nil => exact polyEq_refl F _
  | cons c ps ih =>
      cases Q with
      | nil => exact polyEq_symm F (polyAdd_zero_right F _)
      | cons d qs =>
          intro n
          simp only [weylAddRaw, spencerAugRaw, polyCoeff_add, polyCoeff_neg]
          rw [polyDeriv_congr F (ih qs) n, polyDeriv_add F _ _ n, polyCoeff_add, f_neg_add]
          rw [F.add_assoc, F.add_assoc]
          congr 1
          rw [← F.add_assoc, F.add_comm (polyCoeff F d n), F.add_assoc]

private theorem spencerAug_map_deriv {K : Type} (F : BaseField K) (P : List (List K)) :
    PolyEq F (spencerAugRaw F (P.map (polyDerivRaw F))) (polyDerivRaw F (spencerAugRaw F P)) := by
  induction P with
  | nil => exact polyEq_refl F []
  | cons c rest ih =>
      apply polyEq_trans F (polyAdd_congr F (polyEq_refl F _)
        (polyNeg_congr F (polyDeriv_congr F ih)))
      apply polyEq_symm F
      apply polyEq_trans F (polyDeriv_add F _ _)
      exact polyAdd_congr F (polyEq_refl F _) (polyDeriv_neg F _)

private theorem spencerAug_mulDLeft {K : Type} (F : BaseField K) (P : List (List K)) :
    PolyEq F (spencerAugRaw F (weylMulDLeftRaw F P)) [] := by
  apply polyEq_trans F (spencerAug_add F _ _)
  intro n
  rw [polyCoeff_add, spencerAug_map_deriv F P n, spencerAugRaw, polyCoeff_add,
    polyCoeff, F.zero_add, polyCoeff_neg, f_add_neg]

private theorem spencer_decomp {K : Type} (F : BaseField K) (P : List (List K)) :
    WeylEq F P (weylAddRaw F (weylMulDLeftRaw F (spencerDivRaw F P)) [spencerAugRaw F P]) := by
  induction P with
  | nil =>
      intro j i
      cases j <;> simp [spencerDivRaw, weylMulDLeftRaw, weylAddRaw, spencerAugRaw, weylCoeff,
        polyCoeff_add, polyCoeff, F.zero_add]
  | cons c rest ih =>
      intro j i
      cases j with
      | zero =>
          simp only [spencerDivRaw, weylMulDLeftRaw, List.map_cons, weylCoeff_add, spencerAugRaw,
            weylCoeff, polyCoeff_add, polyCoeff_neg, polyCoeff, f_add_zero]
          rw [F.add_comm (polyCoeff F (polyDerivRaw F (spencerAugRaw F rest)) i),
            F.add_assoc, F.neg_add_cancel, f_add_zero]
      | succ k =>
          have hk := ih k i
          simp only [spencerDivRaw, weylMulDLeftRaw, List.map_cons, weylCoeff_add, weylCoeff] at hk ⊢
          rw [hk]
          cases k with
          | zero =>
              simp only [weylCoeff, polyCoeff, f_add_zero]
          | succ m =>
              simp only [weylCoeff, f_add_zero]

private theorem weylMul_D_eq_mulDLeft {K : Type} (F : BaseField K) (Q : List (List K)) :
    WeylEq F (weylMulRaw F [[], [F.one]] Q) (weylMulDLeftRaw F Q) := by
  intro j i
  simp only [weylMulRaw, weylCoeff_add]
  have h1 : weylCoeff F (weylMulPolyRaw F [] Q) j i = F.zero := by
    induction Q generalizing j with
    | nil => rfl
    | cons d qs ih =>
        cases j with
        | zero => rfl
        | succ k => exact ih k
  have h2 : weylCoeff F (weylMulPolyRaw F [F.one] (weylMulDLeftRaw F Q)) j i =
      weylCoeff F (weylMulDLeftRaw F Q) j i := by
    clear h1
    induction (weylMulDLeftRaw F Q) generalizing j with
    | nil => rfl
    | cons d qs ih =>
        cases j with
        | zero => exact polyMul_one_left F d i
        | succ k => exact ih k
  rw [h1, F.zero_add, h2, weylCoeff, f_add_zero]

private theorem weylMul_poly_eq_mulPoly {K : Type} (F : BaseField K) (g : List K)
    (Q : List (List K)) :
    WeylEq F (weylMulRaw F [g] Q) (weylMulPolyRaw F g Q) := by
  intro j i
  simp only [weylMulRaw, weylCoeff_add, weylCoeff, f_add_zero]

private theorem spencerAug_mul {K : Type} (F : BaseField K) (h0 : IsCharZero F)
    (P Q : List (List K)) :
    PolyEq F (spencerAugRaw F (weylMulRaw F P Q)) (omega1ActRaw F (spencerAugRaw F P) Q) := by
  have hdec := spencer_decomp F P
  have hmul : WeylEq F (weylMulRaw F P Q)
      (weylAddRaw F (weylMulDLeftRaw F (weylMulRaw F (spencerDivRaw F P) Q))
        (weylMulPolyRaw F (spencerAugRaw F P) Q)) := by
    apply weylAct_inj F h0
    intro f
    apply polyEq_trans F (weylAct_mul F P Q f)
    apply polyEq_trans F (weylAct_congr_weyl F hdec (weylActPolyRaw F Q f))
    apply polyEq_trans F (weylAct_add_weyl F _ _ (weylActPolyRaw F Q f))
    apply polyEq_trans F (polyAdd_congr F
      (polyEq_trans F (weylAct_mulDLeft F _ _)
        (polyEq_trans F (polyDeriv_congr F (polyEq_symm F (weylAct_mul F _ _ f)))
          (polyEq_symm F (weylAct_mulDLeft F _ f))))
      (polyEq_trans F (polyEq_symm F (weylAct_mul F [spencerAugRaw F P] Q f))
        (weylAct_congr_weyl F (weylMul_poly_eq_mulPoly F (spencerAugRaw F P) Q) f)))
    exact polyEq_symm F (weylAct_add_weyl F _ _ f)
  apply polyEq_trans F (spencerAug_congr F hmul)
  apply polyEq_trans F (spencerAug_add F _ _)
  apply polyEq_trans F (polyAdd_congr F (spencerAug_mulDLeft F _) (polyEq_refl F _))
  exact polyAdd_zero_left F _

private theorem weylCoeff_eq_zero_of_len_le {K : Type} (F : BaseField K)
    (L : List (List K)) (j i : Nat) (h : L.length ≤ j) : weylCoeff F L j i = F.zero := by
  induction L generalizing j with
  | nil => rfl
  | cons _ ls ih =>
      cases j with
      | zero => simp at h
      | succ k => exact ih k (by simp at h; omega)

private theorem weylCoeff_take_of_lt {K : Type} (F : BaseField K)
    (Q : List (List K)) (m j i : Nat) (h : j < m) :
    weylCoeff F Q j i = weylCoeff F (Q.take m) j i := by
  induction Q generalizing m j with
  | nil => simp
  | cons c qs ih =>
      cases m with
      | zero => omega
      | succ m' =>
          cases j with
          | zero => rfl
          | succ k => exact ih m' k (by omega)

private theorem weylMulDLeft_zero_imp {K : Type} (F : BaseField K) (Q : List (List K))
    (h : WeylEq F (weylMulDLeftRaw F Q) []) : WeylEq F Q [] := by
  have hlen : ∀ (n : Nat) (Q : List (List K)), Q.length ≤ n →
      WeylEq F (weylMulDLeftRaw F Q) [] → WeylEq F Q [] := by
    intro n
    induction n with
    | zero =>
        intro Q hQ _
        cases Q with
        | nil => exact weylEq_refl F []
        | cons _ _ => simp at hQ
    | succ m ih =>
        intro Q hQ hD
        have htop : ∀ j i, m ≤ j → weylCoeff F Q j i = F.zero := by
          intro j i hmj
          have h1 := hD (j + 1) i
          simp only [weylMulDLeftRaw, weylCoeff_add, weylCoeff] at h1
          have hmap : weylCoeff F (Q.map (polyDerivRaw F)) (j + 1) i = F.zero :=
            weylCoeff_eq_zero_of_len_le F (Q.map (polyDerivRaw F)) (j + 1) i
              (by rw [List.length_map]; omega)
          rw [hmap, F.zero_add] at h1
          exact h1
        have htrunc : WeylEq F Q (Q.take m) := by
          intro j i
          if hlt : j < m then
            exact weylCoeff_take_of_lt F Q m j i hlt
          else
            have hmj : m ≤ j := by omega
            rw [htop j i hmj]
            have htl : (Q.take m).length ≤ j := by
              have : (Q.take m).length ≤ m := List.length_take_le m Q
              omega
            exact (weylCoeff_eq_zero_of_len_le F (Q.take m) j i htl).symm
        have hDtake : WeylEq F (weylMulDLeftRaw F (Q.take m)) [] := by
          intro j i
          have h1 := hD j i
          have h2 : weylCoeff F (weylMulDLeftRaw F Q) j i =
              weylCoeff F (weylMulDLeftRaw F (Q.take m)) j i := by
            simp only [weylMulDLeftRaw, weylCoeff_add]
            congr 1
            · clear h1 hD ih hQ htop
              have : ∀ (A B : List (List K)), WeylEq F A B →
                  ∀ j i, weylCoeff F (A.map (polyDerivRaw F)) j i =
                    weylCoeff F (B.map (polyDerivRaw F)) j i := by
                intro A B hAB j
                induction A generalizing B j with
                | nil =>
                    induction B generalizing j with
                    | nil => intro _; rfl
                    | cons b bs ihB =>
                        cases j with
                        | zero =>
                            intro i
                            have hb : PolyEq F [] b := fun r => hAB 0 r
                            exact polyDeriv_congr F hb i
                        | succ k => exact ihB (fun r => hAB (r + 1)) k
                | cons a as ihA =>
                    cases B with
                    | nil =>
                        cases j with
                        | zero =>
                            intro i
                            have ha : PolyEq F a [] := fun r => hAB 0 r
                            exact polyDeriv_congr F ha i
                        | succ k => exact ihA [] (fun r => hAB (r + 1)) k
                    | cons b bs =>
                        cases j with
                        | zero =>
                            intro i
                            exact polyDeriv_congr F (fun r => hAB 0 r) i
                        | succ k => exact ihA bs (fun r => hAB (r + 1)) k
              exact this Q (Q.take m) htrunc j i
            · cases j with
              | zero => rfl
              | succ k => exact htrunc k i
          rw [← h2]
          exact h1
        exact weylEq_trans F htrunc (ih (Q.take m) (List.length_take_le m Q) hDtake)
  exact hlen Q.length Q (Nat.le_refl _) h

private def polyAddQ {K : Type} (F : BaseField K) : Poly F → Poly F → Poly F :=
  quotLift2 (fun p q => Quot.mk (PolyEq F) (polyAddRaw F p q))
    (fun _ _ _ h => Quot.sound (polyAdd_congr F (polyEq_refl F _) h))
    (fun _ _ _ h => Quot.sound (polyAdd_congr F h (polyEq_refl F _)))

private def polyNegQ {K : Type} (F : BaseField K) : Poly F → Poly F :=
  Quot.lift (fun p => Quot.mk (PolyEq F) (polyNegRaw F p))
    (fun _ _ h => Quot.sound (polyNeg_congr F h))

private def omega1SmulQ {K : Type} (F : BaseField K) : Poly F → Weyl1 F → Poly F :=
  quotLift2 (fun g P => Quot.mk (PolyEq F) (omega1ActRaw F g P))
    (fun g P₁ P₂ hP => Quot.sound (spencerAug_congr F (by
      intro j i
      have : ∀ (A B : List (List K)), WeylEq F A B →
          ∀ j i, weylCoeff F (weylMulPolyRaw F g A) j i =
            weylCoeff F (weylMulPolyRaw F g B) j i := by
        intro A B hAB j
        induction A generalizing B j with
        | nil =>
            induction B generalizing j with
            | nil => intro _; rfl
            | cons b bs ihB =>
                cases j with
                | zero =>
                    intro i
                    have hb : PolyEq F [] b := fun r => hAB 0 r
                    exact polyEq_symm F (polyEq_trans F
                      (polyMul_congr_right F g (polyEq_symm F hb))
                      (polyMul_zero_right F g)) i
                | succ k => exact ihB (fun r => hAB (r + 1)) k
        | cons a as ihA =>
            cases B with
            | nil =>
                cases j with
                | zero =>
                    intro i
                    have ha : PolyEq F a [] := fun r => hAB 0 r
                    exact polyEq_trans F
                      (polyMul_congr_right F g ha)
                      (polyMul_zero_right F g) i
                | succ k => exact ihA [] (fun r => hAB (r + 1)) k
            | cons b bs =>
                cases j with
                | zero => intro i; exact polyMul_congr_right F g (fun r => hAB 0 r) i
                | succ k => exact ihA bs (fun r => hAB (r + 1)) k
      exact this P₁ P₂ hP j i)))
    (fun g₁ g₂ P hg => Quot.sound (spencerAug_congr F (by
      intro j i
      induction P generalizing j with
      | nil => rfl
      | cons c ps ih =>
          cases j with
          | zero => exact polyMul_congr_left F hg c i
          | succ k => exact ih k)))

private def omega1RightMod {K : Type} (F : BaseField K) (h0 : IsCharZero F) :
    RightMod (weyl1Ring F h0) (Poly F) where
  zero := Quot.mk (PolyEq F) []
  add := polyAddQ F
  neg := polyNegQ F
  smul := omega1SmulQ F
  add_assoc := fun x y z => by
    induction x using Quot.ind with | _ p =>
    induction y using Quot.ind with | _ q =>
    induction z using Quot.ind with | _ r =>
    exact Quot.sound (polyAdd_assoc F p q r)
  add_comm := fun x y => by
    induction x using Quot.ind with | _ p =>
    induction y using Quot.ind with | _ q =>
    exact Quot.sound (polyAdd_comm F p q)
  zero_add := fun x => by
    induction x using Quot.ind with | _ p =>
    exact Quot.sound (polyEq_refl F p)
  neg_add_cancel := fun x => by
    induction x using Quot.ind with | _ p =>
    exact Quot.sound (polyAdd_neg_left F p)
  smul_add := fun x y d => by
    induction x using Quot.ind with | _ g₁ =>
    induction y using Quot.ind with | _ g₂ =>
    induction d using Quot.ind with | _ P =>
    apply Quot.sound
    have hW : WeylEq F (weylMulPolyRaw F (polyAddRaw F g₁ g₂) P)
        (weylAddRaw F (weylMulPolyRaw F g₁ P) (weylMulPolyRaw F g₂ P)) := by
      intro j i
      induction P generalizing j with
      | nil => rfl
      | cons c ps ih =>
          cases j with
          | zero => exact polyMul_add_left F g₁ g₂ c i
          | succ k => exact ih k
    exact polyEq_trans F (spencerAug_congr F hW) (spencerAug_add F _ _)
  add_smul := fun x d₁ d₂ => by
    induction x using Quot.ind with | _ g =>
    induction d₁ using Quot.ind with | _ P =>
    induction d₂ using Quot.ind with | _ Q =>
    apply Quot.sound
    have hW : WeylEq F (weylMulPolyRaw F g (weylAddRaw F P Q))
        (weylAddRaw F (weylMulPolyRaw F g P) (weylMulPolyRaw F g Q)) := by
      intro j i
      induction P generalizing Q j with
      | nil => rfl
      | cons c ps ih =>
          cases Q with
          | nil =>
              simp only [weylAddRaw, weylMulPolyRaw, List.map_nil, weylCoeff_add, weylCoeff,
                f_add_zero]
          | cons d qs =>
              cases j with
              | zero => exact polyMul_add_right F g c d i
              | succ k => exact ih qs k
    exact polyEq_trans F (spencerAug_congr F hW) (spencerAug_add F _ _)
  mul_smul := fun x d₁ d₂ => by
    induction x using Quot.ind with | _ g =>
    induction d₁ using Quot.ind with | _ P =>
    induction d₂ using Quot.ind with | _ Q =>
    apply Quot.sound
    have h1 : WeylEq F (weylMulPolyRaw F g (weylMulRaw F P Q))
        (weylMulRaw F (weylMulPolyRaw F g P) Q) := by
      apply weylAct_inj F h0
      intro f
      apply polyEq_trans F (weylAct_mulPoly F g _ f)
      apply polyEq_trans F (polyMul_congr_right F g (weylAct_mul F P Q f))
      apply polyEq_trans F (polyEq_symm F (weylAct_mulPoly F g P (weylActPolyRaw F Q f)))
      exact polyEq_symm F (weylAct_mul F _ Q f)
    exact polyEq_trans F (spencerAug_congr F h1) (spencerAug_mul F h0 _ Q)
  one_smul := fun x => by
    induction x using Quot.ind with | _ g =>
    apply Quot.sound
    simp only [omega1ActRaw, weylMulPolyRaw, List.map_cons, List.map_nil, spencerAugRaw]
    apply polyEq_trans F (polyAdd_congr F (polyMul_one_right F g) (polyEq_refl F []))
    exact polyAdd_zero_right F g

private def spencerAugQ {K : Type} (F : BaseField K) : Weyl1 F → Poly F :=
  Quot.lift (fun P => Quot.mk (PolyEq F) (spencerAugRaw F P))
    (fun _ _ h => Quot.sound (spencerAug_congr F h))

private def spencerRepQ {K : Type} (F : BaseField K) : Poly F → Weyl1 F :=
  Quot.lift (fun g => Quot.mk (WeylEq F) [g])
    (fun _ _ h => Quot.sound (fun j i => by cases j with | zero => exact h i | succ _ => rfl))

private def spencerRes {K : Type} (F : BaseField K) (h0 : IsCharZero F) :
    TwoTermFreeRes (omega1RightMod F h0) where
  gen := Quot.mk (WeylEq F) [[], [F.one]]
  aug := spencerAugQ F
  rep := spencerRepQ F
  aug_rep := fun ω => by
    induction ω using Quot.ind with | _ g =>
    apply Quot.sound
    simp only [spencerAugRaw, polyDerivRaw, polyNegRaw, List.map_nil]
    exact polyAdd_zero_right F g
  aug_add := fun d₁ d₂ => by
    induction d₁ using Quot.ind with | _ P =>
    induction d₂ using Quot.ind with | _ Q =>
    exact Quot.sound (spencerAug_add F P Q)
  aug_smul := fun d₁ d₂ => by
    induction d₁ using Quot.ind with | _ P =>
    induction d₂ using Quot.ind with | _ Q =>
    exact Quot.sound (spencerAug_mul F h0 P Q)
  exact_zero := fun d => by
    induction d using Quot.ind with | _ P =>
    constructor
    · intro h
      have h0p : PolyEq F (spencerAugRaw F P) [] := polyEq_of_quot_eq F h
      refine ⟨Quot.mk (WeylEq F) (spencerDivRaw F P), Quot.sound ?_⟩
      apply weylEq_trans F (spencer_decomp F P)
      apply weylEq_trans F _ (weylEq_symm F (weylMul_D_eq_mulDLeft F (spencerDivRaw F P)))
      intro j i
      rw [weylCoeff_add]
      cases j with
      | zero => simp only [weylCoeff, h0p i, polyCoeff, f_add_zero]
      | succ k => simp only [weylCoeff, f_add_zero]
    · rintro ⟨q, hq⟩
      induction q using Quot.ind with | _ Q =>
      have hW : WeylEq F P (weylMulDLeftRaw F Q) := by
        let coeffQ : Weyl1 F → Nat → Nat → K :=
          Quot.lift (weylCoeff F) (fun _ _ hab => funext (fun j => funext (fun i => hab j i)))
        have hEq : WeylEq F P (weylMulRaw F [[], [F.one]] Q) :=
          fun j i => congrArg (fun x => coeffQ x j i) hq
        exact weylEq_trans F hEq (weylMul_D_eq_mulDLeft F Q)
      exact Quot.sound (polyEq_trans F (spencerAug_congr F hW) (spencerAug_mulDLeft F Q))
  left_mul_inj := fun q₁ q₂ h => by
    induction q₁ using Quot.ind with | _ Q₁ =>
    induction q₂ using Quot.ind with | _ Q₂ =>
    have hQ := h
    let coeffQ : Weyl1 F → Nat → Nat → K :=
      Quot.lift (weylCoeff F) (fun _ _ hab => funext (fun j => funext (fun i => hab j i)))
    have hEq : WeylEq F (weylMulRaw F [[], [F.one]] Q₁) (weylMulRaw F [[], [F.one]] Q₂) :=
      fun j i => congrArg (fun x => coeffQ x j i) hQ
    have hD12 : WeylEq F (weylMulDLeftRaw F Q₁) (weylMulDLeftRaw F Q₂) :=
      weylEq_trans F (weylEq_symm F (weylMul_D_eq_mulDLeft F Q₁))
        (weylEq_trans F hEq (weylMul_D_eq_mulDLeft F Q₂))
    have hDiff : WeylEq F (weylMulDLeftRaw F (weylAddRaw F Q₁ (weylNegRaw F Q₂))) [] := by
      intro j i
      have hsub : weylCoeff F (weylMulDLeftRaw F (weylAddRaw F Q₁ (weylNegRaw F Q₂))) j i =
          F.add (weylCoeff F (weylMulDLeftRaw F Q₁) j i)
            (F.neg (weylCoeff F (weylMulDLeftRaw F Q₂) j i)) := by
        simp only [weylMulDLeftRaw, weylCoeff_add]
        have hmap : weylCoeff F ((weylAddRaw F Q₁ (weylNegRaw F Q₂)).map (polyDerivRaw F)) j i =
            F.add (weylCoeff F (Q₁.map (polyDerivRaw F)) j i)
              (F.neg (weylCoeff F (Q₂.map (polyDerivRaw F)) j i)) := by
          have : ∀ (A B : List (List K)) (j : Nat),
              weylCoeff F ((weylAddRaw F A (weylNegRaw F B)).map (polyDerivRaw F)) j i =
              F.add (weylCoeff F (A.map (polyDerivRaw F)) j i)
                (F.neg (weylCoeff F (B.map (polyDerivRaw F)) j i)) := by
            intro A
            induction A with
            | nil =>
                intro B j
                induction B generalizing j with
                | nil => simp [weylAddRaw, weylNegRaw, weylCoeff, f_neg_zero, F.zero_add]
                | cons b bs ihB =>
                    cases j with
                    | zero =>
                        simp [weylAddRaw, weylNegRaw, weylCoeff, polyDeriv_neg F b i,
                          polyCoeff_neg, F.zero_add]
                    | succ k =>
                        simpa [weylAddRaw, weylNegRaw, weylCoeff, F.zero_add] using ihB k
            | cons a as ihA =>
                intro B j
                cases B with
                | nil =>
                    cases j with
                    | zero => simp [weylAddRaw, weylNegRaw, weylCoeff, f_neg_zero, f_add_zero]
                    | succ k => simp [weylAddRaw, weylNegRaw, weylCoeff, f_neg_zero, f_add_zero]
                | cons b bs =>
                    cases j with
                    | zero =>
                        simp [weylAddRaw, weylNegRaw, weylCoeff, polyDeriv_add F a _ i,
                          polyCoeff_add, polyDeriv_neg F b i, polyCoeff_neg]
                    | succ k => exact ihA bs k
          exact this Q₁ Q₂ j
        rw [hmap]
        cases j with
        | zero => simp [weylCoeff, polyCoeff, f_add_zero]
        | succ k =>
            simp only [weylCoeff, weylCoeff_add, weylCoeff_neg, f_neg_add]
            rw [F.add_assoc, F.add_assoc]
            congr 1
            rw [← F.add_assoc, F.add_comm (F.neg (weylCoeff F (Q₂.map (polyDerivRaw F)) (k + 1) i)),
              F.add_assoc]
      rw [hsub, hD12 j i, f_add_neg, weylCoeff]
    have hZ := weylMulDLeft_zero_imp F _ hDiff
    exact Quot.sound (fun j i => by
      have hz := hZ j i
      rw [weylCoeff_add, weylCoeff_neg, weylCoeff] at hz
      have h1 := congrArg (fun x => F.add x (weylCoeff F Q₂ j i)) hz
      rw [F.add_assoc, F.neg_add_cancel, f_add_zero, F.zero_add] at h1
      exact h1)

/-! ### Left `D_1`-module `B_{{0}|A^1} = K[∂]` -/

private theorem deltaActPoly_congr_poly {K : Type} (F : BaseField K) (c : List K)
    {h₁ h₂ : List K} (hh : PolyEq F h₁ h₂) :
    PolyEq F (deltaActPolyRaw F c h₁) (deltaActPolyRaw F c h₂) := by
  induction c generalizing h₁ h₂ with
  | nil => exact polyEq_refl F []
  | cons a cs ih =>
      exact polyAdd_congr F (polySmul_congr F a hh)
        (ih (polyNeg_congr F (polyDeriv_congr F hh)))

private theorem deltaActPoly_zero_right {K : Type} (F : BaseField K) (c : List K) :
    PolyEq F (deltaActPolyRaw F c []) [] := by
  induction c with
  | nil => exact polyEq_refl F []
  | cons a cs ih =>
      intro n
      rw [deltaActPolyRaw, polyCoeff_add, polyCoeff_smul, polyCoeff, f_mul_zero, F.zero_add]
      exact ih n

private theorem deltaActPoly_congr_left {K : Type} (F : BaseField K) {c₁ c₂ : List K}
    (hc : PolyEq F c₁ c₂) (h : List K) :
    PolyEq F (deltaActPolyRaw F c₁ h) (deltaActPolyRaw F c₂ h) := by
  induction c₁ generalizing c₂ h with
  | nil =>
      induction c₂ generalizing h with
      | nil => exact polyEq_refl F []
      | cons b bs ih₂ =>
          have hb : b = F.zero := (hc 0).symm
          have hbs : PolyEq F [] bs := fun k => hc (k + 1)
          intro n
          rw [deltaActPolyRaw, deltaActPolyRaw, polyCoeff_add, polyCoeff_smul, hb, f_zero_mul,
            F.zero_add]
          exact ih₂ hbs _ n
  | cons a as ih =>
      cases c₂ with
      | nil =>
          have ha : a = F.zero := hc 0
          have has : PolyEq F as [] := fun k => hc (k + 1)
          intro n
          rw [deltaActPolyRaw, deltaActPolyRaw, polyCoeff_add, polyCoeff_smul, ha, f_zero_mul,
            F.zero_add]
          exact ih has _ n
      | cons b bs =>
          have hab : a = b := hc 0
          have habs : PolyEq F as bs := fun k => hc (k + 1)
          rw [deltaActPolyRaw, deltaActPolyRaw, hab]
          exact polyAdd_congr F (polyEq_refl F _) (ih habs _)

private theorem deltaActPoly_add_left {K : Type} (F : BaseField K) (c₁ c₂ h : List K) :
    PolyEq F (deltaActPolyRaw F (polyAddRaw F c₁ c₂) h)
      (polyAddRaw F (deltaActPolyRaw F c₁ h) (deltaActPolyRaw F c₂ h)) := by
  induction c₁ generalizing c₂ h with
  | nil => exact polyEq_refl F _
  | cons a as ih =>
      cases c₂ with
      | nil => exact polyEq_symm F (polyAdd_zero_right F _)
      | cons b bs =>
          intro n
          simp only [polyAddRaw, deltaActPolyRaw, polyCoeff_add, polyCoeff_smul, f_add_mul]
          rw [ih bs _ n, polyCoeff_add]
          rw [F.add_assoc, F.add_assoc]
          congr 1
          rw [← F.add_assoc, F.add_comm (F.mul b (polyCoeff F h n)), F.add_assoc]

private theorem deltaActPoly_add_right {K : Type} (F : BaseField K) (c h₁ h₂ : List K) :
    PolyEq F (deltaActPolyRaw F c (polyAddRaw F h₁ h₂))
      (polyAddRaw F (deltaActPolyRaw F c h₁) (deltaActPolyRaw F c h₂)) := by
  induction c generalizing h₁ h₂ with
  | nil => exact polyEq_refl F []
  | cons a as ih =>
      intro n
      simp only [deltaActPolyRaw, polyCoeff_add, polyCoeff_smul, F.mul_add]
      have hd : PolyEq F (polyNegRaw F (polyDerivRaw F (polyAddRaw F h₁ h₂)))
          (polyAddRaw F (polyNegRaw F (polyDerivRaw F h₁)) (polyNegRaw F (polyDerivRaw F h₂))) := by
        intro k
        rw [polyCoeff_neg, polyDeriv_add F h₁ h₂ k, polyCoeff_add, polyCoeff_add,
          polyCoeff_neg, polyCoeff_neg, f_neg_add]
      rw [deltaActPoly_congr_poly F as hd n, ih _ _ n, polyCoeff_add]
      rw [F.add_assoc, F.add_assoc]
      congr 1
      rw [← F.add_assoc, F.add_comm (F.mul a (polyCoeff F h₂ n)), F.add_assoc]

private theorem deltaActPoly_smul_left {K : Type} (F : BaseField K) (a : K) (c h : List K) :
    PolyEq F (deltaActPolyRaw F (polySmulRaw F a c) h) (polySmulRaw F a (deltaActPolyRaw F c h)) := by
  induction c generalizing h with
  | nil => exact polyEq_refl F []
  | cons b bs ih =>
      intro n
      change polyCoeff F (deltaActPolyRaw F (F.mul a b :: polySmulRaw F a bs) h) n =
        polyCoeff F (polySmulRaw F a (deltaActPolyRaw F (b :: bs) h)) n
      rw [deltaActPolyRaw, polyCoeff_smul, deltaActPolyRaw, polyCoeff_add, polyCoeff_add,
        polyCoeff_smul, polyCoeff_smul, F.mul_add, F.mul_assoc]
      congr 1
      simpa [polyCoeff_smul] using ih (polyNegRaw F (polyDerivRaw F h)) n

private theorem deltaActPoly_smul_right {K : Type} (F : BaseField K) (a : K) (c h : List K) :
    PolyEq F (deltaActPolyRaw F c (polySmulRaw F a h)) (polySmulRaw F a (deltaActPolyRaw F c h)) := by
  induction c generalizing h with
  | nil => exact polyEq_refl F []
  | cons b bs ih =>
      intro n
      simp only [deltaActPolyRaw, polyCoeff_add, polyCoeff_smul, F.mul_add]
      have hd : PolyEq F (polyNegRaw F (polyDerivRaw F (polySmulRaw F a h)))
          (polySmulRaw F a (polyNegRaw F (polyDerivRaw F h))) := by
        intro k
        rw [polyCoeff_neg, polyDeriv_smul F a h k, polyCoeff_smul, polyCoeff_smul,
          polyCoeff_neg, f_mul_neg]
      rw [deltaActPoly_congr_poly F bs hd n, ih _ n, polyCoeff_smul,
        ← F.mul_assoc, F.mul_comm b a, F.mul_assoc]

private theorem deltaActPoly_neg_deriv {K : Type} (F : BaseField K) (c h : List K) :
    PolyEq F (deltaActPolyRaw F c (polyNegRaw F (polyDerivRaw F h)))
      (polyNegRaw F (polyDerivRaw F (deltaActPolyRaw F c h))) := by
  induction c generalizing h with
  | nil => exact polyEq_refl F []
  | cons a cs ih =>
      intro n
      rw [deltaActPolyRaw, deltaActPolyRaw, polyCoeff_add, polyCoeff_smul, polyCoeff_neg,
        ih (polyNegRaw F (polyDerivRaw F h)) n, polyCoeff_neg, polyCoeff_neg,
        polyDeriv_add F _ _ n, polyCoeff_add, f_neg_add, polyDeriv_smul F a h n,
        polyCoeff_smul, f_mul_neg]

private theorem deltaActPoly_mul {K : Type} (F : BaseField K) (c₁ c₂ h : List K) :
    PolyEq F (deltaActPolyRaw F (polyMulRaw F c₁ c₂) h)
      (deltaActPolyRaw F c₁ (deltaActPolyRaw F c₂ h)) := by
  induction c₁ generalizing h with
  | nil => exact polyEq_refl F []
  | cons a as ih =>
      apply polyEq_trans F (deltaActPoly_add_left F _ _ h)
      apply polyAdd_congr F (deltaActPoly_smul_left F a c₂ h)
      have hcons : PolyEq F (deltaActPolyRaw F (F.zero :: polyMulRaw F as c₂) h)
          (deltaActPolyRaw F (polyMulRaw F as c₂) (polyNegRaw F (polyDerivRaw F h))) := by
        intro n
        rw [deltaActPolyRaw, polyCoeff_add, polyCoeff_smul, f_zero_mul, F.zero_add]
      apply polyEq_trans F hcons
      apply polyEq_trans F (ih (polyNegRaw F (polyDerivRaw F h)))
      exact deltaActPoly_congr_poly F as (deltaActPoly_neg_deriv F c₂ h)

/-- Weyl relation on `K[∂]`: `∂ · (c(y) · h) = c'(y) · h + c(y) · (∂ · h)`. -/
private theorem deltaActPoly_comm_D {K : Type} (F : BaseField K) (c h : List K) :
    PolyEq F (F.zero :: deltaActPolyRaw F c h)
      (polyAddRaw F (deltaActPolyRaw F (polyDerivRaw F c) h)
        (deltaActPolyRaw F c (F.zero :: h))) := by
  induction c generalizing h with
  | nil =>
      intro n
      cases n <;> simp [deltaActPolyRaw, polyDerivRaw, polyCoeff_add, polyCoeff, F.zero_add]
  | cons a cs ih =>
      have hcomm1 : PolyEq F (polyNegRaw F (polyDerivRaw F (F.zero :: h)))
          (polyAddRaw F (polyNegRaw F h) (F.zero :: polyNegRaw F (polyDerivRaw F h))) := by
        intro n
        rw [polyCoeff_neg, polyDeriv_cons_zero F h n, polyCoeff_add, f_neg_add, polyCoeff_add,
          polyCoeff_neg]
        congr 1
        cases n with
        | zero => simp [polyCoeff, f_neg_zero]
        | succ k => simp [polyCoeff, polyCoeff_neg]
      have hderiv_cons : PolyEq F (polyDerivRaw F (a :: cs))
          (polyAddRaw F cs (F.zero :: polyDerivRaw F cs)) := by
        intro n
        rw [polyCoeff_deriv, polyCoeff, polyCoeff_add]
        cases n with
        | zero => simp [natCast, F.zero_add, F.one_mul, polyCoeff, f_add_zero]
        | succ k =>
            simp only [polyCoeff, polyCoeff_deriv, natCast]
            rw [f_add_mul, F.one_mul, F.add_comm]
      have hR1 : PolyEq F (deltaActPolyRaw F (polyDerivRaw F (a :: cs)) h)
          (polyAddRaw F (deltaActPolyRaw F cs h)
            (deltaActPolyRaw F (polyDerivRaw F cs) (polyNegRaw F (polyDerivRaw F h)))) := by
        apply polyEq_trans F (deltaActPoly_congr_left F hderiv_cons h)
        apply polyEq_trans F (deltaActPoly_add_left F _ _ h)
        apply polyAdd_congr F (polyEq_refl F _)
        intro n
        rw [deltaActPolyRaw, polyCoeff_add, polyCoeff_smul, f_zero_mul, F.zero_add]
      have hR2 : PolyEq F (deltaActPolyRaw F (a :: cs) (F.zero :: h))
          (polyAddRaw F (polySmulRaw F a (F.zero :: h))
            (polyAddRaw F (polyNegRaw F (deltaActPolyRaw F cs h))
              (deltaActPolyRaw F cs (F.zero :: polyNegRaw F (polyDerivRaw F h))))) := by
        apply polyAdd_congr F (polyEq_refl F _)
        apply polyEq_trans F (deltaActPoly_congr_poly F cs hcomm1)
        apply polyEq_trans F (deltaActPoly_add_right F cs _ _)
        apply polyAdd_congr F _ (polyEq_refl F _)
        have hneg : PolyEq F (polyNegRaw F h) (polySmulRaw F (F.neg F.one) h) := by
          intro n
          rw [polyCoeff_neg, polyCoeff_smul, f_neg_mul, F.one_mul]
        apply polyEq_trans F (deltaActPoly_congr_poly F cs hneg)
        apply polyEq_trans F (deltaActPoly_smul_right F (F.neg F.one) cs h)
        intro n
        rw [polyCoeff_smul, polyCoeff_neg, f_neg_mul, F.one_mul]
      have hsum : PolyEq F
          (polyAddRaw F (deltaActPolyRaw F (polyDerivRaw F (a :: cs)) h)
            (deltaActPolyRaw F (a :: cs) (F.zero :: h)))
          (polyAddRaw F (polySmulRaw F a (F.zero :: h))
            (F.zero :: deltaActPolyRaw F cs (polyNegRaw F (polyDerivRaw F h)))) := by
        intro n
        rw [polyCoeff_add, hR1 n, hR2 n, polyCoeff_add, polyCoeff_add, polyCoeff_add,
          polyCoeff_add, ih (polyNegRaw F (polyDerivRaw F h)) n, polyCoeff_add, polyCoeff_neg]
        -- Cancel `deltaActPolyRaw cs h` and `-deltaActPolyRaw cs h`
        let x := polyCoeff F (deltaActPolyRaw F cs h) n
        let y := polyCoeff F (deltaActPolyRaw F (polyDerivRaw F cs) (polyNegRaw F (polyDerivRaw F h))) n
        let z := polyCoeff F (polySmulRaw F a (F.zero :: h)) n
        let w := polyCoeff F (deltaActPolyRaw F cs (F.zero :: polyNegRaw F (polyDerivRaw F h))) n
        calc F.add (F.add x y) (F.add z (F.add (F.neg x) w))
            = F.add z (F.add (F.add x y) (F.add (F.neg x) w)) := by
                rw [← F.add_assoc, F.add_comm (F.add x y) z, F.add_assoc]
          _ = F.add z (F.add (F.add x (F.neg x)) (F.add y w)) := by
                congr 1
                rw [F.add_assoc, F.add_assoc]
                congr 1
                rw [← F.add_assoc, F.add_comm y (F.neg x), F.add_assoc]
          _ = F.add z (F.add y w) := by rw [f_add_neg, F.zero_add]
      apply polyEq_symm F
      apply polyEq_trans F hsum
      intro n
      cases n with
      | zero => simp [polyCoeff_add, polyCoeff_smul, polyCoeff, f_mul_zero, F.zero_add]
      | succ k => simp [deltaActPolyRaw, polyCoeff_add, polyCoeff_smul, polyCoeff]

private theorem deltaAct_congr_poly {K : Type} (F : BaseField K) (P : List (List K))
    {h₁ h₂ : List K} (hh : PolyEq F h₁ h₂) :
    PolyEq F (deltaActRaw F P h₁) (deltaActRaw F P h₂) := by
  induction P generalizing h₁ h₂ with
  | nil => exact polyEq_refl F []
  | cons c rest ih =>
      apply polyAdd_congr F (deltaActPoly_congr_poly F c hh)
      apply ih
      intro n
      cases n with
      | zero => rfl
      | succ k => exact hh k

private theorem deltaAct_congr_weyl {K : Type} (F : BaseField K) {P Q : List (List K)}
    (hPQ : WeylEq F P Q) (h : List K) :
    PolyEq F (deltaActRaw F P h) (deltaActRaw F Q h) := by
  induction P generalizing Q h with
  | nil =>
      induction Q generalizing h with
      | nil => exact polyEq_refl F []
      | cons d rest ihQ =>
          have hd : PolyEq F [] d := fun i => hPQ 0 i
          have hrest : WeylEq F [] rest := fun j i => hPQ (j + 1) i
          apply polyEq_symm F
          apply polyEq_trans F (polyAdd_congr F
            (deltaActPoly_congr_left F (polyEq_symm F hd) h)
            (polyEq_symm F (ihQ hrest (F.zero :: h))))
          exact polyEq_refl F []
  | cons c rest ih =>
      cases Q with
      | nil =>
          have hc : PolyEq F c [] := fun i => hPQ 0 i
          have hrest : WeylEq F rest [] := fun j i => hPQ (j + 1) i
          apply polyEq_trans F (polyAdd_congr F
            (deltaActPoly_congr_left F hc h)
            (ih hrest (F.zero :: h)))
          exact polyEq_refl F []
      | cons d rest' =>
          have hcd : PolyEq F c d := fun i => hPQ 0 i
          have hrest : WeylEq F rest rest' := fun j i => hPQ (j + 1) i
          exact polyAdd_congr F (deltaActPoly_congr_left F hcd h) (ih hrest (F.zero :: h))

private theorem deltaAct_add_weyl {K : Type} (F : BaseField K) (P Q : List (List K)) (h : List K) :
    PolyEq F (deltaActRaw F (weylAddRaw F P Q) h)
      (polyAddRaw F (deltaActRaw F P h) (deltaActRaw F Q h)) := by
  induction P generalizing Q h with
  | nil => exact polyEq_refl F _
  | cons c ps ih =>
      cases Q with
      | nil => exact polyEq_symm F (polyAdd_zero_right F _)
      | cons d qs =>
          intro n
          simp only [weylAddRaw, deltaActRaw, polyCoeff_add]
          rw [deltaActPoly_add_left F c d h n, ih qs (F.zero :: h) n, polyCoeff_add, polyCoeff_add]
          rw [F.add_assoc, F.add_assoc]
          congr 1
          rw [← F.add_assoc, F.add_comm (polyCoeff F (deltaActPolyRaw F d h) n), F.add_assoc]

private theorem deltaAct_add_poly {K : Type} (F : BaseField K) (P : List (List K))
    (h₁ h₂ : List K) :
    PolyEq F (deltaActRaw F P (polyAddRaw F h₁ h₂))
      (polyAddRaw F (deltaActRaw F P h₁) (deltaActRaw F P h₂)) := by
  induction P generalizing h₁ h₂ with
  | nil => exact polyEq_refl F []
  | cons c rest ih =>
      intro n
      simp only [deltaActRaw, polyCoeff_add]
      rw [deltaActPoly_add_right F c h₁ h₂ n, polyCoeff_add]
      have h0add : PolyEq F (F.zero :: polyAddRaw F h₁ h₂)
          (polyAddRaw F (F.zero :: h₁) (F.zero :: h₂)) := by
        intro k
        cases k with
        | zero => simp [polyCoeff_add, polyCoeff, F.zero_add]
        | succ m => simp [polyCoeff_add, polyCoeff]
      rw [deltaAct_congr_poly F rest h0add n, ih (F.zero :: h₁) (F.zero :: h₂) n, polyCoeff_add]
      rw [F.add_assoc, F.add_assoc]
      congr 1
      rw [← F.add_assoc, F.add_comm (polyCoeff F (deltaActPolyRaw F c h₂) n), F.add_assoc]

private theorem deltaAct_mulPoly {K : Type} (F : BaseField K) (c : List K) (Q : List (List K))
    (h : List K) :
    PolyEq F (deltaActRaw F (weylMulPolyRaw F c Q) h)
      (deltaActPolyRaw F c (deltaActRaw F Q h)) := by
  induction Q generalizing h with
  | nil => exact polyEq_symm F (deltaActPoly_zero_right F c)
  | cons d qs ih =>
      apply polyEq_trans F (polyAdd_congr F (deltaActPoly_mul F c d h) (ih (F.zero :: h)))
      exact polyEq_symm F (deltaActPoly_add_right F c _ _)

private theorem deltaAct_mulDLeft {K : Type} (F : BaseField K) (Q : List (List K)) (h : List K) :
    PolyEq F (deltaActRaw F (weylMulDLeftRaw F Q) h) (F.zero :: deltaActRaw F Q h) := by
  induction Q generalizing h with
  | nil =>
      intro n
      cases n <;> simp [weylMulDLeftRaw, weylAddRaw, deltaActRaw, deltaActPolyRaw,
        polyCoeff_add, polyCoeff, F.zero_add]
  | cons d qs ih =>
      apply polyEq_trans F (deltaAct_add_weyl F _ _ h)
      have h1 : PolyEq F (deltaActRaw F ((d :: qs).map (polyDerivRaw F)) h)
          (polyAddRaw F (deltaActPolyRaw F (polyDerivRaw F d) h)
            (deltaActRaw F (qs.map (polyDerivRaw F)) (F.zero :: h))) := polyEq_refl F _
      have h2 : PolyEq F (deltaActRaw F ([] :: d :: qs) h)
          (polyAddRaw F (deltaActPolyRaw F d (F.zero :: h))
            (deltaActRaw F ([] :: qs) (F.zero :: h))) := by
        intro n
        simp [deltaActRaw, deltaActPolyRaw, polyCoeff_add, polyCoeff, F.zero_add]
      apply polyEq_trans F (polyAdd_congr F h1 h2)
      have h3 : PolyEq F
          (polyAddRaw F
            (polyAddRaw F (deltaActPolyRaw F (polyDerivRaw F d) h)
              (deltaActRaw F (qs.map (polyDerivRaw F)) (F.zero :: h)))
            (polyAddRaw F (deltaActPolyRaw F d (F.zero :: h))
              (deltaActRaw F ([] :: qs) (F.zero :: h))))
          (polyAddRaw F
            (polyAddRaw F (deltaActPolyRaw F (polyDerivRaw F d) h)
              (deltaActPolyRaw F d (F.zero :: h)))
            (polyAddRaw F
              (deltaActRaw F (qs.map (polyDerivRaw F)) (F.zero :: h))
              (deltaActRaw F ([] :: qs) (F.zero :: h)))) := by
        intro n
        simp only [polyCoeff_add]
        rw [F.add_assoc, F.add_assoc]
        congr 1
        rw [← F.add_assoc,
          F.add_comm (polyCoeff F (deltaActRaw F (qs.map (polyDerivRaw F)) (F.zero :: h)) n),
          F.add_assoc]
      apply polyEq_trans F h3
      apply polyEq_trans F (polyAdd_congr F
        (polyEq_symm F (deltaActPoly_comm_D F d h))
        (polyEq_trans F (polyEq_symm F (deltaAct_add_weyl F _ _ (F.zero :: h)))
          (ih (F.zero :: h))))
      intro n
      cases n with
      | zero => simp [polyCoeff_add, polyCoeff, F.zero_add]
      | succ k => simp [deltaActRaw, polyCoeff_add, polyCoeff]

private theorem deltaAct_mul {K : Type} (F : BaseField K) (P Q : List (List K)) (h : List K) :
    PolyEq F (deltaActRaw F (weylMulRaw F P Q) h)
      (deltaActRaw F P (deltaActRaw F Q h)) := by
  induction P generalizing Q h with
  | nil => exact polyEq_refl F []
  | cons c rest ih =>
      apply polyEq_trans F (deltaAct_add_weyl F _ _ h)
      apply polyAdd_congr F (deltaAct_mulPoly F c Q h)
      apply polyEq_trans F (ih (weylMulDLeftRaw F Q) h)
      exact deltaAct_congr_poly F rest (deltaAct_mulDLeft F Q h)

private def deltaSmulQ {K : Type} (F : BaseField K) : Weyl1 F → Poly F → Poly F :=
  quotLift2 (fun P h => Quot.mk (PolyEq F) (deltaActRaw F P h))
    (fun P _ _ hh => Quot.sound (deltaAct_congr_poly F P hh))
    (fun _ _ h hP => Quot.sound (deltaAct_congr_weyl F hP h))

private def deltaLeftMod {K : Type} (F : BaseField K) (h0 : IsCharZero F) :
    LeftMod (weyl1Ring F h0) (Poly F) where
  zero := Quot.mk (PolyEq F) []
  add := polyAddQ F
  neg := polyNegQ F
  smul := deltaSmulQ F
  add_assoc := fun x y z => by
    induction x using Quot.ind with | _ p =>
    induction y using Quot.ind with | _ q =>
    induction z using Quot.ind with | _ r =>
    exact Quot.sound (polyAdd_assoc F p q r)
  add_comm := fun x y => by
    induction x using Quot.ind with | _ p =>
    induction y using Quot.ind with | _ q =>
    exact Quot.sound (polyAdd_comm F p q)
  zero_add := fun x => by
    induction x using Quot.ind with | _ p =>
    exact Quot.sound (polyEq_refl F p)
  neg_add_cancel := fun x => by
    induction x using Quot.ind with | _ p =>
    exact Quot.sound (polyAdd_neg_left F p)
  smul_add := fun d x y => by
    induction d using Quot.ind with | _ P =>
    induction x using Quot.ind with | _ h₁ =>
    induction y using Quot.ind with | _ h₂ =>
    exact Quot.sound (deltaAct_add_poly F P h₁ h₂)
  add_smul := fun d₁ d₂ x => by
    induction d₁ using Quot.ind with | _ P =>
    induction d₂ using Quot.ind with | _ Q =>
    induction x using Quot.ind with | _ h =>
    exact Quot.sound (deltaAct_add_weyl F P Q h)
  mul_smul := fun d₁ d₂ x => by
    induction d₁ using Quot.ind with | _ P =>
    induction d₂ using Quot.ind with | _ Q =>
    induction x using Quot.ind with | _ h =>
    exact Quot.sound (deltaAct_mul F P Q h)
  one_smul := fun x => by
    induction x using Quot.ind with | _ h =>
    apply Quot.sound
    intro n
    simp [deltaActRaw, deltaActPolyRaw, polyCoeff_add, polyCoeff_smul, polyCoeff,
      F.one_mul, f_add_zero]

private def unitLeftMod {D : Type} (R : AssocRing D) : LeftMod R PUnit where
  zero := PUnit.unit
  add := fun _ _ => PUnit.unit
  neg := fun _ => PUnit.unit
  smul := fun _ _ => PUnit.unit
  add_assoc := fun _ _ _ => rfl
  add_comm := fun _ _ => rfl
  zero_add := fun _ => rfl
  neg_add_cancel := fun _ => rfl
  smul_add := fun _ _ _ => rfl
  add_smul := fun _ _ _ => rfl
  mul_smul := fun _ _ _ => rfl
  one_smul := fun _ => rfl

private def deltaComplex {K : Type} (F : BaseField K) (h0 : IsCharZero F) :
    NonNegLeftComplex (weyl1Ring F h0) where
  obj := fun n => match n with | 0 => Poly F | _ + 1 => PUnit
  mod := fun n => match n with | 0 => deltaLeftMod F h0 | _ + 1 => unitLeftMod (weyl1Ring F h0)
  diff := fun n => match n with
    | 0 => { toFun := fun _ => PUnit.unit, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
    | _ + 1 => { toFun := fun _ => PUnit.unit, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
  d_sq := fun _ _ => rfl

private theorem deltaAct_D_eval0 {K : Type} (F : BaseField K) (w : List K) :
    polyCoeff F (deltaActRaw F [[], [F.one]] w) 0 = F.zero := by
  simp [deltaActRaw, deltaActPolyRaw, polyCoeff_add, polyCoeff_smul, polyCoeff,
    F.zero_add, f_mul_zero]

private def eval0Delta {K : Type} (F : BaseField K) (h0 : IsCharZero F) :
    TotH0 (spencerRes F h0) (deltaComplex F h0) → K :=
  Quot.lift (fun x => polyCoeffQ F x.val.1 0) (by
    intro x y hrel
    rcases hrel with ⟨w, hw1, _⟩
    have hw0 : polyCoeffQ F (((deltaComplex F h0).mod 0).smul (spencerRes F h0).gen w) 0 = F.zero := by
      induction w using Quot.ind with | _ l =>
      exact deltaAct_D_eval0 F l
    rw [hw1]
    change polyCoeffQ F (polyAddQ F y.val.1 (((deltaComplex F h0).mod 0).smul (spencerRes F h0).gen w)) 0 =
      polyCoeffQ F y.val.1 0
    generalize (((deltaComplex F h0).mod 0).smul (spencerRes F h0).gen w) = z at hw0 ⊢
    rcases y with ⟨⟨y0, y1⟩, hy⟩
    induction y0 using Quot.ind with | _ l₁ =>
    induction z using Quot.ind with | _ l₂ =>
    change polyCoeff F (polyAddRaw F l₁ l₂) 0 = polyCoeff F l₁ 0
    rw [polyCoeff_add]
    have h2 : polyCoeff F l₂ 0 = F.zero := hw0
    rw [h2, f_add_zero])

private theorem eval0Delta_inj {K : Type} (F : BaseField K) (h0 : IsCharZero F)
    (u v : TotH0 (spencerRes F h0) (deltaComplex F h0))
    (h : eval0Delta F h0 u = eval0Delta F h0 v) : u = v := by
  induction u using Quot.ind with | _ x =>
  induction v using Quot.ind with | _ y =>
  rcases x with ⟨⟨x0, x1⟩, hx⟩
  rcases y with ⟨⟨y0, y1⟩, hy⟩
  cases x1; cases y1
  induction x0 using Quot.ind with | _ px =>
  induction y0 using Quot.ind with | _ py =>
  have hpxy : polyCoeff F px 0 = polyCoeff F py 0 := h
  -- Show px = py + ∂ · w where w = (px - py).tail
  let diff := polyAddRaw F px (polyNegRaw F py)
  have hdiff0 : polyCoeff F diff 0 = F.zero := by
    change polyCoeff F (polyAddRaw F px (polyNegRaw F py)) 0 = F.zero
    rw [polyCoeff_add, polyCoeff_neg]
    have hp : polyCoeff F px 0 = polyCoeff F py 0 := hpxy
    rw [hp, f_add_neg]
  apply Quot.sound
  refine ⟨Quot.mk (PolyEq F) diff.tail, ?_, rfl⟩
  apply Quot.sound
  intro n
  rw [polyCoeff_add]
  have hact : polyCoeff F (deltaActRaw F [[], [F.one]] diff.tail) n =
      polyCoeff F (F.zero :: diff.tail) n := by
    simp [deltaActRaw, deltaActPolyRaw, polyCoeff_add, polyCoeff_smul, polyCoeff, F.one_mul,
      F.zero_add, f_add_zero]
  rw [hact]
  cases n with
  | zero =>
      rw [polyCoeff, f_add_zero]
      exact hpxy
  | succ k =>
      rw [polyCoeff, polyCoeff_tail]
      change polyCoeff F px (k + 1) =
        F.add (polyCoeff F py (k + 1)) (polyCoeff F (polyAddRaw F px (polyNegRaw F py)) (k + 1))
      rw [polyCoeff_add, polyCoeff_neg, F.add_comm (polyCoeff F px (k + 1)),
        ← F.add_assoc, f_add_neg, F.zero_add]

private theorem eval0Delta_surj {K : Type} (F : BaseField K) (h0 : IsCharZero F) (c : K) :
    ∃ u : TotH0 (spencerRes F h0) (deltaComplex F h0), eval0Delta F h0 u = c := by
  exact ⟨totH0Mk (spencerRes F h0) (deltaComplex F h0)
    ⟨(Quot.mk (PolyEq F) [c], PUnit.unit), ⟨rfl, rfl⟩⟩, rfl⟩

private theorem deltaActPoly_one_eval0 {K : Type} (F : BaseField K) (g : List K) :
    polyCoeff F (deltaActPolyRaw F g [F.one]) 0 = polyCoeff F g 0 := by
  cases g with
  | nil => rfl
  | cons a gs =>
      have hd : PolyEq F (polyNegRaw F (polyDerivRaw F [F.one])) [] := fun _ => rfl
      rw [deltaActPolyRaw, polyCoeff_add, polyCoeff_smul, polyCoeff, f_mul_one,
        deltaActPoly_congr_poly F gs hd 0, deltaActPoly_zero_right F gs 0, polyCoeff, f_add_zero]
      rfl

private theorem deltaAct_spencerRep_one_eval0 {K : Type} (F : BaseField K) (g : List K) :
    polyCoeff F (deltaActRaw F [g] [F.one]) 0 = polyCoeff F g 0 := by
  rw [deltaActRaw, polyCoeff_add, deltaActPoly_one_eval0, deltaActRaw, polyCoeff, f_add_zero]

private theorem vector_space_positive {K : Type} (F : BaseField K) (h0 : IsCharZero F) :
    ∃ (R : AssocRing (Weyl1 F))
      (RΩ : RightMod R (Poly F))
      (res : TwoTermFreeRes RΩ)
      (C : NonNegLeftComplex R)
      (s : C.obj 0)
      (iso : TotH0 res C → K)
      (Φ : Poly F → TotH0 res C),
      (∀ P Q : List (List K),
        R.mul (Quot.mk (WeylEq F) P) (Quot.mk (WeylEq F) Q) =
        Quot.mk (WeylEq F) (weylMulRaw F P Q)) ∧
      (res.gen = Quot.mk (WeylEq F) [[], [F.one]]) ∧
      (∀ P : List (List K),
        res.aug (Quot.mk (WeylEq F) P) = Quot.mk (PolyEq F) (spencerAugRaw F P)) ∧
      (∀ (g : List K) (P : List (List K)),
        RΩ.smul (Quot.mk (PolyEq F) g) (Quot.mk (WeylEq F) P) =
        Quot.mk (PolyEq F) (omega1ActRaw F g P)) ∧
      (∃ e : C.obj 0 → Poly F,
        (∀ x y, e x = e y → x = y) ∧
        (∀ h, ∃ x, e x = h) ∧
        (e s = Quot.mk (PolyEq F) [F.one]) ∧
        (∀ (P : List (List K)) (x : C.obj 0) (h : List K),
          e x = Quot.mk (PolyEq F) h →
          e ((C.mod 0).smul (Quot.mk (WeylEq F) P) x) =
          Quot.mk (PolyEq F) (deltaActRaw F P h))) ∧
      (∀ u v, iso u = iso v → u = v) ∧
      (∀ c, ∃ u, iso u = c) ∧
      (∀ d : Weyl1 F, ∃ h : IsTot0Cocycle res C ((C.mod 0).smul d s, (C.mod 1).zero),
        Φ (res.aug d) = totH0Mk res C ⟨((C.mod 0).smul d s, (C.mod 1).zero), h⟩) ∧
      (∀ g : List K, iso (Φ (Quot.mk (PolyEq F) g)) = polyCoeff F g 0) ∧
      (IsZeroCocycle C s) ∧
      (iso (Φ (Quot.mk (PolyEq F) [F.one])) ≠ F.zero) := by
  let R := weyl1Ring F h0
  let RΩ := omega1RightMod F h0
  let res := spencerRes F h0
  let C := deltaComplex F h0
  let s : C.obj 0 := Quot.mk (PolyEq F) [F.one]
  have hs : IsZeroCocycle C s := rfl
  obtain ⟨Φ, hΦ_aug, _⟩ := derived_arrow_from_cocycle (Weyl1 F) R (Poly F) RΩ res C s hs
  refine ⟨R, RΩ, res, C, s, eval0Delta F h0, Φ,
    (fun _ _ => rfl), rfl, (fun _ => rfl), (fun _ _ => rfl), ?_,
    eval0Delta_inj F h0, eval0Delta_surj F h0, hΦ_aug, ?_, hs, ?_⟩
  · refine ⟨id, (fun _ _ h => h), (fun h => ⟨h, rfl⟩), rfl, ?_⟩
    intro P x h hx
    change x = Quot.mk (PolyEq F) h at hx
    subst hx
    rfl
  · intro g
    have hrep : res.aug (Quot.mk (WeylEq F) [g]) = Quot.mk (PolyEq F) g :=
      res.aug_rep (Quot.mk (PolyEq F) g)
    obtain ⟨hc, hΦg⟩ := hΦ_aug (Quot.mk (WeylEq F) [g])
    rw [hrep] at hΦg
    rw [hΦg]
    exact deltaAct_spencerRep_one_eval0 F g
  · have h1 : eval0Delta F h0 (Φ (Quot.mk (PolyEq F) [F.one])) = F.one := by
      have hrep : res.aug (Quot.mk (WeylEq F) [[F.one]]) = Quot.mk (PolyEq F) [F.one] :=
        res.aug_rep (Quot.mk (PolyEq F) [F.one])
      obtain ⟨hc, hΦ1⟩ := hΦ_aug (Quot.mk (WeylEq F) [[F.one]])
      rw [hrep] at hΦ1
      rw [hΦ1]
      exact deltaAct_spencerRep_one_eval0 F [F.one]
    rw [h1]
    exact F.one_ne_zero

/-! ## Section 5: Part 3b — Negative Canonicity (`GL_1(K)`-Equivariance Obstruction) -/

private def monomList {K : Type} (F : BaseField K) : Nat → List K
  | 0 => [F.one]
  | k + 1 => F.zero :: monomList F k

private theorem polyCoeff_monomList {K : Type} (F : BaseField K) (k n : Nat) :
    polyCoeff F (monomList F k) n = if n = k then F.one else F.zero := by
  induction k generalizing n with
  | zero =>
      cases n with
      | zero => rfl
      | succ m => rfl
  | succ m ih =>
      cases n with
      | zero => rfl
      | succ r =>
          simpa [monomList, polyCoeff] using ih r

private theorem polyCoeff_gl1PullbackAux {K : Type} (F : BaseField K) (lam : K)
    (k : Nat) (p : List K) (n : Nat) :
    polyCoeff F (gl1PullbackAux F lam k p) n = F.mul (polyCoeff F p n) (powK F lam (k + n)) := by
  induction p generalizing k n with
  | nil => simp [gl1PullbackAux, polyCoeff, f_zero_mul]
  | cons a ps ih =>
      cases n with
      | zero => simp [gl1PullbackAux, polyCoeff]
      | succ m =>
          rw [gl1PullbackAux, polyCoeff, ih (k + 1) m, polyCoeff]
          congr 2
          omega

private theorem gl1Pullback_monom {K : Type} (F : BaseField K) (lam : K) (k : Nat) :
    PolyEq F (gl1PullbackRaw F lam (monomList F k))
      (polySmulRaw F (powK F lam (k + 1)) (monomList F k)) := by
  intro n
  rw [gl1PullbackRaw, polyCoeff_gl1PullbackAux, polyCoeff_smul, polyCoeff_monomList]
  split
  · rename_i hnk
    subst hnk
    rw [F.one_mul, f_mul_one]
    congr 1
    omega
  · rw [f_zero_mul, f_mul_zero]

private theorem natCast_two_pow {K : Type} (F : BaseField K) (m : Nat) :
    natCast F (2 ^ m) = powK F (natCast F 2) m := by
  induction m with
  | zero =>
      simp [powK, natCast, F.zero_add]
  | succ k ih =>
      rw [Nat.pow_succ, Nat.mul_comm, f_natCast_mul, ih, powK]

private theorem gl1_monom_eq_zero {K : Type} (F : BaseField K) (h0 : IsCharZero F)
    (θ : Poly F → K) (hlin : IsKLinearPoly F θ) (heq : IsGL1Equivariant F θ) (k : Nat) :
    θ (Quot.mk (PolyEq F) (monomList F k)) = F.zero := by
  have htwo : natCast F 2 ≠ F.zero := h0 1
  have hpull : θ (Quot.mk (PolyEq F) (gl1PullbackRaw F (natCast F 2) (monomList F k))) =
      θ (Quot.mk (PolyEq F) (monomList F k)) := heq (natCast F 2) htwo (monomList F k)
  rw [Quot.sound (gl1Pullback_monom F (natCast F 2) k), hlin.2] at hpull
  -- `(2^(k+1) - 1) * θ(y^k) = 0`
  have hpow_ge : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by decide)
  have hpow_ge2 : 2 ≤ 2 ^ (k + 1) := by
    have : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (Nat.zero_le k))
    simpa using this
  let m := 2 ^ (k + 1) - 1
  have hm_pos : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  obtain ⟨r, hr⟩ := hm_pos
  have hsplit : 2 ^ (k + 1) = m + 1 := by omega
  have hcast : powK F (natCast F 2) (k + 1) = F.add (natCast F m) F.one := by
    rw [← natCast_two_pow, hsplit, natCast]
  rw [hcast, f_add_mul, F.one_mul] at hpull
  have hzero : F.mul (natCast F m) (θ (Quot.mk (PolyEq F) (monomList F k))) = F.zero := by
    have h1 : F.add (θ (Quot.mk (PolyEq F) (monomList F k)))
        (F.mul (natCast F m) (θ (Quot.mk (PolyEq F) (monomList F k)))) =
      F.add (θ (Quot.mk (PolyEq F) (monomList F k))) F.zero := by
      rw [F.add_comm, hpull, f_add_zero]
    exact f_add_left_cancel F h1
  have hm_ne : natCast F m ≠ F.zero := by rw [hr]; exact h0 r
  exact f_mul_eq_zero_left F hm_ne hzero

private def shiftZeros {K : Type} (F : BaseField K) : Nat → List K → List K
  | 0, p => p
  | k + 1, p => F.zero :: shiftZeros F k p

private theorem polyCoeff_shiftZeros {K : Type} (F : BaseField K) (k : Nat) (p : List K) (n : Nat) :
    polyCoeff F (shiftZeros F k p) n =
      if n < k then F.zero else polyCoeff F p (n - k) := by
  induction k generalizing n with
  | zero => simp [shiftZeros]
  | succ m ih =>
      cases n with
      | zero => simp [shiftZeros, polyCoeff]
      | succ r =>
          rw [shiftZeros, polyCoeff, ih r]
          if h : r < m then
            have h1 : r + 1 < m + 1 := by omega
            simp [h, h1]
          else
            have h1 : ¬ (r + 1 < m + 1) := by omega
            have h2 : r + 1 - (m + 1) = r - m := by omega
            simp [h, h1, h2]

private theorem shiftZeros_cons {K : Type} (F : BaseField K) (k : Nat) (a : K) (ps : List K) :
    PolyEq F (shiftZeros F k (a :: ps))
      (polyAddRaw F (polySmulRaw F a (monomList F k)) (shiftZeros F (k + 1) ps)) := by
  intro n
  rw [polyCoeff_shiftZeros, polyCoeff_add, polyCoeff_smul, polyCoeff_monomList, polyCoeff_shiftZeros]
  if hlt : n < k then
    have hne : n ≠ k := by omega
    have hlt1 : n < k + 1 := by omega
    simp [hlt, hne, hlt1, f_mul_zero, F.zero_add]
  else if heq : n = k then
    subst heq
    have hlt1 : n < n + 1 := Nat.lt_succ_self n
    have hsub : n - n = 0 := Nat.sub_self n
    simp [hlt, hlt1, hsub, polyCoeff, f_mul_one, f_add_zero]
  else
    have hgt : ¬ (n < k + 1) := by omega
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    simp [hlt, heq, hgt, hsub, polyCoeff, f_mul_zero, F.zero_add]

private theorem gl1_equivariant_eq_zero {K : Type} (F : BaseField K) (h0 : IsCharZero F)
    (θ : Poly F → K) (hlin : IsKLinearPoly F θ) (heq : IsGL1Equivariant F θ) :
    ∀ ω : Poly F, θ ω = F.zero := by
  have hnil : θ (Quot.mk (PolyEq F) []) = F.zero := by
    have h := hlin.2 F.zero []
    have hsm : polySmulRaw F F.zero [] = [] := rfl
    rw [hsm, f_zero_mul] at h
    exact h
  have hshift : ∀ (p : List K) (k : Nat), θ (Quot.mk (PolyEq F) (shiftZeros F k p)) = F.zero := by
    intro p
    induction p with
    | nil =>
        intro k
        have heq0 : PolyEq F (shiftZeros F k []) [] := by
          intro n
          rw [polyCoeff_shiftZeros]
          split <;> rfl
        rw [Quot.sound heq0]
        exact hnil
    | cons a ps ih =>
        intro k
        rw [Quot.sound (shiftZeros_cons F k a ps), hlin.1, hlin.2,
          gl1_monom_eq_zero F h0 θ hlin heq k, ih (k + 1), f_mul_zero, F.zero_add]
  intro ω
  induction ω using Quot.ind with | _ p =>
  exact hshift p 0

/-! ## Section 6: Concrete Characteristic-Zero Field Witness (`Rat`) & Final Assembly -/

private theorem rat_neg_add_cancel (a : Rat) : -a + a = 0 := by
  rw [Rat.add_comm, ← Rat.sub_eq_add_neg, Rat.sub_self]

private def ratBaseField : BaseField Rat where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  inv := (·⁻¹)
  add_assoc := Rat.add_assoc
  add_comm := Rat.add_comm
  zero_add := Rat.zero_add
  neg_add_cancel := rat_neg_add_cancel
  mul_assoc := Rat.mul_assoc
  mul_comm := Rat.mul_comm
  one_mul := Rat.one_mul
  mul_add := Rat.mul_add
  one_ne_zero := by decide
  mul_inv_cancel := Rat.mul_inv_cancel

private theorem natCast_rat (n : Nat) : natCast ratBaseField n = (n : Rat) := by
  induction n with
  | zero => rfl
  | succ k ih =>
      change natCast ratBaseField k + 1 = ((k + 1 : Nat) : Rat)
      rw [ih]
      simp [Rat.natCast_add]

private theorem natCast_rat_num (n : Nat) : (natCast ratBaseField n).num = (n : Int) := by
  rw [natCast_rat]
  rfl

private theorem rat_isCharZero : IsCharZero ratBaseField := by
  intro n h
  have hnum : (natCast ratBaseField (n + 1)).num = (0 : Rat).num := congrArg Rat.num h
  rw [natCast_rat_num] at hnum
  change ((n + 1 : Nat) : Int) = 0 at hnum
  omega

theorem OMA.solution : type_of% @OMA.S_mo_298650.main := by
  refine ⟨derived_arrow_from_cocycle, cech_p1_obstruction, ?_, ?_⟩
  · intro K F h0
    exact ⟨vector_space_positive F h0, gl1_equivariant_eq_zero F h0⟩
  · exact ⟨Rat, ratBaseField, rat_isCharZero⟩
