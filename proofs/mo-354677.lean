import OMAStatements.S_mo_354677

open OMA.S_mo_354677

/-! ### Parts 1–3: Vanishing of `η`-Action and Negative Answer for the Sphere Spectrum -/

private lemma gradedAb_cancel_left (G : GradedAbGroup) {n : Int} (a b c : G.carrier n)
    (h : G.add a b = G.add a c) : b = c := by
  have h1 := congrArg (G.add (G.neg a)) h
  rw [← G.add_assoc, ← G.add_assoc, G.add_left_neg, G.zero_add, G.zero_add] at h1
  exact h1

private lemma zero_smul {R : GradedRing} (M : GradedModule R) (m n : Int) (x : M.carrier n) :
    M.smul (R.zero m) x = M.zero (m + n) := by
  have h : M.add (M.smul (R.zero m) x) (M.smul (R.zero m) x) =
      M.add (M.smul (R.zero m) x) (M.zero (m + n)) := by
    rw [← M.add_smul, R.zero_add, M.add_zero]
  exact gradedAb_cancel_left M.toGradedAbGroup (M.smul (R.zero m) x) _ _ h

private lemma eta_smul_restrict_zero (F : StableHomotopyFramework)
    (H : GradedModule F.hzRing) (n : Int) (x : H.carrier n) :
    (restrictModule F.unitMap H).smul F.eta x = H.zero (1 + n) := by
  change H.smul (F.unitMap.toFun 1 F.eta) x = H.zero (1 + n)
  have h1 : F.unitMap.toFun 1 F.eta = F.hzRing.zero 1 :=
    F.hz_concentrated 1 (by decide) (F.unitMap.toFun 1 F.eta)
  rw [h1]
  exact zero_smul H 1 n x

private lemma eta_smul_eq_zero_of_equiv (F : StableHomotopyFramework)
    (M : GradedModule F.sphereRing)
    (hEquiv : StablyEquivToAbelianGroupSpectrum F M)
    (n : Int) (x : M.carrier n) :
    M.smul F.eta x = M.zero (1 + n) := by
  rcases hEquiv with ⟨H, ⟨e⟩⟩
  have h1 : e.toFun (1 + n) (M.smul F.eta x) = H.zero (1 + n) := by
    rw [e.map_smul]
    exact eta_smul_restrict_zero F H n (e.toFun n x)
  have h2 : e.toFun (1 + n) (M.smul F.eta x) = e.toFun (1 + n) (M.zero (1 + n)) :=
    h1.trans (e.map_zero (1 + n)).symm
  have h3 := congrArg (e.invFun (1 + n)) h2
  rw [e.left_inv, e.left_inv] at h3
  exact h3

private lemma sphere_not_equiv_abelian (F : StableHomotopyFramework) :
    ¬ StablyEquivToAbelianGroupSpectrum F (sphereModule F) := by
  intro hEquiv
  have h0 := eta_smul_eq_zero_of_equiv F (sphereModule F) hEquiv 0 F.sphereRing.one
  have hmul : (sphereModule F).smul F.eta F.sphereRing.one = F.eta :=
    F.sphereRing.mul_one F.eta
  have hEq : F.eta = F.sphereRing.zero 1 := hmul.symm.trans h0
  exact F.eta_ne_zero hEq

/-! ### Part 4: Every Postnikov Slice `Σ^d H(A)` is an Abelian Group Spectrum -/

private lemma sliceCarrier_eq_pos (A : Type) {d n : Int} (h : n = d) :
    sliceCarrier A d n = A := by
  unfold sliceCarrier
  rw [if_pos h]

private lemma sliceCarrier_eq_neg (A : Type) {d n : Int} (hne : n ≠ d) :
    sliceCarrier A d n = Unit := by
  unfold sliceCarrier
  rw [if_neg hne]

private lemma sliceCarrier_subsingleton {A : Type} {d n : Int} (hne : n ≠ d)
    (x y : sliceCarrier A d n) : x = y := by
  have heq : sliceCarrier A d n = Unit := sliceCarrier_eq_neg A hne
  have hx : cast heq x = () := rfl
  have hy : cast heq y = () := rfl
  have hxy : cast heq x = cast heq y := hx.trans hy.symm
  exact (cast_cast heq heq.symm x).symm.trans
    ((congrArg (cast heq.symm) hxy).trans (cast_cast heq heq.symm y))

private def toSlice {A : Type} {d n : Int} (h : n = d) (a : A) : sliceCarrier A d n :=
  cast (sliceCarrier_eq_pos A h).symm a

private def ofSlice {A : Type} {d n : Int} (h : n = d) (x : sliceCarrier A d n) : A :=
  cast (sliceCarrier_eq_pos A h) x

private lemma ofSlice_toSlice {A : Type} {d n : Int} (h : n = d) (a : A) :
    ofSlice h (toSlice h a) = a :=
  cast_cast _ _ a

private lemma toSlice_ofSlice {A : Type} {d n : Int} (h : n = d) (x : sliceCarrier A d n) :
    toSlice h (ofSlice h x) = x :=
  cast_cast _ _ x

private lemma toSlice_eq_of_eq {A : Type} {d n₁ n₂ : Int}
    (heq : n₁ = n₂) (h₁ : n₁ = d) (h₂ : n₂ = d) (a : A) :
    heq ▸ toSlice h₁ a = toSlice h₂ a := by
  subst heq
  rfl

private def sliceZero (A : AbGroup) (d n : Int) : sliceCarrier A.carrier d n :=
  if h : n = d then toSlice h A.zero
  else cast (sliceCarrier_eq_neg A.carrier h).symm ()

private def sliceAdd (A : AbGroup) (d : Int) {n : Int}
    (x y : sliceCarrier A.carrier d n) : sliceCarrier A.carrier d n :=
  if h : n = d then toSlice h (A.add (ofSlice h x) (ofSlice h y))
  else sliceZero A d n

private def sliceNeg (A : AbGroup) (d : Int) {n : Int}
    (x : sliceCarrier A.carrier d n) : sliceCarrier A.carrier d n :=
  if h : n = d then toSlice h (A.neg (ofSlice h x))
  else sliceZero A d n

private abbrev sliceAbGroup (A : AbGroup) (d : Int) : GradedAbGroup where
  carrier := sliceCarrier A.carrier d
  zero := sliceZero A d
  add := sliceAdd A d
  neg := sliceNeg A d
  add_assoc := fun {n} a b c => by
    by_cases h : n = d
    · unfold sliceAdd
      rw [dif_pos h, dif_pos h, dif_pos h, dif_pos h, ofSlice_toSlice, ofSlice_toSlice, A.add_assoc]
    · exact sliceCarrier_subsingleton h _ _
  zero_add := fun {n} a => by
    by_cases h : n = d
    · unfold sliceAdd sliceZero
      rw [dif_pos h, dif_pos h, ofSlice_toSlice, A.zero_add, toSlice_ofSlice]
    · exact sliceCarrier_subsingleton h _ _
  add_zero := fun {n} a => by
    by_cases h : n = d
    · unfold sliceAdd sliceZero
      rw [dif_pos h, dif_pos h, ofSlice_toSlice, A.add_zero, toSlice_ofSlice]
    · exact sliceCarrier_subsingleton h _ _
  add_left_neg := fun {n} a => by
    by_cases h : n = d
    · unfold sliceAdd sliceNeg sliceZero
      rw [dif_pos h, dif_pos h, dif_pos h, ofSlice_toSlice, A.add_left_neg]
    · exact sliceCarrier_subsingleton h _ _
  add_comm := fun {n} a b => by
    by_cases h : n = d
    · unfold sliceAdd
      rw [dif_pos h, dif_pos h, A.add_comm]
    · exact sliceCarrier_subsingleton h _ _

private def sliceSmul (F : StableHomotopyFramework) (A : AbGroup) (d : Int)
    (act0 : F.hzRing.carrier 0 → A.carrier → A.carrier)
    {m n : Int} (r : F.hzRing.carrier m) (x : sliceCarrier A.carrier d n) :
    sliceCarrier A.carrier d (m + n) :=
  if hm : m = 0 then
    if hn : n = d then
      toSlice (by omega : m + n = d) (act0 (hm ▸ r) (ofSlice hn x))
    else sliceZero A d (m + n)
  else sliceZero A d (m + n)

private lemma abGroup_cancel_left (A : AbGroup) (a b c : A.carrier)
    (h : A.add a b = A.add a c) : b = c := by
  have h1 := congrArg (A.add (A.neg a)) h
  rw [← A.add_assoc, ← A.add_assoc, A.add_left_neg, A.zero_add, A.zero_add] at h1
  exact h1

private lemma act0_zero_left (F : StableHomotopyFramework) (A : AbGroup)
    (act0 : F.hzRing.carrier 0 → A.carrier → A.carrier)
    (haddL : ∀ (r s : F.hzRing.carrier 0) (a : A.carrier),
      act0 (F.hzRing.add r s) a = A.add (act0 r a) (act0 s a))
    (a : A.carrier) : act0 (F.hzRing.zero 0) a = A.zero := by
  have h := haddL (F.hzRing.zero 0) (F.hzRing.zero 0) a
  rw [F.hzRing.zero_add] at h
  have h' : A.add (act0 (F.hzRing.zero 0) a) (act0 (F.hzRing.zero 0) a) =
      A.add (act0 (F.hzRing.zero 0) a) A.zero := by
    rw [← h, A.add_zero]
  exact abGroup_cancel_left A _ _ _ h'

private lemma act0_zero_right (F : StableHomotopyFramework) (A : AbGroup)
    (act0 : F.hzRing.carrier 0 → A.carrier → A.carrier)
    (haddR : ∀ (r : F.hzRing.carrier 0) (a b : A.carrier),
      act0 r (A.add a b) = A.add (act0 r a) (act0 r b))
    (r : F.hzRing.carrier 0) : act0 r A.zero = A.zero := by
  have h := haddR r A.zero A.zero
  rw [A.zero_add] at h
  have h' : A.add (act0 r A.zero) (act0 r A.zero) =
      A.add (act0 r A.zero) A.zero := by
    rw [← h, A.add_zero]
  exact abGroup_cancel_left A _ _ _ h'

private lemma hz_zero_mul (F : StableHomotopyFramework) {m n : Int}
    (s : F.hzRing.carrier n) :
    F.hzRing.mul (F.hzRing.zero m) s = F.hzRing.zero (m + n) := by
  have h := F.hzRing.add_mul (F.hzRing.zero m) (F.hzRing.zero m) s
  rw [F.hzRing.zero_add] at h
  have h' : F.hzRing.add (F.hzRing.mul (F.hzRing.zero m) s) (F.hzRing.mul (F.hzRing.zero m) s) =
      F.hzRing.add (F.hzRing.mul (F.hzRing.zero m) s) (F.hzRing.zero (m + n)) := by
    rw [← h, F.hzRing.add_zero]
  exact gradedAb_cancel_left F.hzRing.toGradedAbGroup _ _ _ h'

private lemma gradedZero_cast (G : GradedAbGroup) {p q : Int} (h : p = q) :
    h ▸ G.zero p = G.zero q := by
  subst h
  rfl

private def sliceHZModule (F : StableHomotopyFramework) (A : AbGroup) (d : Int)
    (act0 : F.hzRing.carrier 0 → A.carrier → A.carrier)
    (h1 : ∀ a : A.carrier, act0 F.hzRing.one a = a)
    (hmul : ∀ r s : F.hzRing.carrier 0, ∀ a : A.carrier,
      act0 (F.hzRing.mul r s) a = act0 r (act0 s a))
    (haddR : ∀ (r : F.hzRing.carrier 0) (a b : A.carrier),
      act0 r (A.add a b) = A.add (act0 r a) (act0 r b))
    (haddL : ∀ (r s : F.hzRing.carrier 0) (a : A.carrier),
      act0 (F.hzRing.add r s) a = A.add (act0 r a) (act0 s a)) :
    GradedModule F.hzRing where
  toGradedAbGroup := sliceAbGroup A d
  smul := sliceSmul F A d act0
  one_smul := fun {n} x => by
    by_cases hn : n = d
    · unfold sliceSmul
      rw [dif_pos rfl, dif_pos hn, h1]
      have hcast : (Int.zero_add n).symm ▸ x =
          (Int.zero_add n).symm ▸ toSlice hn (ofSlice hn x) := by
        rw [toSlice_ofSlice]
      rw [hcast]
      exact (toSlice_eq_of_eq (Int.zero_add n).symm hn (by omega) (ofSlice hn x)).symm
    · exact sliceCarrier_subsingleton (by omega) _ _
  mul_smul := fun {m n k} r s x => by
    by_cases hmk : m + n + k = d
    · by_cases hm : m = 0
      · by_cases hn : n = 0
        · subst hm; subst hn
          have hk : k = d := by omega
          have h00 : (0 : Int) + 0 = 0 := rfl
          have h0k : (0 : Int) + k = d := by omega
          have h00k : (0 : Int) + 0 + k = d := by omega
          have h0_0k : (0 : Int) + (0 + k) = d := by omega
          unfold sliceSmul
          simp only [dif_pos h00, dif_pos hk, dif_pos True.intro, dif_pos h0k,
                     ofSlice_toSlice, hmul]
          exact (toSlice_eq_of_eq (Int.add_assoc (0 : Int) 0 k).symm
            h0_0k h00k (act0 r (act0 s (ofSlice hk x)))).symm
        · have hmn : m + n ≠ 0 := by omega
          have hnk : n + k = d := by omega
          unfold sliceSmul
          rw [dif_neg hmn, dif_pos hm, dif_neg hn, dif_pos hnk]
          unfold sliceZero
          rw [dif_pos hmk, dif_pos hnk, ofSlice_toSlice, act0_zero_right F A act0 haddR]
          exact (toSlice_eq_of_eq (Int.add_assoc m n k).symm (by omega) hmk A.zero).symm
      · by_cases hmn : m + n = 0
        · have hr0 : r = F.hzRing.zero m := F.hz_concentrated m hm r
          have hmul0 : F.hzRing.mul r s = F.hzRing.zero (m + n) := by
            rw [hr0]; exact hz_zero_mul F s
          have hk : k = d := by omega
          have hrz : hmn ▸ F.hzRing.mul r s = F.hzRing.zero 0 := by
            rw [hmul0]
            exact gradedZero_cast F.hzRing.toGradedAbGroup hmn
          unfold sliceSmul
          rw [dif_pos hmn, dif_pos hk, dif_neg hm, hrz, act0_zero_left F A act0 haddL]
          unfold sliceZero
          rw [dif_pos (by omega : m + (n + k) = d)]
          exact (toSlice_eq_of_eq (Int.add_assoc m n k).symm (by omega) hmk A.zero).symm
        · unfold sliceSmul
          rw [dif_neg hmn, dif_neg hm]
          unfold sliceZero
          rw [dif_pos hmk, dif_pos (by omega : m + (n + k) = d)]
          exact (toSlice_eq_of_eq (Int.add_assoc m n k).symm (by omega) hmk A.zero).symm
    · exact sliceCarrier_subsingleton hmk _ _
  smul_add := fun {m n} r x y => by
    by_cases hm : m = 0
    · by_cases hn : n = d
      · have hmn : m + n = d := by omega
        dsimp only [sliceAbGroup]
        unfold sliceSmul sliceAdd
        simp only [dif_pos hm, dif_pos hn, dif_pos hmn, ofSlice_toSlice, haddR]
      · exact sliceCarrier_subsingleton (by omega) _ _
    · unfold sliceSmul
      rw [dif_neg hm, dif_neg hm, dif_neg hm]
      exact ((sliceAbGroup A d).zero_add (sliceZero A d (m + n))).symm
  add_smul := fun {m n} r s x => by
    by_cases hm : m = 0
    · by_cases hn : n = d
      · subst hm
        have h0n : (0 : Int) + n = d := by omega
        dsimp only [sliceAbGroup]
        unfold sliceSmul sliceAdd
        simp only [dif_pos True.intro, dif_pos hn, dif_pos h0n, ofSlice_toSlice, haddL]
      · exact sliceCarrier_subsingleton (by omega) _ _
    · unfold sliceSmul
      rw [dif_neg hm, dif_neg hm, dif_neg hm]
      exact ((sliceAbGroup A d).zero_add (sliceZero A d (m + n))).symm

/-! ### Part 5: Concrete Non-Vacuous `StableHomotopyFramework` (`ℤ ⊕ (ℤ/2)η` and `Hℤ`) -/

private abbrev truncSCarrier (n : Int) : Type :=
  match n with
  | Int.ofNat 0 => Int
  | Int.ofNat 1 => Bool
  | Int.ofNat (_ + 2) => Unit
  | Int.negSucc _ => Unit

private def truncSZero : ∀ n : Int, truncSCarrier n
  | Int.ofNat 0 => (0 : Int)
  | Int.ofNat 1 => false
  | Int.ofNat (_ + 2) => ()
  | Int.negSucc _ => ()

private def truncSAdd : ∀ {n : Int}, truncSCarrier n → truncSCarrier n → truncSCarrier n
  | Int.ofNat 0, a, b => a + b
  | Int.ofNat 1, a, b => xor a b
  | Int.ofNat (_ + 2), _, _ => ()
  | Int.negSucc _, _, _ => ()

private def truncSNeg : ∀ {n : Int}, truncSCarrier n → truncSCarrier n
  | Int.ofNat 0, a => -a
  | Int.ofNat 1, a => a
  | Int.ofNat (_ + 2), _ => ()
  | Int.negSucc _, _ => ()

private abbrev truncSAbGroup : GradedAbGroup where
  carrier := truncSCarrier
  zero := truncSZero
  add := truncSAdd
  neg := truncSNeg
  add_assoc := fun {n} a b c => by
    match n with
    | Int.ofNat 0 => exact Int.add_assoc a b c
    | Int.ofNat 1 => cases a <;> cases b <;> cases c <;> rfl
    | Int.ofNat (_ + 2) => rfl
    | Int.negSucc _ => rfl
  zero_add := fun {n} a => by
    match n with
    | Int.ofNat 0 => exact Int.zero_add a
    | Int.ofNat 1 => cases a <;> rfl
    | Int.ofNat (_ + 2) => rfl
    | Int.negSucc _ => rfl
  add_zero := fun {n} a => by
    match n with
    | Int.ofNat 0 => exact Int.add_zero a
    | Int.ofNat 1 => cases a <;> rfl
    | Int.ofNat (_ + 2) => rfl
    | Int.negSucc _ => rfl
  add_left_neg := fun {n} a => by
    match n with
    | Int.ofNat 0 => exact Int.add_left_neg a
    | Int.ofNat 1 => cases a <;> rfl
    | Int.ofNat (_ + 2) => rfl
    | Int.negSucc _ => rfl
  add_comm := fun {n} a b => by
    match n with
    | Int.ofNat 0 => exact Int.add_comm a b
    | Int.ofNat 1 => cases a <;> cases b <;> rfl
    | Int.ofNat (_ + 2) => rfl
    | Int.negSucc _ => rfl

private def intActBool (a : Int) (b : Bool) : Bool :=
  if a % 2 = 0 then false else b

private lemma intActBool_one (b : Bool) : intActBool 1 b = b := by
  unfold intActBool
  decide +revert

private lemma intActBool_false (a : Int) : intActBool a false = false := by
  unfold intActBool
  split <;> rfl

private lemma intActBool_mul (a b : Int) (c : Bool) :
    intActBool (a * b) c = intActBool a (intActBool b c) := by
  unfold intActBool
  have hmod : (a * b) % 2 = (a % 2 * (b % 2)) % 2 := Int.mul_emod a b 2
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [hmod, ha, hb]

private lemma intActBool_add_right (a : Int) (b c : Bool) :
    intActBool a (xor b c) = xor (intActBool a b) (intActBool a c) := by
  unfold intActBool
  split <;> cases b <;> cases c <;> rfl

private lemma intActBool_add_left (a b : Int) (c : Bool) :
    intActBool (a + b) c = xor (intActBool a c) (intActBool b c) := by
  unfold intActBool
  have hmod : (a + b) % 2 = (a % 2 + b % 2) % 2 := Int.add_emod a b 2
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> cases c <;> simp [hmod, ha, hb]

private def truncSMul : ∀ {m n : Int}, truncSCarrier m → truncSCarrier n → truncSCarrier (m + n)
  | Int.ofNat 0, Int.ofNat 0, a, b => a * b
  | Int.ofNat 0, Int.ofNat 1, a, b => intActBool a b
  | Int.ofNat 1, Int.ofNat 0, a, b => intActBool b a
  | m, n, _, _ => truncSZero (m + n)

private lemma truncS_unit_eq {n : Int} (h0 : n ≠ 0) (h1 : n ≠ 1)
    (x y : truncSCarrier n) : x = y := by
  match n with
  | Int.ofNat 0 => exact False.elim (h0 rfl)
  | Int.ofNat 1 => exact False.elim (h1 rfl)
  | Int.ofNat (_ + 2) => cases x; cases y; rfl
  | Int.negSucc _ => cases x; cases y; rfl

private lemma truncSMul_eq_zero_of_ne {p q : Int} (x : truncSCarrier p) (y : truncSCarrier q)
    (h : ¬ (p = 0 ∧ q = 0) ∧ ¬ (p = 0 ∧ q = 1) ∧ ¬ (p = 1 ∧ q = 0)) :
    truncSMul x y = truncSZero (p + q) := by
  match p, q with
  | Int.ofNat 0, Int.ofNat 0 => exact False.elim (h.1 ⟨rfl, rfl⟩)
  | Int.ofNat 0, Int.ofNat 1 => exact False.elim (h.2.1 ⟨rfl, rfl⟩)
  | Int.ofNat 1, Int.ofNat 0 => exact False.elim (h.2.2 ⟨rfl, rfl⟩)
  | Int.ofNat 0, Int.ofNat (_ + 2) => rfl
  | Int.ofNat 0, Int.negSucc _ => rfl
  | Int.ofNat 1, Int.ofNat (_ + 1) => rfl
  | Int.ofNat 1, Int.negSucc _ => rfl
  | Int.ofNat (_ + 2), _ => rfl
  | Int.negSucc _, _ => rfl

private lemma truncSMul_zero_left {p q : Int} (y : truncSCarrier q) :
    truncSMul (truncSZero p) y = truncSZero (p + q) := by
  match p, q with
  | Int.ofNat 0, Int.ofNat 0 => exact Int.zero_mul y
  | Int.ofNat 0, Int.ofNat 1 => rfl
  | Int.ofNat 1, Int.ofNat 0 => exact intActBool_false y
  | Int.ofNat 0, Int.ofNat (_ + 2) => rfl
  | Int.ofNat 0, Int.negSucc _ => rfl
  | Int.ofNat 1, Int.ofNat (_ + 1) => rfl
  | Int.ofNat 1, Int.negSucc _ => rfl
  | Int.ofNat (_ + 2), _ => rfl
  | Int.negSucc _, _ => rfl

private lemma truncSMul_zero_right {p q : Int} (x : truncSCarrier p) :
    truncSMul x (truncSZero q) = truncSZero (p + q) := by
  match p, q with
  | Int.ofNat 0, Int.ofNat 0 => exact Int.mul_zero x
  | Int.ofNat 0, Int.ofNat 1 => exact intActBool_false x
  | Int.ofNat 1, Int.ofNat 0 => rfl
  | Int.ofNat 0, Int.ofNat (_ + 2) => rfl
  | Int.ofNat 0, Int.negSucc _ => rfl
  | Int.ofNat 1, Int.ofNat (_ + 1) => rfl
  | Int.ofNat 1, Int.negSucc _ => rfl
  | Int.ofNat (_ + 2), _ => rfl
  | Int.negSucc _, _ => rfl

private lemma truncSZero_cast {p q : Int} (h : p = q) :
    h ▸ truncSZero p = truncSZero q := by
  subst h
  rfl

private abbrev truncSRing : GradedRing where
  toGradedAbGroup := truncSAbGroup
  one := (1 : Int)
  mul := truncSMul
  mul_one := fun {m} a => by
    match m with
    | Int.ofNat 0 => exact Int.mul_one a
    | Int.ofNat 1 => exact intActBool_one a
    | Int.ofNat (k + 2) =>
      apply truncS_unit_eq <;> intro h <;> exact False.elim (by cases h)
    | Int.negSucc k =>
      apply truncS_unit_eq <;> intro h <;> exact False.elim (by cases h)
  one_mul := fun {n} a => by
    match n with
    | Int.ofNat 0 => exact Int.one_mul a
    | Int.ofNat 1 => exact intActBool_one a
    | Int.ofNat (k + 2) =>
      apply truncS_unit_eq <;> intro h <;> exact False.elim (by cases h)
    | Int.negSucc k =>
      apply truncS_unit_eq <;> intro h <;> exact False.elim (by cases h)
  mul_assoc := fun {m n k} a b c => by
    by_cases h000 : m = 0 ∧ n = 0 ∧ k = 0
    · rcases h000 with ⟨rfl, rfl, rfl⟩
      exact Int.mul_assoc a b c
    · by_cases h001 : m = 0 ∧ n = 0 ∧ k = 1
      · rcases h001 with ⟨rfl, rfl, rfl⟩
        exact intActBool_mul a b c
      · by_cases h010 : m = 0 ∧ n = 1 ∧ k = 0
        · rcases h010 with ⟨rfl, rfl, rfl⟩
          change intActBool c (intActBool a b) = intActBool a (intActBool c b)
          rw [← intActBool_mul, ← intActBool_mul, Int.mul_comm]
        · by_cases h100 : m = 1 ∧ n = 0 ∧ k = 0
          · rcases h100 with ⟨rfl, rfl, rfl⟩
            change intActBool c (intActBool b a) = intActBool (b * c) a
            rw [← intActBool_mul, Int.mul_comm]
          · have hL : truncSMul (truncSMul a b) c = truncSZero (m + n + k) := by
              by_cases hab : (m = 0 ∧ n = 0) ∨ (m = 0 ∧ n = 1) ∨ (m = 1 ∧ n = 0)
              · apply truncSMul_eq_zero_of_ne
                omega
              · have h1 : truncSMul a b = truncSZero (m + n) := by
                  apply truncSMul_eq_zero_of_ne
                  omega
                rw [h1]
                exact truncSMul_zero_left c
            have hR : truncSMul a (truncSMul b c) = truncSZero (m + (n + k)) := by
              by_cases hbc : (n = 0 ∧ k = 0) ∨ (n = 0 ∧ k = 1) ∨ (n = 1 ∧ k = 0)
              · apply truncSMul_eq_zero_of_ne
                omega
              · have h1 : truncSMul b c = truncSZero (n + k) := by
                  apply truncSMul_eq_zero_of_ne
                  omega
                rw [h1]
                exact truncSMul_zero_right a
            rw [hL, hR, truncSZero_cast]
  mul_add := fun {m n} a b c => by
    match m, n with
    | Int.ofNat 0, Int.ofNat 0 => exact Int.mul_add a b c
    | Int.ofNat 0, Int.ofNat 1 => exact intActBool_add_right a b c
    | Int.ofNat 1, Int.ofNat 0 => exact intActBool_add_left b c a
    | Int.ofNat 0, Int.ofNat (_ + 2) => rfl
    | Int.ofNat 0, Int.negSucc _ => rfl
    | Int.ofNat 1, Int.ofNat (_ + 1) => exact (truncSAbGroup.zero_add (truncSZero _)).symm
    | Int.ofNat 1, Int.negSucc _ => exact (truncSAbGroup.zero_add (truncSZero _)).symm
    | Int.ofNat (_ + 2), _ => exact (truncSAbGroup.zero_add (truncSZero _)).symm
    | Int.negSucc _, _ => exact (truncSAbGroup.zero_add (truncSZero _)).symm
  add_mul := fun {m n} a b c => by
    match m, n with
    | Int.ofNat 0, Int.ofNat 0 => exact Int.add_mul a b c
    | Int.ofNat 0, Int.ofNat 1 => exact intActBool_add_left a b c
    | Int.ofNat 1, Int.ofNat 0 => exact intActBool_add_right c a b
    | Int.ofNat 0, Int.ofNat (_ + 2) => rfl
    | Int.ofNat 0, Int.negSucc _ => rfl
    | Int.ofNat 1, Int.ofNat (_ + 1) => exact (truncSAbGroup.zero_add (truncSZero _)).symm
    | Int.ofNat 1, Int.negSucc _ => exact (truncSAbGroup.zero_add (truncSZero _)).symm
    | Int.ofNat (_ + 2), _ => exact (truncSAbGroup.zero_add (truncSZero _)).symm
    | Int.negSucc _, _ => exact (truncSAbGroup.zero_add (truncSZero _)).symm

private abbrev hzCarrier (n : Int) : Type :=
  match n with
  | Int.ofNat 0 => Int
  | Int.ofNat (_ + 1) => Unit
  | Int.negSucc _ => Unit

private def hzZero : ∀ n : Int, hzCarrier n
  | Int.ofNat 0 => (0 : Int)
  | Int.ofNat (_ + 1) => ()
  | Int.negSucc _ => ()

private def hzAdd : ∀ {n : Int}, hzCarrier n → hzCarrier n → hzCarrier n
  | Int.ofNat 0, a, b => a + b
  | Int.ofNat (_ + 1), _, _ => ()
  | Int.negSucc _, _, _ => ()

private def hzNeg : ∀ {n : Int}, hzCarrier n → hzCarrier n
  | Int.ofNat 0, a => -a
  | Int.ofNat (_ + 1), _ => ()
  | Int.negSucc _, _ => ()

private abbrev hzAbGroup : GradedAbGroup where
  carrier := hzCarrier
  zero := hzZero
  add := hzAdd
  neg := hzNeg
  add_assoc := fun {n} a b c => by
    match n with
    | Int.ofNat 0 => exact Int.add_assoc a b c
    | Int.ofNat (_ + 1) => rfl
    | Int.negSucc _ => rfl
  zero_add := fun {n} a => by
    match n with
    | Int.ofNat 0 => exact Int.zero_add a
    | Int.ofNat (_ + 1) => rfl
    | Int.negSucc _ => rfl
  add_zero := fun {n} a => by
    match n with
    | Int.ofNat 0 => exact Int.add_zero a
    | Int.ofNat (_ + 1) => rfl
    | Int.negSucc _ => rfl
  add_left_neg := fun {n} a => by
    match n with
    | Int.ofNat 0 => exact Int.add_left_neg a
    | Int.ofNat (_ + 1) => rfl
    | Int.negSucc _ => rfl
  add_comm := fun {n} a b => by
    match n with
    | Int.ofNat 0 => exact Int.add_comm a b
    | Int.ofNat (_ + 1) => rfl
    | Int.negSucc _ => rfl

private def hzMul : ∀ {m n : Int}, hzCarrier m → hzCarrier n → hzCarrier (m + n)
  | Int.ofNat 0, Int.ofNat 0, a, b => a * b
  | m, n, _, _ => hzZero (m + n)

private lemma hz_unit_eq {n : Int} (h0 : n ≠ 0) (x y : hzCarrier n) : x = y := by
  match n with
  | Int.ofNat 0 => exact False.elim (h0 rfl)
  | Int.ofNat (_ + 1) => cases x; cases y; rfl
  | Int.negSucc _ => cases x; cases y; rfl

private lemma hzMul_eq_zero_of_ne {p q : Int} (x : hzCarrier p) (y : hzCarrier q)
    (h : ¬ (p = 0 ∧ q = 0)) : hzMul x y = hzZero (p + q) := by
  match p, q with
  | Int.ofNat 0, Int.ofNat 0 => exact False.elim (h ⟨rfl, rfl⟩)
  | Int.ofNat 0, Int.ofNat (_ + 1) => rfl
  | Int.ofNat 0, Int.negSucc _ => rfl
  | Int.ofNat (_ + 1), _ => rfl
  | Int.negSucc _, _ => rfl

private lemma hzMul_zero_left {p q : Int} (y : hzCarrier q) :
    hzMul (hzZero p) y = hzZero (p + q) := by
  match p, q with
  | Int.ofNat 0, Int.ofNat 0 => exact Int.zero_mul y
  | Int.ofNat 0, Int.ofNat (_ + 1) => rfl
  | Int.ofNat 0, Int.negSucc _ => rfl
  | Int.ofNat (_ + 1), _ => rfl
  | Int.negSucc _, _ => rfl

private lemma hzMul_zero_right {p q : Int} (x : hzCarrier p) :
    hzMul x (hzZero q) = hzZero (p + q) := by
  match p, q with
  | Int.ofNat 0, Int.ofNat 0 => exact Int.mul_zero x
  | Int.ofNat 0, Int.ofNat (_ + 1) => rfl
  | Int.ofNat 0, Int.negSucc _ => rfl
  | Int.ofNat (_ + 1), _ => rfl
  | Int.negSucc _, _ => rfl

private lemma hzZero_cast {p q : Int} (h : p = q) :
    h ▸ hzZero p = hzZero q := by
  subst h
  rfl

private abbrev hzGradedRing : GradedRing where
  toGradedAbGroup := hzAbGroup
  one := (1 : Int)
  mul := hzMul
  mul_one := fun {m} a => by
    match m with
    | Int.ofNat 0 => exact Int.mul_one a
    | Int.ofNat (_ + 1) => apply hz_unit_eq; intro h; cases h
    | Int.negSucc _ => apply hz_unit_eq; intro h; cases h
  one_mul := fun {n} a => by
    match n with
    | Int.ofNat 0 => exact Int.one_mul a
    | Int.ofNat (_ + 1) => apply hz_unit_eq; intro h; cases h
    | Int.negSucc _ => apply hz_unit_eq; intro h; cases h
  mul_assoc := fun {m n k} a b c => by
    by_cases h000 : m = 0 ∧ n = 0 ∧ k = 0
    · rcases h000 with ⟨rfl, rfl, rfl⟩
      exact Int.mul_assoc a b c
    · have hL : hzMul (hzMul a b) c = hzZero (m + n + k) := by
        by_cases hab : m = 0 ∧ n = 0
        · apply hzMul_eq_zero_of_ne
          omega
        · rw [hzMul_eq_zero_of_ne a b hab]
          exact hzMul_zero_left c
      have hR : hzMul a (hzMul b c) = hzZero (m + (n + k)) := by
        by_cases hbc : n = 0 ∧ k = 0
        · apply hzMul_eq_zero_of_ne
          omega
        · rw [hzMul_eq_zero_of_ne b c hbc]
          exact hzMul_zero_right a
      rw [hL, hR, hzZero_cast]
  mul_add := fun {m n} a b c => by
    match m, n with
    | Int.ofNat 0, Int.ofNat 0 => exact Int.mul_add a b c
    | Int.ofNat 0, Int.ofNat (_ + 1) => rfl
    | Int.ofNat 0, Int.negSucc _ => rfl
    | Int.ofNat (_ + 1), _ => exact (hzAbGroup.zero_add (hzZero _)).symm
    | Int.negSucc _, _ => exact (hzAbGroup.zero_add (hzZero _)).symm
  add_mul := fun {m n} a b c => by
    match m, n with
    | Int.ofNat 0, Int.ofNat 0 => exact Int.add_mul a b c
    | Int.ofNat 0, Int.ofNat (_ + 1) => rfl
    | Int.ofNat 0, Int.negSucc _ => rfl
    | Int.ofNat (_ + 1), _ => exact (hzAbGroup.zero_add (hzZero _)).symm
    | Int.negSucc _, _ => exact (hzAbGroup.zero_add (hzZero _)).symm

private def concreteUnitFun : ∀ n : Int, truncSCarrier n → hzCarrier n
  | Int.ofNat 0, a => a
  | Int.ofNat (_ + 1), _ => ()
  | Int.negSucc _, _ => ()

private lemma concreteUnitFun_zero (n : Int) :
    concreteUnitFun n (truncSZero n) = hzZero n := by
  match n with
  | Int.ofNat 0 => rfl
  | Int.ofNat (_ + 1) => rfl
  | Int.negSucc _ => rfl

private def concreteUnitMap : GradedRingHom truncSRing hzGradedRing where
  toFun := concreteUnitFun
  map_zero := concreteUnitFun_zero
  map_add := fun {n} a b => by
    match n with
    | Int.ofNat 0 => rfl
    | Int.ofNat (_ + 1) => rfl
    | Int.negSucc _ => rfl
  map_one := rfl
  map_mul := fun {m n} a b => by
    by_cases h00 : m = 0 ∧ n = 0
    · rcases h00 with ⟨rfl, rfl⟩
      rfl
    · by_cases hsum : m + n = 0
      · dsimp only [truncSRing, hzGradedRing]
        have hL : truncSMul a b = truncSZero (m + n) := by
          apply truncSMul_eq_zero_of_ne
          omega
        have hR : hzMul (concreteUnitFun m a) (concreteUnitFun n b) = hzZero (m + n) :=
          hzMul_eq_zero_of_ne _ _ h00
        rw [hL, hR, concreteUnitFun_zero]
      · exact hz_unit_eq hsum _ _

private def concreteFramework : StableHomotopyFramework where
  sphereRing := truncSRing
  hzRing := hzGradedRing
  unitMap := concreteUnitMap
  hz_concentrated := fun n hne x => hz_unit_eq hne x (hzZero n)
  eta := true
  eta_ne_zero := fun h => by cases h

private def gradedModuleIsoRefl {R : GradedRing} (M : GradedModule R) : GradedModuleIso M M where
  toFun := fun _ x => x
  invFun := fun _ x => x
  left_inv := fun _ _ => rfl
  right_inv := fun _ _ => rfl
  map_zero := fun _ => rfl
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

theorem OMA.solution : type_of% @OMA.S_mo_354677.main := by
  refine ⟨eta_smul_restrict_zero, eta_smul_eq_zero_of_equiv, sphere_not_equiv_abelian, ?_,
    ⟨concreteFramework⟩⟩
  intro F A d act0 h1 hmul haddR haddL
  let H := sliceHZModule F A d act0 h1 hmul haddR haddL
  refine ⟨restrictModule F.unitMap H, fun _ => rfl, H, ⟨gradedModuleIsoRefl _⟩⟩
