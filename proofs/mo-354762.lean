import OMAStatements.S_mo_354762
import Mathlib.Init

open OMA.S_mo_354762

namespace OMA.P_mo_354762

/-! ## Section 1: Exponent Vector Algebra and Extensionality -/

private def getE : List Nat → Nat → Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: xs, k + 1 => getE xs k

private theorem getE_nil (k : Nat) : getE [] k = 0 := rfl

private theorem normExp_eq_nil_iff (m : List Nat) :
    normExp m = [] ↔ ∀ k, getE m k = 0 := by
  induction m with
  | nil =>
    constructor
    · intro _ k; rfl
    · intro _; rfl
  | cons a xs ih =>
    simp only [normExp]
    constructor
    · intro h k
      by_cases hcond : a = 0 ∧ normExp xs = []
      · cases k with
        | zero => exact hcond.1
        | succ k' => exact ih.mp hcond.2 k'
      · simp [hcond] at h
    · intro h
      have ha : a = 0 := h 0
      have hxs : normExp xs = [] := ih.mpr (fun k => h (k + 1))
      simp [ha, hxs]

private theorem getE_normExp (m : List Nat) (k : Nat) :
    getE (normExp m) k = getE m k := by
  induction m generalizing k with
  | nil => rfl
  | cons a xs ih =>
    simp only [normExp]
    by_cases hcond : a = 0 ∧ normExp xs = []
    · simp only [hcond, and_self, ↓reduceIte, getE_nil]
      cases k with
      | zero => rfl
      | succ k' => exact ((normExp_eq_nil_iff xs).mp hcond.2 k').symm
    · simp only [hcond, ↓reduceIte]
      cases k with
      | zero => rfl
      | succ k' => exact ih k'

private theorem normExp_eq_of_getE (m₁ m₂ : List Nat)
    (h : ∀ k, getE m₁ k = getE m₂ k) : normExp m₁ = normExp m₂ := by
  induction m₁ generalizing m₂ with
  | nil =>
    symm
    exact (normExp_eq_nil_iff m₂).mpr (fun k => (h k).symm)
  | cons a xs ih =>
    cases m₂ with
    | nil =>
      exact (normExp_eq_nil_iff (a :: xs)).mpr h
    | cons b ys =>
      have hab : a = b := h 0
      have hxy : normExp xs = normExp ys := ih ys (fun k => h (k + 1))
      simp only [normExp, hab, hxy]

private theorem normExp_eq_iff (m₁ m₂ : List Nat) :
    normExp m₁ = normExp m₂ ↔ ∀ k, getE m₁ k = getE m₂ k := by
  constructor
  · intro h k
    rw [← getE_normExp m₁ k, ← getE_normExp m₂ k, h]
  · exact normExp_eq_of_getE m₁ m₂

private theorem normExp_idem (m : List Nat) : normExp (normExp m) = normExp m :=
  (normExp_eq_iff _ _).mpr (getE_normExp m)

private theorem getE_expAddRaw (m₁ m₂ : List Nat) (k : Nat) :
    getE (expAddRaw m₁ m₂) k = getE m₁ k + getE m₂ k := by
  induction m₁ generalizing m₂ k with
  | nil => simp [expAddRaw, getE]
  | cons x xs ih =>
    cases m₂ with
    | nil => simp [expAddRaw, getE]
    | cons y ys =>
      cases k with
      | zero => rfl
      | succ k' => exact ih ys k'

private theorem getE_expAdd (m₁ m₂ : List Nat) (k : Nat) :
    getE (expAdd m₁ m₂) k = getE m₁ k + getE m₂ k := by
  rw [expAdd, getE_normExp, getE_expAddRaw]

private theorem expAdd_comm (m₁ m₂ : List Nat) : expAdd m₁ m₂ = expAdd m₂ m₁ := by
  have h : normExp (expAdd m₁ m₂) = normExp (expAdd m₂ m₁) := by
    rw [normExp_eq_iff]
    intro k
    simp [getE_expAdd, Nat.add_comm]
  simpa [expAdd, normExp_idem] using h

private theorem expAdd_assoc (m₁ m₂ m₃ : List Nat) :
    expAdd (expAdd m₁ m₂) m₃ = expAdd m₁ (expAdd m₂ m₃) := by
  have h : normExp (expAdd (expAdd m₁ m₂) m₃) = normExp (expAdd m₁ (expAdd m₂ m₃)) := by
    rw [normExp_eq_iff]
    intro k
    simp [getE_expAdd, Nat.add_assoc]
  simpa [expAdd, normExp_idem] using h

private theorem expAdd_nil_left (m : List Nat) : expAdd [] m = normExp m := by
  simp [expAdd, expAddRaw]

private theorem getE_incExpRaw (m : List Nat) (i k : Nat) :
    getE (incExpRaw m i) k = if k = i then getE m k + 1 else getE m k := by
  induction m generalizing i k with
  | nil =>
    induction i generalizing k with
    | zero =>
      cases k with
      | zero => rfl
      | succ k' => simp [incExpRaw, getE]
    | succ i' ihi =>
      cases k with
      | zero => simp [incExpRaw, getE]
      | succ k' =>
        simpa [incExpRaw, getE] using ihi k'
  | cons a xs ih =>
    cases i with
    | zero =>
      cases k with
      | zero => simp [incExpRaw, getE]
      | succ k' => simp [incExpRaw, getE]
    | succ i' =>
      cases k with
      | zero => simp [incExpRaw, getE]
      | succ k' =>
        simpa [incExpRaw, getE] using ih i' k'

private theorem getE_decExpRaw (m : List Nat) (i k : Nat) :
    getE (decExpRaw m i) k = if k = i then getE m k - 1 else getE m k := by
  induction m generalizing i k with
  | nil =>
    simp [decExpRaw, getE]
  | cons a xs ih =>
    cases i with
    | zero =>
      cases k with
      | zero => simp [decExpRaw, getE]
      | succ k' => simp [decExpRaw, getE]
    | succ i' =>
      cases k with
      | zero => simp [decExpRaw, getE]
      | succ k' =>
        simpa [decExpRaw, getE] using ih i' k'

private theorem getE_replicate_zero_append_one (r k : Nat) :
    getE (List.replicate r 0 ++ [1]) k = if k = r then 1 else 0 := by
  induction r generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k' => simp [getE]
  | succ r' ih =>
    cases k with
    | zero => simp [List.replicate, getE]
    | succ k' =>
      simpa [List.replicate, getE] using ih k'

private theorem getE_varExp (n k : Nat) :
    getE (varExp n) k = if n = k + 1 then 1 else 0 := by
  cases n with
  | zero => simp [varExp, getE]
  | succ r =>
    simp only [varExp, getE_replicate_zero_append_one]
    by_cases h : k = r
    · subst h; simp
    · have h' : r ≠ k := Ne.symm h
      simp [h, h']

private theorem getE_eq_zero_of_ge_length (m : List Nat) (k : Nat) (hk : m.length ≤ k) :
    getE m k = 0 := by
  induction m generalizing k with
  | nil => rfl
  | cons a xs ih =>
    cases k with
    | zero => simp at hk
    | succ k' =>
      apply ih k'
      simp at hk
      omega

/-! ## Section 2: Exact Integer Coefficient Algebra -/

private theorem foldl_coeff_add (f : Poly) (cm : List Nat) (acc : Int) :
    f.foldl (fun a t => if normExp t.2 = cm then a + t.1 else a) acc =
      acc + f.foldl (fun a t => if normExp t.2 = cm then a + t.1 else a) 0 := by
  induction f generalizing acc with
  | nil => simp
  | cons t ts ih =>
    simp only [List.foldl_cons]
    by_cases h : normExp t.2 = cm
    · simp only [h, ↓reduceIte]
      rw [ih (acc + t.1), ih (0 + t.1)]
      omega
    · simp only [h, ↓reduceIte]
      rw [ih acc]

private theorem coeffInt_nil (m : List Nat) : coeffInt [] m = 0 := rfl

private theorem coeffInt_cons (t : Int × List Nat) (ts : Poly) (m : List Nat) :
    coeffInt (t :: ts) m =
      (if normExp t.2 = normExp m then t.1 else 0) + coeffInt ts m := by
  simp only [coeffInt, List.foldl_cons]
  by_cases h : normExp t.2 = normExp m
  · simp only [h, ↓reduceIte]
    rw [foldl_coeff_add ts (normExp m) (0 + t.1)]
    omega
  · simp only [h, ↓reduceIte, Int.zero_add]

private theorem coeffInt_append (f g : Poly) (m : List Nat) :
    coeffInt (f ++ g) m = coeffInt f m + coeffInt g m := by
  induction f with
  | nil => simp [coeffInt_nil]
  | cons t ts ih =>
    simp only [List.cons_append, coeffInt_cons, ih]
    omega

private theorem coeffInt_polyAdd (f g : Poly) (m : List Nat) :
    coeffInt (polyAdd f g) m = coeffInt f m + coeffInt g m :=
  coeffInt_append f g m

private theorem coeffInt_polyScale (c : Int) (f : Poly) (m : List Nat) :
    coeffInt (polyScale c f) m = c * coeffInt f m := by
  induction f with
  | nil => simp [polyScale, coeffInt_nil]
  | cons t ts ih =>
    simp only [polyScale, List.map_cons, coeffInt_cons]
    have ih' : coeffInt (ts.map fun t => (c * t.1, t.2)) m = c * coeffInt ts m := ih
    rw [ih']
    by_cases h : normExp t.2 = normExp m
    · simp only [h, ↓reduceIte]
      exact (Int.mul_add c t.1 (coeffInt ts m)).symm
    · simp only [h, ↓reduceIte, Int.zero_add]

private theorem coeffInt_norm_arg (f : Poly) (m : List Nat) :
    coeffInt f (normExp m) = coeffInt f m := by
  simp only [coeffInt, normExp_idem]

private theorem coeffInt_polyConst (c : Int) (m : List Nat) :
    coeffInt (polyConst c) m = if normExp m = [] then c else 0 := by
  simp only [polyConst, coeffInt_cons, coeffInt_nil, normExp]
  by_cases h : normExp m = []
  · simp [h]
  · have h' : [] ≠ normExp m := Ne.symm h
    simp [h, h']

private theorem coeffInt_polyVar (n : Nat) (m : List Nat) :
    coeffInt (polyVar n) m = if normExp (varExp n) = normExp m then 1 else 0 := by
  simp [polyVar, coeffInt_cons, coeffInt_nil]

private theorem coeffInt_polyMul_nil_left (g : Poly) (m : List Nat) :
    coeffInt (polyMul [] g) m = 0 := rfl

private theorem coeffInt_polyMul_cons_left (t : Int × List Nat) (f g : Poly) (m : List Nat) :
    coeffInt (polyMul (t :: f) g) m =
      coeffInt (polyMul [t] g) m + coeffInt (polyMul f g) m := by
  simp only [polyMul, List.flatMap_cons, List.flatMap_nil, List.append_nil, coeffInt_append]

private theorem coeffInt_polyMul_single_single (t₁ t₂ : Int × List Nat) (m : List Nat) :
    coeffInt (polyMul [t₁] [t₂]) m =
      if expAdd t₁.2 t₂.2 = normExp m then t₁.1 * t₂.1 else 0 := by
  simp only [polyMul, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    List.append_nil, coeffInt_cons, coeffInt_nil, expAdd, normExp_idem, Int.add_zero]
  rfl

private theorem coeffInt_polyMul_cons_right (f : Poly) (t : Int × List Nat) (g : Poly) (m : List Nat) :
    coeffInt (polyMul f (t :: g)) m =
      coeffInt (polyMul f [t]) m + coeffInt (polyMul f g) m := by
  induction f with
  | nil => simp [coeffInt_polyMul_nil_left]
  | cons t₁ fs ih =>
    rw [coeffInt_polyMul_cons_left t₁ fs (t :: g), coeffInt_polyMul_cons_left t₁ fs [t],
      coeffInt_polyMul_cons_left t₁ fs g, ih]
    have hsingle : coeffInt (polyMul [t₁] (t :: g)) m =
        coeffInt (polyMul [t₁] [t]) m + coeffInt (polyMul [t₁] g) m := by
      simp only [polyMul, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
        List.append_nil, coeffInt_cons, coeffInt_nil]
      omega
    omega

private theorem coeffInt_polyMul_comm (f g : Poly) (m : List Nat) :
    coeffInt (polyMul f g) m = coeffInt (polyMul g f) m := by
  induction f with
  | nil =>
    induction g with
    | nil => rfl
    | cons t gs ihg =>
      rw [coeffInt_polyMul_nil_left, coeffInt_polyMul_cons_left t gs [], ← ihg]
      simp [polyMul, coeffInt_nil]
  | cons t₁ fs ihf =>
    rw [coeffInt_polyMul_cons_left t₁ fs g, coeffInt_polyMul_cons_right g t₁ fs, ihf]
    have hsingle : coeffInt (polyMul [t₁] g) m = coeffInt (polyMul g [t₁]) m := by
      clear ihf
      induction g with
      | nil => simp [polyMul, coeffInt_nil]
      | cons t₂ gs ihg =>
        rw [coeffInt_polyMul_cons_right [t₁] t₂ gs, coeffInt_polyMul_cons_left t₂ gs [t₁], ihg,
          coeffInt_polyMul_single_single, coeffInt_polyMul_single_single, expAdd_comm, Int.mul_comm]
    omega

private theorem coeffInt_polyMul_add_left (f₁ f₂ g : Poly) (m : List Nat) :
    coeffInt (polyMul (polyAdd f₁ f₂) g) m =
      coeffInt (polyMul f₁ g) m + coeffInt (polyMul f₂ g) m := by
  simp only [polyAdd, polyMul, List.flatMap_append, coeffInt_append]

private theorem coeffInt_polyMul_add_right (f g₁ g₂ : Poly) (m : List Nat) :
    coeffInt (polyMul f (polyAdd g₁ g₂)) m =
      coeffInt (polyMul f g₁) m + coeffInt (polyMul f g₂) m := by
  rw [coeffInt_polyMul_comm, coeffInt_polyMul_add_left,
    coeffInt_polyMul_comm g₁ f, coeffInt_polyMul_comm g₂ f]

private theorem coeffInt_polyMul_scale_left (c : Int) (f g : Poly) (m : List Nat) :
    coeffInt (polyMul (polyScale c f) g) m = c * coeffInt (polyMul f g) m := by
  induction f with
  | nil => simp [polyScale, polyMul, coeffInt_nil]
  | cons t fs ih =>
    simp only [polyScale, List.map_cons]
    rw [coeffInt_polyMul_cons_left (c * t.1, t.2) _ g, coeffInt_polyMul_cons_left t fs g]
    have ih' : coeffInt (polyMul (fs.map fun t => (c * t.1, t.2)) g) m =
        c * coeffInt (polyMul fs g) m := ih
    rw [ih']
    have hsingle : coeffInt (polyMul [(c * t.1, t.2)] g) m = c * coeffInt (polyMul [t] g) m := by
      clear ih ih'
      induction g with
      | nil => simp [polyMul, coeffInt_nil]
      | cons t₂ gs ihg =>
        rw [coeffInt_polyMul_cons_right [(c * t.1, t.2)] t₂ gs,
          coeffInt_polyMul_cons_right [t] t₂ gs, ihg,
          coeffInt_polyMul_single_single, coeffInt_polyMul_single_single]
        by_cases h : expAdd t.2 t₂.2 = normExp m
        · simp only [h, ↓reduceIte]
          rw [Int.mul_assoc, Int.mul_add]
        · simp only [h, ↓reduceIte]
          rw [Int.mul_add, Int.mul_zero]
    rw [hsingle, Int.mul_add]

private theorem coeffInt_polyMul_scale_right (c : Int) (f g : Poly) (m : List Nat) :
    coeffInt (polyMul f (polyScale c g)) m = c * coeffInt (polyMul f g) m := by
  rw [coeffInt_polyMul_comm, coeffInt_polyMul_scale_left, coeffInt_polyMul_comm]

private theorem coeffInt_polyMul_const_left (c : Int) (g : Poly) (m : List Nat) :
    coeffInt (polyMul (polyConst c) g) m = c * coeffInt g m := by
  induction g with
  | nil => simp [polyConst, polyMul, coeffInt_nil]
  | cons t gs ih =>
    rw [coeffInt_polyMul_cons_right, ih, coeffInt_cons]
    have hs : coeffInt (polyMul (polyConst c) [t]) m =
        if normExp t.2 = normExp m then c * t.1 else 0 := by
      simp only [polyConst, coeffInt_polyMul_single_single, expAdd_nil_left]
    rw [hs]
    by_cases h : normExp t.2 = normExp m
    · simp only [h, ↓reduceIte, Int.mul_add]
    · simp only [h, ↓reduceIte, Int.mul_add, Int.mul_zero]

private theorem coeffInt_polyMul_assoc (f g h : Poly) (m : List Nat) :
    coeffInt (polyMul (polyMul f g) h) m = coeffInt (polyMul f (polyMul g h)) m := by
  induction f with
  | nil => simp [polyMul, coeffInt_nil]
  | cons t₁ fs ihf =>
    have h1 : polyMul (t₁ :: fs) g = polyAdd (polyMul [t₁] g) (polyMul fs g) := by
      simp [polyMul, polyAdd]
    rw [h1, coeffInt_polyMul_add_left, coeffInt_polyMul_cons_left, ihf]
    have hs : coeffInt (polyMul (polyMul [t₁] g) h) m =
        coeffInt (polyMul [t₁] (polyMul g h)) m := by
      clear ihf h1
      induction g with
      | nil => simp [polyMul, coeffInt_nil]
      | cons t₂ gs ihg =>
        have h2 : polyMul [t₁] (t₂ :: gs) =
            polyAdd (polyMul [t₁] [t₂]) (polyMul [t₁] gs) := by
          simp [polyMul, polyAdd]
        have h3 : polyMul (t₂ :: gs) h = polyAdd (polyMul [t₂] h) (polyMul gs h) := by
          simp [polyMul, polyAdd]
        rw [h2, h3, coeffInt_polyMul_add_left, coeffInt_polyMul_add_right, ihg]
        have hs2 : coeffInt (polyMul (polyMul [t₁] [t₂]) h) m =
            coeffInt (polyMul [t₁] (polyMul [t₂] h)) m := by
          clear ihg h2 h3
          induction h with
          | nil => simp [polyMul, coeffInt_nil]
          | cons t₃ hs' ihh =>
            have h4 : polyMul [t₂] (t₃ :: hs') =
                polyAdd (polyMul [t₂] [t₃]) (polyMul [t₂] hs') := by
              simp [polyMul, polyAdd]
            rw [coeffInt_polyMul_cons_right, h4, coeffInt_polyMul_add_right, ihh]
            have hss : coeffInt (polyMul (polyMul [t₁] [t₂]) [t₃]) m =
                coeffInt (polyMul [t₁] (polyMul [t₂] [t₃])) m := by
              have hl : polyMul [t₁] [t₂] = [(t₁.1 * t₂.1, expAdd t₁.2 t₂.2)] := rfl
              have hr : polyMul [t₂] [t₃] = [(t₂.1 * t₃.1, expAdd t₂.2 t₃.2)] := rfl
              rw [hl, hr, coeffInt_polyMul_single_single, coeffInt_polyMul_single_single,
                expAdd_assoc, Int.mul_assoc]
            omega
        omega
    omega

/-- Subtract exponent vector `a` from `m` if `a ≤ m` coordinatewise. -/
private def expSubRaw : List Nat → List Nat → Option (List Nat)
  | m, [] => some m
  | [], b :: bs => if b = 0 then expSubRaw [] bs else none
  | a :: as, b :: bs =>
    if b ≤ a then
      match expSubRaw as bs with
      | some r => some ((a - b) :: r)
      | none => none
    else none

private theorem expSubRaw_some_iff (m a v : List Nat) :
    expSubRaw m a = some v →
      (∀ k, getE a k ≤ getE m k ∧ getE v k = getE m k - getE a k) := by
  induction m generalizing a v with
  | nil =>
    induction a generalizing v with
    | nil =>
      intro h k
      simp only [expSubRaw, Option.some.injEq] at h
      subst h; simp [getE]
    | cons b bs ihb =>
      intro h k
      simp only [expSubRaw] at h
      by_cases hb : b = 0
      · simp only [hb, ↓reduceIte] at h
        have hv0 : v = [] := by
          clear ihb k
          induction bs with
          | nil =>
            simp only [expSubRaw, Option.some.injEq] at h
            exact h.symm
          | cons c cs ihc =>
            simp only [expSubRaw] at h
            by_cases hc : c = 0
            · simp only [hc, ↓reduceIte] at h
              exact ihc h
            · simp [hc] at h
        subst hv0
        have h' := ihb [] h
        cases k with
        | zero =>
          simp [getE, hb]
        | succ k' =>
          have hkv := h' k'
          simp only [getE] at hkv ⊢
          omega
      · simp [hb] at h
  | cons x xs ih =>
    cases a with
    | nil =>
      intro h k
      simp only [expSubRaw, Option.some.injEq] at h
      subst h
      simp [getE]
    | cons y ys =>
      intro h k
      simp only [expSubRaw] at h
      by_cases hle : y ≤ x
      · simp only [hle, ↓reduceIte] at h
        cases hsub : expSubRaw ys ys with
        | none =>
          cases hrec : expSubRaw xs ys with
          | none => simp [hrec] at h
          | some r =>
            simp only [hrec, Option.some.injEq] at h
            subst h
            have hr := ih ys r hrec
            cases k with
            | zero => simp [getE, hle]
            | succ k' => exact hr k'
        | some _ =>
          cases hrec : expSubRaw xs ys with
          | none => simp [hrec] at h
          | some r =>
            simp only [hrec, Option.some.injEq] at h
            subst h
            have hr := ih ys r hrec
            cases k with
            | zero => simp [getE, hle]
            | succ k' => exact hr k'
      · simp [hle] at h

private theorem expSubRaw_none_imp (m a : List Nat) (h : expSubRaw m a = none) :
    ∃ k, getE m k < getE a k := by
  induction m generalizing a with
  | nil =>
    induction a with
    | nil => simp [expSubRaw] at h
    | cons b bs ihb =>
      simp only [expSubRaw] at h
      by_cases hb : b = 0
      · simp only [hb, ↓reduceIte] at h
        obtain ⟨k, hk⟩ := ihb h
        exact ⟨k + 1, by simpa [getE] using hk⟩
      · exact ⟨0, by simp [getE]; omega⟩
  | cons x xs ih =>
    cases a with
    | nil => simp [expSubRaw] at h
    | cons y ys =>
      simp only [expSubRaw] at h
      by_cases hle : y ≤ x
      · simp only [hle, ↓reduceIte] at h
        cases hrec : expSubRaw xs ys with
        | none =>
          obtain ⟨k, hk⟩ := ih ys hrec
          exact ⟨k + 1, by simpa [getE] using hk⟩
        | some r => simp [hrec] at h
      · exact ⟨0, by simp [getE]; omega⟩

private theorem coeffInt_polyMul_single_right (f : Poly) (c : Int) (a m : List Nat) :
    coeffInt (polyMul f [(c, a)]) m =
      match expSubRaw m a with
      | none => 0
      | some v => c * coeffInt f v := by
  cases hsub : expSubRaw m a with
  | none =>
    obtain ⟨k₀, hk₀⟩ := expSubRaw_none_imp m a hsub
    induction f with
    | nil => rfl
    | cons t fs ih =>
      rw [coeffInt_polyMul_cons_left, coeffInt_polyMul_single_single, ih]
      have hne : expAdd t.2 a ≠ normExp m := by
        intro heq
        have h1 := congrArg (fun l => getE l k₀) heq
        rw [getE_expAdd, getE_normExp] at h1
        omega
      simp [hne]
  | some v =>
    have hv := expSubRaw_some_iff m a v hsub
    induction f with
    | nil => simp [polyMul, coeffInt_nil]
    | cons t fs ih =>
      dsimp only at ih ⊢
      rw [coeffInt_polyMul_cons_left, coeffInt_polyMul_single_single, coeffInt_cons, ih]
      have hiff : expAdd t.2 a = normExp m ↔ normExp t.2 = normExp v := by
        have hn : expAdd t.2 a = normExp (expAdd t.2 a) := (normExp_idem _).symm
        rw [hn, normExp_eq_iff, normExp_eq_iff]
        constructor
        · intro h k
          have hk := h k
          have hvk := hv k
          rw [getE_expAdd] at hk
          omega
        · intro h k
          have hk := h k
          have hvk := hv k
          rw [getE_expAdd]
          omega
      by_cases h : normExp t.2 = normExp v
      · have h' : expAdd t.2 a = normExp m := hiff.mpr h
        simp only [h, h', ↓reduceIte]
        rw [Int.mul_comm t.1 c, Int.mul_add]
      · have h' : expAdd t.2 a ≠ normExp m := fun hh => h (hiff.mp hh)
        simp only [h, h', ↓reduceIte, Int.zero_add]

private theorem polyModEq_refl (p : Nat) (f : Poly) : PolyModEq p f f := by
  intro m; simp

private theorem polyModEq_trans (p : Nat) (f g h : Poly)
    (h1 : PolyModEq p f g) (h2 : PolyModEq p g h) : PolyModEq p f h := by
  intro m
  obtain ⟨k₁, hk₁⟩ := h1 m
  obtain ⟨k₂, hk₂⟩ := h2 m
  exact ⟨k₁ + k₂, by rw [Int.mul_add]; omega⟩

private theorem polyModEq_of_eq (p : Nat) (f g : Poly)
    (h : ∀ m, coeffInt f m = coeffInt g m) : PolyModEq p f g := by
  intro m
  rw [h m, Int.sub_self]
  exact ⟨0, by simp⟩

private theorem polyModEq_add (p : Nat) (f₁ f₂ g₁ g₂ : Poly)
    (hf : PolyModEq p f₁ f₂) (hg : PolyModEq p g₁ g₂) :
    PolyModEq p (polyAdd f₁ g₁) (polyAdd f₂ g₂) := by
  intro m
  rw [coeffInt_polyAdd, coeffInt_polyAdd]
  obtain ⟨k₁, hk₁⟩ := hf m
  obtain ⟨k₂, hk₂⟩ := hg m
  exact ⟨k₁ + k₂, by rw [Int.mul_add]; omega⟩

private theorem polyModEq_mul_left (p : Nat) (f₁ f₂ g : Poly)
    (hf : PolyModEq p f₁ f₂) : PolyModEq p (polyMul f₁ g) (polyMul f₂ g) := by
  induction g with
  | nil =>
    intro m
    have h1 : coeffInt (polyMul f₁ []) m = 0 := by
      rw [coeffInt_polyMul_comm]; rfl
    have h2 : coeffInt (polyMul f₂ []) m = 0 := by
      rw [coeffInt_polyMul_comm]; rfl
    rw [h1, h2]; simp
  | cons t gs ih =>
    intro m
    rw [coeffInt_polyMul_cons_right f₁, coeffInt_polyMul_cons_right f₂]
    obtain ⟨k₂, hk₂⟩ := ih m
    have hsingle : (p : Int) ∣ (coeffInt (polyMul f₁ [t]) m - coeffInt (polyMul f₂ [t]) m) := by
      rw [coeffInt_polyMul_single_right, coeffInt_polyMul_single_right]
      cases expSubRaw m t.2 with
      | none => simp
      | some v =>
        obtain ⟨k₁, hk₁⟩ := hf v
        refine ⟨t.1 * k₁, ?_⟩
        have hsub : t.1 * coeffInt f₁ v - t.1 * coeffInt f₂ v =
            t.1 * (coeffInt f₁ v - coeffInt f₂ v) := (Int.mul_sub t.1 _ _).symm
        rw [hsub, hk₁, ← Int.mul_assoc, Int.mul_comm t.1 (p : Int), Int.mul_assoc]
    obtain ⟨k₁, hk₁⟩ := hsingle
    exact ⟨k₁ + k₂, by rw [Int.mul_add]; omega⟩

private theorem polyModEq_mul_right (p : Nat) (f g₁ g₂ : Poly)
    (hg : PolyModEq p g₁ g₂) : PolyModEq p (polyMul f g₁) (polyMul f g₂) := by
  intro m
  rw [coeffInt_polyMul_comm f g₁, coeffInt_polyMul_comm f g₂]
  exact polyModEq_mul_left p g₁ g₂ f hg m

/-! ## Section 3: The `c₁`-Dual Derivation `D` and Leibniz Rule -/

private def derivStep (m : List Nat) (k : Nat) : List Nat :=
  match k with
  | 0 => normExp (decExpRaw m 0)
  | j + 1 => normExp (incExpRaw (decExpRaw m (j + 1)) j)

private def derivCoordCoeff (m u : List Nat) (k : Nat) : Int :=
  if getE m k = 0 then 0
  else if derivStep m k = normExp u then Int.ofNat (getE m k) else 0

private def sumFrom (F : Nat → Int) (start : Nat) : Nat → Int
  | 0 => 0
  | len + 1 => F start + sumFrom F (start + 1) len

private theorem sumFrom_zero_of_all_zero (F : Nat → Int) (start len : Nat)
    (h : ∀ j, start ≤ j → j < start + len → F j = 0) :
    sumFrom F start len = 0 := by
  induction len generalizing start with
  | zero => rfl
  | succ len' ih =>
    simp only [sumFrom]
    have h0 : F start = 0 := h start (Nat.le_refl _) (by omega)
    have hr : sumFrom F (start + 1) len' = 0 :=
      ih (start + 1) (fun j hj1 hj2 => h j (by omega) (by omega))
    omega

private theorem sumFrom_extend (F : Nat → Int) (start len extra : Nat)
    (h : ∀ j, start + len ≤ j → F j = 0) :
    sumFrom F start (len + extra) = sumFrom F start len := by
  induction len generalizing start with
  | zero =>
    simp only [Nat.zero_add, sumFrom]
    exact sumFrom_zero_of_all_zero F start extra (fun j hj1 _ => h j (by omega))
  | succ len' ih =>
    have hstep : len' + 1 + extra = (len' + extra) + 1 := by omega
    rw [hstep]
    simp only [sumFrom]
    rw [ih (start + 1) (fun j hj => h j (by omega))]

private theorem sumFrom_add (F G : Nat → Int) (start len : Nat) :
    sumFrom (fun k => F k + G k) start len = sumFrom F start len + sumFrom G start len := by
  induction len generalizing start with
  | zero => simp [sumFrom]
  | succ len' ih =>
    simp only [sumFrom, ih]
    omega

private theorem sumFrom_congr (F G : Nat → Int) (start len : Nat)
    (h : ∀ k, start ≤ k → k < start + len → F k = G k) :
    sumFrom F start len = sumFrom G start len := by
  induction len generalizing start with
  | zero => rfl
  | succ len' ih =>
    simp only [sumFrom]
    rw [h start (Nat.le_refl _) (by omega),
      ih (start + 1) (fun k hk1 hk2 => h k (by omega) (by omega))]

private theorem coeffInt_derivMonomAux (m : List Nat) (i : Nat) (rest : List Nat)
    (hrest : ∀ j, getE rest j = getE m (i + j)) (u : List Nat) :
    coeffInt (derivMonomAux m i rest) u = sumFrom (derivCoordCoeff m u) i rest.length := by
  induction rest generalizing i with
  | nil => rfl
  | cons e xs ih =>
    have he : e = getE m i := by
      have := hrest 0
      simpa [getE] using this
    have hxs : ∀ j, getE xs j = getE m ((i + 1) + j) := by
      intro j
      have := hrest (j + 1)
      simpa [getE, Nat.add_assoc, Nat.add_comm 1 j] using this
    simp only [List.length_cons, sumFrom]
    cases i with
    | zero =>
      simp only [derivMonomAux, coeffInt_append, ih 1 hxs, derivCoordCoeff, derivStep, he]
      by_cases hz : getE m 0 = 0
      · simp [hz, coeffInt_nil]
      · simp [hz, coeffInt_cons, coeffInt_nil, normExp_idem]; rfl
    | succ j =>
      simp only [derivMonomAux, coeffInt_append, ih (j + 2) hxs, derivCoordCoeff, derivStep, he]
      by_cases hz : getE m (j + 1) = 0
      · simp [hz, coeffInt_nil]
      · simp [hz, coeffInt_cons, coeffInt_nil, normExp_idem]; rfl

private theorem coeffInt_derivMonom (m u : List Nat) (N : Nat) (hN : (normExp m).length ≤ N) :
    coeffInt (derivMonom m) u = sumFrom (derivCoordCoeff m u) 0 N := by
  have hcm : coeffInt (derivMonom m) u =
      sumFrom (derivCoordCoeff (normExp m) u) 0 (normExp m).length := by
    simp only [derivMonom]
    exact coeffInt_derivMonomAux (normExp m) 0 (normExp m) (fun j => by simp) u
  rw [hcm]
  have hext : sumFrom (derivCoordCoeff (normExp m) u) 0 N =
      sumFrom (derivCoordCoeff (normExp m) u) 0 (normExp m).length := by
    have hsplit : N = (normExp m).length + (N - (normExp m).length) := by omega
    rw [hsplit]
    apply sumFrom_extend
    intro j hj
    simp only [derivCoordCoeff]
    have h0 : getE (normExp m) j = 0 := getE_eq_zero_of_ge_length (normExp m) j (by omega)
    simp [h0]
  rw [← hext]
  apply sumFrom_congr
  intro k _ _
  simp only [derivCoordCoeff, getE_normExp]
  have hstep : derivStep (normExp m) k = derivStep m k := by
    cases k with
    | zero =>
      simp only [derivStep]
      rw [normExp_eq_iff]
      intro j; simp [getE_decExpRaw, getE_normExp]
    | succ r =>
      simp only [derivStep]
      rw [normExp_eq_iff]
      intro j; simp [getE_incExpRaw, getE_decExpRaw, getE_normExp]
  rw [hstep]

private theorem coeffInt_polyMul_derivMonomAux_single (m m₂ : List Nat) (i : Nat) (rest : List Nat)
    (hrest : ∀ j, getE rest j = getE m (i + j)) (u : List Nat) :
    coeffInt (polyMul (derivMonomAux m i rest) [(1, m₂)]) u =
      sumFrom (fun k =>
        if getE m k = 0 then 0
        else if expAdd (derivStep m k) m₂ = normExp u then Int.ofNat (getE m k) else 0)
        i rest.length := by
  induction rest generalizing i with
  | nil => rfl
  | cons e xs ih =>
    have he : e = getE m i := by
      have := hrest 0
      simpa [getE] using this
    have hxs : ∀ j, getE xs j = getE m ((i + 1) + j) := by
      intro j
      have := hrest (j + 1)
      simpa [getE, Nat.add_assoc, Nat.add_comm 1 j] using this
    simp only [List.length_cons, sumFrom]
    cases i with
    | zero =>
      have happ : polyMul (derivMonomAux m 0 (e :: xs)) [(1, m₂)] =
          polyAdd
            (polyMul (if e = 0 then [] else [(Int.ofNat e, normExp (decExpRaw m 0))]) [(1, m₂)])
            (polyMul (derivMonomAux m 1 xs) [(1, m₂)]) := by
        simp only [derivMonomAux, polyMul, polyAdd, List.flatMap_append]
      rw [happ, coeffInt_polyAdd, ih 1 hxs, he]
      by_cases hz : getE m 0 = 0
      · simp [hz, polyMul, coeffInt_nil]
      · simp [hz, coeffInt_polyMul_single_single, derivStep]; rfl
    | succ j =>
      have happ : polyMul (derivMonomAux m (j + 1) (e :: xs)) [(1, m₂)] =
          polyAdd
            (polyMul (if e = 0 then [] else
              [(Int.ofNat e, normExp (incExpRaw (decExpRaw m (j + 1)) j))]) [(1, m₂)])
            (polyMul (derivMonomAux m (j + 2) xs) [(1, m₂)]) := by
        simp only [derivMonomAux, polyMul, polyAdd, List.flatMap_append]
      rw [happ, coeffInt_polyAdd, ih (j + 2) hxs, he]
      by_cases hz : getE m (j + 1) = 0
      · simp [hz, polyMul, coeffInt_nil]
      · simp [hz, coeffInt_polyMul_single_single, derivStep]; rfl

private theorem coeffInt_polyMul_derivMonom_single (m₁ m₂ u : List Nat) (N : Nat)
    (hN : (normExp m₁).length ≤ N) :
    coeffInt (polyMul (derivMonom m₁) [(1, m₂)]) u =
      sumFrom (fun k =>
        if getE m₁ k = 0 then 0
        else if expAdd (derivStep m₁ k) m₂ = normExp u then Int.ofNat (getE m₁ k) else 0)
        0 N := by
  have hcm : coeffInt (polyMul (derivMonom m₁) [(1, m₂)]) u =
      sumFrom (fun k =>
        if getE (normExp m₁) k = 0 then 0
        else if expAdd (derivStep (normExp m₁) k) m₂ = normExp u then
          Int.ofNat (getE (normExp m₁) k) else 0) 0 (normExp m₁).length := by
    simp only [derivMonom]
    exact coeffInt_polyMul_derivMonomAux_single (normExp m₁) m₂ 0 (normExp m₁)
      (fun j => by simp) u
  rw [hcm]
  have hext :
      sumFrom (fun k =>
        if getE (normExp m₁) k = 0 then 0
        else if expAdd (derivStep (normExp m₁) k) m₂ = normExp u then
          Int.ofNat (getE (normExp m₁) k) else 0) 0 N =
      sumFrom (fun k =>
        if getE (normExp m₁) k = 0 then 0
        else if expAdd (derivStep (normExp m₁) k) m₂ = normExp u then
          Int.ofNat (getE (normExp m₁) k) else 0) 0 (normExp m₁).length := by
    have hsplit : N = (normExp m₁).length + (N - (normExp m₁).length) := by omega
    rw [hsplit]
    apply sumFrom_extend
    intro j hj
    have h0 : getE (normExp m₁) j = 0 := getE_eq_zero_of_ge_length (normExp m₁) j (by omega)
    simp [h0]
  rw [← hext]
  apply sumFrom_congr
  intro k _ _
  have hstep : derivStep (normExp m₁) k = derivStep m₁ k := by
    cases k with
    | zero =>
      simp only [derivStep]
      rw [normExp_eq_iff]
      intro j; simp [getE_decExpRaw, getE_normExp]
    | succ r =>
      simp only [derivStep]
      rw [normExp_eq_iff]
      intro j; simp [getE_incExpRaw, getE_decExpRaw, getE_normExp]
  simp only [getE_normExp, hstep]

private theorem expAdd_derivStep_left (m₁ m₂ : List Nat) (k : Nat) (hk : getE m₁ k ≠ 0) :
    expAdd (derivStep m₁ k) m₂ = derivStep (expAdd m₁ m₂) k := by
  have h : normExp (expAdd (derivStep m₁ k) m₂) = normExp (derivStep (expAdd m₁ m₂) k) := by
    rw [normExp_eq_iff]
    intro j
    cases k with
    | zero =>
      simp only [derivStep, getE_expAdd, getE_normExp, getE_decExpRaw]
      by_cases hj : j = 0
      · subst hj; simp only [↓reduceIte]; omega
      · simp [hj]
    | succ r =>
      simp only [derivStep, getE_expAdd, getE_normExp, getE_incExpRaw, getE_decExpRaw]
      by_cases hj1 : j = r
      · rw [hj1]
        have hne : r ≠ r + 1 := by omega
        simp only [↓reduceIte, hne]; omega
      · by_cases hj2 : j = r + 1
        · rw [hj2]
          have hne : r + 1 ≠ r := by omega
          simp only [hne, ↓reduceIte]; omega
        · simp [hj1, hj2]
  have hl : normExp (expAdd (derivStep m₁ k) m₂) = expAdd (derivStep m₁ k) m₂ := normExp_idem _
  have hr : normExp (derivStep (expAdd m₁ m₂) k) = derivStep (expAdd m₁ m₂) k := by
    cases k <;> exact normExp_idem _
  rw [hl, hr] at h
  exact h

private theorem derivMonom_expAdd (m₁ m₂ u : List Nat) :
    coeffInt (derivMonom (expAdd m₁ m₂)) u =
      coeffInt (polyMul (derivMonom m₁) [(1, m₂)]) u +
      coeffInt (polyMul [(1, m₁)] (derivMonom m₂)) u := by
  let N := (normExp (expAdd m₁ m₂)).length + (normExp m₁).length + (normExp m₂).length
  rw [coeffInt_derivMonom (expAdd m₁ m₂) u N (by omega),
    coeffInt_polyMul_derivMonom_single m₁ m₂ u N (by omega),
    coeffInt_polyMul_comm [(1, m₁)] (derivMonom m₂),
    coeffInt_polyMul_derivMonom_single m₂ m₁ u N (by omega),
    ← sumFrom_add]
  apply sumFrom_congr
  intro k _ _
  simp only [derivCoordCoeff, getE_expAdd]
  by_cases h1 : getE m₁ k = 0 <;> by_cases h2 : getE m₂ k = 0
  · simp [h1, h2]
  · have hst : expAdd (derivStep m₂ k) m₁ = derivStep (expAdd m₁ m₂) k := by
      rw [expAdd_derivStep_left m₂ m₁ k h2, expAdd_comm]
    simp [h1, h2, hst]
  · have hst : expAdd (derivStep m₁ k) m₂ = derivStep (expAdd m₁ m₂) k :=
      expAdd_derivStep_left m₁ m₂ k h1
    simp [h1, h2, hst]
  · have hpos : getE m₁ k + getE m₂ k ≠ 0 := by omega
    have hst1 : expAdd (derivStep m₁ k) m₂ = derivStep (expAdd m₁ m₂) k :=
      expAdd_derivStep_left m₁ m₂ k h1
    have hst2 : expAdd (derivStep m₂ k) m₁ = derivStep (expAdd m₁ m₂) k := by
      rw [expAdd_derivStep_left m₂ m₁ k h2, expAdd_comm]
    simp only [h1, h2, hpos, hst1, hst2, ↓reduceIte]
    by_cases heq : derivStep (expAdd m₁ m₂) k = normExp u
    · simp only [heq, ↓reduceIte]
      exact Int.natCast_add (getE m₁ k) (getE m₂ k)
    · simp [heq]

private theorem coeffInt_derivD_nil (u : List Nat) : coeffInt (derivD []) u = 0 := rfl

private theorem coeffInt_derivD_cons (t : Int × List Nat) (fs : Poly) (u : List Nat) :
    coeffInt (derivD (t :: fs)) u =
      t.1 * coeffInt (derivMonom t.2) u + coeffInt (derivD fs) u := by
  simp only [derivD, List.flatMap_cons, coeffInt_append, coeffInt_polyScale]

private theorem coeffInt_derivD_add (f g : Poly) (u : List Nat) :
    coeffInt (derivD (polyAdd f g)) u = coeffInt (derivD f) u + coeffInt (derivD g) u := by
  simp only [derivD, polyAdd, List.flatMap_append, coeffInt_append]

private theorem coeffInt_derivD_scale (c : Int) (f : Poly) (u : List Nat) :
    coeffInt (derivD (polyScale c f)) u = c * coeffInt (derivD f) u := by
  induction f with
  | nil => simp [polyScale, derivD, coeffInt_nil]
  | cons t fs ih =>
    simp only [polyScale, List.map_cons]
    rw [coeffInt_derivD_cons, coeffInt_derivD_cons]
    have ih' : coeffInt (derivD (polyScale c fs)) u = c * coeffInt (derivD fs) u := ih
    simp only [polyScale] at ih'
    rw [ih', Int.mul_assoc, Int.mul_add]

private theorem coeffInt_derivD_mul (f g : Poly) (u : List Nat) :
    coeffInt (derivD (polyMul f g)) u =
      coeffInt (polyMul (derivD f) g) u + coeffInt (polyMul f (derivD g)) u := by
  induction f with
  | nil =>
    simp only [polyMul, derivD, List.flatMap_nil, coeffInt_nil]
    have h0 : coeffInt (polyMul [] (derivD g)) u = 0 := rfl
    omega
  | cons t₁ fs ihf =>
    have h1 : polyMul (t₁ :: fs) g = polyAdd (polyMul [t₁] g) (polyMul fs g) := by
      simp [polyMul, polyAdd]
    have h2 : derivD (t₁ :: fs) = polyAdd (polyScale t₁.1 (derivMonom t₁.2)) (derivD fs) := rfl
    rw [h1, coeffInt_derivD_add, ihf, h2, coeffInt_polyMul_add_left, coeffInt_polyMul_cons_left]
    have hsingle : coeffInt (derivD (polyMul [t₁] g)) u =
        coeffInt (polyMul (polyScale t₁.1 (derivMonom t₁.2)) g) u +
        coeffInt (polyMul [t₁] (derivD g)) u := by
      clear ihf h1 h2
      induction g with
      | nil =>
        have h0 : coeffInt (polyMul (polyScale t₁.1 (derivMonom t₁.2)) []) u = 0 := by
          rw [coeffInt_polyMul_comm]; rfl
        have hL : coeffInt (derivD (polyMul [t₁] [])) u = 0 := rfl
        have hR : coeffInt (polyMul [t₁] (derivD [])) u = 0 := rfl
        omega
      | cons t₂ gs ihg =>
        have h3 : polyMul [t₁] (t₂ :: gs) =
            polyAdd (polyMul [t₁] [t₂]) (polyMul [t₁] gs) := by
          simp [polyMul, polyAdd]
        have h4 : derivD (t₂ :: gs) =
            polyAdd (polyScale t₂.1 (derivMonom t₂.2)) (derivD gs) := rfl
        rw [h3, coeffInt_derivD_add, ihg, coeffInt_polyMul_cons_right, h4,
          coeffInt_polyMul_add_right]
        have hss : coeffInt (derivD (polyMul [t₁] [t₂])) u =
            coeffInt (polyMul (polyScale t₁.1 (derivMonom t₁.2)) [t₂]) u +
            coeffInt (polyMul [t₁] (polyScale t₂.1 (derivMonom t₂.2))) u := by
          have hL : coeffInt (derivD (polyMul [t₁] [t₂])) u =
              (t₁.1 * t₂.1) * coeffInt (derivMonom (expAdd t₁.2 t₂.2)) u := by
            simp only [polyMul, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
              List.append_nil, coeffInt_derivD_cons, coeffInt_derivD_nil]
            omega
          have hR1 : coeffInt (polyMul (polyScale t₁.1 (derivMonom t₁.2)) [t₂]) u =
              (t₁.1 * t₂.1) * coeffInt (polyMul (derivMonom t₁.2) [(1, t₂.2)]) u := by
            rw [coeffInt_polyMul_scale_left]
            have hs2 : [t₂] = polyScale t₂.1 [(1, t₂.2)] := by
              simp [polyScale, Int.mul_one]
            rw [hs2, coeffInt_polyMul_scale_right, ← Int.mul_assoc]
          have hR2 : coeffInt (polyMul [t₁] (polyScale t₂.1 (derivMonom t₂.2))) u =
              (t₁.1 * t₂.1) * coeffInt (polyMul [(1, t₁.2)] (derivMonom t₂.2)) u := by
            rw [coeffInt_polyMul_scale_right]
            have hs1 : [t₁] = polyScale t₁.1 [(1, t₁.2)] := by
              simp [polyScale, Int.mul_one]
            rw [hs1, coeffInt_polyMul_scale_left, ← Int.mul_assoc, Int.mul_comm t₂.1 t₁.1]
          rw [hL, hR1, hR2, derivMonom_expAdd, Int.mul_add]
        omega
    omega

private theorem coeffInt_polyMul_congr_right (f g₁ g₂ : Poly)
    (hg : ∀ u, coeffInt g₁ u = coeffInt g₂ u) (m : List Nat) :
    coeffInt (polyMul f g₁) m = coeffInt (polyMul f g₂) m := by
  induction f generalizing m with
  | nil => simp [polyMul, coeffInt_nil]
  | cons t fs ih =>
    rw [coeffInt_polyMul_cons_left t fs g₁, coeffInt_polyMul_cons_left t fs g₂, ih,
      coeffInt_polyMul_comm [t] g₁, coeffInt_polyMul_comm [t] g₂,
      coeffInt_polyMul_single_right, coeffInt_polyMul_single_right]
    cases expSubRaw m t.2 with
    | none => rfl
    | some v => dsimp only; rw [hg v]

private theorem coeffInt_polyMul_congr_left (f₁ f₂ g : Poly)
    (hf : ∀ u, coeffInt f₁ u = coeffInt f₂ u) (m : List Nat) :
    coeffInt (polyMul f₁ g) m = coeffInt (polyMul f₂ g) m := by
  rw [coeffInt_polyMul_comm f₁ g, coeffInt_polyMul_comm f₂ g]
  exact coeffInt_polyMul_congr_right g f₁ f₂ hf m

private theorem coeffInt_derivD_var1 (u : List Nat) :
    coeffInt (derivD (polyVar 1)) u = coeffInt (polyConst 1) u := by
  have hdv : derivD (polyVar 1) = polyConst 1 := rfl
  rw [hdv]

private theorem coeffInt_derivD_var_succ2 (n : Nat) (u : List Nat) :
    coeffInt (derivD (polyVar (n + 2))) u = coeffInt (polyVar (n + 1)) u := by
  change coeffInt (derivD [(1, varExp (n + 2))]) u = coeffInt (polyVar (n + 1)) u
  rw [coeffInt_derivD_cons, coeffInt_derivD_nil, Int.add_zero, Int.one_mul]
  let m := varExp (n + 2)
  have hlen : (normExp m).length ≤ n + 2 := by
    have hnorm : normExp m = m := by
      have haux : ∀ r : Nat, normExp (List.replicate r 0 ++ [1]) = List.replicate r 0 ++ [1] := by
        intro r
        induction r with
        | zero => rfl
        | succ r' ihr =>
          simp only [List.replicate, List.cons_append, normExp, ihr]
          have hne : List.replicate r' 0 ++ [1] ≠ [] := by simp
          simp [hne]
      exact haux (n + 1)
    rw [hnorm]
    simp [m, varExp]
  rw [coeffInt_derivMonom m u (n + 2) hlen]
  have hsplit : ∀ k : Nat, derivCoordCoeff m u k =
      if k = n + 1 then (if normExp (varExp (n + 1)) = normExp u then 1 else 0) else 0 := by
    intro k
    simp only [derivCoordCoeff, m, getE_varExp]
    by_cases hk : k = n + 1
    · subst hk
      have hstep : derivStep (varExp (n + 2)) (n + 1) = normExp (varExp (n + 1)) := by
        simp only [derivStep]
        rw [normExp_eq_iff]
        intro j
        simp only [getE_incExpRaw, getE_decExpRaw, getE_varExp]
        by_cases hj1 : j = n
        · rw [hj1]
          have hne1 : n ≠ n + 1 := by omega
          have hne2 : n + 2 ≠ n + 1 := by omega
          simp only [↓reduceIte, hne1, hne2]
        · by_cases hj2 : j = n + 1
          · rw [hj2]
            have hne1 : n + 1 ≠ n := by omega
            have hne2 : n + 1 ≠ n + 2 := by omega
            simp only [hne1, ↓reduceIte, hne2]
          · have hne1 : n + 2 ≠ j + 1 := by omega
            have hne2 : n + 1 ≠ j + 1 := by omega
            simp only [hj1, hj2, hne1, hne2, ↓reduceIte]
      simp [hstep]
    · have hne : n + 2 ≠ k + 1 := by omega
      simp [hk, hne]
  have hsum : ∀ (start len : Nat) (val : Int),
      sumFrom (fun k => if k = n + 1 then val else 0) start len =
        if start ≤ n + 1 ∧ n + 1 < start + len then val else 0 := by
    intro start len val
    induction len generalizing start with
    | zero =>
      simp only [sumFrom, Nat.add_zero]
      have : ¬ (start ≤ n + 1 ∧ n + 1 < start) := by omega
      simp [this]
    | succ len' ih =>
      simp only [sumFrom, ih]
      by_cases h0 : start = n + 1
      · subst h0
        have h1 : ¬ (n + 1 + 1 ≤ n + 1 ∧ n + 1 < n + 1 + 1 + len') := by omega
        have h2 : n + 1 ≤ n + 1 ∧ n + 1 < n + 1 + (len' + 1) := by omega
        simp only [↓reduceIte, h1, h2, Int.add_zero, and_self]
      · by_cases hin : start + 1 ≤ n + 1 ∧ n + 1 < start + 1 + len'
        · have h2 : start ≤ n + 1 ∧ n + 1 < start + (len' + 1) := by omega
          simp only [h0, hin, h2, ↓reduceIte, Int.zero_add]
        · have h2 : ¬ (start ≤ n + 1 ∧ n + 1 < start + (len' + 1)) := by omega
          simp only [h0, hin, h2, ↓reduceIte, Int.add_zero]
  rw [sumFrom_congr _ _ 0 (n + 2) (fun k _ _ => hsplit k), hsum]
  have hin : 0 ≤ n + 1 ∧ n + 1 < 0 + (n + 2) := by omega
  simp [hin, coeffInt_polyVar]

private theorem coeffInt_derivD_polyPow (f : Poly) (k : Nat) (u : List Nat) :
    coeffInt (derivD (polyPow f (k + 1))) u =
      Int.ofNat (k + 1) * coeffInt (polyMul (derivD f) (polyPow f k)) u := by
  induction k generalizing u with
  | zero =>
    simp only [polyPow]
    rw [coeffInt_derivD_mul]
    have h0 : coeffInt (polyMul f (derivD (polyConst 1))) u = 0 := by
      have hnil : derivD (polyConst 1) = [] := rfl
      rw [hnil, coeffInt_polyMul_comm]; rfl
    rw [h0, Int.add_zero]
    exact (Int.one_mul _).symm
  | succ k' ih =>
    have hp : polyPow f (k' + 2) = polyMul f (polyPow f (k' + 1)) := rfl
    rw [hp, coeffInt_derivD_mul]
    have hmul : coeffInt (polyMul f (derivD (polyPow f (k' + 1)))) u =
        Int.ofNat (k' + 1) * coeffInt (polyMul (derivD f) (polyPow f (k' + 1))) u := by
      have hEq : coeffInt (polyMul f (derivD (polyPow f (k' + 1)))) u =
          coeffInt (polyMul f (polyScale (Int.ofNat (k' + 1))
            (polyMul (derivD f) (polyPow f k')))) u :=
        coeffInt_polyMul_congr_right f _ _ (fun m => by rw [ih m, coeffInt_polyScale]) u
      rw [hEq, coeffInt_polyMul_scale_right, ← coeffInt_polyMul_assoc,
        coeffInt_polyMul_congr_left _ _ _ (coeffInt_polyMul_comm f (derivD f)) u,
        coeffInt_polyMul_assoc]
      rfl
    rw [hmul]
    let X := coeffInt (polyMul (derivD f) (polyPow f (k' + 1))) u
    have hadd : (1 : Int) * X + Int.ofNat (k' + 1) * X = (1 + Int.ofNat (k' + 1)) * X :=
      (Int.add_mul 1 (Int.ofNat (k' + 1)) X).symm
    rw [Int.one_mul] at hadd
    change X + Int.ofNat (k' + 1) * X = Int.ofNat (k' + 2) * X
    rw [hadd]
    have hc : (1 : Int) + Int.ofNat (k' + 1) = Int.ofNat (k' + 2) := by
      have h1 : (1 : Int) + Int.ofNat (k' + 1) = Int.ofNat (1 + (k' + 1)) :=
        (Int.natCast_add 1 (k' + 1)).symm
      rw [h1]
      congr 1
      omega
    rw [hc]

private theorem coeffInt_polyPow_var1 (k : Nat) (m : List Nat) :
    coeffInt (polyPow (polyVar 1) k) m = if normExp [k] = normExp m then 1 else 0 := by
  induction k generalizing m with
  | zero =>
    simp only [polyPow, coeffInt_polyConst]
    have h0 : normExp [0] = [] := rfl
    rw [h0]
    by_cases h : normExp m = []
    · simp [h]
    · have h' : [] ≠ normExp m := Ne.symm h
      simp [h, h']
  | succ k' ih =>
    change coeffInt (polyMul [(1, varExp 1)] (polyPow (polyVar 1) k')) m =
      if normExp [k' + 1] = normExp m then 1 else 0
    rw [coeffInt_polyMul_comm, coeffInt_polyMul_single_right]
    cases hsub : expSubRaw m (varExp 1) with
    | none =>
      obtain ⟨j, hj⟩ := expSubRaw_none_imp m (varExp 1) hsub
      have hj0 : j = 0 := by
        cases j with
        | zero => rfl
        | succ j' =>
          simp [varExp, getE] at hj
      subst hj0
      have hm0 : getE m 0 = 0 := by
        simp [varExp, getE] at hj
        omega
      have hne : normExp [k' + 1] ≠ normExp m := by
        intro heq
        have h0 := congrArg (fun l => getE l 0) heq
        rw [getE_normExp, getE_normExp] at h0
        simp [getE] at h0
        omega
      simp [hne]
    | some v =>
      have hv := expSubRaw_some_iff m (varExp 1) v hsub
      dsimp only
      rw [Int.one_mul, ih v]
      have hiff : normExp [k'] = normExp v ↔ normExp [k' + 1] = normExp m := by
        rw [normExp_eq_iff, normExp_eq_iff]
        constructor
        · intro h j
          have hj := h j
          have hvj := hv j
          cases j with
          | zero =>
            simp only [getE_varExp, ↓reduceIte, getE] at hj hvj ⊢
            omega
          | succ j' =>
            have hne : (1 : Nat) ≠ j' + 1 + 1 := by omega
            simp only [getE_varExp, hne, ↓reduceIte, getE] at hj hvj ⊢
            omega
        · intro h j
          have hj := h j
          have hvj := hv j
          cases j with
          | zero =>
            simp only [getE_varExp, ↓reduceIte, getE] at hj hvj ⊢
            omega
          | succ j' =>
            have hne : (1 : Nat) ≠ j' + 1 + 1 := by omega
            simp only [getE_varExp, hne, ↓reduceIte, getE] at hj hvj ⊢
            omega
      by_cases h : normExp [k'] = normExp v
      · simp [h, hiff.mp h]
      · have h' : normExp [k' + 1] ≠ normExp m := fun hh => h (hiff.mpr hh)
        simp [h, h']

private theorem inMSU_polyPow_self (p : Nat) (hp : 2 ≤ p) (f : Poly) :
    InMSU p (polyPow f p) := by
  intro m
  rw [coeffInt_nil, Int.sub_zero]
  have hp1 : p = (p - 1) + 1 := by omega
  rw [hp1, coeffInt_derivD_polyPow]
  exact ⟨coeffInt (polyMul (derivD f) (polyPow f (p - 1))) m, rfl⟩

private theorem not_inMSU_var1_pow (p k : Nat) (hk1 : 1 ≤ k) (hkp : k < p) :
    ¬ InMSU p (polyPow (polyVar 1) k) := by
  intro hmsu
  have hdiv0 := hmsu [k - 1]
  rw [coeffInt_nil, Int.sub_zero] at hdiv0
  have hk1' : k = (k - 1) + 1 := by omega
  have hdiv : (p : Int) ∣ Int.ofNat ((k - 1) + 1) *
      coeffInt (polyMul (derivD (polyVar 1)) (polyPow (polyVar 1) (k - 1))) [k - 1] := by
    rw [← coeffInt_derivD_polyPow, ← hk1']
    exact hdiv0
  have hmul : coeffInt (polyMul (derivD (polyVar 1)) (polyPow (polyVar 1) (k - 1))) [k - 1] = 1 := by
    have h1 : ∀ u, coeffInt (derivD (polyVar 1)) u = coeffInt (polyConst 1) u := coeffInt_derivD_var1
    have h2 : coeffInt (polyMul (derivD (polyVar 1)) (polyPow (polyVar 1) (k - 1))) [k - 1] =
        coeffInt (polyMul (polyConst 1) (polyPow (polyVar 1) (k - 1))) [k - 1] := by
      have hgen : ∀ g u, coeffInt (polyMul (derivD (polyVar 1)) g) u =
          coeffInt (polyMul (polyConst 1) g) u := by
        intro g
        induction g with
        | nil => intro u; rw [coeffInt_polyMul_comm, coeffInt_polyMul_comm (polyConst 1)]; rfl
        | cons t gs ihg =>
          intro u
          rw [coeffInt_polyMul_cons_right (derivD (polyVar 1)),
            coeffInt_polyMul_cons_right (polyConst 1), ihg,
            coeffInt_polyMul_single_right, coeffInt_polyMul_single_right]
          cases expSubRaw u t.2 with
          | none => rfl
          | some v => dsimp only; rw [h1 v]
      exact hgen _ _
    rw [h2, coeffInt_polyMul_const_left, coeffInt_polyPow_var1]
    simp
  rw [hmul, Int.mul_one, ← hk1'] at hdiv
  obtain ⟨q, hq⟩ := hdiv
  have hq' : (k : Int) = (p : Int) * q := hq
  have hq_nonneg : 0 ≤ q := by
    by_cases hneg : 0 ≤ q
    · exact hneg
    · have hqle : q ≤ -1 := by omega
      have hmul_le : (p : Int) * q ≤ (p : Int) * (-1) := Int.mul_le_mul_of_nonneg_left hqle (by omega)
      omega
  have hq_pos : 1 ≤ q := by
    by_cases h0 : 1 ≤ q
    · exact h0
    · have : q = 0 := by omega
      subst this
      simp at hq
      omega
  have hge : (p : Int) * 1 ≤ (p : Int) * q := Int.mul_le_mul_of_nonneg_left hq_pos (by omega)
  omega

/-! ## Section 4: Integral Shift-Invariant Generators `U_n` -/

private theorem fallFact_step (n k : Nat) (hk : k + 1 ≤ n) :
    fallFact n (k + 1) * (k + 1) = fallFact n k := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [fallFact]
    by_cases h1 : m + 1 ≤ k + 1
    · have heq : m + 1 = k + 1 := by omega
      have h2 : ¬ (m + 1 ≤ k) := by omega
      have h3 : fallFact m k = 1 := by
        have haux : ∀ a b : Nat, a ≤ b → fallFact a b = 1 := by
          intro a b hab
          induction a with
          | zero => rfl
          | succ a' iha =>
            simp only [fallFact]
            have : a' + 1 ≤ b := by omega
            simp [this]
        exact haux m k (by omega)
      simp only [h1, h2, h3, ↓reduceIte, Nat.one_mul, Nat.mul_one]
      exact heq.symm
    · have h2 : ¬ (m + 1 ≤ k) := by omega
      simp only [h1, h2, ↓reduceIte]
      rw [Nat.mul_assoc, ih (by omega)]

private theorem coeffInt_derivD_polyVar_pos (r : Nat) (hr : 1 ≤ r) (u : List Nat) :
    coeffInt (derivD (polyVar r)) u = coeffInt (polyVar (r - 1)) u := by
  cases r with
  | zero => omega
  | succ r' =>
    cases r' with
    | zero =>
      simpa [polyVar, varExp, polyConst] using coeffInt_derivD_var1 u
    | succ r'' =>
      exact coeffInt_derivD_var_succ2 r'' u

private theorem coeffInt_derivD_shiftInvAux (n k : Nat) (hk : k ≤ n) (u : List Nat) :
    coeffInt (derivD (shiftInvAux n k)) u =
      (if k % 2 = 0 then (1 : Int) else -1) * Int.ofNat (fallFact n k) *
        coeffInt (polyMul (polyPow (polyVar 1) k) (derivD (polyVar (n - k)))) u := by
  induction k generalizing u with
  | zero =>
    simp only [shiftInvAux, Nat.zero_mod, ↓reduceIte, Int.one_mul, Nat.sub_zero, polyPow,
      coeffInt_derivD_scale, coeffInt_polyMul_const_left]
  | succ k' ih =>
    simp only [shiftInvAux]
    rw [coeffInt_derivD_add, ih (by omega), coeffInt_derivD_scale, coeffInt_derivD_mul]
    have hpow : ∀ m, coeffInt (derivD (polyPow (polyVar 1) (k' + 1))) m =
        Int.ofNat (k' + 1) * coeffInt (polyPow (polyVar 1) k') m := by
      intro m
      rw [coeffInt_derivD_polyPow]
      have h1 : coeffInt (polyMul (derivD (polyVar 1)) (polyPow (polyVar 1) k')) m =
          coeffInt (polyMul (polyConst 1) (polyPow (polyVar 1) k')) m :=
        coeffInt_polyMul_congr_left _ _ _ coeffInt_derivD_var1 m
      rw [h1, coeffInt_polyMul_const_left, Int.one_mul]
    have hterm1 : coeffInt (polyMul (derivD (polyPow (polyVar 1) (k' + 1))) (polyVar (n - (k' + 1)))) u =
        Int.ofNat (k' + 1) * coeffInt (polyMul (polyPow (polyVar 1) k') (polyVar (n - (k' + 1)))) u := by
      rw [← coeffInt_polyMul_scale_left]
      exact coeffInt_polyMul_congr_left _ _ _ (fun m => by rw [hpow m, coeffInt_polyScale]) u
    have hvar : ∀ m, coeffInt (derivD (polyVar (n - k'))) m = coeffInt (polyVar (n - (k' + 1))) m := by
      intro m
      have hpos : 1 ≤ n - k' := by omega
      have heq : n - k' - 1 = n - (k' + 1) := by omega
      rw [coeffInt_derivD_polyVar_pos (n - k') hpos m, heq]
    have hprev : coeffInt (polyMul (polyPow (polyVar 1) k') (derivD (polyVar (n - k')))) u =
        coeffInt (polyMul (polyPow (polyVar 1) k') (polyVar (n - (k' + 1)))) u :=
      coeffInt_polyMul_congr_right _ _ _ hvar u
    rw [hterm1, hprev]
    have hff : Int.ofNat (fallFact n (k' + 1)) * Int.ofNat (k' + 1) =
        Int.ofNat (fallFact n k') := by
      rw [← fallFact_step n k' hk]
      exact (Int.natCast_mul (fallFact n (k' + 1)) (k' + 1)).symm
    have hsign : (if (k' + 1) % 2 = 0 then (1 : Int) else -1) =
        -(if k' % 2 = 0 then (1 : Int) else -1) := by
      by_cases h : k' % 2 = 0
      · have h' : (k' + 1) % 2 ≠ 0 := by omega
        simp [h, h']
      · have h' : (k' + 1) % 2 = 0 := by omega
        simp [h, h']
    rw [hsign]
    let s : Int := if k' % 2 = 0 then 1 else -1
    let A : Int := coeffInt (polyMul (polyPow (polyVar 1) k') (polyVar (n - (k' + 1)))) u
    let B : Int := coeffInt (polyMul (polyPow (polyVar 1) (k' + 1)) (derivD (polyVar (n - (k' + 1))))) u
    change s * Int.ofNat (fallFact n k') * A +
        -s * Int.ofNat (fallFact n (k' + 1)) * (Int.ofNat (k' + 1) * A + B) =
      -s * Int.ofNat (fallFact n (k' + 1)) * B
    rw [Int.mul_add]
    have hmid : -s * Int.ofNat (fallFact n (k' + 1)) * (Int.ofNat (k' + 1) * A) =
        -(s * Int.ofNat (fallFact n k') * A) := by
      rw [← Int.mul_assoc (-s * Int.ofNat (fallFact n (k' + 1))),
        Int.mul_assoc (-s) (Int.ofNat (fallFact n (k' + 1))), hff]
      rw [Int.neg_mul, Int.neg_mul]
    rw [hmid]
    omega

private theorem coeffInt_derivD_shiftInvGen (n : Nat) (m : List Nat) :
    coeffInt (derivD (shiftInvGen n)) m = 0 := by
  simp only [shiftInvGen]
  rw [coeffInt_derivD_shiftInvAux n n (Nat.le_refl n) m, Nat.sub_self]
  have h0 : derivD (polyVar 0) = [] := rfl
  rw [h0, coeffInt_polyMul_comm]
  simp [polyMul, coeffInt_nil]

private theorem polyPow_var1_getE0_ge (k : Nat) (t : Int × List Nat)
    (ht : t ∈ polyPow (polyVar 1) k) : k ≤ getE t.2 0 := by
  induction k generalizing t with
  | zero => exact Nat.zero_le _
  | succ k' ih =>
    simp only [polyPow, polyMul, List.mem_flatMap, List.mem_map] at ht
    obtain ⟨t₁, ht₁, t₂, ht₂, rfl⟩ := ht
    simp only [polyVar, List.mem_singleton] at ht₁
    subst ht₁
    have h2 := ih t₂ ht₂
    rw [getE_expAdd]
    simp only [varExp, List.replicate, List.nil_append, getE]
    omega

private theorem coeffInt_shiftInvAux_varExp (n k : Nat) (hn : 2 ≤ n) :
    coeffInt (shiftInvAux n k) (varExp n) = Int.ofNat (fallFact n 0) := by
  induction k with
  | zero =>
    simp only [shiftInvAux, coeffInt_polyScale, coeffInt_polyVar, ↓reduceIte, Int.mul_one]
  | succ k' ih =>
    simp only [shiftInvAux, coeffInt_polyAdd, ih, coeffInt_polyScale]
    have hzero : coeffInt (polyMul (polyPow (polyVar 1) (k' + 1)) (polyVar (n - (k' + 1))))
        (varExp n) = 0 := by
      have hgen : ∀ (f : Poly), (∀ t, t ∈ f → 1 ≤ getE t.2 0) →
          coeffInt f (varExp n) = 0 := by
        intro f hf
        induction f with
        | nil => rfl
        | cons t ts iht =>
          rw [coeffInt_cons, iht (fun x hx => hf x (List.mem_cons_of_mem t hx))]
          have ht1 : 1 ≤ getE t.2 0 := hf t (List.mem_cons_self ..)
          have hne : normExp t.2 ≠ normExp (varExp n) := by
            intro heq
            have h0 := congrArg (fun l => getE l 0) heq
            rw [getE_normExp, getE_normExp, getE_varExp] at h0
            have hn1 : n ≠ 1 := by omega
            simp [hn1] at h0
            omega
          simp [hne]
      apply hgen
      intro t ht
      simp only [polyMul, List.mem_flatMap, List.mem_map] at ht
      obtain ⟨t₁, ht₁, t₂, _, rfl⟩ := ht
      have h1 := polyPow_var1_getE0_ge (k' + 1) t₁ ht₁
      rw [getE_expAdd]
      omega
    rw [hzero, Int.mul_zero, Int.add_zero]

private theorem gcd_dvd_mul_eq_one_imp_dvd (p a b : Nat) (hgcd : Nat.gcd p a = 1)
    (hdvd : p ∣ a * b) : p ∣ b := by
  have h1 : Nat.gcd (p * b) (a * b) = Nat.gcd p a * b := Nat.gcd_mul_right p b a
  rw [hgcd, Nat.one_mul] at h1
  have hdiv : p ∣ Nat.gcd (p * b) (a * b) := Nat.dvd_gcd (Nat.dvd_mul_right p b) hdvd
  rwa [h1] at hdiv

private theorem prime_dvd_mul (p a b : Nat) (hp : IsPrimeNat p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  have hg : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 (Nat.gcd p a) hg with h1 | h2
  · exact Or.inr (gcd_dvd_mul_eq_one_imp_dvd p a b h1 h)
  · left
    have hga : Nat.gcd p a ∣ a := Nat.gcd_dvd_right p a
    rwa [h2] at hga

private theorem prime_not_dvd_fallFact (p n : Nat) (hp : IsPrimeNat p) (hn : n < p) :
    ¬ (p ∣ fallFact n 0) := by
  induction n with
  | zero =>
    simp only [fallFact]
    intro h
    have hle : p ≤ 1 := Nat.le_of_dvd (by omega) h
    have := hp.1
    omega
  | succ m ih =>
    simp only [fallFact]
    have hnot : ¬ (m + 1 ≤ 0) := by omega
    simp only [hnot, ↓reduceIte]
    intro hdvd
    rcases prime_dvd_mul p (m + 1) (fallFact m 0) hp hdvd with h1 | h2
    · have hle : p ≤ m + 1 := Nat.le_of_dvd (by omega) h1
      omega
    · exact ih (by omega) h2

private theorem shiftInvGen_nonzero_mod_prime (p n : Nat)
    (hp : IsPrimeNat p) (hn2 : 2 ≤ n) (hnp : n < p) :
    ¬ PolyModEq p (shiftInvGen n) [] := by
  intro hmod
  have hdiv := hmod (varExp n)
  rw [coeffInt_nil, Int.sub_zero, shiftInvGen, coeffInt_shiftInvAux_varExp n n hn2] at hdiv
  have hnat : p ∣ fallFact n 0 := Int.ofNat_dvd.mp hdiv
  exact prime_not_dvd_fallFact p n hp hnp hnat

/-! ## Section 5: Degree-2 Obstruction and Low-Degree `H_*(MSU; 𝔽_2)` -/

private theorem not_polyModEq_const1_nil (p : Nat) (hp : 2 ≤ p) :
    ¬ PolyModEq p (polyConst 1) [] := by
  intro h
  have hdiv := h []
  rw [coeffInt_polyConst, coeffInt_nil] at hdiv
  simp only [normExp, ↓reduceIte, Int.sub_zero] at hdiv
  have hnat : p ∣ 1 := Int.ofNat_dvd.mp hdiv
  have hle : p ≤ 1 := Nat.le_of_dvd (by omega) hnat
  omega

private theorem expWeightAux_ge_two_of_ne_zero (k : Nat) (hk : 2 ≤ k) (m : List Nat)
    (hne : normExp m ≠ []) : 2 ≤ expWeightAux k m := by
  induction m generalizing k with
  | nil => exact absurd rfl hne
  | cons a xs ih =>
    simp only [expWeightAux]
    by_cases ha : a = 0
    · have hxs : normExp xs ≠ [] := by
        intro h
        apply hne
        simp [normExp, ha, h]
      have := ih (k + 1) (by omega) hxs
      omega
    · have : k * a ≥ k * 1 := Nat.mul_le_mul_left k (by omega)
      omega

private theorem expWeight_eq_one_imp (m : List Nat) (hw : expWeight (normExp m) = 1) :
    normExp m = [1] := by
  cases hm : normExp m with
  | nil =>
    rw [hm] at hw
    simp [expWeight, expWeightAux] at hw
  | cons a xs =>
    rw [hm] at hw
    simp only [expWeight, expWeightAux, Nat.one_mul] at hw
    have hxs_nil : normExp xs = [] := by
      by_cases hne : normExp xs = []
      · exact hne
      · have hge : 2 ≤ expWeightAux (1 + 1) xs :=
          expWeightAux_ge_two_of_ne_zero 2 (by omega) xs hne
        omega
    have hxs_eq : xs = [] := by
      have hidem := normExp_idem m
      rw [hm] at hidem
      simp only [normExp, hxs_nil] at hidem
      by_cases ha : a = 0
      · simp [ha] at hidem
      · simp only [ha, false_and, ↓reduceIte, List.cons.injEq] at hidem
        exact hidem.2.symm
    subst hxs_eq
    simp [expWeightAux] at hw
    rw [hw]

private theorem homog1_coeff_other (f : Poly) (hf : IsHomog 1 f) (m : List Nat)
    (hm : normExp m ≠ [1]) : coeffInt f m = 0 := by
  induction f with
  | nil => rfl
  | cons t ts ih =>
    rw [coeffInt_cons, ih (fun x hx => hf x (List.mem_cons_of_mem t hx))]
    have ht : normExp t.2 = [1] := expWeight_eq_one_imp t.2 (hf t (List.mem_cons_self ..))
    rw [ht]
    have hne : [1] ≠ normExp m := Ne.symm hm
    simp [hne]

private theorem homog1_derivD_nil (f : Poly) (hf : IsHomog 1 f) :
    coeffInt (derivD f) [] = coeffInt f [1] := by
  induction f with
  | nil => rfl
  | cons t ts ih =>
    rw [coeffInt_derivD_cons, coeffInt_cons, ih (fun x hx => hf x (List.mem_cons_of_mem t hx))]
    have ht : normExp t.2 = [1] := expWeight_eq_one_imp t.2 (hf t (List.mem_cons_self ..))
    have hdm : coeffInt (derivMonom t.2) [] = 1 := by
      simp only [derivMonom, ht]
      rfl
    have hn1 : normExp [1] = [1] := rfl
    rw [hdm, ht, hn1]
    simp

private theorem homog1_inMSU_eq_zero (p : Nat) (f : Poly)
    (hf : IsHomog 1 f) (hmsu : InMSU p f) : PolyModEq p f [] := by
  intro m
  rw [coeffInt_nil, Int.sub_zero]
  by_cases hm : normExp m = [1]
  · rw [← coeffInt_norm_arg f m, hm, ← homog1_derivD_nil f hf]
    have hdiv := hmsu []
    simpa [coeffInt_nil] using hdiv
  · rw [homog1_coeff_other f hf m hm]
    exact ⟨0, by simp⟩

private theorem tensorMod_dim2_pos (A S : GradedMod) (hA : 1 ≤ A.dim 2) (hS : 1 ≤ S.dim 0) :
    1 ≤ (tensorMod A S).dim 2 := by
  simp only [tensorMod, tensorDimAux, Nat.sub_self]
  have hmul : 1 ≤ A.dim (1 + 1) * S.dim 0 := Nat.mul_le_mul hA hS
  omega

private theorem expWeightAux_ge_three_of_ne_zero (k : Nat) (hk : 3 ≤ k) (m : List Nat)
    (hne : normExp m ≠ []) : 3 ≤ expWeightAux k m := by
  induction m generalizing k with
  | nil => exact absurd rfl hne
  | cons a xs ih =>
    simp only [expWeightAux]
    by_cases ha : a = 0
    · have hxs : normExp xs ≠ [] := by
        intro h; apply hne; simp [normExp, ha, h]
      have := ih (k + 1) (by omega) hxs
      omega
    · have : k * a ≥ k * 1 := Nat.mul_le_mul_left k (by omega)
      omega

private theorem expWeight_eq_two_imp (m : List Nat) (hw : expWeight (normExp m) = 2) :
    normExp m = [2] ∨ normExp m = [0, 1] := by
  cases hm : normExp m with
  | nil =>
    rw [hm] at hw
    simp [expWeight, expWeightAux] at hw
  | cons a xs =>
    rw [hm] at hw
    simp only [expWeight, expWeightAux, Nat.one_mul] at hw
    cases xs with
    | nil =>
      simp [expWeightAux] at hw
      left; rw [hw]
    | cons b ys =>
      simp only [expWeightAux] at hw
      have hys_nil : normExp ys = [] := by
        by_cases hne : normExp ys = []
        · exact hne
        · have hge : 3 ≤ expWeightAux (1 + 1 + 1) ys :=
            expWeightAux_ge_three_of_ne_zero 3 (by omega) ys hne
          omega
      have hys_eq : ys = [] := by
        have hidem := normExp_idem m
        rw [hm] at hidem
        simp only [normExp, hys_nil] at hidem
        by_cases hb : b = 0
        · simp only [hb, and_self, ↓reduceIte] at hidem
          by_cases ha : a = 0
          · simp [ha] at hidem
          · simp [ha] at hidem
        · simp only [hb, false_and, ↓reduceIte] at hidem
          have hne : b :: [] ≠ [] := by simp
          simp only [hne, and_false, ↓reduceIte, List.cons.injEq] at hidem
          exact hidem.2.2.symm
      subst hys_eq
      simp only [expWeightAux, Nat.add_zero] at hw
      have hb_ne : b ≠ 0 := by
        intro hb0
        have hidem := normExp_idem m
        rw [hm, hb0] at hidem
        simp [normExp] at hidem
        by_cases ha : a = 0
        · simp [ha] at hidem
        · simp [ha] at hidem
      have hb1 : b = 1 := by omega
      have ha0 : a = 0 := by omega
      right; rw [ha0, hb1]

private theorem homog2_coeff_other (f : Poly) (hf : IsHomog 2 f) (m : List Nat)
    (h1 : normExp m ≠ [2]) (h2 : normExp m ≠ [0, 1]) : coeffInt f m = 0 := by
  induction f with
  | nil => rfl
  | cons t ts ih =>
    rw [coeffInt_cons, ih (fun x hx => hf x (List.mem_cons_of_mem t hx))]
    rcases expWeight_eq_two_imp t.2 (hf t (List.mem_cons_self ..)) with ht | ht
    · rw [ht]; have : [2] ≠ normExp m := Ne.symm h1; simp [this]
    · rw [ht]; have : [0, 1] ≠ normExp m := Ne.symm h2; simp [this]

private theorem homog2_derivD_at1 (f : Poly) (hf : IsHomog 2 f) :
    coeffInt (derivD f) [1] = 2 * coeffInt f [2] + coeffInt f [0, 1] := by
  induction f with
  | nil => rfl
  | cons t ts ih =>
    rw [coeffInt_derivD_cons, coeffInt_cons, coeffInt_cons,
      ih (fun x hx => hf x (List.mem_cons_of_mem t hx))]
    rcases expWeight_eq_two_imp t.2 (hf t (List.mem_cons_self ..)) with ht | ht
    · have hdm : coeffInt (derivMonom t.2) [1] = 2 := by
        simp only [derivMonom, ht]; rfl
      have hn2 : normExp [2] = [2] := rfl
      have hn01 : normExp [0, 1] = [0, 1] := rfl
      rw [hdm, ht, hn2, hn01]
      simp only [↓reduceIte]
      have hne : [2] ≠ [0, 1] := by decide
      simp only [hne, ↓reduceIte]
      omega
    · have hdm : coeffInt (derivMonom t.2) [1] = 1 := by
        simp only [derivMonom, ht]; rfl
      have hn2 : normExp [2] = [2] := rfl
      have hn01 : normExp [0, 1] = [0, 1] := rfl
      rw [hdm, ht, hn2, hn01]
      simp only [↓reduceIte]
      have hne : [0, 1] ≠ [2] := by decide
      simp only [hne, ↓reduceIte]
      omega

private theorem homog2_inMSU_mod2 (f : Poly) (hf : IsHomog 2 f) (hmsu : InMSU 2 f) :
    PolyModEq 2 f (polyScale (coeffInt f [2]) (polyPow (polyVar 1) 2)) := by
  have hdiv01 : (2 : Int) ∣ coeffInt f [0, 1] := by
    have hd := hmsu [1]
    rw [coeffInt_nil, Int.sub_zero, homog2_derivD_at1 f hf] at hd
    obtain ⟨q, hq⟩ := hd
    exact ⟨q - coeffInt f [2], by omega⟩
  intro m
  rw [coeffInt_polyScale, coeffInt_polyPow_var1]
  have hn2 : normExp [2] = [2] := rfl
  rw [hn2]
  by_cases hm2 : [2] = normExp m
  · rw [← coeffInt_norm_arg f m, ← hm2]
    simp
  · simp only [hm2, ↓reduceIte, Int.mul_zero, Int.sub_zero]
    by_cases hm01 : normExp m = [0, 1]
    · rw [← coeffInt_norm_arg f m, hm01]
      exact hdiv01
    · rw [homog2_coeff_other f hf m (Ne.symm hm2) hm01]
      exact ⟨0, by simp⟩

private theorem u3_properties :
    let u3 := polyAdd (polyVar 3) (polyAdd (polyMul (polyVar 2) (polyVar 1)) (polyPow (polyVar 1) 3))
    IsHomog 3 u3 ∧ InMSU 2 u3 ∧ coeffInt u3 (varExp 3) = 1 ∧ ¬ PolyModEq 2 u3 [] := by
  intro u3
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    simp only [u3, polyAdd, polyVar, polyMul, polyPow, polyConst, varExp, List.replicate,
      List.nil_append, List.cons_append, List.flatMap_cons, List.flatMap_nil,
      List.map_cons, List.map_nil, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> decide
  · intro m
    rw [coeffInt_nil, Int.sub_zero]
    have hdu3 : derivD u3 = [(1, [0, 1]), (1, [0, 1]), (1, [2]), (3, [2])] := by decide
    have hn01 : normExp [0, 1] = [0, 1] := rfl
    have hn2 : normExp [2] = [2] := rfl
    rw [hdu3, coeffInt_cons, coeffInt_cons, coeffInt_cons, coeffInt_cons, coeffInt_nil, hn01, hn2]
    by_cases h1 : [0, 1] = normExp m <;> by_cases h2 : [2] = normExp m
    · exact ⟨3, by simp [h1, h2]⟩
    · exact ⟨1, by simp [h1, h2]⟩
    · exact ⟨2, by simp [h1, h2]⟩
    · exact ⟨0, by simp [h1, h2]⟩
  · decide
  · intro h
    have hdiv := h (varExp 3)
    have hval : coeffInt u3 (varExp 3) = 1 := by decide
    rw [hval, coeffInt_nil, Int.sub_zero] at hdiv
    have hnat : 2 ∣ 1 := Int.ofNat_dvd.mp hdiv
    have hle : 2 ≤ 1 := Nat.le_of_dvd (by omega) hnat
    omega

/-! ## Section 6: Odd Primes `p ≥ 3` and the UPD Map `updMap` -/

private theorem odd_prime_ge_three (p : Nat) (hp : IsPrimeNat p) (hodd : p % 2 = 1) : 3 ≤ p := by
  have := hp.1
  omega

private theorem nat_pow_ge_one (p k : Nat) (hp : 1 ≤ p) : 1 ≤ p ^ k := by
  induction k with
  | zero => simp
  | succ k' ih =>
    rw [Nat.pow_succ]
    exact Nat.mul_le_mul ih hp

private theorem milnorDeg_odd_prime (p t : Nat) (hp : 3 ≤ p) (ht : 1 ≤ t) :
    4 ≤ milnorDeg p t := by
  have hpow : 3 ≤ p ^ t := by
    cases t with
    | zero => omega
    | succ t' =>
      have hge1 : 1 ≤ p ^ t' := nat_pow_ge_one p t' (by omega)
      rw [Nat.pow_succ]
      have := Nat.mul_le_mul hge1 hp
      simpa using this
  simp only [milnorDeg]
  omega

private theorem isPowOf_two_odd_prime (p : Nat) (hp : 3 ≤ p) : isPowOf p 2 = false := by
  simp only [isPowOf, isPowOfAux]
  have h1 : (2 : Nat) ≠ 1 := by decide
  have h3 : 2 % p ≠ 0 := by
    rw [Nat.mod_eq_of_lt (by omega)]
    decide
  simp [h1, h3]

private theorem isPowOf_self (p : Nat) (hp : 2 ≤ p) : isPowOf p p = true := by
  cases p with
  | zero => omega
  | succ p' =>
    cases p' with
    | zero => omega
    | succ p'' =>
      simp only [isPowOf, isPowOfAux]
      have hmod : (p'' + 2) % (p'' + 2) = 0 := Nat.mod_self _
      have hdiv : (p'' + 2) / (p'' + 2) = 1 := Nat.div_self (by omega)
      simp [hmod, hdiv]

private theorem normExp_replicate_zero_one (r : Nat) :
    normExp (List.replicate r 0 ++ [1]) = List.replicate r 0 ++ [1] := by
  induction r with
  | zero => rfl
  | succ r' ih =>
    simp only [List.replicate, List.cons_append, normExp, ih]
    have hne : List.replicate r' 0 ++ [1] ≠ [] := by simp
    simp [hne]

private theorem hasSteenrodVarAux_replicate_zero_one (p idx r : Nat) :
    hasSteenrodVarAux p idx (List.replicate r 0 ++ [1]) = isPowOf p (idx + r + 2) := by
  induction r generalizing idx with
  | zero =>
    simp [List.replicate, hasSteenrodVarAux]
  | succ r' ih =>
    simp only [List.replicate, List.cons_append, hasSteenrodVarAux, Nat.lt_irrefl, false_and,
      ↓reduceIte, Bool.false_or]
    rw [ih (idx + 1)]
    congr 1
    omega

private theorem updMap_odd_prime_var1 (p : Nat) (hp : 3 ≤ p) :
    PolyModEq p (updMap p (polyVar 1)) (polyVar 1) := by
  have heq : updMap p (polyVar 1) = polyVar 1 := by
    have hn1 : normExp (varExp 1) = [1] := rfl
    simp only [updMap, polyVar, List.flatMap_cons, List.flatMap_nil, List.append_nil, hn1,
      hasSteenrodVarAux, isPowOf_two_odd_prime p hp]
    rfl
  rw [heq]
  exact polyModEq_refl p _

private theorem updMap_odd_prime_var_p_sub1 (p : Nat) (hp : 3 ≤ p) :
    PolyModEq p (updMap p (polyVar (p - 1))) [] := by
  have heq : updMap p (polyVar (p - 1)) = [] := by
    have hp1 : p - 1 = (p - 2) + 1 := by omega
    rw [hp1]
    simp only [updMap, polyVar, varExp, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      normExp_replicate_zero_one, hasSteenrodVarAux_replicate_zero_one]
    have hadd : 0 + (p - 2) + 2 = p := by omega
    rw [hadd, isPowOf_self p (by omega)]
    rfl
  rw [heq]
  exact polyModEq_refl p []

private theorem updMap_two_var1 : PolyModEq 2 (updMap 2 (polyVar 1)) [] := by
  have heq : updMap 2 (polyVar 1) = [] := by decide
  rw [heq]
  exact polyModEq_refl 2 []

end OMA.P_mo_354762

open OMA.P_mo_354762

theorem OMA.solution : type_of% @OMA.S_mo_354762.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro f g
      exact polyModEq_of_eq p _ _ (fun m => by rw [coeffInt_derivD_add, coeffInt_polyAdd])
    · intro f g
      exact polyModEq_of_eq p _ _ (fun m => by rw [coeffInt_derivD_mul, coeffInt_polyAdd])
    · exact polyModEq_of_eq p _ _ coeffInt_derivD_var1
    · intro n
      exact polyModEq_of_eq p _ _ (coeffInt_derivD_var_succ2 n)
    · exact polyModEq_of_eq p _ _ (fun _ => rfl)
    · intro f g hf hg
      have h1 : PolyModEq p (derivD (polyAdd f g)) (polyAdd (derivD f) (derivD g)) :=
        polyModEq_of_eq p _ _ (fun m => by rw [coeffInt_derivD_add, coeffInt_polyAdd])
      have h2 : PolyModEq p (polyAdd (derivD f) (derivD g)) (polyAdd [] []) :=
        polyModEq_add p _ _ _ _ hf hg
      exact polyModEq_trans p _ _ _ h1 h2
    · intro f g hf hg
      have h1 : PolyModEq p (derivD (polyMul f g))
          (polyAdd (polyMul (derivD f) g) (polyMul f (derivD g))) :=
        polyModEq_of_eq p _ _ (fun m => by rw [coeffInt_derivD_mul, coeffInt_polyAdd])
      have h2 : PolyModEq p (polyMul (derivD f) g) [] := by
        have h := polyModEq_mul_left p (derivD f) [] g hf
        exact polyModEq_trans p _ _ _ h (polyModEq_of_eq p _ _ (fun _ => rfl))
      have h3 : PolyModEq p (polyMul f (derivD g)) [] := by
        have h := polyModEq_mul_right p f (derivD g) [] hg
        exact polyModEq_trans p _ _ _ h
          (polyModEq_of_eq p _ _ (fun m => by rw [coeffInt_polyMul_comm]; rfl))
      have h4 : PolyModEq p (polyAdd (polyMul (derivD f) g) (polyMul f (derivD g))) [] :=
        polyModEq_add p _ _ _ _ h2 h3
      exact polyModEq_trans p _ _ _ h1 h4
    · intro f
      exact inMSU_polyPow_self p hp f
    · intro k hk1 hkp
      exact not_inMSU_var1_pow p k hk1 hkp
  · refine ⟨?_, ?_⟩
    · intro n _ m
      exact coeffInt_derivD_shiftInvGen n m
    · intro p n hp hn2 hnp
      refine ⟨?_, shiftInvGen_nonzero_mod_prime p n hp hn2 hnp⟩
      exact polyModEq_of_eq p _ _ (coeffInt_derivD_shiftInvGen n)
  · refine ⟨?_, ?_, ?_, u3_properties⟩
    · intro p hp
      exact ⟨not_polyModEq_const1_nil p hp, homog1_inMSU_eq_zero p⟩
    · exact ⟨rfl, tensorMod_dim2_pos⟩
    · exact homog2_inMSU_mod2
  · refine ⟨?_, updMap_two_var1⟩
    intro p hp hodd
    have hp3 : 3 ≤ p := odd_prime_ge_three p hp hodd
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro t ht
      exact milnorDeg_odd_prime p t hp3 ht
    · exact polyModEq_of_eq p _ _ (coeffInt_derivD_shiftInvGen 2)
    · exact shiftInvGen_nonzero_mod_prime p 2 hp (by omega) (by omega)
    · exact updMap_odd_prime_var1 p hp3
    · exact updMap_odd_prime_var_p_sub1 p hp3
