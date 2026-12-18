import OMAStatements.S_mo_388610

open OMA.S_mo_388610

/-!
# Proof for `mo-388610` (Theories of Truth)

Complete first-principles proof of `OMA.S_mo_388610.main`:
1. Cantor pairing inversion, `decodeForm (encodeForm φ) = some φ`, and the
   constructive Diagonal Lemma in `stdModel`.
2. Tarski's Undefinability Theorem and syntactic inconsistency of `FullTBSchema`
   with `liarDiagEq`.
3. Soundness of `ProvT`, semantic conservativity of `CTMinusAxioms`, and
   consistency from global reflection.
4. Properties of `ProvTruth` (`True_T`) and failure of negation-completeness on
   `BaseArith` via `zeroAddZero`.
5. Consistency, full self-applicable transparency, classical base-language
   agreement, and Liar truth-value gap for Kripke's Strong Kleene (`K₃`)
   minimal fixed point `(KripkeTrue, KripkeFalse)`.
-/

/-! ## Section 1: Cantor Pairing Inversion and Gödel Coding -/

private def tri (k : Nat) : Nat := (k * (k + 1)) / 2

private lemma two_mul_tri (k : Nat) : 2 * tri k = k * (k + 1) := by
  unfold tri
  induction k with
  | zero => rfl
  | succ n ih =>
    have hmul : (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) := by
      rw [Nat.mul_succ, Nat.succ_mul]
      omega
    rw [hmul, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
    omega

private lemma tri_succ (k : Nat) : tri (k + 1) = tri k + (k + 1) := by
  have h1 := two_mul_tri (k + 1)
  have h2 := two_mul_tri k
  have hmul : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by
    rw [Nat.mul_succ, Nat.succ_mul]
    omega
  rw [hmul, ← h2] at h1
  omega

private lemma tri_mono {a b : Nat} (h : a ≤ b) : tri a ≤ tri b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rw [tri_succ]
    omega

private lemma unpairAux_tri (s k b : Nat) (hb : b < s + k + 1) :
    unpairAux (tri (s + k) - tri k + b) k = (s + k - b, b) := by
  induction s generalizing k with
  | zero =>
    have hlt : b < k + 1 := by omega
    rw [unpairAux]
    simp [hlt]
  | succ s ih =>
    have hge : k + 1 ≤ tri (s + 1 + k) - tri k + b := by
      have hle : tri (k + 1) ≤ tri (s + 1 + k) := tri_mono (by omega)
      have hts := tri_succ k
      omega
    have hnotlt : ¬ (tri (s + 1 + k) - tri k + b < k + 1) := Nat.not_lt.mpr hge
    rw [unpairAux]
    simp only [hnotlt, dite_false]
    have hsub : tri (s + 1 + k) - tri k + b - (k + 1) = tri (s + (k + 1)) - tri (k + 1) + b := by
      have heq : s + 1 + k = s + (k + 1) := by omega
      have hle : tri (k + 1) ≤ tri (s + (k + 1)) := tri_mono (by omega)
      have hts := tri_succ k
      rw [heq]
      omega
    rw [hsub]
    have hrec := ih (k + 1) (by omega)
    rw [hrec]
    congr 1
    omega

private lemma unpairNat_pairNat (a b : Nat) : unpairNat (pairNat a b) = (a, b) := by
  unfold unpairNat pairNat
  have h := unpairAux_tri (a + b) 0 b (by omega)
  have htri0 : tri 0 = 0 := rfl
  have h1 : tri (a + b + 0) - tri 0 + b = ((a + b) * (a + b + 1)) / 2 + b := by
    rw [Nat.add_zero, htri0, Nat.sub_zero]
    rfl
  rw [h1] at h
  rw [h]
  congr 1
  omega

private lemma le_tri (k : Nat) : k ≤ tri k := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    rw [tri_succ]
    omega

private lemma pairNat_ge_left (a b : Nat) : a ≤ pairNat a b := by
  unfold pairNat
  have h : a + b ≤ tri (a + b) := le_tri (a + b)
  unfold tri at h
  omega

private lemma pairNat_ge_right (a b : Nat) : b ≤ pairNat a b := by
  unfold pairNat
  omega

private lemma beq_zero_false_of_pos {n : Nat} (h : 0 < n) : (n == 0) = false :=
  beq_false_of_ne (Nat.ne_of_gt h)

private lemma decodeTermFuel_encodeTerm (t : ArithTerm) :
    ∀ fuel : Nat, encodeTerm t < fuel → decodeTermFuel fuel (encodeTerm t) = some t := by
  induction t with
  | var i =>
    intro fuel hf
    cases fuel with
    | zero => exact absurd hf (Nat.not_lt_zero _)
    | succ f =>
      have hpos : 0 < encodeTerm (.var i) := by simp [encodeTerm]
      rw [decodeTermFuel, beq_zero_false_of_pos hpos]
      have hmod : (8 * i + 1 - 1) % 8 = 0 := by omega
      have hdiv : (8 * i + 1 - 1) / 8 = i := by omega
      simp only [Bool.false_eq_true, ↓reduceIte, encodeTerm, hmod, hdiv]
  | zero =>
    intro fuel hf
    cases fuel with
    | zero => exact absurd hf (Nat.not_lt_zero _)
    | succ f =>
      simp [encodeTerm, decodeTermFuel]
  | succ t ih =>
    intro fuel hf
    cases fuel with
    | zero => exact absurd hf (Nat.not_lt_zero _)
    | succ f =>
      have hpos : 0 < encodeTerm (.succ t) := by simp [encodeTerm]
      rw [decodeTermFuel, beq_zero_false_of_pos hpos]
      have hmod : (8 * encodeTerm t + 3 - 1) % 8 = 2 := by omega
      have hdiv : (8 * encodeTerm t + 3 - 1) / 8 = encodeTerm t := by omega
      simp only [Bool.false_eq_true, ↓reduceIte, encodeTerm, hmod, hdiv]
      rw [ih f (by simp only [encodeTerm] at hf; omega)]
      rfl
  | add t u iht ihu =>
    intro fuel hf
    cases fuel with
    | zero => exact absurd hf (Nat.not_lt_zero _)
    | succ f =>
      have hpos : 0 < encodeTerm (.add t u) := by simp [encodeTerm]
      rw [decodeTermFuel, beq_zero_false_of_pos hpos]
      have hmod : (8 * pairNat (encodeTerm t) (encodeTerm u) + 4 - 1) % 8 = 3 := by omega
      have hdiv : (8 * pairNat (encodeTerm t) (encodeTerm u) + 4 - 1) / 8 =
          pairNat (encodeTerm t) (encodeTerm u) := by omega
      simp only [Bool.false_eq_true, ↓reduceIte, encodeTerm, hmod, hdiv, unpairNat_pairNat]
      have hpl := pairNat_ge_left (encodeTerm t) (encodeTerm u)
      have hpr := pairNat_ge_right (encodeTerm t) (encodeTerm u)
      simp only [encodeTerm] at hf
      rw [iht f (by omega), ihu f (by omega)]
  | mul t u iht ihu =>
    intro fuel hf
    cases fuel with
    | zero => exact absurd hf (Nat.not_lt_zero _)
    | succ f =>
      have hpos : 0 < encodeTerm (.mul t u) := by simp [encodeTerm]
      rw [decodeTermFuel, beq_zero_false_of_pos hpos]
      have hmod : (8 * pairNat (encodeTerm t) (encodeTerm u) + 5 - 1) % 8 = 4 := by omega
      have hdiv : (8 * pairNat (encodeTerm t) (encodeTerm u) + 5 - 1) / 8 =
          pairNat (encodeTerm t) (encodeTerm u) := by omega
      simp only [Bool.false_eq_true, ↓reduceIte, encodeTerm, hmod, hdiv, unpairNat_pairNat]
      have hpl := pairNat_ge_left (encodeTerm t) (encodeTerm u)
      have hpr := pairNat_ge_right (encodeTerm t) (encodeTerm u)
      simp only [encodeTerm] at hf
      rw [iht f (by omega), ihu f (by omega)]
  | diag t ih =>
    intro fuel hf
    cases fuel with
    | zero => exact absurd hf (Nat.not_lt_zero _)
    | succ f =>
      have hpos : 0 < encodeTerm (.diag t) := by simp [encodeTerm]
      rw [decodeTermFuel, beq_zero_false_of_pos hpos]
      have hmod : (8 * encodeTerm t + 6 - 1) % 8 = 5 := by omega
      have hdiv : (8 * encodeTerm t + 6 - 1) / 8 = encodeTerm t := by omega
      simp only [Bool.false_eq_true, ↓reduceIte, encodeTerm, hmod, hdiv]
      rw [ih f (by simp only [encodeTerm] at hf; omega)]
      rfl

private lemma decodeTerm_encodeTerm (t : ArithTerm) : decodeTerm (encodeTerm t) = some t :=
  decodeTermFuel_encodeTerm t (encodeTerm t + 1) (Nat.lt_succ_self _)

private lemma decodeFormFuel_encodeForm (φ : FormT) :
    ∀ fuel : Nat, encodeForm φ < fuel → decodeFormFuel fuel (encodeForm φ) = some φ := by
  induction φ with
  | eq t u =>
    intro fuel hf
    cases fuel with
    | zero => exact absurd hf (Nat.not_lt_zero _)
    | succ f =>
      have hpos : 0 < encodeForm (.eq t u) := by simp [encodeForm]
      rw [decodeFormFuel, beq_zero_false_of_pos hpos]
      have hmod : (8 * pairNat (encodeTerm t) (encodeTerm u) + 1 - 1) % 8 = 0 := by omega
      have hdiv : (8 * pairNat (encodeTerm t) (encodeTerm u) + 1 - 1) / 8 =
          pairNat (encodeTerm t) (encodeTerm u) := by omega
      simp only [Bool.false_eq_true, ↓reduceIte, encodeForm, hmod, hdiv, unpairNat_pairNat,
        decodeTerm_encodeTerm]
  | truth t =>
    intro fuel hf
    cases fuel with
    | zero => exact absurd hf (Nat.not_lt_zero _)
    | succ f =>
      have hpos : 0 < encodeForm (.truth t) := by simp [encodeForm]
      rw [decodeFormFuel, beq_zero_false_of_pos hpos]
      have hmod : (8 * encodeTerm t + 2 - 1) % 8 = 1 := by omega
      have hdiv : (8 * encodeTerm t + 2 - 1) / 8 = encodeTerm t := by omega
      simp only [Bool.false_eq_true, ↓reduceIte, encodeForm, hmod, hdiv, decodeTerm_encodeTerm]
      rfl
  | bot =>
    intro fuel hf
    cases fuel with
    | zero => exact absurd hf (Nat.not_lt_zero _)
    | succ f =>
      simp [encodeForm, decodeFormFuel]
  | imp φ ψ ihφ ihψ =>
    intro fuel hf
    cases fuel with
    | zero => exact absurd hf (Nat.not_lt_zero _)
    | succ f =>
      have hpos : 0 < encodeForm (.imp φ ψ) := by simp [encodeForm]
      rw [decodeFormFuel, beq_zero_false_of_pos hpos]
      have hmod : (8 * pairNat (encodeForm φ) (encodeForm ψ) + 4 - 1) % 8 = 3 := by omega
      have hdiv : (8 * pairNat (encodeForm φ) (encodeForm ψ) + 4 - 1) / 8 =
          pairNat (encodeForm φ) (encodeForm ψ) := by omega
      simp only [Bool.false_eq_true, ↓reduceIte, encodeForm, hmod, hdiv, unpairNat_pairNat]
      have hpl := pairNat_ge_left (encodeForm φ) (encodeForm ψ)
      have hpr := pairNat_ge_right (encodeForm φ) (encodeForm ψ)
      simp only [encodeForm] at hf
      rw [ihφ f (by omega), ihψ f (by omega)]
  | and φ ψ ihφ ihψ =>
    intro fuel hf
    cases fuel with
    | zero => exact absurd hf (Nat.not_lt_zero _)
    | succ f =>
      have hpos : 0 < encodeForm (.and φ ψ) := by simp [encodeForm]
      rw [decodeFormFuel, beq_zero_false_of_pos hpos]
      have hmod : (8 * pairNat (encodeForm φ) (encodeForm ψ) + 5 - 1) % 8 = 4 := by omega
      have hdiv : (8 * pairNat (encodeForm φ) (encodeForm ψ) + 5 - 1) / 8 =
          pairNat (encodeForm φ) (encodeForm ψ) := by omega
      simp only [Bool.false_eq_true, ↓reduceIte, encodeForm, hmod, hdiv, unpairNat_pairNat]
      have hpl := pairNat_ge_left (encodeForm φ) (encodeForm ψ)
      have hpr := pairNat_ge_right (encodeForm φ) (encodeForm ψ)
      simp only [encodeForm] at hf
      rw [ihφ f (by omega), ihψ f (by omega)]
  | or φ ψ ihφ ihψ =>
    intro fuel hf
    cases fuel with
    | zero => exact absurd hf (Nat.not_lt_zero _)
    | succ f =>
      have hpos : 0 < encodeForm (.or φ ψ) := by simp [encodeForm]
      rw [decodeFormFuel, beq_zero_false_of_pos hpos]
      have hmod : (8 * pairNat (encodeForm φ) (encodeForm ψ) + 6 - 1) % 8 = 5 := by omega
      have hdiv : (8 * pairNat (encodeForm φ) (encodeForm ψ) + 6 - 1) / 8 =
          pairNat (encodeForm φ) (encodeForm ψ) := by omega
      simp only [Bool.false_eq_true, ↓reduceIte, encodeForm, hmod, hdiv, unpairNat_pairNat]
      have hpl := pairNat_ge_left (encodeForm φ) (encodeForm ψ)
      have hpr := pairNat_ge_right (encodeForm φ) (encodeForm ψ)
      simp only [encodeForm] at hf
      rw [ihφ f (by omega), ihψ f (by omega)]
  | all φ ih =>
    intro fuel hf
    cases fuel with
    | zero => exact absurd hf (Nat.not_lt_zero _)
    | succ f =>
      have hpos : 0 < encodeForm (.all φ) := by simp [encodeForm]
      rw [decodeFormFuel, beq_zero_false_of_pos hpos]
      have hmod : (8 * encodeForm φ + 7 - 1) % 8 = 6 := by omega
      have hdiv : (8 * encodeForm φ + 7 - 1) / 8 = encodeForm φ := by omega
      simp only [Bool.false_eq_true, ↓reduceIte, encodeForm, hmod, hdiv]
      rw [ih f (by simp only [encodeForm] at hf; omega)]
      rfl

private lemma decodeForm_encodeForm (φ : FormT) : decodeForm (encodeForm φ) = some φ :=
  decodeFormFuel_encodeForm φ (encodeForm φ + 1) (Nat.lt_succ_self _)

private lemma encodeForm_injective {φ ψ : FormT} (h : encodeForm φ = encodeForm ψ) : φ = ψ := by
  have hd : decodeForm (encodeForm φ) = decodeForm (encodeForm ψ) := congrArg decodeForm h
  rw [decodeForm_encodeForm, decodeForm_encodeForm] at hd
  exact Option.some.inj hd

private lemma diagFn_encodeForm (φ : FormT) :
    diagFn (encodeForm φ) = encodeForm (substForm 0 (numeral (encodeForm φ)) φ) := by
  unfold diagFn
  rw [decodeForm_encodeForm]

/-! ## Section 2: Substitution, Environment Insertion, and Diagonal Lemma -/

private def insertEnv {α : Type} (ρ : Nat → α) (k : Nat) (a : α) : Nat → α :=
  fun i =>
    if i < k then ρ i
    else if i = k then a
    else ρ (i - 1)

private lemma insertEnv_zero {α : Type} (ρ : Nat → α) (a : α) :
    insertEnv ρ 0 a = extendEnv ρ a := by
  funext i
  cases i with
  | zero => simp [insertEnv, extendEnv]
  | succ n => simp [insertEnv, extendEnv]

private lemma insertEnv_extendEnv {α : Type} (ρ : Nat → α) (k : Nat) (v a : α) :
    insertEnv (extendEnv ρ a) (k + 1) v = extendEnv (insertEnv ρ k v) a := by
  funext i
  cases i with
  | zero => simp [insertEnv, extendEnv]
  | succ n =>
    simp only [insertEnv, extendEnv]
    by_cases hlt : n < k
    · have h1 : n + 1 < k + 1 := by omega
      simp [hlt, h1]
    · by_cases heq : n = k
      · subst heq
        simp
      · have h1 : ¬ (n + 1 < k + 1) := by omega
        have h2 : n + 1 ≠ k + 1 := by omega
        have h3 : n + 1 - 1 = n := by omega
        simp only [h1, h2, hlt, heq, ↓reduceIte, h3]
        cases n with
        | zero => omega
        | succ m => rfl

private lemma evalTerm_liftTerm (M : Model) (ρ : Nat → M.Dom) (c : Nat) (a : M.Dom) (t : ArithTerm) :
    evalTerm M (insertEnv ρ c a) (liftTerm c t) = evalTerm M ρ t := by
  induction t with
  | var i =>
    simp only [liftTerm]
    by_cases h : i < c
    · simp [h, evalTerm, insertEnv]
    · have h1 : ¬ (i + 1 < c) := by omega
      have h2 : i + 1 ≠ c := by omega
      simp [h, evalTerm, insertEnv, h1, h2]
  | zero => rfl
  | succ t ih => simp [liftTerm, evalTerm, ih]
  | add t u iht ihu => simp [liftTerm, evalTerm, iht, ihu]
  | mul t u iht ihu => simp [liftTerm, evalTerm, iht, ihu]
  | diag t ih => simp [liftTerm, evalTerm, ih]

private lemma evalTerm_substTerm (M : Model) (ρ : Nat → M.Dom) (k : Nat) (s t : ArithTerm) :
    evalTerm M ρ (substTerm k s t) = evalTerm M (insertEnv ρ k (evalTerm M ρ s)) t := by
  induction t with
  | var i =>
    simp only [substTerm, evalTerm, insertEnv]
    by_cases heq : i = k
    · subst heq
      simp
    · have hbeq : (i == k) = false := beq_false_of_ne heq
      by_cases hlt : i < k
      · simp [hbeq, hlt, evalTerm]
      · simp [hbeq, hlt, heq, evalTerm]
  | zero => rfl
  | succ t ih => simp [substTerm, evalTerm, ih]
  | add t u iht ihu => simp [substTerm, evalTerm, iht, ihu]
  | mul t u iht ihu => simp [substTerm, evalTerm, iht, ihu]
  | diag t ih => simp [substTerm, evalTerm, ih]

private lemma satT_substForm (M : Model) (Tr : M.Dom → Prop) (φ : FormT) :
    ∀ (ρ : Nat → M.Dom) (k : Nat) (s : ArithTerm),
      SatT M Tr ρ (substForm k s φ) ↔ SatT M Tr (insertEnv ρ k (evalTerm M ρ s)) φ := by
  induction φ with
  | eq t u =>
    intro ρ k s
    simp [substForm, SatT, evalTerm_substTerm]
  | truth t =>
    intro ρ k s
    simp [substForm, SatT, evalTerm_substTerm]
  | bot =>
    intro _ _ _
    exact Iff.rfl
  | imp φ ψ ihφ ihψ =>
    intro ρ k s
    simp [substForm, SatT, ihφ, ihψ]
  | and φ ψ ihφ ihψ =>
    intro ρ k s
    simp [substForm, SatT, ihφ, ihψ]
  | or φ ψ ihφ ihψ =>
    intro ρ k s
    simp [substForm, SatT, ihφ, ihψ]
  | all φ ih =>
    intro ρ k s
    simp only [substForm, SatT]
    constructor
    · intro h a
      have ha := (ih (extendEnv ρ a) (k + 1) (liftTerm 0 s)).mp (h a)
      have hlift : evalTerm M (extendEnv ρ a) (liftTerm 0 s) = evalTerm M ρ s := by
        rw [← insertEnv_zero]
        exact evalTerm_liftTerm M ρ 0 a s
      rw [hlift, insertEnv_extendEnv] at ha
      exact ha
    · intro h a
      apply (ih (extendEnv ρ a) (k + 1) (liftTerm 0 s)).mpr
      have hlift : evalTerm M (extendEnv ρ a) (liftTerm 0 s) = evalTerm M ρ s := by
        rw [← insertEnv_zero]
        exact evalTerm_liftTerm M ρ 0 a s
      rw [hlift, insertEnv_extendEnv]
      exact h a

private lemma evalTerm_agree_closed (M : Model) (t : ArithTerm) :
    ∀ (k : Nat) (ρ₁ ρ₂ : Nat → M.Dom),
      TermClosedAt k t → (∀ i, i < k → ρ₁ i = ρ₂ i) → evalTerm M ρ₁ t = evalTerm M ρ₂ t := by
  induction t with
  | var i =>
    intro k ρ₁ ρ₂ ht hagree
    exact hagree i ht
  | zero => intro _ _ _ _ _; rfl
  | succ t ih =>
    intro k ρ₁ ρ₂ ht hagree
    simp only [evalTerm]
    rw [ih k ρ₁ ρ₂ ht hagree]
  | add t u iht ihu =>
    intro k ρ₁ ρ₂ ht hagree
    simp only [evalTerm]
    rw [iht k ρ₁ ρ₂ ht.1 hagree, ihu k ρ₁ ρ₂ ht.2 hagree]
  | mul t u iht ihu =>
    intro k ρ₁ ρ₂ ht hagree
    simp only [evalTerm]
    rw [iht k ρ₁ ρ₂ ht.1 hagree, ihu k ρ₁ ρ₂ ht.2 hagree]
  | diag t ih =>
    intro k ρ₁ ρ₂ ht hagree
    simp only [evalTerm]
    rw [ih k ρ₁ ρ₂ ht hagree]

private lemma satT_agree_closed (M : Model) (Tr : M.Dom → Prop) (φ : FormT) :
    ∀ (k : Nat) (ρ₁ ρ₂ : Nat → M.Dom),
      ClosedAt k φ → (∀ i, i < k → ρ₁ i = ρ₂ i) → (SatT M Tr ρ₁ φ ↔ SatT M Tr ρ₂ φ) := by
  induction φ with
  | eq t u =>
    intro k ρ₁ ρ₂ hc hagree
    simp only [SatT]
    rw [evalTerm_agree_closed M t k ρ₁ ρ₂ hc.1 hagree,
        evalTerm_agree_closed M u k ρ₁ ρ₂ hc.2 hagree]
  | truth t =>
    intro k ρ₁ ρ₂ hc hagree
    simp only [SatT]
    rw [evalTerm_agree_closed M t k ρ₁ ρ₂ hc hagree]
  | bot => intro _ _ _ _ _; exact Iff.rfl
  | imp φ ψ ihφ ihψ =>
    intro k ρ₁ ρ₂ hc hagree
    simp only [SatT]
    rw [ihφ k ρ₁ ρ₂ hc.1 hagree, ihψ k ρ₁ ρ₂ hc.2 hagree]
  | and φ ψ ihφ ihψ =>
    intro k ρ₁ ρ₂ hc hagree
    simp only [SatT]
    rw [ihφ k ρ₁ ρ₂ hc.1 hagree, ihψ k ρ₁ ρ₂ hc.2 hagree]
  | or φ ψ ihφ ihψ =>
    intro k ρ₁ ρ₂ hc hagree
    simp only [SatT]
    rw [ihφ k ρ₁ ρ₂ hc.1 hagree, ihψ k ρ₁ ρ₂ hc.2 hagree]
  | all φ ih =>
    intro k ρ₁ ρ₂ hc hagree
    simp only [SatT]
    constructor
    · intro h a
      refine (ih (k + 1) (extendEnv ρ₁ a) (extendEnv ρ₂ a) hc ?_).mp (h a)
      intro i hi
      cases i with
      | zero => rfl
      | succ j => exact hagree j (by omega)
    · intro h a
      refine (ih (k + 1) (extendEnv ρ₁ a) (extendEnv ρ₂ a) hc ?_).mpr (h a)
      intro i hi
      cases i with
      | zero => rfl
      | succ j => exact hagree j (by omega)

private lemma termClosedAt_numeral (k n : Nat) : TermClosedAt k (numeral n) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ih

private lemma termClosedAt_lift (t : ArithTerm) :
    ∀ (k c : Nat), c ≤ k → TermClosedAt k t → TermClosedAt (k + 1) (liftTerm c t) := by
  induction t with
  | var i =>
    intro k c _ ht
    simp only [liftTerm]
    by_cases h : i < c
    · simp only [h, ↓reduceIte, TermClosedAt]
      simp only [TermClosedAt] at ht
      omega
    · simp only [h, ↓reduceIte, TermClosedAt]
      simp only [TermClosedAt] at ht
      omega
  | zero => intro _ _ _ _; trivial
  | succ t ih => intro k c hc ht; exact ih k c hc ht
  | add t u iht ihu => intro k c hc ht; exact ⟨iht k c hc ht.1, ihu k c hc ht.2⟩
  | mul t u iht ihu => intro k c hc ht; exact ⟨iht k c hc ht.1, ihu k c hc ht.2⟩
  | diag t ih => intro k c hc ht; exact ih k c hc ht

private lemma termClosedAt_subst (t : ArithTerm) :
    ∀ (k m : Nat) (s : ArithTerm),
      k ≤ m → TermClosedAt (m + 1) t → TermClosedAt m s → TermClosedAt m (substTerm k s t) := by
  induction t with
  | var i =>
    intro k m s hkm ht hs
    simp only [substTerm]
    by_cases heq : i = k
    · subst heq
      simpa using hs
    · have hbeq : (i == k) = false := beq_false_of_ne heq
      by_cases hlt : i < k
      · simp only [hbeq, hlt, ↓reduceIte]
        change i < m
        omega
      · simp only [hbeq, hlt, ↓reduceIte]
        change i - 1 < m
        simp only [TermClosedAt] at ht
        omega
  | zero => intro _ _ _ _ _ _; trivial
  | succ t ih => intro k m s hkm ht hs; exact ih k m s hkm ht hs
  | add t u iht ihu => intro k m s hkm ht hs; exact ⟨iht k m s hkm ht.1 hs, ihu k m s hkm ht.2 hs⟩
  | mul t u iht ihu => intro k m s hkm ht hs; exact ⟨iht k m s hkm ht.1 hs, ihu k m s hkm ht.2 hs⟩
  | diag t ih => intro k m s hkm ht hs; exact ih k m s hkm ht hs

private lemma closedAt_subst (φ : FormT) :
    ∀ (k m : Nat) (s : ArithTerm),
      k ≤ m → ClosedAt (m + 1) φ → TermClosedAt m s → ClosedAt m (substForm k s φ) := by
  induction φ with
  | eq t u =>
    intro k m s hkm hc hs
    exact ⟨termClosedAt_subst t k m s hkm hc.1 hs, termClosedAt_subst u k m s hkm hc.2 hs⟩
  | truth t =>
    intro k m s hkm hc hs
    exact termClosedAt_subst t k m s hkm hc hs
  | bot => intro _ _ _ _ _ _; trivial
  | imp φ ψ ihφ ihψ =>
    intro k m s hkm hc hs
    exact ⟨ihφ k m s hkm hc.1 hs, ihψ k m s hkm hc.2 hs⟩
  | and φ ψ ihφ ihψ =>
    intro k m s hkm hc hs
    exact ⟨ihφ k m s hkm hc.1 hs, ihψ k m s hkm hc.2 hs⟩
  | or φ ψ ihφ ihψ =>
    intro k m s hkm hc hs
    exact ⟨ihφ k m s hkm hc.1 hs, ihψ k m s hkm hc.2 hs⟩
  | all φ ih =>
    intro k m s hkm hc hs
    exact ih (k + 1) (m + 1) (liftTerm 0 s) (by omega) hc (termClosedAt_lift s m 0 (Nat.zero_le m) hs)

private lemma isBaseForm_subst (φ : FormT) :
    ∀ (k : Nat) (s : ArithTerm), IsBaseForm φ → IsBaseForm (substForm k s φ) := by
  induction φ with
  | eq _ _ => intro _ _ _; trivial
  | truth _ => intro _ _ h; exact False.elim h
  | bot => intro _ _ _; trivial
  | imp φ ψ ihφ ihψ => intro k s h; exact ⟨ihφ k s h.1, ihψ k s h.2⟩
  | and φ ψ ihφ ihψ => intro k s h; exact ⟨ihφ k s h.1, ihψ k s h.2⟩
  | or φ ψ ihφ ihψ => intro k s h; exact ⟨ihφ k s h.1, ihψ k s h.2⟩
  | all φ ih => intro k s h; exact ih (k + 1) (liftTerm 0 s) h

private lemma evalTerm_std_numeral (ρ : Nat → Nat) (n : Nat) :
    evalTerm stdModel ρ (numeral n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [numeral, evalTerm, ih]

private lemma evalStd_numeral (n : Nat) : evalStd (numeral n) = n :=
  evalTerm_std_numeral (fun _ => 0) n

private lemma termClosedAt_mono (t : ArithTerm) :
    ∀ (a b : Nat), a ≤ b → TermClosedAt a t → TermClosedAt b t := by
  induction t with
  | var i => intro a b hab ht; exact Nat.lt_of_lt_of_le ht hab
  | zero => intro _ _ _ _; trivial
  | succ t ih => intro a b hab ht; exact ih a b hab ht
  | add t u iht ihu => intro a b hab ht; exact ⟨iht a b hab ht.1, ihu a b hab ht.2⟩
  | mul t u iht ihu => intro a b hab ht; exact ⟨iht a b hab ht.1, ihu a b hab ht.2⟩
  | diag t ih => intro a b hab ht; exact ih a b hab ht

private lemma closedAt_mono (φ : FormT) :
    ∀ (a b : Nat), a ≤ b → ClosedAt a φ → ClosedAt b φ := by
  induction φ with
  | eq t u => intro a b hab hc; exact ⟨termClosedAt_mono t a b hab hc.1, termClosedAt_mono u a b hab hc.2⟩
  | truth t => intro a b hab hc; exact termClosedAt_mono t a b hab hc
  | bot => intro _ _ _ _; trivial
  | imp φ ψ ihφ ihψ => intro a b hab hc; exact ⟨ihφ a b hab hc.1, ihψ a b hab hc.2⟩
  | and φ ψ ihφ ihψ => intro a b hab hc; exact ⟨ihφ a b hab hc.1, ihψ a b hab hc.2⟩
  | or φ ψ ihφ ihψ => intro a b hab hc; exact ⟨ihφ a b hab hc.1, ihψ a b hab hc.2⟩
  | all φ ih => intro a b hab hc; exact ih (a + 1) (b + 1) (by omega) hc

private lemma diagonal_lemma (ψ : FormT) (hψ : ClosedAt 1 ψ) :
    ∃ γ : FormT, IsSentence γ ∧ (IsBaseForm ψ → IsBaseForm γ) ∧
      ∀ Tr : Nat → Prop,
        SatT stdModel Tr (fun _ => 0) γ ↔
        SatT stdModel Tr (fun _ => 0) (substForm 0 (numeral (encodeForm γ)) ψ) := by
  let θ : FormT := substForm 0 (.diag (.var 0)) ψ
  let k : Nat := encodeForm θ
  let γ : FormT := substForm 0 (numeral k) θ
  have hθc : ClosedAt 1 θ :=
    closedAt_subst ψ 0 1 (.diag (.var 0)) (by omega) (closedAt_mono ψ 1 2 (by omega) hψ)
      (by simp [TermClosedAt])
  have hγs : IsSentence γ :=
    closedAt_subst θ 0 0 (numeral k) (Nat.le_refl 0) hθc (termClosedAt_numeral 0 k)
  refine ⟨γ, hγs, fun hb => isBaseForm_subst θ 0 (numeral k) (isBaseForm_subst ψ 0 (.diag (.var 0)) hb), ?_⟩
  intro Tr
  have h1 : SatT stdModel Tr (fun _ => 0) γ ↔
      SatT stdModel Tr (extendEnv (fun _ => 0) k) θ := by
    have hs := satT_substForm stdModel Tr θ (fun _ => 0) 0 (numeral k)
    rw [insertEnv_zero, evalTerm_std_numeral] at hs
    exact hs
  have h2 : SatT stdModel Tr (extendEnv (fun _ => 0) k) θ ↔
      SatT stdModel Tr (extendEnv (extendEnv (fun _ => 0) k) (encodeForm γ)) ψ := by
    have hs := satT_substForm stdModel Tr ψ (extendEnv (fun _ => 0) k) 0 (.diag (.var 0))
    rw [insertEnv_zero] at hs
    have hd : evalTerm stdModel (extendEnv (fun _ => 0) k) (.diag (.var 0)) = encodeForm γ := by
      simp only [evalTerm, extendEnv, stdModel, k]
      exact diagFn_encodeForm θ
    rw [hd] at hs
    exact hs
  have h3 : SatT stdModel Tr (fun _ => 0) (substForm 0 (numeral (encodeForm γ)) ψ) ↔
      SatT stdModel Tr (extendEnv (fun _ => 0) (encodeForm γ)) ψ := by
    have hs := satT_substForm stdModel Tr ψ (fun _ => 0) 0 (numeral (encodeForm γ))
    rw [insertEnv_zero, evalTerm_std_numeral] at hs
    exact hs
  have h4 : SatT stdModel Tr (extendEnv (extendEnv (fun _ => 0) k) (encodeForm γ)) ψ ↔
      SatT stdModel Tr (extendEnv (fun _ => 0) (encodeForm γ)) ψ := by
    apply satT_agree_closed stdModel Tr ψ 1 _ _ hψ
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    rfl
  exact h1.trans (h2.trans (h4.trans h3.symm))

/-! ## Section 3: Tarski's Undefinability and Classical Liar Inconsistency -/

private lemma tarski_undefinability :
    ¬ ∃ τ : FormT, IsBaseForm τ ∧ ClosedAt 1 τ ∧
        ∀ φ : FormT, IsBaseForm φ → IsSentence φ →
          (SatBase stdModel (fun _ => 0) (substForm 0 (numeral (encodeForm φ)) τ) ↔
           SatBase stdModel (fun _ => 0) φ) := by
  rintro ⟨τ, hbase, hc1, hT⟩
  obtain ⟨γ, hγs, hγb, hdiag⟩ := diagonal_lemma (neg τ) ⟨hc1, trivial⟩
  have hγbase : IsBaseForm γ := hγb ⟨hbase, trivial⟩
  have h1 : SatBase stdModel (fun _ => 0) γ ↔
      ¬ SatBase stdModel (fun _ => 0) (substForm 0 (numeral (encodeForm γ)) τ) := by
    simpa [SatBase, neg, substForm, SatT] using hdiag (fun _ => False)
  have h2 := hT γ hγbase hγs
  have hself : SatBase stdModel (fun _ => 0) γ ↔ ¬ SatBase stdModel (fun _ => 0) γ :=
    h1.trans (not_congr h2)
  exact (fun h => (hself.mp h) h) (hself.mpr (fun h => (hself.mp h) h))

private lemma provT_id (Γ : FormT → Prop) (φ : FormT) : ProvT Γ (.imp φ φ) :=
  ProvT.mp _ _ (ProvT.mp _ _ (ProvT.s φ (.imp φ φ) φ) (ProvT.k φ (.imp φ φ))) (ProvT.k φ φ)

private lemma provT_comp (Γ : FormT → Prop) {φ ψ χ : FormT}
    (h1 : ProvT Γ (.imp φ ψ)) (h2 : ProvT Γ (.imp ψ χ)) : ProvT Γ (.imp φ χ) :=
  ProvT.mp _ _ (ProvT.mp _ _ (ProvT.s φ ψ χ) (ProvT.mp _ _ (ProvT.k (.imp ψ χ) φ) h2)) h1

private lemma provT_contract (Γ : FormT → Prop) {φ ψ : FormT}
    (h : ProvT Γ (.imp φ (.imp φ ψ))) : ProvT Γ (.imp φ ψ) :=
  ProvT.mp _ _ (ProvT.mp _ _ (ProvT.s φ φ ψ) h) (provT_id Γ φ)

private lemma substForm_liarTemplate (s : ArithTerm) :
    substForm 0 s liarTemplate = .imp (.truth (.diag s)) .bot := rfl

private lemma subst_liarTemplate_isSentence (n : Nat) :
    IsSentence (substForm 0 (numeral n) liarTemplate) := by
  have hc1 : ClosedAt 1 liarTemplate := by
    simp [liarTemplate, neg, ClosedAt, TermClosedAt]
  exact closedAt_subst liarTemplate 0 0 (numeral n) (Nat.le_refl 0) hc1 (termClosedAt_numeral 0 n)

private lemma liarSent_isSentence : IsSentence liarSent :=
  subst_liarTemplate_isSentence (encodeForm liarTemplate)

private lemma fullTB_inconsistent :
    ProvT (fun χ => FullTBSchema χ ∨ χ = liarDiagEq) .bot := by
  let Γ : FormT → Prop := fun χ => FullTBSchema χ ∨ χ = liarDiagEq
  let d : ArithTerm := .diag (numeral (encodeForm liarTemplate))
  let c : ArithTerm := numeral (encodeForm liarSent)
  have hliar_eq : liarSent = .imp (.truth d) .bot :=
    substForm_liarTemplate (numeral (encodeForm liarTemplate))
  have hdiag : ProvT Γ (.eq d c) := ProvT.ax liarDiagEq (Or.inr rfl)
  have hdiag_symm : ProvT Γ (.eq c d) := ProvT.mp _ _ (ProvT.eqSymm d c) hdiag
  have hTB : ProvT Γ (iffF (.truth c) liarSent) :=
    ProvT.ax _ (Or.inl ⟨liarSent, liarSent_isSentence, rfl⟩)
  have h1 : ProvT Γ (.imp (.truth c) (.imp (.truth d) .bot)) := by
    rw [← hliar_eq]
    exact ProvT.mp _ _ (ProvT.andElimL _ _) hTB
  have h2 : ProvT Γ (.imp (.imp (.truth d) .bot) (.truth c)) := by
    rw [← hliar_eq]
    exact ProvT.mp _ _ (ProvT.andElimR _ _) hTB
  have hdc : ProvT Γ (.imp (.truth d) (.truth c)) :=
    ProvT.mp _ _ (ProvT.eqSubstTruth d c) hdiag
  have hcd : ProvT Γ (.imp (.truth c) (.truth d)) :=
    ProvT.mp _ _ (ProvT.eqSubstTruth c d) hdiag_symm
  have hdd_bot : ProvT Γ (.imp (.truth d) (.imp (.truth d) .bot)) :=
    provT_comp Γ hdc h1
  have hnot_d : ProvT Γ (.imp (.truth d) .bot) :=
    provT_contract Γ hdd_bot
  have hc_true : ProvT Γ (.truth c) := ProvT.mp _ _ h2 hnot_d
  have hd_true : ProvT Γ (.truth d) := ProvT.mp _ _ hcd hc_true
  exact ProvT.mp _ _ hnot_d hd_true

/-! ## Section 4: Soundness, Conservativity of `CT⁻`, and Global Reflection -/

private lemma satT_base_irrel (M : Model) (Tr₁ Tr₂ : M.Dom → Prop) (φ : FormT) :
    IsBaseForm φ → ∀ ρ : Nat → M.Dom, SatT M Tr₁ ρ φ ↔ SatT M Tr₂ ρ φ := by
  induction φ with
  | eq _ _ => intro _ _; exact Iff.rfl
  | truth _ => intro h _; exact False.elim h
  | bot => intro _ _; exact Iff.rfl
  | imp φ ψ ihφ ihψ =>
    intro h ρ
    simp only [SatT]
    rw [ihφ h.1 ρ, ihψ h.2 ρ]
  | and φ ψ ihφ ihψ =>
    intro h ρ
    simp only [SatT]
    rw [ihφ h.1 ρ, ihψ h.2 ρ]
  | or φ ψ ihφ ihψ =>
    intro h ρ
    simp only [SatT]
    rw [ihφ h.1 ρ, ihψ h.2 ρ]
  | all φ ih =>
    intro h ρ
    simp only [SatT]
    constructor
    · intro hall a; exact (ih h (extendEnv ρ a)).mp (hall a)
    · intro hall a; exact (ih h (extendEnv ρ a)).mpr (hall a)

private lemma provT_sound (Γ : FormT → Prop) (φ : FormT) (h : ProvT Γ φ) :
    SemConseqArithT Γ φ := by
  intro M Tr _ hΓ
  induction h with
  | ax ψ hψ => exact hΓ ψ hψ
  | k _ _ => intro ha _; exact ha
  | s _ _ _ => intro hf hg ha; exact hf ha (hg ha)
  | dne _ =>
    intro hnn
    exact Classical.byContradiction hnn
  | andIntro _ _ => intro ha hb; exact ⟨ha, hb⟩
  | andElimL _ _ => intro hab; exact hab.1
  | andElimR _ _ => intro hab; exact hab.2
  | orIntroL _ _ => intro ha; exact Or.inl ha
  | orIntroR _ _ => intro hb; exact Or.inr hb
  | orElim _ _ _ =>
    intro ha hb hab
    cases hab with
    | inl h1 => exact ha h1
    | inr h2 => exact hb h2
  | eqRefl _ => rfl
  | eqSymm _ _ => intro heq; exact heq.symm
  | eqSubstTruth _ _ =>
    intro heq ht
    simp only [SatT] at heq ht ⊢
    rw [← heq]
    exact ht
  | allElim ψ t _ =>
    intro hall
    apply (satT_substForm M Tr ψ (fun _ => M.zeroI) 0 t).mpr
    rw [insertEnv_zero]
    exact hall (evalTerm M (fun _ => M.zeroI) t)
  | mp _ _ _ _ ih1 ih2 => exact ih1 ih2

private lemma ctMinus_conservative (Γ : FormT → Prop) (hΓb : ∀ ψ, Γ ψ → IsBaseForm ψ)
    (φ : FormT) (hφb : IsBaseForm φ) :
    SemConseqArithT (fun χ => Γ χ ∨ CTMinusAxioms χ) φ ↔ SemConseqArithBase Γ φ := by
  constructor
  · intro hT M hdn hM
    let Tr : M.Dom → Prop := fun d =>
      ∃ ψ : FormT, IsBaseForm ψ ∧ IsSentence ψ ∧
        evalTerm M (fun _ => M.zeroI) (numeral (encodeForm ψ)) = d ∧
        SatBase M (fun _ => M.zeroI) ψ
    have hTr_iff : ∀ ψ : FormT, IsBaseForm ψ → IsSentence ψ →
        (Tr (evalTerm M (fun _ => M.zeroI) (numeral (encodeForm ψ))) ↔
         SatBase M (fun _ => M.zeroI) ψ) := by
      intro ψ hψb hψs
      constructor
      · rintro ⟨ψ', _, _, heq, hsat⟩
        have hcode : encodeForm ψ' = encodeForm ψ := hdn _ _ heq
        have hψeq : ψ' = ψ := encodeForm_injective hcode
        subst hψeq
        exact hsat
      · intro hsat
        exact ⟨ψ, hψb, hψs, rfl, hsat⟩
    have hsatT : SatT M Tr (fun _ => M.zeroI) φ := by
      apply hT M Tr hdn
      intro χ hχ
      cases hχ with
      | inl hγ =>
        exact (satT_base_irrel M (fun _ => False) Tr χ (hΓb χ hγ) (fun _ => M.zeroI)).mp (hM χ hγ)
      | inr hct =>
        rcases hct with ⟨ψ, hψb, hψs, rfl⟩ | rfl |
          ⟨ψ₁, ψ₂, h1b, h1s, h2b, h2s, rfl⟩ |
          ⟨ψ₁, ψ₂, h1b, h1s, h2b, h2s, rfl⟩ |
          ⟨ψ₁, ψ₂, h1b, h1s, h2b, h2s, rfl⟩
        · have hb := hTr_iff ψ hψb hψs
          have hir := satT_base_irrel M (fun _ => False) Tr ψ hψb (fun _ => M.zeroI)
          simp only [iffF, SatT]
          exact ⟨fun h => hir.mp (hb.mp h), fun h => hb.mpr (hir.mpr h)⟩
        · simp only [neg, SatT]
          intro h
          exact (hTr_iff .bot trivial trivial).mp h
        · have h12 := hTr_iff (.and ψ₁ ψ₂) ⟨h1b, h2b⟩ ⟨h1s, h2s⟩
          have h1 := hTr_iff ψ₁ h1b h1s
          have h2 := hTr_iff ψ₂ h2b h2s
          simp only [iffF, SatT]
          exact ⟨fun h => let ⟨a, b⟩ := h12.mp h; ⟨h1.mpr a, h2.mpr b⟩,
                 fun ⟨a, b⟩ => h12.mpr ⟨h1.mp a, h2.mp b⟩⟩
        · have h12 := hTr_iff (.or ψ₁ ψ₂) ⟨h1b, h2b⟩ ⟨h1s, h2s⟩
          have h1 := hTr_iff ψ₁ h1b h1s
          have h2 := hTr_iff ψ₂ h2b h2s
          simp only [iffF, SatT]
          exact ⟨fun h => (h12.mp h).imp h1.mpr h2.mpr,
                 fun h => h12.mpr (h.imp h1.mp h2.mp)⟩
        · have h12 := hTr_iff (.imp ψ₁ ψ₂) ⟨h1b, h2b⟩ ⟨h1s, h2s⟩
          have h1 := hTr_iff ψ₁ h1b h1s
          have h2 := hTr_iff ψ₂ h2b h2s
          simp only [iffF, SatT]
          exact ⟨fun h a => h2.mpr ((h12.mp h) (h1.mp a)),
                 fun h => h12.mpr (fun ha => h2.mp (h (h1.mpr ha)))⟩
    exact (satT_base_irrel M (fun _ => False) Tr φ hφb (fun _ => M.zeroI)).mpr hsatT
  · intro hB M Tr hdn hM
    have hMbase : ∀ ψ, Γ ψ → SatBase M (fun _ => M.zeroI) ψ := by
      intro ψ hψ
      exact (satT_base_irrel M (fun _ => False) Tr ψ (hΓb ψ hψ) (fun _ => M.zeroI)).mpr
        (hM ψ (Or.inl hψ))
    exact (satT_base_irrel M (fun _ => False) Tr φ hφb (fun _ => M.zeroI)).mp (hB M hdn hMbase)

/-! ## Section 5: Provability-as-Truth and Failure of Negation-Completeness -/

private lemma provTruth_and (Γ : FormT → Prop) (φ ψ : FormT) (hφ : IsSentence φ) (hψ : IsSentence ψ) :
    ProvTruth Γ (encodeForm (.and φ ψ)) ↔
    ProvTruth Γ (encodeForm φ) ∧ ProvTruth Γ (encodeForm ψ) := by
  constructor
  · rintro ⟨χ, _, heq, hprov⟩
    have hχ : χ = .and φ ψ := encodeForm_injective heq
    subst hχ
    exact ⟨⟨φ, hφ, rfl, ProvT.mp _ _ (ProvT.andElimL φ ψ) hprov⟩,
           ⟨ψ, hψ, rfl, ProvT.mp _ _ (ProvT.andElimR φ ψ) hprov⟩⟩
  · rintro ⟨⟨φ', _, heq1, hp1⟩, ⟨ψ', _, heq2, hp2⟩⟩
    rcases (encodeForm_injective heq1).symm with rfl
    rcases (encodeForm_injective heq2).symm with rfl
    exact ⟨.and φ ψ, ⟨hφ, hψ⟩, rfl, ProvT.mp _ _ (ProvT.mp _ _ (ProvT.andIntro φ ψ) hp1) hp2⟩

private lemma provTruth_consistent (Γ : FormT → Prop) (hcon : ¬ ProvT Γ .bot) (φ : FormT) :
    ProvTruth Γ (encodeForm (neg φ)) → ¬ ProvTruth Γ (encodeForm φ) := by
  rintro ⟨ψ, _, heq1, hp1⟩ ⟨χ, _, heq2, hp2⟩
  rcases (encodeForm_injective heq1).symm with rfl
  rcases (encodeForm_injective heq2).symm with rfl
  exact hcon (ProvT.mp φ .bot hp1 hp2)

private lemma provT_contrapose (Γ : FormT → Prop) {A B : FormT}
    (hAB : ProvT Γ (.imp A B)) : ProvT Γ (.imp (neg B) (neg A)) :=
  ProvT.mp _ _
    (ProvT.mp _ _ (ProvT.s (neg B) (.imp A B) (neg A))
      (ProvT.mp _ _
        (ProvT.mp _ _ (ProvT.s (neg B) (.imp A (.imp B .bot)) (.imp (.imp A B) (.imp A .bot)))
          (ProvT.mp _ _ (ProvT.k _ (neg B)) (ProvT.s A B .bot)))
        (ProvT.k (neg B) A)))
    (ProvT.mp _ _ (ProvT.k (.imp A B) (neg B)) hAB)

private lemma provT_lem (Γ : FormT → Prop) (φ : FormT) : ProvT Γ (.or φ (neg φ)) := by
  let P : FormT := .or φ (neg φ)
  have h1 : ProvT Γ (.imp (neg P) (neg φ)) := provT_contrapose Γ (ProvT.orIntroL φ (neg φ))
  have h2 : ProvT Γ (.imp (neg P) P) := provT_comp Γ h1 (ProvT.orIntroR φ (neg φ))
  have hnnP : ProvT Γ (neg (neg P)) :=
    ProvT.mp _ _ (ProvT.mp _ _ (ProvT.s (neg P) P .bot) (provT_id Γ (neg P))) h2
  exact ProvT.mp _ _ (ProvT.dne P) hnnP

private lemma stdModel_distinctNumerals : DistinctNumerals stdModel := by
  intro m n h
  rw [evalTerm_std_numeral, evalTerm_std_numeral] at h
  exact h

private lemma stdModel_sat_baseArith (ψ : FormT) (hψ : BaseArith ψ) :
    SatBase stdModel (fun _ => 0) ψ := by
  cases hψ with
  | inl h =>
    subst h
    intro a heq
    exact Nat.succ_ne_zero a heq
  | inr h =>
    subst h
    intro a b heq
    exact Nat.succ.inj heq

private abbrev altModel : Model where
  Dom := Nat
  zeroI := 0
  succI := Nat.succ
  addI := fun _ _ => 1
  mulI := Nat.mul
  diagI := diagFn

private lemma evalTerm_alt_numeral (ρ : Nat → Nat) (n : Nat) :
    evalTerm altModel ρ (numeral n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [numeral, evalTerm]
    exact congrArg Nat.succ ih

private lemma altModel_distinctNumerals : DistinctNumerals altModel := by
  intro m n h
  rw [evalTerm_alt_numeral, evalTerm_alt_numeral] at h
  exact h

private lemma altModel_sat_baseArith (ψ : FormT) (hψ : BaseArith ψ) :
    SatBase altModel (fun _ => 0) ψ := by
  cases hψ with
  | inl h =>
    subst h
    intro a heq
    exact Nat.succ_ne_zero a heq
  | inr h =>
    subst h
    intro a b heq
    exact Nat.succ.inj heq

private lemma baseArith_incompleteness :
    ¬ ProvT BaseArith .bot
    ∧ IsSentence zeroAddZero
    ∧ ¬ ProvTruth BaseArith (encodeForm zeroAddZero)
    ∧ ¬ ProvTruth BaseArith (encodeForm (neg zeroAddZero))
    ∧ ProvTruth BaseArith (encodeForm (.or zeroAddZero (neg zeroAddZero))) := by
  have hcon : ¬ ProvT BaseArith .bot := by
    intro hbot
    exact provT_sound BaseArith .bot hbot stdModel (fun _ => False)
      stdModel_distinctNumerals stdModel_sat_baseArith
  have hs : IsSentence zeroAddZero := by
    simp [IsSentence, zeroAddZero, ClosedAt, TermClosedAt]
  have hnot_pos : ¬ ProvTruth BaseArith (encodeForm zeroAddZero) := by
    rintro ⟨χ, _, heq, hprov⟩
    have hχ : χ = zeroAddZero := encodeForm_injective heq
    subst hχ
    have hsat := provT_sound BaseArith zeroAddZero hprov altModel (fun _ => False)
      altModel_distinctNumerals altModel_sat_baseArith
    simp [zeroAddZero, SatT, evalTerm, altModel] at hsat
  have hnot_neg : ¬ ProvTruth BaseArith (encodeForm (neg zeroAddZero)) := by
    rintro ⟨χ, _, heq, hprov⟩
    have hχ : χ = neg zeroAddZero := encodeForm_injective heq
    subst hχ
    have hsat := provT_sound BaseArith (neg zeroAddZero) hprov stdModel (fun _ => False)
      stdModel_distinctNumerals stdModel_sat_baseArith
    exact hsat rfl
  have hlem : ProvTruth BaseArith (encodeForm (.or zeroAddZero (neg zeroAddZero))) :=
    ⟨.or zeroAddZero (neg zeroAddZero), ⟨hs, ⟨hs, trivial⟩⟩, rfl, provT_lem BaseArith zeroAddZero⟩
  exact ⟨hcon, hs, hnot_pos, hnot_neg, hlem⟩

/-! ## Section 6: Kripke's Strong Kleene (`K₃`) Fixed-Point Theory of Truth -/

mutual
  private lemma kripke_not_false : ∀ {φ : FormT}, KripkeTrue φ → ¬ KripkeFalse φ
    | _, .eq_t _ _ heq, .eq_f _ _ hne => hne heq
    | _, .truth_t _ ψ hψs heq _, .truth_f_noncode _ hnc => hnc ψ hψs heq
    | _, .truth_t _ ψ _ heq hT, .truth_f _ ψ' _ heq' hF => by
        have hψeq : ψ = ψ' := encodeForm_injective (heq.trans heq'.symm)
        subst hψeq
        exact kripke_not_false hT hF
    | _, .and_t _ _ hT1 _, .and_fl _ _ hF1 => kripke_not_false hT1 hF1
    | _, .and_t _ _ _ hT2, .and_fr _ _ hF2 => kripke_not_false hT2 hF2
    | _, .or_tl _ _ hT1, .or_f _ _ hF1 _ => kripke_not_false hT1 hF1
    | _, .or_tr _ _ hT2, .or_f _ _ _ hF2 => kripke_not_false hT2 hF2
    | _, .imp_tl _ _ hF1, .imp_f _ _ hT1 _ => kripke_not_true hF1 hT1
    | _, .imp_tr _ _ hT2, .imp_f _ _ _ hF2 => kripke_not_false hT2 hF2
    | _, .all_t _ hTall, .all_f _ n hFn => kripke_not_false (hTall n) hFn

  private lemma kripke_not_true : ∀ {φ : FormT}, KripkeFalse φ → ¬ KripkeTrue φ
    | _, .eq_f _ _ hne, .eq_t _ _ heq => hne heq
    | _, .truth_f_noncode _ hnc, .truth_t _ ψ hψs heq _ => hnc ψ hψs heq
    | _, .truth_f _ ψ _ heq hF, .truth_t _ ψ' _ heq' hT => by
        have hψeq : ψ = ψ' := encodeForm_injective (heq.trans heq'.symm)
        subst hψeq
        exact kripke_not_true hF hT
    | _, .and_fl _ _ hF1, .and_t _ _ hT1 _ => kripke_not_true hF1 hT1
    | _, .and_fr _ _ hF2, .and_t _ _ _ hT2 => kripke_not_true hF2 hT2
    | _, .or_f _ _ hF1 _, .or_tl _ _ hT1 => kripke_not_true hF1 hT1
    | _, .or_f _ _ _ hF2, .or_tr _ _ hT2 => kripke_not_true hF2 hT2
    | _, .imp_f _ _ hT1 _, .imp_tl _ _ hF1 => kripke_not_false hT1 hF1
    | _, .imp_f _ _ _ hF2, .imp_tr _ _ hT2 => kripke_not_true hF2 hT2
    | _, .all_f _ n hFn, .all_t _ hTall => kripke_not_true hFn (hTall n)
end

private lemma kripke_consistent (φ : FormT) : ¬ (KripkeTrue φ ∧ KripkeFalse φ) :=
  fun ⟨hT, hF⟩ => kripke_not_false hT hF

private lemma kripke_transparent (φ : FormT) (hφ : IsSentence φ) :
    (KripkeTrue (.truth (numeral (encodeForm φ))) ↔ KripkeTrue φ) ∧
    (KripkeFalse (.truth (numeral (encodeForm φ))) ↔ KripkeFalse φ) := by
  constructor
  · constructor
    · intro h
      cases h with
      | truth_t _ ψ _ heq hT =>
        rw [evalStd_numeral] at heq
        have hψ : ψ = φ := encodeForm_injective heq
        subst hψ
        exact hT
    · intro hT
      exact KripkeTrue.truth_t _ φ hφ (evalStd_numeral (encodeForm φ)).symm hT
  · constructor
    · intro h
      cases h with
      | truth_f_noncode _ hnc =>
        exact False.elim (hnc φ hφ (evalStd_numeral (encodeForm φ)).symm)
      | truth_f _ ψ _ heq hF =>
        rw [evalStd_numeral] at heq
        have hψ : ψ = φ := encodeForm_injective heq
        subst hψ
        exact hF
    · intro hF
      exact KripkeFalse.truth_f _ φ hφ (evalStd_numeral (encodeForm φ)).symm hF

private def formSize : FormT → Nat
  | .eq _ _ => 1
  | .truth _ => 1
  | .bot => 1
  | .imp φ ψ => formSize φ + formSize ψ + 1
  | .and φ ψ => formSize φ + formSize ψ + 1
  | .or φ ψ => formSize φ + formSize ψ + 1
  | .all φ => formSize φ + 1

private lemma formSize_subst (φ : FormT) :
    ∀ (k : Nat) (s : ArithTerm), formSize (substForm k s φ) = formSize φ := by
  induction φ with
  | eq _ _ => intro _ _; rfl
  | truth _ => intro _ _; rfl
  | bot => intro _ _; rfl
  | imp φ ψ ihφ ihψ => intro k s; simp [substForm, formSize, ihφ, ihψ]
  | and φ ψ ihφ ihψ => intro k s; simp [substForm, formSize, ihφ, ihψ]
  | or φ ψ ihφ ihψ => intro k s; simp [substForm, formSize, ihφ, ihψ]
  | all φ ih => intro k s; simp [substForm, formSize, ih]

private lemma kripke_classical_base_aux :
    ∀ (n : Nat) (φ : FormT), formSize φ ≤ n → IsBaseForm φ → IsSentence φ →
      (KripkeTrue φ ↔ SatBase stdModel (fun _ => 0) φ) ∧
      (KripkeFalse φ ↔ ¬ SatBase stdModel (fun _ => 0) φ) := by
  intro n
  induction n with
  | zero =>
    intro φ hsz _ _
    cases φ <;> simp [formSize] at hsz
  | succ m ih =>
    intro φ hsz hbase hsent
    cases φ with
    | eq t u =>
      constructor
      · constructor
        · intro h; cases h with | eq_t _ _ heq => exact heq
        · intro heq; exact KripkeTrue.eq_t t u heq
      · constructor
        · intro h; cases h with | eq_f _ _ hne => exact hne
        · intro hne; exact KripkeFalse.eq_f t u hne
    | truth _ => exact False.elim hbase
    | bot =>
      constructor
      · constructor
        · intro h; cases h
        · intro h; exact False.elim h
      · constructor
        · intro _ h; exact h
        · intro _; exact KripkeFalse.bot_f
    | imp ψ χ =>
      simp only [formSize] at hsz
      have hψ := ih ψ (by omega) hbase.1 hsent.1
      have hχ := ih χ (by omega) hbase.2 hsent.2
      constructor
      · constructor
        · intro h
          cases h with
          | imp_tl _ _ hF => intro hsat; exact False.elim (hψ.2.mp hF hsat)
          | imp_tr _ _ hT => intro _; exact hχ.1.mp hT
        · intro himp
          by_cases h1 : SatBase stdModel (fun _ => 0) ψ
          · exact KripkeTrue.imp_tr ψ χ (hχ.1.mpr (himp h1))
          · exact KripkeTrue.imp_tl ψ χ (hψ.2.mpr h1)
      · constructor
        · intro h himp
          cases h with
          | imp_f _ _ hT1 hF2 => exact hχ.2.mp hF2 (himp (hψ.1.mp hT1))
        · intro hnot
          have h1 : SatBase stdModel (fun _ => 0) ψ :=
            Classical.byContradiction (fun hn => hnot (fun h => False.elim (hn h)))
          have h2 : ¬ SatBase stdModel (fun _ => 0) χ := fun h => hnot (fun _ => h)
          exact KripkeFalse.imp_f ψ χ (hψ.1.mpr h1) (hχ.2.mpr h2)
    | and ψ χ =>
      simp only [formSize] at hsz
      have hψ := ih ψ (by omega) hbase.1 hsent.1
      have hχ := ih χ (by omega) hbase.2 hsent.2
      constructor
      · constructor
        · intro h; cases h with | and_t _ _ h1 h2 => exact ⟨hψ.1.mp h1, hχ.1.mp h2⟩
        · intro ⟨h1, h2⟩; exact KripkeTrue.and_t ψ χ (hψ.1.mpr h1) (hχ.1.mpr h2)
      · constructor
        · intro h ⟨h1, h2⟩
          cases h with
          | and_fl _ _ hF => exact hψ.2.mp hF h1
          | and_fr _ _ hF => exact hχ.2.mp hF h2
        · intro hnot
          by_cases h1 : SatBase stdModel (fun _ => 0) ψ
          · exact KripkeFalse.and_fr ψ χ (hχ.2.mpr (fun h2 => hnot ⟨h1, h2⟩))
          · exact KripkeFalse.and_fl ψ χ (hψ.2.mpr h1)
    | or ψ χ =>
      simp only [formSize] at hsz
      have hψ := ih ψ (by omega) hbase.1 hsent.1
      have hχ := ih χ (by omega) hbase.2 hsent.2
      constructor
      · constructor
        · intro h
          cases h with
          | or_tl _ _ h1 => exact Or.inl (hψ.1.mp h1)
          | or_tr _ _ h2 => exact Or.inr (hχ.1.mp h2)
        · intro h
          cases h with
          | inl h1 => exact KripkeTrue.or_tl ψ χ (hψ.1.mpr h1)
          | inr h2 => exact KripkeTrue.or_tr ψ χ (hχ.1.mpr h2)
      · constructor
        · intro h hor
          cases h with
          | or_f _ _ h1 h2 =>
            cases hor with
            | inl ha => exact hψ.2.mp h1 ha
            | inr hb => exact hχ.2.mp h2 hb
        · intro hnot
          exact KripkeFalse.or_f ψ χ
            (hψ.2.mpr (fun h1 => hnot (Or.inl h1)))
            (hχ.2.mpr (fun h2 => hnot (Or.inr h2)))
    | all ψ =>
      simp only [formSize] at hsz
      have hinst : ∀ k : Nat,
          (KripkeTrue (substForm 0 (numeral k) ψ) ↔
            SatBase stdModel (extendEnv (fun _ => 0) k) ψ) ∧
          (KripkeFalse (substForm 0 (numeral k) ψ) ↔
            ¬ SatBase stdModel (extendEnv (fun _ => 0) k) ψ) := by
        intro k
        have hszk : formSize (substForm 0 (numeral k) ψ) ≤ m := by
          rw [formSize_subst]; omega
        have hbk : IsBaseForm (substForm 0 (numeral k) ψ) := isBaseForm_subst ψ 0 (numeral k) hbase
        have hsk : IsSentence (substForm 0 (numeral k) ψ) :=
          closedAt_subst ψ 0 0 (numeral k) (Nat.le_refl 0) hsent (termClosedAt_numeral 0 k)
        have hrec := ih (substForm 0 (numeral k) ψ) hszk hbk hsk
        have hsat : SatBase stdModel (fun _ => 0) (substForm 0 (numeral k) ψ) ↔
            SatBase stdModel (extendEnv (fun _ => 0) k) ψ := by
          have hs := satT_substForm stdModel (fun _ => False) ψ (fun _ => 0) 0 (numeral k)
          rw [insertEnv_zero, evalTerm_std_numeral] at hs
          exact hs
        exact ⟨hrec.1.trans hsat, hrec.2.trans (not_congr hsat)⟩
      constructor
      · constructor
        · intro h a
          cases h with
          | all_t _ hall => exact (hinst a).1.mp (hall a)
        · intro hall
          exact KripkeTrue.all_t ψ (fun k => (hinst k).1.mpr (hall k))
      · constructor
        · intro h hall
          cases h with
          | all_f _ k hFk => exact (hinst k).2.mp hFk (hall k)
        · intro hnot
          have hex : ∃ k : Nat, ¬ SatBase stdModel (extendEnv (fun _ => 0) k) ψ := by
            exact Classical.byContradiction (fun hnex =>
              hnot (fun k => Classical.byContradiction (fun hnk => hnex ⟨k, hnk⟩)))
          rcases hex with ⟨k, hnk⟩
          exact KripkeFalse.all_f ψ k ((hinst k).2.mpr hnk)

private lemma kripke_classical_base (φ : FormT) (hb : IsBaseForm φ) (hs : IsSentence φ) :
    (KripkeTrue φ ↔ SatBase stdModel (fun _ => 0) φ) ∧
    (KripkeFalse φ ↔ ¬ SatBase stdModel (fun _ => 0) φ) :=
  kripke_classical_base_aux (formSize φ) φ (Nat.le_refl _) hb hs

private lemma kripke_liar_gap :
    IsSentence liarSent ∧ ¬ KripkeTrue liarSent ∧ ¬ KripkeFalse liarSent ∧ ¬ KripkeTrue (neg liarSent) := by
  let d : ArithTerm := .diag (numeral (encodeForm liarTemplate))
  have hliar_eq : liarSent = .imp (.truth d) .bot :=
    substForm_liarTemplate (numeral (encodeForm liarTemplate))
  have hd_eval : evalStd d = encodeForm liarSent := by
    simp only [d, evalStd, evalTerm, stdModel, evalTerm_std_numeral]
    exact diagFn_encodeForm liarTemplate
  have hnotT : ¬ KripkeTrue liarSent := by
    intro hT
    have hT' : KripkeTrue (.imp (.truth d) .bot) := by rwa [← hliar_eq]
    cases hT' with
    | imp_tl _ _ hF =>
      cases hF with
      | truth_f_noncode _ hnc => exact hnc liarSent liarSent_isSentence hd_eval.symm
      | truth_f _ ψ _ heq hFψ =>
        rw [hd_eval] at heq
        have hψ : ψ = liarSent := encodeForm_injective heq
        subst hψ
        exact kripke_not_false hT hFψ
    | imp_tr _ _ hbot => cases hbot
  have hnotF : ¬ KripkeFalse liarSent := by
    intro hF
    have hF' : KripkeFalse (.imp (.truth d) .bot) := by rwa [← hliar_eq]
    cases hF' with
    | imp_f _ _ hTd _ =>
      cases hTd with
      | truth_t _ ψ _ heq hTψ =>
        rw [hd_eval] at heq
        have hψ : ψ = liarSent := encodeForm_injective heq
        subst hψ
        exact hnotT hTψ
  have hnotNeg : ¬ KripkeTrue (neg liarSent) := by
    intro hTn
    cases hTn with
    | imp_tl _ _ hF => exact hnotF hF
    | imp_tr _ _ hbot => cases hbot
  exact ⟨liarSent_isSentence, hnotT, hnotF, hnotNeg⟩

theorem OMA.solution : type_of% @OMA.S_mo_388610.main := by
  refine ⟨decodeForm_encodeForm, diagonal_lemma, tarski_undefinability, fullTB_inconsistent,
    provT_sound, ?_, ?_, provTruth_and, ?_, baseArith_incompleteness,
    kripke_consistent, kripke_transparent, kripke_classical_base, kripke_liar_gap⟩
  · intro Γ hΓb φ hφb _
    exact ctMinus_conservative Γ hΓb φ hφb
  · intro Γ M Tr hrefl hnot hbot
    exact hnot (hrefl .bot hbot)
  · intro Γ hcon φ _
    exact provTruth_consistent Γ hcon φ
