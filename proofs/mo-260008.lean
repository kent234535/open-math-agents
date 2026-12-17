import OMAStatements.S_mo_260008

namespace OMA.S_mo_260008.Proof

open OMA.S_mo_260008

/-!
## Section 1: Constructive Binary Encoding / Decoding on `{0, ..., N - 1} → Bool`
-/

private def encodeBits : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | N + 1, α => encodeBits N α + if α N then 2 ^ N else 0

private def decodeBit (m i : Nat) : Bool :=
  (m / 2 ^ i) % 2 == 1

private def decodeBits (N m : Nat) : Nat → Bool :=
  fun i => if i < N then decodeBit m i else false

private lemma encodeBits_lt (N : Nat) (α : Nat → Bool) : encodeBits N α < 2 ^ N := by
  induction N with
  | zero => simp [encodeBits]
  | succ N ih =>
    simp only [encodeBits, Nat.pow_succ]
    cases α N <;> simp <;> omega

private lemma encodeBits_congr {N : Nat} {α β : Nat → Bool}
    (h : ∀ i, i < N → α i = β i) : encodeBits N α = encodeBits N β := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [encodeBits, ih (fun i hi => h i (by omega)), h N (by omega)]

private lemma decodeBit_add_pow_of_lt {m N i : Nat} (hi : i < N) (b : Bool) :
    decodeBit (m + if b then 2 ^ N else 0) i = decodeBit m i := by
  cases b with
  | false => simp [decodeBit]
  | true =>
    simp only [decodeBit, ↓reduceIte]
    have hpow : 2 ^ N = 2 ^ i * (2 * 2 ^ (N - 1 - i)) := by
      have h1 : 2 * 2 ^ (N - 1 - i) = 2 ^ (N - i) := by
        rw [← Nat.pow_succ']
        congr 1; omega
      rw [h1, ← Nat.pow_add]
      congr 1; omega
    have hpos : 0 < 2 ^ i := Nat.pow_pos (by omega)
    rw [hpow, Nat.add_mul_div_left _ _ hpos, Nat.add_mul_mod_self_left]

private lemma decodeBit_encodeBits (N : Nat) (α : Nat → Bool) :
    ∀ i, i < N → decodeBit (encodeBits N α) i = α i := by
  induction N with
  | zero => intro i hi; omega
  | succ N ih =>
    intro i hi
    simp only [encodeBits]
    by_cases hlt : i < N
    · rw [decodeBit_add_pow_of_lt hlt (α N)]
      exact ih i hlt
    · have heq : i = N := by omega
      rw [heq]
      have hlt_enc : encodeBits N α < 2 ^ N := encodeBits_lt N α
      have hpos : 0 < 2 ^ N := Nat.pow_pos (by omega)
      cases hα : α N with
      | false =>
        simp only [decodeBit, Nat.add_zero, Bool.false_eq_true, ↓reduceIte]
        rw [Nat.div_eq_of_lt hlt_enc]
        rfl
      | true =>
        simp only [decodeBit, ↓reduceIte]
        have hdiv : (encodeBits N α + 2 ^ N) / 2 ^ N = 1 := by
          have : encodeBits N α + 2 ^ N = encodeBits N α + 2 ^ N * 1 := by omega
          rw [this, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlt_enc]
        rw [hdiv]
        rfl

private lemma decodeBit_mod_pow {m N i : Nat} (hi : i < N) :
    decodeBit (m % 2 ^ N) i = decodeBit m i := by
  simp only [decodeBit]
  have hdiv : m = m % 2 ^ N + 2 ^ N * (m / 2 ^ N) := by
    have := Nat.div_add_mod m (2 ^ N); omega
  have hpow : 2 ^ N = 2 ^ i * (2 * 2 ^ (N - 1 - i)) := by
    have h1 : 2 * 2 ^ (N - 1 - i) = 2 ^ (N - i) := by
      rw [← Nat.pow_succ']; congr 1; omega
    rw [h1, ← Nat.pow_add]; congr 1; omega
  have hpos : 0 < 2 ^ i := Nat.pow_pos (by omega)
  conv_rhs => rw [hdiv]
  have hmul : 2 ^ N * (m / 2 ^ N) = 2 ^ i * (2 * (2 ^ (N - 1 - i) * (m / 2 ^ N))) := by
    rw [hpow]; simp only [Nat.mul_assoc]
  rw [hmul, Nat.add_mul_div_left _ _ hpos, Nat.add_mul_mod_self_left]

private lemma encodeBits_decodeBits :
    ∀ N m : Nat, m < 2 ^ N → encodeBits N (decodeBits N m) = m
  | 0, m, hm => by simp only [encodeBits, Nat.pow_zero] at hm ⊢; omega
  | N + 1, m, hm => by
    simp only [encodeBits]
    have hmod_lt : m % 2 ^ N < 2 ^ N := Nat.mod_lt m (Nat.pow_pos (by omega))
    have hcongr : encodeBits N (decodeBits (N + 1) m) = encodeBits N (decodeBits N (m % 2 ^ N)) := by
      refine encodeBits_congr fun i hi => ?_
      simp only [decodeBits, hi, show i < N + 1 by omega, ↓reduceIte]
      exact (decodeBit_mod_pow hi).symm
    rw [hcongr, encodeBits_decodeBits N (m % 2 ^ N) hmod_lt]
    have htop_lt : m / 2 ^ N < 2 := by
      rw [Nat.pow_succ] at hm
      exact Nat.div_lt_of_lt_mul hm
    have hdiv_mod := Nat.div_add_mod m (2 ^ N)
    simp only [decodeBits, Nat.lt_succ_self, ↓reduceIte, decodeBit]
    cases hq : m / 2 ^ N with
    | zero =>
      rw [hq, Nat.mul_zero, Nat.zero_add] at hdiv_mod
      simp [hdiv_mod]
    | succ q' =>
      have hq0 : q' = 0 := by omega
      subst hq0
      rw [hq, Nat.mul_one] at hdiv_mod
      simp only [beq_self_eq_true, ↓reduceIte]
      omega

/-!
## Section 2: `xorList` and Cellular `𝔽₂`-Coboundary Lemmas
-/

private lemma xorList_congr {k : Nat} {f g : Nat → Bool}
    (h : ∀ j, j < k → f j = g j) : xorList k f = xorList k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [xorList, ih (fun j hj => h j (by omega)), h k (by omega)]

private lemma xorList_false (k : Nat) : xorList k (fun _ => false) = false := by
  induction k with
  | zero => rfl
  | succ k ih => simp [xorList, ih]

private lemma xorList_single_true (k : Nat) :
    xorList (k + 1) (fun j => if j = 0 then true else false) = true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change xor (xorList (k + 1) (fun j => if j = 0 then true else false))
      (if k + 1 = 0 then true else false) = true
    rw [ih]
    rfl

private lemma xor_eq_false_iff (a b : Bool) : xor a b = false ↔ b = a := by
  cases a <;> cases b <;> decide

/-!
## Section 3: Closed Surface (`k = 0`) and Punctured Surface (`k ≥ 1`) Classification
-/

private lemma closed_surface_classification (n : Nat) :
    ¬ IsB2Zero n 0 ∧ HasCard (IsH1Class n 0) (2 ^ (2 - eulerChar n 0).toNat) := by
  have hexp : (2 - eulerChar n 0).toNat = n := by
    simp only [eulerChar]; omega
  rw [hexp]
  constructor
  · rintro ⟨_, _, h⟩
    simp only [coboundary1, xorList] at h
    exact Bool.noConfusion h
  · refine ⟨encodeBits n, decodeBits n, ?_, ?_⟩
    · intro α hα
      refine ⟨encodeBits_lt n α, ?_⟩
      funext i
      simp only [decodeBits]
      by_cases hi : i < n
      · simp only [hi, ↓reduceIte]
        exact decodeBit_encodeBits n α i hi
      · simp only [hi, ↓reduceIte]
        exact (hα.1 i (by omega)).symm
    · intro m hm
      refine ⟨⟨fun i hi => by simp only [decodeBits, show ¬ (i < n) by omega, ↓reduceIte], rfl⟩,
        encodeBits_decodeBits n m hm⟩

private lemma punctured_surface_classification (n k : Nat) (hk : 1 ≤ k) :
    IsB2Zero n k ∧
    HasCard (IsH1Class n k) (2 ^ (1 - eulerChar n k).toNat) ∧
    2 * 2 ^ (1 - eulerChar n k).toNat = 2 ^ (2 - eulerChar n k).toNat ∧
    2 ^ (1 - eulerChar n k).toNat ≠ 2 ^ (2 - eulerChar n k).toNat ∧
    (∀ α, IsH1Class n 0 α → IsH1Class n k (restrictClass n α)) ∧
    (∀ α β, IsH1Class n 0 α → IsH1Class n 0 β →
      restrictClass n α = restrictClass n β → α = β) ∧
    2 ^ (1 - eulerChar n (k + 1)).toNat = 2 * 2 ^ (1 - eulerChar n k).toNat := by
  cases k with
  | zero => omega
  | succ k' =>
    have hexp1 : (1 - eulerChar n (k' + 1)).toNat = n + k' := by
      simp only [eulerChar]; omega
    have hexp2 : (2 - eulerChar n (k' + 1)).toNat = n + k' + 1 := by
      simp only [eulerChar]; omega
    have hexp3 : (1 - eulerChar n (k' + 1 + 1)).toNat = n + k' + 1 := by
      simp only [eulerChar]; omega
    rw [hexp1, hexp2, hexp3]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨fun i => if i = n then true else false, ?_, ?_⟩
      · intro i hi
        have hne : i ≠ n := by omega
        simp [hne]
      · simp only [coboundary1]
        have hcongr : xorList (k' + 1) (fun j => if n + j = n then true else false) =
            xorList (k' + 1) (fun j => if j = 0 then true else false) := by
          refine xorList_congr fun j _ => ?_
          by_cases hj : j = 0
          · subst hj; simp
          · simp [hj]
        rw [hcongr]
        exact xorList_single_true k'
    · let dec : Nat → (Nat → Bool) := fun m i =>
        if i < n + k' then decodeBit m i
        else if i = n + k' then xorList k' (fun j => decodeBit m (n + j))
        else false
      refine ⟨encodeBits (n + k'), dec, ?_, ?_⟩
      · intro α hα
        refine ⟨encodeBits_lt (n + k') α, ?_⟩
        funext i
        dsimp only [dec]
        by_cases hlt : i < n + k'
        · simp only [hlt, ↓reduceIte]
          exact decodeBit_encodeBits (n + k') α i hlt
        · by_cases heq : i = n + k'
          · subst heq
            simp only [Nat.lt_irrefl, ↓reduceIte]
            have hcongr : xorList k' (fun j => decodeBit (encodeBits (n + k') α) (n + j)) =
                xorList k' (fun j => α (n + j)) := by
              refine xorList_congr fun j hj => ?_
              exact decodeBit_encodeBits (n + k') α (n + j) (by omega)
            rw [hcongr]
            have hcb := hα.2
            simp only [coboundary1, xorList] at hcb
            exact ((xor_eq_false_iff _ _).mp hcb).symm
          · simp only [hlt, heq, ↓reduceIte]
            exact (hα.1 i (by omega)).symm
      · intro m hm
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro i hi
          dsimp only [dec]
          have h1 : ¬ (i < n + k') := by omega
          have h2 : i ≠ n + k' := by omega
          simp [h1, h2]
        · simp only [coboundary1, xorList]
          have hcongr : xorList k' (fun j => dec m (n + j)) =
              xorList k' (fun j => decodeBit m (n + j)) := by
            refine xorList_congr fun j hj => ?_
            dsimp only [dec]
            have : n + j < n + k' := by omega
            simp [this]
          have hlast : dec m (n + k') = xorList k' (fun j => decodeBit m (n + j)) := by
            dsimp only [dec]; simp
          rw [hcongr, hlast]
          exact Bool.xor_self _
        · have hcongr : encodeBits (n + k') (dec m) = encodeBits (n + k') (decodeBits (n + k') m) := by
            refine encodeBits_congr fun i hi => ?_
            dsimp only [dec, decodeBits]
            simp [hi]
          rw [hcongr]
          exact encodeBits_decodeBits (n + k') m hm
    · rw [Nat.pow_succ]; omega
    · rw [Nat.pow_succ]
      have hpos : 0 < 2 ^ (n + k') := Nat.pow_pos (by omega)
      omega
    · intro α _
      refine ⟨fun i hi => by simp only [restrictClass, show ¬ (i < n) by omega, ↓reduceIte], ?_⟩
      simp only [coboundary1]
      have hcongr : xorList (k' + 1) (fun j => restrictClass n α (n + j)) =
          xorList (k' + 1) (fun _ => false) := by
        refine xorList_congr fun j _ => ?_
        simp only [restrictClass, show ¬ (n + j < n) by omega, ↓reduceIte]
      rw [hcongr]
      exact xorList_false (k' + 1)
    · intro α β hα hβ hreq
      funext i
      by_cases hi : i < n
      · have := congrFun hreq i
        simp only [restrictClass, hi, ↓reduceIte] at this
        exact this
      · rw [hα.1 i (by omega), hβ.1 i (by omega)]
    · rw [Nat.pow_succ]; omega

private lemma once_punctured_bijection (n : Nat) :
    (∀ β, IsH1Class n 1 β → ∃ α, IsH1Class n 0 α ∧ restrictClass n α = β) ∧
    2 ^ (1 - eulerChar n 1).toNat = 2 ^ (2 - eulerChar n 0).toNat := by
  constructor
  · intro β hβ
    refine ⟨restrictClass n β, ?_, ?_⟩
    · refine ⟨fun i hi => by simp only [restrictClass, show ¬ (i < n) by omega, ↓reduceIte], rfl⟩
    · funext i
      simp only [restrictClass]
      by_cases hi : i < n
      · simp [hi]
      · simp only [hi, ↓reduceIte]
        by_cases heq : i = n
        · subst heq
          have hcb := hβ.2
          simp only [coboundary1, xorList, Bool.false_xor] at hcb
          exact hcb.symm
        · exact (hβ.1 i (by omega)).symm
  · have h1 : (1 - eulerChar n 1).toNat = n := by simp only [eulerChar]; omega
    have h2 : (2 - eulerChar n 0).toNat = n := by simp only [eulerChar]; omega
    rw [h1, h2]

/-!
## Section 4: Final Assembly
-/

private theorem main_proved : type_of% @OMA.S_mo_260008.main :=
  fun n =>
    ⟨closed_surface_classification n,
     fun k hk => punctured_surface_classification n k hk,
     once_punctured_bijection n⟩

end OMA.S_mo_260008.Proof

theorem OMA.solution : type_of% @OMA.S_mo_260008.main :=
  OMA.S_mo_260008.Proof.main_proved
