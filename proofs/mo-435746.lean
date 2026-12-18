import OMAStatements.S_mo_435746

namespace OMA.P_mo_435746

open OMA.S_mo_435746

/-! ### Section 1: Cantor Pairing Properties -/

private theorem tri_even (m : Nat) : 2 * (m * (m + 1) / 2) = m * (m + 1) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    have h1 : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by
      have : (k + 1) * (k + 2) = (k + 1) * k + (k + 1) * 2 := Nat.mul_add (k + 1) k 2
      rw [this, Nat.mul_comm (k + 1) k, Nat.mul_comm (k + 1) 2]
    rw [h1]
    omega

private theorem two_mul_pair (a b : Nat) :
    2 * pair a b = (a + b) * (a + b + 1) + 2 * b := by
  unfold pair
  have h := tri_even (a + b)
  omega

private theorem pair_eq_iff (a b p : Nat) :
    pair a b = p ↔ 2 * p = (a + b) * (a + b + 1) + 2 * b := by
  have h := two_mul_pair a b
  omega

private theorem pair_ge_sum (a b : Nat) : a + b ≤ pair a b := by
  unfold pair
  have h : a + b ≤ (a + b) * (a + b + 1) / 2 := by
    have h1 := tri_even (a + b)
    have h2 : 2 * (a + b) ≤ (a + b) * (a + b + 1) := by
      cases hsum : a + b with
      | zero => simp
      | succ m =>
        have : 2 * (m + 1) ≤ (m + 1) * (m + 2) := by
          rw [Nat.mul_comm 2 (m + 1)]
          exact Nat.mul_le_mul_left (m + 1) (by omega)
        exact this
    omega
  omega

private theorem unpairFuel_pair_aux (a b : Nat) :
    ∀ d k fuel, k + d = a + b → d ≤ fuel →
      unpairFuel fuel (((a + b) * (a + b + 1) - k * (k + 1)) / 2 + b) k = (a, b) := by
  intro d
  induction d with
  | zero =>
    intro k fuel hkd _
    have hk : k = a + b := by omega
    subst hk
    have hr : ((a + b) * (a + b + 1) - (a + b) * (a + b + 1)) / 2 + b = b := by simp
    rw [hr]
    cases fuel with
    | zero =>
      simp [unpairFuel]
    | succ f =>
      simp [unpairFuel, Nat.le_add_left]
  | succ d ih =>
    intro k fuel hkd hfuel
    cases fuel with
    | zero => omega
    | succ f =>
      have hk_lt : k < a + b := by omega
      have hsub : k * (k + 1) + 2 * (k + 1) ≤ (a + b) * (a + b + 1) := by
        have h1 : (k + 1) * (k + 2) ≤ (a + b) * (a + b + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        have h2 : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by
          have := Nat.mul_add (k + 1) k 2
          rw [this, Nat.mul_comm (k + 1) k, Nat.mul_comm (k + 1) 2]
        omega
      have hev1 := tri_even (a + b)
      have hev2 := tri_even k
      have hev3 := tri_even (k + 1)
      have hstep_val :
          ((a + b) * (a + b + 1) - k * (k + 1)) / 2 + b - (k + 1) =
          ((a + b) * (a + b + 1) - (k + 1) * (k + 2)) / 2 + b := by
        have h2 : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by
          have := Nat.mul_add (k + 1) k 2
          rw [this, Nat.mul_comm (k + 1) k, Nat.mul_comm (k + 1) 2]
        omega
      have hnotle : ¬ (((a + b) * (a + b + 1) - k * (k + 1)) / 2 + b ≤ k) := by
        omega
      simp only [unpairFuel, hnotle, ↓reduceIte, hstep_val]
      exact ih (k + 1) f (by omega) (by omega)

private theorem unpair1_pair (a b : Nat) : unpair1 (pair a b) = a := by
  unfold unpair1
  have h := unpairFuel_pair_aux a b (a + b) 0 (pair a b) (by omega) (pair_ge_sum a b)
  simp only [Nat.zero_mul, Nat.sub_zero] at h
  have hp : (a + b) * (a + b + 1) / 2 + b = pair a b := rfl
  rw [hp] at h
  rw [h]

private theorem unpair2_pair (a b : Nat) : unpair2 (pair a b) = b := by
  unfold unpair2
  have h := unpairFuel_pair_aux a b (a + b) 0 (pair a b) (by omega) (pair_ge_sum a b)
  simp only [Nat.zero_mul, Nat.sub_zero] at h
  have hp : (a + b) * (a + b + 1) / 2 + b = pair a b := rfl
  rw [hp] at h
  rw [h]

private theorem pair_unpairFuel_aux :
    ∀ fuel r k, r ≤ fuel →
      pair (unpairFuel fuel r k).1 (unpairFuel fuel r k).2 = k * (k + 1) / 2 + r := by
  intro fuel
  induction fuel with
  | zero =>
    intro r k hr
    have hr0 : r = 0 := by omega
    subst hr0
    simp [unpairFuel, pair]
  | succ f ih =>
    intro r k hr
    by_cases hle : r ≤ k
    · simp only [unpairFuel, hle, ↓reduceIte, pair]
      have hsum : k - r + r = k := by omega
      rw [hsum]
    · simp only [unpairFuel, hle, ↓reduceIte]
      have hr' : r - (k + 1) ≤ f := by omega
      rw [ih (r - (k + 1)) (k + 1) hr']
      have hev1 := tri_even k
      have hev2 := tri_even (k + 1)
      have h2 : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by
        have := Nat.mul_add (k + 1) k 2
        rw [this, Nat.mul_comm (k + 1) k, Nat.mul_comm (k + 1) 2]
      omega

private theorem pair_unpair (z : Nat) : pair (unpair1 z) (unpair2 z) = z := by
  unfold unpair1 unpair2
  have h := pair_unpairFuel_aux z z 0 (Nat.le_refl z)
  simpa using h

private theorem pair_inj {a₁ b₁ a₂ b₂ : Nat} (h : pair a₁ b₁ = pair a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have h1 : unpair1 (pair a₁ b₁) = unpair1 (pair a₂ b₂) := congrArg unpair1 h
  have h2 : unpair2 (pair a₁ b₁) = unpair2 (pair a₂ b₂) := congrArg unpair2 h
  rw [unpair1_pair, unpair1_pair] at h1
  rw [unpair2_pair, unpair2_pair] at h2
  exact ⟨h1, h2⟩

/-! ### Section 2: Kleene's Second Algebra (`K2App`) -/

private theorem rawPrefix_eq_of_prefix {β β' : Nat → Nat} {k : Nat}
    (h : ∀ j, j < k → β' j = β j) :
    ∀ j, j ≤ k → rawPrefix β' j = rawPrefix β j := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    simp only [rawPrefix]
    rw [ih (by omega), h m (by omega)]

private theorem k2App_det (α β γ₁ γ₂ : Nat → Nat)
    (h₁ : K2App α β γ₁) (h₂ : K2App α β γ₂) : γ₁ = γ₂ := by
  funext n
  rcases h₁ n with ⟨k₁, hz₁, hv₁⟩
  rcases h₂ n with ⟨k₂, hz₂, hv₂⟩
  by_cases hlt : k₁ < k₂
  · have := hz₂ k₁ hlt
    omega
  · by_cases hgt : k₂ < k₁
    · have := hz₁ k₂ hgt
      omega
    · have heq : k₁ = k₂ := by omega
      subst heq
      omega

private theorem k2App_cont (α β γ : Nat → Nat) (h : K2App α β γ) :
    ∀ n, ∃ k, ∀ β' γ', (∀ j, j < k → β' j = β j) → K2App α β' γ' → γ' n = γ n := by
  intro n
  rcases h n with ⟨k, hz, hv⟩
  refine ⟨k, fun β' γ' hpref h' => ?_⟩
  have hraw := rawPrefix_eq_of_prefix hpref
  rcases h' n with ⟨k', hz', hv'⟩
  by_cases hlt : k < k'
  · have h0 := hz' k hlt
    rw [hraw k (Nat.le_refl k)] at h0
    omega
  · by_cases hgt : k' < k
    · have h0 := hz k' hgt
      rw [hraw k' (by omega)] at hv'
      omega
    · have heq : k' = k := by omega
      rw [heq] at hv'
      rw [hraw k (Nat.le_refl k)] at hv'
      omega

private def k2Pair (α₁ α₂ : Nat → Nat) : Nat → Nat :=
  fun n => if n % 2 = 0 then α₁ (n / 2) else α₂ (n / 2)

private theorem k2Fst_k2Pair (α₁ α₂ : Nat → Nat) : k2Fst (k2Pair α₁ α₂) = α₁ := by
  funext n
  simp [k2Fst, k2Pair]

private theorem k2Snd_k2Pair (α₁ α₂ : Nat → Nat) : k2Snd (k2Pair α₁ α₂) = α₂ := by
  funext n
  simp only [k2Snd, k2Pair]
  have h1 : (2 * n + 1) % 2 ≠ 0 := by omega
  have h2 : (2 * n + 1) / 2 = n := by omega
  rw [if_neg h1, h2]

private def k2Cons (a : Nat) (α : Nat → Nat) : Nat → Nat
  | 0 => a
  | n + 1 => α n

private theorem k2Tail_k2Cons (a : Nat) (α : Nat → Nat) : k2Tail (k2Cons a α) = α := by
  funext n
  rfl

private def k2Glue (f : Nat → Nat → Nat) : Nat → Nat :=
  fun z => f (unpair1 z) (unpair2 z)

private theorem k2Slice_k2Glue (f : Nat → Nat → Nat) (n : Nat) :
    k2Slice (k2Glue f) n = f n := by
  funext m
  simp [k2Slice, k2Glue, unpair1_pair, unpair2_pair]

private def k2Const (γ : Nat → Nat) : Nat → Nat :=
  fun z => γ (unpair1 z) + 1

private theorem k2App_k2Const (γ β : Nat → Nat) : K2App (k2Const γ) β γ := by
  intro n
  refine ⟨0, fun j hj => by omega, ?_⟩
  simp [k2Const, unpair1_pair]

/-! ### Section 3: Classical Equivalence and Constructive Soundness -/

private theorem realizes_iff_holds (O : Nat → Nat → Prop) (φ : ArithFormula) :
    ∀ ρ, (∃ α, Realizes O α ρ φ) ↔ Holds O ρ φ := by
  induction φ with
  | eq s t =>
    intro ρ
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h; exact ⟨fun _ => 0, h⟩
  | bot =>
    intro ρ
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h; exact False.elim h
  | pred idx t =>
    intro ρ
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h; exact ⟨fun _ => 0, h⟩
  | conj φ ψ ih₁ ih₂ =>
    intro ρ
    constructor
    · rintro ⟨α, h₁, h₂⟩
      exact ⟨(ih₁ ρ).mp ⟨k2Fst α, h₁⟩, (ih₂ ρ).mp ⟨k2Snd α, h₂⟩⟩
    · rintro ⟨h₁, h₂⟩
      rcases (ih₁ ρ).mpr h₁ with ⟨α₁, hα₁⟩
      rcases (ih₂ ρ).mpr h₂ with ⟨α₂, hα₂⟩
      refine ⟨k2Pair α₁ α₂, ?_, ?_⟩
      · rw [k2Fst_k2Pair]; exact hα₁
      · rw [k2Snd_k2Pair]; exact hα₂
  | disj φ ψ ih₁ ih₂ =>
    intro ρ
    constructor
    · rintro ⟨α, ⟨_, h₁⟩ | ⟨_, h₂⟩⟩
      · exact Or.inl ((ih₁ ρ).mp ⟨k2Tail α, h₁⟩)
      · exact Or.inr ((ih₂ ρ).mp ⟨k2Tail α, h₂⟩)
    · rintro (h₁ | h₂)
      · rcases (ih₁ ρ).mpr h₁ with ⟨α₁, hα₁⟩
        refine ⟨k2Cons 0 α₁, Or.inl ⟨rfl, ?_⟩⟩
        rw [k2Tail_k2Cons]; exact hα₁
      · rcases (ih₂ ρ).mpr h₂ with ⟨α₂, hα₂⟩
        refine ⟨k2Cons 1 α₂, Or.inr ⟨(by intro h; cases h), ?_⟩⟩
        rw [k2Tail_k2Cons]; exact hα₂
  | imp φ ψ ih₁ ih₂ =>
    intro ρ
    constructor
    · rintro ⟨α, hα⟩ hφ
      rcases (ih₁ ρ).mpr hφ with ⟨β, hβ⟩
      rcases hα β hβ with ⟨γ, _, hγ⟩
      exact (ih₂ ρ).mp ⟨γ, hγ⟩
    · intro himp
      by_cases hφ : Holds O ρ φ
      · rcases (ih₂ ρ).mpr (himp hφ) with ⟨γ, hγ⟩
        exact ⟨k2Const γ, fun β _ => ⟨γ, k2App_k2Const γ β, hγ⟩⟩
      · refine ⟨fun _ => 0, fun β hβ => ?_⟩
        exact False.elim (hφ ((ih₁ ρ).mp ⟨β, hβ⟩))
  | all φ ih =>
    intro ρ
    constructor
    · rintro ⟨α, hα⟩ n
      exact (ih (consEnv n ρ)).mp ⟨k2Slice α n, hα n⟩
    · intro hall
      have hch : ∀ n, ∃ α, Realizes O α (consEnv n ρ) φ :=
        fun n => (ih (consEnv n ρ)).mpr (hall n)
      let f : Nat → Nat → Nat := fun n => Classical.choose (hch n)
      have hf : ∀ n, Realizes O (f n) (consEnv n ρ) φ := fun n => Classical.choose_spec (hch n)
      refine ⟨k2Glue f, fun n => ?_⟩
      rw [k2Slice_k2Glue]
      exact hf n
  | ex φ ih =>
    intro ρ
    constructor
    · rintro ⟨α, hα⟩
      exact ⟨α 0, (ih (consEnv (α 0) ρ)).mp ⟨k2Tail α, hα⟩⟩
    · rintro ⟨n, hn⟩
      rcases (ih (consEnv n ρ)).mpr hn with ⟨α, hα⟩
      refine ⟨k2Cons n α, ?_⟩
      simp only [Realizes, k2Tail_k2Cons]
      exact hα

private theorem constructivelyTrue_sound (O : Nat → Nat → Prop) (φ : ArithFormula) (ρ : Nat → Nat)
    (h : ConstructivelyTrue O ρ φ) : Holds O ρ φ := by
  rcases h with ⟨α, _, hα⟩
  exact (realizes_iff_holds O φ ρ).mp ⟨α, hα⟩

/-! ### Section 4: Kleene Partial Recursive Codes, Undecidability, and `K2TuringRed` -/

private theorem rfindAux_some_iff (f : Nat → Option Nat) :
    ∀ rem start k,
      rfindAux f rem start = some k ↔
        start ≤ k ∧ k < start + rem ∧ f k = some 0 ∧
        ∀ j, start ≤ j → j < k → ∃ v, f j = some (v + 1) := by
  intro rem
  induction rem with
  | zero =>
    intro start k
    simp [rfindAux]
    omega
  | succ r ih =>
    intro start k
    simp only [rfindAux]
    cases hf : f start with
    | none =>
      constructor
      · intro h; cases h
      · rintro ⟨hge, _, hfk, hprev⟩
        by_cases heq : start = k
        · subst heq; rw [hf] at hfk; cases hfk
        · rcases hprev start (Nat.le_refl _) (by omega) with ⟨v, hv⟩
          rw [hf] at hv; cases hv
    | some v =>
      cases v with
      | zero =>
        constructor
        · intro h
          injection h with hsk
          subst hsk
          exact ⟨Nat.le_refl _, by omega, hf, fun j h1 h2 => by omega⟩
        · rintro ⟨hge, _, _, hprev⟩
          by_cases heq : start = k
          · subst heq; rfl
          · rcases hprev start (Nat.le_refl _) (by omega) with ⟨w, hw⟩
            rw [hf] at hw; cases hw
      | succ w =>
        rw [ih (start + 1) k]
        constructor
        · rintro ⟨hge, hlt, hfk, hprev⟩
          refine ⟨by omega, by omega, hfk, fun j h1 h2 => ?_⟩
          by_cases hj : j = start
          · subst hj; exact ⟨w, hf⟩
          · exact hprev j (by omega) h2
        · rintro ⟨hge, hlt, hfk, hprev⟩
          have hne : start ≠ k := by
            intro heq; subst heq; rw [hf] at hfk; cases hfk
          exact ⟨by omega, by omega, hfk, fun j h1 h2 => hprev j (by omega) h2⟩

private theorem rfindAux_none_iff (f : Nat → Option Nat) :
    ∀ rem start,
      rfindAux f rem start = none ↔
        ∀ k, start ≤ k → k < start + rem →
          (∃ j, start ≤ j ∧ j < k + 1 ∧ f j = none) ∨ (∃ v, f k = some (v + 1)) := by
  intro rem
  induction rem with
  | zero =>
    intro start
    simp [rfindAux]
    omega
  | succ r ih =>
    intro start
    simp only [rfindAux]
    cases hf : f start with
    | none =>
      constructor
      · intro _ k h1 _
        exact Or.inl ⟨start, Nat.le_refl _, by omega, hf⟩
      · intro _; rfl
    | some v =>
      cases v with
      | zero =>
        constructor
        · intro h; cases h
        · intro hall
          rcases hall start (Nat.le_refl _) (by omega) with ⟨j, h1, h2, hj⟩ | ⟨w, hw⟩
          · have hjs : j = start := by omega
            subst hjs; rw [hf] at hj; cases hj
          · rw [hf] at hw; cases hw
      | succ w =>
        rw [ih (start + 1)]
        constructor
        · intro hall k h1 h2
          by_cases hk : k = start
          · subst hk; exact Or.inr ⟨w, hf⟩
          · rcases hall k (by omega) (by omega) with ⟨j, hj1, hj2, hfj⟩ | hw
            · exact Or.inl ⟨j, by omega, hj2, hfj⟩
            · exact Or.inr hw
        · intro hall k h1 h2
          rcases hall k (by omega) (by omega) with ⟨j, hj1, hj2, hfj⟩ | hw
          · have hne : j ≠ start := by
              intro hjs; subst hjs; rw [hf] at hfj; cases hfj
            exact Or.inl ⟨j, by omega, hj2, hfj⟩
          · exact Or.inr hw

private theorem evalCode_mono :
    ∀ s s' e n v, s ≤ s' → evalCode s e n = some v → evalCode s' e n = some v := by
  intro s
  induction s with
  | zero =>
    intro s' e n v _ h
    simp [evalCode] at h
  | succ s ih =>
    intro s' e n v hle h
    cases s' with
    | zero => omega
    | succ s' =>
      have hss : s ≤ s' := by omega
      simp only [evalCode] at h ⊢
      cases htag : unpair1 e with
      | zero => simpa [htag] using h
      | succ t1 =>
        cases t1 with
        | zero => simpa [htag] using h
        | succ t2 =>
          cases t2 with
          | zero => simpa [htag] using h
          | succ t3 =>
            cases t3 with
            | zero => simpa [htag] using h
            | succ t4 =>
              cases t4 with
              | zero =>
                simp only [htag] at h ⊢
                cases h1 : evalCode s (unpair1 (unpair2 e)) n with
                | none => rw [h1] at h; cases h
                | some v1 =>
                  cases h2 : evalCode s (unpair2 (unpair2 e)) n with
                  | none => rw [h1, h2] at h; cases h
                  | some v2 =>
                    rw [h1, h2] at h
                    rw [ih s' _ _ _ hss h1, ih s' _ _ _ hss h2]
                    exact h
              | succ t5 =>
                cases t5 with
                | zero =>
                  simp only [htag] at h ⊢
                  cases h2 : evalCode s (unpair2 (unpair2 e)) n with
                  | none => rw [h2] at h; cases h
                  | some v2 =>
                    rw [h2] at h
                    rw [ih s' _ _ _ hss h2]
                    exact ih s' _ _ _ hss h
                | succ t6 =>
                  cases t6 with
                  | zero =>
                    simp only [htag] at h ⊢
                    cases hy : unpair2 n with
                    | zero =>
                      simp only [hy] at h ⊢
                      exact ih s' _ _ _ hss h
                    | succ y' =>
                      simp only [hy] at h ⊢
                      cases hrec : evalCode s e (pair (unpair1 n) y') with
                      | none => rw [hrec] at h; cases h
                      | some r =>
                        rw [hrec] at h
                        rw [ih s' _ _ _ hss hrec]
                        exact ih s' _ _ _ hss h
                  | succ t7 =>
                    simp only [htag] at h ⊢
                    rw [rfindAux_some_iff] at h ⊢
                    rcases h with ⟨h0, hlt, hfk, hprev⟩
                    refine ⟨h0, by omega, ih s' _ _ _ hss hfk, fun j hj1 hj2 => ?_⟩
                    rcases hprev j hj1 hj2 with ⟨w, hw⟩
                    exact ⟨w, ih s' _ _ _ hss hw⟩

private theorem evalCode_det {s₁ s₂ e n v₁ v₂ : Nat}
    (h₁ : evalCode s₁ e n = some v₁) (h₂ : evalCode s₂ e n = some v₂) : v₁ = v₂ := by
  have hm₁ := evalCode_mono s₁ (max s₁ s₂) e n v₁ (Nat.le_max_left s₁ s₂) h₁
  have hm₂ := evalCode_mono s₂ (max s₁ s₂) e n v₂ (Nat.le_max_right s₁ s₂) h₂
  rw [hm₁] at hm₂
  injection hm₂

private def mkZero : Nat := pair 0 0
private def mkSucc : Nat := pair 1 0
private def mkLeft : Nat := pair 2 0
private def mkRight : Nat := pair 3 0
private def mkPair (c1 c2 : Nat) : Nat := pair 4 (pair c1 c2)
private def mkComp (c1 c2 : Nat) : Nat := pair 5 (pair c1 c2)
private def mkPrec (c1 c2 : Nat) : Nat := pair 6 (pair c1 c2)
private def mkRfind (c : Nat) : Nat := pair 7 c

private theorem eval_mkZero (s n : Nat) : evalCode (s + 1) mkZero n = some 0 := by
  simp [evalCode, mkZero, unpair1_pair]

private theorem eval_mkSucc (s n : Nat) : evalCode (s + 1) mkSucc n = some (n + 1) := by
  simp [evalCode, mkSucc, unpair1_pair]

private theorem eval_mkLeft (s n : Nat) : evalCode (s + 1) mkLeft n = some (unpair1 n) := by
  simp [evalCode, mkLeft, unpair1_pair]

private theorem eval_mkRight (s n : Nat) : evalCode (s + 1) mkRight n = some (unpair2 n) := by
  simp [evalCode, mkRight, unpair1_pair]

private theorem eval_mkPair (s c1 c2 n : Nat) :
    evalCode (s + 1) (mkPair c1 c2) n =
      match evalCode s c1 n, evalCode s c2 n with
      | some v1, some v2 => some (pair v1 v2)
      | _, _ => none := by
  simp only [evalCode, mkPair, unpair1_pair, unpair2_pair]; rfl

private theorem eval_mkComp (s c1 c2 n : Nat) :
    evalCode (s + 1) (mkComp c1 c2) n =
      match evalCode s c2 n with
      | some v2 => evalCode s c1 v2
      | none => none := by
  simp only [evalCode, mkComp, unpair1_pair, unpair2_pair]; rfl

private theorem eval_mkPrec_zero (s c1 c2 x : Nat) :
    evalCode (s + 1) (mkPrec c1 c2) (pair x 0) = evalCode s c1 x := by
  simp [evalCode, mkPrec, unpair1_pair, unpair2_pair]

private theorem eval_mkPrec_succ (s c1 c2 x y : Nat) :
    evalCode (s + 1) (mkPrec c1 c2) (pair x (y + 1)) =
      match evalCode s (mkPrec c1 c2) (pair x y) with
      | some r => evalCode s c2 (pair x (pair y r))
      | none => none := by
  simp only [evalCode, mkPrec, unpair1_pair, unpair2_pair]; rfl

private theorem eval_mkRfind (s c n : Nat) :
    evalCode (s + 1) (mkRfind c) n = rfindAux (fun k => evalCode s c (pair n k)) (s + 1) 0 := by
  simp [evalCode, mkRfind, unpair1_pair, unpair2_pair]

/-! #### Computable Closure Combinators -/

private theorem comp_zero : Computable (fun _ => 0) :=
  ⟨mkZero, fun n => ⟨1, eval_mkZero 0 n⟩⟩

private theorem comp_succ : Computable (fun n => n + 1) :=
  ⟨mkSucc, fun n => ⟨1, eval_mkSucc 0 n⟩⟩

private theorem comp_left : Computable unpair1 :=
  ⟨mkLeft, fun n => ⟨1, eval_mkLeft 0 n⟩⟩

private theorem comp_right : Computable unpair2 :=
  ⟨mkRight, fun n => ⟨1, eval_mkRight 0 n⟩⟩

private theorem comp_pair {f g : Nat → Nat} (hf : Computable f) (hg : Computable g) :
    Computable (fun n => pair (f n) (g n)) := by
  rcases hf with ⟨c1, hc1⟩
  rcases hg with ⟨c2, hc2⟩
  refine ⟨mkPair c1 c2, fun n => ?_⟩
  rcases hc1 n with ⟨s1, hs1⟩
  rcases hc2 n with ⟨s2, hs2⟩
  refine ⟨max s1 s2 + 1, ?_⟩
  rw [eval_mkPair, evalCode_mono s1 _ _ _ _ (Nat.le_max_left _ _) hs1,
      evalCode_mono s2 _ _ _ _ (Nat.le_max_right _ _) hs2]

private theorem comp_id : Computable (fun n => n) := by
  have h := comp_pair comp_left comp_right
  rcases h with ⟨e, he⟩
  refine ⟨e, fun n => ?_⟩
  rcases he n with ⟨s, hs⟩
  dsimp only at hs
  rw [pair_unpair] at hs
  exact ⟨s, hs⟩

private theorem comp_comp {f g : Nat → Nat} (hf : Computable f) (hg : Computable g) :
    Computable (fun n => f (g n)) := by
  rcases hf with ⟨c1, hc1⟩
  rcases hg with ⟨c2, hc2⟩
  refine ⟨mkComp c1 c2, fun n => ?_⟩
  rcases hc2 n with ⟨s2, hs2⟩
  rcases hc1 (g n) with ⟨s1, hs1⟩
  refine ⟨max s1 s2 + 1, ?_⟩
  rw [eval_mkComp, evalCode_mono s2 _ _ _ _ (Nat.le_max_right _ _) hs2]
  exact evalCode_mono s1 _ _ _ _ (Nat.le_max_left _ _) hs1

private def primRecFn (f : Nat → Nat) (g : Nat → Nat → Nat → Nat) : Nat → Nat → Nat
  | x, 0 => f x
  | x, y + 1 => g x y (primRecFn f g x y)

private theorem comp_prec {f : Nat → Nat} {g : Nat → Nat → Nat → Nat}
    (hf : Computable f) (hg : Computable (fun z => g (unpair1 z) (unpair1 (unpair2 z)) (unpair2 (unpair2 z)))) :
    Computable (fun n => primRecFn f g (unpair1 n) (unpair2 n)) := by
  rcases hf with ⟨c1, hc1⟩
  rcases hg with ⟨c2, hc2⟩
  refine ⟨mkPrec c1 c2, fun n => ?_⟩
  have haux : ∀ x y, ∃ s, evalCode s (mkPrec c1 c2) (pair x y) = some (primRecFn f g x y) := by
    intro x y
    induction y with
    | zero =>
      rcases hc1 x with ⟨s1, hs1⟩
      exact ⟨s1 + 1, by rw [eval_mkPrec_zero]; exact hs1⟩
    | succ y' ih =>
      rcases ih with ⟨s1, hs1⟩
      rcases hc2 (pair x (pair y' (primRecFn f g x y'))) with ⟨s2, hs2⟩
      simp only [unpair1_pair, unpair2_pair] at hs2
      refine ⟨max s1 s2 + 1, ?_⟩
      rw [eval_mkPrec_succ, evalCode_mono s1 _ _ _ _ (Nat.le_max_left _ _) hs1]
      exact evalCode_mono s2 _ _ _ _ (Nat.le_max_right _ _) hs2
  rcases haux (unpair1 n) (unpair2 n) with ⟨s, hs⟩
  rw [pair_unpair] at hs
  exact ⟨s, hs⟩

private theorem comp_comp2 {f : Nat → Nat → Nat} {a b : Nat → Nat}
    (hf : Computable (fun z => f (unpair1 z) (unpair2 z)))
    (ha : Computable a) (hb : Computable b) :
    Computable (fun n => f (a n) (b n)) := by
  have h := comp_comp hf (comp_pair ha hb)
  simpa only [unpair1_pair, unpair2_pair] using h

private theorem comp_pred : Computable (fun n => n - 1) := by
  have h := @comp_prec (fun _ => 0) (fun _ y _ => y) comp_zero (comp_comp comp_left comp_right)
  have h2 := comp_comp h (comp_pair comp_zero comp_id)
  rcases h2 with ⟨e, he⟩
  refine ⟨e, fun n => ?_⟩
  rcases he n with ⟨s, hs⟩
  have heq : primRecFn (fun _ => 0) (fun _ y _ => y) 0 n = n - 1 := by
    cases n <;> rfl
  simp only [unpair1_pair, unpair2_pair] at hs
  rw [heq] at hs
  exact ⟨s, hs⟩

private theorem comp_sub : Computable (fun z => unpair1 z - unpair2 z) := by
  have h := @comp_prec (fun a => a) (fun _ _ r => r - 1) comp_id (comp_comp comp_pred (comp_comp comp_right comp_right))
  rcases h with ⟨e, he⟩
  refine ⟨e, fun n => ?_⟩
  rcases he n with ⟨s, hs⟩
  have heq : ∀ x y, primRecFn (fun a => a) (fun _ _ r => r - 1) x y = x - y := by
    intro x y
    induction y with
    | zero => rfl
    | succ y' ih =>
      simp only [primRecFn, ih]
      omega
  dsimp only at hs
  rw [heq] at hs
  exact ⟨s, hs⟩

private theorem comp_max : Computable (fun z => max (unpair1 z) (unpair2 z)) := by
  have hadd : Computable (fun z => unpair1 z + unpair2 z) := by
    have h := @comp_prec (fun a => a) (fun _ _ r => r + 1) comp_id (comp_comp comp_succ (comp_comp comp_right comp_right))
    rcases h with ⟨e, he⟩
    refine ⟨e, fun n => ?_⟩
    rcases he n with ⟨s, hs⟩
    have heq : ∀ x y, primRecFn (fun a => a) (fun _ _ r => r + 1) x y = x + y := by
      intro x y
      induction y with
      | zero => rfl
      | succ y' ih => simp only [primRecFn, ih]; omega
    dsimp only at hs
    rw [heq] at hs
    exact ⟨s, hs⟩
  have h := comp_comp2 hadd comp_left (comp_comp2 comp_sub comp_right comp_left)
  rcases h with ⟨e, he⟩
  refine ⟨e, fun n => ?_⟩
  rcases he n with ⟨s, hs⟩
  have hm : unpair1 n + (unpair2 n - unpair1 n) = max (unpair1 n) (unpair2 n) := by omega
  dsimp only at hs
  rw [hm] at hs
  exact ⟨s, hs⟩

private theorem comp_ifZero {a b c : Nat → Nat}
    (ha : Computable a) (hb : Computable b) (hc : Computable c) :
    Computable (fun n => if a n = 0 then b n else c n) := by
  have hbase : Computable (fun z => if unpair2 z = 0 then unpair1 (unpair1 z) else unpair2 (unpair1 z)) := by
    have h := @comp_prec unpair1 (fun u _ _ => unpair2 u) comp_left (comp_comp comp_right comp_left)
    rcases h with ⟨e, he⟩
    refine ⟨e, fun z => ?_⟩
    rcases he z with ⟨s, hs⟩
    have heq : ∀ x y, primRecFn unpair1 (fun u _ _ => unpair2 u) x y =
        if y = 0 then unpair1 x else unpair2 x := by
      intro x y; cases y <;> rfl
    dsimp only at hs
    rw [heq] at hs
    exact ⟨s, hs⟩
  have h := comp_comp hbase (comp_pair (comp_pair hb hc) ha)
  simpa only [unpair1_pair, unpair2_pair] using h

/-! #### Diagonal Undecidability of `SelfHalts` -/

private theorem not_computable_selfHalts {f : Nat → Nat}
    (hf : Computable f) (hdec : ∀ e, f e = 0 ↔ SelfHalts e) : False := by
  rcases hf with ⟨cf, hcf⟩
  let cIsZero : Nat := mkPrec (mkComp mkSucc mkZero) mkZero
  let cBody : Nat := mkComp cIsZero (mkPair mkZero (mkComp cf mkLeft))
  let cDiag : Nat := mkRfind cBody
  have hBody : ∀ e k, ∃ s, evalCode s cBody (pair e k) = some (if f e = 0 then 1 else 0) := by
    intro e k
    rcases hcf e with ⟨sf, hsf⟩
    have h1 : evalCode (sf + 3) (mkPair mkZero (mkComp cf mkLeft)) (pair e k) =
        some (pair 0 (f e)) := by
      rw [eval_mkPair, eval_mkZero, eval_mkComp, eval_mkLeft, unpair1_pair]
      dsimp only
      rw [evalCode_mono sf (sf + 1) cf e (f e) (by omega) hsf]
    have h2 : ∀ y, ∃ sy, evalCode sy cIsZero (pair 0 y) = some (if y = 0 then 1 else 0) := by
      intro y
      induction y with
      | zero =>
        refine ⟨3, ?_⟩
        dsimp only [cIsZero]
        rw [eval_mkPrec_zero, eval_mkComp, eval_mkZero]
        dsimp only
        rw [eval_mkSucc]
        rfl
      | succ y' ih =>
        rcases ih with ⟨sy, hsy⟩
        refine ⟨sy + 2, ?_⟩
        dsimp only [cIsZero]
        rw [eval_mkPrec_succ, evalCode_mono sy (sy + 1) _ _ _ (by omega) hsy]
        dsimp only
        rw [eval_mkZero]
        rfl
    rcases h2 (f e) with ⟨sy, hsy⟩
    refine ⟨max (sf + 3) sy + 1, ?_⟩
    rw [eval_mkComp, evalCode_mono (sf + 3) _ _ _ _ (Nat.le_max_left _ _) h1]
    exact evalCode_mono sy _ _ _ _ (Nat.le_max_right _ _) hsy
  by_cases hh : SelfHalts cDiag
  · have hf0 : f cDiag = 0 := (hdec cDiag).mpr hh
    rcases hh with ⟨s, v, hsv⟩
    cases s with
    | zero => simp [evalCode] at hsv
    | succ s =>
      rw [eval_mkRfind, rfindAux_some_iff] at hsv
      rcases hsv with ⟨_, _, hv0, _⟩
      rcases hBody cDiag v with ⟨sb, hsb⟩
      rw [hf0] at hsb
      have hcontra := evalCode_det hv0 hsb
      simp at hcontra
  · have hfnz : f cDiag ≠ 0 := fun h0 => hh ((hdec cDiag).mp h0)
    rcases hBody cDiag 0 with ⟨sb, hsb⟩
    have hif : (if f cDiag = 0 then 1 else 0) = 0 := if_neg hfnz
    rw [hif] at hsb
    have hhalt : evalCode (sb + 1) cDiag cDiag = some 0 := by
      rw [eval_mkRfind, rfindAux_some_iff]
      exact ⟨Nat.le_refl 0, by omega, hsb, fun j h1 h2 => by omega⟩
    exact hh ⟨sb + 1, 0, hhalt⟩

private theorem lem_realizes_iff (O : Nat → Nat → Prop) (i : Nat) (β ρ : Nat → Nat) :
    Realizes O β ρ (lemFormula i) ↔ ∀ n, β (pair n 0) = 0 ↔ O i n := by
  simp only [Realizes, lemFormula, k2Slice, evalTerm, consEnv]
  constructor
  · intro h n
    rcases h n with ⟨h0, ho⟩ | ⟨hne, hno⟩
    · exact ⟨fun _ => ho, fun _ => h0⟩
    · refine ⟨fun h0 => False.elim (hne h0), fun ho => ?_⟩
      rcases hno (fun _ => 0) ho with ⟨_, _, hbot⟩
      exact False.elim hbot
  · intro h n
    by_cases h0 : β (pair n 0) = 0
    · exact Or.inl ⟨h0, (h n).mp h0⟩
    · refine Or.inr ⟨h0, fun _ ho => False.elim (h0 ((h n).mpr ho))⟩

private theorem halt_lem_separated :
    (∃ α, Realizes (fun _ e => SelfHalts e) α (fun _ => 0) (lemFormula 0)) ∧
    ¬ ConstructivelyTrue (fun _ e => SelfHalts e) (fun _ => 0) (lemFormula 0) := by
  constructor
  · rw [realizes_iff_holds]
    intro n
    simp only [Holds, evalTerm, consEnv]
    exact Classical.em (SelfHalts n)
  · rintro ⟨α, hcomp, hreal⟩
    have hdec : ∀ e, α (pair e 0) = 0 ↔ SelfHalts e :=
      (lem_realizes_iff (fun _ e => SelfHalts e) 0 α (fun _ => 0)).mp hreal
    have hcomp_f : Computable (fun e => α (pair e 0)) :=
      comp_comp hcomp (comp_pair comp_id comp_zero)
    exact not_computable_selfHalts hcomp_f hdec

private theorem halt_lem_imp_bot_unrealizable :
    ¬ ∃ α, Realizes (fun _ e => SelfHalts e) α (fun _ => 0)
      (ArithFormula.imp (lemFormula 0) ArithFormula.bot) := by
  rw [realizes_iff_holds]
  intro himp
  have hlem : Holds (fun _ e => SelfHalts e) (fun _ => 0) (lemFormula 0) := by
    intro n
    simp only [Holds, evalTerm, consEnv]
    exact Classical.em (SelfHalts n)
  exact himp hlem

/-! #### Computable `K2` Reindexing (`simK2`) and Oracle-Implication = `K2TuringRed` -/

private def iterUnpair1 : Nat → Nat → Nat
  | p, 0 => p
  | p, t + 1 => unpair1 (iterUnpair1 p t)

private theorem iterUnpair1_rawPrefix (β : Nat → Nat) :
    ∀ L t, t ≤ L → iterUnpair1 (rawPrefix β L) t = rawPrefix β (L - t) := by
  intro L t
  induction t with
  | zero => intro _; simp [iterUnpair1]
  | succ t' ih =>
    intro hle
    simp only [iterUnpair1, ih (by omega)]
    have hpos : L - t' = (L - (t' + 1)) + 1 := by omega
    rw [hpos, rawPrefix, unpair1_pair]

private def rawGet (L p i : Nat) : Nat :=
  unpair2 (iterUnpair1 p (L - 1 - i)) - 1

private theorem rawGet_rawPrefix (β : Nat → Nat) {L i : Nat} (hi : i < L) :
    rawGet L (rawPrefix β L) i = β i := by
  unfold rawGet
  rw [iterUnpair1_rawPrefix β L (L - 1 - i) (by omega)]
  have hidx : L - (L - 1 - i) = i + 1 := by omega
  rw [hidx, rawPrefix, unpair2_pair]
  omega

private def buildRemap (f : Nat → Nat) (L p : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => pair (buildRemap f L p k) (rawGet L p (f k) + 1)

private def maxIdx (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => max (maxIdx f k) (f k + 1)

private theorem maxIdx_bound (f : Nat → Nat) :
    ∀ k j, j < k → f j < maxIdx f k := by
  intro k
  induction k with
  | zero => intro j hj; omega
  | succ k' ih =>
    intro j hj
    simp only [maxIdx]
    by_cases hjk : j < k'
    · have := ih j hjk; omega
    · have heq : j = k' := by omega
      subst heq; omega

private theorem maxIdx_mono (f : Nat → Nat) :
    ∀ j k, j ≤ k → maxIdx f j ≤ maxIdx f k := by
  intro j k hjk
  induction k with
  | zero =>
    have : j = 0 := by omega
    subst this; exact Nat.le_refl _
  | succ k' ih =>
    by_cases heq : j = k' + 1
    · subst heq; exact Nat.le_refl _
    · have := ih (by omega)
      simp only [maxIdx]
      omega

private theorem buildRemap_rawPrefix (f : Nat → Nat) (β : Nat → Nat) (L : Nat) :
    ∀ k, maxIdx f k ≤ L →
      buildRemap f L (rawPrefix β L) k = rawPrefix (fun j => β (f j)) k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k' ih =>
    intro hle
    have h1 : maxIdx f k' ≤ L := Nat.le_trans (maxIdx_mono f k' (k' + 1) (by omega)) hle
    have h2 : f k' < L := by
      have := maxIdx_bound f (k' + 1) k' (by omega)
      omega
    simp only [buildRemap, rawPrefix, ih h1, rawGet_rawPrefix β h2]

private def simK2Scan (α f g : Nat → Nat) (m L p : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    let prev := simK2Scan α f g m L p k
    if prev = 0 then
      if maxIdx f k - L = 0 then α (pair (g m) (pair k (buildRemap f L p k)))
      else 0
    else prev

private def simK2 (α f g : Nat → Nat) : Nat → Nat :=
  fun z =>
    let m := unpair1 z
    let L := unpair1 (unpair2 z)
    let p := unpair2 (unpair2 z)
    simK2Scan α f g m L p (L + 1)

private theorem simK2Scan_zero (α f g : Nat → Nat) (m L p : Nat) :
    ∀ r, (∀ k, k < r → maxIdx f k ≤ L → α (pair (g m) (pair k (buildRemap f L p k))) = 0) →
      simK2Scan α f g m L p r = 0 := by
  intro r
  induction r with
  | zero => intro _; rfl
  | succ r' ih =>
    intro hall
    simp only [simK2Scan]
    rw [ih (fun k hk => hall k (by omega))]
    simp only [↓reduceIte]
    by_cases hle : maxIdx f r' - L = 0
    · simp only [hle, ↓reduceIte]
      exact hall r' (by omega) (by omega)
    · simp [hle]

private theorem simK2Scan_eq_of_hit (α f g : Nat → Nat) (m L p k₀ : Nat)
    (hzero : ∀ k, k < k₀ → maxIdx f k ≤ L → α (pair (g m) (pair k (buildRemap f L p k))) = 0)
    (hbound : maxIdx f k₀ ≤ L)
    (hhit : α (pair (g m) (pair k₀ (buildRemap f L p k₀))) ≠ 0) :
    ∀ r, k₀ < r → simK2Scan α f g m L p r = α (pair (g m) (pair k₀ (buildRemap f L p k₀))) := by
  intro r
  induction r with
  | zero => intro h; omega
  | succ r' ih =>
    intro hlt
    by_cases heq : r' = k₀
    · rw [heq]
      simp only [simK2Scan]
      rw [simK2Scan_zero α f g m L p k₀ hzero]
      have hsub : maxIdx f k₀ - L = 0 := by omega
      simp [hsub]
    · simp only [simK2Scan]
      rw [ih (by omega)]
      simp [hhit]

private theorem simK2_correct {α f g β γ : Nat → Nat}
    (h : K2App α (fun j => β (f j)) γ) :
    K2App (simK2 α f g) β (fun m => γ (g m)) := by
  intro m
  rcases h (g m) with ⟨k₀, hz, hv⟩
  let L₀ := max k₀ (maxIdx f k₀)
  refine ⟨L₀, ?_, ?_⟩
  · intro L hL
    simp only [simK2, unpair1_pair, unpair2_pair]
    apply simK2Scan_zero
    intro k hk hmax
    have hlt : k < k₀ := by
      by_cases hk0 : k < k₀
      · exact hk0
      · have hmk : maxIdx f k₀ ≤ maxIdx f k := maxIdx_mono f k₀ k (by omega)
        omega
    rw [buildRemap_rawPrefix f β L k hmax]
    exact hz k hlt
  · simp only [simK2, unpair1_pair, unpair2_pair]
    have hbound : maxIdx f k₀ ≤ L₀ := Nat.le_max_right _ _
    have hzero : ∀ k, k < k₀ → maxIdx f k ≤ L₀ →
        α (pair (g m) (pair k (buildRemap f L₀ (rawPrefix β L₀) k))) = 0 := by
      intro k hk hmax
      rw [buildRemap_rawPrefix f β L₀ k hmax]
      exact hz k hk
    have hval : α (pair (g m) (pair k₀ (buildRemap f L₀ (rawPrefix β L₀) k₀))) = γ (g m) + 1 := by
      rw [buildRemap_rawPrefix f β L₀ k₀ hbound]
      exact hv
    rw [simK2Scan_eq_of_hit α f g m L₀ (rawPrefix β L₀) k₀ hzero hbound (by omega) (L₀ + 1) (by omega)]
    exact hval

private theorem comp_iterUnpair1 :
    Computable (fun z => iterUnpair1 (unpair1 z) (unpair2 z)) := by
  have h := @comp_prec (fun a => a) (fun _ _ r => unpair1 r) comp_id (comp_comp comp_left (comp_comp comp_right comp_right))
  rcases h with ⟨e, he⟩
  refine ⟨e, fun z => ?_⟩
  rcases he z with ⟨s, hs⟩
  have heq : ∀ p t, primRecFn (fun a => a) (fun _ _ r => unpair1 r) p t = iterUnpair1 p t := by
    intro p t
    induction t with
    | zero => rfl
    | succ t' ih => simp only [primRecFn, iterUnpair1, ih]
  dsimp only at hs
  rw [heq] at hs
  exact ⟨s, hs⟩

private theorem comp_rawGet :
    Computable (fun z => rawGet (unpair1 z) (unpair1 (unpair2 z)) (unpair2 (unpair2 z))) := by
  let hL : Nat → Nat := unpair1
  let hp : Nat → Nat := fun z => unpair1 (unpair2 z)
  let hi : Nat → Nat := fun z => unpair2 (unpair2 z)
  have cL : Computable hL := comp_left
  have cp : Computable hp := comp_comp comp_left comp_right
  have ci : Computable hi := comp_comp comp_right comp_right
  have ct : Computable (fun z => hL z - 1 - hi z) :=
    comp_comp2 comp_sub (comp_comp comp_pred cL) ci
  have citer : Computable (fun z => iterUnpair1 (hp z) (hL z - 1 - hi z)) :=
    comp_comp2 comp_iterUnpair1 cp ct
  exact comp_comp comp_pred (comp_comp comp_right citer)

private theorem comp_maxIdx {f : Nat → Nat} (hf : Computable f) :
    Computable (maxIdx f) := by
  have h := @comp_prec (fun _ => 0) (fun _ j r => max r (f j + 1)) comp_zero
    (comp_comp2 comp_max (comp_comp comp_right comp_right)
      (comp_comp comp_succ (comp_comp hf (comp_comp comp_left comp_right))))
  have h2 := comp_comp h (comp_pair comp_zero comp_id)
  rcases h2 with ⟨e, he⟩
  refine ⟨e, fun k => ?_⟩
  rcases he k with ⟨s, hs⟩
  simp only [unpair1_pair, unpair2_pair] at hs
  have heq : ∀ k, primRecFn (fun _ => 0) (fun _ j r => max r (f j + 1)) 0 k = maxIdx f k := by
    intro k
    induction k with
    | zero => rfl
    | succ k' ih => simp only [primRecFn, maxIdx, ih]
  rw [heq] at hs
  exact ⟨s, hs⟩

private theorem comp_buildRemap {f : Nat → Nat} (hf : Computable f) :
    Computable (fun z => buildRemap f (unpair1 (unpair1 z)) (unpair2 (unpair1 z)) (unpair2 z)) := by
  have hstep : Computable (fun w =>
      pair (unpair2 (unpair2 w)) (rawGet (unpair1 (unpair1 w)) (unpair2 (unpair1 w)) (f (unpair1 (unpair2 w))) + 1)) := by
    let cLp : Computable (fun w => unpair1 w) := comp_left
    let cK : Computable (fun w => unpair1 (unpair2 w)) := comp_comp comp_left comp_right
    let cR : Computable (fun w => unpair2 (unpair2 w)) := comp_comp comp_right comp_right
    have cArg : Computable (fun w => pair (unpair1 (unpair1 w)) (pair (unpair2 (unpair1 w)) (f (unpair1 (unpair2 w))))) :=
      comp_pair (comp_comp comp_left cLp) (comp_pair (comp_comp comp_right cLp) (comp_comp hf cK))
    have cGet : Computable (fun w => rawGet (unpair1 (unpair1 w)) (unpair2 (unpair1 w)) (f (unpair1 (unpair2 w)))) := by
      have h := comp_comp comp_rawGet cArg
      simpa only [unpair1_pair, unpair2_pair] using h
    exact comp_pair cR (comp_comp comp_succ cGet)
  have h := @comp_prec (fun _ => 0) (fun x j r => pair r (rawGet (unpair1 x) (unpair2 x) (f j) + 1)) comp_zero hstep
  rcases h with ⟨e, he⟩
  refine ⟨e, fun z => ?_⟩
  rcases he z with ⟨s, hs⟩
  have heq : ∀ lp k,
      primRecFn (fun _ => 0)
        (fun x j r => pair r (rawGet (unpair1 x) (unpair2 x) (f j) + 1)) lp k =
      buildRemap f (unpair1 lp) (unpair2 lp) k := by
    intro lp k
    induction k with
    | zero => rfl
    | succ k' ih => simp only [primRecFn, buildRemap, ih]
  dsimp only at hs
  rw [heq] at hs
  exact ⟨s, hs⟩

private theorem comp_simK2 {α f g : Nat → Nat}
    (hα : Computable α) (hf : Computable f) (hg : Computable g) :
    Computable (simK2 α f g) := by
  have hstep : Computable (fun w =>
      if unpair2 (unpair2 w) = 0 then
        if maxIdx f (unpair1 (unpair2 w)) - unpair1 (unpair2 (unpair1 w)) = 0 then
          α (pair (g (unpair1 (unpair1 w))) (pair (unpair1 (unpair2 w))
            (buildRemap f (unpair1 (unpair2 (unpair1 w))) (unpair2 (unpair2 (unpair1 w))) (unpair1 (unpair2 w)))))
        else 0
      else unpair2 (unpair2 w)) := by
    let cMlp : Computable (fun w => unpair1 w) := comp_left
    let cM : Computable (fun w => unpair1 (unpair1 w)) := comp_comp comp_left cMlp
    let cLp : Computable (fun w => unpair2 (unpair1 w)) := comp_comp comp_right cMlp
    let cL : Computable (fun w => unpair1 (unpair2 (unpair1 w))) := comp_comp comp_left cLp
    let cK : Computable (fun w => unpair1 (unpair2 w)) := comp_comp comp_left comp_right
    let cPrev : Computable (fun w => unpair2 (unpair2 w)) := comp_comp comp_right comp_right
    have cMaxSub : Computable (fun w => maxIdx f (unpair1 (unpair2 w)) - unpair1 (unpair2 (unpair1 w))) :=
      comp_comp2 comp_sub (comp_comp (comp_maxIdx hf) cK) cL
    have cRemap : Computable (fun w => buildRemap f (unpair1 (unpair2 (unpair1 w))) (unpair2 (unpair2 (unpair1 w))) (unpair1 (unpair2 w))) := by
      have h := comp_comp (comp_buildRemap hf) (comp_pair cLp cK)
      simpa only [unpair1_pair, unpair2_pair] using h
    have cVal : Computable (fun w => α (pair (g (unpair1 (unpair1 w))) (pair (unpair1 (unpair2 w))
        (buildRemap f (unpair1 (unpair2 (unpair1 w))) (unpair2 (unpair2 (unpair1 w))) (unpair1 (unpair2 w)))))) :=
      comp_comp hα (comp_pair (comp_comp hg cM) (comp_pair cK cRemap))
    exact comp_ifZero cPrev (comp_ifZero cMaxSub cVal comp_zero) cPrev
  have hscan := @comp_prec (fun _ => 0)
    (fun x k prev =>
      if prev = 0 then
        if maxIdx f k - unpair1 (unpair2 x) = 0 then
          α (pair (g (unpair1 x)) (pair k (buildRemap f (unpair1 (unpair2 x)) (unpair2 (unpair2 x)) k)))
        else 0
      else prev) comp_zero hstep
  have hfull := comp_comp hscan (comp_pair comp_id (comp_comp comp_succ (comp_comp comp_left comp_right)))
  rcases hfull with ⟨e, he⟩
  refine ⟨e, fun z => ?_⟩
  rcases he z with ⟨s, hs⟩
  simp only [unpair1_pair, unpair2_pair] at hs
  have heq : ∀ mlp r,
      primRecFn (fun _ => 0)
        (fun x k prev =>
          if prev = 0 then
            if maxIdx f k - unpair1 (unpair2 x) = 0 then
              α (pair (g (unpair1 x)) (pair k (buildRemap f (unpair1 (unpair2 x)) (unpair2 (unpair2 x)) k)))
            else 0
          else prev) mlp r =
      simK2Scan α f g (unpair1 mlp) (unpair1 (unpair2 mlp)) (unpair2 (unpair2 mlp)) r := by
    intro mlp r
    induction r with
    | zero => rfl
    | succ r' ih => simp only [primRecFn, simK2Scan, ih]
  rw [heq] at hs
  exact ⟨s, hs⟩

private theorem oracle_imp_iff_k2TuringRed (P Q : Nat → Prop) :
    ConstructivelyTrue (fun i n => if i = 0 then P n else Q n) (fun _ => 0)
      (ArithFormula.imp (lemFormula 0) (lemFormula 1)) ↔ K2TuringRed Q P := by
  let O : Nat → Nat → Prop := fun i n => if i = 0 then P n else Q n
  constructor
  · rintro ⟨α', hcomp', hreal'⟩
    let f : Nat → Nat := unpair1
    let g : Nat → Nat := fun m => pair m 0
    refine ⟨simK2 α' f g, comp_simK2 hcomp' comp_left (comp_pair comp_id comp_zero), fun χ hχ => ?_⟩
    let β : Nat → Nat := fun z => χ (unpair1 z)
    have hβ : Realizes O β (fun _ => 0) (lemFormula 0) := by
      rw [lem_realizes_iff]
      intro n
      simp only [β, O, unpair1_pair, ↓reduceIte]
      exact hχ n
    rcases hreal' β hβ with ⟨γ', happ', hγ'⟩
    have hγ'dec : ∀ m, γ' (pair m 0) = 0 ↔ Q m := by
      have h := (lem_realizes_iff O 1 γ' (fun _ => 0)).mp hγ'
      intro m
      simpa [O] using h m
    refine ⟨fun m => γ' (pair m 0), simK2_correct happ', hγ'dec⟩
  · rintro ⟨α, hcomp, hred⟩
    let f : Nat → Nat := fun n => pair n 0
    let g : Nat → Nat := unpair1
    refine ⟨simK2 α f g, comp_simK2 hcomp (comp_pair comp_id comp_zero) comp_left, fun β hβ => ?_⟩
    have hβdec : ∀ n, β (pair n 0) = 0 ↔ P n := by
      have h := (lem_realizes_iff O 0 β (fun _ => 0)).mp hβ
      intro n
      simpa [O] using h n
    rcases hred (fun n => β (pair n 0)) hβdec with ⟨γ, happ, hγ⟩
    refine ⟨fun z => γ (unpair1 z), simK2_correct happ, ?_⟩
    rw [lem_realizes_iff]
    intro m
    simp only [unpair1_pair]
    exact hγ m

/-! ### Section 5: Exact Correctness of `ctToSO : CT <=_m Th(N_2)` -/

private theorem evalSOTerm_liftN (F : Nat → Nat → Nat) :
    ∀ t (d : Nat) (ρ ρ' : Nat → Nat),
      (∀ i, ρ' (i + d) = ρ i) →
      evalSOTerm F ρ' (liftSOTermN d t) = evalSOTerm F ρ t := by
  intro t
  induction t with
  | nvar i => intro d ρ ρ' h; exact h i
  | zero => intro _ _ _ _; rfl
  | succ t ih => intro d ρ ρ' h; simp [liftSOTermN, evalSOTerm, ih d ρ ρ' h]
  | add s t ih₁ ih₂ => intro d ρ ρ' h; simp [liftSOTermN, evalSOTerm, ih₁ d ρ ρ' h, ih₂ d ρ ρ' h]
  | mul s t ih₁ ih₂ => intro d ρ ρ' h; simp [liftSOTermN, evalSOTerm, ih₁ d ρ ρ' h, ih₂ d ρ ρ' h]
  | fapp fv t ih => intro d ρ ρ' h; simp [liftSOTermN, evalSOTerm, ih d ρ ρ' h]

private theorem evalSOTerm_soNat (F : Nat → Nat → Nat) (ρ : Nat → Nat) :
    ∀ n, evalSOTerm F ρ (soNat n) = n := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih => simp [soNat, evalSOTerm, ih]

private theorem evalSOTerm_soArithTerm (F : Nat → Nat → Nat) (ρ : Nat → Nat) :
    ∀ t, evalSOTerm F ρ (soArithTerm t) = evalTerm ρ t := by
  intro t
  induction t with
  | var i => rfl
  | zero => rfl
  | succ t ih => simp [soArithTerm, evalSOTerm, evalTerm, ih]
  | add s t ih₁ ih₂ => simp [soArithTerm, evalSOTerm, evalTerm, ih₁, ih₂]
  | mul s t ih₁ ih₂ => simp [soArithTerm, evalSOTerm, evalTerm, ih₁, ih₂]

private theorem soLt_iff (F : Nat → Nat → Nat) (ρ : Nat → Nat) (a b : SOTerm) :
    SOHolds F ρ (soLt a b) ↔ evalSOTerm F ρ a < evalSOTerm F ρ b := by
  simp only [soLt, SOHolds, evalSOTerm]
  have ha : ∀ k, evalSOTerm F (consEnv k ρ) (liftSOTermN 1 a) = evalSOTerm F ρ a :=
    fun k => evalSOTerm_liftN F a 1 ρ (consEnv k ρ) (fun _ => rfl)
  have hb : ∀ k, evalSOTerm F (consEnv k ρ) (liftSOTermN 1 b) = evalSOTerm F ρ b :=
    fun k => evalSOTerm_liftN F b 1 ρ (consEnv k ρ) (fun _ => rfl)
  constructor
  · rintro ⟨k, hk⟩
    rw [ha k, hb k] at hk
    simp only [consEnv] at hk
    omega
  · intro hlt
    refine ⟨evalSOTerm F ρ b - evalSOTerm F ρ a - 1, ?_⟩
    rw [ha, hb]
    simp only [consEnv]
    omega

private theorem soPairEq_iff (F : Nat → Nat → Nat) (ρ : Nat → Nat) (a b p : SOTerm) :
    SOHolds F ρ (soPairEq a b p) ↔
      pair (evalSOTerm F ρ a) (evalSOTerm F ρ b) = evalSOTerm F ρ p := by
  simp only [soPairEq, SOHolds, evalSOTerm, evalSOTerm_soNat]
  rw [pair_eq_iff]

private theorem soTabEq_iff (F : Nat → Nat → Nat) (ρ : Nat → Nat) (ft : Nat) (s e n val : SOTerm) :
    SOHolds F ρ (soTabEq ft s e n val) ↔
      F ft (pair (evalSOTerm F ρ s) (pair (evalSOTerm F ρ e) (evalSOTerm F ρ n))) = evalSOTerm F ρ val := by
  simp only [soTabEq, SOHolds, soPairEq_iff, evalSOTerm, consEnv]
  have hlift : ∀ t x y, evalSOTerm F (consEnv y (consEnv x ρ)) (liftSOTermN 2 t) = evalSOTerm F ρ t :=
    fun t x y => evalSOTerm_liftN F t 2 ρ (consEnv y (consEnv x ρ)) (fun _ => rfl)
  constructor
  · rintro ⟨x, y, hx, hy, hval⟩
    rw [hlift e x y, hlift n x y] at hx
    rw [hlift s x y] at hy
    rw [hlift val x y] at hval
    rw [← hy, ← hx] at hval
    exact hval
  · intro h
    refine ⟨pair (evalSOTerm F ρ e) (evalSOTerm F ρ n),
            pair (evalSOTerm F ρ s) (pair (evalSOTerm F ρ e) (evalSOTerm F ρ n)), ?_, ?_, ?_⟩
    · rw [hlift e, hlift n]
    · rw [hlift s]
    · rw [hlift val]; exact h

private theorem soK2App_iff (F : Nat → Nat → Nat) (ρ : Nat → Nat) (fa fb fg : Nat) :
    SOHolds F ρ (soK2App fa fb fg) ↔ K2App (F fa) (F fb) (F fg) := by
  simp only [soK2App, SOHolds, soPairEq_iff, soLt_iff, evalSOTerm, consEnv, consFEnv]
  constructor
  · intro h n
    rcases h n with ⟨hfn, hh0, hstep, k, hlt, hhit⟩
    have hraw : ∀ j, hfn j = rawPrefix (F fb) j := by
      intro j
      induction j with
      | zero => exact hh0
      | succ j' ih =>
        have hs := hstep j'
        rw [ih] at hs
        exact hs.symm
    refine ⟨k, ?_, ?_⟩
    · intro j hj
      rcases hlt j hj with ⟨p1, p2, hp1, hp2, h0⟩
      rw [hraw j] at hp1
      rw [← hp2, ← hp1] at h0
      exact h0
    · rcases hhit with ⟨p1, p2, hp1, hp2, hv⟩
      rw [hraw k] at hp1
      rw [← hp2, ← hp1] at hv
      exact hv
  · intro h n
    rcases h n with ⟨k, hz, hv⟩
    refine ⟨rawPrefix (F fb), rfl, fun j => rfl, k, ?_, ?_⟩
    · intro j hj
      exact ⟨pair j (rawPrefix (F fb) j), pair n (pair j (rawPrefix (F fb) j)),
             rfl, rfl, hz j hj⟩
    · exact ⟨pair k (rawPrefix (F fb) k), pair n (pair k (rawPrefix (F fb) k)),
             rfl, rfl, hv⟩

private theorem soRealizes_iff (φ : ArithFormula) (hpure : PureArith φ) :
    ∀ (F : Nat → Nat → Nat) (ρ : Nat → Nat) (fa : Nat),
      SOHolds F ρ (soRealizes fa φ) ↔ Realizes (fun _ _ => False) (F fa) ρ φ := by
  induction φ with
  | eq s t =>
    intro F ρ fa
    simp [soRealizes, SOHolds, Realizes, evalSOTerm_soArithTerm]
  | bot =>
    intro F ρ fa
    simp [soRealizes, SOHolds, Realizes]
  | pred _ _ =>
    exact False.elim hpure
  | conj φ ψ ih₁ ih₂ =>
    intro F ρ fa
    rcases hpure with ⟨hp₁, hp₂⟩
    simp only [soRealizes, SOHolds, Realizes, evalSOTerm, evalSOTerm_soNat, consEnv, consFEnv]
    constructor
    · rintro ⟨f1, f2, hf1, hf2, h1, h2⟩
      have heq1 : f1 = k2Fst (F fa) := funext hf1
      have heq2 : f2 = k2Snd (F fa) := funext hf2
      have r1 := (ih₁ hp₁ (consFEnv f2 (consFEnv f1 F)) ρ 1).mp h1
      have r2 := (ih₂ hp₂ (consFEnv f2 (consFEnv f1 F)) ρ 0).mp h2
      simp only [consFEnv, heq1, heq2] at r1 r2
      exact ⟨r1, r2⟩
    · rintro ⟨r1, r2⟩
      refine ⟨k2Fst (F fa), k2Snd (F fa), fun _ => rfl, fun _ => rfl, ?_, ?_⟩
      · exact (ih₁ hp₁ (consFEnv (k2Snd (F fa)) (consFEnv (k2Fst (F fa)) F)) ρ 1).mpr r1
      · exact (ih₂ hp₂ (consFEnv (k2Snd (F fa)) (consFEnv (k2Fst (F fa)) F)) ρ 0).mpr r2
  | disj φ ψ ih₁ ih₂ =>
    intro F ρ fa
    rcases hpure with ⟨hp₁, hp₂⟩
    simp only [soRealizes, SOHolds, Realizes, soNeg, evalSOTerm, consEnv, consFEnv]
    constructor
    · rintro ⟨ft, hft, ⟨h0, h1⟩ | ⟨hne, h2⟩⟩
      · have heq : ft = k2Tail (F fa) := funext hft
        have r1 := (ih₁ hp₁ (consFEnv ft F) ρ 0).mp h1
        simp only [consFEnv, heq] at r1
        exact Or.inl ⟨h0, r1⟩
      · have heq : ft = k2Tail (F fa) := funext hft
        have r2 := (ih₂ hp₂ (consFEnv ft F) ρ 0).mp h2
        simp only [consFEnv, heq] at r2
        exact Or.inr ⟨hne, r2⟩
    · rintro (⟨h0, r1⟩ | ⟨hne, r2⟩)
      · refine ⟨k2Tail (F fa), fun _ => rfl, Or.inl ⟨h0, ?_⟩⟩
        exact (ih₁ hp₁ (consFEnv (k2Tail (F fa)) F) ρ 0).mpr r1
      · refine ⟨k2Tail (F fa), fun _ => rfl, Or.inr ⟨hne, ?_⟩⟩
        exact (ih₂ hp₂ (consFEnv (k2Tail (F fa)) F) ρ 0).mpr r2
  | imp φ ψ ih₁ ih₂ =>
    intro F ρ fa
    rcases hpure with ⟨hp₁, hp₂⟩
    simp only [soRealizes, SOHolds, Realizes, soK2App_iff, consFEnv]
    constructor
    · intro h β hβ
      have hβ' := (ih₁ hp₁ (consFEnv β F) ρ 0).mpr hβ
      rcases h β hβ' with ⟨γ, happ, hγ⟩
      exact ⟨γ, happ, (ih₂ hp₂ (consFEnv γ (consFEnv β F)) ρ 0).mp hγ⟩
    · intro h β hβ
      have hβ' := (ih₁ hp₁ (consFEnv β F) ρ 0).mp hβ
      rcases h β hβ' with ⟨γ, happ, hγ⟩
      exact ⟨γ, happ, (ih₂ hp₂ (consFEnv γ (consFEnv β F)) ρ 0).mpr hγ⟩
  | all φ ih =>
    intro F ρ fa
    simp only [soRealizes, SOHolds, Realizes, soPairEq_iff, evalSOTerm, consEnv, consFEnv]
    constructor
    · intro h n
      rcases h n with ⟨fs, hfs, hreal⟩
      have heq : fs = k2Slice (F fa) n := by
        funext m
        rcases hfs m with ⟨p, hp, hfm⟩
        rw [← hp] at hfm
        exact hfm
      have r := (ih hpure (consFEnv fs F) (consEnv n ρ) 0).mp hreal
      simp only [consFEnv, heq] at r
      exact r
    · intro h n
      refine ⟨k2Slice (F fa) n, fun m => ⟨pair n m, rfl, rfl⟩, ?_⟩
      exact (ih hpure (consFEnv (k2Slice (F fa) n) F) (consEnv n ρ) 0).mpr (h n)
  | ex φ ih =>
    intro F ρ fa
    simp only [soRealizes, SOHolds, Realizes, evalSOTerm, consEnv, consFEnv]
    constructor
    · rintro ⟨n, hn, ft, hft, hreal⟩
      have heq : ft = k2Tail (F fa) := funext hft
      have r := (ih hpure (consFEnv ft F) (consEnv n ρ) 0).mp hreal
      simp only [consFEnv, heq, hn] at r
      exact r
    · intro h
      refine ⟨F fa 0, rfl, k2Tail (F fa), fun _ => rfl, ?_⟩
      exact (ih hpure (consFEnv (k2Tail (F fa)) F) (consEnv (F fa 0) ρ) 0).mpr h

private def encodeOpt : Option Nat → Nat
  | none => 0
  | some v => v + 1

private def realEvalTable : Nat → Nat :=
  fun z => encodeOpt (evalCode (unpair1 z) (unpair1 (unpair2 z)) (unpair2 (unpair2 z)))

private theorem realEvalTable_at (s e n : Nat) :
    realEvalTable (pair s (pair e n)) = encodeOpt (evalCode s e n) := by
  simp [realEvalTable, unpair1_pair, unpair2_pair]

private theorem soEvalTable_sound (F : Nat → Nat → Nat) (ρ : Nat → Nat) (ft : Nat)
    (htab : SOHolds F ρ (soEvalTable ft)) :
    ∀ s e n, F ft (pair s (pair e n)) = encodeOpt (evalCode s e n) := by
  rcases htab with ⟨hbase, hstep⟩
  intro s
  induction s with
  | zero =>
    intro e n
    have h := hbase e n
    rw [soTabEq_iff] at h
    simpa [evalSOTerm, consEnv, evalCode, encodeOpt] using h
  | succ s ih =>
    intro e n
    have hst := hstep s e n (unpair1 e) (unpair2 e) (F ft (pair (s + 1) (pair e n)))
    simp only [SOHolds, soPairEq_iff, soTabEq_iff, soLt_iff, evalSOTerm, evalSOTerm_soNat, consEnv] at hst
    have hpre : pair (unpair1 e) (unpair2 e) = e ∧ True :=
      ⟨pair_unpair e, trivial⟩
    rcases hst hpre with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
    simp only [evalCode]
    cases htag : unpair1 e with
    | zero =>
      exact h0 htag
    | succ t1 =>
      cases t1 with
      | zero => exact h1 htag
      | succ t2 =>
        cases t2 with
        | zero =>
          rcases h2 htag with ⟨x, y, hxy, hout⟩
          rcases pair_inj (hxy.trans (pair_unpair n).symm) with ⟨hx, _⟩
          rw [hout, hx]; rfl
        | succ t3 =>
          cases t3 with
          | zero =>
            rcases h3 htag with ⟨x, y, hxy, hout⟩
            rcases pair_inj (hxy.trans (pair_unpair n).symm) with ⟨_, hy⟩
            rw [hout, hy]; rfl
          | succ t4 =>
            cases t4 with
            | zero =>
              rcases h4 htag with ⟨c1, c2, r1, r2, hc12, hr1, hr2, hcase⟩
              rcases pair_inj (hc12.trans (pair_unpair (unpair2 e)).symm) with ⟨hc1, hc2⟩
              subst hc1; subst hc2
              rw [ih] at hr1 hr2
              rcases hcase with ⟨hrz, hout⟩ | ⟨v1, v2, pv, hv1, hv2, hpv, hout⟩
              · rw [hout]
                rcases hrz with hr10 | hr20
                · rw [hr10] at hr1
                  cases he1 : evalCode s (unpair1 (unpair2 e)) n with
                  | none => rfl
                  | some _ => rw [he1] at hr1; cases hr1
                · rw [hr20] at hr2
                  cases he2 : evalCode s (unpair2 (unpair2 e)) n with
                  | none =>
                    cases evalCode s (unpair1 (unpair2 e)) n <;> rfl
                  | some _ => rw [he2] at hr2; cases hr2
              · rw [hv1] at hr1; rw [hv2] at hr2
                cases he1 : evalCode s (unpair1 (unpair2 e)) n with
                | none => rw [he1] at hr1; cases hr1
                | some w1 =>
                  rw [he1, encodeOpt] at hr1; injection hr1 with hw1; subst hw1
                  cases he2 : evalCode s (unpair2 (unpair2 e)) n with
                  | none => rw [he2] at hr2; cases hr2
                  | some w2 =>
                    rw [he2, encodeOpt] at hr2; injection hr2 with hw2; subst hw2
                    rw [hout, ← hpv]; rfl
            | succ t5 =>
              cases t5 with
              | zero =>
                rcases h5 htag with ⟨c1, c2, r2, hc12, hr2, hcase⟩
                rcases pair_inj (hc12.trans (pair_unpair (unpair2 e)).symm) with ⟨hc1, hc2⟩
                subst hc1; subst hc2
                rw [ih] at hr2
                rcases hcase with ⟨hr20, hout⟩ | ⟨v2, hv2, hres⟩
                · rw [hr20] at hr2
                  cases he2 : evalCode s (unpair2 (unpair2 e)) n with
                  | none => exact hout
                  | some _ => rw [he2] at hr2; cases hr2
                · rw [hv2] at hr2
                  cases he2 : evalCode s (unpair2 (unpair2 e)) n with
                  | none => rw [he2] at hr2; cases hr2
                  | some w2 =>
                    rw [he2, encodeOpt] at hr2; injection hr2 with hw2; subst hw2
                    rw [ih] at hres
                    exact hres.symm
              | succ t6 =>
                cases t6 with
                | zero =>
                  rcases h6 htag with ⟨c1, c2, x, y, hc12, hxy, hcase⟩
                  rcases pair_inj (hc12.trans (pair_unpair (unpair2 e)).symm) with ⟨hc1, hc2⟩
                  rcases pair_inj (hxy.trans (pair_unpair n).symm) with ⟨hx, hy⟩
                  subst hc1; subst hc2; subst hx; subst hy
                  rcases hcase with ⟨hy0, hres⟩ | ⟨y', pxy', recOut, hy', hpxy', hrec, hcase2⟩
                  · simp only [hy0]
                    rw [ih] at hres
                    exact hres.symm
                  · simp only [hy']
                    rw [← hpxy', ih] at hrec
                    rcases hcase2 with ⟨hrec0, hout⟩ | ⟨r, py'r, arg2, hrr, hpy'r, harg2, hres⟩
                    · rw [hrec0] at hrec
                      cases hre : evalCode s e (pair (unpair1 n) y') with
                      | none => exact hout
                      | some _ => rw [hre] at hrec; cases hrec
                    · rw [hrr] at hrec
                      cases hre : evalCode s e (pair (unpair1 n) y') with
                      | none => rw [hre] at hrec; cases hrec
                      | some r' =>
                        rw [hre, encodeOpt] at hrec; injection hrec with hr'; subst hr'
                        rw [← hpy'r] at harg2
                        rw [← harg2, ih] at hres
                        exact hres.symm
                | succ t7 =>
                  have hgt6 : 6 < unpair1 e := by omega
                  rcases h7 hgt6 with ⟨k, hout, hks, ⟨pnk, hpnk, htk⟩, hprev⟩ | ⟨hout, hnone⟩
                  · have hrf : rfindAux (fun j => evalCode s (unpair2 e) (pair n j)) (s + 1) 0 = some k := by
                      rw [rfindAux_some_iff]
                      refine ⟨Nat.zero_le _, by omega, ?_, fun j _ hjk => ?_⟩
                      · rw [← hpnk, ih] at htk
                        cases hek : evalCode s (unpair2 e) (pair n k) with
                        | none => rw [hek] at htk; cases htk
                        | some v =>
                          rw [hek, encodeOpt] at htk
                          have hv0 : v = 0 := by omega
                          subst hv0; rfl
                      · rcases hprev j hjk with ⟨pnj, v, hpnj, htj⟩
                        rw [← hpnj, ih] at htj
                        cases hej : evalCode s (unpair2 e) (pair n j) with
                        | none => rw [hej] at htj; cases htj
                        | some w =>
                          rw [hej, encodeOpt] at htj
                          have hw : w = v + 1 := by omega
                          subst hw; exact ⟨v, rfl⟩
                    rw [hrf]
                    exact hout
                  · have hrf : rfindAux (fun j => evalCode s (unpair2 e) (pair n j)) (s + 1) 0 = none := by
                      rw [rfindAux_none_iff]
                      intro k _ hks
                      rcases hnone k (by omega) with ⟨j, pnj, hjk, hpnj, htj⟩ | ⟨pnk, v, hpnk, htk⟩
                      · rw [← hpnj, ih] at htj
                        cases hej : evalCode s (unpair2 e) (pair n j) with
                        | none => exact Or.inl ⟨j, Nat.zero_le _, hjk, hej⟩
                        | some _ => rw [hej] at htj; cases htj
                      · rw [← hpnk, ih] at htk
                        cases hek : evalCode s (unpair2 e) (pair n k) with
                        | none => rw [hek] at htk; cases htk
                        | some w =>
                          rw [hek, encodeOpt] at htk
                          have hw : w = v + 1 := by omega
                          subst hw; exact Or.inr ⟨v, rfl⟩
                    rw [hrf]
                    exact hout

private theorem soEvalTable_complete (F : Nat → Nat → Nat) (ρ : Nat → Nat) (ft : Nat)
    (heq : ∀ s e n, F ft (pair s (pair e n)) = encodeOpt (evalCode s e n)) :
    SOHolds F ρ (soEvalTable ft) := by
  constructor
  · intro e n
    rw [soTabEq_iff]
    simp [evalSOTerm, consEnv, heq, evalCode, encodeOpt]
  · intro s e n tag p out
    simp only [SOHolds, soPairEq_iff, soTabEq_iff, soLt_iff, evalSOTerm, evalSOTerm_soNat, consEnv]
    rintro ⟨hep, hout⟩
    rcases pair_inj (hep.trans (pair_unpair e).symm) with ⟨htag, hp⟩
    subst htag; subst hp
    rw [heq] at hout
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h0; rw [← hout]; simp [evalCode, h0, encodeOpt]
    · intro h1; rw [← hout]; simp [evalCode, h1, encodeOpt]
    · intro h2
      refine ⟨unpair1 n, unpair2 n, pair_unpair n, ?_⟩
      rw [← hout]; simp [evalCode, h2, encodeOpt]
    · intro h3
      refine ⟨unpair1 n, unpair2 n, pair_unpair n, ?_⟩
      rw [← hout]; simp [evalCode, h3, encodeOpt]
    · intro h4
      refine ⟨unpair1 (unpair2 e), unpair2 (unpair2 e),
              encodeOpt (evalCode s (unpair1 (unpair2 e)) n),
              encodeOpt (evalCode s (unpair2 (unpair2 e)) n),
              pair_unpair _, heq _ _ _, heq _ _ _, ?_⟩
      rw [← hout]; simp only [evalCode, h4]
      cases evalCode s (unpair1 (unpair2 e)) n with
      | none => exact Or.inl ⟨Or.inl rfl, rfl⟩
      | some v1 =>
        cases evalCode s (unpair2 (unpair2 e)) n with
        | none => exact Or.inl ⟨Or.inr rfl, rfl⟩
        | some v2 => exact Or.inr ⟨v1, v2, pair v1 v2, rfl, rfl, rfl, rfl⟩
    · intro h5
      refine ⟨unpair1 (unpair2 e), unpair2 (unpair2 e),
              encodeOpt (evalCode s (unpair2 (unpair2 e)) n),
              pair_unpair _, heq _ _ _, ?_⟩
      rw [← hout]; simp only [evalCode, h5]
      cases evalCode s (unpair2 (unpair2 e)) n with
      | none => exact Or.inl ⟨rfl, rfl⟩
      | some v2 => exact Or.inr ⟨v2, rfl, heq _ _ _⟩
    · intro h6
      refine ⟨unpair1 (unpair2 e), unpair2 (unpair2 e), unpair1 n, unpair2 n,
              pair_unpair _, pair_unpair _, ?_⟩
      rw [← hout]; simp only [evalCode, h6]
      cases hy : unpair2 n with
      | zero => exact Or.inl ⟨rfl, heq _ _ _⟩
      | succ y' =>
        refine Or.inr ⟨y', pair (unpair1 n) y', encodeOpt (evalCode s e (pair (unpair1 n) y')),
                       rfl, rfl, heq _ _ _, ?_⟩
        cases hre : evalCode s e (pair (unpair1 n) y') with
        | none => exact Or.inl ⟨rfl, by dsimp only; rw [hre]; rfl⟩
        | some r => exact Or.inr ⟨r, pair y' r, pair (unpair1 n) (pair y' r), rfl, rfl, rfl, by simpa [hre] using heq _ _ _⟩
    · intro hgt6
      rw [← hout]
      have htag_ge : ∃ t7, unpair1 e = t7 + 7 := ⟨unpair1 e - 7, by omega⟩
      rcases htag_ge with ⟨t7, ht7⟩
      simp only [evalCode, ht7]
      cases hrf : rfindAux (fun k => evalCode s (unpair2 e) (pair n k)) (s + 1) 0 with
      | some k =>
        rw [rfindAux_some_iff] at hrf
        rcases hrf with ⟨_, hks, hfk, hprev⟩
        refine Or.inl ⟨k, rfl, by omega, ⟨pair n k, rfl, by rw [heq, hfk]; rfl⟩, fun j hjk => ?_⟩
        rcases hprev j (Nat.zero_le _) hjk with ⟨v, hv⟩
        exact ⟨pair n j, v, rfl, by rw [heq, hv]; rfl⟩
      | none =>
        rw [rfindAux_none_iff] at hrf
        refine Or.inr ⟨rfl, fun k hks => ?_⟩
        rcases hrf k (Nat.zero_le _) (by omega) with ⟨j, _, hjk, hfj⟩ | ⟨v, hfk⟩
        · exact Or.inl ⟨j, pair n j, hjk, rfl, by rw [heq, hfj]; rfl⟩
        · exact Or.inr ⟨pair n k, v, rfl, by rw [heq, hfk]; rfl⟩

private theorem soComputable_iff (F : Nat → Nat → Nat) (ρ : Nat → Nat) (fa : Nat) :
    SOHolds F ρ (soComputable fa) ↔ Computable (F fa) := by
  simp only [soComputable, SOHolds, Computable]
  constructor
  · rintro ⟨T, htab, e, hall⟩
    have hT := soEvalTable_sound (consFEnv T F) ρ 0 htab
    refine ⟨e, fun n => ?_⟩
    rcases hall n with ⟨s, hs⟩
    rw [soTabEq_iff] at hs
    simp only [evalSOTerm, consEnv, consFEnv] at hs
    have hts := hT s e n
    simp only [consFEnv] at hts
    rw [hts] at hs
    cases hev : evalCode s e n with
    | none => rw [hev, encodeOpt] at hs; cases hs
    | some v =>
      rw [hev, encodeOpt] at hs
      injection hs with hv
      exact ⟨s, by rw [hev, hv]⟩
  · rintro ⟨e, he⟩
    refine ⟨realEvalTable, soEvalTable_complete (consFEnv realEvalTable F) ρ 0
              (fun s e' n' => realEvalTable_at s e' n'), e, fun n => ?_⟩
    rcases he n with ⟨s, hs⟩
    refine ⟨s, ?_⟩
    rw [soTabEq_iff]
    simp only [evalSOTerm, consEnv, consFEnv, realEvalTable_at, hs, encodeOpt]

private theorem ctToSO_iff (φ : ArithFormula) (hpure : PureArith φ) :
    ConstructivelyTrue (fun _ _ => False) (fun _ => 0) φ ↔
    SOHolds (fun _ _ => 0) (fun _ => 0) (ctToSO φ) := by
  simp only [ctToSO, SOHolds, ConstructivelyTrue]
  constructor
  · rintro ⟨α, hcomp, hreal⟩
    refine ⟨α, ?_, ?_⟩
    · exact (soComputable_iff (consFEnv α (fun _ _ => 0)) (fun _ => 0) 0).mpr hcomp
    · exact (soRealizes_iff φ hpure (consFEnv α (fun _ _ => 0)) (fun _ => 0) 0).mpr hreal
  · rintro ⟨α, hcomp, hreal⟩
    refine ⟨α, ?_, ?_⟩
    · exact (soComputable_iff (consFEnv α (fun _ _ => 0)) (fun _ => 0) 0).mp hcomp
    · exact (soRealizes_iff φ hpure (consFEnv α (fun _ _ => 0)) (fun _ => 0) 0).mp hreal

end OMA.P_mo_435746

open OMA.P_mo_435746 in
theorem OMA.solution : type_of% @OMA.S_mo_435746.main :=
  ⟨k2App_det,
   k2App_cont,
   fun O φ ρ => realizes_iff_holds O φ ρ,
   fun O φ ρ => constructivelyTrue_sound O φ ρ,
   halt_lem_separated,
   halt_lem_imp_bot_unrealizable,
   fun P Q => oracle_imp_iff_k2TuringRed P Q,
   fun φ hpure => ctToSO_iff φ hpure⟩
