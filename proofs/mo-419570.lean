import OMAStatements.S_mo_419570

/-!
# Proof for mo-419570: Degrees Computing No C.E.A. Set
-/

namespace OMA.S_mo_419570.Proof

open OMA.S_mo_419570

/-! ## Part 1: Fuel monotonicity and determinism -/

private theorem eval_mono_pair (s₁ : Nat) :
    (∀ (e : OracleProg) (X : Nat → Bool) (x y s₂ : Nat),
      eval s₁ e X x = some y → s₁ ≤ s₂ → eval s₂ e X x = some y) ∧
    (∀ (e : OracleProg) (X : Nat → Bool) (x n y s₂ : Nat),
      evalMu s₁ e X x n = some y → s₁ ≤ s₂ → evalMu s₂ e X x n = some y) := by
  induction s₁ with
  | zero =>
    constructor
    · intro e X x y s₂ h _
      simp [eval] at h
    · intro e X x n y s₂ h _
      simp [evalMu] at h
  | succ s₁ ih =>
    constructor
    · intro e X x y s₂ h hle
      cases s₂ with
      | zero => omega
      | succ s₂ =>
        have hle' : s₁ ≤ s₂ := by omega
        cases e with
        | zero => simpa [eval] using h
        | succ => simpa [eval] using h
        | id => simpa [eval] using h
        | pair e₁ e₂ =>
          simp only [eval] at h ⊢
          cases h₁ : eval s₁ e₁ X x with
          | none => simp [h₁] at h
          | some a =>
            cases h₂ : eval s₁ e₂ X x with
            | none => simp [h₁, h₂] at h
            | some b =>
              simp [h₁, h₂] at h
              rw [ih.1 e₁ X x a s₂ h₁ hle', ih.1 e₂ X x b s₂ h₂ hle']; simpa using h
        | fst e =>
          simp only [eval] at h ⊢
          cases h₁ : eval s₁ e X x with
          | none => simp [h₁] at h
          | some p =>
            simp [h₁] at h
            rw [ih.1 e X x p s₂ h₁ hle']; simpa using h
        | snd e =>
          simp only [eval] at h ⊢
          cases h₁ : eval s₁ e X x with
          | none => simp [h₁] at h
          | some p =>
            simp [h₁] at h
            rw [ih.1 e X x p s₂ h₁ hle']; simpa using h
        | cond e₁ e₂ e₃ =>
          simp only [eval] at h ⊢
          cases h₁ : eval s₁ e₁ X x with
          | none => simp [h₁] at h
          | some v =>
            rw [ih.1 e₁ X x v s₂ h₁ hle']
            cases v with
            | zero =>
              simp [h₁] at h
              exact ih.1 e₂ X x y s₂ h hle'
            | succ _ =>
              simp [h₁] at h
              exact ih.1 e₃ X x y s₂ h hle'
        | comp e₁ e₂ =>
          simp only [eval] at h ⊢
          cases h₂ : eval s₁ e₂ X x with
          | none => simp [h₂] at h
          | some z =>
            simp [h₂] at h
            rw [ih.1 e₂ X x z s₂ h₂ hle']
            exact ih.1 e₁ X z y s₂ h hle'
        | primrec g he =>
          cases hn : (Nat.unpair x).2 with
          | zero =>
            simp only [eval, hn] at h ⊢
            exact ih.1 g X (Nat.unpair x).1 y s₂ h hle'
          | succ k =>
            simp only [eval, hn] at h ⊢
            cases hr : eval s₁ (.primrec g he) X (Nat.pair (Nat.unpair x).1 k) with
            | none => simp [hr] at h
            | some r =>
              simp [hr] at h
              rw [ih.1 (.primrec g he) X (Nat.pair (Nat.unpair x).1 k) r s₂ hr hle']
              exact ih.1 he X (Nat.pair (Nat.unpair x).1 (Nat.pair k r)) y s₂ h hle'
        | query e =>
          simp only [eval] at h ⊢
          cases h₁ : eval s₁ e X x with
          | none => simp [h₁] at h
          | some q =>
            simp [h₁] at h
            rw [ih.1 e X x q s₂ h₁ hle']; simpa using h
        | mu e =>
          simp only [eval] at h ⊢
          exact ih.2 e X x 0 y s₂ h hle'
    · intro e X x n y s₂ h hle
      cases s₂ with
      | zero => omega
      | succ s₂ =>
        have hle' : s₁ ≤ s₂ := by omega
        simp only [evalMu] at h ⊢
        cases h₁ : eval s₁ e X (Nat.pair x n) with
        | none => simp [h₁] at h
        | some v =>
          rw [ih.1 e X (Nat.pair x n) v s₂ h₁ hle']
          cases v with
          | zero => simpa [h₁] using h
          | succ _ =>
            simp [h₁] at h
            exact ih.2 e X x (n + 1) y s₂ h hle'

private theorem eval_mono {s₁ s₂ : Nat} {e : OracleProg} {X : Nat → Bool} {x y : Nat}
    (h : eval s₁ e X x = some y) (hle : s₁ ≤ s₂) :
    eval s₂ e X x = some y :=
  (eval_mono_pair s₁).1 e X x y s₂ h hle

private theorem eval_det {s₁ s₂ : Nat} {e : OracleProg} {X : Nat → Bool} {x y₁ y₂ : Nat}
    (h₁ : eval s₁ e X x = some y₁) (h₂ : eval s₂ e X x = some y₂) :
    y₁ = y₂ := by
  have hm₁ := eval_mono h₁ (Nat.le_max_left s₁ s₂)
  have hm₂ := eval_mono h₂ (Nat.le_max_right s₁ s₂)
  rw [hm₁] at hm₂
  exact Option.some.inj hm₂

/-! ## Part 2: Oracle substitution -/

private def substOracle (eB : OracleProg) : OracleProg → OracleProg
  | .zero => .zero
  | .succ => .succ
  | .id => .id
  | .pair e₁ e₂ => .pair (substOracle eB e₁) (substOracle eB e₂)
  | .fst e => .fst (substOracle eB e)
  | .snd e => .snd (substOracle eB e)
  | .cond e₁ e₂ e₃ => .cond (substOracle eB e₁) (substOracle eB e₂) (substOracle eB e₃)
  | .comp e₁ e₂ => .comp (substOracle eB e₁) (substOracle eB e₂)
  | .primrec g h => .primrec (substOracle eB g) (substOracle eB h)
  | .query e => .comp eB (substOracle eB e)
  | .mu e => .mu (substOracle eB e)

private theorem substOracle_fwd_pair {eB : OracleProg} {B A : Nat → Bool}
    (hB : ∀ q : Nat, ∃ s : Nat, eval s eB A q = some (if B q then 1 else 0)) (s : Nat) :
    (∀ (e : OracleProg) (x y : Nat),
      eval s e B x = some y → ∃ s' : Nat, eval s' (substOracle eB e) A x = some y) ∧
    (∀ (e : OracleProg) (x n y : Nat),
      evalMu s e B x n = some y → ∃ s' : Nat, evalMu s' (substOracle eB e) A x n = some y) := by
  induction s with
  | zero =>
    constructor
    · intro e x y h; simp [eval] at h
    · intro e x n y h; simp [evalMu] at h
  | succ s ih =>
    constructor
    · intro e x y h
      cases e with
      | zero =>
        simp [eval] at h
        exact ⟨1, by simp [substOracle, eval, h]⟩
      | succ =>
        simp [eval] at h
        exact ⟨1, by simp [substOracle, eval, h]⟩
      | id =>
        simp [eval] at h
        exact ⟨1, by simp [substOracle, eval, h]⟩
      | pair e₁ e₂ =>
        simp only [eval] at h
        cases h₁ : eval s e₁ B x with
        | none => simp [h₁] at h
        | some a =>
          cases h₂ : eval s e₂ B x with
          | none => simp [h₁, h₂] at h
          | some b =>
            simp [h₁, h₂] at h
            obtain ⟨s₁, hs₁⟩ := ih.1 e₁ x a h₁
            obtain ⟨s₂, hs₂⟩ := ih.1 e₂ x b h₂
            refine ⟨max s₁ s₂ + 1, ?_⟩
            simp only [substOracle, eval]
            rw [eval_mono hs₁ (Nat.le_max_left s₁ s₂), eval_mono hs₂ (Nat.le_max_right s₁ s₂)]; simpa using h
      | fst e =>
        simp only [eval] at h
        cases h₁ : eval s e B x with
        | none => simp [h₁] at h
        | some p =>
          simp [h₁] at h
          obtain ⟨s₁, hs₁⟩ := ih.1 e x p h₁
          exact ⟨s₁ + 1, by simp [substOracle, eval, hs₁, h]⟩
      | snd e =>
        simp only [eval] at h
        cases h₁ : eval s e B x with
        | none => simp [h₁] at h
        | some p =>
          simp [h₁] at h
          obtain ⟨s₁, hs₁⟩ := ih.1 e x p h₁
          exact ⟨s₁ + 1, by simp [substOracle, eval, hs₁, h]⟩
      | cond e₁ e₂ e₃ =>
        simp only [eval] at h
        cases h₁ : eval s e₁ B x with
        | none => simp [h₁] at h
        | some v =>
          obtain ⟨s₁, hs₁⟩ := ih.1 e₁ x v h₁
          cases v with
          | zero =>
            simp [h₁] at h
            obtain ⟨s₂, hs₂⟩ := ih.1 e₂ x y h
            refine ⟨max s₁ s₂ + 1, ?_⟩
            simp only [substOracle, eval]
            rw [eval_mono hs₁ (Nat.le_max_left s₁ s₂)]
            exact eval_mono hs₂ (Nat.le_max_right s₁ s₂)
          | succ _ =>
            simp [h₁] at h
            obtain ⟨s₃, hs₃⟩ := ih.1 e₃ x y h
            refine ⟨max s₁ s₃ + 1, ?_⟩
            simp only [substOracle, eval]
            rw [eval_mono hs₁ (Nat.le_max_left s₁ s₃)]
            exact eval_mono hs₃ (Nat.le_max_right s₁ s₃)
      | comp e₁ e₂ =>
        simp only [eval] at h
        cases h₂ : eval s e₂ B x with
        | none => simp [h₂] at h
        | some z =>
          simp [h₂] at h
          obtain ⟨s₂, hs₂⟩ := ih.1 e₂ x z h₂
          obtain ⟨s₁, hs₁⟩ := ih.1 e₁ z y h
          refine ⟨max s₁ s₂ + 1, ?_⟩
          simp only [substOracle, eval]
          rw [eval_mono hs₂ (Nat.le_max_right s₁ s₂)]
          exact eval_mono hs₁ (Nat.le_max_left s₁ s₂)
      | primrec g he =>
        simp only [eval] at h
        cases hn : (Nat.unpair x).2 with
        | zero =>
          simp [hn] at h
          obtain ⟨s₁, hs₁⟩ := ih.1 g (Nat.unpair x).1 y h
          refine ⟨s₁ + 1, ?_⟩
          simp only [substOracle, eval, hn]
          exact hs₁
        | succ k =>
          simp [hn] at h
          cases hr : eval s (.primrec g he) B (Nat.pair (Nat.unpair x).1 k) with
          | none => simp [hr] at h
          | some r =>
            simp [hr] at h
            obtain ⟨s₁, hs₁⟩ := ih.1 (.primrec g he) (Nat.pair (Nat.unpair x).1 k) r hr
            obtain ⟨s₂, hs₂⟩ := ih.1 he (Nat.pair (Nat.unpair x).1 (Nat.pair k r)) y h
            refine ⟨max s₁ s₂ + 1, ?_⟩
            simp only [substOracle, eval, hn]
            have hs₁' : eval s₁ (.primrec (substOracle eB g) (substOracle eB he)) A (Nat.pair (Nat.unpair x).1 k) = some r := hs₁
            rw [eval_mono hs₁' (Nat.le_max_left s₁ s₂)]
            exact eval_mono hs₂ (Nat.le_max_right s₁ s₂)
      | query e =>
        simp only [eval] at h
        cases h₁ : eval s e B x with
        | none => simp [h₁] at h
        | some q =>
          simp [h₁] at h
          obtain ⟨s₁, hs₁⟩ := ih.1 e x q h₁
          obtain ⟨s₂, hs₂⟩ := hB q
          refine ⟨max s₁ s₂ + 1, ?_⟩
          simp only [substOracle, eval]
          rw [eval_mono hs₁ (Nat.le_max_left s₁ s₂)]
          rw [← h]
          exact eval_mono hs₂ (Nat.le_max_right s₁ s₂)
      | mu e =>
        simp only [eval] at h
        obtain ⟨s', hs'⟩ := ih.2 e x 0 y h
        exact ⟨s' + 1, by simpa [substOracle, eval] using hs'⟩
    · intro e x n y h
      simp only [evalMu] at h
      cases h₁ : eval s e B (Nat.pair x n) with
      | none => simp [h₁] at h
      | some v =>
        obtain ⟨s₁, hs₁⟩ := ih.1 e (Nat.pair x n) v h₁
        cases v with
        | zero =>
          simp [h₁] at h
          refine ⟨s₁ + 1, ?_⟩
          simp only [evalMu]
          rw [hs₁, h]
        | succ _ =>
          simp [h₁] at h
          obtain ⟨s₂, hs₂⟩ := ih.2 e x (n + 1) y h
          refine ⟨max s₁ s₂ + 1, ?_⟩
          simp only [evalMu]
          rw [eval_mono hs₁ (Nat.le_max_left s₁ s₂)]
          exact (eval_mono_pair s₂).2 (substOracle eB e) A x (n + 1) y (max s₁ s₂) hs₂ (Nat.le_max_right s₁ s₂)

private theorem substOracle_bwd_pair {eB : OracleProg} {B A : Nat → Bool}
    (hB : ∀ q : Nat, ∃ s : Nat, eval s eB A q = some (if B q then 1 else 0)) (s : Nat) :
    (∀ (e : OracleProg) (x y : Nat),
      eval s (substOracle eB e) A x = some y → ∃ s' : Nat, eval s' e B x = some y) ∧
    (∀ (e : OracleProg) (x n y : Nat),
      evalMu s (substOracle eB e) A x n = some y → ∃ s' : Nat, evalMu s' e B x n = some y) := by
  induction s with
  | zero =>
    constructor
    · intro e x y h; simp [eval] at h
    · intro e x n y h; simp [evalMu] at h
  | succ s ih =>
    constructor
    · intro e x y h
      cases e with
      | zero =>
        simp [substOracle, eval] at h
        exact ⟨1, by simp [eval, h]⟩
      | succ =>
        simp [substOracle, eval] at h
        exact ⟨1, by simp [eval, h]⟩
      | id =>
        simp [substOracle, eval] at h
        exact ⟨1, by simp [eval, h]⟩
      | pair e₁ e₂ =>
        simp only [substOracle, eval] at h
        cases h₁ : eval s (substOracle eB e₁) A x with
        | none => simp [h₁] at h
        | some a =>
          cases h₂ : eval s (substOracle eB e₂) A x with
          | none => simp [h₁, h₂] at h
          | some b =>
            simp [h₁, h₂] at h
            obtain ⟨s₁, hs₁⟩ := ih.1 e₁ x a h₁
            obtain ⟨s₂, hs₂⟩ := ih.1 e₂ x b h₂
            refine ⟨max s₁ s₂ + 1, ?_⟩
            simp only [eval]
            rw [eval_mono hs₁ (Nat.le_max_left s₁ s₂), eval_mono hs₂ (Nat.le_max_right s₁ s₂)]; simpa using h
      | fst e =>
        simp only [substOracle, eval] at h
        cases h₁ : eval s (substOracle eB e) A x with
        | none => simp [h₁] at h
        | some p =>
          simp [h₁] at h
          obtain ⟨s₁, hs₁⟩ := ih.1 e x p h₁
          exact ⟨s₁ + 1, by simp [eval, hs₁, h]⟩
      | snd e =>
        simp only [substOracle, eval] at h
        cases h₁ : eval s (substOracle eB e) A x with
        | none => simp [h₁] at h
        | some p =>
          simp [h₁] at h
          obtain ⟨s₁, hs₁⟩ := ih.1 e x p h₁
          exact ⟨s₁ + 1, by simp [eval, hs₁, h]⟩
      | cond e₁ e₂ e₃ =>
        simp only [substOracle, eval] at h
        cases h₁ : eval s (substOracle eB e₁) A x with
        | none => simp [h₁] at h
        | some v =>
          obtain ⟨s₁, hs₁⟩ := ih.1 e₁ x v h₁
          cases v with
          | zero =>
            simp [h₁] at h
            obtain ⟨s₂, hs₂⟩ := ih.1 e₂ x y h
            refine ⟨max s₁ s₂ + 1, ?_⟩
            simp only [eval]
            rw [eval_mono hs₁ (Nat.le_max_left s₁ s₂)]
            exact eval_mono hs₂ (Nat.le_max_right s₁ s₂)
          | succ _ =>
            simp [h₁] at h
            obtain ⟨s₃, hs₃⟩ := ih.1 e₃ x y h
            refine ⟨max s₁ s₃ + 1, ?_⟩
            simp only [eval]
            rw [eval_mono hs₁ (Nat.le_max_left s₁ s₃)]
            exact eval_mono hs₃ (Nat.le_max_right s₁ s₃)
      | comp e₁ e₂ =>
        simp only [substOracle, eval] at h
        cases h₂ : eval s (substOracle eB e₂) A x with
        | none => simp [h₂] at h
        | some z =>
          simp [h₂] at h
          obtain ⟨s₂, hs₂⟩ := ih.1 e₂ x z h₂
          obtain ⟨s₁, hs₁⟩ := ih.1 e₁ z y h
          refine ⟨max s₁ s₂ + 1, ?_⟩
          simp only [eval]
          rw [eval_mono hs₂ (Nat.le_max_right s₁ s₂)]
          exact eval_mono hs₁ (Nat.le_max_left s₁ s₂)
      | primrec g he =>
        simp only [substOracle, eval] at h
        cases hn : (Nat.unpair x).2 with
        | zero =>
          simp [hn] at h
          obtain ⟨s₁, hs₁⟩ := ih.1 g (Nat.unpair x).1 y h
          refine ⟨s₁ + 1, ?_⟩
          simp only [eval, hn]
          exact hs₁
        | succ k =>
          simp [hn] at h
          cases hr : eval s (.primrec (substOracle eB g) (substOracle eB he)) A (Nat.pair (Nat.unpair x).1 k) with
          | none => simp [hr] at h
          | some r =>
            simp [hr] at h
            obtain ⟨s₁, hs₁⟩ := ih.1 (.primrec g he) (Nat.pair (Nat.unpair x).1 k) r hr
            obtain ⟨s₂, hs₂⟩ := ih.1 he (Nat.pair (Nat.unpair x).1 (Nat.pair k r)) y h
            refine ⟨max s₁ s₂ + 1, ?_⟩
            simp only [eval, hn]
            rw [eval_mono hs₁ (Nat.le_max_left s₁ s₂)]
            exact eval_mono hs₂ (Nat.le_max_right s₁ s₂)
      | query e =>
        simp only [substOracle, eval] at h
        cases h₁ : eval s (substOracle eB e) A x with
        | none => simp [h₁] at h
        | some q =>
          simp [h₁] at h
          obtain ⟨s₁, hs₁⟩ := ih.1 e x q h₁
          obtain ⟨s₂, hs₂⟩ := hB q
          have hy := eval_det h hs₂
          refine ⟨s₁ + 1, ?_⟩
          simp only [eval, hs₁, hy]
      | mu e =>
        simp only [substOracle, eval] at h
        obtain ⟨s', hs'⟩ := ih.2 e x 0 y h
        exact ⟨s' + 1, by simpa [eval] using hs'⟩
    · intro e x n y h
      simp only [evalMu] at h
      cases h₁ : eval s (substOracle eB e) A (Nat.pair x n) with
      | none => simp [h₁] at h
      | some v =>
        obtain ⟨s₁, hs₁⟩ := ih.1 e (Nat.pair x n) v h₁
        cases v with
        | zero =>
          simp [h₁] at h
          refine ⟨s₁ + 1, ?_⟩
          simp only [evalMu]
          rw [hs₁, h]
        | succ _ =>
          simp [h₁] at h
          obtain ⟨s₂, hs₂⟩ := ih.2 e x (n + 1) y h
          refine ⟨max s₁ s₂ + 1, ?_⟩
          simp only [evalMu]
          rw [eval_mono hs₁ (Nat.le_max_left s₁ s₂)]
          exact (eval_mono_pair s₂).2 e B x (n + 1) y (max s₁ s₂) hs₂ (Nat.le_max_right s₁ s₂)

/-! ## Part 3: Preorder properties and c.e. closure -/

private theorem turingRed_refl (A : Nat → Bool) : TuringRed A A :=
  ⟨.query .id, fun x => ⟨2, by simp [eval]⟩⟩

private theorem turingRed_trans (A B C : Nat → Bool)
    (hCB : TuringRed C B) (hBA : TuringRed B A) : TuringRed C A := by
  obtain ⟨eC, hC⟩ := hCB
  obtain ⟨eB, hB⟩ := hBA
  refine ⟨substOracle eB eC, fun x => ?_⟩
  obtain ⟨s, hs⟩ := hC x
  exact (substOracle_fwd_pair hB s).1 eC x _ hs

private theorem ceIn_trans_turingRed {C B A : Nat → Bool}
    (hCB : CEIn C B) (hBA : TuringRed B A) : CEIn C A := by
  obtain ⟨eC, hC⟩ := hCB
  obtain ⟨eB, hB⟩ := hBA
  refine ⟨substOracle eB eC, fun x => ?_⟩
  rw [hC x]
  constructor
  · rintro ⟨s, y, hs⟩
    obtain ⟨s', hs'⟩ := (substOracle_fwd_pair hB s).1 eC x y hs
    exact ⟨s', y, hs'⟩
  · rintro ⟨s, y, hs⟩
    obtain ⟨s', hs'⟩ := (substOracle_bwd_pair hB s).1 eC x y hs
    exact ⟨s', y, hs'⟩

private theorem computable_le_any (X : Nat → Bool) :
    TuringRed (fun _ => false) X :=
  ⟨.zero, fun _ => ⟨1, rfl⟩⟩

private theorem turingRed_of_computable {D X : Nat → Bool}
    (hD : TuringRed D (fun _ => false)) : TuringRed D X :=
  turingRed_trans X (fun _ => false) D hD (computable_le_any X)

/-! ## Part 4: Join of two sets and arithmetic helper programs -/

private def joinSet (B C : Nat → Bool) : Nat → Bool :=
  fun n => if n % 2 = 0 then B (n / 2) else C (n / 2)

private def mul2Prog : OracleProg :=
  .primrec .zero (.comp .succ (.comp .succ (.comp (.snd .id) (.snd .id))))

private def mul2SuccProg : OracleProg :=
  .comp .succ mul2Prog

private def mod2Prog : OracleProg :=
  .primrec .zero (.cond (.comp (.snd .id) (.snd .id)) (.comp .succ .zero) .zero)

private def div2Prog : OracleProg :=
  .primrec .zero
    (.cond (.comp mod2Prog (.pair .zero (.comp (.fst .id) (.snd .id))))
      (.comp (.snd .id) (.snd .id))
      (.comp .succ (.comp (.snd .id) (.snd .id))))

private theorem eval_primrec_succ (f : Nat) (g he : OracleProg) (X : Nat → Bool) (a k : Nat) :
    eval (f + 1) (.primrec g he) X (Nat.pair a (k + 1)) =
      match eval f (.primrec g he) X (Nat.pair a k) with
      | none => none
      | some r => eval f he X (Nat.pair a (Nat.pair k r)) := by
  simp only [eval, Nat.unpair_pair]; rfl

private theorem mul2Prog_eval (X : Nat → Bool) (k : Nat) :
    ∃ s : Nat, eval s mul2Prog X (Nat.pair 0 k) = some (2 * k) := by
  induction k with
  | zero =>
    refine ⟨2, ?_⟩
    simp [mul2Prog, eval, Nat.unpair_pair]
  | succ k ih =>
    obtain ⟨s, hs⟩ := ih
    have hs' : eval (s + 5) mul2Prog X (Nat.pair 0 k) = some (2 * k) := eval_mono hs (by omega)
    refine ⟨s + 6, ?_⟩
    dsimp only [mul2Prog] at hs' ⊢
    rw [eval_primrec_succ, hs']
    simp [eval, Nat.unpair_pair]
    omega

private theorem mod2Prog_eval (X : Nat → Bool) (k : Nat) :
    ∃ s : Nat, eval s mod2Prog X (Nat.pair 0 k) = some (k % 2) := by
  induction k with
  | zero =>
    refine ⟨2, ?_⟩
    simp [mod2Prog, eval, Nat.unpair_pair]
  | succ k ih =>
    obtain ⟨s, hs⟩ := ih
    have hs' : eval (s + 5) mod2Prog X (Nat.pair 0 k) = some (k % 2) := eval_mono hs (by omega)
    refine ⟨s + 6, ?_⟩
    dsimp only [mod2Prog] at hs' ⊢
    rw [eval_primrec_succ, hs']
    by_cases hk : k % 2 = 0
    · simp [hk, eval, Nat.unpair_pair]
      omega
    · have hk1 : k % 2 = 1 := by omega
      simp [hk1, eval, Nat.unpair_pair]
      omega

private theorem div2Prog_eval (X : Nat → Bool) (k : Nat) :
    ∃ s : Nat, eval s div2Prog X (Nat.pair 0 k) = some (k / 2) := by
  induction k with
  | zero =>
    refine ⟨2, ?_⟩
    simp [div2Prog, eval, Nat.unpair_pair]
  | succ k ih =>
    obtain ⟨s₁, hs₁⟩ := ih
    obtain ⟨s₂, hs₂⟩ := mod2Prog_eval X k
    have hs₁' : eval (max s₁ s₂ + 7) div2Prog X (Nat.pair 0 k) = some (k / 2) :=
      eval_mono hs₁ (by omega)
    have hs₂' : eval (max s₁ s₂ + 5) mod2Prog X (Nat.pair 0 k) = some (k % 2) :=
      eval_mono hs₂ (by omega)
    refine ⟨max s₁ s₂ + 8, ?_⟩
    dsimp only [div2Prog] at hs₁' ⊢
    rw [eval_primrec_succ, hs₁']
    simp only [eval, Nat.unpair_pair]
    rw [hs₂']
    by_cases hk : k % 2 = 0
    · simp [hk]
      omega
    · have hk1 : k % 2 = 1 := by omega
      simp [hk1]
      omega

private theorem turingRed_left_join (B C : Nat → Bool) :
    TuringRed B (joinSet B C) := by
  refine ⟨.query (.comp mul2Prog (.pair .zero .id)), fun x => ?_⟩
  obtain ⟨s, hs⟩ := mul2Prog_eval (joinSet B C) x
  refine ⟨s + 5, ?_⟩
  simp only [eval]
  rw [eval_mono hs (by omega)]
  have hmod : (2 * x) % 2 = 0 := by omega
  have hdiv : (2 * x) / 2 = x := by omega
  simp [joinSet, hdiv]

private theorem turingRed_right_join (B C : Nat → Bool) :
    TuringRed C (joinSet B C) := by
  refine ⟨.query (.comp mul2SuccProg (.pair .zero .id)), fun x => ?_⟩
  obtain ⟨s, hs⟩ := mul2Prog_eval (joinSet B C) x
  refine ⟨s + 6, ?_⟩
  simp only [eval, mul2SuccProg]
  rw [eval_mono hs (by omega)]
  have hmod : (2 * x + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * x + 1) / 2 = x := by omega
  simp [joinSet, hdiv]

private theorem turingRed_join {A B C : Nat → Bool}
    (hB : TuringRed B A) (hC : TuringRed C A) :
    TuringRed (joinSet B C) A := by
  obtain ⟨eB, heB⟩ := hB
  obtain ⟨eC, heC⟩ := hC
  refine ⟨.cond (.comp mod2Prog (.pair .zero .id))
    (.comp eB (.comp div2Prog (.pair .zero .id)))
    (.comp eC (.comp div2Prog (.pair .zero .id))), fun n => ?_⟩
  obtain ⟨s₁, hs₁⟩ := mod2Prog_eval A n
  obtain ⟨s₂, hs₂⟩ := div2Prog_eval A n
  obtain ⟨sB, hBs⟩ := heB (n / 2)
  obtain ⟨sC, hCs⟩ := heC (n / 2)
  let S := max (max s₁ s₂) (max sB sC)
  refine ⟨S + 10, ?_⟩
  simp only [eval]
  rw [eval_mono hs₁ (by omega)]
  by_cases hn : n % 2 = 0
  · simp only [hn]
    rw [eval_mono hs₂ (by omega)]
    simp only
    rw [eval_mono hBs (by omega)]
    simp [joinSet, hn]
  · have hn1 : n % 2 = 1 := by omega
    simp only [hn1]
    rw [eval_mono hs₂ (by omega)]
    simp only
    rw [eval_mono hCs (by omega)]
    simp [joinSet, hn]

private def haltIfTrueProg : OracleProg :=
  .mu (.cond (.query (.fst .id)) (.comp .succ .zero) .zero)

private theorem haltIfTrueProg_iff (B : Nat → Bool) (q : Nat) :
    B q = true ↔ ∃ s y : Nat, eval s haltIfTrueProg B q = some y := by
  constructor
  · intro hq
    refine ⟨7, 0, ?_⟩
    simp [haltIfTrueProg, eval, evalMu, Nat.unpair_pair, hq]
  · rintro ⟨s, y, hs⟩
    cases hq : B q with
    | true => rfl
    | false =>
      exfalso
      have hstep : ∀ (f n : Nat),
          eval (f + 4) (.cond (.query (.fst .id)) (.comp .succ .zero) .zero) B (Nat.pair q n) = some 1 := by
        intro f n
        simp [eval, Nat.unpair_pair, hq]
      have hnone : ∀ (f n : Nat), evalMu f (.cond (.query (.fst .id)) (.comp .succ .zero) .zero) B q n = none := by
        intro f
        induction f using Nat.strong_induction_on with
        | h f ih =>
          intro n
          rcases f with _ | _ | _ | _ | _ | f
          · rfl
          · simp [evalMu, eval]
          · simp [evalMu, eval]
          · simp [evalMu, eval]
          · simp [evalMu, eval]
          · change (match eval (f + 4) (.cond (.query (.fst .id)) (.comp .succ .zero) .zero) B (Nat.pair q n) with
              | none => none
              | some 0 => some n
              | some (_ + 1) => evalMu (f + 4) (.cond (.query (.fst .id)) (.comp .succ .zero) .zero) B q (n + 1)) = none
            rw [hstep f n]
            exact ih (f + 4) (by omega) (n + 1)
      cases s with
      | zero => simp [eval] at hs
      | succ s =>
        simp only [haltIfTrueProg, eval] at hs
        rw [hnone s 0] at hs
        cases hs

private theorem eval_cond_join_bwd {e₀ e₁ : OracleProg} {B : Nat → Bool} {n s y : Nat}
    (hs : eval s (.cond (.comp mod2Prog (.pair .zero .id))
      (.comp e₀ (.comp div2Prog (.pair .zero .id)))
      (.comp e₁ (.comp div2Prog (.pair .zero .id)))) B n = some y) :
    (n % 2 = 0 → ∃ s' : Nat, eval s' e₀ B (n / 2) = some y) ∧
    (n % 2 ≠ 0 → ∃ s' : Nat, eval s' e₁ B (n / 2) = some y) := by
  obtain ⟨s₁, hs₁⟩ := mod2Prog_eval B n
  obtain ⟨s₂, hs₂⟩ := div2Prog_eval B n
  have hmod : eval (s₁ + 3) (.comp mod2Prog (.pair .zero .id)) B n = some (n % 2) := by
    simp only [eval]
    exact eval_mono hs₁ (by omega)
  have hdiv : eval (s₂ + 3) (.comp div2Prog (.pair .zero .id)) B n = some (n / 2) := by
    simp only [eval]
    exact eval_mono hs₂ (by omega)
  cases s with
  | zero => simp [eval] at hs
  | succ s =>
    simp only [eval] at hs
    cases hcond : eval s (.comp mod2Prog (.pair .zero .id)) B n with
    | none => simp [hcond] at hs
    | some v =>
      have hv : v = n % 2 := eval_det hcond hmod
      subst hv
      rw [hcond] at hs
      constructor
      · intro hn0
        simp only [hn0] at hs
        cases s with
        | zero => simp [eval] at hs
        | succ s =>
          simp only [eval] at hs
          cases harg : eval s (.comp div2Prog (.pair .zero .id)) B n with
          | none => simp [harg] at hs
          | some d =>
            have hd : d = n / 2 := eval_det harg hdiv
            subst hd
            rw [harg] at hs
            exact ⟨s, hs⟩
      · intro hn1
        have hne : n % 2 = 1 := by omega
        simp only [hne] at hs
        cases s with
        | zero => simp [eval] at hs
        | succ s =>
          simp only [eval] at hs
          cases harg : eval s (.comp div2Prog (.pair .zero .id)) B n with
          | none => simp [harg] at hs
          | some d =>
            have hd : d = n / 2 := eval_det harg hdiv
            subst hd
            rw [harg] at hs
            exact ⟨s, hs⟩

private theorem ceIn_join {B C : Nat → Bool} (hCB : CEIn C B) :
    CEIn (joinSet B C) B := by
  obtain ⟨eC, heC⟩ := hCB
  refine ⟨.cond (.comp mod2Prog (.pair .zero .id))
    (.comp haltIfTrueProg (.comp div2Prog (.pair .zero .id)))
    (.comp eC (.comp div2Prog (.pair .zero .id))), fun n => ?_⟩
  obtain ⟨s₁, hs₁⟩ := mod2Prog_eval B n
  obtain ⟨s₂, hs₂⟩ := div2Prog_eval B n
  by_cases hn : n % 2 = 0
  · simp only [joinSet, hn, ↓reduceIte]
    rw [haltIfTrueProg_iff B (n / 2)]
    constructor
    · rintro ⟨s, y, hs⟩
      refine ⟨max (max s₁ s₂) s + 10, y, ?_⟩
      simp only [eval]
      rw [eval_mono hs₁ (by omega), hn]
      simp only
      rw [eval_mono hs₂ (by omega)]
      exact eval_mono hs (by omega)
    · rintro ⟨s, y, hs⟩
      obtain ⟨s', hs'⟩ := (eval_cond_join_bwd hs).1 hn
      exact ⟨s', y, hs'⟩
  · simp only [joinSet, hn, ↓reduceIte]
    rw [heC (n / 2)]
    constructor
    · rintro ⟨s, y, hs⟩
      refine ⟨max (max s₁ s₂) s + 10, y, ?_⟩
      have hn1 : n % 2 = 1 := by omega
      simp only [eval]
      rw [eval_mono hs₁ (by omega), hn1]
      simp only
      rw [eval_mono hs₂ (by omega)]
      exact eval_mono hs (by omega)
    · rintro ⟨s, y, hs⟩
      obtain ⟨s', hs'⟩ := (eval_cond_join_bwd hs).2 hn
      exact ⟨s', y, hs'⟩

/-! ## Part 5: Main theorems for `ComputesNoCEA` -/

private theorem computesNoCEA_iff_char (A : Nat → Bool) :
    ComputesNoCEA A ↔
    ∀ B C : Nat → Bool, TuringRed B A → TuringRed C A → CEIn C B → TuringRed C B := by
  constructor
  · intro hno B C hBA hCA hCB
    by_cases hred : TuringRed C B
    · exact hred
    · exfalso
      let D := joinSet B C
      have hDA : TuringRed D A := turingRed_join hBA hCA
      have hBD : TuringRed B D := turingRed_left_join B C
      have hCD : TuringRed C D := turingRed_right_join B C
      have hnDB : ¬ TuringRed D B := by
        intro hDB
        exact hred (turingRed_trans B D C hCD hDB)
      have hce : CEIn D B := ceIn_join hCB
      exact hno D hDA ⟨B, hBD, hnDB, hce⟩
  · intro hchar D hDA ⟨X, hXD, hnDX, hce⟩
    have hXA : TuringRed X A := turingRed_trans A D X hXD hDA
    exact hnDX (hchar X D hXA hDA hce)

private theorem computesNoCEA_downward (A D : Nat → Bool)
    (hA : ComputesNoCEA A) (hDA : TuringRed D A) : ComputesNoCEA D := by
  intro E hED
  exact hA E (turingRed_trans A D E hED hDA)

private theorem computable_computesNoCEA (A : Nat → Bool)
    (hA : TuringRed A (fun _ => false)) : ComputesNoCEA A := by
  intro D hDA ⟨X, _, hnDX, _⟩
  have hDcomp : TuringRed D (fun _ => false) := turingRed_trans _ A D hDA hA
  exact hnDX (turingRed_of_computable hDcomp)

private theorem noncomputable_ce_below_not_computesNoCEA (A E : Nat → Bool)
    (hEA : TuringRed E A) (hnE : ¬ TuringRed E (fun _ => false))
    (hce : CEIn E (fun _ => false)) : ¬ ComputesNoCEA A := by
  intro hno
  exact hno E hEA ⟨fun _ => false, computable_le_any E, hnE, hce⟩

private theorem minimal_nonCE_computesNoCEA (A : Nat → Bool)
    (hmin : IsMinimalDegree A)
    (hnoCE : ¬ ∃ E : Nat → Bool, TuringRed A E ∧ TuringRed E A ∧ CEIn E (fun _ => false)) :
    ComputesNoCEA A := by
  intro D hDA ⟨X, hXD, hnDX, hce⟩
  have hXA : TuringRed X A := turingRed_trans A D X hXD hDA
  rcases hmin.2 D hDA with hDcomp | hAD
  · exact hnDX (turingRed_of_computable hDcomp)
  · rcases hmin.2 X hXA with hXcomp | hAX
    · have hDce : CEIn D (fun _ => false) := ceIn_trans_turingRed hce hXcomp
      exact hnoCE ⟨D, hAD, hDA, hDce⟩
    · exact hnDX (turingRed_trans X A D hDA hAX)

end OMA.S_mo_419570.Proof

theorem OMA.solution : type_of% @OMA.S_mo_419570.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.S_mo_419570.Proof.turingRed_refl
  · exact OMA.S_mo_419570.Proof.turingRed_trans
  · exact OMA.S_mo_419570.Proof.computesNoCEA_iff_char
  · exact OMA.S_mo_419570.Proof.computesNoCEA_downward
  · exact OMA.S_mo_419570.Proof.computable_computesNoCEA
  · exact OMA.S_mo_419570.Proof.noncomputable_ce_below_not_computesNoCEA
  · exact OMA.S_mo_419570.Proof.minimal_nonCE_computesNoCEA
