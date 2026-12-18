import OMAStatements.S_mo_344446

/-!
# Constructive Proof of MO 344446: Proof Theory & Reverse Mathematics of Gödel's System $T$

Zero `Classical.choice` (purely constructive Lean 4 proof) of `OMA.S_mo_344446.main`.
-/

namespace OMA.P_mo_344446

open OMA.S_mo_344446

/-! ## Part 1: Operational Soundness & Tait Normalization / Totality of System $T$ -/

private theorem eval_numeral (n : Nat) : eval (numeral n) = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change Nat.succ (eval (numeral k)) = k + 1
    rw [ih]

private theorem step_sound {τ : Ty} {t t' : Term τ} (h : Step t t') : eval t = eval t' := by
  induction h with
  | kRedex _ _ => rfl
  | sRedex _ _ _ => rfl
  | recZero _ _ => rfl
  | recSucc _ _ _ => rfl
  | appL _ _ ih =>
    dsimp only [eval]
    rw [ih]
  | appR _ _ ih =>
    dsimp only [eval]
    rw [ih]

private theorem multiStep_appR {σ τ : Ty} (f : Term (.arr σ τ)) {x x' : Term σ}
    (h : MultiStep x x') : MultiStep (.app f x) (.app f x') := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (.appR f hs) ih

private def Red : (τ : Ty) → Term τ → Prop
  | .nat, t => MultiStep t (numeral (eval t))
  | .arr σ τ, f => ∀ x : Term σ, Red σ x → Red τ (.app f x)

private theorem red_back_step : {τ : Ty} → {t t' : Term τ} → Step t t' → Red τ t' → Red τ t
  | .nat, _, _, hs, hred => by
    dsimp only [Red] at hred ⊢
    rw [step_sound hs]
    exact .step hs hred
  | .arr _ _, _, _, hs, hred => fun x hx =>
    red_back_step (.appL x hs) (hred x hx)

private theorem red_back_multi {τ : Ty} {t t' : Term τ}
    (h : MultiStep t t') (hred : Red τ t') : Red τ t := by
  induction h with
  | refl _ => exact hred
  | step hs _ ih => exact red_back_step hs (ih hred)

private theorem red_numeral (n : Nat) : Red .nat (numeral n) := by
  change MultiStep (numeral n) (numeral (eval (numeral n)))
  rw [eval_numeral]
  exact .refl _

private theorem term_red : {τ : Ty} → (t : Term τ) → Red τ t
  | _, .zero => .refl .zero
  | _, .succ => fun x hx => by
    change MultiStep x (numeral (eval x)) at hx
    change MultiStep (.app .succ x) (numeral (eval x + 1))
    exact multiStep_appR .succ hx
  | _, .k => fun x hx y _ => red_back_step (.kRedex x y) hx
  | _, .s => fun f hf g hg x hx => red_back_step (.sRedex f g x) (hf x hx (.app g x) (hg x hx))
  | _, .recT σ => fun z hz st hst n hn => by
    change MultiStep n (numeral (eval n)) at hn
    have hred_num : ∀ k : Nat, Red σ (.app (.app (.app (.recT σ) z) st) (numeral k)) := by
      intro k
      induction k with
      | zero => exact red_back_step (.recZero z st) hz
      | succ m ih =>
        exact red_back_step (.recSucc z st (numeral m)) (hst (numeral m) (red_numeral m) _ ih)
    exact red_back_multi (multiStep_appR (.app (.app (.recT σ) z) st) hn) (hred_num (eval n))
  | _, .app f x => term_red f x (term_red x)

private theorem tait_norm_nat (t : Term .nat) : MultiStep t (numeral (eval t)) :=
  term_red t

private theorem tait_norm_unary (f : Term (.arr .nat .nat)) (n : Nat) :
    MultiStep (.app f (numeral n)) (numeral (eval f n)) := by
  have h := tait_norm_nat (.app f (numeral n))
  have heq : eval (.app f (numeral n)) = eval f n := by
    change eval f (eval (numeral n)) = eval f n
    rw [eval_numeral]
  rw [heq] at h
  exact h

/-! ## Part 2: Combinatory Open Terms, Bracket Abstraction, and Embedding of `PrimRec` into $T_0$ -/

private inductive Var : List Ty → Ty → Type where
  | here {Γ : List Ty} {σ : Ty} : Var (σ :: Γ) σ
  | there {Γ : List Ty} {σ τ : Ty} : Var Γ τ → Var (σ :: Γ) τ

private abbrev Env : List Ty → Type
  | [] => Unit
  | σ :: Γ => InterpTy σ × Env Γ

private def lookup : {Γ : List Ty} → {σ : Ty} → Var Γ σ → Env Γ → InterpTy σ
  | _, _, .here, (a, _) => a
  | _, _, .there v, (_, ρ) => lookup v ρ

private inductive CTerm : List Ty → Ty → Type where
  | const {Γ : List Ty} {τ : Ty} : Term τ → CTerm Γ τ
  | var {Γ : List Ty} {σ : Ty} : Var Γ σ → CTerm Γ σ
  | app {Γ : List Ty} {σ τ : Ty} : CTerm Γ (.arr σ τ) → CTerm Γ σ → CTerm Γ τ

private def CTerm.recLevel : {Γ : List Ty} → {τ : Ty} → CTerm Γ τ → Nat
  | _, _, .const t => t.recLevel
  | _, _, .var _ => 0
  | _, _, .app f x => Nat.max f.recLevel x.recLevel

private def evalCTerm : {Γ : List Ty} → {τ : Ty} → CTerm Γ τ → Env Γ → InterpTy τ
  | _, _, .const t, _ => eval t
  | _, _, .var v, ρ => lookup v ρ
  | _, _, .app f x, ρ => evalCTerm f ρ (evalCTerm x ρ)

private def combI (σ : Ty) : Term (.arr σ σ) :=
  .app (.app .s .k) (.k (τ := σ))

private def abstract {Γ : List Ty} {σ τ : Ty} : CTerm (σ :: Γ) τ → CTerm Γ (.arr σ τ)
  | .const t => .app (.const .k) (.const t)
  | .var .here => .const (combI σ)
  | .var (.there v) => .app (.const .k) (.var v)
  | .app f x => .app (.app (.const .s) (abstract f)) (abstract x)

private theorem abstract_recLevel {Γ : List Ty} {σ τ : Ty} (e : CTerm (σ :: Γ) τ) :
    (abstract e).recLevel = e.recLevel := by
  induction e with
  | const t =>
    simp only [abstract, CTerm.recLevel, Term.recLevel]
    exact Nat.zero_max t.recLevel
  | var v =>
    cases v with
    | here =>
      simp only [abstract, CTerm.recLevel, combI, Term.recLevel]
      rfl
    | there _ =>
      simp only [abstract, CTerm.recLevel, Term.recLevel]
      rfl
  | app f x ihf ihx =>
    simp only [abstract, CTerm.recLevel, Term.recLevel]
    have h0 : Nat.max 0 (abstract f).recLevel = (abstract f).recLevel := Nat.zero_max _
    rw [h0, ihf, ihx]

private theorem abstract_eval {Γ : List Ty} {σ τ : Ty} (e : CTerm (σ :: Γ) τ)
    (ρ : Env Γ) (a : InterpTy σ) :
    evalCTerm (abstract e) ρ a = evalCTerm e (a, ρ) := by
  induction e with
  | const _ =>
    simp only [abstract, evalCTerm, eval]
  | var v =>
    cases v with
    | here =>
      simp only [abstract, evalCTerm, combI, eval, lookup]
    | there _ =>
      simp only [abstract, evalCTerm, eval, lookup]
  | app f x ihf ihx =>
    simp only [abstract, evalCTerm, eval]
    rw [ihf, ihx]

private def close : {τ : Ty} → CTerm [] τ → Term τ
  | _, .const t => t
  | _, .var v => nomatch v
  | _, .app f x => .app (close f) (close x)

private theorem close_recLevel {τ : Ty} (e : CTerm [] τ) : (close e).recLevel = e.recLevel := by
  induction e with
  | const _ =>
    simp only [close, CTerm.recLevel]
  | var v => exact nomatch v
  | app f x ihf ihx =>
    simp only [close, CTerm.recLevel, Term.recLevel]
    rw [ihf, ihx]

private theorem close_eval {τ : Ty} (e : CTerm [] τ) : eval (close e) = evalCTerm e () := by
  induction e with
  | const _ =>
    simp only [close, evalCTerm]
  | var v => exact nomatch v
  | app f x ihf ihx =>
    simp only [close, evalCTerm, eval]
    rw [ihf, ihx]

private def substCTerm {Γ Δ : List Ty} {τ : Ty} (σs : ∀ {α : Ty}, Var Γ α → CTerm Δ α) :
    CTerm Γ τ → CTerm Δ τ
  | .const t => .const t
  | .var v => σs v
  | .app f x => .app (substCTerm σs f) (substCTerm σs x)

private theorem substCTerm_recLevel {Γ Δ : List Ty} {τ : Ty}
    (σs : ∀ {α : Ty}, Var Γ α → CTerm Δ α) (M : Nat)
    (hσ : ∀ {α : Ty} (v : Var Γ α), (σs v).recLevel ≤ M)
    (e : CTerm Γ τ) (he : e.recLevel ≤ M) :
    (substCTerm σs e).recLevel ≤ M := by
  induction e with
  | const _ =>
    simp only [substCTerm, CTerm.recLevel] at he ⊢
    exact he
  | var v =>
    simp only [substCTerm]
    exact hσ v
  | app f x ihf ihx =>
    simp only [substCTerm, CTerm.recLevel] at he ⊢
    have hf : f.recLevel ≤ M := Nat.le_trans (Nat.le_max_left _ _) he
    have hx : x.recLevel ≤ M := Nat.le_trans (Nat.le_max_right _ _) he
    exact Nat.max_le.mpr ⟨ihf hf, ihx hx⟩

private theorem substCTerm_eval {Γ Δ : List Ty} {τ : Ty}
    (σs : ∀ {α : Ty}, Var Γ α → CTerm Δ α) (ρ₁ : Env Γ) (ρ₂ : Env Δ)
    (hσ : ∀ {α : Ty} (v : Var Γ α), evalCTerm (σs v) ρ₂ = lookup v ρ₁)
    (e : CTerm Γ τ) :
    evalCTerm (substCTerm σs e) ρ₂ = evalCTerm e ρ₁ := by
  induction e with
  | const _ =>
    simp only [substCTerm, evalCTerm]
  | var v =>
    simp only [substCTerm, evalCTerm]
    exact hσ v
  | app f x ihf ihx =>
    simp only [substCTerm, evalCTerm]
    rw [ihf, ihx]

private abbrev natCtx : Nat → List Ty
  | 0 => []
  | k + 1 => .nat :: natCtx k

private def tupleEnv : {k : Nat} → (Fin k → Nat) → Env (natCtx k)
  | 0, _ => ()
  | k + 1, v => (v ⟨0, Nat.zero_lt_succ k⟩, tupleEnv (finTail v))

private def varOfFin : {k : Nat} → Fin k → Var (natCtx k) .nat
  | 0, i => nomatch i
  | _ + 1, ⟨0, _⟩ => .here
  | _ + 1, ⟨j + 1, hj⟩ => .there (varOfFin ⟨j, Nat.lt_of_succ_lt_succ hj⟩)

private theorem lookup_varOfFin {k : Nat} (i : Fin k) (v : Fin k → Nat) :
    lookup (varOfFin i) (tupleEnv v) = v i := by
  induction k with
  | zero => exact nomatch i
  | succ k ih =>
    cases i with
    | mk n hn =>
      cases n with
      | zero => rfl
      | succ j => exact ih ⟨j, Nat.lt_of_succ_lt_succ hn⟩ (finTail v)

private theorem fin_choice {α : Type} :
    ∀ (m : Nat) (P : Fin m → α → Prop),
      (∀ j : Fin m, ∃ a : α, P j a) → ∃ f : Fin m → α, ∀ j : Fin m, P j (f j)
  | 0, _, _ =>
    ⟨(fun j => nomatch j), (fun j => nomatch j)⟩
  | m + 1, P, h => by
    rcases h ⟨0, Nat.zero_lt_succ m⟩ with ⟨a₀, ha₀⟩
    rcases fin_choice m (fun i a => P ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ a)
      (fun i => h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) with ⟨f', hf'⟩
    refine ⟨fun j => match j with
      | ⟨0, _⟩ => a₀
      | ⟨i + 1, hi⟩ => f' ⟨i, Nat.lt_of_succ_lt_succ hi⟩, fun j => ?_⟩
    cases j with
    | mk n hn =>
      cases n with
      | zero => exact ha₀
      | succ i => exact hf' ⟨i, Nat.lt_of_succ_lt_succ hn⟩

private def substFromFin {m k : Nat} (ts : Fin m → CTerm (natCtx k) .nat) :
    {α : Ty} → Var (natCtx m) α → CTerm (natCtx k) α
  | _, v =>
    match m, v with
    | 0, v => nomatch v
    | _ + 1, .here => ts ⟨0, Nat.zero_lt_succ _⟩
    | _ + 1, .there v' => substFromFin (fun i => ts ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) v'

private theorem substFromFin_recLevel {m k : Nat} (ts : Fin m → CTerm (natCtx k) .nat)
    (hts : ∀ j : Fin m, (ts j).recLevel ≤ 0) :
    ∀ {α : Ty} (v : Var (natCtx m) α), (substFromFin ts v).recLevel ≤ 0 := by
  induction m with
  | zero => intro _ v; exact nomatch v
  | succ m ih =>
    intro α v
    cases v with
    | here => exact hts ⟨0, Nat.zero_lt_succ m⟩
    | there v' =>
      exact ih (fun i => ts ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        (fun i => hts ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) v'

private theorem substFromFin_eval {m k : Nat} (ts : Fin m → CTerm (natCtx k) .nat)
    (fs : Fin m → (Fin k → Nat) → Nat)
    (hts : ∀ (j : Fin m) (v : Fin k → Nat), evalCTerm (ts j) (tupleEnv v) = fs j v)
    (w : Fin k → Nat) :
    ∀ {α : Ty} (v : Var (natCtx m) α),
      evalCTerm (substFromFin ts v) (tupleEnv w) = lookup v (tupleEnv (fun j => fs j w)) := by
  induction m with
  | zero => intro _ v; exact nomatch v
  | succ m ih =>
    intro α v
    cases v with
    | here => exact hts ⟨0, Nat.zero_lt_succ m⟩ w
    | there v' =>
      exact ih
        (fun i => ts ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        (fun i => fs ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        (fun i u => hts ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ u)
        v'

private def weaken1 {Γ : List Ty} {σ τ : Ty} (e : CTerm Γ τ) : CTerm (σ :: Γ) τ :=
  substCTerm (fun v => .var (.there v)) e

private theorem weaken1_recLevel {Γ : List Ty} {σ τ : Ty} (e : CTerm Γ τ) (he : e.recLevel ≤ 0) :
    (weaken1 (σ := σ) e).recLevel ≤ 0 := by
  dsimp only [weaken1]
  exact substCTerm_recLevel (fun v => .var (.there v)) 0
    (fun _ => by simp only [CTerm.recLevel]; exact Nat.le_refl 0) e he

private theorem weaken1_eval {Γ : List Ty} {σ τ : Ty} (e : CTerm Γ τ) (a : InterpTy σ) (ρ : Env Γ) :
    evalCTerm (weaken1 e) (a, ρ) = evalCTerm e ρ := by
  dsimp only [weaken1]
  exact substCTerm_eval (fun v => .var (.there v)) ρ (a, ρ)
    (fun _ => by simp only [evalCTerm, lookup]) e

private def swapTop2Var {Γ : List Ty} {σ₁ σ₂ : Ty} :
    {α : Ty} → Var (σ₁ :: σ₂ :: Γ) α → CTerm (σ₂ :: σ₁ :: Γ) α
  | _, .here => .var (.there .here)
  | _, .there .here => .var .here
  | _, .there (.there v) => .var (.there (.there v))

private theorem swapTop2Var_recLevel {Γ : List Ty} {σ₁ σ₂ : Ty} :
    ∀ {α : Ty} (v : Var (σ₁ :: σ₂ :: Γ) α), (swapTop2Var v).recLevel ≤ 0
  | _, .here => by simp only [swapTop2Var, CTerm.recLevel]; exact Nat.le_refl 0
  | _, .there .here => by simp only [swapTop2Var, CTerm.recLevel]; exact Nat.le_refl 0
  | _, .there (.there _) => by simp only [swapTop2Var, CTerm.recLevel]; exact Nat.le_refl 0

private theorem swapTop2Var_eval {Γ : List Ty} {σ₁ σ₂ : Ty} (a : InterpTy σ₁) (b : InterpTy σ₂)
    (ρ : Env Γ) :
    ∀ {α : Ty} (v : Var (σ₁ :: σ₂ :: Γ) α),
      evalCTerm (swapTop2Var v) (b, (a, ρ)) = lookup v (a, (b, ρ))
  | _, .here => by simp only [swapTop2Var, evalCTerm, lookup]
  | _, .there .here => by simp only [swapTop2Var, evalCTerm, lookup]
  | _, .there (.there _) => by simp only [swapTop2Var, evalCTerm, lookup]

private theorem primRec_to_T0 {k : Nat} {g : (Fin k → Nat) → Nat} (hg : PrimRec k g) :
    ∃ e : CTerm (natCtx k) .nat,
      e.recLevel ≤ 0 ∧ ∀ v : Fin k → Nat, evalCTerm e (tupleEnv v) = g v := by
  induction hg with
  | zero =>
    refine ⟨.const .zero, ?_, ?_⟩
    · simp only [CTerm.recLevel, Term.recLevel]; exact Nat.le_refl 0
    · intro _; simp only [evalCTerm, eval]
  | succ =>
    refine ⟨.app (.const .succ) (.var .here), ?_, ?_⟩
    · simp only [CTerm.recLevel, Term.recLevel]; exact Nat.le_refl 0
    · intro _; simp only [evalCTerm, eval, lookup, tupleEnv]
  | proj i =>
    refine ⟨.var (varOfFin i), ?_, ?_⟩
    · simp only [CTerm.recLevel]; exact Nat.le_refl 0
    · intro v; simp only [evalCTerm]; exact lookup_varOfFin i v
  | @comp m k g fs _ _ ihg ihf =>
    rcases ihg with ⟨eg, hgle, hgeval⟩
    rcases fin_choice m
      (fun j (e : CTerm (natCtx k) .nat) =>
        e.recLevel ≤ 0 ∧ ∀ v : Fin k → Nat, evalCTerm e (tupleEnv v) = fs j v)
      ihf with ⟨ts, hts⟩
    refine ⟨substCTerm (substFromFin ts) eg, ?_, ?_⟩
    · exact substCTerm_recLevel _ 0
        (substFromFin_recLevel ts (fun j => (hts j).1)) eg hgle
    · intro v
      rw [substCTerm_eval _ (tupleEnv (fun j => fs j v)) (tupleEnv v)
            (substFromFin_eval ts fs (fun j => (hts j).2) v) eg]
      exact hgeval (fun j => fs j v)
  | @prec k base step _ _ ihb ihs =>
    rcases ihb with ⟨eb, hble, hbeval⟩
    rcases ihs with ⟨es, hsle, hseval⟩
    let es_swap : CTerm (.nat :: .nat :: natCtx k) .nat := substCTerm swapTop2Var es
    have hswap_le : es_swap.recLevel ≤ 0 :=
      substCTerm_recLevel swapTop2Var 0 swapTop2Var_recLevel es hsle
    let step_abs : CTerm (natCtx k) (.arr .nat (.arr .nat .nat)) :=
      abstract (abstract es_swap)
    have hstep_le : step_abs.recLevel ≤ 0 := by
      dsimp only [step_abs]
      rw [abstract_recLevel, abstract_recLevel]
      exact hswap_le
    let e_res : CTerm (.nat :: natCtx k) .nat :=
      .app (.app (.app (.const (.recT .nat)) (weaken1 eb)) (weaken1 step_abs)) (.var .here)
    refine ⟨e_res, ?_, ?_⟩
    · simp only [e_res, CTerm.recLevel, Term.recLevel, Ty.level]
      have h1 := weaken1_recLevel (σ := .nat) eb hble
      have h2 := weaken1_recLevel (σ := .nat) step_abs hstep_le
      exact Nat.max_le.mpr
        ⟨Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_refl 0, h1⟩, h2⟩, Nat.le_refl 0⟩
    · intro v
      simp only [e_res, evalCTerm, eval, lookup, tupleEnv]
      rw [weaken1_eval eb, hbeval (finTail v)]
      have hstep_fn :
          evalCTerm (weaken1 (σ := .nat) step_abs) (v ⟨0, Nat.zero_lt_succ k⟩, tupleEnv (finTail v)) =
          fun n ih => step (finCons n (finCons ih (finTail v))) := by
        funext n ih
        rw [weaken1_eval (σ := .nat) step_abs]
        dsimp only [step_abs]
        rw [abstract_eval, abstract_eval]
        dsimp only [es_swap]
        rw [substCTerm_eval swapTop2Var (n, (ih, tupleEnv (finTail v)))
              (ih, (n, tupleEnv (finTail v)))
              (swapTop2Var_eval n ih (tupleEnv (finTail v))) es]
        exact hseval (finCons n (finCons ih (finTail v)))
      rw [hstep_fn]

private theorem part2_primRec_in_T0 (f : Nat → Nat) (hf : IsPrimRecUnary f) :
    IsSystemTUnaryAt 0 f := by
  rcases primRec_to_T0 hf with ⟨e, hle, heval⟩
  let t : Term (.arr .nat .nat) := close (abstract e)
  refine ⟨t, ?_, ?_⟩
  · dsimp only [t]
    rw [close_recLevel, abstract_recLevel]
    exact hle
  · intro n
    dsimp only [t]
    rw [close_eval, abstract_eval]
    exact heval (fun _ => n)

/-! ## Part 3: Ackermann Definability in $T_1$ -/

private def iterTerm : CTerm [.arr .nat .nat] (.arr .nat .nat) :=
  let f1 : CTerm [.arr .nat .nat] .nat := .app (.var .here) (.const (numeral 1))
  let st : CTerm [.arr .nat .nat] (.arr .nat (.arr .nat .nat)) :=
    abstract (abstract (.app (.var (.there (.there .here))) (.var .here)))
  .app (.app (.const (.recT .nat)) f1) st

private theorem iterTerm_recLevel : iterTerm.recLevel ≤ 0 := by
  simp only [iterTerm, CTerm.recLevel, Term.recLevel, Ty.level]
  rw [abstract_recLevel, abstract_recLevel]
  simp only [CTerm.recLevel, numeral, Term.recLevel]
  decide

private theorem iterTerm_eval (f : Nat → Nat) (n : Nat) :
    evalCTerm iterTerm (f, ()) n = Nat.rec (f 1) (fun _ acc => f acc) n := by
  simp only [iterTerm, evalCTerm, eval, lookup, numeral]
  have hst :
      evalCTerm (abstract (abstract (CTerm.app (CTerm.var (Var.there (Var.there Var.here)))
        (CTerm.var (Γ := [.nat, .nat, .arr .nat .nat]) Var.here)))) (f, ()) =
      fun _ acc => f acc := by
    funext k acc
    rw [abstract_eval, abstract_eval]
    simp only [evalCTerm, lookup]
  rw [hst]

private def ackTerm : Term (.arr .nat (.arr .nat .nat)) :=
  let stepF : Term (.arr .nat (.arr (.arr .nat .nat) (.arr .nat .nat))) :=
    close (abstract (weaken1 (abstract iterTerm)))
  .app (.app (.recT (.arr .nat .nat)) .succ) stepF

private theorem ackTerm_recLevel : ackTerm.recLevel ≤ 1 := by
  dsimp only [ackTerm, Term.recLevel, Ty.level]
  have hstep : (close (abstract (weaken1 (σ := .nat) (abstract iterTerm)))).recLevel ≤ 0 := by
    rw [close_recLevel, abstract_recLevel]
    apply weaken1_recLevel
    rw [abstract_recLevel]
    exact iterTerm_recLevel
  exact Nat.max_le.mpr
    ⟨Nat.max_le.mpr ⟨Nat.le_refl 1, Nat.zero_le 1⟩, Nat.le_trans hstep (Nat.zero_le 1)⟩

private theorem ackTerm_eval (m n : Nat) : eval ackTerm m n = ack m n := by
  induction m generalizing n with
  | zero =>
    rw [ack]
    rfl
  | succ m ih =>
    have hstep_val :
        eval (close (abstract (weaken1 (σ := .nat) (abstract iterTerm)))) =
        fun _ (f : Nat → Nat) => Nat.rec (f 1) (fun _ acc => f acc) := by
      funext k f x
      rw [close_eval, abstract_eval, weaken1_eval, abstract_eval]
      exact iterTerm_eval f x
    have hrec : eval ackTerm (m + 1) n =
        Nat.rec (eval ackTerm m 1) (fun _ acc => eval ackTerm m acc) n := by
      dsimp only [ackTerm, eval]
      rw [hstep_val]
    rw [hrec]
    clear hrec
    induction n with
    | zero =>
      rw [ack]
      exact ih 1
    | succ k ihk =>
      rw [ack]
      change eval ackTerm m (Nat.rec (eval ackTerm m 1) (fun _ acc => eval ackTerm m acc) k) =
             ack m (ack (m + 1) k)
      rw [ihk, ih]

private def diagAckTerm : Term (.arr .nat .nat) :=
  close (abstract (.app (.app (.const ackTerm) (.var .here)) (.var .here)))

private theorem part3_ack_in_T1 :
    (∃ t : Term (.arr .nat (.arr .nat .nat)),
      t.recLevel ≤ 1 ∧ ∀ m n : Nat, eval t m n = ack m n) ∧
    IsSystemTUnaryAt 1 (fun n => ack n n) := by
  refine ⟨⟨ackTerm, ackTerm_recLevel, ackTerm_eval⟩, ⟨diagAckTerm, ?_, ?_⟩⟩
  · dsimp only [diagAckTerm]
    rw [close_recLevel, abstract_recLevel]
    simp only [CTerm.recLevel]
    exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨ackTerm_recLevel, Nat.zero_le 1⟩, Nat.zero_le 1⟩
  · intro n
    dsimp only [diagAckTerm]
    rw [close_eval, abstract_eval]
    simp only [evalCTerm, lookup]
    exact ackTerm_eval n n

/-! ## Part 4: Ackermann Domination & Strict Separation from $\mathrm{PRA}$ / $\mathrm{RCA}_0$ -/

private theorem lt_ack : ∀ m n : Nat, n < ack m n
  | 0, n => by
    rw [ack]
    exact Nat.lt_succ_self n
  | m + 1, 0 => by
    rw [ack]
    exact Nat.lt_of_le_of_lt (Nat.zero_le 1) (lt_ack m 1)
  | m + 1, n + 1 => by
    rw [ack]
    have h1 : n + 1 ≤ ack (m + 1) n := lt_ack (m + 1) n
    exact Nat.lt_of_le_of_lt h1 (lt_ack m (ack (m + 1) n))

private theorem ack_lt_ack_succ_right (m n : Nat) : ack m n < ack m (n + 1) := by
  cases m with
  | zero =>
    rw [ack, ack]
    exact Nat.lt_succ_self (n + 1)
  | succ m =>
    rw [ack]
    exact lt_ack m (ack (m + 1) n)

private theorem ack_mono_right (m : Nat) {n₁ n₂ : Nat} (h : n₁ ≤ n₂) :
    ack m n₁ ≤ ack m n₂ := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (ack_lt_ack_succ_right m _))

private theorem ack_1 (n : Nat) : ack 1 n = n + 2 := by
  induction n with
  | zero =>
    rw [ack, ack]
  | succ k ih =>
    rw [ack, ack, ih]

private theorem ack_2 (n : Nat) : ack 2 n = 2 * n + 3 := by
  induction n with
  | zero =>
    rw [ack, ack_1]
  | succ k ih =>
    rw [ack, ack_1, ih]
    omega

private theorem succ_lt_ack_succ : ∀ m n : Nat, n + 1 < ack (m + 1) n
  | 0, n => by
    rw [ack_1]
    omega
  | m + 1, 0 => by
    rw [ack]
    have h := succ_lt_ack_succ m 1
    omega
  | m + 1, n + 1 => by
    rw [ack]
    have h1 : n + 1 < ack (m + 1 + 1) n := succ_lt_ack_succ (m + 1) n
    have h2 : ack (m + 1 + 1) n + 1 < ack (m + 1) (ack (m + 1 + 1) n) :=
      succ_lt_ack_succ m (ack (m + 1 + 1) n)
    omega

private theorem ack_succ_right_le_succ_left (m n : Nat) : ack m (n + 1) ≤ ack (m + 1) n := by
  induction n with
  | zero =>
    rw [ack]
    exact Nat.le_refl _
  | succ k _ =>
    rw [ack]
    have h : k + 2 ≤ ack (m + 1) k := Nat.succ_le_of_lt (succ_lt_ack_succ m k)
    exact ack_mono_right m h

private theorem ack_le_ack_succ_left (m n : Nat) : ack m n ≤ ack (m + 1) n :=
  Nat.le_trans (Nat.le_of_lt (ack_lt_ack_succ_right m n)) (ack_succ_right_le_succ_left m n)

private theorem ack_mono_left {m₁ m₂ : Nat} (h : m₁ ≤ m₂) (n : Nat) :
    ack m₁ n ≤ ack m₂ n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (ack_le_ack_succ_left _ n)

private theorem ack_comp_le (m₁ m₂ n : Nat) : ack m₁ (ack m₂ n) ≤ ack (Nat.max m₁ m₂ + 2) n := by
  let M := Nat.max m₁ m₂
  have h1 : ack m₁ (ack m₂ n) ≤ ack M (ack (M + 1) n) :=
    Nat.le_trans
      (ack_mono_left (Nat.le_max_left m₁ m₂) (ack m₂ n))
      (ack_mono_right M (ack_mono_left (Nat.le_trans (Nat.le_max_right m₁ m₂) (Nat.le_succ M)) n))
  have h2 : ack M (ack (M + 1) n) = ack (M + 1) (n + 1) := by rw [ack]
  rw [h2] at h1
  exact Nat.le_trans h1 (ack_succ_right_le_succ_left (M + 1) n)

private theorem nat_max_eq_right {a b : Nat} (h : a ≤ b) : Nat.max a b = b :=
  Nat.le_antisymm (Nat.max_le.mpr ⟨h, Nat.le_refl b⟩) (Nat.le_max_right a b)

private theorem mul_ack_le (m c x : Nat) : m * ack c x ≤ ack (Nat.max c 2 + 2 * m) x := by
  induction m with
  | zero =>
    simp only [Nat.zero_mul]
    exact Nat.zero_le _
  | succ k ih =>
    have hmul : (k + 1) * ack c x = k * ack c x + ack c x := Nat.succ_mul k (ack c x)
    rw [hmul]
    have hc_le : ack c x ≤ ack (Nat.max c 2 + 2 * k) x :=
      ack_mono_left (Nat.le_trans (Nat.le_max_left c 2) (Nat.le_add_right _ _)) x
    have hsum : k * ack c x + ack c x ≤ 2 * ack (Nat.max c 2 + 2 * k) x := by omega
    have h2 : 2 * ack (Nat.max c 2 + 2 * k) x ≤ ack 2 (ack (Nat.max c 2 + 2 * k) x) := by
      rw [ack_2]; omega
    have hcomp := ack_comp_le 2 (Nat.max c 2 + 2 * k) x
    have hge2 : 2 ≤ Nat.max c 2 + 2 * k :=
      Nat.le_trans (Nat.le_max_right c 2) (Nat.le_add_right _ _)
    have hmax : Nat.max 2 (Nat.max c 2 + 2 * k) + 2 = Nat.max c 2 + 2 * (k + 1) := by
      rw [nat_max_eq_right hge2]
      omega
    rw [hmax] at hcomp
    exact Nat.le_trans hsum (Nat.le_trans h2 hcomp)

private theorem le_finSum {k : Nat} (i : Fin k) (v : Fin k → Nat) : v i ≤ finSum v := by
  induction k with
  | zero => exact nomatch i
  | succ k ih =>
    cases i with
    | mk n hn =>
      cases n with
      | zero => exact Nat.le_add_right _ _
      | succ j =>
        have h := ih ⟨j, Nat.lt_of_succ_lt_succ hn⟩ (finTail v)
        exact Nat.le_trans h (Nat.le_add_left _ _)

private theorem finSum_le_mul_bound {m : Nat} (w : Fin m → Nat) (B : Nat)
    (hw : ∀ j : Fin m, w j ≤ B) : finSum w ≤ m * B := by
  induction m with
  | zero =>
    rw [Nat.zero_mul]
    exact Nat.le_refl 0
  | succ k ih =>
    have h0 : w ⟨0, Nat.zero_lt_succ k⟩ ≤ B := hw ⟨0, Nat.zero_lt_succ k⟩
    have ht : finSum (finTail w) ≤ k * B :=
      ih (finTail w) (fun j => hw ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
    have hmul : (k + 1) * B = k * B + B := Nat.succ_mul k B
    change w ⟨0, Nat.zero_lt_succ k⟩ + finSum (finTail w) ≤ (k + 1) * B
    omega

private theorem finSum_finCons {k : Nat} (a : Nat) (v : Fin k → Nat) :
    finSum (finCons a v) = a + finSum v := rfl

private theorem fin_exists_max_bound {m k : Nat} {fs : Fin m → (Fin k → Nat) → Nat}
    (h : ∀ j : Fin m, ∃ c : Nat, ∀ v : Fin k → Nat, fs j v < ack c (finSum v)) :
    ∃ c : Nat, ∀ (j : Fin m) (v : Fin k → Nat), fs j v < ack c (finSum v) := by
  induction m with
  | zero => exact ⟨0, fun j => nomatch j⟩
  | succ m ih =>
    rcases h ⟨0, Nat.zero_lt_succ m⟩ with ⟨c₀, hc₀⟩
    rcases ih (fun j => h ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) with ⟨c₁, hc₁⟩
    refine ⟨Nat.max c₀ c₁, fun j v => ?_⟩
    cases j with
    | mk n hn =>
      cases n with
      | zero =>
        exact Nat.lt_of_lt_of_le (hc₀ v) (ack_mono_left (Nat.le_max_left c₀ c₁) (finSum v))
      | succ i =>
        exact Nat.lt_of_lt_of_le (hc₁ ⟨i, Nat.lt_of_succ_lt_succ hn⟩ v)
          (ack_mono_left (Nat.le_max_right c₀ c₁) (finSum v))

private theorem primRec_ack_dom {k : Nat} {g : (Fin k → Nat) → Nat} (hg : PrimRec k g) :
    ∃ c : Nat, ∀ v : Fin k → Nat, g v < ack c (finSum v) := by
  induction hg with
  | zero =>
    refine ⟨0, fun _ => ?_⟩
    rw [ack]
    exact Nat.zero_lt_one
  | succ =>
    refine ⟨1, fun v => ?_⟩
    change v ⟨0, Nat.zero_lt_one⟩ + 1 < ack 1 (v ⟨0, Nat.zero_lt_one⟩ + 0)
    rw [Nat.add_zero, ack_1]
    omega
  | proj i =>
    exact ⟨0, fun v => Nat.lt_of_le_of_lt (le_finSum i v) (lt_ack 0 (finSum v))⟩
  | @comp m k g fs _ _ ihg ihf =>
    rcases ihg with ⟨cg, hcg⟩
    rcases fin_exists_max_bound ihf with ⟨cf, hcf⟩
    let cinner := Nat.max cf 2 + 2 * m
    refine ⟨Nat.max cg cinner + 2, fun v => ?_⟩
    have hsum : finSum (fun j => fs j v) ≤ m * ack cf (finSum v) :=
      finSum_le_mul_bound (fun j => fs j v) (ack cf (finSum v))
        (fun j => Nat.le_of_lt (hcf j v))
    have h1 : g (fun j => fs j v) < ack cg (ack cinner (finSum v)) :=
      Nat.lt_of_lt_of_le (hcg (fun j => fs j v))
        (ack_mono_right cg (Nat.le_trans hsum (mul_ack_le m cf (finSum v))))
    exact Nat.lt_of_lt_of_le h1 (ack_comp_le cg cinner (finSum v))
  | @prec k base step _ _ ihb ihs =>
    rcases ihb with ⟨cb, hcb⟩
    rcases ihs with ⟨cs, hcs⟩
    let c := Nat.max cb cs + 2
    have hcb_le : cb ≤ c + 3 :=
      Nat.le_trans (Nat.le_max_left cb cs)
        (Nat.le_trans (Nat.le_add_right (Nat.max cb cs) 2) (Nat.le_add_right c 3))
    have hcs_le : Nat.max cs 2 + 2 ≤ c + 2 := by
      have hmax_le : Nat.max cs 2 ≤ c :=
        Nat.max_le.mpr
          ⟨Nat.le_trans (Nat.le_max_right cb cs) (Nat.le_add_right (Nat.max cb cs) 2),
           Nat.le_add_left 2 (Nat.max cb cs)⟩
      exact Nat.add_le_add_right hmax_le 2
    refine ⟨c + 3, fun v => ?_⟩
    have hrec : ∀ (n : Nat) (w : Fin k → Nat),
        Nat.rec (base w) (fun j ih => step (finCons j (finCons ih w))) n <
          ack (c + 3) (n + finSum w) := by
      intro n w
      induction n with
      | zero =>
        rw [Nat.zero_add]
        exact Nat.lt_of_lt_of_le (hcb w) (ack_mono_left hcb_le (finSum w))
      | succ m ihm =>
        have hstep := hcs (finCons m (finCons
          (Nat.rec (base w) (fun j ih => step (finCons j (finCons ih w))) m) w))
        rw [finSum_finCons, finSum_finCons] at hstep
        let A := ack (c + 3) (m + finSum w)
        have hmA : m + finSum w < A := lt_ack (c + 3) (m + finSum w)
        have harg : m + (Nat.rec (base w) (fun j ih => step (finCons j (finCons ih w))) m + finSum w) ≤
            ack 2 A := by
          rw [ack_2]
          omega
        have h1 : ack cs (m + (Nat.rec (base w) (fun j ih => step (finCons j (finCons ih w))) m + finSum w)) ≤
            ack cs (ack 2 A) := ack_mono_right cs harg
        have h2 : ack cs (ack 2 A) ≤ ack (Nat.max cs 2 + 2) A := ack_comp_le cs 2 A
        have h3 : ack (Nat.max cs 2 + 2) A ≤ ack (c + 2) A :=
          ack_mono_left hcs_le A
        have heq : ack (c + 2) A = ack (c + 3) (m + 1 + finSum w) := by
          have hidx : m + 1 + finSum w = (m + finSum w) + 1 := by omega
          rw [hidx, ack]
        exact Nat.lt_of_lt_of_le hstep (Nat.le_trans h1 (Nat.le_trans h2 (heq ▸ h3)))
    exact hrec (v ⟨0, Nat.zero_lt_succ k⟩) (finTail v)

private theorem diagAck_not_primRec : ¬ IsPrimRecUnary (fun n => ack n n) := by
  intro hpr
  rcases primRec_ack_dom hpr with ⟨c, hc⟩
  have h := hc (fun _ => c)
  change ack c c < ack c (c + 0) at h
  rw [Nat.add_zero] at h
  exact Nat.lt_irrefl (ack c c) h

/-! ## Part 5: Higher-Type $\Pi^0_2$-Iteration Closure & Non-Self-Enumeration of System $T$ -/

private theorem part5_pi2_iteration
    (base : Term (.arr .nat .nat))
    (step : Term (.arr .nat (.arr (.arr .nat .nat) (.arr .nat .nat)))) :
    ∃ it : Term (.arr .nat (.arr .nat .nat)),
      (∀ n : Nat, eval it 0 n = eval base n) ∧
      (∀ m n : Nat, eval it (m + 1) n = eval step m (eval it m) n) ∧
      (∀ m n : Nat, MultiStep (.app (.app it (numeral m)) (numeral n))
                              (numeral (eval it m n))) := by
  let it : Term (.arr .nat (.arr .nat .nat)) :=
    .app (.app (.recT (.arr .nat .nat)) base) step
  refine ⟨it, fun _ => rfl, fun _ _ => rfl, fun m n => ?_⟩
  have h := tait_norm_nat (.app (.app it (numeral m)) (numeral n))
  have heq : eval (.app (.app it (numeral m)) (numeral n)) = eval it m n := by
    change eval it (eval (numeral m)) (eval (numeral n)) = eval it m n
    rw [eval_numeral, eval_numeral]
  rw [heq] at h
  exact h

private theorem part5_no_universal_systemT :
    ¬ ∃ u : Term (.arr .nat (.arr .nat .nat)),
        ∀ f : Nat → Nat, IsSystemTUnary f → ∃ e : Nat, ∀ n : Nat, eval u e n = f n := by
  rintro ⟨u, hu⟩
  let diag : Term (.arr .nat .nat) :=
    close (abstract (.app (.const .succ) (.app (.app (.const u) (.var .here)) (.var .here))))
  have hdiag : IsSystemTUnary (fun n => eval u n n + 1) := by
    refine ⟨diag, fun n => ?_⟩
    dsimp only [diag]
    rw [close_eval, abstract_eval]
    simp only [evalCTerm, eval, lookup]
  rcases hu (fun n => eval u n n + 1) hdiag with ⟨e, he⟩
  have hcontr : eval u e e = eval u e e + 1 := he e
  exact Nat.ne_of_lt (Nat.lt_succ_self (eval u e e)) hcontr

private theorem main_proof :
    ((∀ {τ : Ty} {t t' : Term τ}, Step t t' → eval t = eval t') ∧
     (∀ t : Term .nat, MultiStep t (numeral (eval t))) ∧
     (∀ (f : Term (.arr .nat .nat)) (n : Nat),
       MultiStep (.app f (numeral n)) (numeral (eval f n)))) ∧
    (∀ f : Nat → Nat, IsPrimRecUnary f → IsSystemTUnaryAt 0 f) ∧
    ((∃ t : Term (.arr .nat (.arr .nat .nat)),
       t.recLevel ≤ 1 ∧ ∀ m n : Nat, eval t m n = ack m n) ∧
     IsSystemTUnaryAt 1 (fun n => ack n n)) ∧
    ((∀ (k : Nat) (g : (Fin k → Nat) → Nat),
       PrimRec k g → ∃ c : Nat, ∀ v : Fin k → Nat, g v < ack c (finSum v)) ∧
     ¬ IsPrimRecUnary (fun n => ack n n) ∧
     (∃ f : Nat → Nat, IsSystemTUnaryAt 1 f ∧ ¬ IsPrimRecUnary f)) ∧
    ((∀ (base : Term (.arr .nat .nat))
        (step : Term (.arr .nat (.arr (.arr .nat .nat) (.arr .nat .nat)))),
       ∃ it : Term (.arr .nat (.arr .nat .nat)),
         (∀ n : Nat, eval it 0 n = eval base n) ∧
         (∀ m n : Nat, eval it (m + 1) n = eval step m (eval it m) n) ∧
         (∀ m n : Nat, MultiStep (.app (.app it (numeral m)) (numeral n))
                                 (numeral (eval it m n)))) ∧
     ¬ ∃ u : Term (.arr .nat (.arr .nat .nat)),
         ∀ f : Nat → Nat, IsSystemTUnary f → ∃ e : Nat, ∀ n : Nat, eval u e n = f n) :=
  ⟨⟨step_sound, tait_norm_nat, tait_norm_unary⟩,
   part2_primRec_in_T0,
   part3_ack_in_T1,
   ⟨fun _ _ hg => primRec_ack_dom hg, diagAck_not_primRec,
    ⟨fun n => ack n n, part3_ack_in_T1.2, diagAck_not_primRec⟩⟩,
   ⟨part5_pi2_iteration, part5_no_universal_systemT⟩⟩

end OMA.P_mo_344446

theorem OMA.solution : type_of% @OMA.S_mo_344446.main :=
  OMA.P_mo_344446.main_proof
