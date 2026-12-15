import OMAStatements.S_mo_337943

/-!
# Proof of MathOverflow 337943: Absolute Formulas of Arbitrarily High Levy Complexity

Purely constructive proof (zero axioms, zero `Classical.choice`, zero `sorry`) of:
1. Levy absoluteness for `Δ_0`, `Σ_1`, `Π_1`, and `Δ_1^T` formulas along transitive
   `∈`-submodels `e : TransSubmodel M N`.
2. Construction of a `Δ_{n+1}^T` formula `φ := σ ∧ (diag₀ U ∧ ¬ diag₁ U)` that is neither
   `Σ_n^T` nor `Π_n^T` (by diagonalization against a universal `Σ_n` formula `U` in `M₀`),
   yet is absolute between all transitive `∈`-models `M ⊆ N` of `T` in `TransClass`.
-/

namespace OMA.S_mo_337943

private def liftRen (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => ρ n + 1

private def substVar (ρ : Nat → Nat) : SetForm → SetForm
  | SetForm.eq i j => SetForm.eq (ρ i) (ρ j)
  | SetForm.mem i j => SetForm.mem (ρ i) (ρ j)
  | SetForm.bot => SetForm.bot
  | SetForm.top => SetForm.top
  | SetForm.neg φ => SetForm.neg (substVar ρ φ)
  | SetForm.and φ ψ => SetForm.and (substVar ρ φ) (substVar ρ ψ)
  | SetForm.bEx k φ => SetForm.bEx (ρ k) (substVar (liftRen ρ) φ)
  | SetForm.bAll k φ => SetForm.bAll (ρ k) (substVar (liftRen ρ) φ)
  | SetForm.ex φ => SetForm.ex (substVar (liftRen ρ) φ)
  | SetForm.all φ => SetForm.all (substVar (liftRen ρ) φ)

private theorem sat_env_ext {M : SetModel} :
    ∀ {φ : SetForm} {env₁ env₂ : Nat → M.Dom},
      (∀ i, env₁ i = env₂ i) → (Sat M φ env₁ ↔ Sat M φ env₂)
  | SetForm.eq i j, _, _, h =>
      ⟨fun heq => (h i).symm.trans (heq.trans (h j)),
       fun heq => (h i).trans (heq.trans (h j).symm)⟩
  | SetForm.mem i j, _, _, h =>
      ⟨fun hmem => show M.mem _ _ from h i ▸ h j ▸ hmem,
       fun hmem => show M.mem _ _ from (h i).symm ▸ (h j).symm ▸ hmem⟩
  | SetForm.bot, _, _, _ => Iff.rfl
  | SetForm.top, _, _, _ => Iff.rfl
  | SetForm.neg φ, _, _, h =>
      not_congr (sat_env_ext (φ := φ) h)
  | SetForm.and φ ψ, _, _, h =>
      and_congr (sat_env_ext (φ := φ) h) (sat_env_ext (φ := ψ) h)
  | SetForm.bEx k φ, _, _, h => by
      refine Iff.intro ?_ ?_
      · rintro ⟨x, hx, hsat⟩
        refine ⟨x, h k ▸ hx, (sat_env_ext (φ := φ) ?_).mp hsat⟩
        intro i; cases i with
        | zero => rfl
        | succ n => exact h n
      · rintro ⟨x, hx, hsat⟩
        refine ⟨x, (h k).symm ▸ hx, (sat_env_ext (φ := φ) ?_).mpr hsat⟩
        intro i; cases i with
        | zero => rfl
        | succ n => exact h n
  | SetForm.bAll k φ, _, _, h => by
      refine Iff.intro ?_ ?_
      · intro hall x hx
        exact (sat_env_ext (φ := φ) (by intro i; cases i with | zero => rfl | succ n => exact h n)).mp
          (hall x ((h k).symm ▸ hx))
      · intro hall x hx
        exact (sat_env_ext (φ := φ) (by intro i; cases i with | zero => rfl | succ n => exact h n)).mpr
          (hall x (h k ▸ hx))
  | SetForm.ex φ, _, _, h => by
      refine Iff.intro ?_ ?_
      · rintro ⟨x, hsat⟩
        exact ⟨x, (sat_env_ext (φ := φ) (by intro i; cases i with | zero => rfl | succ n => exact h n)).mp hsat⟩
      · rintro ⟨x, hsat⟩
        exact ⟨x, (sat_env_ext (φ := φ) (by intro i; cases i with | zero => rfl | succ n => exact h n)).mpr hsat⟩
  | SetForm.all φ, _, _, h => by
      refine Iff.intro ?_ ?_
      · intro hall x
        exact (sat_env_ext (φ := φ) (by intro i; cases i with | zero => rfl | succ n => exact h n)).mp (hall x)
      · intro hall x
        exact (sat_env_ext (φ := φ) (by intro i; cases i with | zero => rfl | succ n => exact h n)).mpr (hall x)

private theorem sat_substVar {M : SetModel} :
    ∀ {φ : SetForm} {ρ : Nat → Nat} {env : Nat → M.Dom},
      Sat M (substVar ρ φ) env ↔ Sat M φ (fun i => env (ρ i))
  | SetForm.eq _ _, _, _ => Iff.rfl
  | SetForm.mem _ _, _, _ => Iff.rfl
  | SetForm.bot, _, _ => Iff.rfl
  | SetForm.top, _, _ => Iff.rfl
  | SetForm.neg φ, ρ, env =>
      not_congr (sat_substVar (φ := φ) (ρ := ρ) (env := env))
  | SetForm.and φ ψ, ρ, env =>
      and_congr (sat_substVar (φ := φ) (ρ := ρ) (env := env))
        (sat_substVar (φ := ψ) (ρ := ρ) (env := env))
  | SetForm.bEx k φ, ρ, env => by
      refine Iff.intro ?_ ?_
      · rintro ⟨x, hx, hsat⟩
        refine ⟨x, hx, ?_⟩
        have h1 := (sat_substVar (φ := φ) (ρ := liftRen ρ) (env := consEnv x env)).mp hsat
        exact (sat_env_ext (φ := φ) (by intro i; cases i <;> rfl)).mp h1
      · rintro ⟨x, hx, hsat⟩
        refine ⟨x, hx, ?_⟩
        have h1 : Sat M φ (fun i => consEnv x env (liftRen ρ i)) :=
          (sat_env_ext (φ := φ) (by intro i; cases i <;> rfl)).mp hsat
        exact (sat_substVar (φ := φ) (ρ := liftRen ρ) (env := consEnv x env)).mpr h1
  | SetForm.bAll k φ, ρ, env => by
      refine Iff.intro ?_ ?_
      · intro hall x hx
        have h1 := (sat_substVar (φ := φ) (ρ := liftRen ρ) (env := consEnv x env)).mp (hall x hx)
        exact (sat_env_ext (φ := φ) (by intro i; cases i <;> rfl)).mp h1
      · intro hall x hx
        have h1 : Sat M φ (fun i => consEnv x env (liftRen ρ i)) :=
          (sat_env_ext (φ := φ) (by intro i; cases i <;> rfl)).mp (hall x hx)
        exact (sat_substVar (φ := φ) (ρ := liftRen ρ) (env := consEnv x env)).mpr h1
  | SetForm.ex φ, ρ, env => by
      refine Iff.intro ?_ ?_
      · rintro ⟨x, hsat⟩
        have h1 := (sat_substVar (φ := φ) (ρ := liftRen ρ) (env := consEnv x env)).mp hsat
        exact ⟨x, (sat_env_ext (φ := φ) (by intro i; cases i <;> rfl)).mp h1⟩
      · rintro ⟨x, hsat⟩
        have h1 : Sat M φ (fun i => consEnv x env (liftRen ρ i)) :=
          (sat_env_ext (φ := φ) (by intro i; cases i <;> rfl)).mp hsat
        exact ⟨x, (sat_substVar (φ := φ) (ρ := liftRen ρ) (env := consEnv x env)).mpr h1⟩
  | SetForm.all φ, ρ, env => by
      refine Iff.intro ?_ ?_
      · intro hall x
        have h1 := (sat_substVar (φ := φ) (ρ := liftRen ρ) (env := consEnv x env)).mp (hall x)
        exact (sat_env_ext (φ := φ) (by intro i; cases i <;> rfl)).mp h1
      · intro hall x
        have h1 : Sat M φ (fun i => consEnv x env (liftRen ρ i)) :=
          (sat_env_ext (φ := φ) (by intro i; cases i <;> rfl)).mp (hall x)
        exact (sat_substVar (φ := φ) (ρ := liftRen ρ) (env := consEnv x env)).mpr h1

private theorem isLevy_substVar {b : Bool} {k : Nat} {φ : SetForm}
    (h : IsLevy b k φ) : ∀ ρ : Nat → Nat, IsLevy b k (substVar ρ φ) := by
  induction h with
  | eq b n i j => intro ρ; exact IsLevy.eq b n (ρ i) (ρ j)
  | mem b n i j => intro ρ; exact IsLevy.mem b n (ρ i) (ρ j)
  | bot b n => intro _; exact IsLevy.bot b n
  | top b n => intro _; exact IsLevy.top b n
  | neg_flip _ ih => intro ρ; exact IsLevy.neg_flip (ih ρ)
  | and _ _ ih₁ ih₂ => intro ρ; exact IsLevy.and (ih₁ ρ) (ih₂ ρ)
  | bEx k _ ih => intro ρ; exact IsLevy.bEx (ρ k) (ih (liftRen ρ))
  | bAll k _ ih => intro ρ; exact IsLevy.bAll (ρ k) (ih (liftRen ρ))
  | lift _ ih => intro ρ; exact IsLevy.lift (ih ρ)
  | ex _ ih => intro ρ; exact IsLevy.ex (ih (liftRen ρ))
  | all _ ih => intro ρ; exact IsLevy.all (ih (liftRen ρ))

private theorem isLevy_mono {b : Bool} {k m : Nat} {φ : SetForm}
    (hkm : k ≤ m) (h : IsLevy b k φ) : IsLevy b m φ := by
  induction hkm with
  | refl => exact h
  | step _ ih => exact IsLevy.lift ih

private theorem levy_abs_aux {M N : SetModel} (e : TransSubmodel M N)
    {b : Bool} {n : Nat} {φ : SetForm} (h : IsLevy b n φ) :
    (n = 0 → Absolute e φ) ∧
    (n = 1 → if b then UpwardAbsolute e φ else DownwardAbsolute e φ) := by
  induction h with
  | eq b n i j =>
      have habs : Absolute e (SetForm.eq i j) := fun env =>
        ⟨fun h => congrArg e.embed h, fun h => e.injective h⟩
      refine ⟨fun _ => habs, fun _ => ?_⟩
      cases b
      · exact fun env h => (habs env).mpr h
      · exact fun env h => (habs env).mp h
  | mem b n i j =>
      have habs : Absolute e (SetForm.mem i j) := fun env => e.mem_iff
      refine ⟨fun _ => habs, fun _ => ?_⟩
      cases b
      · exact fun env h => (habs env).mpr h
      · exact fun env h => (habs env).mp h
  | bot b n =>
      have habs : Absolute e SetForm.bot := fun _ => Iff.rfl
      refine ⟨fun _ => habs, fun _ => ?_⟩
      cases b
      · exact fun env h => (habs env).mpr h
      · exact fun env h => (habs env).mp h
  | top b n =>
      have habs : Absolute e SetForm.top := fun _ => Iff.rfl
      refine ⟨fun _ => habs, fun _ => ?_⟩
      cases b
      · exact fun env h => (habs env).mpr h
      · exact fun env h => (habs env).mp h
  | @neg_flip b n φ _ ih =>
      refine ⟨fun hn env => not_congr (ih.1 hn env), fun hn => ?_⟩
      have h1 := ih.2 hn
      cases b
      · exact fun env hN hM => hN (h1 env hM)
      · exact fun env hM hN => hM (h1 env hN)
  | @and b n φ ψ _ _ ih₁ ih₂ =>
      refine ⟨fun hn env => and_congr (ih₁.1 hn env) (ih₂.1 hn env), fun hn => ?_⟩
      have h1 := ih₁.2 hn
      have h2 := ih₂.2 hn
      cases b
      · exact fun env hN => ⟨h1 env hN.1, h2 env hN.2⟩
      · exact fun env hM => ⟨h1 env hM.1, h2 env hM.2⟩
  | @bEx b n k φ _ ih =>
      refine ⟨fun hn env => ?_, fun hn => ?_⟩
      · have habs := ih.1 hn
        refine Iff.intro ?_ ?_
        · rintro ⟨x, hx, hsat⟩
          refine ⟨e.embed x, e.mem_iff.mp hx, ?_⟩
          have h1 := (habs (consEnv x env)).mp hsat
          exact (sat_env_ext (φ := φ) (by intro i; cases i <;> rfl)).mpr h1
        · rintro ⟨y, hy, hsat⟩
          rcases e.transitive hy with ⟨x, rfl⟩
          refine ⟨x, e.mem_iff.mpr hy, ?_⟩
          have h1 : Sat N φ (fun i => e.embed (consEnv x env i)) :=
            (sat_env_ext (φ := φ) (by intro i; cases i <;> rfl)).mp hsat
          exact (habs (consEnv x env)).mpr h1
      · have h1 := ih.2 hn
        cases b
        · intro env hN
          rcases hN with ⟨y, hy, hsat⟩
          rcases e.transitive hy with ⟨x, rfl⟩
          refine ⟨x, e.mem_iff.mpr hy, h1 (consEnv x env) ?_⟩
          exact (sat_env_ext (φ := φ) (by intro i; cases i <;> rfl)).mp hsat
        · intro env hM
          rcases hM with ⟨x, hx, hsat⟩
          refine ⟨e.embed x, e.mem_iff.mp hx, ?_⟩
          exact (sat_env_ext (φ := φ) (by intro i; cases i <;> rfl)).mpr (h1 (consEnv x env) hsat)
  | @bAll b n k φ _ ih =>
      refine ⟨fun hn env => ?_, fun hn => ?_⟩
      · have habs := ih.1 hn
        refine Iff.intro ?_ ?_
        · intro hM y hy
          rcases e.transitive hy with ⟨x, rfl⟩
          have h1 := (habs (consEnv x env)).mp (hM x (e.mem_iff.mpr hy))
          exact (sat_env_ext (φ := φ) (by intro i; cases i <;> rfl)).mpr h1
        · intro hN x hx
          have h1 : Sat N φ (fun i => e.embed (consEnv x env i)) :=
            (sat_env_ext (φ := φ) (by intro i; cases i <;> rfl)).mp (hN (e.embed x) (e.mem_iff.mp hx))
          exact (habs (consEnv x env)).mpr h1
      · have h1 := ih.2 hn
        cases b
        · intro env hN x hx
          have h2 : Sat N φ (fun i => e.embed (consEnv x env i)) :=
            (sat_env_ext (φ := φ) (by intro i; cases i <;> rfl)).mp (hN (e.embed x) (e.mem_iff.mp hx))
          exact h1 (consEnv x env) h2
        · intro env hM y hy
          rcases e.transitive hy with ⟨x, rfl⟩
          exact (sat_env_ext (φ := φ) (by intro i; cases i <;> rfl)).mpr
            (h1 (consEnv x env) (hM x (e.mem_iff.mpr hy)))
  | @lift b b' n φ _ ih =>
      refine ⟨(fun hn => nomatch hn), fun hn => ?_⟩
      have h0 : n = 0 := Nat.succ.inj hn
      have habs := ih.1 h0
      cases b
      · exact fun env h => (habs env).mpr h
      · exact fun env h => (habs env).mp h
  | @ex n φ _ ih =>
      refine ⟨(fun hn => nomatch hn), fun hn env hM => ?_⟩
      have hup : UpwardAbsolute e φ := ih.2 hn
      rcases hM with ⟨x, hsat⟩
      refine ⟨e.embed x, ?_⟩
      exact (sat_env_ext (φ := φ) (by intro i; cases i <;> rfl)).mpr (hup (consEnv x env) hsat)
  | @all n φ _ ih =>
      refine ⟨(fun hn => nomatch hn), fun hn env hN x => ?_⟩
      have hdn : DownwardAbsolute e φ := ih.2 hn
      exact hdn (consEnv x env)
        ((sat_env_ext (φ := φ) (by intro i; cases i <;> rfl)).mp (hN (e.embed x)))

private def renSwap : Nat → Nat
  | 0 => 1
  | _ + 1 => 0

private theorem not_iff_self_false {P : Prop} (h : P ↔ ¬ P) : False :=
  let hnp : ¬ P := fun hp => (h.mp hp) hp
  hnp (h.mpr hnp)

end OMA.S_mo_337943

open OMA.S_mo_337943 in
theorem OMA.solution : type_of% @OMA.S_mo_337943.main := by
  refine ⟨?_, ?_⟩
  · intro M N e
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro b φ hφ
      exact (levy_abs_aux e hφ).1 rfl
    · intro φ hφ
      exact (levy_abs_aux e hφ).2 rfl
    · intro φ hφ
      exact (levy_abs_aux e hφ).2 rfl
    · intro T φ hM hN hΔ env
      rcases hΔ with ⟨⟨ψ, hψ, hEqψ⟩, ⟨χ, hχ, hEqχ⟩⟩
      refine Iff.intro ?_ ?_
      · intro hsat
        have hψM := (hEqψ M hM env).mp hsat
        have hψN := (levy_abs_aux e hψ).2 rfl env hψM
        exact (hEqψ N hN (fun i => e.embed (env i))).mpr hψN
      · intro hsat
        have hχN := (hEqχ N hN (fun i => e.embed (env i))).mp hsat
        have hχM := (levy_abs_aux e hχ).2 rfl env hχN
        exact (hEqχ M hM env).mpr hχM
  · intro T TransClass n σ M₀ U hσΔ hσFalse hM₀ hσM₀ hU
    rcases hU with ⟨hULevy, hUUniv⟩
    let diag0 : SetForm := substVar (fun _ => 0) U
    let diag1 : SetForm := substVar (fun _ => 1) U
    let θ : SetForm := SetForm.and diag0 (SetForm.neg diag1)
    let φ : SetForm := SetForm.and σ θ
    have hDiag0 : IsLevy true n diag0 := isLevy_substVar hULevy (fun _ => 0)
    have hDiag1 : IsLevy false n (SetForm.neg diag1) :=
      IsLevy.neg_flip (isLevy_substVar hULevy (fun _ => 1))
    have hθS : IsLevy true (n + 1) θ :=
      IsLevy.and (IsLevy.lift hDiag0) (IsLevy.lift hDiag1)
    have hθP : IsLevy false (n + 1) θ :=
      IsLevy.and (IsLevy.lift hDiag0) (IsLevy.lift hDiag1)
    refine ⟨φ, ?_, ?_, ?_, ?_⟩
    · rcases hσΔ with ⟨⟨σS, hσS, hEqS⟩, ⟨σP, hσP, hEqP⟩⟩
      have h1le : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
      refine ⟨⟨SetForm.and σS θ, IsLevy.and (isLevy_mono h1le hσS) hθS, ?_⟩,
              ⟨SetForm.and σP θ, IsLevy.and (isLevy_mono h1le hσP) hθP, ?_⟩⟩
      · intro M hM env
        exact and_congr (hEqS M hM env) Iff.rfl
      · intro M hM env
        exact and_congr (hEqP M hM env) Iff.rfl
    · rintro ⟨ψ, hψ, hEq⟩
      rcases M₀.nonempty with ⟨p₀⟩
      rcases hUUniv SetForm.top (IsLevy.top true n) p₀ with ⟨a₀, ha₀⟩
      have ha₀True : Sat M₀ U (env2 a₀ a₀) := (ha₀ a₀).mpr trivial
      let ψ' : SetForm := substVar renSwap ψ
      rcases hUUniv ψ' (isLevy_substVar hψ renSwap) a₀ with ⟨e, he⟩
      have hdiag : Sat M₀ U (env2 e e) ↔ ¬ Sat M₀ U (env2 e e) := by
        have h1 : Sat M₀ U (env2 e e) ↔ Sat M₀ ψ (env2 a₀ e) := by
          refine (he e).trans ?_
          refine (sat_substVar (M := M₀) (φ := ψ) (ρ := renSwap) (env := env2 e a₀)).trans ?_
          exact sat_env_ext (M := M₀) (φ := ψ) (by intro i; cases i <;> rfl)
        have h2 : Sat M₀ ψ (env2 a₀ e) ↔ Sat M₀ φ (env2 a₀ e) :=
          (hEq M₀ hM₀ (env2 a₀ e)).symm
        have h3 : Sat M₀ φ (env2 a₀ e) ↔ ¬ Sat M₀ U (env2 e e) := by
          refine Iff.intro ?_ ?_
          · intro hφsat hUee
            have hneg := hφsat.2.2
            apply hneg
            refine (sat_substVar (M := M₀) (φ := U) (ρ := fun _ => 1) (env := env2 a₀ e)).mpr ?_
            exact (sat_env_ext (M := M₀) (φ := U) (by intro i; cases i <;> rfl)).mpr hUee
          · intro hnotUee
            refine ⟨hσM₀ (env2 a₀ e), ?_, ?_⟩
            · refine (sat_substVar (M := M₀) (φ := U) (ρ := fun _ => 0) (env := env2 a₀ e)).mpr ?_
              exact (sat_env_ext (M := M₀) (φ := U) (by intro i; cases i <;> rfl)).mpr ha₀True
            · intro hsat1
              apply hnotUee
              have hsat1' := (sat_substVar (M := M₀) (φ := U) (ρ := fun _ => 1) (env := env2 a₀ e)).mp hsat1
              exact (sat_env_ext (M := M₀) (φ := U) (by intro i; cases i <;> rfl)).mp hsat1'
        exact (h1.trans h2).trans h3
      exact not_iff_self_false hdiag
    · rintro ⟨χ, hχ, hEq⟩
      rcases M₀.nonempty with ⟨p₀⟩
      rcases hUUniv SetForm.bot (IsLevy.bot true n) p₀ with ⟨b₀, hb₀⟩
      have hb₀False : ¬ Sat M₀ U (env2 b₀ b₀) := (hb₀ b₀).mp
      rcases hUUniv (SetForm.neg χ) (IsLevy.neg_flip hχ) b₀ with ⟨e, he⟩
      have hdiag : Sat M₀ U (env2 e e) ↔ ¬ Sat M₀ U (env2 e e) := by
        have h1 : Sat M₀ U (env2 e e) ↔ ¬ Sat M₀ φ (env2 e b₀) :=
          (he e).trans (not_congr (hEq M₀ hM₀ (env2 e b₀)).symm)
        have h2 : Sat M₀ φ (env2 e b₀) ↔ Sat M₀ U (env2 e e) := by
          refine Iff.intro ?_ ?_
          · intro hφsat
            have hsat0 := (sat_substVar (M := M₀) (φ := U) (ρ := fun _ => 0) (env := env2 e b₀)).mp hφsat.2.1
            exact (sat_env_ext (M := M₀) (φ := U) (by intro i; cases i <;> rfl)).mp hsat0
          · intro hUee
            refine ⟨hσM₀ (env2 e b₀), ?_, ?_⟩
            · refine (sat_substVar (M := M₀) (φ := U) (ρ := fun _ => 0) (env := env2 e b₀)).mpr ?_
              exact (sat_env_ext (M := M₀) (φ := U) (by intro i; cases i <;> rfl)).mpr hUee
            · intro hsat1
              apply hb₀False
              have hsat1' := (sat_substVar (M := M₀) (φ := U) (ρ := fun _ => 1) (env := env2 e b₀)).mp hsat1
              exact (sat_env_ext (M := M₀) (φ := U) (by intro i; cases i <;> rfl)).mp hsat1'
        exact h1.trans (not_congr h2)
      exact not_iff_self_false hdiag
    · intro M N e hTM hTN hM hN env
      refine Iff.intro ?_ ?_
      · intro hsat
        exact False.elim (hσFalse M hTM hM env hsat.1)
      · intro hsat
        exact False.elim (hσFalse N hTN hN (fun i => e.embed (env i)) hsat.1)
