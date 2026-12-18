import OMAStatements.S_mo_458604

/-!
# Proof of MathOverflow 458604: Strengthening Determinacy in Constructive Set Theory

We prove both parts of `OMA.S_mo_458604.main` completely from first principles, with zero
`Classical.choice` (and zero axioms at all beyond Lean's constructive core):
1. Constructive game determinacy `AD X C` on any inhabited game space `X` (or empty clock `C`)
   and any well-founded game clock `C` implies the full Law of Excluded Middle `∀ P, P ∨ ¬ P`.
2. In intuitionistic first-order set theory `IZF`, for every playable game specification `G`,
   `IZF + AD(G)` syntactically derives every instance of `LEM` in `IFOL`, collapses classical
   provability `CPrf` to intuitionistic provability `IPrf`, and is inconsistent in `IFOL` if
   and only if `ZF + AD(G)` is inconsistent in `CFOL`.

All auxiliary definitions and lemmas are `private`.
-/

universe u

namespace OMA.P_mo_458604

open OMA.S_mo_458604

/-! ### Part 1: Constructive Game Determinacy Implies LEM -/

private theorem outcome_eq {X : Type u} {C : GameClock.{u}}
    (σ : AliceStrat X C) (τ : BobStrat X C) (β : C.Carrier) :
    outcome σ τ β =
      if C.isAliceTurn β then
        σ β (fun γ => outcome σ τ γ.1)
      else
        τ β (fun γ => outcome σ τ γ.1) :=
  WellFounded.fix_eq C.wf
    (fun β rec =>
      if C.isAliceTurn β then
        σ β (fun γ => rec γ.1 γ.2)
      else
        τ β (fun γ => rec γ.1 γ.2))
    β

private theorem ad_implies_lem (X : Type u) (C : GameClock.{u})
    (hinh : Nonempty X ∨ (C.Carrier → False)) (had : AD X C) (P : Prop) :
    P ∨ ¬ P := by
  have hstrats : Nonempty (AliceStrat X C) ∧ Nonempty (BobStrat X C) := by
    cases hinh with
    | inl hx =>
      cases hx with
      | intro x₀ =>
        exact ⟨⟨fun _ _ => x₀⟩, ⟨fun _ _ => x₀⟩⟩
    | inr hemp =>
      exact ⟨⟨fun β _ => False.elim (hemp β)⟩, ⟨fun β _ => False.elim (hemp β)⟩⟩
  rcases hstrats with ⟨⟨σ₀⟩, ⟨τ₀⟩⟩
  rcases had (fun _ => P) with ⟨σ, hσ⟩ | ⟨τ, hτ⟩
  · exact Or.inl (hσ τ₀)
  · exact Or.inr (hτ σ₀)

private theorem ad_omega_implies_lem (X : Type 0) (hX : Nonempty X) (had : AD X omegaClock)
    (P : Prop) : P ∨ ¬ P :=
  ad_implies_lem X omegaClock (Or.inl hX) had P

/-! ### Part 2: de Bruijn Renaming Algebra (Constructive, Axiom-Free) -/

private theorem liftRen_ext {ρ₁ ρ₂ : Nat → Nat} (h : ∀ n, ρ₁ n = ρ₂ n) :
    ∀ n, liftRen ρ₁ n = liftRen ρ₂ n
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (h n)

private theorem rename_ext {ρ₁ ρ₂ : Nat → Nat} (h : ∀ n, ρ₁ n = ρ₂ n) :
    ∀ φ : Formula, φ.rename ρ₁ = φ.rename ρ₂
  | .bot => rfl
  | .eq i j => by simp only [Formula.rename, h i, h j]
  | .mem i j => by simp only [Formula.rename, h i, h j]
  | .imp φ ψ => by simp only [Formula.rename, rename_ext h φ, rename_ext h ψ]
  | .conj φ ψ => by simp only [Formula.rename, rename_ext h φ, rename_ext h ψ]
  | .disj φ ψ => by simp only [Formula.rename, rename_ext h φ, rename_ext h ψ]
  | .all φ => by simp only [Formula.rename, rename_ext (liftRen_ext h) φ]
  | .ex φ => by simp only [Formula.rename, rename_ext (liftRen_ext h) φ]

private theorem liftRen_comp (ρ₁ ρ₂ : Nat → Nat) :
    ∀ n, liftRen ρ₂ (liftRen ρ₁ n) = liftRen (fun k => ρ₂ (ρ₁ k)) n
  | 0 => rfl
  | _ + 1 => rfl

private theorem rename_comp (ρ₁ ρ₂ : Nat → Nat) :
    ∀ φ : Formula, (φ.rename ρ₁).rename ρ₂ = φ.rename (fun k => ρ₂ (ρ₁ k))
  | .bot => rfl
  | .eq _ _ => rfl
  | .mem _ _ => rfl
  | .imp φ ψ => by simp only [Formula.rename, rename_comp ρ₁ ρ₂ φ, rename_comp ρ₁ ρ₂ ψ]
  | .conj φ ψ => by simp only [Formula.rename, rename_comp ρ₁ ρ₂ φ, rename_comp ρ₁ ρ₂ ψ]
  | .disj φ ψ => by simp only [Formula.rename, rename_comp ρ₁ ρ₂ φ, rename_comp ρ₁ ρ₂ ψ]
  | .all φ => by
    simp only [Formula.rename, rename_comp (liftRen ρ₁) (liftRen ρ₂) φ]
    exact congrArg Formula.all (rename_ext (liftRen_comp ρ₁ ρ₂) φ)
  | .ex φ => by
    simp only [Formula.rename, rename_comp (liftRen ρ₁) (liftRen ρ₂) φ]
    exact congrArg Formula.ex (rename_ext (liftRen_comp ρ₁ ρ₂) φ)

private theorem rename_eq_of_bound :
    ∀ {n : Nat} {φ : Formula}, FreeBound n φ →
      ∀ {ρ₁ ρ₂ : Nat → Nat}, (∀ i, i < n → ρ₁ i = ρ₂ i) → φ.rename ρ₁ = φ.rename ρ₂
  | _, .bot, _, _, _, _ => rfl
  | _, .eq i j, ⟨hi, hj⟩, _, _, h => by simp only [Formula.rename, h i hi, h j hj]
  | _, .mem i j, ⟨hi, hj⟩, _, _, h => by simp only [Formula.rename, h i hi, h j hj]
  | _, .imp φ ψ, ⟨hφ, hψ⟩, _, _, h => by
    simp only [Formula.rename, rename_eq_of_bound hφ h, rename_eq_of_bound hψ h]
  | _, .conj φ ψ, ⟨hφ, hψ⟩, _, _, h => by
    simp only [Formula.rename, rename_eq_of_bound hφ h, rename_eq_of_bound hψ h]
  | _, .disj φ ψ, ⟨hφ, hψ⟩, _, _, h => by
    simp only [Formula.rename, rename_eq_of_bound hφ h, rename_eq_of_bound hψ h]
  | n, .all φ, hφ, _, _, h => by
    apply congrArg Formula.all
    apply rename_eq_of_bound (n := n + 1) hφ
    intro i hi
    cases i with
    | zero => rfl
    | succ k => exact congrArg (· + 1) (h k (Nat.lt_of_succ_lt_succ hi))
  | n, .ex φ, hφ, _, _, h => by
    apply congrArg Formula.ex
    apply rename_eq_of_bound (n := n + 1) hφ
    intro i hi
    cases i with
    | zero => rfl
    | succ k => exact congrArg (· + 1) (h k (Nat.lt_of_succ_lt_succ hi))

private theorem shift1_lem (φ : Formula) :
    shift1 φ.lem = (shift1 φ).lem := rfl

private theorem rename_app1 {P : Formula} (hb : FreeBound 1 P) (ρ : Nat → Nat) (x : Nat) :
    (app1 P x).rename ρ = app1 P (ρ x) := by
  unfold app1
  rw [rename_comp]
  apply rename_eq_of_bound hb
  intro i hi
  cases i with
  | zero => rfl
  | succ k => exact False.elim (Nat.not_lt_zero k (Nat.lt_of_succ_lt_succ hi))

private theorem rename_app3 {R : Formula} (hb : FreeBound 3 R) (ρ : Nat → Nat) (x y z : Nat) :
    (app3 R x y z).rename ρ = app3 R (ρ x) (ρ y) (ρ z) := by
  unfold app3
  rw [rename_comp]
  apply rename_eq_of_bound hb
  intro i hi
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | k + 3 =>
    have hlt : k < 0 := Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi))
    exact False.elim (Nat.not_lt_zero k hlt)

/-! ### Part 3: Structural Properties of `IPrf` and Classical Collapse -/

private theorem mem_map_shift1 {Γ Δ : List Formula} (hsub : ∀ x, x ∈ Γ → x ∈ Δ) :
    ∀ y, y ∈ Γ.map shift1 → y ∈ Δ.map shift1 := by
  intro y hy
  rw [List.mem_map] at hy ⊢
  rcases hy with ⟨x, hx, rfl⟩
  exact ⟨x, hsub x hx, rfl⟩

private theorem iprf_weaken {T : Formula → Prop} {Γ Δ : List Formula} {φ : Formula}
    (hsub : ∀ x, x ∈ Γ → x ∈ Δ) (h : IPrf T Γ φ) : IPrf T Δ φ := by
  induction h generalizing Δ with
  | ax hax => exact .ax hax
  | hyp hmem => exact .hyp (hsub _ hmem)
  | impI _ ih =>
    exact .impI (ih (fun x hx => by
      cases hx with
      | head => exact List.Mem.head _
      | tail _ ht => exact List.Mem.tail _ (hsub x ht)))
  | impE _ _ ih1 ih2 => exact .impE (ih1 hsub) (ih2 hsub)
  | conjI _ _ ih1 ih2 => exact .conjI (ih1 hsub) (ih2 hsub)
  | conjEL _ ih => exact .conjEL (ih hsub)
  | conjER _ ih => exact .conjER (ih hsub)
  | disjIL _ ih => exact .disjIL (ih hsub)
  | disjIR _ ih => exact .disjIR (ih hsub)
  | disjE _ _ _ ih1 ih2 ih3 =>
    exact .disjE (ih1 hsub)
      (ih2 (fun x hx => by
        cases hx with
        | head => exact List.Mem.head _
        | tail _ ht => exact List.Mem.tail _ (hsub x ht)))
      (ih3 (fun x hx => by
        cases hx with
        | head => exact List.Mem.head _
        | tail _ ht => exact List.Mem.tail _ (hsub x ht)))
  | botE _ ih => exact .botE (ih hsub)
  | allI _ ih => exact .allI (ih (mem_map_shift1 hsub))
  | allE s _ ih => exact .allE s (ih hsub)
  | exI s _ ih => exact .exI s (ih hsub)
  | exE _ _ ih1 ih2 =>
    exact .exE (ih1 hsub)
      (ih2 (fun x hx => by
        cases hx with
        | head => exact List.Mem.head _
        | tail _ ht => exact List.Mem.tail _ (mem_map_shift1 hsub x ht)))
  | eqRefl x => exact .eqRefl x
  | eqSubst x y ψ _ _ ih1 ih2 => exact .eqSubst x y ψ (ih1 hsub) (ih2 hsub)

private theorem iprf_mono {T₁ T₂ : Formula → Prop} (hsub : ∀ ψ, T₁ ψ → T₂ ψ)
    {Γ : List Formula} {φ : Formula} (h : IPrf T₁ Γ φ) : IPrf T₂ Γ φ := by
  induction h with
  | ax hax => exact .ax (hsub _ hax)
  | hyp hmem => exact .hyp hmem
  | impI _ ih => exact .impI ih
  | impE _ _ ih1 ih2 => exact .impE ih1 ih2
  | conjI _ _ ih1 ih2 => exact .conjI ih1 ih2
  | conjEL _ ih => exact .conjEL ih
  | conjER _ ih => exact .conjER ih
  | disjIL _ ih => exact .disjIL ih
  | disjIR _ ih => exact .disjIR ih
  | disjE _ _ _ ih1 ih2 ih3 => exact .disjE ih1 ih2 ih3
  | botE _ ih => exact .botE ih
  | allI _ ih => exact .allI ih
  | allE s _ ih => exact .allE s ih
  | exI s _ ih => exact .exI s ih
  | exE _ _ ih1 ih2 => exact .exE ih1 ih2
  | eqRefl x => exact .eqRefl x
  | eqSubst x y ψ _ _ ih1 ih2 => exact .eqSubst x y ψ ih1 ih2

private theorem iprf_to_cprf {T : Formula → Prop} {Γ : List Formula} {φ : Formula}
    (h : IPrf T Γ φ) : CPrf T Γ φ := by
  induction h with
  | ax hax => exact .ax hax
  | hyp hmem => exact .hyp hmem
  | impI _ ih => exact .impI ih
  | impE _ _ ih1 ih2 => exact .impE ih1 ih2
  | conjI _ _ ih1 ih2 => exact .conjI ih1 ih2
  | conjEL _ ih => exact .conjEL ih
  | conjER _ ih => exact .conjER ih
  | disjIL _ ih => exact .disjIL ih
  | disjIR _ ih => exact .disjIR ih
  | disjE _ _ _ ih1 ih2 ih3 => exact .disjE ih1 ih2 ih3
  | botE _ ih => exact .botE ih
  | allI _ ih => exact .allI ih
  | allE s _ ih => exact .allE s ih
  | exI s _ ih => exact .exI s ih
  | exE _ _ ih1 ih2 => exact .exE ih1 ih2
  | eqRefl x => exact .eqRefl x
  | eqSubst x y ψ _ _ ih1 ih2 => exact .eqSubst x y ψ ih1 ih2

private theorem cprf_to_iprf_of_lem {T : Formula → Prop}
    (hlem : ∀ φ : Formula, IPrf T [] φ.lem)
    {Γ : List Formula} {ψ : Formula} (h : CPrf T Γ ψ) : IPrf T Γ ψ := by
  induction h with
  | ax hax => exact .ax hax
  | hyp hmem => exact .hyp hmem
  | impI _ ih => exact .impI ih
  | impE _ _ ih1 ih2 => exact .impE ih1 ih2
  | conjI _ _ ih1 ih2 => exact .conjI ih1 ih2
  | conjEL _ ih => exact .conjEL ih
  | conjER _ ih => exact .conjER ih
  | disjIL _ ih => exact .disjIL ih
  | disjIR _ ih => exact .disjIR ih
  | disjE _ _ _ ih1 ih2 ih3 => exact .disjE ih1 ih2 ih3
  | botE _ ih => exact .botE ih
  | allI _ ih => exact .allI ih
  | allE s _ ih => exact .allE s ih
  | exI s _ ih => exact .exI s ih
  | exE _ _ ih1 ih2 => exact .exE ih1 ih2
  | eqRefl x => exact .eqRefl x
  | eqSubst x y χ _ _ ih1 ih2 => exact .eqSubst x y χ ih1 ih2
  | lemAx χ => exact iprf_weaken (fun _ hmem => False.elim (List.not_mem_nil hmem)) (hlem χ)

/-! ### Part 4: Syntactic Derivation of LEM inside `IZF + AD(G)` -/

/-- Exact syntactic form of `playSetExists G` after `exE`, shifted `pVar` times. -/
private def playSetHyp (G : GameSpec) (pVar : Nat) : Formula :=
  .all (Formula.iff (.mem 0 (pVar + 1)) (app1 G.playMem 0))

private theorem shift1_playSetHyp (G : GameSpec) (pVar : Nat) :
    shift1 (playSetHyp G pVar) = playSetHyp G (pVar + 1) := by
  unfold shift1 playSetHyp Formula.iff
  simp only [Formula.rename, liftRen]
  rw [rename_app1 G.playMem_bound]
  rfl

/-- Exact syntactic form of the separation witness `S = {f ∈ P | φ}`, shifted. -/
private def sepHyp (φ : Formula) (sVar pVar k : Nat) : Formula :=
  .all (Formula.iff (.mem 0 (sVar + 1))
    (.conj (.mem 0 (pVar + 1)) (φ.rename (· + k))))

private theorem shift1_sepHyp (φ : Formula) (sVar pVar k : Nat) (hk : 0 < k) :
    shift1 (sepHyp φ sVar pVar k) = sepHyp φ (sVar + 1) (pVar + 1) (k + 1) := by
  unfold shift1 sepHyp Formula.iff
  simp only [Formula.rename, liftRen]
  rw [rename_comp]
  have hren : φ.rename (fun x => liftRen (· + 1) (x + k)) = φ.rename (· + (k + 1)) := by
    apply rename_ext
    intro x
    cases k with
    | zero => exact False.elim (Nat.lt_irrefl 0 hk)
    | succ m => rfl
  rw [hren]

private theorem subst0_zero_axSep (φ : Formula) :
    subst0 0 (.ex (.all (Formula.iff (.mem 0 1)
      (.conj (.mem 0 2) ((φ.rename (· + 2)).rename (fun | 0 => 0 | n + 1 => n + 3)))))) =
    .ex (sepHyp φ 0 1 3) := by
  unfold subst0 sepHyp Formula.iff
  simp only [Formula.rename, liftRen, rename_comp]

/-- Alice's winning condition for strategy `σ` in game `S`. -/
private def aliceWinsHyp (G : GameSpec) (sVar : Nat) : Formula :=
  .conj (app1 G.aliceStratMem 0)
    (.all (.imp (app1 G.bobStratMem 0)
      (.all (.imp (app1 G.playMem 0)
        (.imp (app3 G.outcomeRel 2 1 0) (.mem 0 (sVar + 3)))))))

/-- Bob's winning condition for strategy `τ` in game `S`. -/
private def bobWinsHyp (G : GameSpec) (sVar : Nat) : Formula :=
  .conj (app1 G.bobStratMem 0)
    (.all (.imp (app1 G.aliceStratMem 0)
      (.all (.imp (app1 G.playMem 0)
        (.imp (app3 G.outcomeRel 1 2 0) (Formula.neg (.mem 0 (sVar + 3))))))))

private theorem subst0_zero_AD (G : GameSpec) :
    subst0 0 (.imp
      (.all (.imp (.mem 0 1) (app1 G.playMem 0)))
      (.disj (.ex (aliceWinsHyp G 0)) (.ex (bobWinsHyp G 0)))) =
    .imp
      (.all (.imp (.mem 0 1) (app1 G.playMem 0)))
      (.disj (.ex (aliceWinsHyp G 0)) (.ex (bobWinsHyp G 0))) := by
  unfold subst0 aliceWinsHyp bobWinsHyp Formula.neg
  simp only [Formula.rename, liftRen,
      rename_app1 G.playMem_bound, rename_app1 G.aliceStratMem_bound,
      rename_app1 G.bobStratMem_bound, rename_app3 G.outcomeRel_bound]

private theorem shift1_five_lem (φ : Formula) :
    shift1 (shift1 (shift1 (shift1 (shift1 φ.lem)))) = (φ.rename (· + 5)).lem := by
  simp only [shift1_lem]
  unfold shift1
  simp only [rename_comp]

/-- Main syntactic derivation: `IZF + AD(G)` proves `φ ∨ ¬ φ` for every formula `φ`. -/
private theorem izf_ad_proves_lem (G : GameSpec)
    (hP : IPrf IZF [] (playSetExists G))
    (hPlay : IPrf IZF [] (playable G))
    (φ : Formula) :
    IPrf (IZF_plus_AD G) [] φ.lem := by
  let T := IZF_plus_AD G
  have hP_T : IPrf T [] (playSetExists G) := iprf_mono (fun _ h => Or.inl h) hP
  have hPlay_T : IPrf T [] (playable G) := iprf_mono (fun _ h => Or.inl h) hPlay
  -- Step 1: Open `∃ P, ∀ f, f ∈ P ↔ playMem(f)`
  apply IPrf.exE hP_T
  -- Context Γ₁ = [playSetHyp G 0]
  -- Step 2: Apply Full Separation to P (var 0) and `φ.rename (· + 2)`
  have hSepAx : IPrf T [playSetHyp G 0] (axSep (φ.rename (· + 2))) :=
    IPrf.ax (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨φ.rename (· + 2), rfl⟩))))))))
  have hSepInst : IPrf T [playSetHyp G 0] (.ex (sepHyp φ 0 1 3)) := by
    exact Eq.mp (congrArg (IPrf T [playSetHyp G 0]) (subst0_zero_axSep φ)) (IPrf.allE 0 hSepAx)
  -- Open `∃ S, sepHyp φ 0 1 3`
  apply IPrf.exE hSepInst
  rw [List.map_cons, List.map_nil, shift1_playSetHyp]
  -- Context Γ₂ = [sepHyp φ 0 1 3, playSetHyp G 1]
  -- Step 3: Prove `S ⊆ X^α`
  have hSub : IPrf T [sepHyp φ 0 1 3, playSetHyp G 1]
      (.all (.imp (.mem 0 1) (app1 G.playMem 0))) := by
    apply IPrf.allI
    rw [List.map_cons, List.map_cons, List.map_nil,
        shift1_sepHyp φ 0 1 3 (by decide), shift1_playSetHyp]
    apply IPrf.impI
    let Γs : List Formula := [.mem 0 1, sepHyp φ 1 2 4, playSetHyp G 2]
    have h0inS : IPrf T Γs (.mem 0 1) := IPrf.hyp (List.Mem.head _)
    have hSep0 : IPrf T Γs (Formula.iff (.mem 0 1) (.conj (.mem 0 2) (φ.rename (· + 3)))) := by
      have h := IPrf.allE 0 (IPrf.hyp (T := T) (Γ := Γs) (List.Mem.tail _ (List.Mem.head _)))
      unfold subst0 Formula.iff at h
      simp only [Formula.rename] at h
      rw [rename_comp] at h
      have hren : φ.rename (fun x => (fun | 0 => 0 | n + 1 => n) (x + 4)) = φ.rename (· + 3) :=
        rename_ext (fun _ => rfl) φ
      rw [hren] at h
      exact h
    have h0inP : IPrf T Γs (.mem 0 2) :=
      IPrf.conjEL (IPrf.impE (IPrf.conjEL hSep0) h0inS)
    have hP0 : IPrf T Γs (Formula.iff (.mem 0 2) (app1 G.playMem 0)) := by
      have h := IPrf.allE 0 (IPrf.hyp (T := T) (Γ := Γs) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
      unfold subst0 Formula.iff at h
      simp only [Formula.rename] at h
      rw [rename_app1 G.playMem_bound] at h
      exact h
    exact IPrf.impE (IPrf.conjEL hP0) h0inP
  -- Step 4: Instantiate `AD_axiom G` at S (var 0) and apply to `hSub`
  have hAD_S : IPrf T [sepHyp φ 0 1 3, playSetHyp G 1]
      (.disj (.ex (aliceWinsHyp G 0)) (.ex (bobWinsHyp G 0))) := by
    have hADax : IPrf T [sepHyp φ 0 1 3, playSetHyp G 1] (AD_axiom G) :=
      IPrf.ax (Or.inr rfl)
    have hAD0 := IPrf.allE 0 hADax
    change IPrf T _ (subst0 0 (.imp
      (.all (.imp (.mem 0 1) (app1 G.playMem 0)))
      (.disj (.ex (aliceWinsHyp G 0)) (.ex (bobWinsHyp G 0))))) at hAD0
    rw [subst0_zero_AD] at hAD0
    exact IPrf.impE hAD0 hSub
  -- Step 5: Split on Alice winning vs Bob winning
  apply IPrf.disjE hAD_S
  · -- Case A: Alice has a winning strategy σ for S
    apply IPrf.exE (IPrf.hyp (List.Mem.head _))
    -- Now σ = 0, S = 1, P = 2
    let ΓA1 := aliceWinsHyp G 0 :: ([.ex (aliceWinsHyp G 0), sepHyp φ 0 1 3, playSetHyp G 1].map shift1)
    have hBobEx : IPrf T ΓA1 (.ex (app1 G.bobStratMem 0)) :=
      IPrf.conjER (IPrf.conjEL (iprf_weaken (fun _ hx => False.elim (List.not_mem_nil hx)) hPlay_T))
    apply IPrf.exE hBobEx
    -- Now τ = 0, σ = 1, S = 2, P = 3
    let ΓA2 := app1 G.bobStratMem 0 :: ΓA1.map shift1
    have hOutAll : IPrf T ΓA2
        (.all (.imp (app1 G.aliceStratMem 0)
          (.all (.imp (app1 G.bobStratMem 0)
            (.ex (.conj (app1 G.playMem 0) (app3 G.outcomeRel 2 1 0))))))) :=
      IPrf.conjER (iprf_weaken (fun _ hx => False.elim (List.not_mem_nil hx)) hPlay_T)
    have hAliceMem : IPrf T ΓA2 (app1 G.aliceStratMem 1) := by
      have hAW : IPrf T ΓA2 (shift1 (aliceWinsHyp G 0)) :=
        IPrf.hyp (List.Mem.tail _ (List.Mem.head _))
      have h1 := IPrf.conjEL hAW
      rw [rename_app1 G.aliceStratMem_bound] at h1
      exact h1
    have hBobMem : IPrf T ΓA2 (app1 G.bobStratMem 0) :=
      IPrf.hyp (List.Mem.head _)
    have hOutEx : IPrf T ΓA2
        (.ex (.conj (app1 G.playMem 0) (app3 G.outcomeRel 2 1 0))) := by
      have h1 := IPrf.allE 1 hOutAll
      unfold subst0 at h1
      simp only [Formula.rename] at h1
      rw [rename_app1 G.aliceStratMem_bound, rename_app1 G.bobStratMem_bound,
          rename_app1 G.playMem_bound, rename_app3 G.outcomeRel_bound] at h1
      have h2 := IPrf.impE h1 hAliceMem
      have h3 := IPrf.allE 0 h2
      unfold subst0 at h3
      simp only [Formula.rename, liftRen] at h3
      rw [rename_app1 G.bobStratMem_bound, rename_app1 G.playMem_bound,
          rename_app3 G.outcomeRel_bound] at h3
      exact IPrf.impE h3 hBobMem
    -- Open `∃ f, playMem(f) ∧ outcomeRel(σ, τ, f)` (now f = 0, τ = 1, σ = 2, S = 3, P = 4)
    apply IPrf.exE hOutEx
    let ΓA3 := (.conj (app1 G.playMem 0) (app3 G.outcomeRel 2 1 0)) :: ΓA2.map shift1
    have hfPlay : IPrf T ΓA3 (app1 G.playMem 0) :=
      IPrf.conjEL (IPrf.hyp (T := T) (Γ := ΓA3) (List.Mem.head _))
    have hfOut : IPrf T ΓA3 (app3 G.outcomeRel 2 1 0) :=
      IPrf.conjER (IPrf.hyp (T := T) (Γ := ΓA3) (List.Mem.head _))
    have hBobMem1 : IPrf T ΓA3 (app1 G.bobStratMem 1) := by
      have h := IPrf.hyp (T := T) (Γ := ΓA3) (List.Mem.tail _ (List.Mem.head _))
      unfold shift1 at h
      rw [rename_app1 G.bobStratMem_bound] at h
      exact h
    have hAWbody : IPrf T ΓA3
        (.all (.imp (app1 G.bobStratMem 0)
          (.all (.imp (app1 G.playMem 0)
            (.imp (app3 G.outcomeRel 4 1 0) (.mem 0 5)))))) := by
      have h := IPrf.conjER (IPrf.hyp (T := T) (Γ := ΓA3) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
      change IPrf T ΓA3 (shift1 (shift1 (.all (.imp (app1 G.bobStratMem 0)
        (.all (.imp (app1 G.playMem 0)
          (.imp (app3 G.outcomeRel 2 1 0) (.mem 0 3)))))))) at h
      unfold shift1 at h
      simp only [Formula.rename, liftRen,
          rename_app1 G.bobStratMem_bound, rename_app1 G.playMem_bound,
          rename_app3 G.outcomeRel_bound] at h
      exact h
    have h0inS : IPrf T ΓA3 (.mem 0 3) := by
      have h1 := IPrf.allE 1 hAWbody
      unfold subst0 at h1
      simp only [Formula.rename, liftRen,
          rename_app1 G.bobStratMem_bound, rename_app1 G.playMem_bound,
          rename_app3 G.outcomeRel_bound] at h1
      have h2 := IPrf.impE h1 hBobMem1
      have h3 := IPrf.allE 0 h2
      unfold subst0 at h3
      simp only [Formula.rename,
          rename_app1 G.playMem_bound, rename_app3 G.outcomeRel_bound] at h3
      exact IPrf.impE (IPrf.impE h3 hfPlay) hfOut
    have hSep0 : IPrf T ΓA3
        (Formula.iff (.mem 0 3) (.conj (.mem 0 4) (φ.rename (· + 5)))) := by
      have h := IPrf.hyp (T := T) (Γ := ΓA3) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
      rw [shift1_sepHyp φ 0 1 3 (by decide),
          shift1_sepHyp φ 1 2 4 (by decide),
          shift1_sepHyp φ 2 3 5 (by decide)] at h
      have h1 := IPrf.allE 0 h
      unfold subst0 Formula.iff at h1
      simp only [Formula.rename, rename_comp] at h1
      exact h1
    have hPhi : IPrf T ΓA3 (φ.rename (· + 5)) :=
      IPrf.conjER (IPrf.impE (IPrf.conjEL hSep0) h0inS)
    rw [shift1_five_lem]
    exact IPrf.disjIL hPhi
  · -- Case B: Bob has a winning strategy τ for S
    apply IPrf.exE (IPrf.hyp (List.Mem.head _))
    -- Now τ = 0, S = 1, P = 2
    let ΓB1 := bobWinsHyp G 0 :: ([.ex (bobWinsHyp G 0), sepHyp φ 0 1 3, playSetHyp G 1].map shift1)
    have hAliceEx : IPrf T ΓB1 (.ex (app1 G.aliceStratMem 0)) :=
      IPrf.conjEL (IPrf.conjEL (iprf_weaken (fun _ hx => False.elim (List.not_mem_nil hx)) hPlay_T))
    apply IPrf.exE hAliceEx
    -- Now σ = 0, τ = 1, S = 2, P = 3
    let ΓB2 := app1 G.aliceStratMem 0 :: ΓB1.map shift1
    have hOutAll : IPrf T ΓB2
        (.all (.imp (app1 G.aliceStratMem 0)
          (.all (.imp (app1 G.bobStratMem 0)
            (.ex (.conj (app1 G.playMem 0) (app3 G.outcomeRel 2 1 0))))))) :=
      IPrf.conjER (iprf_weaken (fun _ hx => False.elim (List.not_mem_nil hx)) hPlay_T)
    have hBobMem : IPrf T ΓB2 (app1 G.bobStratMem 1) := by
      have hBW : IPrf T ΓB2 (shift1 (bobWinsHyp G 0)) :=
        IPrf.hyp (List.Mem.tail _ (List.Mem.head _))
      have h1 := IPrf.conjEL hBW
      rw [rename_app1 G.bobStratMem_bound] at h1
      exact h1
    have hAliceMem : IPrf T ΓB2 (app1 G.aliceStratMem 0) :=
      IPrf.hyp (List.Mem.head _)
    have hOutEx : IPrf T ΓB2
        (.ex (.conj (app1 G.playMem 0) (app3 G.outcomeRel 1 2 0))) := by
      have h1 := IPrf.allE 0 hOutAll
      unfold subst0 at h1
      simp only [Formula.rename] at h1
      rw [rename_app1 G.aliceStratMem_bound, rename_app1 G.bobStratMem_bound,
          rename_app1 G.playMem_bound, rename_app3 G.outcomeRel_bound] at h1
      have h2 := IPrf.impE h1 hAliceMem
      have h3 := IPrf.allE 1 h2
      unfold subst0 at h3
      simp only [Formula.rename, liftRen] at h3
      rw [rename_app1 G.bobStratMem_bound, rename_app1 G.playMem_bound,
          rename_app3 G.outcomeRel_bound] at h3
      exact IPrf.impE h3 hBobMem
    -- Open `∃ f, playMem(f) ∧ outcomeRel(σ, τ, f)` (now f = 0, σ = 1, τ = 2, S = 3, P = 4)
    apply IPrf.exE hOutEx
    let ΓB3 := (.conj (app1 G.playMem 0) (app3 G.outcomeRel 1 2 0)) :: ΓB2.map shift1
    have hfPlay : IPrf T ΓB3 (app1 G.playMem 0) :=
      IPrf.conjEL (IPrf.hyp (T := T) (Γ := ΓB3) (List.Mem.head _))
    have hfOut : IPrf T ΓB3 (app3 G.outcomeRel 1 2 0) :=
      IPrf.conjER (IPrf.hyp (T := T) (Γ := ΓB3) (List.Mem.head _))
    have hAliceMem1 : IPrf T ΓB3 (app1 G.aliceStratMem 1) := by
      have h := IPrf.hyp (T := T) (Γ := ΓB3) (List.Mem.tail _ (List.Mem.head _))
      unfold shift1 at h
      rw [rename_app1 G.aliceStratMem_bound] at h
      exact h
    have hBWbody : IPrf T ΓB3
        (.all (.imp (app1 G.aliceStratMem 0)
          (.all (.imp (app1 G.playMem 0)
            (.imp (app3 G.outcomeRel 1 4 0) (Formula.neg (.mem 0 5))))))) := by
      have h := IPrf.conjER (IPrf.hyp (T := T) (Γ := ΓB3) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
      change IPrf T ΓB3 (shift1 (shift1 (.all (.imp (app1 G.aliceStratMem 0)
        (.all (.imp (app1 G.playMem 0)
          (.imp (app3 G.outcomeRel 1 2 0) (Formula.neg (.mem 0 3))))))))) at h
      unfold shift1 Formula.neg at h
      simp only [Formula.rename, liftRen,
          rename_app1 G.aliceStratMem_bound, rename_app1 G.playMem_bound,
          rename_app3 G.outcomeRel_bound] at h
      exact h
    have h0notinS : IPrf T ΓB3 (Formula.neg (.mem 0 3)) := by
      have h1 := IPrf.allE 1 hBWbody
      unfold subst0 Formula.neg at h1
      simp only [Formula.rename, liftRen,
          rename_app1 G.aliceStratMem_bound, rename_app1 G.playMem_bound,
          rename_app3 G.outcomeRel_bound] at h1
      have h2 := IPrf.impE h1 hAliceMem1
      have h3 := IPrf.allE 0 h2
      unfold subst0 at h3
      simp only [Formula.rename,
          rename_app1 G.playMem_bound, rename_app3 G.outcomeRel_bound] at h3
      exact IPrf.impE (IPrf.impE h3 hfPlay) hfOut
    have hSep0 : IPrf T ΓB3
        (Formula.iff (.mem 0 3) (.conj (.mem 0 4) (φ.rename (· + 5)))) := by
      have h := IPrf.hyp (T := T) (Γ := ΓB3) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
      rw [shift1_sepHyp φ 0 1 3 (by decide),
          shift1_sepHyp φ 1 2 4 (by decide),
          shift1_sepHyp φ 2 3 5 (by decide)] at h
      have h1 := IPrf.allE 0 h
      unfold subst0 Formula.iff at h1
      simp only [Formula.rename, rename_comp] at h1
      exact h1
    have hP0 : IPrf T ΓB3 (Formula.iff (.mem 0 4) (app1 G.playMem 0)) := by
      have h := IPrf.hyp (T := T) (Γ := ΓB3) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))
      rw [shift1_playSetHyp, shift1_playSetHyp, shift1_playSetHyp] at h
      have h1 := IPrf.allE 0 h
      unfold subst0 Formula.iff at h1
      simp only [Formula.rename, rename_app1 G.playMem_bound] at h1
      exact h1
    have h0inP : IPrf T ΓB3 (.mem 0 4) :=
      IPrf.impE (IPrf.conjER hP0) hfPlay
    have hNotPhi : IPrf T ΓB3 (φ.rename (· + 5)).neg := by
      apply IPrf.impI
      let ΓB4 := (φ.rename (· + 5)) :: ΓB3
      have hPhiAssum : IPrf T ΓB4 (φ.rename (· + 5)) := IPrf.hyp (List.Mem.head _)
      have h0inP' : IPrf T ΓB4 (.mem 0 4) := iprf_weaken (fun _ hx => List.Mem.tail _ hx) h0inP
      have hSep0' : IPrf T ΓB4 (Formula.iff (.mem 0 3) (.conj (.mem 0 4) (φ.rename (· + 5)))) :=
        iprf_weaken (fun _ hx => List.Mem.tail _ hx) hSep0
      have h0notinS' : IPrf T ΓB4 (Formula.neg (.mem 0 3)) :=
        iprf_weaken (fun _ hx => List.Mem.tail _ hx) h0notinS
      have h0inS' : IPrf T ΓB4 (.mem 0 3) :=
        IPrf.impE (IPrf.conjER hSep0') (IPrf.conjI h0inP' hPhiAssum)
      exact IPrf.impE h0notinS' h0inS'
    rw [shift1_five_lem]
    exact IPrf.disjIR hNotPhi

end OMA.P_mo_458604

theorem OMA.solution : type_of% @OMA.S_mo_458604.main := by
  refine ⟨fun X C σ τ β => OMA.P_mo_458604.outcome_eq σ τ β,
    fun X C hinh had P => OMA.P_mo_458604.ad_implies_lem X C hinh had P,
    fun X hX had P => OMA.P_mo_458604.ad_omega_implies_lem X hX had P,
    fun G hP hPlay => ?_⟩
  have hlem : ∀ φ : OMA.S_mo_458604.Formula,
      OMA.S_mo_458604.IPrf (OMA.S_mo_458604.IZF_plus_AD G) [] φ.lem :=
    OMA.P_mo_458604.izf_ad_proves_lem G hP hPlay
  refine ⟨hlem, fun ψ => ⟨OMA.P_mo_458604.cprf_to_iprf_of_lem hlem, OMA.P_mo_458604.iprf_to_cprf⟩,
    ⟨OMA.P_mo_458604.cprf_to_iprf_of_lem hlem, OMA.P_mo_458604.iprf_to_cprf⟩⟩
