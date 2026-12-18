import OMAStatements.S_mo_346013

/-!
# Proof of MathOverflow 346013: Theorems of ZF through countable transitive models

First-principles proof (zero `sorry`) of all five parts of `OMA.S_mo_346013.main`.
-/

namespace OMA.P_mo_346013

open OMA.S_mo_346013

/-! ## Section 1: Soundness, Deduction Theorem, and Syntactic Reductio for `L_∈` -/

private theorem consEnv_liftRen {α : Type} (ρ : Nat → α) (f : Nat → Nat) (x : α) :
    (fun n => consEnv ρ x (liftRen f n)) = consEnv (fun n => ρ (f n)) x := by
  funext n
  cases n with
  | zero => rfl
  | succ m => rfl

private theorem consEnv_inst0 {α : Type} (ρ : Nat → α) (k : Nat) :
    (fun n => ρ (inst0 k n)) = consEnv ρ (ρ k) := by
  funext n
  cases n with
  | zero => rfl
  | succ m => rfl

private theorem consEnv_shift1 {α : Type} (ρ : Nat → α) (x : α) :
    (fun n => consEnv ρ x (shift1 n)) = ρ := by
  funext n
  rfl

private theorem sat_ren (M : SetStruct) (φ : Formula) :
    ∀ (f : Nat → Nat) (ρ : Nat → M.Dom),
      Sat M ρ (ren f φ) ↔ Sat M (fun n => ρ (f n)) φ := by
  induction φ with
  | mem i j =>
      intro f ρ
      exact Iff.rfl
  | eq i j =>
      intro f ρ
      exact Iff.rfl
  | bot =>
      intro f ρ
      exact Iff.rfl
  | imp φ ψ ihφ ihψ =>
      intro f ρ
      exact ⟨fun h hφ => (ihψ f ρ).mp (h ((ihφ f ρ).mpr hφ)),
             fun h hφ => (ihψ f ρ).mpr (h ((ihφ f ρ).mp hφ))⟩
  | all φ ih =>
      intro f ρ
      constructor
      · intro h x
        have hx := (ih (liftRen f) (consEnv ρ x)).mp (h x)
        rw [consEnv_liftRen] at hx
        exact hx
      · intro h x
        apply (ih (liftRen f) (consEnv ρ x)).mpr
        rw [consEnv_liftRen]
        exact h x

private theorem part1_soundness (Γ : Formula → Prop) (φ : Formula) (h : Provable Γ φ) :
    ∀ (M : SetStruct), Models M Γ → ∀ (ρ : Nat → M.Dom), Sat M ρ φ := by
  induction h with
  | ax hΓ =>
      intro M hM ρ
      exact hM _ hΓ ρ
  | k _ _ =>
      intro M _ ρ h1 _
      exact h1
  | s _ _ _ =>
      intro M _ ρ h1 h2 h3
      exact h1 h3 (h2 h3)
  | dn _ =>
      intro M _ ρ hnn
      exact Classical.byContradiction hnn
  | all_inst φ k =>
      intro M _ ρ hall
      apply (sat_ren M φ (inst0 k) ρ).mpr
      rw [consEnv_inst0]
      exact hall (ρ k)
  | all_dist _ _ =>
      intro M _ ρ h1 h2 x
      exact h1 x (h2 x)
  | all_vac φ =>
      intro M _ ρ hφ x
      apply (sat_ren M φ shift1 (consEnv ρ x)).mpr
      rw [consEnv_shift1]
      exact hφ
  | mp _ _ ih1 ih2 =>
      intro M hM ρ
      exact ih1 M hM ρ (ih2 M hM ρ)
  | gen _ ih =>
      intro M hM ρ x
      exact ih M hM (consEnv ρ x)
  | eq_refl _ =>
      intro _ _ _
      rfl
  | eq_symm _ _ =>
      intro _ _ _ hEq
      exact hEq.symm
  | eq_trans _ _ _ =>
      intro _ _ _ h1 h2
      exact h1.trans h2
  | eq_mem_left _ _ _ =>
      intro _ _ _ hEq hMem
      dsimp only [Sat] at hEq hMem ⊢
      rw [← hEq]
      exact hMem
  | eq_mem_right _ _ _ =>
      intro _ _ _ hEq hMem
      dsimp only [Sat] at hEq hMem ⊢
      rw [← hEq]
      exact hMem

private theorem provable_imp_refl (Γ : Formula → Prop) (φ : Formula) :
    Provable Γ (Formula.imp φ φ) :=
  Provable.mp
    (Provable.mp (Provable.s φ (Formula.imp φ φ) φ) (Provable.k φ (Formula.imp φ φ)))
    (Provable.k φ φ)

private theorem provable_imp_comp {Γ : Formula → Prop} {φ ψ χ : Formula}
    (h1 : Provable Γ (Formula.imp φ ψ)) (h2 : Provable Γ (Formula.imp ψ χ)) :
    Provable Γ (Formula.imp φ χ) :=
  Provable.mp
    (Provable.mp (Provable.s φ ψ χ) (Provable.mp (Provable.k (Formula.imp ψ χ) φ) h2))
    h1

private theorem part1_deduction (Γ : Formula → Prop) (φ ψ : Formula)
    (hclosed : ren shift1 φ = φ) (h : Provable (addAxiom Γ φ) ψ) :
    Provable Γ (Formula.imp φ ψ) := by
  induction h with
  | ax hax =>
      cases hax with
      | inl hΓ => exact Provable.mp (Provable.k _ φ) (Provable.ax hΓ)
      | inr heq =>
          rw [heq]
          exact provable_imp_refl Γ φ
  | k α β => exact Provable.mp (Provable.k _ φ) (Provable.k α β)
  | s α β γ => exact Provable.mp (Provable.k _ φ) (Provable.s α β γ)
  | dn α => exact Provable.mp (Provable.k _ φ) (Provable.dn α)
  | all_inst α k => exact Provable.mp (Provable.k _ φ) (Provable.all_inst α k)
  | all_dist α β => exact Provable.mp (Provable.k _ φ) (Provable.all_dist α β)
  | all_vac α => exact Provable.mp (Provable.k _ φ) (Provable.all_vac α)
  | mp _ _ ih1 ih2 =>
      exact Provable.mp (Provable.mp (Provable.s φ _ _) ih1) ih2
  | gen _ ih =>
      have h1 : Provable Γ (Formula.all (Formula.imp φ _)) := Provable.gen ih
      have h2 : Provable Γ (Formula.imp (Formula.all φ) (Formula.all _)) :=
        Provable.mp (Provable.all_dist φ _) h1
      have h3 : Provable Γ (Formula.imp φ (Formula.all (ren shift1 φ))) := Provable.all_vac φ
      rw [hclosed] at h3
      exact provable_imp_comp h3 h2
  | eq_refl i => exact Provable.mp (Provable.k _ φ) (Provable.eq_refl i)
  | eq_symm i j => exact Provable.mp (Provable.k _ φ) (Provable.eq_symm i j)
  | eq_trans i j k => exact Provable.mp (Provable.k _ φ) (Provable.eq_trans i j k)
  | eq_mem_left i j k => exact Provable.mp (Provable.k _ φ) (Provable.eq_mem_left i j k)
  | eq_mem_right i j k => exact Provable.mp (Provable.k _ φ) (Provable.eq_mem_right i j k)

private theorem part1_reductio (Γ : Formula → Prop) (σ : Formula)
    (hclosed : ren shift1 σ = σ) (hincons : ¬ IsConsistent (addAxiom Γ (neg σ))) :
    Provable Γ σ := by
  have hbot : Provable (addAxiom Γ (neg σ)) Formula.bot :=
    Classical.byContradiction hincons
  have hneg_closed : ren shift1 (neg σ) = neg σ := by
    change Formula.imp (ren shift1 σ) Formula.bot = Formula.imp σ Formula.bot
    rw [hclosed]
  have hnn : Provable Γ (neg (neg σ)) :=
    part1_deduction Γ (neg σ) Formula.bot hneg_closed hbot
  exact Provable.mp (Provable.dn σ) hnn

/-! ## Section 2: `Δ_0`-Absoluteness and Set-Model Satisfaction Absoluteness -/

private theorem consEnv_comp {α β : Type} (f : α → β) (ρ : Nat → α) (x : α) :
    (fun n => f (consEnv ρ x n)) = consEnv (fun n => f (ρ n)) (f x) := by
  funext n
  cases n with
  | zero => rfl
  | succ m => rfl

private theorem part2_delta0_abs {M N : SetStruct} (e : TransitiveEmb M N)
    (φ : Formula) (hd : IsDelta0 φ) :
    ∀ (ρ : Nat → M.Dom), Sat M ρ φ ↔ Sat N (fun n => e.toFun (ρ n)) φ := by
  induction hd with
  | mem i j =>
      intro ρ
      exact e.mem_iff (ρ i) (ρ j)
  | eq i j =>
      intro ρ
      exact ⟨fun h => congrArg e.toFun h, e.inj (ρ i) (ρ j)⟩
  | bot =>
      intro _
      exact Iff.rfl
  | imp _ _ ih1 ih2 =>
      intro ρ
      exact ⟨fun h h1 => (ih2 ρ).mp (h ((ih1 ρ).mpr h1)),
             fun h h1 => (ih2 ρ).mpr (h ((ih1 ρ).mp h1))⟩
  | ball k _ ih =>
      intro ρ
      constructor
      · intro h y hy
        rcases e.downward (ρ k) y hy with ⟨x, rfl⟩
        have hx : M.mem x (ρ k) := (e.mem_iff x (ρ k)).mpr hy
        have hsat := (ih (consEnv ρ x)).mp (h x hx)
        rw [consEnv_comp] at hsat
        exact hsat
      · intro h x hx
        have hx' : N.mem (e.toFun x) (e.toFun (ρ k)) := (e.mem_iff x (ρ k)).mp hx
        have hsat := h (e.toFun x) hx'
        rw [← consEnv_comp] at hsat
        exact (ih (consEnv ρ x)).mpr hsat

private theorem part2_setModelPreserving_abs {M N : SetStruct} (e : SetModelPreserving M N)
    (φ : Formula) :
    ∀ (ρ : Nat → M.Dom), Sat M ρ φ ↔ Sat N (fun n => e.toFun (ρ n)) φ := by
  induction φ with
  | mem i j =>
      intro ρ
      exact e.mem_iff (ρ i) (ρ j)
  | eq i j =>
      intro ρ
      constructor
      · intro h
        exact congrArg e.toFun h
      · intro h
        have h' := congrArg e.invFun h
        rw [e.left_inv, e.left_inv] at h'
        exact h'
  | bot =>
      intro _
      exact Iff.rfl
  | imp φ ψ ihφ ihψ =>
      intro ρ
      exact ⟨fun h h1 => (ihψ ρ).mp (h ((ihφ ρ).mpr h1)),
             fun h h1 => (ihψ ρ).mpr (h ((ihφ ρ).mp h1))⟩
  | all φ ih =>
      intro ρ
      constructor
      · intro h y
        have hsat := (ih (consEnv ρ (e.invFun y))).mp (h (e.invFun y))
        rw [consEnv_comp, e.right_inv] at hsat
        exact hsat
      · intro h x
        have hsat := h (e.toFun x)
        rw [← consEnv_comp] at hsat
        exact (ih (consEnv ρ x)).mpr hsat

/-! ## Section 3: Concrete Levy Collapse `Col(ω, X)` Density and Generic Surjection -/

private def freshKey {X : Type} : List (Nat × X) → Nat
  | [] => 0
  | (k, _) :: tl => Nat.max (k + 1) (freshKey tl)

private theorem freshKey_gt {X : Type} :
    ∀ (l : List (Nat × X)) (n : Nat) (x : X), (n, x) ∈ l → n < freshKey l
  | [], _, _, h => nomatch h
  | (k, y) :: tl, n, x, h => by
      cases h with
      | head _ =>
          dsimp only [freshKey]
          exact Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.le_max_left _ _)
      | tail _ htl =>
          have ih := freshKey_gt tl n x htl
          dsimp only [freshKey]
          exact Nat.lt_of_lt_of_le ih (Nat.le_max_right _ _)

private def findKey {X : Type} (n : Nat) : List (Nat × X) → Option X
  | [] => none
  | (k, x) :: tl => if k == n then some x else findKey n tl

private theorem findKey_some_mem {X : Type} (n : Nat) :
    ∀ (l : List (Nat × X)) (x : X), findKey n l = some x → (n, x) ∈ l
  | [], _, h => nomatch h
  | (k, y) :: tl, x, h => by
      dsimp only [findKey] at h
      cases hkn : (k == n) with
      | true =>
          rw [hkn] at h
          have hk : k = n := beq_iff_eq.mp hkn
          injection h with hyx
          subst hk
          subst hyx
          exact List.Mem.head _
      | false =>
          rw [hkn] at h
          exact List.Mem.tail _ (findKey_some_mem n tl x h)

private theorem findKey_none_not_mem {X : Type} (n : Nat) :
    ∀ (l : List (Nat × X)), findKey n l = none → ∀ (x : X), (n, x) ∉ l
  | [], _, _, h => nomatch h
  | (k, y) :: tl, h, x, hmem => by
      dsimp only [findKey] at h
      cases hkn : (k == n) with
      | true =>
          rw [hkn] at h
          exact nomatch h
      | false =>
          rw [hkn] at h
          cases hmem with
          | head _ =>
              have htrue : (n == n) = true := beq_self_eq_true n
              rw [htrue] at hkn
              exact nomatch hkn
          | tail _ htl =>
              exact findKey_none_not_mem n tl h x htl

private theorem isFunc_cons_fresh {X : Type} (p : ColCond X) (m : Nat) (x : X)
    (hfresh : ∀ y : X, (m, y) ∉ p.val) :
    IsFunc ((m, x) :: p.val) := by
  intro n y1 y2 h1 h2
  cases h1 with
  | head _ =>
      cases h2 with
      | head _ => rfl
      | tail _ h2t => exact False.elim (hfresh y2 h2t)
  | tail _ h1t =>
      cases h2 with
      | head _ => exact False.elim (hfresh y1 h1t)
      | tail _ h2t => exact p.func n y1 y2 h1t h2t

private theorem part3_colRanDense (X : Type) (x : X) :
    IsDense (colPoset X) (colRanDense X x) := by
  intro p
  let m := freshKey p.val
  have hfresh : ∀ y : X, (m, y) ∉ p.val := by
    intro y hmem
    have hlt := freshKey_gt p.val m y hmem
    omega
  let q : ColCond X := ⟨(m, x) :: p.val, isFunc_cons_fresh p m x hfresh⟩
  refine ⟨q, ?_, ⟨m, List.Mem.head _⟩⟩
  intro pair hpair
  exact List.Mem.tail _ hpair

private theorem part3_colDomDense (X : Type) (hne : Nonempty X) (n : Nat) :
    IsDense (colPoset X) (colDomDense X n) := by
  intro p
  cases hfind : findKey n p.val with
  | some x =>
      exact ⟨p, fun _ h => h, ⟨x, findKey_some_mem n p.val x hfind⟩⟩
  | none =>
      rcases hne with ⟨x0⟩
      have hfresh : ∀ y : X, (n, y) ∉ p.val := findKey_none_not_mem n p.val hfind
      let q : ColCond X := ⟨(n, x0) :: p.val, isFunc_cons_fresh p n x0 hfresh⟩
      refine ⟨q, ?_, ⟨x0, List.Mem.head _⟩⟩
      intro pair hpair
      exact List.Mem.tail _ hpair

private theorem part3_generic_surjection (X : Type) (G : (colPoset X).Cond → Prop)
    (hG : IsFilter (colPoset X) G)
    (hran : ∀ x : X, ∃ p : ColCond X, G p ∧ colRanDense X x p) :
    IsCountableRel X (genericRel G) := by
  constructor
  · intro n x y hx hy
    rcases hx with ⟨p1, hp1, hmem1⟩
    rcases hy with ⟨p2, hp2, hmem2⟩
    rcases hG.compat p1 p2 hp1 hp2 with ⟨r, _, hr1, hr2⟩
    exact r.func n x y (hr1 (n, x) hmem1) (hr2 (n, y) hmem2)
  · intro x
    rcases hran x with ⟨p, hp, ⟨n, hmem⟩⟩
    exact ⟨n, ⟨p, hp, hmem⟩⟩

/-! ## Section 4: Concrete Cohen Forcing Semantics & Soundness of Classical FOL -/

private theorem regClose_mono {P : Poset} {A : P.Cond → Prop} {p q : P.Cond}
    (hqp : P.le q p) (h : regClose P A p) : regClose P A q := by
  intro r hrq hnr
  exact h r (P.le_trans r q p hrq hqp) hnr

private theorem regClose_of_mono {P : Poset} {A : P.Cond → Prop}
    (hmono : ∀ {p q : P.Cond}, P.le q p → A p → A q) {p : P.Cond} (hA : A p) :
    regClose P A p := by
  intro q hqp hnr
  exact hnr q (P.le_refl q) (hmono hqp hA)

private theorem regClose_reg {P : Poset} {A : P.Cond → Prop} {p : P.Cond}
    (h : ∀ q : P.Cond, P.le q p → (∀ r : P.Cond, P.le r q → ¬ regClose P A r) → False) :
    regClose P A p := by
  intro q hqp hA
  apply h q hqp
  intro r hrq hreg
  exact hreg r (P.le_refl r) (fun s hsr => hA s (P.le_trans s r q hsr hrq))

private theorem part4_forces_mono {P : Poset} (I : ForcingInterp P) (φ : Formula) :
    ∀ (p q : P.Cond) (ρ : Nat → I.Dom), P.le q p → Forces I p ρ φ → Forces I q ρ φ := by
  induction φ with
  | mem i j =>
      intro p q ρ hqp h
      exact regClose_mono hqp h
  | eq i j =>
      intro p q ρ hqp h
      exact regClose_mono hqp h
  | bot =>
      intro _ _ _ _ h
      exact h
  | imp φ ψ _ _ =>
      intro p q ρ hqp h r hrq hφ
      exact h r (P.le_trans r q p hrq hqp) hφ
  | all φ ih =>
      intro p q ρ hqp h x
      exact ih p q (consEnv ρ x) hqp (h x)

private theorem forces_reg {P : Poset} (I : ForcingInterp P) (φ : Formula) :
    ∀ (p : P.Cond) (ρ : Nat → I.Dom),
      (∀ q : P.Cond, P.le q p → (∀ r : P.Cond, P.le r q → ¬ Forces I r ρ φ) → False) →
      Forces I p ρ φ := by
  induction φ with
  | mem i j =>
      intro p ρ h
      exact regClose_reg h
  | eq i j =>
      intro p ρ h
      exact regClose_reg h
  | bot =>
      intro p ρ h
      exact h p (P.le_refl p) (fun _ _ hbot => hbot)
  | imp φ ψ _ ihψ =>
      intro p ρ h q hqp hφ
      apply ihψ q ρ
      intro q' hq'q hψ
      apply h q' (P.le_trans q' q p hq'q hqp)
      intro r hrq' himp
      have hφr : Forces I r ρ φ :=
        part4_forces_mono I φ q r ρ (P.le_trans r q' q hrq' hq'q) hφ
      exact hψ r hrq' (himp r (P.le_refl r) hφr)
  | all φ ih =>
      intro p ρ h x
      apply ih p (consEnv ρ x)
      intro q hqp hx
      apply h q hqp
      intro r hrq hall
      exact hx r hrq (hall x)

private theorem part4_forces_dn_iff {P : Poset} (I : ForcingInterp P) (φ : Formula)
    (p : P.Cond) (ρ : Nat → I.Dom) :
    Forces I p ρ (neg (neg φ)) ↔ Forces I p ρ φ := by
  constructor
  · intro hnn
    apply forces_reg I φ p ρ
    intro q hqp hnr
    exact hnn q hqp (fun r hrq hφ => hnr r hrq hφ)
  · intro hφ q hqp hneg
    exact hneg q (P.le_refl q) (part4_forces_mono I φ p q ρ hqp hφ)

private theorem forces_ren {P : Poset} (I : ForcingInterp P) (φ : Formula) :
    ∀ (p : P.Cond) (f : Nat → Nat) (ρ : Nat → I.Dom),
      Forces I p ρ (ren f φ) ↔ Forces I p (fun n => ρ (f n)) φ := by
  induction φ with
  | mem i j =>
      intro _ _ _
      exact Iff.rfl
  | eq i j =>
      intro _ _ _
      exact Iff.rfl
  | bot =>
      intro _ _ _
      exact Iff.rfl
  | imp φ ψ ihφ ihψ =>
      intro p f ρ
      constructor
      · intro h q hqp hφ
        exact (ihψ q f ρ).mp (h q hqp ((ihφ q f ρ).mpr hφ))
      · intro h q hqp hφ
        exact (ihψ q f ρ).mpr (h q hqp ((ihφ q f ρ).mp hφ))
  | all φ ih =>
      intro p f ρ
      constructor
      · intro h x
        have hx := (ih p (liftRen f) (consEnv ρ x)).mp (h x)
        rw [consEnv_liftRen] at hx
        exact hx
      · intro h x
        apply (ih p (liftRen f) (consEnv ρ x)).mpr
        rw [consEnv_liftRen]
        exact h x

private theorem regClose_lift1 {P : Poset} {A B : P.Cond → Prop}
    (hAB : ∀ r : P.Cond, A r → B r) {p : P.Cond}
    (hA : regClose P A p) : regClose P B p := by
  intro q hqp hB
  exact hA q hqp (fun r hrq ha => hB r hrq (hAB r ha))

private theorem regClose_lift2 {P : Poset} {A B C : P.Cond → Prop}
    (hAmono : ∀ {p q : P.Cond}, P.le q p → A p → A q)
    (hABC : ∀ r : P.Cond, A r → B r → C r) {p : P.Cond}
    (hA : regClose P A p) (hB : regClose P B p) : regClose P C p := by
  intro q hqp hC
  apply hA q hqp
  intro r hrq ha
  apply hB r (P.le_trans r q p hrq hqp)
  intro s hsr hb
  exact hC s (P.le_trans s r q hsr hrq) (hABC s (hAmono hsr ha) hb)

private theorem part4_forces_sound {P : Poset} (I : ForcingInterp P)
    (Γ : Formula → Prop) (φ : Formula) (h : Provable Γ φ) (hΓ : ForcesTheory I Γ) :
    ∀ (p : P.Cond) (ρ : Nat → I.Dom), Forces I p ρ φ := by
  induction h with
  | ax hax =>
      intro p ρ
      exact hΓ _ hax p ρ
  | k φ _ =>
      intro _ ρ q _ hφ r hrq _
      exact part4_forces_mono I φ q r ρ hrq hφ
  | s _ _ _ =>
      intro _ _ q _ h1 r hrq h2 s hsr h3
      exact h1 s (P.le_trans s r q hsr hrq) h3 s (P.le_refl s) (h2 s hsr h3)
  | dn φ =>
      intro _ ρ q _ hnn
      exact (part4_forces_dn_iff I φ q ρ).mp hnn
  | all_inst φ k =>
      intro _ ρ q _ hall
      apply (forces_ren I φ q (inst0 k) ρ).mpr
      rw [consEnv_inst0]
      exact hall (ρ k)
  | all_dist _ _ =>
      intro _ _ q _ h1 r hrq h2 x
      exact h1 x r hrq (h2 x)
  | all_vac φ =>
      intro _ ρ q _ hφ x
      apply (forces_ren I φ q shift1 (consEnv ρ x)).mpr
      rw [consEnv_shift1]
      exact hφ
  | mp _ _ ih1 ih2 =>
      intro p ρ
      exact ih1 p ρ p (P.le_refl p) (ih2 p ρ)
  | gen _ ih =>
      intro p ρ x
      exact ih p (consEnv ρ x)
  | eq_refl i =>
      intro p ρ
      exact regClose_of_mono (fun hqp h => I.eq_mono hqp h) (I.eq_refl p (ρ i))
  | eq_symm i j =>
      intro _ ρ q _ hEq
      exact regClose_lift1 (fun _ h => I.eq_symm h) hEq
  | eq_trans i j k =>
      intro _ ρ q _ h1 r hrq h2
      exact regClose_lift2
        (fun hsr h => I.eq_mono hsr h)
        (fun _ ha hb => I.eq_trans ha hb)
        (regClose_mono hrq h1) h2
  | eq_mem_left i j k =>
      intro _ ρ q _ h1 r hrq h2
      exact regClose_lift2
        (fun hsr h => I.eq_mono hsr h)
        (fun _ ha hb => I.eq_mem_left ha hb)
        (regClose_mono hrq h1) h2
  | eq_mem_right i j k =>
      intro _ ρ q _ h1 r hrq h2
      exact regClose_lift2
        (fun hsr h => I.eq_mono hsr h)
        (fun _ ha hb => I.eq_mem_right ha hb)
        (regClose_mono hrq h1) h2

/-! ## Section 5: MO-346013 Transfer Theorem & Concrete Non-Vacuous Witnesses -/

private theorem part5_forcing_refutation (ZF : Formula → Prop) (τ : Formula)
    {P : Poset} (I : ForcingInterp P)
    (hτ : Provable ZF τ) (hZF : ForcesTheory I ZF) :
    ¬ (∀ (p : P.Cond) (ρ : Nat → I.Dom), Forces I p ρ (neg τ)) := by
  intro hneg
  let ρ0 : Nat → I.Dom := fun _ => I.base
  have h1 : Forces I P.top ρ0 τ := part4_forces_sound I ZF τ hτ hZF P.top ρ0
  have h2 : Forces I P.top ρ0 (neg τ) := hneg P.top ρ0
  exact h2 P.top (P.le_refl P.top) h1

private theorem part5_mo346013_transfer (ZF : Formula → Prop) (σ τ : Formula)
    (hclosed : ren shift1 σ = σ) (hτ : Provable ZF τ)
    (hreflect : IsConsistent (addAxiom ZF (neg σ)) →
      ∃ (M : SetStruct) (I : ForcingInterp (colPoset M.Dom)),
        ForcesTheory I ZF ∧
        ∀ (p : (colPoset M.Dom).Cond) (ρ : Nat → I.Dom), Forces I p ρ (neg τ)) :
    Provable ZF σ := by
  apply part1_reductio ZF σ hclosed
  intro hcons
  rcases hreflect hcons with ⟨_, I, hZF, hnegτ⟩
  exact part5_forcing_refutation ZF τ I hτ hZF hnegτ

private def witnessEmb : TransitiveEmb bool2Struct fin3Struct where
  toFun := fun b => match b with
    | false => ⟨0, by omega⟩
    | true => ⟨1, by omega⟩
  inj := by
    intro x y h
    cases x <;> cases y
    · rfl
    · exact False.elim (by have := congrArg Fin.val h; exact nomatch this)
    · exact False.elim (by have := congrArg Fin.val h; exact nomatch this)
    · rfl
  mem_iff := by
    intro x y
    cases x <;> cases y <;> simp [bool2Struct, fin3Struct]
  downward := by
    intro a y hy
    cases a with
    | false =>
        simp [fin3Struct] at hy
    | true =>
        simp [fin3Struct] at hy
        refine ⟨false, ?_⟩
        apply Fin.ext
        simp
        omega

private def witnessForcing : ForcingInterp (colPoset Bool) where
  Dom := Bool
  base := false
  atomEq := fun _ x y => x = y
  atomMem := fun _ a b => a = false ∧ b = true
  eq_mono := fun _ h => h
  mem_mono := fun _ h => h
  eq_refl := fun _ _ => rfl
  eq_symm := fun h => h.symm
  eq_trans := fun h1 h2 => h1.trans h2
  eq_mem_left := fun h1 h2 => ⟨h1 ▸ h2.1, h2.2⟩
  eq_mem_right := fun h1 h2 => ⟨h2.1, h1 ▸ h2.2⟩

end OMA.P_mo_346013

theorem OMA.solution : type_of% @OMA.S_mo_346013.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · exact OMA.P_mo_346013.part1_soundness
  · exact OMA.P_mo_346013.part1_deduction
  · exact OMA.P_mo_346013.part1_reductio
  · intro _ _ e φ hd ρ
    exact OMA.P_mo_346013.part2_delta0_abs e φ hd ρ
  · intro _ _ e φ ρ
    exact OMA.P_mo_346013.part2_setModelPreserving_abs e φ ρ
  · exact OMA.P_mo_346013.part3_colRanDense
  · exact OMA.P_mo_346013.part3_colDomDense
  · exact OMA.P_mo_346013.part3_generic_surjection
  · intro _ I φ p q ρ hqp h
    exact OMA.P_mo_346013.part4_forces_mono I φ p q ρ hqp h
  · intro _ I φ p ρ
    exact OMA.P_mo_346013.part4_forces_dn_iff I φ p ρ
  · intro _ _ _ _ h
    exact h
  · intro _ I Γ φ h hΓ p ρ
    exact OMA.P_mo_346013.part4_forces_sound I Γ φ h hΓ p ρ
  · intro ZF τ _ I hτ hZF
    exact OMA.P_mo_346013.part5_forcing_refutation ZF τ I hτ hZF
  · exact OMA.P_mo_346013.part5_mo346013_transfer
  · exact ⟨⟨OMA.P_mo_346013.witnessEmb⟩, ⟨OMA.P_mo_346013.witnessForcing⟩⟩
