import OMAStatements.S_mo_52626
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Order

open OMA.S_mo_52626

namespace OMA.P_mo_52626

/-! ### Part 1: Renaming, derived connectives, and the general relativization theorem -/

private theorem sat_fAnd (M : Type) (R1 R2 : M → M → Prop) {n : ℕ}
    (φ ψ : TwoRelFormula n) (env : Fin n → M) :
    TwoRelSat M R1 R2 (fAnd φ ψ) env ↔
      TwoRelSat M R1 R2 φ env ∧ TwoRelSat M R1 R2 ψ env := by
  show ¬(TwoRelSat M R1 R2 φ env → ¬TwoRelSat M R1 R2 ψ env) ↔
      TwoRelSat M R1 R2 φ env ∧ TwoRelSat M R1 R2 ψ env
  tauto

private theorem sat_fEx (M : Type) (R1 R2 : M → M → Prop) {n : ℕ}
    (φ : TwoRelFormula (n + 1)) (env : Fin n → M) :
    TwoRelSat M R1 R2 (fEx φ) env ↔
      ∃ a : M, TwoRelSat M R1 R2 φ (consEnv a env) := by
  show ¬(∀ a : M, ¬TwoRelSat M R1 R2 φ (consEnv a env)) ↔
      ∃ a : M, TwoRelSat M R1 R2 φ (consEnv a env)
  constructor
  · intro h
    by_contra hne
    apply h
    intro a ha
    exact hne ⟨a, ha⟩
  · rintro ⟨a, ha⟩ hall
    exact hall a ha

private theorem sat_fNeq (M : Type) (R1 R2 : M → M → Prop) {n : ℕ}
    (i j : Fin n) (env : Fin n → M) :
    TwoRelSat M R1 R2 (fNeq i j) env ↔ env i ≠ env j := Iff.rfl

private theorem sat_lt1 (M : Type) (R1 R2 : M → M → Prop) {n : ℕ}
    (i j : Fin n) (env : Fin n → M) :
    TwoRelSat M R1 R2 (lt1 i j) env ↔ R1 (env i) (env j) ∧ env i ≠ env j :=
  sat_fAnd M R1 R2 (.rel1 i j) (fNeq i j) env

private theorem sat_lt2 (M : Type) (R1 R2 : M → M → Prop) {n : ℕ}
    (i j : Fin n) (env : Fin n → M) :
    TwoRelSat M R1 R2 (lt2 i j) env ↔ R2 (env i) (env j) ∧ env i ≠ env j :=
  sat_fAnd M R1 R2 (.rel2 i j) (fNeq i j) env

private theorem sat_bAnd (M : Type) (R : M → M → Prop) {n : ℕ}
    (φ ψ : BinFormula n) (env : Fin n → M) :
    BinSat M R (bAnd φ ψ) env ↔ BinSat M R φ env ∧ BinSat M R ψ env := by
  show ¬(BinSat M R φ env → ¬BinSat M R ψ env) ↔ BinSat M R φ env ∧ BinSat M R ψ env
  tauto

private theorem sat_bEx (M : Type) (R : M → M → Prop) {n : ℕ}
    (φ : BinFormula (n + 1)) (env : Fin n → M) :
    BinSat M R (bEx φ) env ↔ ∃ a : M, BinSat M R φ (consEnv a env) := by
  show ¬(∀ a : M, ¬BinSat M R φ (consEnv a env)) ↔ ∃ a : M, BinSat M R φ (consEnv a env)
  constructor
  · intro h
    by_contra hne
    apply h
    intro a ha
    exact hne ⟨a, ha⟩
  · rintro ⟨a, ha⟩ hall
    exact hall a ha

private theorem consEnv_comp_liftMap {M : Type} {m n : ℕ} (a : M)
    (env : Fin n → M) (f : Fin m → Fin n) :
    consEnv a env ∘ liftMap f = consEnv a (env ∘ f) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro j
    rfl

private theorem sat_rename2 (M : Type) (R1 R2 : M → M → Prop) :
    ∀ {m n : ℕ} (f : Fin m → Fin n) (φ : TwoRelFormula m) (env : Fin n → M),
      TwoRelSat M R1 R2 (rename2 f φ) env ↔ TwoRelSat M R1 R2 φ (env ∘ f) := by
  intro m n f φ
  induction φ generalizing n with
  | eq i j => intro env; rfl
  | rel1 i j => intro env; rfl
  | rel2 i j => intro env; rfl
  | not φ ih =>
    intro env
    exact not_congr (ih f env)
  | imp φ ψ ihφ ihψ =>
    intro env
    exact imp_congr (ihφ f env) (ihψ f env)
  | all φ ih =>
    intro env
    constructor
    · intro h a
      have ha := (ih (liftMap f) (consEnv a env)).mp (h a)
      rwa [consEnv_comp_liftMap] at ha
    · intro h a
      apply (ih (liftMap f) (consEnv a env)).mpr
      rw [consEnv_comp_liftMap]
      exact h a

private theorem consEnv_comp {V M : Type} {n : ℕ} (ι : V → M) (v : V) (env : Fin n → V) :
    consEnv (ι v) (ι ∘ env) = ι ∘ consEnv v env := by
  funext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro j
    rfl

private theorem sat_relativize (M : Type) (R1 R2 : M → M → Prop)
    (δ : TwoRelFormula 1) (ρ : TwoRelFormula 2)
    (V : Type) (R : V → V → Prop) (ι : V → M)
    (hinj : Function.Injective ι)
    (hδ : ∀ m : M, TwoRelSat M R1 R2 δ (fun _ => m) ↔ ∃ v : V, ι v = m)
    (hρ : ∀ u v : V, TwoRelSat M R1 R2 ρ (Fin.cases (ι u) (fun _ => ι v)) ↔ R u v) :
    ∀ {n : ℕ} (φ : BinFormula n) (env : Fin n → V),
      TwoRelSat M R1 R2 (relativize δ ρ φ) (ι ∘ env) ↔ BinSat V R φ env := by
  intro n φ
  induction φ with
  | eq i j =>
    intro env
    exact hinj.eq_iff
  | rel i j =>
    intro env
    change TwoRelSat M R1 R2 (rename2 (Fin.cases i (fun _ => j)) ρ) (ι ∘ env) ↔ R (env i) (env j)
    rw [sat_rename2]
    have hcomp : (ι ∘ env) ∘ (Fin.cases i (fun _ => j) : Fin 2 → Fin _) =
        (Fin.cases (ι (env i)) (fun _ => ι (env j)) : Fin 2 → M) := by
      funext k
      refine Fin.cases ?_ ?_ k
      · rfl
      · intro _
        rfl
    rw [hcomp]
    exact hρ (env i) (env j)
  | not φ ih =>
    intro env
    exact not_congr (ih env)
  | imp φ ψ ihφ ihψ =>
    intro env
    exact imp_congr (ihφ env) (ihψ env)
  | all φ ih =>
    intro env
    change (∀ m : M, TwoRelSat M R1 R2 (rename2 (fun _ => 0) δ) (consEnv m (ι ∘ env)) →
        TwoRelSat M R1 R2 (relativize δ ρ φ) (consEnv m (ι ∘ env))) ↔
      ∀ v : V, BinSat V R φ (consEnv v env)
    constructor
    · intro h v
      have hδv : TwoRelSat M R1 R2 (rename2 (fun _ => 0) δ) (consEnv (ι v) (ι ∘ env)) := by
        rw [sat_rename2]
        exact (hδ (ι v)).mpr ⟨v, rfl⟩
      have hsat := h (ι v) hδv
      rw [consEnv_comp] at hsat
      exact (ih (consEnv v env)).mp hsat
    · intro h m hm
      rw [sat_rename2] at hm
      rcases (hδ m).mp hm with ⟨v, rfl⟩
      rw [consEnv_comp]
      exact (ih (consEnv v env)).mpr (h v)

private theorem translate_fwd_valid (δ : TwoRelFormula 1) (ρ : TwoRelFormula 2)
    (φ : BinFormula 0) (hφ : ValidBin φ)
    (M : Type) (R1 R2 : M → M → Prop) :
    TwoRelSat M R1 R2 (translateSentence δ ρ φ) Fin.elim0 := by
  intro hex
  rw [sat_fEx] at hex
  rcases hex with ⟨m0, hm0⟩
  let V := {m : M // TwoRelSat M R1 R2 δ (fun _ => m)}
  let R : V → V → Prop := fun u v => TwoRelSat M R1 R2 ρ (Fin.cases u.1 (fun _ => v.1))
  have hneV : Nonempty V := ⟨⟨m0, by
    have hfun : consEnv m0 Fin.elim0 = fun _ : Fin 1 => m0 := by
      funext k
      refine Fin.cases ?_ (fun j => Fin.elim0 j) k
      rfl
    rwa [hfun] at hm0⟩⟩
  have hsatV : BinSat V R φ Fin.elim0 := hφ V R hneV
  have hrel := sat_relativize M R1 R2 δ ρ V R Subtype.val Subtype.val_injective
    (fun m => ⟨fun h => ⟨⟨m, h⟩, rfl⟩, fun ⟨⟨_, h⟩, heq⟩ => heq ▸ h⟩)
    (fun _ _ => Iff.rfl) φ Fin.elim0
  have helim : (Subtype.val ∘ (Fin.elim0 : Fin 0 → V)) = (Fin.elim0 : Fin 0 → M) := by
    funext k; exact Fin.elim0 k
  rw [helim] at hrel
  exact hrel.mpr hsatV

private theorem translate_fwd_finValid (δ : TwoRelFormula 1) (ρ : TwoRelFormula 2)
    (φ : BinFormula 0) (hφ : FinValidBin φ)
    (M : Type) (R1 R2 : M → M → Prop) (hfinM : Nonempty (Fintype M)) :
    TwoRelSat M R1 R2 (translateSentence δ ρ φ) Fin.elim0 := by
  intro hex
  rw [sat_fEx] at hex
  rcases hex with ⟨m0, hm0⟩
  rcases hfinM with ⟨instFM⟩
  classical
  let V := {m : M // TwoRelSat M R1 R2 δ (fun _ => m)}
  let R : V → V → Prop := fun u v => TwoRelSat M R1 R2 ρ (Fin.cases u.1 (fun _ => v.1))
  have hneV : Nonempty V := ⟨⟨m0, by
    have hfun : consEnv m0 Fin.elim0 = fun _ : Fin 1 => m0 := by
      funext k
      refine Fin.cases ?_ (fun j => Fin.elim0 j) k
      rfl
    rwa [hfun] at hm0⟩⟩
  have hfinV : Nonempty (Fintype V) := ⟨Subtype.fintype _⟩
  have hsatV : BinSat V R φ Fin.elim0 := hφ V R hneV hfinV
  have hrel := sat_relativize M R1 R2 δ ρ V R Subtype.val Subtype.val_injective
    (fun m => ⟨fun h => ⟨⟨m, h⟩, rfl⟩, fun ⟨⟨_, h⟩, heq⟩ => heq ▸ h⟩)
    (fun _ _ => Iff.rfl) φ Fin.elim0
  have helim : (Subtype.val ∘ (Fin.elim0 : Fin 0 → V)) = (Fin.elim0 : Fin 0 → M) := by
    funext k; exact Fin.elim0 k
  rw [helim] at hrel
  exact hrel.mpr hsatV

/-! ### Part 2: Model construction `Model2ER` for the reduction into `T^{2ER}` -/

private inductive Model2ER (V : Type) (R : V → V → Prop) : Type
  | vtx (v : V)
  | vout (v : V)
  | vin (v : V)
  | esrc (u v : V) (h : R u v)
  | emid (u v : V) (h : R u v)
  | etgt (u v : V) (h : R u v)

private def e1Key {V : Type} {R : V → V → Prop} :
    Model2ER V R → (V ⊕ V) ⊕ {p : V × V // R p.1 p.2}
  | .vtx v => .inl (.inl v)
  | .vout v => .inl (.inl v)
  | .esrc u _ _ => .inl (.inl u)
  | .vin v => .inl (.inr v)
  | .emid u v h => .inr ⟨(u, v), h⟩
  | .etgt u v h => .inr ⟨(u, v), h⟩

private def e2Key {V : Type} {R : V → V → Prop} :
    Model2ER V R → (V ⊕ V) ⊕ {p : V × V // R p.1 p.2}
  | .vtx v => .inl (.inl v)
  | .vin v => .inl (.inl v)
  | .etgt _ v _ => .inl (.inl v)
  | .vout v => .inl (.inr v)
  | .esrc u v h => .inr ⟨(u, v), h⟩
  | .emid u v h => .inr ⟨(u, v), h⟩

private def E1Rel {V : Type} {R : V → V → Prop} (x y : Model2ER V R) : Prop :=
  e1Key x = e1Key y

private def E2Rel {V : Type} {R : V → V → Prop} (x y : Model2ER V R) : Prop :=
  e2Key x = e2Key y

private theorem isModel2ER_model2ER {V : Type} {R : V → V → Prop} (hne : Nonempty V) :
    IsModel2ER (Model2ER V R) E1Rel E2Rel := by
  rcases hne with ⟨v0⟩
  exact ⟨⟨.vtx v0⟩, ⟨fun _ => rfl, Eq.symm, Eq.trans⟩, ⟨fun _ => rfl, Eq.symm, Eq.trans⟩⟩

private theorem fintype_model2ER {V : Type} {R : V → V → Prop} (hfin : Nonempty (Fintype V)) :
    Nonempty (Fintype (Model2ER V R)) := by
  rcases hfin with ⟨instV⟩
  classical
  let E := {p : V × V // R p.1 p.2}
  let e : Model2ER V R ≃ (V ⊕ V ⊕ V) ⊕ (E ⊕ E ⊕ E) :=
    { toFun := fun x =>
        match x with
        | .vtx v => .inl (.inl v)
        | .vout v => .inl (.inr (.inl v))
        | .vin v => .inl (.inr (.inr v))
        | .esrc u v h => .inr (.inl ⟨(u, v), h⟩)
        | .emid u v h => .inr (.inr (.inl ⟨(u, v), h⟩))
        | .etgt u v h => .inr (.inr (.inr ⟨(u, v), h⟩))
      invFun := fun y =>
        match y with
        | .inl (.inl v) => .vtx v
        | .inl (.inr (.inl v)) => .vout v
        | .inl (.inr (.inr v)) => .vin v
        | .inr (.inl ⟨(u, v), h⟩) => .esrc u v h
        | .inr (.inr (.inl ⟨(u, v), h⟩)) => .emid u v h
        | .inr (.inr (.inr ⟨(u, v), h⟩)) => .etgt u v h
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun y => by
        rcases y with (v | v | v) | (⟨⟨u, v⟩, h⟩ | ⟨⟨u, v⟩, h⟩ | ⟨⟨u, v⟩, h⟩) <;> rfl }
  exact ⟨Fintype.ofEquiv _ e.symm⟩

private theorem sat_isE1Sing_model2ER {V : Type} {R : V → V → Prop} (x : Model2ER V R) :
    TwoRelSat (Model2ER V R) E1Rel E2Rel isE1Sing (fun _ => x) ↔ ∃ v : V, x = .vin v := by
  change (∀ y : Model2ER V R, E1Rel x y → y = x) ↔ ∃ v : V, x = .vin v
  cases x with
  | vtx v =>
    constructor
    · intro h; exact absurd (h (.vout v) rfl) (by simp)
    · rintro ⟨_, h⟩; cases h
  | vout v =>
    constructor
    · intro h; exact absurd (h (.vtx v) rfl) (by simp)
    · rintro ⟨_, h⟩; cases h
  | vin v =>
    constructor
    · intro _; exact ⟨v, rfl⟩
    · intro _ y hy
      cases y <;> simp [E1Rel, e1Key] at hy
      subst hy; rfl
  | esrc u v h =>
    constructor
    · intro hall; exact absurd (hall (.vtx u) rfl) (by simp)
    · rintro ⟨_, heq⟩; cases heq
  | emid u v h =>
    constructor
    · intro hall; exact absurd (hall (.etgt u v h) rfl) (by simp)
    · rintro ⟨_, heq⟩; cases heq
  | etgt u v h =>
    constructor
    · intro hall; exact absurd (hall (.emid u v h) rfl) (by simp)
    · rintro ⟨_, heq⟩; cases heq

private theorem sat_isE2Sing_model2ER {V : Type} {R : V → V → Prop} (x : Model2ER V R) :
    TwoRelSat (Model2ER V R) E1Rel E2Rel isE2Sing (fun _ => x) ↔ ∃ v : V, x = .vout v := by
  change (∀ y : Model2ER V R, E2Rel x y → y = x) ↔ ∃ v : V, x = .vout v
  cases x with
  | vtx v =>
    constructor
    · intro h; exact absurd (h (.vin v) rfl) (by simp)
    · rintro ⟨_, h⟩; cases h
  | vout v =>
    constructor
    · intro _; exact ⟨v, rfl⟩
    · intro _ y hy
      cases y <;> simp [E2Rel, e2Key] at hy
      subst hy; rfl
  | vin v =>
    constructor
    · intro h; exact absurd (h (.vtx v) rfl) (by simp)
    · rintro ⟨_, h⟩; cases h
  | esrc u v h =>
    constructor
    · intro hall; exact absurd (hall (.emid u v h) rfl) (by simp)
    · rintro ⟨_, heq⟩; cases heq
  | emid u v h =>
    constructor
    · intro hall; exact absurd (hall (.esrc u v h) rfl) (by simp)
    · rintro ⟨_, heq⟩; cases heq
  | etgt u v h =>
    constructor
    · intro hall; exact absurd (hall (.vtx v) rfl) (by simp)
    · rintro ⟨_, heq⟩; cases heq

private theorem sat_delta2ER_model2ER {V : Type} {R : V → V → Prop} (x : Model2ER V R) :
    TwoRelSat (Model2ER V R) E1Rel E2Rel delta2ER (fun _ => x) ↔ ∃ v : V, Model2ER.vtx v = x := by
  unfold delta2ER
  rw [sat_fAnd, sat_fEx, sat_fEx]
  have h1 : (∃ y, TwoRelSat (Model2ER V R) E1Rel E2Rel
      (fAnd (rename2 (fun _ : Fin 1 => (0 : Fin 2)) isE1Sing) (.rel2 1 0))
      (consEnv y (fun _ : Fin 1 => x))) ↔
      ∃ v : V, E2Rel x (.vin v) := by
    constructor
    · rintro ⟨y, hy⟩
      rw [sat_fAnd, sat_rename2] at hy
      have hsing := (sat_isE1Sing_model2ER y).mp hy.1
      rcases hsing with ⟨v, rfl⟩
      exact ⟨v, hy.2⟩
    · rintro ⟨v, hv⟩
      refine ⟨.vin v, ?_⟩
      rw [sat_fAnd, sat_rename2]
      exact ⟨(sat_isE1Sing_model2ER (.vin v)).mpr ⟨v, rfl⟩, hv⟩
  have h2 : (∃ z, TwoRelSat (Model2ER V R) E1Rel E2Rel
      (fAnd (rename2 (fun _ : Fin 1 => (0 : Fin 2)) isE2Sing) (.rel1 1 0))
      (consEnv z (fun _ : Fin 1 => x))) ↔
      ∃ u : V, E1Rel x (.vout u) := by
    constructor
    · rintro ⟨z, hz⟩
      rw [sat_fAnd, sat_rename2] at hz
      have hsing := (sat_isE2Sing_model2ER z).mp hz.1
      rcases hsing with ⟨u, rfl⟩
      exact ⟨u, hz.2⟩
    · rintro ⟨u, hu⟩
      refine ⟨.vout u, ?_⟩
      rw [sat_fAnd, sat_rename2]
      exact ⟨(sat_isE2Sing_model2ER (.vout u)).mpr ⟨u, rfl⟩, hu⟩
  rw [h1, h2]
  cases x with
  | vtx v =>
    exact ⟨fun _ => ⟨v, rfl⟩, fun _ => ⟨⟨v, rfl⟩, ⟨v, rfl⟩⟩⟩
  | vout v =>
    constructor
    · rintro ⟨⟨w, hw⟩, _⟩; simp [E2Rel, e2Key] at hw
    · rintro ⟨_, h⟩; cases h
  | vin v =>
    constructor
    · rintro ⟨_, ⟨w, hw⟩⟩; simp [E1Rel, e1Key] at hw
    · rintro ⟨_, h⟩; cases h
  | esrc u v h =>
    constructor
    · rintro ⟨⟨w, hw⟩, _⟩; simp [E2Rel, e2Key] at hw
    · rintro ⟨_, heq⟩; cases heq
  | emid u v h =>
    constructor
    · rintro ⟨⟨w, hw⟩, _⟩; simp [E2Rel, e2Key] at hw
    · rintro ⟨_, heq⟩; cases heq
  | etgt u v h =>
    constructor
    · rintro ⟨_, ⟨w, hw⟩⟩; simp [E1Rel, e1Key] at hw
    · rintro ⟨_, heq⟩; cases heq

private theorem sat_rho2ER_model2ER {V : Type} {R : V → V → Prop} (u v : V) :
    TwoRelSat (Model2ER V R) E1Rel E2Rel rho2ER (Fin.cases (.vtx u) (fun _ => .vtx v)) ↔ R u v := by
  unfold rho2ER
  simp only [sat_fEx, sat_fAnd, sat_fNeq, TwoRelSat, sat_rename2]
  constructor
  · rintro ⟨s, m, t, hxs, hnd, hsm, hsne, hmt, hmne, hty⟩
    have hxs' : E1Rel (.vtx u) s := hxs
    have hsm' : E2Rel s m := hsm
    have hmt' : E1Rel m t := hmt
    have hty' : E2Rel t (.vtx v) := hty
    cases s with
    | vtx w =>
      exfalso
      apply hnd
      exact (sat_delta2ER_model2ER (.vtx w)).mpr ⟨w, rfl⟩
    | vout w =>
      cases m <;> simp [E2Rel, e2Key] at hsm'
      subst hsm'
      exact absurd rfl hsne
    | vin w => simp [E1Rel, e1Key] at hxs'
    | emid a b h => simp [E1Rel, e1Key] at hxs'
    | etgt a b h => simp [E1Rel, e1Key] at hxs'
    | esrc a b hab =>
      have hau : a = u := by
        simp [E1Rel, e1Key] at hxs'
        exact hxs'.symm
      subst hau
      cases m with
      | vtx w => simp [E2Rel, e2Key] at hsm'
      | vout w => simp [E2Rel, e2Key] at hsm'
      | vin w => simp [E2Rel, e2Key] at hsm'
      | etgt c d hcd => simp [E2Rel, e2Key] at hsm'
      | esrc c d hcd =>
        simp [E2Rel, e2Key] at hsm'
        rcases hsm' with ⟨rfl, rfl⟩
        exact absurd rfl hsne
      | emid c d hcd =>
        simp [E2Rel, e2Key] at hsm'
        rcases hsm' with ⟨rfl, rfl⟩
        cases t with
        | vtx w => simp [E1Rel, e1Key] at hmt'
        | vout w => simp [E1Rel, e1Key] at hmt'
        | vin w => simp [E1Rel, e1Key] at hmt'
        | esrc p q hpq => simp [E1Rel, e1Key] at hmt'
        | emid p q hpq =>
          simp [E1Rel, e1Key] at hmt'
          rcases hmt' with ⟨rfl, rfl⟩
          exact absurd rfl hmne
        | etgt p q hpq =>
          simp [E1Rel, e1Key] at hmt'
          rcases hmt' with ⟨rfl, rfl⟩
          simp [E2Rel, e2Key] at hty'
          subst hty'
          exact hab
  · intro huv
    refine ⟨.esrc u v huv, .emid u v huv, .etgt u v huv, rfl, ?_, rfl, ?_, rfl, ?_, rfl⟩
    · intro hdel
      rcases (sat_delta2ER_model2ER (.esrc u v huv)).mp hdel with ⟨w, hw⟩
      cases hw
    · intro h; cases h
    · intro h; cases h

private theorem reduction_2ER (φ : BinFormula 0) :
    (ValidBin φ ↔ Valid2ER (trans2ER φ)) ∧ (FinValidBin φ ↔ FinValid2ER (trans2ER φ)) := by
  constructor
  · constructor
    · intro hφ M E1 E2 _
      exact translate_fwd_valid delta2ER rho2ER φ hφ M E1 E2
    · intro hψ V R hneV
      have hsat := hψ (Model2ER V R) E1Rel E2Rel (isModel2ER_model2ER hneV)
      rcases hneV with ⟨v0⟩
      have hex : TwoRelSat (Model2ER V R) E1Rel E2Rel (fEx delta2ER) Fin.elim0 := by
        rw [sat_fEx]
        refine ⟨.vtx v0, ?_⟩
        have hfun : consEnv (Model2ER.vtx (R := R) v0) Fin.elim0 = fun _ : Fin 1 => .vtx v0 := by
          funext k; refine Fin.cases rfl (fun j => Fin.elim0 j) k
        rw [hfun]
        exact (sat_delta2ER_model2ER (.vtx v0)).mpr ⟨v0, rfl⟩
      have hrel := sat_relativize (Model2ER V R) E1Rel E2Rel delta2ER rho2ER V R Model2ER.vtx
        (fun _ _ h => Model2ER.vtx.inj h) sat_delta2ER_model2ER sat_rho2ER_model2ER φ Fin.elim0
      have helim : (Model2ER.vtx (R := R) ∘ (Fin.elim0 : Fin 0 → V)) = Fin.elim0 := by
        funext k; exact Fin.elim0 k
      rw [helim] at hrel
      exact hrel.mp (hsat hex)
  · constructor
    · intro hφ M E1 E2 _ hfinM
      exact translate_fwd_finValid delta2ER rho2ER φ hφ M E1 E2 hfinM
    · intro hψ V R hneV hfinV
      have hsat := hψ (Model2ER V R) E1Rel E2Rel (isModel2ER_model2ER hneV) (fintype_model2ER hfinV)
      rcases hneV with ⟨v0⟩
      have hex : TwoRelSat (Model2ER V R) E1Rel E2Rel (fEx delta2ER) Fin.elim0 := by
        rw [sat_fEx]
        refine ⟨.vtx v0, ?_⟩
        have hfun : consEnv (Model2ER.vtx (R := R) v0) Fin.elim0 = fun _ : Fin 1 => .vtx v0 := by
          funext k; refine Fin.cases rfl (fun j => Fin.elim0 j) k
        rw [hfun]
        exact (sat_delta2ER_model2ER (.vtx v0)).mpr ⟨v0, rfl⟩
      have hrel := sat_relativize (Model2ER V R) E1Rel E2Rel delta2ER rho2ER V R Model2ER.vtx
        (fun _ _ h => Model2ER.vtx.inj h) sat_delta2ER_model2ER sat_rho2ER_model2ER φ Fin.elim0
      have helim : (Model2ER.vtx (R := R) ∘ (Fin.elim0 : Fin 0 → V)) = Fin.elim0 := by
        funext k; exact Fin.elim0 k
      rw [helim] at hrel
      exact hrel.mp (hsat hex)

/-! ### Part 3: Model construction `Model2LO` for the reduction into `T^{2LO}` -/

private inductive Model2LO (V : Type) (R : V → V → Prop) : Type
  | v0 (v : V)
  | v1 (v : V)
  | v2 (v : V)
  | ed (u v : V) (h : R u v)

private def optLt {V : Type} (ltV : V → V → Prop) : Option V → Option V → Prop
  | none, some _ => True
  | some a, some b => ltV a b
  | _, _ => False

private def lexLt {V : Type} (ltV : V → V → Prop)
    (p q : V × Fin 4 × Option V) : Prop :=
  ltV p.1 q.1 ∨
    (p.1 = q.1 ∧ (p.2.1 < q.2.1 ∨ (p.2.1 = q.2.1 ∧ optLt ltV p.2.2 q.2.2)))

private def lexLe {V : Type} (ltV : V → V → Prop)
    (p q : V × Fin 4 × Option V) : Prop :=
  lexLt ltV p q ∨ p = q

private theorem optLt_irrefl {V : Type} {ltV : V → V → Prop}
    (hirr : ∀ a, ¬ ltV a a) (x : Option V) : ¬ optLt ltV x x := by
  cases x with
  | none => exact id
  | some a => exact hirr a

private theorem optLt_trans {V : Type} {ltV : V → V → Prop}
    (htr : ∀ a b c, ltV a b → ltV b c → ltV a c) {x y z : Option V}
    (h1 : optLt ltV x y) (h2 : optLt ltV y z) : optLt ltV x z := by
  cases x <;> cases y <;> cases z <;> simp [optLt] at h1 h2 ⊢
  exact htr _ _ _ h1 h2

private theorem optLt_trich {V : Type} {ltV : V → V → Prop}
    (htrich : ∀ a b, ltV a b ∨ a = b ∨ ltV b a) (x y : Option V) :
    optLt ltV x y ∨ x = y ∨ optLt ltV y x := by
  cases x with
  | none =>
    cases y with
    | none => exact Or.inr (Or.inl rfl)
    | some _ => exact Or.inl trivial
  | some a =>
    cases y with
    | none => exact Or.inr (Or.inr trivial)
    | some b =>
      rcases htrich a b with h | rfl | h
      · exact Or.inl h
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr h)

private theorem lexLt_irrefl {V : Type} {ltV : V → V → Prop}
    (hirr : ∀ a, ¬ ltV a a) (p : V × Fin 4 × Option V) : ¬ lexLt ltV p p := by
  rintro (h | ⟨_, h | ⟨_, h⟩⟩)
  · exact hirr p.1 h
  · exact Nat.lt_irrefl _ h
  · exact optLt_irrefl hirr p.2.2 h

private theorem lexLt_trans {V : Type} {ltV : V → V → Prop}
    (htr : ∀ a b c, ltV a b → ltV b c → ltV a c)
    {p q r : V × Fin 4 × Option V} (h1 : lexLt ltV p q) (h2 : lexLt ltV q r) :
    lexLt ltV p r := by
  rcases h1 with h1 | ⟨heq1, h1 | ⟨hk1, ho1⟩⟩
  · rcases h2 with h2 | ⟨heq2, _⟩
    · exact Or.inl (htr _ _ _ h1 h2)
    · exact Or.inl (heq2 ▸ h1)
  · rcases h2 with h2 | ⟨heq2, h2 | ⟨hk2, _⟩⟩
    · exact Or.inl (heq1.symm ▸ h2)
    · exact Or.inr ⟨heq1.trans heq2, Or.inl (lt_trans h1 h2)⟩
    · exact Or.inr ⟨heq1.trans heq2, Or.inl (hk2 ▸ h1)⟩
  · rcases h2 with h2 | ⟨heq2, h2 | ⟨hk2, ho2⟩⟩
    · exact Or.inl (heq1.symm ▸ h2)
    · exact Or.inr ⟨heq1.trans heq2, Or.inl (hk1.symm ▸ h2)⟩
    · exact Or.inr ⟨heq1.trans heq2, Or.inr ⟨hk1.trans hk2, optLt_trans htr ho1 ho2⟩⟩

private theorem lexLt_trich {V : Type} {ltV : V → V → Prop}
    (htrich : ∀ a b, ltV a b ∨ a = b ∨ ltV b a) (p q : V × Fin 4 × Option V) :
    lexLt ltV p q ∨ p = q ∨ lexLt ltV q p := by
  rcases p with ⟨p1, p2, p3⟩
  rcases q with ⟨q1, q2, q3⟩
  rcases htrich p1 q1 with h1 | rfl | h1
  · exact Or.inl (Or.inl h1)
  · rcases lt_trichotomy p2 q2 with h2 | rfl | h2
    · exact Or.inl (Or.inr ⟨rfl, Or.inl h2⟩)
    · rcases optLt_trich htrich p3 q3 with h3 | rfl | h3
      · exact Or.inl (Or.inr ⟨rfl, Or.inr ⟨rfl, h3⟩⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr ⟨rfl, h3⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl h2⟩))
  · exact Or.inr (Or.inr (Or.inl h1))

private def loKey1 {V : Type} {R : V → V → Prop} : Model2LO V R → V × Fin 4 × Option V
  | .v0 u => (u, 0, none)
  | .v1 u => (u, 1, none)
  | .ed u w _ => (u, 2, some w)
  | .v2 u => (u, 3, none)

private def loKey2 {V : Type} {R : V → V → Prop} : Model2LO V R → V × Fin 4 × Option V
  | .v1 v => (v, 0, none)
  | .v0 v => (v, 1, none)
  | .ed u v _ => (v, 2, some u)
  | .v2 v => (v, 3, none)

private theorem loKey1_injective {V : Type} {R : V → V → Prop} :
    Function.Injective (loKey1 (V := V) (R := R)) := by
  intro x y h
  cases x <;> cases y <;> simp [loKey1] at h
  all_goals rcases h with ⟨rfl, rfl⟩; rfl

private theorem loKey2_injective {V : Type} {R : V → V → Prop} :
    Function.Injective (loKey2 (V := V) (R := R)) := by
  intro x y h
  cases x <;> cases y <;> simp [loKey2] at h
  all_goals rcases h with ⟨rfl, rfl⟩; rfl

private def le1LO {V : Type} {R : V → V → Prop} (ltV : V → V → Prop)
    (x y : Model2LO V R) : Prop :=
  lexLe ltV (loKey1 x) (loKey1 y)

private def le2LO {V : Type} {R : V → V → Prop} (ltV : V → V → Prop)
    (x y : Model2LO V R) : Prop :=
  lexLe ltV (loKey2 x) (loKey2 y)

private theorem isLinearOrder_of_key {V M : Type} {ltV : V → V → Prop}
    (hirr : ∀ a, ¬ ltV a a)
    (htr : ∀ a b c, ltV a b → ltV b c → ltV a c)
    (htrich : ∀ a b, ltV a b ∨ a = b ∨ ltV b a)
    (key : M → V × Fin 4 × Option V) (hinj : Function.Injective key) :
    IsLinearOrderRel M (fun x y => lexLe ltV (key x) (key y)) := by
  refine ⟨fun x => Or.inr rfl, ?_, ?_, ?_⟩
  · intro x y z hxy hyz
    rcases hxy with hxy | hxy
    · rcases hyz with hyz | hyz
      · exact Or.inl (lexLt_trans htr hxy hyz)
      · exact Or.inl (hyz ▸ hxy)
    · rcases hyz with hyz | hyz
      · exact Or.inl (hxy.symm ▸ hyz)
      · exact Or.inr (hxy.trans hyz)
  · intro x y hxy hyx
    rcases hxy with hxy | hxy
    · rcases hyx with hyx | hyx
      · exact absurd (lexLt_trans htr hxy hyx) (lexLt_irrefl hirr _)
      · exact hinj hyx.symm
    · exact hinj hxy
  · intro x y
    rcases lexLt_trich htrich (key x) (key y) with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl h)

private theorem lt1LO_iff {V : Type} {R : V → V → Prop} {ltV : V → V → Prop}
    (hirr : ∀ a, ¬ ltV a a) (x y : Model2LO V R) :
    (le1LO ltV x y ∧ x ≠ y) ↔ lexLt ltV (loKey1 x) (loKey1 y) := by
  constructor
  · rintro ⟨h | h, hne⟩
    · exact h
    · exact absurd (loKey1_injective h) hne
  · intro h
    refine ⟨Or.inl h, fun heq => ?_⟩
    subst heq
    exact lexLt_irrefl hirr _ h

private theorem lt2LO_iff {V : Type} {R : V → V → Prop} {ltV : V → V → Prop}
    (hirr : ∀ a, ¬ ltV a a) (x y : Model2LO V R) :
    (le2LO ltV x y ∧ x ≠ y) ↔ lexLt ltV (loKey2 x) (loKey2 y) := by
  constructor
  · rintro ⟨h | h, hne⟩
    · exact h
    · exact absurd (loKey2_injective h) hne
  · intro h
    refine ⟨Or.inl h, fun heq => ?_⟩
    subst heq
    exact lexLt_irrefl hirr _ h

private theorem fintype_model2LO {V : Type} {R : V → V → Prop} (hfin : Nonempty (Fintype V)) :
    Nonempty (Fintype (Model2LO V R)) := by
  rcases hfin with ⟨instV⟩
  classical
  let E := {p : V × V // R p.1 p.2}
  let e : Model2LO V R ≃ (V ⊕ V ⊕ V) ⊕ E :=
    { toFun := fun x =>
        match x with
        | .v0 v => .inl (.inl v)
        | .v1 v => .inl (.inr (.inl v))
        | .v2 v => .inl (.inr (.inr v))
        | .ed u v h => .inr ⟨(u, v), h⟩
      invFun := fun y =>
        match y with
        | .inl (.inl v) => .v0 v
        | .inl (.inr (.inl v)) => .v1 v
        | .inl (.inr (.inr v)) => .v2 v
        | .inr ⟨(u, v), h⟩ => .ed u v h
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun y => by rcases y with (v | v | v) | ⟨⟨u, v⟩, h⟩ <;> rfl }
  exact ⟨Fintype.ofEquiv _ e.symm⟩

private theorem sat_adjRev_model2LO {V : Type} {R : V → V → Prop} {ltV : V → V → Prop}
    (hirr : ∀ a, ¬ ltV a a) (htr : ∀ a b c, ltV a b → ltV b c → ltV a c)
    (x y : Model2LO V R) :
    TwoRelSat (Model2LO V R) (le1LO ltV) (le2LO ltV) adjRev (Fin.cases x (fun _ => y)) ↔
      ∃ v : V, x = .v0 v ∧ y = .v1 v := by
  unfold adjRev
  simp only [sat_fAnd, sat_lt1, sat_lt2, TwoRelSat, sat_fEx]
  change (((le1LO ltV x y ∧ x ≠ y) ∧ ¬∃ a, (le1LO ltV x a ∧ x ≠ a) ∧ (le1LO ltV a y ∧ a ≠ y)) ∧
      ((le2LO ltV y x ∧ y ≠ x) ∧ ¬∃ a, (le2LO ltV y a ∧ y ≠ a) ∧ (le2LO ltV a x ∧ a ≠ x))) ↔ _
  have hlt1 : ∀ a b : Model2LO V R, (le1LO ltV a b ∧ a ≠ b) ↔ lexLt ltV (loKey1 a) (loKey1 b) :=
    lt1LO_iff hirr
  have hlt2 : ∀ a b : Model2LO V R, (le2LO ltV a b ∧ a ≠ b) ↔ lexLt ltV (loKey2 a) (loKey2 b) :=
    lt2LO_iff hirr
  constructor
  · rintro ⟨⟨h1, hno1⟩, ⟨h2, hno2⟩⟩
    rw [hlt1] at h1
    rw [hlt2] at h2
    have hno1' : ∀ z : Model2LO V R, ¬ (lexLt ltV (loKey1 x) (loKey1 z) ∧ lexLt ltV (loKey1 z) (loKey1 y)) := by
      intro z hz
      exact hno1 ⟨z, (hlt1 x z).mpr hz.1, (hlt1 z y).mpr hz.2⟩
    have hno2' : ∀ z : Model2LO V R, ¬ (lexLt ltV (loKey2 y) (loKey2 z) ∧ lexLt ltV (loKey2 z) (loKey2 x)) := by
      intro z hz
      exact hno2 ⟨z, (hlt2 y z).mpr hz.1, (hlt2 z x).mpr hz.2⟩
    cases x with
    | v0 u =>
      cases y with
      | v0 v =>
        rcases h1 with h1 | ⟨rfl, h1 | ⟨_, h1⟩⟩
        · rcases h2 with h2 | ⟨rfl, h2 | ⟨_, h2⟩⟩
          · exact absurd (htr _ _ _ h1 h2) (hirr _)
          · simp [loKey2] at h2
          · simp [loKey2, optLt] at h2
        · simp [loKey1] at h1
        · simp [loKey1, optLt] at h1
      | v1 v =>
        rcases h1 with h1 | ⟨rfl, _⟩
        · rcases h2 with h2 | ⟨rfl, _⟩
          · exact absurd (htr _ _ _ h1 h2) (hirr _)
          · exact absurd h1 (hirr _)
        · exact ⟨u, rfl, rfl⟩
      | v2 v =>
        rcases h1 with h1 | ⟨rfl, _⟩
        · rcases h2 with h2 | ⟨rfl, h2 | ⟨_, h2⟩⟩
          · exact absurd (htr _ _ _ h1 h2) (hirr _)
          · simp [loKey2] at h2
          · simp [loKey2, optLt] at h2
        · rcases h2 with h2 | ⟨_, h2 | ⟨_, h2⟩⟩
          · exact absurd h2 (hirr _)
          · simp [loKey2] at h2
          · simp [loKey2, optLt] at h2
      | ed a b hab =>
        exfalso
        apply hno1' (.v1 u)
        refine ⟨Or.inr ⟨rfl, Or.inl (by simp [loKey1])⟩, ?_⟩
        rcases h1 with h1 | ⟨rfl, _⟩
        · exact Or.inl h1
        · exact Or.inr ⟨rfl, Or.inl (by simp [loKey1])⟩
    | v1 u =>
      cases y with
      | v0 v =>
        rcases h1 with h1 | ⟨rfl, h1 | ⟨_, h1⟩⟩
        · rcases h2 with h2 | ⟨rfl, h2 | ⟨_, h2⟩⟩
          · exact absurd (htr _ _ _ h1 h2) (hirr _)
          · simp [loKey2] at h2
          · simp [loKey2, optLt] at h2
        · simp [loKey1] at h1
        · simp [loKey1, optLt] at h1
      | v1 v =>
        rcases h1 with h1 | ⟨rfl, h1 | ⟨_, h1⟩⟩
        · rcases h2 with h2 | ⟨rfl, h2 | ⟨_, h2⟩⟩
          · exact absurd (htr _ _ _ h1 h2) (hirr _)
          · simp [loKey2] at h2
          · simp [loKey2, optLt] at h2
        · simp [loKey1] at h1
        · simp [loKey1, optLt] at h1
      | v2 v =>
        rcases h1 with h1 | ⟨rfl, _⟩
        · rcases h2 with h2 | ⟨rfl, h2 | ⟨_, h2⟩⟩
          · exact absurd (htr _ _ _ h1 h2) (hirr _)
          · simp [loKey2] at h2
          · simp [loKey2, optLt] at h2
        · rcases h2 with h2 | ⟨_, h2 | ⟨_, h2⟩⟩
          · exact absurd h2 (hirr _)
          · simp [loKey2] at h2
          · simp [loKey2, optLt] at h2
      | ed a b hab =>
        rcases h2 with h2 | ⟨_, h2 | ⟨_, h2⟩⟩
        · exfalso
          apply hno2' (.v2 b)
          exact ⟨Or.inr ⟨rfl, Or.inl (by simp [loKey2])⟩, Or.inl h2⟩
        · exfalso; simp [loKey2] at h2
        · exfalso; simp [loKey2, optLt] at h2
    | v2 u =>
      cases y with
      | v0 v =>
        rcases h1 with h1 | ⟨rfl, h1 | ⟨_, h1⟩⟩
        · rcases h2 with h2 | ⟨rfl, _⟩
          · exact absurd (htr _ _ _ h1 h2) (hirr _)
          · exact absurd h1 (hirr _)
        · simp [loKey1] at h1
        · simp [loKey1, optLt] at h1
      | v1 v =>
        rcases h1 with h1 | ⟨rfl, h1 | ⟨_, h1⟩⟩
        · rcases h2 with h2 | ⟨rfl, _⟩
          · exact absurd (htr _ _ _ h1 h2) (hirr _)
          · exact absurd h1 (hirr _)
        · simp [loKey1] at h1
        · simp [loKey1, optLt] at h1
      | v2 v =>
        rcases h1 with h1 | ⟨rfl, h1 | ⟨_, h1⟩⟩
        · rcases h2 with h2 | ⟨rfl, h2 | ⟨_, h2⟩⟩
          · exact absurd (htr _ _ _ h1 h2) (hirr _)
          · simp [loKey2] at h2
          · simp [loKey2, optLt] at h2
        · simp [loKey1] at h1
        · simp [loKey1, optLt] at h1
      | ed a b hab =>
        rcases h1 with h1 | ⟨rfl, h1 | ⟨heq, _⟩⟩
        · exfalso
          apply hno1' (.v0 a)
          exact ⟨Or.inl h1, Or.inr ⟨rfl, Or.inl (by simp [loKey1])⟩⟩
        · simp [loKey1] at h1
        · simp [loKey1] at heq
    | ed a b hab =>
      cases y with
      | v0 v =>
        rcases h1 with h1 | ⟨rfl, h1 | ⟨_, h1⟩⟩
        · exfalso
          apply hno1' (.v2 a)
          exact ⟨Or.inr ⟨rfl, Or.inl (by simp [loKey1])⟩, Or.inl h1⟩
        · simp [loKey1] at h1
        · simp [loKey1, optLt] at h1
      | v1 v =>
        rcases h1 with h1 | ⟨rfl, h1 | ⟨_, h1⟩⟩
        · exfalso
          apply hno1' (.v2 a)
          exact ⟨Or.inr ⟨rfl, Or.inl (by simp [loKey1])⟩, Or.inl h1⟩
        · simp [loKey1] at h1
        · simp [loKey1, optLt] at h1
      | v2 v =>
        rcases h2 with h2 | ⟨rfl, h2 | ⟨heq, _⟩⟩
        · exfalso
          apply hno2' (.v0 b)
          exact ⟨Or.inl h2, Or.inr ⟨rfl, Or.inl (by simp [loKey2])⟩⟩
        · simp [loKey2] at h2
        · simp [loKey2] at heq
      | ed c d hcd =>
        rcases h1 with h1 | ⟨rfl, h1 | ⟨_, h1⟩⟩
        · exfalso
          apply hno1' (.v2 a)
          exact ⟨Or.inr ⟨rfl, Or.inl (by simp [loKey1])⟩, Or.inl h1⟩
        · simp [loKey1] at h1
        · simp [loKey1, optLt] at h1
          rcases h2 with h2 | ⟨hdb, _⟩
          · exact absurd (htr _ _ _ h1 h2) (hirr _)
          · simp [loKey2] at hdb
            rw [hdb] at h1
            exact absurd h1 (hirr _)
  · rintro ⟨v, rfl, rfl⟩
    refine ⟨⟨(hlt1 _ _).mpr (Or.inr ⟨rfl, Or.inl (by simp [loKey1])⟩), ?_⟩,
            ⟨(hlt2 _ _).mpr (Or.inr ⟨rfl, Or.inl (by simp [loKey2])⟩), ?_⟩⟩
    · rintro ⟨z, hz1, hz2⟩
      rw [hlt1] at hz1 hz2
      cases z with
      | v0 w =>
        rcases hz1 with hz1 | ⟨rfl, hz1 | ⟨_, hz1⟩⟩
        · rcases hz2 with hz2 | ⟨rfl, _⟩
          · exact absurd (htr _ _ _ hz1 hz2) (hirr _)
          · exact absurd hz1 (hirr _)
        · simp [loKey1] at hz1
        · simp [loKey1, optLt] at hz1
      | v1 w =>
        rcases hz2 with hz2 | ⟨rfl, hz2 | ⟨_, hz2⟩⟩
        · rcases hz1 with hz1 | ⟨rfl, _⟩
          · exact absurd (htr _ _ _ hz1 hz2) (hirr _)
          · exact absurd hz2 (hirr _)
        · simp [loKey1] at hz2
        · simp [loKey1, optLt] at hz2
      | v2 w =>
        rcases hz2 with hz2 | ⟨rfl, hz2 | ⟨_, hz2⟩⟩
        · rcases hz1 with hz1 | ⟨rfl, _⟩
          · exact absurd (htr _ _ _ hz1 hz2) (hirr _)
          · exact absurd hz2 (hirr _)
        · simp [loKey1] at hz2
        · simp [loKey1, optLt] at hz2
      | ed a b hab =>
        rcases hz2 with hz2 | ⟨rfl, hz2 | ⟨_, hz2⟩⟩
        · rcases hz1 with hz1 | ⟨rfl, _⟩
          · exact absurd (htr _ _ _ hz1 hz2) (hirr _)
          · exact absurd hz2 (hirr _)
        · simp [loKey1] at hz2
        · simp [loKey1, optLt] at hz2
    · rintro ⟨z, hz1, hz2⟩
      rw [hlt2] at hz1 hz2
      cases z with
      | v1 w =>
        rcases hz1 with hz1 | ⟨rfl, hz1 | ⟨_, hz1⟩⟩
        · rcases hz2 with hz2 | ⟨rfl, _⟩
          · exact absurd (htr _ _ _ hz1 hz2) (hirr _)
          · exact absurd hz1 (hirr _)
        · simp [loKey2] at hz1
        · simp [loKey2, optLt] at hz1
      | v0 w =>
        rcases hz2 with hz2 | ⟨rfl, hz2 | ⟨_, hz2⟩⟩
        · rcases hz1 with hz1 | ⟨rfl, _⟩
          · exact absurd (htr _ _ _ hz1 hz2) (hirr _)
          · exact absurd hz2 (hirr _)
        · simp [loKey2] at hz2
        · simp [loKey2, optLt] at hz2
      | v2 w =>
        rcases hz2 with hz2 | ⟨rfl, hz2 | ⟨_, hz2⟩⟩
        · rcases hz1 with hz1 | ⟨rfl, _⟩
          · exact absurd (htr _ _ _ hz1 hz2) (hirr _)
          · exact absurd hz2 (hirr _)
        · simp [loKey2] at hz2
        · simp [loKey2, optLt] at hz2
      | ed a b hab =>
        rcases hz2 with hz2 | ⟨rfl, hz2 | ⟨_, hz2⟩⟩
        · rcases hz1 with hz1 | ⟨rfl, _⟩
          · exact absurd (htr _ _ _ hz1 hz2) (hirr _)
          · exact absurd hz2 (hirr _)
        · simp [loKey2] at hz2
        · simp [loKey2, optLt] at hz2

private theorem sat_delta2LO_model2LO {V : Type} {R : V → V → Prop} {ltV : V → V → Prop}
    (hirr : ∀ a, ¬ ltV a a) (htr : ∀ a b c, ltV a b → ltV b c → ltV a c)
    (x : Model2LO V R) :
    TwoRelSat (Model2LO V R) (le1LO ltV) (le2LO ltV) delta2LO (fun _ => x) ↔
      ∃ v : V, Model2LO.v0 v = x := by
  unfold delta2LO
  rw [sat_fEx]
  constructor
  · rintro ⟨y, hy⟩
    rw [sat_rename2] at hy
    have hcomp : (consEnv y (fun _ : Fin 1 => x)) ∘ (Fin.cases (1 : Fin 2) (fun _ => 0) : Fin 2 → Fin 2) =
        (Fin.cases x (fun _ => y) : Fin 2 → Model2LO V R) := by
      funext k; refine Fin.cases rfl (fun _ => rfl) k
    rw [hcomp, sat_adjRev_model2LO hirr htr] at hy
    rcases hy with ⟨v, rfl, rfl⟩
    exact ⟨v, rfl⟩
  · rintro ⟨v, rfl⟩
    refine ⟨.v1 v, ?_⟩
    rw [sat_rename2]
    have hcomp : (consEnv (Model2LO.v1 (R := R) v) (fun _ : Fin 1 => .v0 v)) ∘
        (Fin.cases (1 : Fin 2) (fun _ => 0) : Fin 2 → Fin 2) =
        (Fin.cases (.v0 v) (fun _ => .v1 v) : Fin 2 → Model2LO V R) := by
      funext k; refine Fin.cases rfl (fun _ => rfl) k
    rw [hcomp, sat_adjRev_model2LO hirr htr]
    exact ⟨v, rfl, rfl⟩

private theorem sat_inBlock1_model2LO {V : Type} {R : V → V → Prop} {ltV : V → V → Prop}
    (hirr : ∀ a, ¬ ltV a a) (htr : ∀ a b c, ltV a b → ltV b c → ltV a c)
    (u : V) (e : Model2LO V R) :
    TwoRelSat (Model2LO V R) (le1LO ltV) (le2LO ltV) inBlock1 (Fin.cases e (fun _ => .v0 u)) ↔
      ∃ w : V, ∃ h : R u w, e = .ed u w h := by
  unfold inBlock1
  simp only [sat_fAnd, sat_lt1, sat_fEx, TwoRelSat, sat_rename2]
  change ((le1LO ltV (.v0 u) e ∧ (.v0 u) ≠ e) ∧
      ¬TwoRelSat (Model2LO V R) (le1LO ltV) (le2LO ltV) adjRev
        ((Fin.cases e (fun _ => .v0 u) : Fin 2 → Model2LO V R) ∘ (Fin.cases 1 (fun _ => 0) : Fin 2 → Fin 2)) ∧
      (∀ a, TwoRelSat (Model2LO V R) (le1LO ltV) (le2LO ltV) delta2LO (fun _ => a) →
        (le1LO ltV (.v0 u) a ∧ (.v0 u) ≠ a) → (le1LO ltV e a ∧ e ≠ a)) ∧
      (∃ t, (le1LO ltV e t ∧ e ≠ t) ∧
        ∀ a, TwoRelSat (Model2LO V R) (le1LO ltV) (le2LO ltV) delta2LO (fun _ => a) →
          (le1LO ltV (.v0 u) a ∧ (.v0 u) ≠ a) → (le1LO ltV t a ∧ t ≠ a))) ↔ _
  have hlt1 : ∀ a b : Model2LO V R, (le1LO ltV a b ∧ a ≠ b) ↔ lexLt ltV (loKey1 a) (loKey1 b) :=
    lt1LO_iff hirr
  constructor
  · rintro ⟨h1, hna, hall, ⟨t, ht1, htall⟩⟩
    rw [hlt1] at h1 ht1
    cases e with
    | v0 w =>
      rcases h1 with h1 | ⟨rfl, h1 | ⟨_, h1⟩⟩
      · have hbad := hall (.v0 w) ((sat_delta2LO_model2LO hirr htr (.v0 w)).mpr ⟨w, rfl⟩)
          ((hlt1 _ _).mpr (Or.inl h1))
        exact absurd ((hlt1 _ _).mp hbad) (lexLt_irrefl hirr _)
      · simp [loKey1] at h1
      · simp [loKey1, optLt] at h1
    | v1 w =>
      rcases h1 with h1 | ⟨rfl, _⟩
      · have hbad := hall (.v0 w) ((sat_delta2LO_model2LO hirr htr (.v0 w)).mpr ⟨w, rfl⟩)
          ((hlt1 _ _).mpr (Or.inl h1))
        rcases (hlt1 _ _).mp hbad with hb | ⟨_, hb | ⟨_, hb⟩⟩
        · exact absurd hb (hirr _)
        · simp [loKey1] at hb
        · simp [loKey1, optLt] at hb
      · exfalso
        apply hna
        have hcomp : (Fin.cases (Model2LO.v1 (R := R) u) (fun _ => .v0 u) : Fin 2 → Model2LO V R) ∘
            (Fin.cases (1 : Fin 2) (fun _ => 0) : Fin 2 → Fin 2) =
            (Fin.cases (.v0 u) (fun _ => .v1 u) : Fin 2 → Model2LO V R) := by
          funext k; refine Fin.cases rfl (fun _ => rfl) k
        change TwoRelSat (Model2LO V R) (le1LO ltV) (le2LO ltV) adjRev
          ((Fin.cases (Model2LO.v1 (R := R) u) (fun _ => .v0 u) : Fin 2 → Model2LO V R) ∘
            (Fin.cases (1 : Fin 2) (fun _ => 0) : Fin 2 → Fin 2))
        rw [hcomp, sat_adjRev_model2LO hirr htr]
        exact ⟨u, rfl, rfl⟩
    | v2 w =>
      rcases h1 with h1 | ⟨rfl, _⟩
      · have hbad := hall (.v0 w) ((sat_delta2LO_model2LO hirr htr (.v0 w)).mpr ⟨w, rfl⟩)
          ((hlt1 _ _).mpr (Or.inl h1))
        rcases (hlt1 _ _).mp hbad with hb | ⟨_, hb | ⟨_, hb⟩⟩
        · exact absurd hb (hirr _)
        · simp [loKey1] at hb
        · simp [loKey1, optLt] at hb
      · exfalso
        cases t with
        | v0 a =>
          rcases ht1 with ht1 | ⟨rfl, ht1 | ⟨_, ht1⟩⟩
          · have hbad := htall (.v0 a) ((sat_delta2LO_model2LO hirr htr (.v0 a)).mpr ⟨a, rfl⟩)
              ((hlt1 _ _).mpr (Or.inl ht1))
            exact absurd ((hlt1 _ _).mp hbad) (lexLt_irrefl hirr _)
          · simp [loKey1] at ht1
          · simp [loKey1, optLt] at ht1
        | v1 a =>
          rcases ht1 with ht1 | ⟨rfl, ht1 | ⟨_, ht1⟩⟩
          · have hbad := htall (.v0 a) ((sat_delta2LO_model2LO hirr htr (.v0 a)).mpr ⟨a, rfl⟩)
              ((hlt1 _ _).mpr (Or.inl ht1))
            rcases (hlt1 _ _).mp hbad with hb | ⟨_, hb | ⟨_, hb⟩⟩
            · exact absurd hb (hirr _)
            · simp [loKey1] at hb
            · simp [loKey1, optLt] at hb
          · simp [loKey1] at ht1
          · simp [loKey1, optLt] at ht1
        | v2 a =>
          rcases ht1 with ht1 | ⟨rfl, ht1 | ⟨_, ht1⟩⟩
          · have hbad := htall (.v0 a) ((sat_delta2LO_model2LO hirr htr (.v0 a)).mpr ⟨a, rfl⟩)
              ((hlt1 _ _).mpr (Or.inl ht1))
            rcases (hlt1 _ _).mp hbad with hb | ⟨_, hb | ⟨_, hb⟩⟩
            · exact absurd hb (hirr _)
            · simp [loKey1] at hb
            · simp [loKey1, optLt] at hb
          · simp [loKey1] at ht1
          · simp [loKey1, optLt] at ht1
        | ed a b hab =>
          rcases ht1 with ht1 | ⟨rfl, ht1 | ⟨heq, _⟩⟩
          · have hbad := htall (.v0 a) ((sat_delta2LO_model2LO hirr htr (.v0 a)).mpr ⟨a, rfl⟩)
              ((hlt1 _ _).mpr (Or.inl ht1))
            rcases (hlt1 _ _).mp hbad with hb | ⟨_, hb | ⟨_, hb⟩⟩
            · exact absurd hb (hirr _)
            · simp [loKey1] at hb
            · simp [loKey1, optLt] at hb
          · simp [loKey1] at ht1
          · simp [loKey1] at heq
    | ed a b hab =>
      rcases h1 with h1 | ⟨rfl, _⟩
      · have hbad := hall (.v0 a) ((sat_delta2LO_model2LO hirr htr (.v0 a)).mpr ⟨a, rfl⟩)
          ((hlt1 _ _).mpr (Or.inl h1))
        rcases (hlt1 _ _).mp hbad with hb | ⟨_, hb | ⟨_, hb⟩⟩
        · exact absurd hb (hirr _)
        · simp [loKey1] at hb
        · simp [loKey1, optLt] at hb
      · exact ⟨b, hab, rfl⟩
  · rintro ⟨w, huw, rfl⟩
    refine ⟨(hlt1 _ _).mpr (Or.inr ⟨rfl, Or.inl (by simp [loKey1])⟩), ?_, ?_, ?_⟩
    · intro hadj
      have hcomp : (Fin.cases (Model2LO.ed u w huw) (fun _ => .v0 u) : Fin 2 → Model2LO V R) ∘
          (Fin.cases (1 : Fin 2) (fun _ => 0) : Fin 2 → Fin 2) =
          (Fin.cases (.v0 u) (fun _ => .ed u w huw) : Fin 2 → Model2LO V R) := by
        funext k; refine Fin.cases rfl (fun _ => rfl) k
      rw [hcomp, sat_adjRev_model2LO hirr htr] at hadj
      rcases hadj with ⟨_, _, h⟩
      cases h
    · intro z hz hlt
      rcases (sat_delta2LO_model2LO hirr htr z).mp hz with ⟨a, rfl⟩
      rw [hlt1] at hlt ⊢
      rcases hlt with hlt | ⟨rfl, hlt | ⟨_, hlt⟩⟩
      · exact Or.inl hlt
      · simp [loKey1] at hlt
      · simp [loKey1, optLt] at hlt
    · refine ⟨.v2 u, (hlt1 _ _).mpr (Or.inr ⟨rfl, Or.inl (by simp [loKey1])⟩), ?_⟩
      intro z hz hlt
      rcases (sat_delta2LO_model2LO hirr htr z).mp hz with ⟨a, rfl⟩
      rw [hlt1] at hlt ⊢
      rcases hlt with hlt | ⟨rfl, hlt | ⟨_, hlt⟩⟩
      · exact Or.inl hlt
      · simp [loKey1] at hlt
      · simp [loKey1, optLt] at hlt

private theorem sat_inBlock2_ed_model2LO {V : Type} {R : V → V → Prop} {ltV : V → V → Prop}
    (hirr : ∀ a, ¬ ltV a a) (htr : ∀ a b c, ltV a b → ltV b c → ltV a c)
    (v a b : V) (hab : R a b) :
    TwoRelSat (Model2LO V R) (le1LO ltV) (le2LO ltV) inBlock2
      (Fin.cases (.ed a b hab) (fun _ => .v0 v)) ↔ b = v := by
  unfold inBlock2
  simp only [sat_fAnd, sat_lt2, sat_fEx, TwoRelSat, sat_rename2]
  change ((le2LO ltV (Model2LO.v0 v) (Model2LO.ed a b hab) ∧ (Model2LO.v0 v) ≠ (Model2LO.ed a b hab)) ∧
      (∀ z, TwoRelSat (Model2LO V R) (le1LO ltV) (le2LO ltV) delta2LO (fun _ => z) →
        (le2LO ltV (Model2LO.v0 v) z ∧ (Model2LO.v0 v) ≠ z) →
          (le2LO ltV (Model2LO.ed a b hab) z ∧ (Model2LO.ed a b hab) ≠ z)) ∧
      (∃ t, (le2LO ltV (Model2LO.ed a b hab) t ∧ (Model2LO.ed a b hab) ≠ t) ∧
        ∀ z, TwoRelSat (Model2LO V R) (le1LO ltV) (le2LO ltV) delta2LO (fun _ => z) →
          (le2LO ltV (Model2LO.v0 v) z ∧ (Model2LO.v0 v) ≠ z) → (le2LO ltV t z ∧ t ≠ z))) ↔ _
  have hlt2 : ∀ x y : Model2LO V R, (le2LO ltV x y ∧ x ≠ y) ↔ lexLt ltV (loKey2 x) (loKey2 y) :=
    lt2LO_iff hirr
  constructor
  · rintro ⟨h2, hall, _⟩
    rw [hlt2] at h2
    rcases h2 with h2 | ⟨hvb, _⟩
    · have hbad := hall (.v0 b) ((sat_delta2LO_model2LO hirr htr (.v0 b)).mpr ⟨b, rfl⟩)
        ((hlt2 _ _).mpr (Or.inl h2))
      rcases (hlt2 _ _).mp hbad with hb | ⟨_, hb | ⟨_, hb⟩⟩
      · exact absurd hb (hirr _)
      · simp [loKey2] at hb
      · simp [loKey2, optLt] at hb
    · exact hvb.symm
  · rintro rfl
    refine ⟨(hlt2 _ _).mpr (Or.inr ⟨rfl, Or.inl (by simp [loKey2])⟩), ?_, ?_⟩
    · intro z hz hlt
      rcases (sat_delta2LO_model2LO hirr htr z).mp hz with ⟨c, rfl⟩
      rw [hlt2] at hlt ⊢
      rcases hlt with hlt | ⟨rfl, hlt | ⟨_, hlt⟩⟩
      · exact Or.inl hlt
      · simp [loKey2] at hlt
      · simp [loKey2, optLt] at hlt
    · refine ⟨.v2 b, (hlt2 _ _).mpr (Or.inr ⟨rfl, Or.inl (by simp [loKey2])⟩), ?_⟩
      intro z hz hlt
      rcases (sat_delta2LO_model2LO hirr htr z).mp hz with ⟨c, rfl⟩
      rw [hlt2] at hlt ⊢
      rcases hlt with hlt | ⟨rfl, hlt | ⟨_, hlt⟩⟩
      · exact Or.inl hlt
      · simp [loKey2] at hlt
      · simp [loKey2, optLt] at hlt

private theorem sat_rho2LO_model2LO {V : Type} {R : V → V → Prop} {ltV : V → V → Prop}
    (hirr : ∀ a, ¬ ltV a a) (htr : ∀ a b c, ltV a b → ltV b c → ltV a c) (u v : V) :
    TwoRelSat (Model2LO V R) (le1LO ltV) (le2LO ltV) rho2LO
      (Fin.cases (.v0 u) (fun _ => .v0 v)) ↔ R u v := by
  unfold rho2LO
  simp only [sat_fEx, sat_fAnd, sat_rename2]
  constructor
  · rintro ⟨e, h1, h2⟩
    have hc1 : (consEnv e (Fin.cases (Model2LO.v0 (R := R) u) (fun _ => .v0 v) : Fin 2 → Model2LO V R)) ∘
        (Fin.cases (0 : Fin 3) (fun _ => 1) : Fin 2 → Fin 3) =
        (Fin.cases e (fun _ => .v0 u) : Fin 2 → Model2LO V R) := by
      funext k; refine Fin.cases rfl (fun _ => rfl) k
    have hc2 : (consEnv e (Fin.cases (Model2LO.v0 (R := R) u) (fun _ => .v0 v) : Fin 2 → Model2LO V R)) ∘
        (Fin.cases (0 : Fin 3) (fun _ => 2) : Fin 2 → Fin 3) =
        (Fin.cases e (fun _ => .v0 v) : Fin 2 → Model2LO V R) := by
      funext k; refine Fin.cases rfl (fun _ => rfl) k
    rw [hc1, sat_inBlock1_model2LO hirr htr] at h1
    rcases h1 with ⟨w, huw, rfl⟩
    rw [hc2, sat_inBlock2_ed_model2LO hirr htr] at h2
    subst h2
    exact huw
  · intro huv
    refine ⟨.ed u v huv, ?_, ?_⟩
    · have hc1 : (consEnv (Model2LO.ed u v huv) (Fin.cases (.v0 u) (fun _ => .v0 v) : Fin 2 → Model2LO V R)) ∘
          (Fin.cases (0 : Fin 3) (fun _ => 1) : Fin 2 → Fin 3) =
          (Fin.cases (.ed u v huv) (fun _ => .v0 u) : Fin 2 → Model2LO V R) := by
        funext k; refine Fin.cases rfl (fun _ => rfl) k
      rw [hc1, sat_inBlock1_model2LO hirr htr]
      exact ⟨v, huv, rfl⟩
    · have hc2 : (consEnv (Model2LO.ed u v huv) (Fin.cases (.v0 u) (fun _ => .v0 v) : Fin 2 → Model2LO V R)) ∘
          (Fin.cases (0 : Fin 3) (fun _ => 2) : Fin 2 → Fin 3) =
          (Fin.cases (.ed u v huv) (fun _ => .v0 v) : Fin 2 → Model2LO V R) := by
        funext k; refine Fin.cases rfl (fun _ => rfl) k
      rw [hc2, sat_inBlock2_ed_model2LO hirr htr]

private theorem exists_strictLinearOrder (V : Type) :
    ∃ ltV : V → V → Prop,
      (∀ a, ¬ ltV a a) ∧
      (∀ a b c, ltV a b → ltV b c → ltV a c) ∧
      (∀ a b, ltV a b ∨ a = b ∨ ltV b a) := by
  rcases exists_wellFoundedLT V with ⟨instLO, _⟩
  exact ⟨instLO.lt, fun a => lt_irrefl a, fun a b c => lt_trans, fun a b => lt_trichotomy a b⟩

private theorem reduction_2LO (φ : BinFormula 0) :
    (ValidBin φ ↔ Valid2LO (trans2LO φ)) ∧ (FinValidBin φ ↔ FinValid2LO (trans2LO φ)) := by
  constructor
  · constructor
    · intro hφ M le1 le2 _
      exact translate_fwd_valid delta2LO rho2LO φ hφ M le1 le2
    · intro hψ V R hneV
      rcases exists_strictLinearOrder V with ⟨ltV, hirr, htr, htrich⟩
      rcases hneV with ⟨v0⟩
      have hmod : IsModel2LO (Model2LO V R) (le1LO ltV) (le2LO ltV) :=
        ⟨⟨.v0 v0⟩,
         isLinearOrder_of_key hirr htr htrich loKey1 loKey1_injective,
         isLinearOrder_of_key hirr htr htrich loKey2 loKey2_injective⟩
      have hsat := hψ (Model2LO V R) (le1LO ltV) (le2LO ltV) hmod
      have hex : TwoRelSat (Model2LO V R) (le1LO ltV) (le2LO ltV) (fEx delta2LO) Fin.elim0 := by
        rw [sat_fEx]
        refine ⟨.v0 v0, ?_⟩
        have hfun : consEnv (Model2LO.v0 (R := R) v0) Fin.elim0 = fun _ : Fin 1 => .v0 v0 := by
          funext k; refine Fin.cases rfl (fun j => Fin.elim0 j) k
        rw [hfun]
        exact (sat_delta2LO_model2LO hirr htr (.v0 v0)).mpr ⟨v0, rfl⟩
      have hrel := sat_relativize (Model2LO V R) (le1LO ltV) (le2LO ltV) delta2LO rho2LO V R Model2LO.v0
        (fun _ _ h => Model2LO.v0.inj h)
        (sat_delta2LO_model2LO hirr htr)
        (sat_rho2LO_model2LO hirr htr) φ Fin.elim0
      have helim : (Model2LO.v0 (R := R) ∘ (Fin.elim0 : Fin 0 → V)) = Fin.elim0 := by
        funext k; exact Fin.elim0 k
      rw [helim] at hrel
      exact hrel.mp (hsat hex)
  · constructor
    · intro hφ M le1 le2 _ hfinM
      exact translate_fwd_finValid delta2LO rho2LO φ hφ M le1 le2 hfinM
    · intro hψ V R hneV hfinV
      rcases exists_strictLinearOrder V with ⟨ltV, hirr, htr, htrich⟩
      rcases hneV with ⟨v0⟩
      have hmod : IsModel2LO (Model2LO V R) (le1LO ltV) (le2LO ltV) :=
        ⟨⟨.v0 v0⟩,
         isLinearOrder_of_key hirr htr htrich loKey1 loKey1_injective,
         isLinearOrder_of_key hirr htr htrich loKey2 loKey2_injective⟩
      have hsat := hψ (Model2LO V R) (le1LO ltV) (le2LO ltV) hmod (fintype_model2LO hfinV)
      have hex : TwoRelSat (Model2LO V R) (le1LO ltV) (le2LO ltV) (fEx delta2LO) Fin.elim0 := by
        rw [sat_fEx]
        refine ⟨.v0 v0, ?_⟩
        have hfun : consEnv (Model2LO.v0 (R := R) v0) Fin.elim0 = fun _ : Fin 1 => .v0 v0 := by
          funext k; refine Fin.cases rfl (fun j => Fin.elim0 j) k
        rw [hfun]
        exact (sat_delta2LO_model2LO hirr htr (.v0 v0)).mpr ⟨v0, rfl⟩
      have hrel := sat_relativize (Model2LO V R) (le1LO ltV) (le2LO ltV) delta2LO rho2LO V R Model2LO.v0
        (fun _ _ h => Model2LO.v0.inj h)
        (sat_delta2LO_model2LO hirr htr)
        (sat_rho2LO_model2LO hirr htr) φ Fin.elim0
      have helim : (Model2LO.v0 (R := R) ∘ (Fin.elim0 : Fin 0 → V)) = Fin.elim0 := by
        funext k; exact Fin.elim0 k
      rw [helim] at hrel
      exact hrel.mp (hsat hex)

/-! ### Part 4: Strict separation `Valid ⊂ FinValid` via `finWitnessBin` -/

private theorem finWitnessBin_not_valid : ¬ ValidBin finWitnessBin := by
  intro hval
  have hnat := hval ℕ (· < ·) ⟨0⟩
  apply hnat
  rw [sat_bAnd, sat_bAnd]
  refine ⟨fun a => Nat.lt_irrefl a, fun a b c hab hbc => Nat.lt_trans hab hbc, fun a => ?_⟩
  rw [sat_bEx]
  exact ⟨a + 1, Nat.lt_succ_self a⟩

private theorem finWitnessBin_finValid : FinValidBin finWitnessBin := by
  intro M R hne hfin hsat
  rcases hne with ⟨m0⟩
  rcases hfin with ⟨instFM⟩
  rw [sat_bAnd, sat_bAnd] at hsat
  rcases hsat with ⟨hirr, htr, hser⟩
  have hser' : ∀ x : M, ∃ y : M, R x y := fun x => (sat_bEx M R (.rel 1 0) _).mp (hser x)
  choose nxt hnxt using hser'
  let f : ℕ → M := fun n => Nat.rec m0 (fun _ acc => nxt acc) n
  have hstep : ∀ n : ℕ, R (f n) (f (n + 1)) := fun n => hnxt (f n)
  have hchain : ∀ i j : ℕ, i < j → R (f i) (f j) := by
    intro i j hij
    induction j with
    | zero => omega
    | succ k ih =>
      by_cases hik : i = k
      · subst hik
        exact hstep i
      · exact htr (f i) (f k) (f (k + 1)) (ih (by omega)) (hstep k)
  have hinj : Function.Injective f := by
    intro i j hij
    rcases lt_trichotomy i j with h | h | h
    · exact absurd (hij ▸ hchain i j h) (hirr (f j))
    · exact h
    · exact absurd (hij ▸ hchain j i h) (hirr (f j))
  have hle := Fintype.card_le_of_injective
    (fun i : Fin (Fintype.card M + 1) => f i.val)
    (fun _ _ hij => Fin.ext (hinj hij))
  simp at hle
  omega

end OMA.P_mo_52626

theorem OMA.solution : type_of% @OMA.S_mo_52626.main :=
  ⟨OMA.P_mo_52626.reduction_2ER,
   OMA.P_mo_52626.reduction_2LO,
   ⟨fun _ h1 h2 =>
      ⟨fun φ hφ => h1 (trans2ER φ) ((OMA.P_mo_52626.reduction_2ER φ).1.mp hφ),
       fun φ hφ => (OMA.P_mo_52626.reduction_2ER φ).2.mpr (h2 (trans2ER φ) hφ)⟩,
    fun _ h1 h2 =>
      ⟨fun φ hφ => h1 (trans2LO φ) ((OMA.P_mo_52626.reduction_2LO φ).1.mp hφ),
       fun φ hφ => (OMA.P_mo_52626.reduction_2LO φ).2.mpr (h2 (trans2LO φ) hφ)⟩⟩,
   ⟨fun _ h M R hne _ => h M R hne,
    fun _ h M E1 E2 hm _ => h M E1 E2 hm,
    fun _ h M le1 le2 hm _ => h M le1 le2 hm,
    ⟨OMA.P_mo_52626.finWitnessBin_finValid, OMA.P_mo_52626.finWitnessBin_not_valid⟩,
    ⟨(OMA.P_mo_52626.reduction_2ER finWitnessBin).2.mp OMA.P_mo_52626.finWitnessBin_finValid,
     fun h => OMA.P_mo_52626.finWitnessBin_not_valid
       ((OMA.P_mo_52626.reduction_2ER finWitnessBin).1.mpr h)⟩,
    ⟨(OMA.P_mo_52626.reduction_2LO finWitnessBin).2.mp OMA.P_mo_52626.finWitnessBin_finValid,
     fun h => OMA.P_mo_52626.finWitnessBin_not_valid
       ((OMA.P_mo_52626.reduction_2LO finWitnessBin).1.mpr h)⟩⟩⟩
