import Mathlib.Data.Fintype.Basic

namespace OMA.S_mo_56728

/-- Formulas of 3-variable first-order logic without equality over a single binary predicate `R`. -/
inductive FO3Bin : Type
  | rel (u v : Fin 3)
  | not (φ : FO3Bin)
  | and (φ ψ : FO3Bin)
  | ex (v : Fin 3) (φ : FO3Bin)

/-- Formulas of 3-variable first-order logic without equality over one binary predicate `E`
and countably many unary predicates `P_k` (`k : ℕ`). -/
inductive FO3BinUn : Type
  | rel (u v : Fin 3)
  | un (k : ℕ) (u : Fin 3)
  | not (φ : FO3BinUn)
  | and (φ ψ : FO3BinUn)
  | ex (v : Fin 3) (φ : FO3BinUn)

/-- Tarskian satisfaction for `FO3Bin` on a domain `A` with binary relation `R`. -/
def evalBin {A : Type*} (R : A → A → Prop) : (Fin 3 → A) → FO3Bin → Prop
  | ρ, .rel u v => R (ρ u) (ρ v)
  | ρ, .not φ => ¬ evalBin R ρ φ
  | ρ, .and φ ψ => evalBin R ρ φ ∧ evalBin R ρ ψ
  | ρ, .ex v φ => ∃ a : A, evalBin R (Function.update ρ v a) φ

/-- Tarskian satisfaction for `FO3BinUn` on a domain `A` with binary relation `E`
and unary relations `P : ℕ → A → Prop`. -/
def evalBinUn {A : Type*} (E : A → A → Prop) (P : ℕ → A → Prop) : (Fin 3 → A) → FO3BinUn → Prop
  | ρ, .rel u v => E (ρ u) (ρ v)
  | ρ, .un k u => P k (ρ u)
  | ρ, .not φ => ¬ evalBinUn E P ρ φ
  | ρ, .and φ ψ => evalBinUn E P ρ φ ∧ evalBinUn E P ρ ψ
  | ρ, .ex v φ => ∃ a : A, evalBinUn E P (Function.update ρ v a) φ

/-- Satisfiability of an `FO3Bin` formula in some nonempty structure. -/
def SatBin (φ : FO3Bin) : Prop :=
  ∃ (A : Type) (_ : Nonempty A) (R : A → A → Prop) (ρ : Fin 3 → A), evalBin R ρ φ

/-- Satisfiability of an `FO3BinUn` formula in some nonempty structure. -/
def SatBinUn (φ : FO3BinUn) : Prop :=
  ∃ (A : Type) (_ : Nonempty A) (E : A → A → Prop) (P : ℕ → A → Prop) (ρ : Fin 3 → A),
    evalBinUn E P ρ φ

/-- Finite satisfiability of an `FO3Bin` formula in some nonempty finite structure. -/
def FinSatBin (φ : FO3Bin) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (_ : Nonempty A) (R : A → A → Prop) (ρ : Fin 3 → A),
    evalBin R ρ φ

/-- Finite satisfiability of an `FO3BinUn` formula in some nonempty finite structure. -/
def FinSatBinUn (φ : FO3BinUn) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (_ : Nonempty A) (E : A → A → Prop) (P : ℕ → A → Prop)
    (ρ : Fin 3 → A), evalBinUn E P ρ φ

/-- Validity of an `FO3Bin` formula across all nonempty structures and assignments. -/
def ValidBin (φ : FO3Bin) : Prop :=
  ∀ (A : Type) [Nonempty A] (R : A → A → Prop) (ρ : Fin 3 → A), evalBin R ρ φ

/-- Validity of an `FO3BinUn` formula across all nonempty structures and assignments. -/
def ValidBinUn (φ : FO3BinUn) : Prop :=
  ∀ (A : Type) [Nonempty A] (E : A → A → Prop) (P : ℕ → A → Prop) (ρ : Fin 3 → A),
    evalBinUn E P ρ φ

/-- A variable distinct from `u` in `Fin 3`. -/
def otherVar (u : Fin 3) : Fin 3 :=
  ⟨(u.1 + 1) % 3, Nat.mod_lt _ (by omega)⟩

/-- A third variable in `Fin 3` distinct from both `u` and `v`. -/
def thirdVar (u v : Fin 3) : Fin 3 :=
  if u ≠ 0 ∧ v ≠ 0 then 0 else if u ≠ 1 ∧ v ≠ 1 then 1 else 2

/-- Two-variable `FO3Bin` formula expressing that from `u` there is a directed `R`-path of
`n` steps through non-self-looped vertices ending at a non-self-looped sink. -/
def tailFormula : ℕ → Fin 3 → Fin 3 → FO3Bin
  | 0, u, v => .and (.not (.rel u u)) (.not (.ex v (.rel u v)))
  | n + 1, u, v => .ex v (.and (.not (.rel v v)) (.and (.rel u v) (tailFormula n v u)))

/-- Three-variable `FO3Bin` formula defining the encoded binary relation `E(u, v)` via a
non-self-looped intermediate witness vertex. -/
def edgeFormula (u v : Fin 3) : FO3Bin :=
  let w := thirdVar u v
  .ex w (.and (.not (.rel w w)) (.and (.rel u w) (.rel w v)))

/-- Relativized translation from `FO3BinUn` into `FO3Bin` (3 variables, no equality),
encoding the domain by self-loops `R(x, x)`, `E` by length-2 paths through non-self-looped
witnesses, and each unary predicate `P_k` by a directed tail of length `k + 2` to a sink. -/
def transInner : FO3BinUn → FO3Bin
  | .rel u v => edgeFormula u v
  | .un k u => tailFormula (k + 2) u (otherVar u)
  | .not φ => .not (transInner φ)
  | .and φ ψ => .and (transInner φ) (transInner ψ)
  | .ex v φ => .ex v (.and (.rel v v) (transInner φ))

/-- Explicit satisfiability-preserving reduction from `FO3BinUn` to `FO3Bin`. -/
def translateSat (φ : FO3BinUn) : FO3Bin :=
  .and (.rel 0 0) (.and (.rel 1 1) (.and (.rel 2 2) (transInner φ)))

/-- Explicit validity-preserving reduction from `FO3BinUn` to `FO3Bin`. -/
def translateValid (φ : FO3BinUn) : FO3Bin :=
  .not (translateSat (.not φ))

/-- Direct embedding of `FO3Bin` into `FO3BinUn` (ignoring unary predicates). -/
def embedBin : FO3Bin → FO3BinUn
  | .rel u v => .rel u v
  | .not φ => .not (embedBin φ)
  | .and φ ψ => .and (embedBin φ) (embedBin ψ)
  | .ex v φ => .ex v (embedBin φ)

/-- Eliminating countably many unary predicates in 3-variable first-order logic without equality:
1. `translateSat : FO3BinUn → FO3Bin` is an exact many-one reduction for satisfiability.
2. `translateSat : FO3BinUn → FO3Bin` is simultaneously an exact many-one reduction for finite
   satisfiability (preserving Trakhtenbrot's finite-model decision problem).
3. `translateValid : FO3BinUn → FO3Bin` is an exact many-one reduction for validity.
4. `embedBin : FO3Bin → FO3BinUn` gives the converse embedding for all three decision problems,
   establishing exact mutual reducibility between `FO^3({R})` and `FO^3({E, P_0, P_1, ...})`
   without equality; hence `FO^3` with a single binary predicate and no equality is undecidable
   (matching `FO^3` with one binary and countably many unary predicates). -/
theorem main :
    (∀ φ : FO3BinUn, SatBinUn φ ↔ SatBin (translateSat φ)) ∧
    (∀ φ : FO3BinUn, FinSatBinUn φ ↔ FinSatBin (translateSat φ)) ∧
    (∀ φ : FO3BinUn, ValidBinUn φ ↔ ValidBin (translateValid φ)) ∧
    (∀ ψ : FO3Bin,
      (SatBin ψ ↔ SatBinUn (embedBin ψ)) ∧
      (FinSatBin ψ ↔ FinSatBinUn (embedBin ψ)) ∧
      (ValidBin ψ ↔ ValidBinUn (embedBin ψ))) := by
  sorry

end OMA.S_mo_56728
