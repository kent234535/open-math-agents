import Mathlib.Logic.Basic

/-!
# Large Cardinals and Elementary Embeddings for Infinitary Languages (mo-289876)

Formalizes the dichotomy for `L_{κ,κ}`-elementary vs `L_{κ⁺,κ⁺}`-elementary embeddings
from MathOverflow 289876:
1. **Existence & No Extra Strength (`L_{κ,κ}`-elementarity via `κ`-complete ultrafilters)**:
   For any size predicate `IsSmall : Type → Prop` closed under `Bool` (so `L_{ω,ω} ⊆ L_{κ,κ}`)
   and any `IsSmall`-complete ultrafilter `U` on an index set `I`, Łoś's theorem holds for
   all `L_{κ,κ}`-formulas in the ultrapower `Ult A U`. Consequently, the diagonal embedding
   `j_U : A → Ult A U` is `L_{κ,κ}`-elementary (and `L_{ω,ω}`-elementary), showing that
   measurable cardinals already admit `L_{κ,κ}`-elementary embeddings with no additional strength.
2. **Impossibility of `L_{κ⁺,κ⁺}`-elementarity**:
   In the language of order `ordSig`, the `L_{κ⁺,ω}`-formula
   `∀ y, y < x → ⋁_{a < κ} y = a` holds at `(κ, id)` in `A` and fails at `(j κ, j)` in `B`
   whenever some `c : B` satisfies `ltB c (j κ)` and `∀ a, ltA a κ → c ≠ j a`.
-/

namespace OMA.S_mo_289876

/-- A relational signature with relation symbols indexed by their arity type `α`. -/
structure Signature where
  Rel : Type → Type

/-- An `L_{κ,κ}`-structure for `sig`, where `IsSmall` characterizes arities of size `< κ`. -/
structure InfStructure (sig : Signature) (IsSmall : Type → Prop) where
  dom : Type
  interp : ∀ {α : Type}, IsSmall α → sig.Rel α → (α → dom) → Prop

/-- Formulas of `L_{κ,κ}` over variable type `Var`, with `< κ`-conjunctions and `< κ`-quantifiers. -/
inductive InfFormula (sig : Signature) (IsSmall : Type → Prop) : Type → Type 1
  | rel {Var α : Type} (hα : IsSmall α) (r : sig.Rel α) (vars : α → Var) :
      InfFormula sig IsSmall Var
  | eq {Var : Type} (x y : Var) : InfFormula sig IsSmall Var
  | neg {Var : Type} (φ : InfFormula sig IsSmall Var) : InfFormula sig IsSmall Var
  | conj {Var ι : Type} (hι : IsSmall ι) (φ : ι → InfFormula sig IsSmall Var) :
      InfFormula sig IsSmall Var
  | ex {Var ι : Type} (hι : IsSmall ι) (φ : InfFormula sig IsSmall (ι ⊕ Var)) :
      InfFormula sig IsSmall Var

/-- Tarski satisfaction `M, env ⊨ φ` for `L_{κ,κ}`-formulas. -/
def evalInf {sig : Signature} {IsSmall : Type → Prop} (M : InfStructure sig IsSmall) :
    ∀ {Var : Type}, InfFormula sig IsSmall Var → (Var → M.dom) → Prop
  | _, .rel hα r vars, env => M.interp hα r (fun a => env (vars a))
  | _, .eq x y, env => env x = env y
  | _, .neg φ, env => ¬ evalInf M φ env
  | _, .conj _ φ, env => ∀ i, evalInf M (φ i) env
  | _, .ex _ φ, env => ∃ vals : _ → M.dom, evalInf M φ (Sum.elim vals env)

/-- An `IsSmall`-complete ultrafilter on `I` (modeling a `κ`-complete ultrafilter). -/
structure SmallCompleteUltrafilter (I : Type) (IsSmall : Type → Prop) where
  U : (I → Prop) → Prop
  univ : U (fun _ => True)
  empty : ¬ U (fun _ => False)
  upward : ∀ {P Q : I → Prop}, (∀ i, P i → Q i) → U P → U Q
  inter_small : ∀ {ι : Type}, IsSmall ι → ∀ (F : ι → I → Prop),
    (∀ a, U (F a)) → U (fun i => ∀ a, F a i)
  ultra : ∀ P : I → Prop, U P ∨ U (fun i => ¬ P i)

/-- Ultrafilter equivalence on `I → A`: `f ~ g` iff `{i | f i = g i} ∈ U`. -/
def ultEquiv {I A : Type} {IsSmall : Type → Prop}
    (U : SmallCompleteUltrafilter I IsSmall) (f g : I → A) : Prop :=
  U.U (fun i => f i = g i)

/-- Setoid on `I → A` induced by an `IsSmall`-complete ultrafilter (when `IsSmall Bool`). -/
def ultSetoid (I A : Type) {IsSmall : Type → Prop} (hBool : IsSmall Bool)
    (U : SmallCompleteUltrafilter I IsSmall) : Setoid (I → A) where
  r := ultEquiv U
  iseqv :=
    { refl := fun _ => U.upward (fun _ _ => rfl) U.univ
      symm := fun h => U.upward (fun _ hi => hi.symm) h
      trans := fun {f g h} hfg hgh =>
        let F : Bool → I → Prop := fun b i => if b then f i = g i else g i = h i
        have hF : ∀ b, U.U (F b) := fun b => by cases b <;> assumption
        U.upward (fun i hi => (hi true).trans (hi false)) (U.inter_small hBool F hF) }

/-- Ultrapower structure `A^I / U` for `L_{κ,κ}`. -/
def ultStructure {sig : Signature} {I : Type} {IsSmall : Type → Prop}
    (hBool : IsSmall Bool) (A : InfStructure sig IsSmall)
    (U : SmallCompleteUltrafilter I IsSmall) : InfStructure sig IsSmall where
  dom := Quotient (ultSetoid I A.dom hBool U)
  interp {α} hα r args :=
    ∃ f : α → I → A.dom,
      (∀ a : α, Quotient.mk (ultSetoid I A.dom hBool U) (f a) = args a) ∧
      U.U (fun i => A.interp hα r (fun a => f a i))

/-- Diagonal embedding `j_U : A → A^I / U`. -/
def ultDiag {I A : Type} {IsSmall : Type → Prop} (hBool : IsSmall Bool)
    (U : SmallCompleteUltrafilter I IsSmall) (x : A) :
    Quotient (ultSetoid I A hBool U) :=
  Quotient.mk (ultSetoid I A hBool U) (fun _ => x)

/-- Binary order relation symbol for the language of ordinals/orders. -/
inductive OrdRel : Type → Type
  | lt : OrdRel Bool

/-- Signature with a single binary order relation `<`. -/
def ordSig : Signature := ⟨OrdRel⟩

/-- Order structure on `A` from a binary relation `ltA : A → A → Prop`. -/
def ordStructure {IsSmall : Type → Prop} (A : Type) (ltA : A → A → Prop) :
    InfStructure ordSig IsSmall where
  dom := A
  interp _ r args := match r with | .lt => ltA (args true) (args false)

/-- The `L_{κ⁺,ω}`-formula `∀ y, y < x → ⋁_{a : ι} y = a` expressing that every
predecessor of `x` lies in the `ι`-indexed family. -/
def boundedPredFormula {IsSmall : Type → Prop} (hUnit : IsSmall Unit) (hBool : IsSmall Bool)
    {ι : Type} (hι : IsSmall ι) : InfFormula ordSig IsSmall (Unit ⊕ ι) :=
  .neg (.ex hUnit (.conj hBool fun b =>
    if b then
      .rel hBool .lt (fun p => if p then Sum.inl () else Sum.inr (Sum.inl ()))
    else
      .conj hι (fun a => .neg (.eq (Sum.inl ()) (Sum.inr (Sum.inr a))))))

/-- Łoś's theorem for `L_{κ,κ}` and impossibility of `L_{κ⁺,κ⁺}`-elementarity above `crit(j)`. -/
theorem main :
    (∀ {sig : Signature} {I : Type} {IsSmall : Type → Prop} (hBool : IsSmall Bool)
      (A : InfStructure sig IsSmall) (U : SmallCompleteUltrafilter I IsSmall)
      {Var : Type} (φ : InfFormula sig IsSmall Var) (env : Var → I → A.dom),
      evalInf (ultStructure hBool A U) φ (fun v => Quotient.mk (ultSetoid I A.dom hBool U) (env v)) ↔
      U.U (fun i => evalInf A φ (fun v => env v i))) ∧
    (∀ {sig : Signature} {I : Type} {IsSmall : Type → Prop} (hBool : IsSmall Bool)
      (A : InfStructure sig IsSmall) (U : SmallCompleteUltrafilter I IsSmall)
      {Var : Type} (φ : InfFormula sig IsSmall Var) (env : Var → A.dom),
      evalInf (ultStructure hBool A U) φ (fun v => ultDiag hBool U (env v)) ↔
      evalInf A φ env) ∧
    (∀ {A B : Type} {IsSmallPlus : Type → Prop}
      (hUnit : IsSmallPlus Unit) (hBool : IsSmallPlus Bool)
      (ltA : A → A → Prop) (ltB : B → B → Prop) (j : A → B) (κ : A)
      (hκ : IsSmallPlus {a : A // ltA a κ}),
      (∃ c : B, ltB c (j κ) ∧ ∀ a : A, ltA a κ → c ≠ j a) →
      evalInf (ordStructure A ltA) (boundedPredFormula hUnit hBool hκ)
        (Sum.elim (fun _ => κ) Subtype.val) ∧
      ¬ evalInf (ordStructure B ltB) (boundedPredFormula hUnit hBool hκ)
        (Sum.elim (fun _ => j κ) (fun a => j a.1))) := by
  sorry

end OMA.S_mo_289876
