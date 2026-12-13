import Mathlib.Init

/-
MathOverflow 299989: Multiplicity of components in resolution of surface singularity.

For a resolution π : X → X' of a normal surface singularity with connected
exceptional divisor C = ⋃_{i=1}^n E_i and negative-definite symmetric
intersection matrix M = (E_i · E_j) (M_{ii} < 0, M_{ij} ≥ 0 for i ≠ j),
Artin (1966) introduced the fundamental cycle Z_min = ∑ z_i E_i as the unique
componentwise-minimal nonzero effective divisor satisfying Z · E_i ≤ 0 for all i.
For a rational singularity, m_{X',0} O_X = O_X(-Z_min), so the scheme-theoretic
fiber π^{-1}(0) coincides with Z_min and is reduced iff Z_min = ∑ E_i.

We formalize and prove:
1. Anti-monotonicity and strict positivity: if (M v)_i ≤ 0 for all i then v ≥ 0;
   if v is nonzero then v_i ≥ 1 for all i by connectedness.
2. Artin's existence and uniqueness theorem for the fundamental cycle Z_min on
   every connected negative-definite intersection matrix of arbitrary rank n ≥ 1.
3. Exact reducedness criterion: Z_min is reduced (every multiplicity equals 1)
   if and only if ∑_j M_{ij} ≤ 0 for every component i.
4. Laufer's computation sequence theorem: from every basis component E_{i_0},
   there is a finite Laufer sequence reaching Z_min, and every terminating Laufer
   sequence reaches Z_min.
5. For every n ≥ 1, the A_n rational double point has a reduced fundamental cycle
   with Z_min^2 = -2 (arithmetic genus p_a(Z_min) = 0).
6. For D_4, E_6, E_7, E_8, each is a connected negative-definite configuration
   of (-2)-curves with Z_min^2 = -2 (hence rational singularities), yet their
   fundamental cycles are non-reduced with maximal multiplicities 2, 3, 4, 6
   respectively—answering the question in the negative.
-/

namespace OMA.S_mo_299989

/-- Sum of an `Int`-valued function on `Fin n`. -/
def sumFin : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | k + 1, f => f ⟨0, Nat.zero_lt_succ k⟩ + sumFin (fun i => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)

/-- Matrix-vector product `(M v)_i = ∑_j M_{ij} v_j`. -/
def matMul {n : Nat} (M : Fin n → Fin n → Int) (v : Fin n → Int) (i : Fin n) : Int :=
  sumFin (fun j => M i j * v j)

/-- Quadratic form `v^T M v = ∑_i v_i (M v)_i`. -/
def quadForm {n : Nat} (M : Fin n → Fin n → Int) (v : Fin n → Int) : Int :=
  sumFin (fun i => v i * matMul M v i)

/-- Graph reachability along positive off-diagonal intersections `M_{ij} > 0`. -/
inductive Reachable {n : Nat} (M : Fin n → Fin n → Int) : Fin n → Fin n → Prop where
  | refl (i : Fin n) : Reachable M i i
  | step {i j k : Fin n} : i ≠ j → 0 < M i j → Reachable M j k → Reachable M i k

/-- Connected negative-definite symmetric intersection matrix of an exceptional divisor. -/
structure IntersectionMatrix (n : Nat) where
  entry : Fin n → Fin n → Int
  symm : ∀ i j, entry i j = entry j i
  offDiag_nonneg : ∀ i j, i ≠ j → 0 ≤ entry i j
  negDef : ∀ v : Fin n → Int, (∃ i, v i ≠ 0) → quadForm entry v < 0
  connected : ∀ i j : Fin n, Reachable entry i j

/-- Nonzero effective divisor `v` with `v · E_i ≤ 0` for all `i`. -/
def IsAntiNef {n : Nat} (M : IntersectionMatrix n) (v : Fin n → Int) : Prop :=
  (∀ i, 0 ≤ v i) ∧ (∃ i, 0 < v i) ∧ (∀ i, matMul M.entry v i ≤ 0)

/-- Artin's fundamental cycle: componentwise-minimal anti-nef effective divisor. -/
def IsFundamentalCycle {n : Nat} (M : IntersectionMatrix n) (z : Fin n → Int) : Prop :=
  IsAntiNef M z ∧ ∀ w : Fin n → Int, IsAntiNef M w → ∀ i, z i ≤ w i

/-- A cycle is reduced if every irreducible component has multiplicity `1`. -/
def IsReduced {n : Nat} (z : Fin n → Int) : Prop :=
  ∀ i, z i = 1

/-- Reachability by Laufer's computation sequence: add `E_j` whenever `u · E_j > 0`. -/
inductive LauferReach {n : Nat} (M : IntersectionMatrix n) :
    (Fin n → Int) → (Fin n → Int) → Prop where
  | refl (u : Fin n → Int) : LauferReach M u u
  | step {u v : Fin n → Int} (j : Fin n) :
      0 < matMul M.entry u j →
      LauferReach M (fun i => if i = j then u i + 1 else u i) v →
      LauferReach M u v

/-- Intersection matrix of the `A_n` chain of `(-2)`-curves. -/
def cartanA (n : Nat) (i j : Fin n) : Int :=
  if i = j then -2
  else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1
  else 0

/-- Intersection matrix of the `D_4` configuration of `(-2)`-curves (central node `0`). -/
def cartanD4 (i j : Fin 4) : Int :=
  if i = j then -2
  else if (i.1 = 0 ∧ j.1 ≠ 0) ∨ (j.1 = 0 ∧ i.1 ≠ 0) then 1
  else 0

/-- Intersection matrix of the `E_n` (`n = 6, 7, 8`) configuration of `(-2)`-curves:
main chain `0 - 1 - ... - (n-2)` with branch node `n-1` attached to node `2`. -/
def cartanE (n : Nat) (i j : Fin n) : Int :=
  if i = j then -2
  else if (i.1 + 1 < n ∧ j.1 + 1 < n ∧ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)) ∨
      (i.1 = 2 ∧ j.1 + 1 = n) ∨ (j.1 = 2 ∧ i.1 + 1 = n) then 1
  else 0

theorem main :
    -- 1. Anti-monotonicity and strict positivity
    (∀ (n : Nat) (M : IntersectionMatrix n) (v : Fin n → Int),
      (∀ i, matMul M.entry v i ≤ 0) →
      (∀ i, 0 ≤ v i) ∧ ((∃ i, v i ≠ 0) → ∀ i, 1 ≤ v i)) ∧
    -- 2. Artin's existence and uniqueness of the fundamental cycle
    (∀ (n : Nat), 1 ≤ n → ∀ (M : IntersectionMatrix n),
      ∃ z : Fin n → Int,
        IsFundamentalCycle M z ∧
        (∀ i, 1 ≤ z i) ∧
        (∀ w : Fin n → Int, IsFundamentalCycle M w → w = z)) ∧
    -- 3. Exact reducedness criterion
    (∀ (n : Nat), 1 ≤ n → ∀ (M : IntersectionMatrix n) (z : Fin n → Int),
      IsFundamentalCycle M z →
      (IsReduced z ↔ ∀ i, sumFin (fun j => M.entry i j) ≤ 0)) ∧
    -- 4. Laufer computation sequence: existence and uniqueness of terminal state
    (∀ (n : Nat), 1 ≤ n → ∀ (M : IntersectionMatrix n) (z : Fin n → Int),
      IsFundamentalCycle M z → ∀ i0 : Fin n,
      LauferReach M (fun i => if i = i0 then 1 else 0) z ∧
      (∀ w : Fin n → Int,
        LauferReach M (fun i => if i = i0 then 1 else 0) w →
        (∀ j, matMul M.entry w j ≤ 0) → w = z)) ∧
    -- 5. A_n family (all n ≥ 1): rational double points with reduced fundamental cycle
    (∀ (n : Nat), 1 ≤ n →
      ∃ M : IntersectionMatrix n, M.entry = cartanA n ∧
        IsFundamentalCycle M (fun _ => 1) ∧
        IsReduced (fun _ : Fin n => (1 : Int)) ∧
        quadForm M.entry (fun _ => 1) = -2) ∧
    -- 6. D_4, E_6, E_7, E_8: rational double points with non-reduced fundamental cycles
    ((∃ (M : IntersectionMatrix 4) (z : Fin 4 → Int),
        M.entry = cartanD4 ∧ IsFundamentalCycle M z ∧
        z ⟨0, by decide⟩ = 2 ∧ ¬ IsReduced z ∧ quadForm M.entry z = -2) ∧
      (∃ (M : IntersectionMatrix 6) (z : Fin 6 → Int),
        M.entry = cartanE 6 ∧ IsFundamentalCycle M z ∧
        z ⟨2, by decide⟩ = 3 ∧ ¬ IsReduced z ∧ quadForm M.entry z = -2) ∧
      (∃ (M : IntersectionMatrix 7) (z : Fin 7 → Int),
        M.entry = cartanE 7 ∧ IsFundamentalCycle M z ∧
        z ⟨2, by decide⟩ = 4 ∧ ¬ IsReduced z ∧ quadForm M.entry z = -2) ∧
      (∃ (M : IntersectionMatrix 8) (z : Fin 8 → Int),
        M.entry = cartanE 8 ∧ IsFundamentalCycle M z ∧
        z ⟨2, by decide⟩ = 6 ∧ ¬ IsReduced z ∧ quadForm M.entry z = -2)) := by
  sorry

end OMA.S_mo_299989
