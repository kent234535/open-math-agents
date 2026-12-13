import Mathlib.Data.Nat.Pairing

/-!
# MathOverflow 36812: Constructing Hard Inputs for the Complement of Bounded Halting

Original question:
Suppose that for any deterministic Turing machine `M` accepting
`coBHP = { ⟨N, x, 1^t⟩ | nondeterministic TM N does not halt on input x within t steps }`,
there exists some non-halting `⟨N', x'⟩` such that `f(t) = T_M(N', x', 1^t)` is not bounded
by any polynomial in `t`. Given `M`, can `⟨N', x'⟩` be constructed by a polynomial-time
deterministic Turing machine?

Answer (Negative):
No. Even without the polynomial-time restriction, no total computable deterministic machine
`CONSTRUCT` can produce such a hard non-halting pair `⟨N', x'⟩` from the code of `M`.
By Kleene's Recursion Theorem, given any decider `M` for `coBHP` and any such constructor `C`,
one builds a self-referential decider `M'` that on input `⟨N, x, 1^t⟩` first computes
`⟨N', x'⟩ = C(M')`, immediately accepts in constant (hence polynomial in `t`) time when
`(N, x) = (N', x')`, and otherwise simulates `M(N, x, 1^t)`. Because `C(M')` is guaranteed
to be non-halting, `M'` still decides `coBHP` while running in `O(1)` time on its own
allegedly hard input `⟨N', x', 1^t⟩`, a contradiction.
-/

namespace OMA.S_mo_36812

/-- Tape head movement direction for a 1-tape nondeterministic Turing machine. -/
inductive Dir where
  | left
  | stay
  | right
  deriving DecidableEq

/-- A 1-tape nondeterministic Turing machine over the binary tape alphabet `{false, true}`
(with `false` as the blank symbol). -/
structure NTM where
  startState : Nat
  haltState : Nat
  trans : Nat → Bool → List (Nat × Bool × Dir)

/-- Tape-zipper configuration of an NTM: `left` stores cells strictly to the left of the head
in reverse order (head-adjacent first), `curr` is the scanned symbol, and `right` stores cells
strictly to the right of the head. -/
structure NTMConfig where
  state : Nat
  left : List Bool
  curr : Bool
  right : List Bool

/-- Initial configuration of `N` on binary input string `x`. -/
def initConfig (N : NTM) (x : List Bool) : NTMConfig :=
  { state := N.startState
    left := []
    curr := x.headD false
    right := x.tail }

/-- Write symbol `w` at the current cell and move the tape head in direction `d`. -/
def moveTape (left : List Bool) (w : Bool) (right : List Bool) :
    Dir → List Bool × Bool × List Bool
  | Dir.left =>
      match left with
      | [] => ([], false, w :: right)
      | l :: ls => (ls, l, w :: right)
  | Dir.stay => (left, w, right)
  | Dir.right =>
      match right with
      | [] => (w :: left, false, [])
      | r :: rs => (w :: left, r, rs)

/-- Single nondeterministic transition step from configuration `c` in machine `N`.
Halted configurations remain halted. -/
def stepConfig (N : NTM) (c : NTMConfig) : List NTMConfig :=
  if c.state = N.haltState then
    [c]
  else
    (N.trans c.state c.curr).map fun entry =>
      let q' := entry.1
      let w := entry.2.1
      let d := entry.2.2
      let moved := moveTape c.left w c.right d
      { state := q', left := moved.1, curr := moved.2.1, right := moved.2.2 }

/-- All configurations reachable from `cs` in `t` steps of `N`. -/
def reachNTM (N : NTM) : Nat → List NTMConfig → List NTMConfig
  | 0, cs => cs
  | t + 1, cs => reachNTM N t (cs.flatMap (stepConfig N))

/-- Nondeterministic Turing machine `N` halts on input `x` within `t` steps. -/
def HaltsWithin (N : NTM) (x : List Bool) (t : Nat) : Prop :=
  ∃ c ∈ reachNTM N t [initConfig N x], c.state = N.haltState

/-- Nondeterministic Turing machine `N` never halts on input `x`. -/
def NonHalting (N : NTM) (x : List Bool) : Prop :=
  ∀ t : Nat, ¬ HaltsWithin N x t

/-- The complement of bounded halting: `⟨N, x, 1^t⟩ ∈ coBHP` iff `N` does not halt on `x`
within `t` steps. -/
def coBHP (N : NTM) (x : List Bool) (t : Nat) : Prop :=
  ¬ HaltsWithin N x t

/-- Decode a natural number into a finite binary input string. -/
def decodeBits : Nat → List Bool
  | 0 => []
  | n + 1 =>
      let p := Nat.unpair n
      (p.1 % 2 = 1) :: decodeBits p.2
termination_by n => n
decreasing_by
  exact Nat.lt_succ_of_le (Nat.unpair_right_le n)

/-- Decode a natural number into a tape movement direction. -/
def decodeDir (n : Nat) : Dir :=
  match n % 3 with
  | 0 => Dir.left
  | 1 => Dir.stay
  | _ => Dir.right

/-- Decode a natural number into a finite list of NTM transitions. -/
def decodeTransList : Nat → List (Nat × Bool × Dir)
  | 0 => []
  | n + 1 =>
      let p := Nat.unpair n
      let q := Nat.unpair p.1
      let r := Nat.unpair q.2
      (q.1, r.1 % 2 = 1, decodeDir r.2) :: decodeTransList p.2
termination_by n => n
decreasing_by
  exact Nat.lt_succ_of_le (Nat.unpair_right_le n)

/-- Retrieve the `k`-th entry of a Cantor-paired natural number list (defaulting to `0`). -/
def decodeNth : Nat → Nat → Nat
  | _, 0 => 0
  | 0, n + 1 => (Nat.unpair n).1
  | k + 1, n + 1 => decodeNth k (Nat.unpair n).2

/-- Canonical decoding of a natural number code into a 1-tape NTM. -/
def decodeNTM (code : Nat) : NTM :=
  let p := Nat.unpair code
  let q := Nat.unpair p.2
  { startState := p.1
    haltState := q.1
    trans := fun s b =>
      decodeTransList (decodeNth (2 * s + if b then 1 else 0) q.2) }

/-- Concrete Turing-complete deterministic programming language with explicit step counting. -/
inductive Prog where
  | zero : Prog
  | succ : Prog
  | id : Prog
  | fst : Prog
  | snd : Prog
  | eq : Prog
  | const : Nat → Prog
  | pair : Prog → Prog → Prog
  | comp : Prog → Prog → Prog
  | ite : Prog → Prog → Prog → Prog
  | loop : Prog → Prog
  deriving DecidableEq

/-- Fuel-bounded deterministic evaluator returning `some (output, stepsUsed)` on halting. -/
def evalSteps : Nat → Prog → Nat → Option (Nat × Nat)
  | 0, _, _ => none
  | _ + 1, Prog.zero, _ => some (0, 1)
  | _ + 1, Prog.succ, x => some (x + 1, 1)
  | _ + 1, Prog.id, x => some (x, 1)
  | _ + 1, Prog.fst, x => some ((Nat.unpair x).1, 1)
  | _ + 1, Prog.snd, x => some ((Nat.unpair x).2, 1)
  | _ + 1, Prog.eq, x =>
      let p := Nat.unpair x
      some (if p.1 = p.2 then 0 else 1, 1)
  | _ + 1, Prog.const n, _ => some (n, 1)
  | fuel + 1, Prog.pair p q, x =>
      match evalSteps fuel p x with
      | none => none
      | some (vp, sp) =>
          match evalSteps fuel q x with
          | none => none
          | some (vq, sq) => some (Nat.pair vp vq, sp + sq + 1)
  | fuel + 1, Prog.comp f g, x =>
      match evalSteps fuel g x with
      | none => none
      | some (vg, sg) =>
          match evalSteps fuel f vg with
          | none => none
          | some (vf, sf) => some (vf, sg + sf + 1)
  | fuel + 1, Prog.ite c t e, x =>
      match evalSteps fuel c x with
      | none => none
      | some (vc, sc) =>
          if vc = 0 then
            match evalSteps fuel t x with
            | none => none
            | some (vt, st) => some (vt, sc + st + 1)
          else
            match evalSteps fuel e x with
            | none => none
            | some (ve, se) => some (ve, sc + se + 1)
  | fuel + 1, Prog.loop body, x =>
      match evalSteps fuel body x with
      | none => none
      | some (v, sb) =>
          let p := Nat.unpair v
          if p.1 = 0 then
            some (p.2, sb + 1)
          else
            match evalSteps fuel (Prog.loop body) p.2 with
            | none => none
            | some (v', sl) => some (v', sb + sl + 1)

/-- Explicit Gödel numbering of deterministic programs `Prog → Nat`. -/
def encodeProg : Prog → Nat
  | Prog.zero => 0
  | Prog.succ => 1
  | Prog.id => 2
  | Prog.fst => 3
  | Prog.snd => 4
  | Prog.eq => 5
  | Prog.const k => Nat.pair 6 k + 6
  | Prog.pair p q => Nat.pair 7 (Nat.pair (encodeProg p) (encodeProg q)) + 6
  | Prog.comp f g => Nat.pair 8 (Nat.pair (encodeProg f) (encodeProg g)) + 6
  | Prog.ite c t e =>
      Nat.pair 9 (Nat.pair (encodeProg c) (Nat.pair (encodeProg t) (encodeProg e))) + 6
  | Prog.loop b => Nat.pair 10 (encodeProg b) + 6

/-- Explicit decoding `Nat → Prog`, left inverse to `encodeProg`. -/
def decodeProg (n : Nat) : Prog :=
  if n < 6 then
    match n with
    | 0 => Prog.zero
    | 1 => Prog.succ
    | 2 => Prog.id
    | 3 => Prog.fst
    | 4 => Prog.snd
    | _ => Prog.eq
  else
    let m := n - 6
    let u := Nat.unpair m
    match u.1 with
    | 6 => Prog.const u.2
    | 7 =>
        let pq := Nat.unpair u.2
        Prog.pair (decodeProg pq.1) (decodeProg pq.2)
    | 8 =>
        let fg := Nat.unpair u.2
        Prog.comp (decodeProg fg.1) (decodeProg fg.2)
    | 9 =>
        let c_te := Nat.unpair u.2
        let te := Nat.unpair c_te.2
        Prog.ite (decodeProg c_te.1) (decodeProg te.1) (decodeProg te.2)
    | 10 => Prog.loop (decodeProg u.2)
    | _ => Prog.zero
termination_by n
decreasing_by
  all_goals
    have hm : n - 6 < n := by omega
  · exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.unpair_left_le _) (Nat.unpair_right_le _)) hm
  · exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.unpair_right_le _) (Nat.unpair_right_le _)) hm
  · exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.unpair_left_le _) (Nat.unpair_right_le _)) hm
  · exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.unpair_right_le _) (Nat.unpair_right_le _)) hm
  · exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.unpair_left_le _) (Nat.unpair_right_le _)) hm
  · exact Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.le_trans (Nat.unpair_left_le _) (Nat.unpair_right_le _))
        (Nat.unpair_right_le _)) hm
  · exact Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.le_trans (Nat.unpair_right_le _) (Nat.unpair_right_le _))
        (Nat.unpair_right_le _)) hm
  · exact Nat.lt_of_le_of_lt (Nat.unpair_right_le _) hm

/-- Program code `e` halts on input `x` with output `y` in exactly `s` steps. -/
def Computes (e x y s : Nat) : Prop :=
  ∃ fuel : Nat, evalSteps fuel (decodeProg e) x = some (y, s)

/-- Program code `m` decides `coBHP` on every encoded triple `⟨N, x, 1^t⟩`. -/
def DecidesCoBHP (m : Nat) : Prop :=
  ∀ n x t : Nat,
    ∃ y s : Nat,
      Computes m (Nat.pair (Nat.pair n x) t) y s ∧
      (y = 1 ↔ coBHP (decodeNTM n) (decodeBits x) t) ∧
      (y = 0 ∨ y = 1)

/-- The step count `t ↦ T_m(N, x, 1^t)` of `m` on a fixed instance `(n, x)` is bounded
by a polynomial in `t`. -/
def PolyTimeOnInstance (m n x : Nat) : Prop :=
  ∃ c d : Nat, ∀ t : Nat,
    ∃ y s : Nat,
      Computes m (Nat.pair (Nat.pair n x) t) y s ∧
      s ≤ c * (t + 1) ^ d + c

/-- A deterministic program `c` is a hard-input constructor for `coBHP` if it maps every
program code `e` to an encoded non-halting pair `⟨N', x'⟩` such that whenever `e` decides
`coBHP`, the runtime `t ↦ T_e(N', x', 1^t)` is not bounded by any polynomial in `t`. -/
def IsHardInputConstructor (c : Nat) : Prop :=
  (∀ e : Nat, ∃ n x s : Nat,
      Computes c e (Nat.pair n x) s ∧
      NonHalting (decodeNTM n) (decodeBits x)) ∧
  (∀ m n x s : Nat,
      DecidesCoBHP m →
      Computes c m (Nat.pair n x) s →
      ¬ PolyTimeOnInstance m n x)

/-- A polynomial-time deterministic hard-input constructor for `coBHP`. -/
def IsPolyTimeHardInputConstructor (c : Nat) : Prop :=
  IsHardInputConstructor c ∧
  ∃ k d : Nat, ∀ e : Nat, ∃ y s : Nat,
    Computes c e y s ∧ s ≤ k * (e + 1) ^ d + k

/-- Main theorem (MathOverflow 36812):
1. Concrete Kleene Recursion Theorem with constant additive step overhead for `Prog`.
2. Non-vacuity of `coBHP`: both non-halting and halting NTM instances exist under `decodeNTM`.
3. Negative answer to MO 36812: given any deterministic decider `m` of `coBHP`, no computable
   hard-input constructor `c` exists, and in particular no polynomial-time deterministic
   hard-input constructor exists. -/
theorem main :
    (∀ g : Prog, ∃ e K : Nat,
        (∀ x y s : Nat,
          Computes (encodeProg g) (Nat.pair e x) y s → Computes e x y (s + K)) ∧
        (∀ x y s : Nat,
          Computes e x y s →
          ∃ s' : Nat, Computes (encodeProg g) (Nat.pair e x) y s' ∧ s = s' + K)) ∧
    (∃ n x : Nat, NonHalting (decodeNTM n) (decodeBits x)) ∧
    (∃ n x t : Nat, HaltsWithin (decodeNTM n) (decodeBits x) t) ∧
    (∀ m : Nat, DecidesCoBHP m → ¬ ∃ c : Nat, IsHardInputConstructor c) ∧
    (∀ m : Nat, DecidesCoBHP m → ¬ ∃ c : Nat, IsPolyTimeHardInputConstructor c) := by
  sorry

end OMA.S_mo_36812
