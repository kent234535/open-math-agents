import Mathlib

/-!
Source: https://mathoverflow.net/questions/470198

The reduction is from binary Shortest Common Superstring, proved NP-complete
by Gallant, Maier and Storer (1980), DOI 10.1016/0022-0000(80)90004-5.
Four guard letters force the four template endpoints. A marker of length
equal to the interior of a template occupies one template, leaving the other
for the binary words. The construction uses eight of the 26 letters.

The source length bound can first be capped at the sum of the word lengths,
since concatenating the words gives a common superstring of that length.
A zero bound is decided by checking whether every word is empty. For positive
bounds the construction emits each letter in polynomial time by replicating
the guard and marker letters and copying the input words. The theorem gives
the exact output length and the two directions of the decision equivalence.

The overwrite schedule is specified in reverse: each new placement must
agree with the target at coordinates untouched by all later placements.
An uncovered position retains its original character.
-/

namespace OMA.S_mo_470198

abbrev Letter := Fin 26
abbrev Bit := Fin 2

def letterAt (w : List Letter) (i : ℕ) : Letter := w[i]?.getD 7

def Span (s d : ℕ) : Set ℕ := {i | s ≤ i ∧ i < s + d}

inductive Erases (y : List Letter) (l : ℕ) (T : Finset (List Letter)) :
    Set ℕ → Prop
  | empty : Erases y l T ∅
  | place {M : Set ℕ} (hM : Erases y l T M) (s : ℕ) (t : List Letter)
      (ht : t ∈ T) (hlen : t.length = l) (hbound : s + l ≤ y.length)
      (hmatch : ∀ i ∈ Span s l, i ∉ M → letterAt y i = letterAt t (i - s)) :
      Erases y l T (M ∪ Span s l)

def Transforms (x y : List Letter) (l k : ℕ) : Prop :=
  x.length = y.length ∧ ∃ (T : Finset (List Letter)) (M : Set ℕ),
    T.card ≤ k ∧ Erases y l T M ∧
      ∀ i < y.length, letterAt x i ≠ letterAt y i → i ∈ M

def encode (w : List Bit) : List Letter :=
  w.map fun a => ⟨a.val, by omega⟩

def Occurs {α : Type} (w v : List α) : Prop :=
  ∃ s, s + w.length ≤ v.length ∧ ∀ i < w.length, v[s + i]? = w[i]?

def HasSuperstring (words : List (List Bit)) (r : ℕ) : Prop :=
  ∃ v : List Bit, v.length ≤ r ∧ ∀ w ∈ words, Occurs w v

def anchor (r : ℕ) : List Letter := [2] ++ List.replicate r 6 ++ [3]

def cell (r : ℕ) (w : List Bit) : List Letter :=
  anchor r ++ List.replicate (r + 2) 3 ++ encode w ++
    List.replicate (r + 2) 2 ++ anchor r

def target (words : List (List Bit)) (r : ℕ) : List Letter :=
  (List.replicate (r + 2) 4 ++ anchor r) ++
    ([] :: words).flatMap (cell r) ++ (anchor r ++ List.replicate (r + 2) 5)

theorem main :
    ∀ (words : List (List Bit)) (r : ℕ), 0 < r →
      (HasSuperstring words r ↔
        Transforms (List.replicate (target words r).length 7) (target words r) (r + 2) 2) ∧
      (target words r).length = (words.length + 2) * (4 * (r + 2)) +
        (words.map List.length).sum := by sorry

end OMA.S_mo_470198
