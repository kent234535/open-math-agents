import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Zariski's Blow-up Reachability of Divisorial Valuations (MathOverflow 195801)

Formalization of MathOverflow 195801:
https://mathoverflow.net/questions/195801/how-can-every-divisor-be-reached-by-a-sequence-of-blow-ups

Let $K$ be a field, $(R, \mathfrak{m}_R)$ a discrete valuation subring of $K$ (for an exceptional
divisor $E$ of a birational morphism $\phi : Y \to X$, one takes $R = \mathcal{O}_{Y, E}$), and
$A \subseteq R$ an affine model of $X$ with $\operatorname{Frac}(A) = K$.
The center of $R$ on $\operatorname{Spec} A$ is $\mathfrak{p} = \mathfrak{m}_R \cap A$, with local
ring $\mathcal{O}_{X, x} = A_{\mathfrak{p}} \subseteq R$. One blow-up step at the center
$\mathfrak{p}$ picks a nonzero $a \in \mathfrak{p}$ of minimal valuation (so $\mathfrak{p}/a \subseteq R$)
and replaces $A$ by the affine chart $A_1 = A[\mathfrak{p}/a] \subseteq R$ containing the new center
of $R$.

1. **Existence & Birational Domination of Blow-up Steps**:
   Whenever the center $\mathfrak{p}$ contains a nonzero element, a blow-up step $A \to A_1$ exists;
   every blow-up step satisfies $A \le A_1 \le R$ and $A_{\mathfrak{p}} \le (A_1)_{\mathfrak{p}_1} \le R$.
2. **Single-Element & Finite-Set Reachability**:
   For every $x \in R$ (and hence for every finite subset $S \subseteq R$), a finite sequence of
   blow-ups of the center of $R$ yields an affine model $A'$ with $x \in A'_{\mathfrak{p}'}$
   (resp. $S \subseteq A'_{\mathfrak{p}'}$).
3. **Zariski's Lemma 2.45 for Exceptional Divisors**:
   If $\operatorname{Spec} B \subseteq Y$ is an affine chart of a finite-type birational model
   $Y \to X$ meeting the generic point of $E$ (so $A \le B \le R$, $B = A[S]$ is finitely generated
   over $A$, and $B_{\mathfrak{m}_R \cap B} = R = \mathcal{O}_{Y, E}$), then a finite sequence of
   blow-ups of the center of $R$ reaches an affine model $A'$ whose local ring at the center of $R$
   equals $R = \mathcal{O}_{Y, E}$.
-/

namespace OMA.S_mo_195801

/-- The center $\mathfrak{p} = \mathfrak{m}_R \cap A$ of a valuation subring $R$ of $K$ on an
affine model $A \subseteq K$. -/
def center {K : Type*} [Field K] (R : ValuationSubring K) (A : Subring K) : Set K :=
  {a : K | a ∈ A ∧ ∃ ha : a ∈ R, (⟨a, ha⟩ : R) ∈ IsLocalRing.maximalIdeal R}

/-- The local ring $A_{\mathfrak{p}} \subseteq K$ of an affine model $A$ at the center
$\mathfrak{p} = \mathfrak{m}_R \cap A$ of $R$. -/
def localRingAt {K : Type*} [Field K] (R : ValuationSubring K) (A : Subring K) : Subring K :=
  Subring.closure {q : K | ∃ b c : K, b ∈ A ∧ c ∈ A ∧ c ∉ center R A ∧ q = b / c}

/-- One blow-up step $A \to A'$ at the center $\mathfrak{p} = \mathfrak{m}_R \cap A$: choosing a
nonzero element $a \in \mathfrak{p}$ of minimal valuation (so $\mathfrak{p}/a \subseteq R$) and
passing to the affine chart $A' = A[\mathfrak{p}/a]$. -/
def IsBlowupStep {K : Type*} [Field K] (R : ValuationSubring K) (A A' : Subring K) : Prop :=
  ∃ a : K, a ∈ center R A ∧ a ≠ 0 ∧
    (∀ b : K, b ∈ center R A → b / a ∈ R) ∧
    A' = Subring.closure ((A : Set K) ∪ {q : K | ∃ b : K, b ∈ center R A ∧ q = b / a})

/-- Main theorem for MathOverflow 195801 (Zariski's Lemma 2.45 and its application to exceptional
divisors):
For any field $K$, discrete valuation subring $R$ of $K$, and birational affine model
$A \le R$ with $\operatorname{Frac}(A) = K$:
1. Whenever $\mathfrak{m}_R \cap A$ has a nonzero element, a blow-up step $A \to A'$ exists; every
   blow-up step preserves $A \le A' \le R$ and $A_{\mathfrak{p}} \le A'_{\mathfrak{p}'} \le R$.
2. Every element $x \in R$, and more generally every finite subset $S \subseteq R$, is captured in
   the local ring $A'_{\mathfrak{p}'}$ after finitely many blow-ups of the center of $R$.
3. For any finitely generated birational model $B = A[S] \le R$ whose local ring at the center of
   $R$ is $R$ (such as an affine chart of $Y \to X$ meeting an exceptional divisor $E$ with
   $R = \mathcal{O}_{Y, E}$), a finite sequence of blow-ups of the center of $R$ reaches $A'$ with
   $A'_{\mathfrak{p}'} = R$. -/
theorem main :
    ∀ {K : Type*} [Field K] (R : ValuationSubring K) [IsDiscreteValuationRing R]
      (A : Subring K),
      A ≤ R.toSubring →
      (∀ x : K, ∃ b c : K, b ∈ A ∧ c ∈ A ∧ c ≠ 0 ∧ x = b / c) →
      (((∃ a : K, a ∈ center R A ∧ a ≠ 0) → ∃ A' : Subring K, IsBlowupStep R A A') ∧
        (∀ A' : Subring K, IsBlowupStep R A A' →
          A ≤ A' ∧ A' ≤ R.toSubring ∧
          localRingAt R A ≤ localRingAt R A' ∧ localRingAt R A' ≤ R.toSubring)) ∧
      ((∀ x : K, x ∈ R →
          ∃ A' : Subring K, Relation.ReflTransGen (IsBlowupStep R) A A' ∧
            x ∈ localRingAt R A') ∧
        (∀ S : Finset K, (∀ x ∈ S, x ∈ R) →
          ∃ A' : Subring K, Relation.ReflTransGen (IsBlowupStep R) A A' ∧
            ∀ x ∈ S, x ∈ localRingAt R A')) ∧
      (∀ (B : Subring K) (S : Finset K),
        B ≤ R.toSubring →
        B = Subring.closure ((A : Set K) ∪ (S : Set K)) →
        localRingAt R B = R.toSubring →
        ∃ A' : Subring K, Relation.ReflTransGen (IsBlowupStep R) A A' ∧
          localRingAt R A' = R.toSubring) := by
  sorry

end OMA.S_mo_195801
