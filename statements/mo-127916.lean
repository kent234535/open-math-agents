import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Extremal Tail Probabilities of Convex Combinations of i.i.d. Chi-Squared Random Variables

Source: https://mathoverflow.net/questions/127916

Let $X_1, \dots, X_N$ be i.i.d. chi-squared random variables with $K \ge 2$ degrees of freedom
(mean $K$, variance $2K$), and let $\hat{a} = (\hat{a}_1, \dots, \hat{a}_N)$ be a probability weight
vector ($\hat{a}_j \ge 0$, $\sum_{j=1}^N \hat{a}_j = 1$), majorized between the uniform vector
$\bar{a} = (1/N, \dots, 1/N)$ and the vertex $a^0 = (1, 0, \dots, 0)$:
$$\bar{a} \prec \hat{a} \prec a^0.$$
MathOverflow #127916 asks under what conditions on $0 \le \epsilon \le 1$ the two-sided deviation
tail probability $\Pr(|\sum_{j=1}^N a_j X_j - K| \ge \epsilon K)$ is minimized at $\bar{a}$ and
maximized at $a^0$.

We establish a sharp three-part answer:
1. **Exact monotonicity and extremality for $N = 2, K = 2$**: For i.i.d. $X_1, X_2 \sim \chi^2(2)$
   (i.e. $\operatorname{Exp}(1/2)$), the two-sided tail probability
   $P_2(a, \epsilon) := \Pr(|a X_1 + (1-a) X_2 - 2| \ge 2\epsilon)$ is symmetric around $a = 1/2$
   and monotone increasing in $a \in [1/2, 1]$ for all $\epsilon \in [0, 1/3] \cup [1/2, 1]$.
   In particular, for every $a \in [0, 1]$ and every $\epsilon \in [0, 1/3] \cup [1/2, 1]$,
   $$P_2(1/2, \epsilon) \le P_2(a, \epsilon) \le P_2(1, \epsilon).$$
2. **Failure of general Schur-convexity for $N = 3, K = 2$**: Majorization $b \prec a$ alone does
   not preserve the two-sided tail probability for $N \ge 3$. Explicitly, for
   $b = (1/20, 1/20, 9/10) \prec (1/10, 0, 9/10) = a$ and $\epsilon = 1/5 \in (0, 1)$,
   $$\Pr\!\left(\left|\tfrac{1}{20} X_1 + \tfrac{1}{20} X_2 + \tfrac{9}{10} X_3 - 2\right|
     \ge \tfrac{2}{5}\right) >
     \Pr\!\left(\left|\tfrac{1}{10} X_1 + \tfrac{9}{10} X_3 - 2\right| \ge \tfrac{2}{5}\right).$$
3. **Universal variance and MGF / Chernoff majorization for all $N \ge 1, K \ge 2$**: For every
   $N \ge 1$, $K \ge 2$, and every weight vector $a \in \Delta_{N-1}$, the variance
   $\operatorname{Var}(\sum a_j X_j) = 2K \sum a_j^2$ satisfies $2K/N \le 2K \sum a_j^2 \le 2K$,
   and for every $\lambda < 1/2$ the moment generating function
   $M_K(a, \lambda) = \prod_{j=1}^N (1 - 2\lambda a_j)^{-K/2}$ satisfies
   $$\left(1 - \frac{2\lambda}{N}\right)^{-NK/2} \le \prod_{j=1}^N (1 - 2\lambda a_j)^{-K/2}
     \le (1 - 2\lambda)^{-K/2}.$$
-/

namespace OMA.S_mo_127916

open MeasureTheory Set

/-- Two-sided deviation tail probability `P(|a X₁ + (1 - a) X₂ - 2| ≥ 2 ε)` for i.i.d.
`X₁, X₂ ~ χ²(2) = Exp(1/2)` defined directly via the 2D Lebesgue density on `(0, ∞)²`. -/
noncomputable def chiSq2Tail2 (a ε : ℝ) : ℝ :=
  ∫ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
    if |a * p.1 + (1 - a) * p.2 - 2| ≥ 2 * ε then
      (1 / 4 : ℝ) * Real.exp (-(p.1 + p.2) / 2)
    else 0

/-- Two-sided deviation tail probability `P(|a₁ X₁ + a₂ X₂ + a₃ X₃ - 2| ≥ 2 ε)` for i.i.d.
`X₁, X₂, X₃ ~ χ²(2) = Exp(1/2)` defined directly via the 3D Lebesgue density on `(0, ∞)³`. -/
noncomputable def chiSq2Tail3 (a₁ a₂ a₃ ε : ℝ) : ℝ :=
  ∫ p : ℝ × (ℝ × ℝ) in Ioi (0 : ℝ) ×ˢ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)),
    if |a₁ * p.1 + a₂ * p.2.1 + a₃ * p.2.2 - 2| ≥ 2 * ε then
      (1 / 8 : ℝ) * Real.exp (-(p.1 + p.2.1 + p.2.2) / 2)
    else 0

/-- A weight vector `b : Fin 3 → ℝ` is majorized by `a : Fin 3 → ℝ` (for sorted non-increasing
vectors, or via doubly stochastic representation `b = D * a`). -/
def IsMajorized3 (b a : Fin 3 → ℝ) : Prop :=
  ∃ D : Fin 3 → Fin 3 → ℝ,
    (∀ i j, 0 ≤ D i j) ∧
    (∀ i, ∑ j : Fin 3, D i j = 1) ∧
    (∀ j, ∑ i : Fin 3, D i j = 1) ∧
    (∀ i, b i = ∑ j : Fin 3, D i j * a j)

/-- Log moment generating function `- (K / 2) * ∑ log (1 - 2 λ a_j)` of `∑ a_j X_j` for i.i.d.
`X_j ~ χ²(K)` at parameter `λ < 1/2`. -/
noncomputable def chiSqLogMGF {N : ℕ} (K : ℕ) (a : Fin N → ℝ) (lam : ℝ) : ℝ :=
  -((K : ℝ) / 2) * ∑ j : Fin N, Real.log (1 - 2 * lam * a j)

/-- Main theorem for MathOverflow #127916:
1. For `N = 2, K = 2`, `chiSq2Tail2 a ε` is monotone in `a ∈ [1/2, 1]` and satisfies both
   `chiSq2Tail2 (1/2) ε ≤ chiSq2Tail2 a ε ≤ chiSq2Tail2 1 ε` for all `a ∈ [0, 1]` and all
   `ε ∈ [0, 1/3] ∪ [1/2, 1]`.
2. For `N = 3, K = 2`, general Schur-convexity fails: there exist probability weight vectors
   `b, a : Fin 3 → ℝ` with `IsMajorized3 b a` and `ε = 1/5 ∈ (0, 1)` such that
   `chiSq2Tail3 (b 0) (b 1) (b 2) ε > chiSq2Tail3 (a 0) (a 1) (a 2) ε`.
3. For all `N ≥ 1`, `K ≥ 2`, and every probability weight vector `a : Fin N → ℝ`:
   - `2 * K / N ≤ 2 * K * ∑ (a j)^2 ≤ 2 * K`;
   - for all `λ < 1/2`, `chiSqLogMGF K (fun _ => 1 / N) λ ≤ chiSqLogMGF K a λ ≤ -(K/2) * log(1 - 2λ)`. -/
theorem main :
    (∀ ε : ℝ, ((0 ≤ ε ∧ ε ≤ 1 / 3) ∨ (1 / 2 ≤ ε ∧ ε ≤ 1)) →
      (∀ a₁ a₂ : ℝ, 1 / 2 ≤ a₁ → a₁ ≤ a₂ → a₂ ≤ 1 →
        chiSq2Tail2 a₁ ε ≤ chiSq2Tail2 a₂ ε) ∧
      (∀ a : ℝ, 0 ≤ a → a ≤ 1 →
        chiSq2Tail2 (1 / 2) ε ≤ chiSq2Tail2 a ε ∧
        chiSq2Tail2 a ε ≤ chiSq2Tail2 1 ε)) ∧
    (∃ (b a : Fin 3 → ℝ) (ε : ℝ),
      (∀ i, 0 ≤ b i) ∧ (∑ i, b i = 1) ∧
      (∀ i, 0 ≤ a i) ∧ (∑ i, a i = 1) ∧
      IsMajorized3 b a ∧
      0 < ε ∧ ε < 1 ∧
      chiSq2Tail3 (b 0) (b 1) (b 2) ε > chiSq2Tail3 (a 0) (a 1) (a 2) ε) ∧
    (∀ (N K : ℕ) (a : Fin N → ℝ),
      0 < N → 2 ≤ K → (∀ j, 0 ≤ a j) → (∑ j, a j = 1) →
      ((2 * (K : ℝ)) / (N : ℝ) ≤ 2 * (K : ℝ) * ∑ j, (a j) ^ 2 ∧
        2 * (K : ℝ) * ∑ j, (a j) ^ 2 ≤ 2 * (K : ℝ)) ∧
      (∀ lam : ℝ, lam < 1 / 2 →
        chiSqLogMGF K (fun _ : Fin N => (1 : ℝ) / (N : ℝ)) lam ≤ chiSqLogMGF K a lam ∧
        chiSqLogMGF K a lam ≤ -((K : ℝ) / 2) * Real.log (1 - 2 * lam))) := by
  sorry

end OMA.S_mo_127916
