import OMAStatements.S_mo_100747

open OMA.S_mo_100747

namespace OMA.P_mo_100747

-- ============================================================================
-- 1. Finite Integer Sum Helpers
-- ============================================================================

private theorem intSumAux_congr :
    ∀ (k n : Nat) (h : k ≤ n) (f g : Fin n → Int),
      (∀ i : Fin n, i.val < k → f i = g i) →
      intSumAux k n h f = intSumAux k n h g
  | 0, _, _, _, _, _ => rfl
  | k + 1, n, h, f, g, hfg => by
    dsimp only [intSumAux]
    rw [intSumAux_congr k n (Nat.le_of_succ_le h) f g (fun i hi => hfg i (Nat.lt_succ_of_lt hi)),
        hfg ⟨k, h⟩ (Nat.lt_succ_self k)]

private theorem intSum_congr {n : Nat} (f g : Fin n → Int) (h : ∀ i, f i = g i) :
    intSum f = intSum g :=
  intSumAux_congr n n (Nat.le_refl n) f g (fun i _ => h i)

private theorem intSumAux_zero :
    ∀ (k n : Nat) (h : k ≤ n), intSumAux k n h (fun _ => 0) = 0
  | 0, _, _ => rfl
  | k + 1, n, h => by
    dsimp only [intSumAux]
    rw [intSumAux_zero k n (Nat.le_of_succ_le h)]; omega

private theorem intSum_zero {n : Nat} : intSum (fun _ : Fin n => (0 : Int)) = 0 :=
  intSumAux_zero n n (Nat.le_refl n)

private theorem intSumAux_add :
    ∀ (k n : Nat) (h : k ≤ n) (f g : Fin n → Int),
      intSumAux k n h (fun i => f i + g i) = intSumAux k n h f + intSumAux k n h g
  | 0, _, _, _, _ => rfl
  | k + 1, n, h, f, g => by
    dsimp only [intSumAux]
    rw [intSumAux_add k n (Nat.le_of_succ_le h) f g]; omega

private theorem intSum_add {n : Nat} (f g : Fin n → Int) :
    intSum (fun i => f i + g i) = intSum f + intSum g :=
  intSumAux_add n n (Nat.le_refl n) f g

private theorem intSumAux_sub :
    ∀ (k n : Nat) (h : k ≤ n) (f g : Fin n → Int),
      intSumAux k n h (fun i => f i - g i) = intSumAux k n h f - intSumAux k n h g
  | 0, _, _, _, _ => rfl
  | k + 1, n, h, f, g => by
    dsimp only [intSumAux]
    rw [intSumAux_sub k n (Nat.le_of_succ_le h) f g]; omega

private theorem intSum_sub {n : Nat} (f g : Fin n → Int) :
    intSum (fun i => f i - g i) = intSum f - intSum g :=
  intSumAux_sub n n (Nat.le_refl n) f g

private theorem intSumAux_mul_left (c : Int) :
    ∀ (k n : Nat) (h : k ≤ n) (f : Fin n → Int),
      c * intSumAux k n h f = intSumAux k n h (fun i => c * f i)
  | 0, _, _, _ => Int.mul_zero c
  | k + 1, n, h, f => by
    dsimp only [intSumAux]
    rw [Int.mul_add, intSumAux_mul_left c k n (Nat.le_of_succ_le h) f]

private theorem intSum_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    c * intSum f = intSum (fun i => c * f i) :=
  intSumAux_mul_left c n n (Nat.le_refl n) f

private theorem intSumAux_swap {n2 : Nat} :
    ∀ (k1 n1 : Nat) (h1 : k1 ≤ n1) (f : Fin n1 → Fin n2 → Int),
      intSumAux k1 n1 h1 (fun i => intSum (fun j => f i j)) =
      intSum (fun j => intSumAux k1 n1 h1 (fun i => f i j))
  | 0, _, _, _ => intSum_zero.symm
  | k1 + 1, n1, h1, f => by
    dsimp only [intSumAux]
    rw [intSumAux_swap k1 n1 (Nat.le_of_succ_le h1) f, ← intSum_add]

private theorem intSum_swap {n1 n2 : Nat} (f : Fin n1 → Fin n2 → Int) :
    intSum (fun i => intSum (fun j => f i j)) = intSum (fun j => intSum (fun i => f i j)) :=
  intSumAux_swap n1 n1 (Nat.le_refl n1) f

private theorem intSumAux_single :
    ∀ (k n : Nat) (h : k ≤ n) (r : Fin n) (f : Fin n → Int),
      (∀ i : Fin n, i ≠ r → f i = 0) →
      intSumAux k n h f = if r.val < k then f r else 0
  | 0, _, _, _, _, _ => by rw [if_neg (Nat.not_lt_zero _)]; rfl
  | k + 1, n, h, r, f, hzero => by
    dsimp only [intSumAux]
    rw [intSumAux_single k n (Nat.le_of_succ_le h) r f hzero]
    by_cases hr : r.val < k
    · have hne : (⟨k, h⟩ : Fin n) ≠ r := fun heq => by
        have hv : k = r.val := congrArg Fin.val heq; omega
      rw [if_pos hr, if_pos (Nat.lt_succ_of_lt hr), hzero ⟨k, h⟩ hne]; omega
    · by_cases heq : r.val = k
      · have hfin : (⟨k, h⟩ : Fin n) = r := Fin.ext heq.symm
        rw [if_neg hr, hfin, if_pos (by omega)]; omega
      · have hne : (⟨k, h⟩ : Fin n) ≠ r := fun h' => heq (congrArg Fin.val h').symm
        rw [if_neg hr, hzero ⟨k, h⟩ hne, if_neg (by omega)]; omega

private theorem intSum_single {n : Nat} (r : Fin n) (f : Fin n → Int)
    (hzero : ∀ i : Fin n, i ≠ r → f i = 0) :
    intSum f = f r := by
  dsimp only [intSum]
  rw [intSumAux_single n n (Nat.le_refl n) r f hzero, if_pos r.isLt]

private theorem intSumAux_exists_pos :
    ∀ (k n : Nat) (h : k ≤ n) (f : Fin n → Int),
      0 < intSumAux k n h f → ∃ i : Fin n, 0 < f i
  | 0, _, _, _, hpos => by dsimp only [intSumAux] at hpos; omega
  | k + 1, n, h, f, hpos => by
    dsimp only [intSumAux] at hpos
    by_cases hlast : 0 < f ⟨k, h⟩
    · exact ⟨⟨k, h⟩, hlast⟩
    · exact intSumAux_exists_pos k n (Nat.le_of_succ_le h) f (by omega)

private theorem intSum_exists_pos {n : Nat} (f : Fin n → Int) (hpos : 0 < intSum f) :
    ∃ i : Fin n, 0 < f i :=
  intSumAux_exists_pos n n (Nat.le_refl n) f hpos

-- ============================================================================
-- 2. Part 1: Euler Form, Cartan Form, 2-Cocycle Discrepancy, and Obstruction
-- ============================================================================

private theorem eulerForm_symm {n : Nat} {D : AffineDiagram n} (ori : Orientation D)
    (α β : Fin n → Int) :
    eulerForm ori α β + eulerForm ori β α = cartanForm D α β := by
  dsimp only [eulerForm, cartanForm]
  have hdiag : intSum (fun i => α i * β i) + intSum (fun i => β i * α i) =
      2 * intSum (fun i => α i * β i) := by
    have hcomm : intSum (fun i => β i * α i) = intSum (fun i => α i * β i) :=
      intSum_congr _ _ (fun i => Int.mul_comm (β i) (α i))
    rw [hcomm]; omega
  have hedge :
      intSum (fun i => intSum (fun j => if ori.arrow i j then α i * β j else 0)) +
      intSum (fun i => intSum (fun j => if ori.arrow i j then β i * α j else 0)) =
      intSum (fun i => intSum (fun j => if D.adj i j then α i * β j else 0)) := by
    rw [intSum_swap (fun i j => if ori.arrow i j then β i * α j else 0), ← intSum_add]
    apply intSum_congr; intro i
    rw [← intSum_add]
    apply intSum_congr; intro j
    cases hadj : D.adj i j
    · have h1 : ori.arrow i j = false := by
        cases h : ori.arrow i j with
        | false => rfl
        | true => have := ori.arrow_edge i j h; rw [hadj] at this; cases this
      have h2 : ori.arrow j i = false := by
        cases h : ori.arrow j i with
        | false => rfl
        | true =>
          have := ori.arrow_edge j i h
          rw [D.adj_symm j i, hadj] at this; cases this
      rw [h1, h2]; rfl
    · rcases ori.arrow_orient i j hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; simp only [ite_true, Bool.false_eq_true, ite_false]; omega
      · rw [h1, h2]; simp only [ite_true, Bool.false_eq_true, ite_false]; rw [Int.mul_comm (β j) (α i)]; omega
  omega

private theorem cartanForm_symm {n : Nat} (D : AffineDiagram n) (α β : Fin n → Int) :
    cartanForm D α β = cartanForm D β α := by
  dsimp only [cartanForm]
  have h1 : intSum (fun i => α i * β i) = intSum (fun i => β i * α i) :=
    intSum_congr _ _ (fun i => Int.mul_comm (α i) (β i))
  have h2 :
      intSum (fun i => intSum (fun j => if D.adj i j then α i * β j else 0)) =
      intSum (fun i => intSum (fun j => if D.adj i j then β i * α j else 0)) := by
    rw [intSum_swap (fun i j => if D.adj i j then β i * α j else 0)]
    apply intSum_congr; intro i
    apply intSum_congr; intro j
    rw [D.adj_symm j i, Int.mul_comm (β j) (α i)]
  rw [h1, h2]

private theorem eulerForm_add_left {n : Nat} {D : AffineDiagram n} (ori : Orientation D)
    (α1 α2 β : Fin n → Int) :
    eulerForm ori (fun i => α1 i + α2 i) β = eulerForm ori α1 β + eulerForm ori α2 β := by
  dsimp only [eulerForm]
  have h1 : intSum (fun i => (α1 i + α2 i) * β i) =
      intSum (fun i => α1 i * β i) + intSum (fun i => α2 i * β i) := by
    rw [← intSum_add]; apply intSum_congr; intro i; exact Int.add_mul (α1 i) (α2 i) (β i)
  have h2 :
      intSum (fun i => intSum (fun j => if ori.arrow i j then (α1 i + α2 i) * β j else 0)) =
      intSum (fun i => intSum (fun j => if ori.arrow i j then α1 i * β j else 0)) +
      intSum (fun i => intSum (fun j => if ori.arrow i j then α2 i * β j else 0)) := by
    rw [← intSum_add]; apply intSum_congr; intro i
    rw [← intSum_add]; apply intSum_congr; intro j
    cases ori.arrow i j
    · rfl
    · exact Int.add_mul (α1 i) (α2 i) (β j)
  rw [h1, h2]; omega

private theorem eulerForm_add_right {n : Nat} {D : AffineDiagram n} (ori : Orientation D)
    (α β1 β2 : Fin n → Int) :
    eulerForm ori α (fun i => β1 i + β2 i) = eulerForm ori α β1 + eulerForm ori α β2 := by
  dsimp only [eulerForm]
  have h1 : intSum (fun i => α i * (β1 i + β2 i)) =
      intSum (fun i => α i * β1 i) + intSum (fun i => α i * β2 i) := by
    rw [← intSum_add]; apply intSum_congr; intro i; exact Int.mul_add (α i) (β1 i) (β2 i)
  have h2 :
      intSum (fun i => intSum (fun j => if ori.arrow i j then α i * (β1 j + β2 j) else 0)) =
      intSum (fun i => intSum (fun j => if ori.arrow i j then α i * β1 j else 0)) +
      intSum (fun i => intSum (fun j => if ori.arrow i j then α i * β2 j else 0)) := by
    rw [← intSum_add]; apply intSum_congr; intro i
    rw [← intSum_add]; apply intSum_congr; intro j
    cases ori.arrow i j
    · rfl
    · exact Int.mul_add (α i) (β1 j) (β2 j)
  rw [h1, h2]; omega

private theorem eulerForm_sub_left {n : Nat} {D : AffineDiagram n} (ori : Orientation D)
    (α1 α2 β : Fin n → Int) :
    eulerForm ori (fun i => α1 i - α2 i) β = eulerForm ori α1 β - eulerForm ori α2 β := by
  dsimp only [eulerForm]
  have h1 : intSum (fun i => (α1 i - α2 i) * β i) =
      intSum (fun i => α1 i * β i) - intSum (fun i => α2 i * β i) := by
    rw [← intSum_sub]; apply intSum_congr; intro i; exact Int.sub_mul (α1 i) (α2 i) (β i)
  have h2 :
      intSum (fun i => intSum (fun j => if ori.arrow i j then (α1 i - α2 i) * β j else 0)) =
      intSum (fun i => intSum (fun j => if ori.arrow i j then α1 i * β j else 0)) -
      intSum (fun i => intSum (fun j => if ori.arrow i j then α2 i * β j else 0)) := by
    rw [← intSum_sub]; apply intSum_congr; intro i
    rw [← intSum_sub]; apply intSum_congr; intro j
    cases ori.arrow i j
    · rfl
    · exact Int.sub_mul (α1 i) (α2 i) (β j)
  rw [h1, h2]; omega

private theorem eulerForm_sub_right {n : Nat} {D : AffineDiagram n} (ori : Orientation D)
    (α β1 β2 : Fin n → Int) :
    eulerForm ori α (fun i => β1 i - β2 i) = eulerForm ori α β1 - eulerForm ori α β2 := by
  dsimp only [eulerForm]
  have h1 : intSum (fun i => α i * (β1 i - β2 i)) =
      intSum (fun i => α i * β1 i) - intSum (fun i => α i * β2 i) := by
    rw [← intSum_sub]; apply intSum_congr; intro i; exact Int.mul_sub (α i) (β1 i) (β2 i)
  have h2 :
      intSum (fun i => intSum (fun j => if ori.arrow i j then α i * (β1 j - β2 j) else 0)) =
      intSum (fun i => intSum (fun j => if ori.arrow i j then α i * β1 j else 0)) -
      intSum (fun i => intSum (fun j => if ori.arrow i j then α i * β2 j else 0)) := by
    rw [← intSum_sub]; apply intSum_congr; intro i
    rw [← intSum_sub]; apply intSum_congr; intro j
    cases ori.arrow i j
    · rfl
    · exact Int.mul_sub (α i) (β1 j) (β2 j)
  rw [h1, h2]; omega

private theorem eulerForm_smul_left {n : Nat} {D : AffineDiagram n} (ori : Orientation D)
    (c : Int) (α β : Fin n → Int) :
    eulerForm ori (fun i => c * α i) β = c * eulerForm ori α β := by
  dsimp only [eulerForm]
  rw [Int.mul_sub, intSum_mul_left, intSum_mul_left]
  have h1 : intSum (fun i => (c * α i) * β i) = intSum (fun i => c * (α i * β i)) :=
    intSum_congr _ _ (fun i => Int.mul_assoc c (α i) (β i))
  have h2 :
      intSum (fun i => intSum (fun j => if ori.arrow i j then (c * α i) * β j else 0)) =
      intSum (fun i => c * intSum (fun j => if ori.arrow i j then α i * β j else 0)) := by
    apply intSum_congr; intro i
    rw [intSum_mul_left]
    apply intSum_congr; intro j
    cases ori.arrow i j
    · exact (Int.mul_zero c).symm
    · exact Int.mul_assoc c (α i) (β j)
  rw [h1, h2]

private theorem eulerForm_smul_right {n : Nat} {D : AffineDiagram n} (ori : Orientation D)
    (c : Int) (α β : Fin n → Int) :
    eulerForm ori α (fun i => c * β i) = c * eulerForm ori α β := by
  dsimp only [eulerForm]
  rw [Int.mul_sub, intSum_mul_left, intSum_mul_left]
  have h1 : intSum (fun i => α i * (c * β i)) = intSum (fun i => c * (α i * β i)) :=
    intSum_congr _ _ (fun i => Int.mul_left_comm (α i) c (β i))
  have h2 :
      intSum (fun i => intSum (fun j => if ori.arrow i j then α i * (c * β j) else 0)) =
      intSum (fun i => c * intSum (fun j => if ori.arrow i j then α i * β j else 0)) := by
    apply intSum_congr; intro i
    rw [intSum_mul_left]
    apply intSum_congr; intro j
    cases ori.arrow i j
    · exact (Int.mul_zero c).symm
    · exact Int.mul_left_comm (α i) c (β j)
  rw [h1, h2]

private theorem eulerForm_basis_self {n : Nat} {D : AffineDiagram n} (ori : Orientation D)
    (v : Fin n) :
    eulerForm ori (basisVec v) (basisVec v) = 1 := by
  dsimp only [eulerForm]
  have h1 : intSum (fun i => basisVec v i * basisVec v i) = 1 := by
    rw [intSum_single v]
    · dsimp only [basisVec]; rw [if_pos rfl]; rfl
    · intro i hi; dsimp only [basisVec]; rw [if_neg hi]; rfl
  have h2 : intSum (fun i => intSum (fun j => if ori.arrow i j then basisVec v i * basisVec v j else 0)) = 0 := by
    rw [intSum_single v]
    · rw [intSum_single v]
      · have hvv : ori.arrow v v = false := by
          cases h : ori.arrow v v with
          | false => rfl
          | true => have := ori.arrow_edge v v h; rw [D.adj_irrefl v] at this; cases this
        rw [hvv]; rfl
      · intro j hj; cases ori.arrow v j <;> simp only [ite_true, Bool.false_eq_true, ite_false, basisVec, if_neg hj, Int.mul_zero]
    · intro i hi
      refine Eq.trans (b := intSum (fun _ : Fin n => (0 : Int))) ?_ intSum_zero
      apply intSum_congr; intro j
      cases ori.arrow i j
      · rfl
      · simp only [ite_true, basisVec, if_neg hi, Int.zero_mul]
  rw [h1, h2]; rfl

private theorem eulerForm_basis_delta {n : Nat} {D : AffineDiagram n} (ori : Orientation D)
    (v : Fin n) :
    eulerForm ori (basisVec v) (deltaVec D) = (D.delta v : Int) - outDeltaSum ori v := by
  dsimp only [eulerForm, outDeltaSum]
  have h1 : intSum (fun i => basisVec v i * deltaVec D i) = (D.delta v : Int) := by
    rw [intSum_single v]
    · dsimp only [basisVec, deltaVec]; rw [if_pos rfl, Int.one_mul]
    · intro i hi; dsimp only [basisVec]; rw [if_neg hi, Int.zero_mul]
  have h2 :
      intSum (fun i => intSum (fun j => if ori.arrow i j then basisVec v i * deltaVec D j else 0)) =
      intSum (fun j => if ori.arrow v j then (D.delta j : Int) else 0) := by
    rw [intSum_single v]
    · apply intSum_congr; intro j
      cases ori.arrow v j
      · rfl
      · simp only [ite_true, basisVec, deltaVec, Int.one_mul]
    · intro i hi
      refine Eq.trans (b := intSum (fun _ : Fin n => (0 : Int))) ?_ intSum_zero
      apply intSum_congr; intro j
      cases ori.arrow i j
      · rfl
      · simp only [ite_true, basisVec, if_neg hi, Int.zero_mul]
  rw [h1, h2]

private theorem cartanForm_basis_right {n : Nat} (D : AffineDiagram n)
    (α : Fin n → Int) (v : Fin n) :
    cartanForm D α (basisVec v) =
      2 * α v - intSum (fun i => if D.adj i v then α i else 0) := by
  dsimp only [cartanForm]
  have h1 : intSum (fun i => α i * basisVec v i) = α v := by
    rw [intSum_single v]
    · dsimp only [basisVec]; rw [if_pos rfl, Int.mul_one]
    · intro i hi; dsimp only [basisVec]; rw [if_neg hi, Int.mul_zero]
  have h2 :
      intSum (fun i => intSum (fun j => if D.adj i j then α i * basisVec v j else 0)) =
      intSum (fun i => if D.adj i v then α i else 0) := by
    apply intSum_congr; intro i
    rw [intSum_single v]
    · cases D.adj i v
      · rfl
      · simp only [ite_true, basisVec, Int.mul_one]
    · intro j hj
      cases D.adj i j
      · rfl
      · simp only [ite_true, basisVec, if_neg hj, Int.mul_zero]
  rw [h1, h2]

private theorem cartanForm_delta_basis {n : Nat} (D : AffineDiagram n) (v : Fin n) :
    cartanForm D (deltaVec D) (basisVec v) = 0 := by
  rw [cartanForm_basis_right]
  have hsym : intSum (fun i => if D.adj i v then deltaVec D i else 0) =
      intSum (fun i => if D.adj v i then (D.delta i : Int) else 0) := by
    apply intSum_congr; intro i
    rw [D.adj_symm i v]; rfl
  rw [hsym, ← D.delta_balanced v]
  dsimp only [deltaVec]; omega

private theorem cartanForm_delta_delta {n : Nat} (D : AffineDiagram n) :
    cartanForm D (deltaVec D) (deltaVec D) = 0 := by
  dsimp only [cartanForm, deltaVec]
  rw [intSum_mul_left]
  have h1 :
      intSum (fun i => 2 * ((D.delta i : Int) * (D.delta i : Int))) =
      intSum (fun i => intSum (fun j => if D.adj i j then (D.delta i : Int) * (D.delta j : Int) else 0)) := by
    apply intSum_congr; intro i
    have hbal := D.delta_balanced i
    calc 2 * ((D.delta i : Int) * (D.delta i : Int))
        = (D.delta i : Int) * (2 * (D.delta i : Int)) := by
            rw [Int.mul_left_comm]
      _ = (D.delta i : Int) * intSum (fun j => if D.adj i j then (D.delta j : Int) else 0) := by
            rw [hbal]
      _ = intSum (fun j => (D.delta i : Int) * (if D.adj i j then (D.delta j : Int) else 0)) :=
            intSum_mul_left _ _
      _ = intSum (fun j => if D.adj i j then (D.delta i : Int) * (D.delta j : Int) else 0) := by
            apply intSum_congr; intro j
            cases D.adj i j
            · exact Int.mul_zero _
            · rfl
  rw [h1]; omega

private theorem part1_general_theory (n : Nat) (D : AffineDiagram n) (ori : Orientation D) :
    (∀ α β : Fin n → Int,
      eulerForm ori α β + eulerForm ori β α = cartanForm D α β) ∧
    (∀ (v : Fin n),
      (∀ a1 b1 a2 b2 : Int,
        vertexEmbed D v a1 b1 = vertexEmbed D v a2 b2 → a1 = a2 ∧ b1 = b2) ∧
      vertexEmbed D v 1 1 = deltaVec D ∧
      (∀ a1 b1 a2 b2 : Int,
        cartanForm D (vertexEmbed D v a1 b1) (vertexEmbed D v a2 b2) =
          kroneckerCartan a1 b1 a2 b2) ∧
      (∀ a1 b1 a2 b2 : Int,
        eulerForm ori (vertexEmbed D v a1 b1) (vertexEmbed D v a2 b2) -
          kroneckerEuler a1 b1 a2 b2 =
        (eulerForm ori (basisVec v) (deltaVec D) - 1) * (b1 * a2 - a1 * b2)) ∧
      (HasKroneckerEulerPairing ori v ↔
        outDeltaSum ori v = (D.delta v : Int) - 1 ∨
        outDeltaSum ori v = (D.delta v : Int) + 1) ∧
      (∀ (w : Fin n),
        (∀ u : Fin n, D.adj v u = true ↔ u = w) →
        2 ≤ D.delta v →
        ¬ HasKroneckerEulerPairing ori v ∧
        ∀ (homXY extXY homYX extYX : Nat),
          (homXY : Int) - (extXY : Int) =
            eulerForm ori (basisVec v) (fun i => deltaVec D i - basisVec v i) →
          (homYX : Int) - (extYX : Int) =
            eulerForm ori (fun i => deltaVec D i - basisVec v i) (basisVec v) →
          ¬ (homXY = 0 ∧ homYX = 0))) := by
  refine ⟨eulerForm_symm ori, ?_⟩
  intro v
  have hdd : eulerForm ori (deltaVec D) (deltaVec D) = 0 := by
    have hs := eulerForm_symm ori (deltaVec D) (deltaVec D)
    rw [cartanForm_delta_delta] at hs; omega
  have hev_ev : eulerForm ori (basisVec v) (basisVec v) = 1 := eulerForm_basis_self ori v
  have hdv_ev : eulerForm ori (deltaVec D) (basisVec v) = - eulerForm ori (basisVec v) (deltaVec D) := by
    have hs := eulerForm_symm ori (deltaVec D) (basisVec v)
    rw [cartanForm_delta_basis] at hs; omega
  have heuler_embed : ∀ a1 b1 a2 b2 : Int,
      eulerForm ori (vertexEmbed D v a1 b1) (vertexEmbed D v a2 b2) =
      a1 * a2 + b1 * b2 +
        a1 * b2 * (- eulerForm ori (basisVec v) (deltaVec D) - 1) +
        b1 * a2 * (eulerForm ori (basisVec v) (deltaVec D) - 1) := by
    intro a1 b1 a2 b2
    have hform : ∀ a b : Int,
        vertexEmbed D v a b = fun i => a * deltaVec D i + (b - a) * basisVec v i := by
      intro a b; funext i; dsimp only [vertexEmbed]
      rw [Int.mul_sub, Int.sub_mul]; omega
    rw [hform a1 b1, hform a2 b2,
        eulerForm_add_left, eulerForm_add_right, eulerForm_add_right,
        eulerForm_smul_left, eulerForm_smul_right, eulerForm_smul_left, eulerForm_smul_right,
        eulerForm_smul_left, eulerForm_smul_right, eulerForm_smul_left, eulerForm_smul_right,
        hdd, hev_ev, hdv_ev]
    generalize eulerForm ori (basisVec v) (deltaVec D) = k
    have hmul1 : a1 * (a2 * 0) = 0 := by rw [Int.mul_zero, Int.mul_zero]
    have hmul2 : (b1 - a1) * ((b2 - a2) * 1) = b1 * b2 - b1 * a2 - a1 * b2 + a1 * a2 := by
      rw [Int.mul_one, Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    have hmul3 : a1 * ((b2 - a2) * (-k)) = - (a1 * b2 * k) + a1 * a2 * k := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_neg, Int.mul_neg, ← Int.mul_assoc, ← Int.mul_assoc, Int.mul_neg]; omega
    have hmul4 : (b1 - a1) * (a2 * k) = b1 * a2 * k - a1 * a2 * k := by
      rw [Int.sub_mul, ← Int.mul_assoc, ← Int.mul_assoc]
    have hrhs1 : a1 * b2 * (-k - 1) = - (a1 * b2 * k) - a1 * b2 := by
      rw [Int.mul_sub, Int.mul_neg, Int.mul_one]
    have hrhs2 : b1 * a2 * (k - 1) = b1 * a2 * k - b1 * a2 := by
      rw [Int.mul_sub, Int.mul_one]
    rw [hmul1, hmul2, hmul3, hmul4, hrhs1, hrhs2]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Injectivity of `vertexEmbed D v`
    intro a1 b1 a2 b2 heq
    have hsum_pos : 0 < intSum (fun w => if D.adj v w then (D.delta w : Int) else 0) := by
      rw [← D.delta_balanced v]
      have hpos := D.delta_pos v; omega
    rcases intSum_exists_pos _ hsum_pos with ⟨w, hw⟩
    have hadj : D.adj v w = true := by
      cases h : D.adj v w with
      | true => rfl
      | false => rw [h] at hw; simp only [Bool.false_eq_true, ite_false] at hw; omega
    have hne : w ≠ v := fun hvw => by
      subst hvw; rw [D.adj_irrefl] at hadj; cases hadj
    have hdw_pos : 1 ≤ D.delta w := D.delta_pos w
    have hatw := congrFun heq w
    dsimp only [vertexEmbed, basisVec, deltaVec] at hatw
    rw [if_neg hne, Int.sub_zero, Int.mul_zero, Int.mul_zero, Int.add_zero, Int.add_zero] at hatw
    have ha : a1 = a2 := by
      have hsub : (a1 - a2) * (D.delta w : Int) = 0 := by
        rw [Int.sub_mul]; omega
      rcases Int.mul_eq_zero.mp hsub with h0 | h0
      · omega
      · omega
    subst ha
    have hatv := congrFun heq v
    dsimp only [vertexEmbed, basisVec, deltaVec] at hatv
    rw [if_pos rfl] at hatv
    exact ⟨rfl, by omega⟩
  · -- `vertexEmbed D v 1 1 = deltaVec D`
    funext i; dsimp only [vertexEmbed]; omega
  · -- Cartan isometry from `kroneckerCartan` to `cartanForm D`
    intro a1 b1 a2 b2
    rw [← eulerForm_symm ori, heuler_embed a1 b1 a2 b2, heuler_embed a2 b2 a1 b1]
    dsimp only [kroneckerCartan]
    generalize eulerForm ori (basisVec v) (deltaVec D) = k
    have h1 : a2 * a1 = a1 * a2 := Int.mul_comm a2 a1
    have h2 : b2 * b1 = b1 * b2 := Int.mul_comm b2 b1
    have h3 : a1 * b2 * (-k - 1) + b2 * a1 * (k - 1) = - (2 * a1 * b2) := by
      rw [Int.mul_comm b2 a1, Int.mul_sub, Int.mul_sub, Int.mul_neg, Int.mul_one, Int.mul_assoc 2 a1 b2]; omega
    have h4 : b1 * a2 * (k - 1) + a2 * b1 * (-k - 1) = - (2 * b1 * a2) := by
      rw [Int.mul_comm a2 b1, Int.mul_sub, Int.mul_sub, Int.mul_neg, Int.mul_one, Int.mul_assoc 2 b1 a2]; omega
    rw [h1, h2, Int.mul_assoc 2 a1 a2, Int.mul_assoc 2 b1 b2]; omega
  · -- Exact 2-cocycle discrepancy formula
    intro a1 b1 a2 b2
    rw [heuler_embed a1 b1 a2 b2]
    dsimp only [kroneckerEuler]
    generalize eulerForm ori (basisVec v) (deltaVec D) = k
    have h1 : a1 * b2 * (-k - 1) = - (a1 * b2 * k) - a1 * b2 := by
      rw [Int.mul_sub, Int.mul_neg, Int.mul_one]
    have h2 : b1 * a2 * (k - 1) = b1 * a2 * k - b1 * a2 := by
      rw [Int.mul_sub, Int.mul_one]
    have h3 : (k - 1) * (b1 * a2 - a1 * b2) = (b1 * a2 * k - b1 * a2) - (a1 * b2 * k - a1 * b2) := by
      rw [Int.mul_sub, Int.sub_mul, Int.sub_mul, Int.one_mul, Int.one_mul,
          Int.mul_comm k (b1 * a2), Int.mul_comm k (a1 * b2)]
    rw [h1, h2, h3, Int.mul_assoc 2 a1 b2]; omega
  · -- Exact subset-sum criterion for `HasKroneckerEulerPairing ori v`
    dsimp only [HasKroneckerEulerPairing]
    rw [eulerForm_sub_right, eulerForm_sub_left, hev_ev, hdv_ev, eulerForm_basis_delta]
    omega
  · -- Valence-1 Hom-orthogonality obstruction for `delta v >= 2`
    intro w hw hdv2
    have hbal : 2 * (D.delta v : Int) = (D.delta w : Int) := by
      rw [D.delta_balanced v, intSum_single w]
      · rw [(hw w).mpr rfl]; rfl
      · intro u hu
        cases h : D.adj v u with
        | false => rfl
        | true => exact absurd ((hw u).mp h) hu
    have hout : outDeltaSum ori v = 0 ∨ outDeltaSum ori v = (D.delta w : Int) := by
      dsimp only [outDeltaSum]
      rw [intSum_single w]
      · cases ori.arrow v w
        · exact Or.inl rfl
        · exact Or.inr rfl
      · intro u hu
        cases h : ori.arrow v u with
        | false => rfl
        | true => exact absurd ((hw u).mp (ori.arrow_edge v u h)) hu
    have he1 : eulerForm ori (basisVec v) (fun i => deltaVec D i - basisVec v i) =
        (D.delta v : Int) - outDeltaSum ori v - 1 := by
      rw [eulerForm_sub_right, eulerForm_basis_delta, hev_ev]
    have he2 : eulerForm ori (fun i => deltaVec D i - basisVec v i) (basisVec v) =
        outDeltaSum ori v - (D.delta v : Int) - 1 := by
      rw [eulerForm_sub_left, hdv_ev, eulerForm_basis_delta, hev_ev]; omega
    constructor
    · dsimp only [HasKroneckerEulerPairing]
      rw [he1, he2]
      rcases hout with h0 | h1 <;> omega
    · intro homXY extXY homYX extYX h1 h2 ⟨hxy0, hyx0⟩
      rw [he1] at h1
      rw [he2] at h2
      rcases hout with h0 | h0' <;> omega

-- ============================================================================
-- 3. Part 2: Complete Classification on E_6^, E_7^, and E_8^
-- ============================================================================

/-- Construct a valid orientation of any `D : AffineDiagram n` that directs
    edges incident to `v` according to `isOut : Fin n → Bool` and all other
    edges from smaller to larger index. -/
private def orientAt {n : Nat} (D : AffineDiagram n) (v : Fin n) (isOut : Fin n → Bool) :
    Orientation D where
  arrow := fun x y =>
    if D.adj x y then
      if x = v then isOut y
      else if y = v then !(isOut x)
      else decide (x.val < y.val)
    else false
  arrow_edge := fun x y h => by
    cases hadj : D.adj x y with
    | true => rfl
    | false => rw [hadj] at h; cases h
  arrow_orient := fun x y hadj => by
    have hadj' : D.adj y x = true := by rw [D.adj_symm]; exact hadj
    have hne : x ≠ y := fun hxy => by subst hxy; rw [D.adj_irrefl] at hadj; cases hadj
    simp only [hadj, hadj', ite_true]
    by_cases hxv : x = v
    · subst hxv
      have hyv : y ≠ x := hne.symm
      rw [if_pos rfl, if_neg hyv, if_pos rfl]
      cases isOut y
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
    · by_cases hyv : y = v
      · subst hyv
        rw [if_neg hxv, if_pos rfl, if_pos rfl]
        cases isOut x
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
      · rw [if_neg hxv, if_neg hyv, if_neg hyv, if_neg hxv]
        have hval : x.val ≠ y.val := fun hv => hne (Fin.ext hv)
        by_cases hlt : x.val < y.val
        · rw [decide_eq_true hlt, decide_eq_false (by omega)]
          exact Or.inl ⟨rfl, rfl⟩
        · rw [decide_eq_false hlt, decide_eq_true (by omega)]
          exact Or.inr ⟨rfl, rfl⟩

private theorem fin7_forall (P : Fin 7 → Prop)
    (h0 : P ⟨0, by omega⟩) (h1 : P ⟨1, by omega⟩) (h2 : P ⟨2, by omega⟩)
    (h3 : P ⟨3, by omega⟩) (h4 : P ⟨4, by omega⟩) (h5 : P ⟨5, by omega⟩)
    (h6 : P ⟨6, by omega⟩) : ∀ i : Fin 7, P i := by
  intro ⟨v, hv⟩
  match v with
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3
  | 4 => exact h4 | 5 => exact h5 | 6 => exact h6 | _ + 7 => omega

private theorem fin8_forall (P : Fin 8 → Prop)
    (h0 : P ⟨0, by omega⟩) (h1 : P ⟨1, by omega⟩) (h2 : P ⟨2, by omega⟩)
    (h3 : P ⟨3, by omega⟩) (h4 : P ⟨4, by omega⟩) (h5 : P ⟨5, by omega⟩)
    (h6 : P ⟨6, by omega⟩) (h7 : P ⟨7, by omega⟩) : ∀ i : Fin 8, P i := by
  intro ⟨v, hv⟩
  match v with
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3
  | 4 => exact h4 | 5 => exact h5 | 6 => exact h6 | 7 => exact h7 | _ + 8 => omega

private theorem fin9_forall (P : Fin 9 → Prop)
    (h0 : P ⟨0, by omega⟩) (h1 : P ⟨1, by omega⟩) (h2 : P ⟨2, by omega⟩)
    (h3 : P ⟨3, by omega⟩) (h4 : P ⟨4, by omega⟩) (h5 : P ⟨5, by omega⟩)
    (h6 : P ⟨6, by omega⟩) (h7 : P ⟨7, by omega⟩) (h8 : P ⟨8, by omega⟩) :
    ∀ i : Fin 9, P i := by
  intro ⟨v, hv⟩
  match v with
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3 | 4 => exact h4
  | 5 => exact h5 | 6 => exact h6 | 7 => exact h7 | 8 => exact h8 | _ + 9 => omega

private def mkDiagE6Hat : AffineDiagram 7 where
  adj := adjE6Hat
  adj_symm := fun u v => by
    refine fin7_forall (fun u => ∀ v, adjE6Hat u v = adjE6Hat v u) ?_ ?_ ?_ ?_ ?_ ?_ ?_ u v <;>
    · refine fin7_forall (fun v => adjE6Hat _ v = adjE6Hat v _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rfl
  adj_irrefl := fun v => by
    refine fin7_forall (fun v => adjE6Hat v v = false) ?_ ?_ ?_ ?_ ?_ ?_ ?_ v <;> rfl
  delta := deltaE6Hat
  delta_pos := fun v => by
    refine fin7_forall (fun v => 1 ≤ deltaE6Hat v) ?_ ?_ ?_ ?_ ?_ ?_ ?_ v <;> decide
  delta_balanced := fun v => by
    refine fin7_forall (fun v => 2 * (deltaE6Hat v : Int) =
      intSum (fun w => if adjE6Hat v w then (deltaE6Hat w : Int) else 0))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ v <;> rfl

private def mkDiagE7Hat : AffineDiagram 8 where
  adj := adjE7Hat
  adj_symm := fun u v => by
    refine fin8_forall (fun u => ∀ v, adjE7Hat u v = adjE7Hat v u) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ u v <;>
    · refine fin8_forall (fun v => adjE7Hat _ v = adjE7Hat v _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rfl
  adj_irrefl := fun v => by
    refine fin8_forall (fun v => adjE7Hat v v = false) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ v <;> rfl
  delta := deltaE7Hat
  delta_pos := fun v => by
    refine fin8_forall (fun v => 1 ≤ deltaE7Hat v) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ v <;> decide
  delta_balanced := fun v => by
    refine fin8_forall (fun v => 2 * (deltaE7Hat v : Int) =
      intSum (fun w => if adjE7Hat v w then (deltaE7Hat w : Int) else 0))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ v <;> rfl

private def mkDiagE8Hat : AffineDiagram 9 where
  adj := adjE8Hat
  adj_symm := fun u v => by
    refine fin9_forall (fun u => ∀ v, adjE8Hat u v = adjE8Hat v u) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ u v <;>
    · refine fin9_forall (fun v => adjE8Hat _ v = adjE8Hat v _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rfl
  adj_irrefl := fun v => by
    refine fin9_forall (fun v => adjE8Hat v v = false) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ v <;> rfl
  delta := deltaE8Hat
  delta_pos := fun v => by
    refine fin9_forall (fun v => 1 ≤ deltaE8Hat v) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ v <;> decide
  delta_balanced := fun v => by
    refine fin9_forall (fun v => 2 * (deltaE8Hat v : Int) =
      intSum (fun w => if adjE8Hat v w then (deltaE8Hat w : Int) else 0))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ v <;> rfl

private theorem hasKronecker_of_orientAt {n : Nat} (D : AffineDiagram n) (v : Fin n)
    (isOut : Fin n → Bool)
    (h : outDeltaSum (orientAt D v isOut) v = (D.delta v : Int) - 1) :
    ∃ ori : Orientation D, HasKroneckerEulerPairing ori v :=
  ⟨orientAt D v isOut, ((part1_general_theory n D (orientAt D v isOut)).2 v).2.2.2.2.1.mpr (Or.inl h)⟩

private theorem part2_exceptional_classification :
    ∃ (E6 : AffineDiagram 7) (E7 : AffineDiagram 8) (E8 : AffineDiagram 9),
      (E6.adj = adjE6Hat ∧ E6.delta = deltaE6Hat) ∧
      (E7.adj = adjE7Hat ∧ E7.delta = deltaE7Hat) ∧
      (E8.adj = adjE8Hat ∧ E8.delta = deltaE8Hat) ∧
      (∀ v : Fin 7, ∃ ori : Orientation E6, HasKroneckerEulerPairing ori v) ∧
      (∀ v : Fin 8, (∃ ori : Orientation E7, HasKroneckerEulerPairing ori v) ↔ v.val ≠ 7) ∧
      (∀ ori : Orientation E7,
        let e7 := basisVec (⟨7, by omega⟩ : Fin 8)
        let d7 := fun i => deltaVec E7 i - e7 i
        (eulerForm ori e7 d7 = -3 ∧ eulerForm ori d7 e7 = 1) ∨
        (eulerForm ori e7 d7 = 1 ∧ eulerForm ori d7 e7 = -3)) ∧
      (∀ v : Fin 9, (∃ ori : Orientation E8, HasKroneckerEulerPairing ori v) ↔ v.val ≤ 5) := by
  refine ⟨mkDiagE6Hat, mkDiagE7Hat, mkDiagE8Hat, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
  · -- E_6^: all 7 vertices admit a Kronecker orientation
    refine fin7_forall (fun v => ∃ ori : Orientation mkDiagE6Hat, HasKroneckerEulerPairing ori v)
      (hasKronecker_of_orientAt mkDiagE6Hat ⟨0, by omega⟩ (fun w => decide (w.val = 1)) rfl)
      (hasKronecker_of_orientAt mkDiagE6Hat ⟨1, by omega⟩ (fun w => decide (w.val = 2)) rfl)
      (hasKronecker_of_orientAt mkDiagE6Hat ⟨2, by omega⟩ (fun _ => false) rfl)
      (hasKronecker_of_orientAt mkDiagE6Hat ⟨3, by omega⟩ (fun w => decide (w.val = 4)) rfl)
      (hasKronecker_of_orientAt mkDiagE6Hat ⟨4, by omega⟩ (fun _ => false) rfl)
      (hasKronecker_of_orientAt mkDiagE6Hat ⟨5, by omega⟩ (fun w => decide (w.val = 6)) rfl)
      (hasKronecker_of_orientAt mkDiagE6Hat ⟨6, by omega⟩ (fun _ => false) rfl)
  · -- E_7^: v admits a Kronecker orientation iff v.val ≠ 7
    have h7_obstr : ¬ ∃ ori : Orientation mkDiagE7Hat, HasKroneckerEulerPairing ori ⟨7, by omega⟩ := by
      rintro ⟨ori, hori⟩
      have hval1 : ∀ u : Fin 8, mkDiagE7Hat.adj ⟨7, by omega⟩ u = true ↔ u = ⟨3, by omega⟩ := by
        refine fin8_forall (fun u => adjE7Hat ⟨7, by omega⟩ u = true ↔ u = ⟨3, by omega⟩)
          ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide
      exact (((part1_general_theory 8 mkDiagE7Hat ori).2 ⟨7, by omega⟩).2.2.2.2.2 ⟨3, by omega⟩
        hval1 (by decide)).1 hori
    refine fin8_forall (fun v => (∃ ori : Orientation mkDiagE7Hat, HasKroneckerEulerPairing ori v) ↔ v.val ≠ 7)
      ⟨fun _ => by decide, fun _ => hasKronecker_of_orientAt mkDiagE7Hat ⟨0, by omega⟩ (fun _ => false) rfl⟩
      ⟨fun _ => by decide, fun _ => hasKronecker_of_orientAt mkDiagE7Hat ⟨1, by omega⟩ (fun w => decide (w.val = 0)) rfl⟩
      ⟨fun _ => by decide, fun _ => hasKronecker_of_orientAt mkDiagE7Hat ⟨2, by omega⟩ (fun w => decide (w.val = 1)) rfl⟩
      ⟨fun _ => by decide, fun _ => hasKronecker_of_orientAt mkDiagE7Hat ⟨3, by omega⟩ (fun w => decide (w.val = 2)) rfl⟩
      ⟨fun _ => by decide, fun _ => hasKronecker_of_orientAt mkDiagE7Hat ⟨4, by omega⟩ (fun w => decide (w.val = 5)) rfl⟩
      ⟨fun _ => by decide, fun _ => hasKronecker_of_orientAt mkDiagE7Hat ⟨5, by omega⟩ (fun w => decide (w.val = 6)) rfl⟩
      ⟨fun _ => by decide, fun _ => hasKronecker_of_orientAt mkDiagE7Hat ⟨6, by omega⟩ (fun _ => false) rfl⟩
      ⟨fun h => absurd h h7_obstr, fun h => absurd rfl h⟩
  · -- E_7^ at v = 7: exact Euler pairing is (-3, 1) or (1, -3) for every orientation
    intro ori
    have he1 : eulerForm ori (basisVec (⟨7, by omega⟩ : Fin 8))
        (fun i => deltaVec mkDiagE7Hat i - basisVec (⟨7, by omega⟩ : Fin 8) i) =
        2 - outDeltaSum ori ⟨7, by omega⟩ - 1 := by
      rw [eulerForm_sub_right, eulerForm_basis_delta, eulerForm_basis_self]; rfl
    have he2 : eulerForm ori
        (fun i => deltaVec mkDiagE7Hat i - basisVec (⟨7, by omega⟩ : Fin 8) i)
        (basisVec (⟨7, by omega⟩ : Fin 8)) =
        outDeltaSum ori ⟨7, by omega⟩ - 2 - 1 := by
      have hsym := eulerForm_symm ori (deltaVec mkDiagE7Hat) (basisVec (⟨7, by omega⟩ : Fin 8))
      rw [cartanForm_delta_basis] at hsym
      rw [eulerForm_sub_left, eulerForm_basis_self]
      have hbd := eulerForm_basis_delta ori (⟨7, by omega⟩ : Fin 8)
      have hd7 : (mkDiagE7Hat.delta ⟨7, by omega⟩ : Int) = 2 := rfl
      rw [hd7] at hbd
      omega
    have hout : outDeltaSum ori ⟨7, by omega⟩ = if ori.arrow ⟨7, by omega⟩ ⟨3, by omega⟩ then 4 else 0 := by
      dsimp only [outDeltaSum]
      rw [intSum_single ⟨3, by omega⟩]
      · rfl
      · intro u hu
        cases h : ori.arrow ⟨7, by omega⟩ u with
        | false => rfl
        | true =>
          have hadj := ori.arrow_edge ⟨7, by omega⟩ u h
          have hval1 : ∀ x : Fin 8, adjE7Hat ⟨7, by omega⟩ x = true → x = ⟨3, by omega⟩ := by
            refine fin8_forall (fun x => adjE7Hat ⟨7, by omega⟩ x = true → x = ⟨3, by omega⟩)
              ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (intro hx; first | rfl | cases hx)
          exact absurd (hval1 u hadj) hu
    dsimp only
    rw [he1, he2, hout]
    cases ori.arrow ⟨7, by omega⟩ ⟨3, by omega⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  · -- E_8^: v admits a Kronecker orientation iff v.val <= 5
    have h6_obstr : ¬ ∃ ori : Orientation mkDiagE8Hat, HasKroneckerEulerPairing ori ⟨6, by omega⟩ := by
      rintro ⟨ori, hori⟩
      have hcrit := ((part1_general_theory 9 mkDiagE8Hat ori).2 ⟨6, by omega⟩).2.2.2.2.1.mp hori
      have hout : outDeltaSum ori ⟨6, by omega⟩ =
          (if ori.arrow ⟨6, by omega⟩ ⟨5, by omega⟩ then 6 else 0) +
          (if ori.arrow ⟨6, by omega⟩ ⟨7, by omega⟩ then 2 else 0) := by
        dsimp only [outDeltaSum, intSum, intSumAux, mkDiagE8Hat, deltaE8Hat]
        have hzero : ∀ u : Fin 9, u ≠ ⟨5, by omega⟩ → u ≠ ⟨7, by omega⟩ →
            ori.arrow ⟨6, by omega⟩ u = false := by
          intro u h5 h7
          cases h : ori.arrow ⟨6, by omega⟩ u with
          | false => rfl
          | true =>
            have hadj := ori.arrow_edge ⟨6, by omega⟩ u h
            have hnbr : ∀ x : Fin 9, adjE8Hat ⟨6, by omega⟩ x = true →
                x = ⟨5, by omega⟩ ∨ x = ⟨7, by omega⟩ := by
              refine fin9_forall (fun x => adjE8Hat ⟨6, by omega⟩ x = true →
                  x = ⟨5, by omega⟩ ∨ x = ⟨7, by omega⟩)
                ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide
            rcases hnbr u hadj with rfl | rfl
            · exact absurd rfl h5
            · exact absurd rfl h7
        rw [hzero ⟨0, by omega⟩ (by decide) (by decide),
            hzero ⟨1, by omega⟩ (by decide) (by decide),
            hzero ⟨2, by omega⟩ (by decide) (by decide),
            hzero ⟨3, by omega⟩ (by decide) (by decide),
            hzero ⟨4, by omega⟩ (by decide) (by decide),
            hzero ⟨6, by omega⟩ (by decide) (by decide),
            hzero ⟨8, by omega⟩ (by decide) (by decide)]
        cases ori.arrow ⟨6, by omega⟩ ⟨5, by omega⟩ <;>
          cases ori.arrow ⟨6, by omega⟩ ⟨7, by omega⟩ <;> rfl
      rw [hout] at hcrit
      cases h5 : ori.arrow ⟨6, by omega⟩ ⟨5, by omega⟩ <;>
        cases h7 : ori.arrow ⟨6, by omega⟩ ⟨7, by omega⟩ <;>
        (rw [h5, h7] at hcrit; exact absurd hcrit (by decide))
    have h7_obstr : ¬ ∃ ori : Orientation mkDiagE8Hat, HasKroneckerEulerPairing ori ⟨7, by omega⟩ := by
      rintro ⟨ori, hori⟩
      have hval1 : ∀ u : Fin 9, mkDiagE8Hat.adj ⟨7, by omega⟩ u = true ↔ u = ⟨6, by omega⟩ := by
        refine fin9_forall (fun u => adjE8Hat ⟨7, by omega⟩ u = true ↔ u = ⟨6, by omega⟩)
          ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide
      exact (((part1_general_theory 9 mkDiagE8Hat ori).2 ⟨7, by omega⟩).2.2.2.2.2 ⟨6, by omega⟩
        hval1 (by decide)).1 hori
    have h8_obstr : ¬ ∃ ori : Orientation mkDiagE8Hat, HasKroneckerEulerPairing ori ⟨8, by omega⟩ := by
      rintro ⟨ori, hori⟩
      have hval1 : ∀ u : Fin 9, mkDiagE8Hat.adj ⟨8, by omega⟩ u = true ↔ u = ⟨5, by omega⟩ := by
        refine fin9_forall (fun u => adjE8Hat ⟨8, by omega⟩ u = true ↔ u = ⟨5, by omega⟩)
          ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide
      exact (((part1_general_theory 9 mkDiagE8Hat ori).2 ⟨8, by omega⟩).2.2.2.2.2 ⟨5, by omega⟩
        hval1 (by decide)).1 hori
    refine fin9_forall (fun v => (∃ ori : Orientation mkDiagE8Hat, HasKroneckerEulerPairing ori v) ↔ v.val ≤ 5)
      ⟨fun _ => by decide, fun _ => hasKronecker_of_orientAt mkDiagE8Hat ⟨0, by omega⟩ (fun _ => false) rfl⟩
      ⟨fun _ => by decide, fun _ => hasKronecker_of_orientAt mkDiagE8Hat ⟨1, by omega⟩ (fun w => decide (w.val = 0)) rfl⟩
      ⟨fun _ => by decide, fun _ => hasKronecker_of_orientAt mkDiagE8Hat ⟨2, by omega⟩ (fun w => decide (w.val = 1)) rfl⟩
      ⟨fun _ => by decide, fun _ => hasKronecker_of_orientAt mkDiagE8Hat ⟨3, by omega⟩ (fun w => decide (w.val = 2)) rfl⟩
      ⟨fun _ => by decide, fun _ => hasKronecker_of_orientAt mkDiagE8Hat ⟨4, by omega⟩ (fun w => decide (w.val = 3)) rfl⟩
      ⟨fun _ => by decide, fun _ => hasKronecker_of_orientAt mkDiagE8Hat ⟨5, by omega⟩ (fun w => decide (w.val = 4)) rfl⟩
      ⟨fun h => absurd h h6_obstr, fun h => absurd h (by decide)⟩
      ⟨fun h => absurd h h7_obstr, fun h => absurd h (by decide)⟩
      ⟨fun h => absurd h h8_obstr, fun h => absurd h (by decide)⟩

-- ============================================================================
-- 4. Part 3 & Part 4: Positive Resolution via BGP / Weyl Reflections
-- ============================================================================

private theorem cartanForm_sub_left {n : Nat} (D : AffineDiagram n) (α1 α2 β : Fin n → Int) :
    cartanForm D (fun i => α1 i - α2 i) β = cartanForm D α1 β - cartanForm D α2 β := by
  dsimp only [cartanForm]
  have h1 : intSum (fun i => (α1 i - α2 i) * β i) =
      intSum (fun i => α1 i * β i) - intSum (fun i => α2 i * β i) := by
    rw [← intSum_sub]; apply intSum_congr; intro i; exact Int.sub_mul (α1 i) (α2 i) (β i)
  have h2 :
      intSum (fun i => intSum (fun j => if D.adj i j then (α1 i - α2 i) * β j else 0)) =
      intSum (fun i => intSum (fun j => if D.adj i j then α1 i * β j else 0)) -
      intSum (fun i => intSum (fun j => if D.adj i j then α2 i * β j else 0)) := by
    rw [← intSum_sub]; apply intSum_congr; intro i
    rw [← intSum_sub]; apply intSum_congr; intro j
    cases D.adj i j
    · rfl
    · exact Int.sub_mul (α1 i) (α2 i) (β j)
  rw [h1, h2]; omega

private theorem cartanForm_smul_left {n : Nat} (D : AffineDiagram n) (c : Int) (α β : Fin n → Int) :
    cartanForm D (fun i => c * α i) β = c * cartanForm D α β := by
  dsimp only [cartanForm]
  have h1 : intSum (fun i => (c * α i) * β i) = c * intSum (fun i => α i * β i) := by
    rw [intSum_mul_left]; apply intSum_congr; intro i; exact Int.mul_assoc c (α i) (β i)
  have h2 :
      intSum (fun i => intSum (fun j => if D.adj i j then (c * α i) * β j else 0)) =
      c * intSum (fun i => intSum (fun j => if D.adj i j then α i * β j else 0)) := by
    rw [intSum_mul_left]
    apply intSum_congr; intro i
    rw [intSum_mul_left]
    apply intSum_congr; intro j
    cases D.adj i j
    · exact (Int.mul_zero c).symm
    · exact Int.mul_assoc c (α i) (β j)
  rw [h1, h2, Int.mul_sub, ← Int.mul_assoc, Int.mul_comm 2 c, Int.mul_assoc]

private theorem cartanForm_add_left {n : Nat} (D : AffineDiagram n) (α1 α2 β : Fin n → Int) :
    cartanForm D (fun i => α1 i + α2 i) β = cartanForm D α1 β + cartanForm D α2 β := by
  dsimp only [cartanForm]
  have h1 : intSum (fun i => (α1 i + α2 i) * β i) =
      intSum (fun i => α1 i * β i) + intSum (fun i => α2 i * β i) := by
    rw [← intSum_add]; apply intSum_congr; intro i; exact Int.add_mul (α1 i) (α2 i) (β i)
  have h2 :
      intSum (fun i => intSum (fun j => if D.adj i j then (α1 i + α2 i) * β j else 0)) =
      intSum (fun i => intSum (fun j => if D.adj i j then α1 i * β j else 0)) +
      intSum (fun i => intSum (fun j => if D.adj i j then α2 i * β j else 0)) := by
    rw [← intSum_add]; apply intSum_congr; intro i
    rw [← intSum_add]; apply intSum_congr; intro j
    cases D.adj i j
    · rfl
    · exact Int.add_mul (α1 i) (α2 i) (β j)
  rw [h1, h2]; omega

private theorem cartanForm_basis_basis {n : Nat} (D : AffineDiagram n) (u v : Fin n) :
    cartanForm D (basisVec u) (basisVec v) =
      if u = v then 2 else if D.adj u v then -1 else 0 := by
  rw [cartanForm_basis_right]
  have hsum : intSum (fun i => if D.adj i v then basisVec u i else 0) =
      if D.adj u v then 1 else 0 := by
    rw [intSum_single u]
    · dsimp only [basisVec]; rw [if_pos rfl]
    · intro i hi
      cases D.adj i v
      · rfl
      · simp only [ite_true, basisVec, if_neg hi]
  rw [hsum]
  dsimp only [basisVec]
  by_cases huv : u = v
  · subst huv; rw [if_pos rfl, if_pos rfl, D.adj_irrefl]; rfl
  · rw [if_neg (fun h => huv h.symm), if_neg huv]
    cases D.adj u v <;> rfl

private theorem weylReflect_invol {n : Nat} (D : AffineDiagram n) (u : Fin n) (α : Fin n → Int) :
    weylReflect D u (weylReflect D u α) = α := by
  funext i
  unfold weylReflect
  rw [cartanForm_sub_left, cartanForm_smul_left, cartanForm_basis_basis, if_pos rfl]
  have h1 : (cartanForm D α (basisVec u) - cartanForm D α (basisVec u) * 2) * basisVec u i =
      - (cartanForm D α (basisVec u) * basisVec u i) := by
    rw [Int.sub_mul, Int.mul_right_comm]; omega
  rw [h1]; omega

private theorem weylReflect_cartan {n : Nat} (D : AffineDiagram n) (u : Fin n) (α β : Fin n → Int) :
    cartanForm D (weylReflect D u α) (weylReflect D u β) = cartanForm D α β := by
  have hright : ∀ γ : Fin n → Int,
      cartanForm D γ (weylReflect D u β) =
      cartanForm D γ β - cartanForm D β (basisVec u) * cartanForm D γ (basisVec u) := fun γ => by
    rw [cartanForm_symm D γ,
        show weylReflect D u β = fun i => β i - cartanForm D β (basisVec u) * basisVec u i from rfl,
        cartanForm_sub_left, cartanForm_smul_left,
        cartanForm_symm D β γ, cartanForm_symm D (basisVec u) γ]
  rw [show weylReflect D u α = fun i => α i - cartanForm D α (basisVec u) * basisVec u i from rfl,
      cartanForm_sub_left, cartanForm_smul_left, hright α, hright (basisVec u),
      cartanForm_basis_basis, if_pos rfl, cartanForm_symm D (basisVec u) β]
  generalize cartanForm D α (basisVec u) = c1
  generalize cartanForm D β (basisVec u) = c2
  have h1 : c1 * (c2 - c2 * 2) = - (c2 * c1) := by
    rw [Int.mul_sub, ← Int.mul_assoc, Int.mul_comm c1 c2]; omega
  rw [h1]; omega

private theorem weylReflect_delta {n : Nat} (D : AffineDiagram n) (u : Fin n) :
    weylReflect D u (deltaVec D) = deltaVec D := by
  funext i
  dsimp only [weylReflect]
  rw [cartanForm_delta_basis, Int.zero_mul]; omega

private theorem weylReflect_adj_basis {n : Nat} (D : AffineDiagram n) (u v : Fin n)
    (hadj : D.adj u v = true) :
    weylReflect D u (weylReflect D v (basisVec u)) = basisVec v := by
  have hne : u ≠ v := fun h => by subst h; rw [D.adj_irrefl] at hadj; cases hadj
  have h1 : weylReflect D v (basisVec u) = fun i => basisVec u i + basisVec v i := by
    funext i
    dsimp only [weylReflect]
    rw [cartanForm_basis_basis, if_neg hne, hadj]; simp only [ite_true]; omega
  rw [h1]
  funext i
  dsimp only [weylReflect]
  rw [cartanForm_add_left, cartanForm_basis_basis, if_pos rfl,
      cartanForm_basis_basis, if_neg hne.symm, D.adj_symm v u, hadj]
  simp only [ite_true]; omega

private theorem weylReflect_linear {n : Nat} (D : AffineDiagram n) (u : Fin n)
    (a b : Int) (α β : Fin n → Int) :
    weylReflect D u (fun i => a * α i + b * β i) =
      fun i => a * weylReflect D u α i + b * weylReflect D u β i := by
  funext i
  dsimp only [weylReflect]
  rw [cartanForm_add_left, cartanForm_smul_left, cartanForm_smul_left,
      Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_assoc, Int.mul_assoc]
  omega

private theorem weylWord_append {n : Nat} (D : AffineDiagram n)
    (w1 w2 : List (Fin n)) (α : Fin n → Int) :
    weylWord D (w1 ++ w2) α = weylWord D w1 (weylWord D w2 α) := by
  induction w1 with
  | nil => rfl
  | cons u us ih =>
    dsimp only [List.cons_append, weylWord]
    rw [ih]

private theorem weylWord_cartan {n : Nat} (D : AffineDiagram n)
    (w : List (Fin n)) (α β : Fin n → Int) :
    cartanForm D (weylWord D w α) (weylWord D w β) = cartanForm D α β := by
  induction w with
  | nil => rfl
  | cons u us ih =>
    dsimp only [weylWord]
    rw [weylReflect_cartan, ih]

private theorem weylWord_delta {n : Nat} (D : AffineDiagram n) (w : List (Fin n)) :
    weylWord D w (deltaVec D) = deltaVec D := by
  induction w with
  | nil => rfl
  | cons u us ih =>
    dsimp only [weylWord]
    rw [ih, weylReflect_delta]

private theorem weylWord_linear {n : Nat} (D : AffineDiagram n) (w : List (Fin n))
    (a b : Int) (α β : Fin n → Int) :
    weylWord D w (fun i => a * α i + b * β i) =
      fun i => a * weylWord D w α i + b * weylWord D w β i := by
  induction w with
  | nil => rfl
  | cons u us ih =>
    dsimp only [weylWord]
    rw [ih, weylReflect_linear]

private theorem pathWeylWord_basis {n : Nat} (D : AffineDiagram n) :
    ∀ (p : List (Fin n)) (u v : Fin n),
      IsAdjPath D p → p.head? = some u → p.getLast? = some v →
      weylWord D (pathWeylWord p) (basisVec u) = basisVec v
  | [], _, _, hpath, _, _ => False.elim hpath
  | [x], u, v, _, hhead, hlast => by
    dsimp only [List.head?, List.getLast?, pathWeylWord, weylWord] at hhead hlast ⊢
    cases hhead; cases hlast; rfl
  | x :: y :: rest, u, v, hpath, hhead, hlast => by
    dsimp only [List.head?] at hhead
    cases hhead
    have hlast' : (y :: rest).getLast? = some v := hlast
    dsimp only [pathWeylWord]
    rw [weylWord_append]
    have hstep : weylWord D [x, y] (basisVec x) = basisVec y :=
      weylReflect_adj_basis D x y hpath.1
    rw [hstep]
    exact pathWeylWord_basis D (y :: rest) y v hpath.2 rfl hlast'

private theorem part3_bgp_resolution (n : Nat) (D : AffineDiagram n) :
    (∀ (u : Fin n) (α β : Fin n → Int),
      weylReflect D u (weylReflect D u α) = α ∧
      cartanForm D (weylReflect D u α) (weylReflect D u β) = cartanForm D α β ∧
      weylReflect D u (deltaVec D) = deltaVec D) ∧
    (∀ (u v : Fin n), D.adj u v = true →
      weylReflect D u (weylReflect D v (basisVec u)) = basisVec v) ∧
    (∀ (u v : Fin n) (p : List (Fin n)),
      IsAdjPath D p → p.head? = some u → p.getLast? = some v →
      (∀ α β : Fin n → Int,
        cartanForm D (weylWord D (pathWeylWord p) α) (weylWord D (pathWeylWord p) β) =
          cartanForm D α β) ∧
      (∀ a b : Int,
        weylWord D (pathWeylWord p) (vertexEmbed D u a b) = vertexEmbed D v a b)) := by
  refine ⟨fun u α β => ⟨weylReflect_invol D u α, weylReflect_cartan D u α β, weylReflect_delta D u⟩,
          weylReflect_adj_basis D, ?_⟩
  intro u v p hpath hhead hlast
  refine ⟨weylWord_cartan D (pathWeylWord p), ?_⟩
  intro a b
  have hform : ∀ x : Fin n, vertexEmbed D x a b = fun i => a * deltaVec D i + (b - a) * basisVec x i := by
    intro x; funext i; dsimp only [vertexEmbed]; rw [Int.mul_sub, Int.sub_mul]; omega
  rw [hform u, hform v, weylWord_linear, weylWord_delta,
      pathWeylWord_basis D p u v hpath hhead hlast]

private theorem part4_e7_conjugation (E7 : AffineDiagram 8)
    (hadj : E7.adj = adjE7Hat) (_hdelta : E7.delta = deltaE7Hat) :
    ∃ w : List (Fin 8), ∀ a b : Int,
      weylWord E7 w (vertexEmbed E7 ⟨0, by omega⟩ a b) = vertexEmbed E7 ⟨7, by omega⟩ a b := by
  let p : List (Fin 8) := [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨7, by omega⟩]
  have hpath : IsAdjPath E7 p := by
    dsimp only [p, IsAdjPath]
    rw [hadj]
    exact ⟨rfl, rfl, rfl, rfl, trivial⟩
  exact ⟨pathWeylWord p, ((part3_bgp_resolution 8 E7).2.2 ⟨0, by omega⟩ ⟨7, by omega⟩ p hpath rfl rfl).2⟩

private theorem part4_e8_conjugation (E8 : AffineDiagram 9)
    (hadj : E8.adj = adjE8Hat) (_hdelta : E8.delta = deltaE8Hat) :
    ∀ v : Fin 9, ∃ w : List (Fin 9), ∀ a b : Int,
      weylWord E8 w (vertexEmbed E8 ⟨0, by omega⟩ a b) = vertexEmbed E8 v a b := by
  have fromPath : ∀ (v : Fin 9) (p : List (Fin 9)),
      IsAdjPath E8 p → p.head? = some ⟨0, by omega⟩ → p.getLast? = some v →
      ∃ w : List (Fin 9), ∀ a b : Int,
        weylWord E8 w (vertexEmbed E8 ⟨0, by omega⟩ a b) = vertexEmbed E8 v a b :=
    fun v p hp hh hl => ⟨pathWeylWord p, ((part3_bgp_resolution 9 E8).2.2 ⟨0, by omega⟩ v p hp hh hl).2⟩
  refine fin9_forall (fun v => ∃ w : List (Fin 9), ∀ a b : Int,
      weylWord E8 w (vertexEmbed E8 ⟨0, by omega⟩ a b) = vertexEmbed E8 v a b)
    (fromPath ⟨0, by omega⟩ [⟨0, by omega⟩] trivial rfl rfl)
    (fromPath ⟨1, by omega⟩ [⟨0, by omega⟩, ⟨1, by omega⟩] (by dsimp only [IsAdjPath]; rw [hadj]; exact ⟨rfl, trivial⟩) rfl rfl)
    (fromPath ⟨2, by omega⟩ [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩]
      (by dsimp only [IsAdjPath]; rw [hadj]; exact ⟨rfl, rfl, trivial⟩) rfl rfl)
    (fromPath ⟨3, by omega⟩ [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩]
      (by dsimp only [IsAdjPath]; rw [hadj]; exact ⟨rfl, rfl, rfl, trivial⟩) rfl rfl)
    (fromPath ⟨4, by omega⟩ [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩]
      (by dsimp only [IsAdjPath]; rw [hadj]; exact ⟨rfl, rfl, rfl, rfl, trivial⟩) rfl rfl)
    (fromPath ⟨5, by omega⟩ [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩]
      (by dsimp only [IsAdjPath]; rw [hadj]; exact ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩) rfl rfl)
    (fromPath ⟨6, by omega⟩ [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩]
      (by dsimp only [IsAdjPath]; rw [hadj]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩) rfl rfl)
    (fromPath ⟨7, by omega⟩ [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩, ⟨7, by omega⟩]
      (by dsimp only [IsAdjPath]; rw [hadj]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩) rfl rfl)
    (fromPath ⟨8, by omega⟩ [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨8, by omega⟩]
      (by dsimp only [IsAdjPath]; rw [hadj]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩) rfl rfl)

end OMA.P_mo_100747

theorem OMA.solution : type_of% @OMA.S_mo_100747.main :=
  ⟨OMA.P_mo_100747.part1_general_theory,
   OMA.P_mo_100747.part2_exceptional_classification,
   OMA.P_mo_100747.part3_bgp_resolution,
   OMA.P_mo_100747.part4_e7_conjugation,
   OMA.P_mo_100747.part4_e8_conjugation⟩
