import OMAStatements.S_mo_151848
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Fin

namespace OMA.P_mo_151848

open OMA.S_mo_151848

private abbrev Seed (k : ℕ) := Fin (k + 1) → Bool
private abbrev Aux (k d : ℕ) := Fin (2 ^ d - 1) → Seed k × Seed k

private lemma card_pos_rat {α : Type*} [Fintype α] [Nonempty α] :
    (0 : ℚ) < (Fintype.card α : ℚ) := by
  exact_mod_cast Fintype.card_pos (α := α)

private lemma card_ne_zero_rat {α : Type*} [Fintype α] [Nonempty α] :
    (Fintype.card α : ℚ) ≠ 0 :=
  ne_of_gt (card_pos_rat (α := α))

private lemma sum_div_rat {ι : Type*} (s : Finset ι) (f : ι → ℚ) (c : ℚ) :
    (∑ x ∈ s, f x) / c = ∑ x ∈ s, f x / c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_div, ih]

private lemma unifAvg_const {α : Type*} [Fintype α] [Nonempty α] (c : ℚ) :
    unifAvg (fun _ : α => c) = c := by
  unfold unifAvg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ c (card_ne_zero_rat (α := α))

private lemma unifAvg_prod {α β : Type*} [Fintype α] [Fintype β] (f : α × β → ℚ) :
    unifAvg f = unifAvg (fun a => unifAvg (fun b => f (a, b))) := by
  unfold unifAvg
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← sum_div_rat,
      div_div, mul_comm (Fintype.card β : ℚ) (Fintype.card α : ℚ)]

private lemma unifAvg_prod_comm {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℚ) :
    unifAvg (fun a => unifAvg (fun b => f a b)) =
      unifAvg (fun b => unifAvg (fun a => f a b)) := by
  unfold unifAvg
  rw [← sum_div_rat, ← sum_div_rat, div_div, div_div,
      Finset.sum_comm, mul_comm (Fintype.card β : ℚ) (Fintype.card α : ℚ)]

private lemma unifAvg_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → ℚ) :
    unifAvg (fun a => f (e a)) = unifAvg f := by
  unfold unifAvg
  rw [Fintype.card_congr e, Fintype.sum_equiv e (fun a => f (e a)) f (fun _ => rfl)]

private lemma unifAvg_sub {α : Type*} [Fintype α] (f g : α → ℚ) :
    unifAvg (fun a => f a - g a) = unifAvg f - unifAvg g := by
  unfold unifAvg
  rw [Finset.sum_sub_distrib, sub_div]

private lemma unifAvg_congr {α : Type*} [Fintype α] {f g : α → ℚ} (h : ∀ a, f a = g a) :
    unifAvg f = unifAvg g := by
  unfold unifAvg
  congr 1
  exact Finset.sum_congr rfl (fun a _ => h a)

private lemma abs_unifAvg_le {α : Type*} [Fintype α] (f : α → ℚ) :
    |unifAvg f| ≤ unifAvg (fun a => |f a|) := by
  unfold unifAvg
  have hle : |∑ x : α, f x| ≤ ∑ x : α, |f x| :=
    Finset.abs_sum_le_sum_abs f Finset.univ
  have hc : (0 : ℚ) ≤ (Fintype.card α : ℚ) := Nat.cast_nonneg _
  by_cases hs : 0 ≤ ∑ x : α, f x
  · rw [abs_of_nonneg (div_nonneg hs hc)]
    rw [abs_of_nonneg hs] at hle
    exact div_le_div_of_nonneg_right hle hc
  · have hsn : ∑ x : α, f x ≤ 0 := le_of_not_ge hs
    rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg hsn hc), ← neg_div]
    rw [abs_of_nonpos hsn] at hle
    exact div_le_div_of_nonneg_right hle hc

private lemma exists_le_of_le_unifAvg {α : Type*} [Fintype α] [Nonempty α]
    {f : α → ℚ} {δ : ℚ} (h : δ ≤ unifAvg f) :
    ∃ a : α, δ ≤ f a := by
  by_contra hnot
  push Not at hnot
  have hsum : ∑ a : α, f a < ∑ _a : α, δ :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun a _ => hnot a)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hcard : (0 : ℚ) < (Fintype.card α : ℚ) := card_pos_rat (α := α)
  have hlt : unifAvg f < δ := by
    unfold unifAvg
    rw [div_lt_iff₀ hcard]
    simpa [mul_comm] using hsum
  exact not_lt_of_ge h hlt

private lemma boolProb_nonneg {α : Type*} [Fintype α] (p : α → Bool) :
    0 ≤ boolProb p := by
  unfold boolProb unifAvg
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Finset.sum_nonneg
  intro x _
  by_cases h : p x = true
  · simp [h]
  · simp [h]

private lemma boolProb_false {α : Type*} [Fintype α] (p : α → Bool)
    (hp : ∀ x, p x = false) :
    boolProb p = 0 := by
  unfold boolProb unifAvg
  simp [hp]

private def splitAuxEquiv {α : Type*} (d : ℕ) :
    (Fin (2 ^ (d + 1) - 1) → α) ≃ α × (Fin (2 ^ d - 1) → α) × (Fin (2 ^ d - 1) → α) where
  toFun aux := (auxRoot aux, auxLeft aux, auxRight aux)
  invFun t j :=
    if h0 : j.1 = 0 then t.1
    else if h1 : j.1 < 2 ^ d then
      t.2.1 ⟨j.1 - 1, by
        have hp : 1 ≤ 2 ^ d := Nat.one_le_two_pow
        omega⟩
    else
      t.2.2 ⟨j.1 - 2 ^ d, by
        have hp : 1 ≤ 2 ^ d := Nat.one_le_two_pow
        have hj : j.1 < 2 ^ (d + 1) - 1 := j.2
        have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ, Nat.mul_two]
        omega⟩
  left_inv aux := by
    funext j
    by_cases h0 : j.1 = 0
    · simp only [h0, ↓reduceDIte, auxRoot]
      exact congrArg aux (Fin.ext h0.symm)
    · by_cases h1 : j.1 < 2 ^ d
      · simp only [h0, h1, ↓reduceDIte, auxLeft]
        exact congrArg aux (Fin.ext (by dsimp only; omega))
      · simp only [h0, h1, ↓reduceDIte, auxRight]
        exact congrArg aux (Fin.ext (by dsimp only; omega))
  right_inv t := by
    rcases t with ⟨r, l, ri⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [auxRoot]
    · funext j
      have h1 : j.1 + 1 ≠ 0 := by omega
      have h2 : j.1 + 1 < 2 ^ d := by
        have hp : 1 ≤ 2 ^ d := Nat.one_le_two_pow
        have hj : j.1 < 2 ^ d - 1 := j.2
        omega
      simp only [auxLeft, h1, h2, ↓reduceDIte]
      exact congrArg l (Fin.ext (by dsimp only; omega))
    · funext j
      have hp : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      have h1 : j.1 + 2 ^ d ≠ 0 := by omega
      have h2 : ¬ (j.1 + 2 ^ d < 2 ^ d) := by omega
      simp only [auxRight, h1, h2, ↓reduceDIte]
      exact congrArg ri (Fin.ext (by dsimp only; omega))

private def combineBranch {α : Type*} {d : ℕ}
    (fL fR : (Fin d → Bool) → α) : (Fin (d + 1) → Bool) → α :=
  fun x => if x 0 = false then fL (fun j => x j.succ) else fR (fun j => x j.succ)

private def splitFunEquiv {α : Type*} (d : ℕ) :
    ((Fin (d + 1) → Bool) → α) ≃ ((Fin d → Bool) → α) × ((Fin d → Bool) → α) where
  toFun f := (fun y => f (Fin.cons false y), fun y => f (Fin.cons true y))
  invFun p := combineBranch p.1 p.2
  left_inv f := by
    funext x
    simp only [combineBranch]
    by_cases hx : x 0 = false
    · simp only [hx, ↓reduceIte]
      exact congrArg f (funext fun i => Fin.cases (by simp [hx]) (fun j => by simp) i)
    · have hxt : x 0 = true := by cases h : x 0 <;> simp_all
      simp only [hxt, Bool.true_eq_false, ↓reduceIte]
      exact congrArg f (funext fun i => Fin.cases (by simp [hxt]) (fun j => by simp) i)
  right_inv p := by
    rcases p with ⟨fL, fR⟩
    refine Prod.ext ?_ ?_
    · funext y
      simp [combineBranch]
    · funext y
      simp [combineBranch]

private def zeroFunEquiv {α : Type*} : ((Fin 0 → Bool) → α) ≃ α where
  toFun f := f Fin.elim0
  invFun a := fun _ => a
  left_inv f := by
    funext x
    exact congrArg f (funext fun i => i.elim0)
  right_inv _ := rfl

private def leavesSplitEquiv (k d : ℕ) :
    ((Fin d → Bool) → Seed k) ≃
      ((Fin d → Bool) → Bool) × ((Fin d → Bool) → (Fin k → Bool)) where
  toFun L := (fun x => L x 0, fun x j => L x j.succ)
  invFun p x := Fin.cons (p.1 x) (p.2 x)
  left_inv L := by
    funext x i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j; simp
  right_inv p := by
    rcases p with ⟨f, g⟩
    refine Prod.ext ?_ ?_
    · funext x; simp
    · funext x j; simp

private lemma ggmTree_zero_eq_ggmEval {k : ℕ}
    (G : Seed k → Seed k × Seed k) :
    ∀ (d : ℕ) (s : Seed k) (aux : Aux k d),
      ggmTree G d 0 s aux = ggmEval G d s
  | 0, _, _ => rfl
  | d + 1, s, aux => by
      funext x
      simp only [ggmTree, ggmEval]
      split_ifs
      · exact congrFun (ggmTree_zero_eq_ggmEval G d (G s).1 (auxLeft aux)) _
      · exact congrFun (ggmTree_zero_eq_ggmEval G d (G s).2 (auxRight aux)) _

private lemma avg_ggmTree_zero {k : ℕ}
    (G : Seed k → Seed k × Seed k) (d : ℕ)
    (F : ((Fin d → Bool) → Seed k) → ℚ) :
    unifAvg (fun p : Seed k × Aux k d => F (ggmTree G d 0 p.1 p.2)) =
      unifAvg (fun s : Seed k => F (ggmEval G d s)) := by
  rw [unifAvg_prod]
  apply unifAvg_congr
  intro s
  trans unifAvg (fun _ : Aux k d => F (ggmEval G d s))
  · apply unifAvg_congr
    intro aux
    rw [ggmTree_zero_eq_ggmEval]
  · exact unifAvg_const _

private lemma avg_ggmTree_full {k : ℕ}
    (G : Seed k → Seed k × Seed k) :
    ∀ (d : ℕ) (F : ((Fin d → Bool) → Seed k) → ℚ),
      unifAvg (fun p : Seed k × Aux k d => F (ggmTree G d (2 ^ d - 1) p.1 p.2)) =
        unifAvg (fun L : (Fin d → Bool) → Seed k => F L)
  | 0, F => by
      rw [unifAvg_prod]
      trans unifAvg (fun s : Seed k => F (zeroFunEquiv.symm s))
      · apply unifAvg_congr
        intro s
        exact unifAvg_const (α := Aux k 0) _
      · exact unifAvg_equiv zeroFunEquiv.symm F
  | d + 1, F => by
      have hsub : 2 ^ (d + 1) - 1 = (2 ^ d - 1 + (2 ^ d - 1)) + 1 := by
        have hp : 1 ≤ 2 ^ d := Nat.one_le_two_pow
        have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ, Nat.mul_two]
        omega
      have hmin : min (2 ^ d - 1 + (2 ^ d - 1)) (2 ^ d - 1) = 2 ^ d - 1 := by omega
      have hdiff : (2 ^ d - 1 + (2 ^ d - 1)) - (2 ^ d - 1) = 2 ^ d - 1 := by omega
      rw [unifAvg_prod]
      have hstep : ∀ s : Seed k,
          unifAvg (fun aux : Aux k (d + 1) => F (ggmTree G (d + 1) (2 ^ (d + 1) - 1) s aux)) =
            unifAvg (fun L : (Fin (d + 1) → Bool) → Seed k => F L) := by
        intro s
        rw [← unifAvg_equiv (splitAuxEquiv d).symm]
        rw [unifAvg_prod]
        trans unifAvg (fun r : Seed k × Seed k =>
          unifAvg (fun auxL : Aux k d =>
            unifAvg (fun auxR : Aux k d =>
              F (combineBranch
                (ggmTree G d (2 ^ d - 1) r.1 auxL)
                (ggmTree G d (2 ^ d - 1) r.2 auxR)))))
        · apply unifAvg_congr
          intro r
          rw [unifAvg_prod]
          apply unifAvg_congr
          intro auxL
          apply unifAvg_congr
          intro auxR
          have hrt : auxRoot ((splitAuxEquiv d).symm (r, auxL, auxR)) = r :=
            congrArg Prod.fst ((splitAuxEquiv d).apply_symm_apply (r, auxL, auxR))
          have hlt : auxLeft ((splitAuxEquiv d).symm (r, auxL, auxR)) = auxL :=
            congrArg (fun t => t.2.1) ((splitAuxEquiv d).apply_symm_apply (r, auxL, auxR))
          have hri : auxRight ((splitAuxEquiv d).symm (r, auxL, auxR)) = auxR :=
            congrArg (fun t => t.2.2) ((splitAuxEquiv d).apply_symm_apply (r, auxL, auxR))
          have htree :
              ggmTree G (d + 1) (2 ^ (d + 1) - 1) s ((splitAuxEquiv d).symm (r, auxL, auxR)) =
                ggmTree G (d + 1) ((2 ^ d - 1 + (2 ^ d - 1)) + 1) s
                  ((splitAuxEquiv d).symm (r, auxL, auxR)) :=
            congrFun (congrFun (congrArg (ggmTree G (d + 1)) hsub) s) _
          rw [htree]
          change F (combineBranch
            (ggmTree G d (min (2 ^ d - 1 + (2 ^ d - 1)) (2 ^ d - 1))
              (auxRoot ((splitAuxEquiv d).symm (r, auxL, auxR))).1
              (auxLeft ((splitAuxEquiv d).symm (r, auxL, auxR))))
            (ggmTree G d ((2 ^ d - 1 + (2 ^ d - 1)) - (2 ^ d - 1))
              (auxRoot ((splitAuxEquiv d).symm (r, auxL, auxR))).2
              (auxRight ((splitAuxEquiv d).symm (r, auxL, auxR))))) = _
          rw [hrt, hlt, hri, hmin, hdiff]
        · rw [unifAvg_prod]
          trans unifAvg (fun r1 : Seed k =>
            unifAvg (fun auxL : Aux k d =>
              unifAvg (fun pR : Seed k × Aux k d =>
                F (combineBranch
                  (ggmTree G d (2 ^ d - 1) r1 auxL)
                  (ggmTree G d (2 ^ d - 1) pR.1 pR.2)))))
          · apply unifAvg_congr
            intro r1
            rw [unifAvg_prod_comm]
            apply unifAvg_congr
            intro auxL
            exact (unifAvg_prod (fun pR : Seed k × Aux k d =>
              F (combineBranch
                (ggmTree G d (2 ^ d - 1) r1 auxL)
                (ggmTree G d (2 ^ d - 1) pR.1 pR.2)))).symm
          · trans unifAvg (fun pL : Seed k × Aux k d =>
              unifAvg (fun LR : (Fin d → Bool) → Seed k =>
                F (combineBranch (ggmTree G d (2 ^ d - 1) pL.1 pL.2) LR)))
            · rw [unifAvg_prod]
              apply unifAvg_congr
              intro r1
              apply unifAvg_congr
              intro auxL
              exact avg_ggmTree_full G d
                (fun LR => F (combineBranch (ggmTree G d (2 ^ d - 1) r1 auxL) LR))
            · rw [unifAvg_prod_comm]
              trans unifAvg (fun LR : (Fin d → Bool) → Seed k =>
                unifAvg (fun LL : (Fin d → Bool) → Seed k =>
                  F (combineBranch LL LR)))
              · apply unifAvg_congr
                intro LR
                exact avg_ggmTree_full G d (fun LL => F (combineBranch LL LR))
              · rw [unifAvg_prod_comm]
                rw [← unifAvg_prod (fun p : ((Fin d → Bool) → Seed k) × ((Fin d → Bool) → Seed k) =>
                  F (combineBranch p.1 p.2))]
                exact unifAvg_equiv (splitFunEquiv d).symm F
      trans unifAvg (fun _ : Seed k => unifAvg (fun L : (Fin (d + 1) → Bool) → Seed k => F L))
      · apply unifAvg_congr
        exact hstep
      · exact unifAvg_const _

private lemma avg_firstBit_leaves {k d : ℕ}
    (F : ((Fin d → Bool) → Bool) → ℚ) :
    unifAvg (fun L : (Fin d → Bool) → Seed k => F (fun x => L x 0)) =
      unifAvg (fun f : (Fin d → Bool) → Bool => F f) := by
  rw [← unifAvg_equiv (leavesSplitEquiv k d).symm]
  rw [unifAvg_prod]
  apply unifAvg_congr
  intro f
  trans unifAvg (fun _ : (Fin d → Bool) → (Fin k → Bool) => F f)
  · apply unifAvg_congr
    intro g
    simp [leavesSplitEquiv]
  · exact unifAvg_const _

private lemma avg_ggmPlug_prg {k : ℕ}
    (G : Seed k → Seed k × Seed k) :
    ∀ (d i : ℕ), i < 2 ^ d - 1 →
      ∀ (F : ((Fin d → Bool) → Seed k) → ℚ),
        unifAvg (fun ω : Aux k d => unifAvg (fun s : Seed k => F (ggmPlug G d i (G s) ω))) =
          unifAvg (fun p : Seed k × Aux k d => F (ggmTree G d i p.1 p.2))
  | 0, i, hi, _ => by simp at hi
  | d + 1, 0, _, F => by
      rw [avg_ggmTree_zero]
      trans unifAvg (fun _ : Aux k (d + 1) => unifAvg (fun s : Seed k => F (ggmEval G (d + 1) s)))
      · apply unifAvg_congr
        intro ω
        apply unifAvg_congr
        intro s
        rfl
      · exact unifAvg_const _
  | d + 1, c + 1, hi, F => by
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ, Nat.mul_two]
      have hp : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      rw [← unifAvg_equiv (splitAuxEquiv d).symm]
      rw [unifAvg_prod]
      have hRHS :
          unifAvg (fun p : Seed k × Aux k (d + 1) => F (ggmTree G (d + 1) (c + 1) p.1 p.2)) =
            unifAvg (fun r : Seed k × Seed k =>
              unifAvg (fun auxL : Aux k d =>
                unifAvg (fun auxR : Aux k d =>
                  F (combineBranch
                    (ggmTree G d (min c (2 ^ d - 1)) r.1 auxL)
                    (ggmTree G d (c - (2 ^ d - 1)) r.2 auxR))))) := by
        rw [unifAvg_prod]
        trans unifAvg (fun _ : Seed k =>
          unifAvg (fun r : Seed k × Seed k =>
            unifAvg (fun auxL : Aux k d =>
              unifAvg (fun auxR : Aux k d =>
                F (combineBranch
                  (ggmTree G d (min c (2 ^ d - 1)) r.1 auxL)
                  (ggmTree G d (c - (2 ^ d - 1)) r.2 auxR))))))
        · apply unifAvg_congr
          intro _
          rw [← unifAvg_equiv (splitAuxEquiv d).symm, unifAvg_prod]
          apply unifAvg_congr
          intro r
          rw [unifAvg_prod]
          apply unifAvg_congr
          intro auxL
          apply unifAvg_congr
          intro auxR
          have hrt : auxRoot ((splitAuxEquiv d).symm (r, auxL, auxR)) = r :=
            congrArg Prod.fst ((splitAuxEquiv d).apply_symm_apply (r, auxL, auxR))
          have hlt : auxLeft ((splitAuxEquiv d).symm (r, auxL, auxR)) = auxL :=
            congrArg (fun t => t.2.1) ((splitAuxEquiv d).apply_symm_apply (r, auxL, auxR))
          have hri : auxRight ((splitAuxEquiv d).symm (r, auxL, auxR)) = auxR :=
            congrArg (fun t => t.2.2) ((splitAuxEquiv d).apply_symm_apply (r, auxL, auxR))
          change F (combineBranch
            (ggmTree G d (min c (2 ^ d - 1))
              (auxRoot ((splitAuxEquiv d).symm (r, auxL, auxR))).1
              (auxLeft ((splitAuxEquiv d).symm (r, auxL, auxR))))
            (ggmTree G d (c - (2 ^ d - 1))
              (auxRoot ((splitAuxEquiv d).symm (r, auxL, auxR))).2
              (auxRight ((splitAuxEquiv d).symm (r, auxL, auxR))))) = _
          rw [hrt, hlt, hri]
        · exact unifAvg_const _
      rw [hRHS]
      by_cases hc : c < 2 ^ d - 1
      · have hmin : min c (2 ^ d - 1) = c := Nat.min_eq_left (le_of_lt hc)
        have hdiff : c - (2 ^ d - 1) = 0 := Nat.sub_eq_zero_of_le (le_of_lt hc)
        trans unifAvg (fun r : Seed k × Seed k =>
          unifAvg (fun auxR : Aux k d =>
            unifAvg (fun auxL : Aux k d =>
              unifAvg (fun s : Seed k =>
                F (combineBranch (ggmPlug G d c (G s) auxL) (ggmEval G d r.2))))))
        · apply unifAvg_congr
          intro r
          rw [unifAvg_prod, unifAvg_prod_comm]
          apply unifAvg_congr
          intro auxR
          apply unifAvg_congr
          intro auxL
          apply unifAvg_congr
          intro s
          have hrt : auxRoot ((splitAuxEquiv d).symm (r, auxL, auxR)) = r :=
            congrArg Prod.fst ((splitAuxEquiv d).apply_symm_apply (r, auxL, auxR))
          have hlt : auxLeft ((splitAuxEquiv d).symm (r, auxL, auxR)) = auxL :=
            congrArg (fun t => t.2.1) ((splitAuxEquiv d).apply_symm_apply (r, auxL, auxR))
          change F (fun x =>
            if c < 2 ^ d - 1 then
              if x 0 = false then
                ggmPlug G d c (G s) (auxLeft ((splitAuxEquiv d).symm (r, auxL, auxR))) (fun j => x j.succ)
              else
                ggmEval G d (auxRoot ((splitAuxEquiv d).symm (r, auxL, auxR))).2 (fun j => x j.succ)
            else _) = _
          simp only [hc, ↓reduceIte, hrt, hlt]
          rfl
        · rw [unifAvg_prod]
          trans unifAvg (fun r2 : Seed k =>
            unifAvg (fun auxR : Aux k d =>
              unifAvg (fun pL : Seed k × Aux k d =>
                F (combineBranch (ggmTree G d c pL.1 pL.2) (ggmEval G d r2)))))
          · rw [unifAvg_prod_comm]
            apply unifAvg_congr
            intro r2
            trans unifAvg (fun _ : Seed k =>
              unifAvg (fun auxR : Aux k d =>
                unifAvg (fun pL : Seed k × Aux k d =>
                  F (combineBranch (ggmTree G d c pL.1 pL.2) (ggmEval G d r2)))))
            · apply unifAvg_congr
              intro _
              apply unifAvg_congr
              intro auxR
              exact avg_ggmPlug_prg G d c hc (fun LL => F (combineBranch LL (ggmEval G d r2)))
            · exact unifAvg_const _
          · trans unifAvg (fun r2 : Seed k =>
              unifAvg (fun r1 : Seed k =>
                unifAvg (fun auxL : Aux k d =>
                  unifAvg (fun auxR : Aux k d =>
                    F (combineBranch (ggmTree G d c r1 auxL) (ggmEval G d r2))))))
            · apply unifAvg_congr
              intro r2
              trans unifAvg (fun auxR : Aux k d =>
                unifAvg (fun r1 : Seed k =>
                  unifAvg (fun auxL : Aux k d =>
                    F (combineBranch (ggmTree G d c r1 auxL) (ggmEval G d r2)))))
              · apply unifAvg_congr
                intro auxR
                exact unifAvg_prod _
              · rw [unifAvg_prod_comm]
                apply unifAvg_congr
                intro r1
                exact unifAvg_prod_comm _
            · rw [unifAvg_prod_comm]
              symm
              rw [unifAvg_prod]
              apply unifAvg_congr
              intro r1
              apply unifAvg_congr
              intro r2
              apply unifAvg_congr
              intro auxL
              apply unifAvg_congr
              intro auxR
              rw [hmin, hdiff, ggmTree_zero_eq_ggmEval]
      · have hc2 : c - (2 ^ d - 1) < 2 ^ d - 1 := by omega
        have hmin : min c (2 ^ d - 1) = 2 ^ d - 1 := Nat.min_eq_right (le_of_not_gt hc)
        trans unifAvg (fun r : Seed k × Seed k =>
          unifAvg (fun auxL : Aux k d =>
            unifAvg (fun auxR : Aux k d =>
              unifAvg (fun s : Seed k =>
                F (combineBranch
                  (ggmTree G d (2 ^ d - 1) r.1 auxL)
                  (ggmPlug G d (c - (2 ^ d - 1)) (G s) auxR))))))
        · apply unifAvg_congr
          intro r
          rw [unifAvg_prod]
          apply unifAvg_congr
          intro auxL
          apply unifAvg_congr
          intro auxR
          apply unifAvg_congr
          intro s
          have hrt : auxRoot ((splitAuxEquiv d).symm (r, auxL, auxR)) = r :=
            congrArg Prod.fst ((splitAuxEquiv d).apply_symm_apply (r, auxL, auxR))
          have hlt : auxLeft ((splitAuxEquiv d).symm (r, auxL, auxR)) = auxL :=
            congrArg (fun t => t.2.1) ((splitAuxEquiv d).apply_symm_apply (r, auxL, auxR))
          have hri : auxRight ((splitAuxEquiv d).symm (r, auxL, auxR)) = auxR :=
            congrArg (fun t => t.2.2) ((splitAuxEquiv d).apply_symm_apply (r, auxL, auxR))
          change F (fun x =>
            if c < 2 ^ d - 1 then _
            else
              if x 0 = false then
                ggmTree G d (2 ^ d - 1) (auxRoot ((splitAuxEquiv d).symm (r, auxL, auxR))).1
                  (auxLeft ((splitAuxEquiv d).symm (r, auxL, auxR))) (fun j => x j.succ)
              else
                ggmPlug G d (c - (2 ^ d - 1)) (G s)
                  (auxRight ((splitAuxEquiv d).symm (r, auxL, auxR))) (fun j => x j.succ)) = _
          simp only [hc, ↓reduceIte, hrt, hlt, hri]
          rfl
        · rw [unifAvg_prod]
          trans unifAvg (fun r1 : Seed k =>
            unifAvg (fun auxL : Aux k d =>
              unifAvg (fun pR : Seed k × Aux k d =>
                F (combineBranch
                  (ggmTree G d (2 ^ d - 1) r1 auxL)
                  (ggmTree G d (c - (2 ^ d - 1)) pR.1 pR.2)))))
          · apply unifAvg_congr
            intro r1
            trans unifAvg (fun _ : Seed k =>
              unifAvg (fun auxL : Aux k d =>
                unifAvg (fun pR : Seed k × Aux k d =>
                  F (combineBranch
                    (ggmTree G d (2 ^ d - 1) r1 auxL)
                    (ggmTree G d (c - (2 ^ d - 1)) pR.1 pR.2)))))
            · apply unifAvg_congr
              intro _
              apply unifAvg_congr
              intro auxL
              exact avg_ggmPlug_prg G d (c - (2 ^ d - 1)) hc2
                (fun LR => F (combineBranch (ggmTree G d (2 ^ d - 1) r1 auxL) LR))
            · exact unifAvg_const _
          · symm
            rw [unifAvg_prod]
            symm
            apply unifAvg_congr
            intro r1
            trans unifAvg (fun auxL : Aux k d =>
              unifAvg (fun r2 : Seed k =>
                unifAvg (fun auxR : Aux k d =>
                  F (combineBranch
                    (ggmTree G d (2 ^ d - 1) r1 auxL)
                    (ggmTree G d (c - (2 ^ d - 1)) r2 auxR)))))
            · apply unifAvg_congr
              intro auxL
              exact unifAvg_prod _
            · rw [unifAvg_prod_comm]
              apply unifAvg_congr
              intro r2
              apply unifAvg_congr
              intro auxL
              apply unifAvg_congr
              intro auxR
              rw [hmin]

private lemma avg_ggmPlug_unif {k : ℕ}
    (G : Seed k → Seed k × Seed k) :
    ∀ (d i : ℕ), i < 2 ^ d - 1 →
      ∀ (F : ((Fin d → Bool) → Seed k) → ℚ),
        unifAvg (fun ω : Aux k d => unifAvg (fun z : Seed k × Seed k => F (ggmPlug G d i z ω))) =
          unifAvg (fun p : Seed k × Aux k d => F (ggmTree G d (i + 1) p.1 p.2))
  | 0, i, hi, _ => by simp at hi
  | d + 1, 0, _, F => by
      have hLHS :
          unifAvg (fun ω : Aux k (d + 1) =>
            unifAvg (fun z : Seed k × Seed k => F (ggmPlug G (d + 1) 0 z ω))) =
            unifAvg (fun z : Seed k × Seed k =>
              F (combineBranch (ggmEval G d z.1) (ggmEval G d z.2))) := by
        trans unifAvg (fun _ : Aux k (d + 1) =>
          unifAvg (fun z : Seed k × Seed k =>
            F (combineBranch (ggmEval G d z.1) (ggmEval G d z.2))))
        · apply unifAvg_congr
          intro ω
          apply unifAvg_congr
          intro z
          rfl
        · exact unifAvg_const _
      rw [hLHS]
      symm
      rw [unifAvg_prod]
      trans unifAvg (fun _ : Seed k =>
        unifAvg (fun z : Seed k × Seed k =>
          F (combineBranch (ggmEval G d z.1) (ggmEval G d z.2))))
      · apply unifAvg_congr
        intro _
        rw [← unifAvg_equiv (splitAuxEquiv d).symm, unifAvg_prod]
        apply unifAvg_congr
        intro r
        trans unifAvg (fun _ : Aux k d × Aux k d =>
          F (combineBranch (ggmEval G d r.1) (ggmEval G d r.2)))
        · apply unifAvg_congr
          intro p
          have hrt : auxRoot ((splitAuxEquiv d).symm (r, p.1, p.2)) = r :=
            congrArg Prod.fst ((splitAuxEquiv d).apply_symm_apply (r, p.1, p.2))
          have hlt : auxLeft ((splitAuxEquiv d).symm (r, p.1, p.2)) = p.1 :=
            congrArg (fun t => t.2.1) ((splitAuxEquiv d).apply_symm_apply (r, p.1, p.2))
          have hri : auxRight ((splitAuxEquiv d).symm (r, p.1, p.2)) = p.2 :=
            congrArg (fun t => t.2.2) ((splitAuxEquiv d).apply_symm_apply (r, p.1, p.2))
          change F (combineBranch
            (ggmTree G d (min 0 (2 ^ d - 1))
              (auxRoot ((splitAuxEquiv d).symm (r, p.1, p.2))).1
              (auxLeft ((splitAuxEquiv d).symm (r, p.1, p.2))))
            (ggmTree G d (0 - (2 ^ d - 1))
              (auxRoot ((splitAuxEquiv d).symm (r, p.1, p.2))).2
              (auxRight ((splitAuxEquiv d).symm (r, p.1, p.2))))) = _
          rw [hrt, hlt, hri, Nat.zero_min, Nat.zero_sub,
              ggmTree_zero_eq_ggmEval, ggmTree_zero_eq_ggmEval]
        · exact unifAvg_const _
      · exact unifAvg_const _
  | d + 1, c + 1, hi, F => by
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ, Nat.mul_two]
      have hp : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      rw [← unifAvg_equiv (splitAuxEquiv d).symm]
      rw [unifAvg_prod]
      have hRHS :
          unifAvg (fun p : Seed k × Aux k (d + 1) => F (ggmTree G (d + 1) (c + 2) p.1 p.2)) =
            unifAvg (fun r : Seed k × Seed k =>
              unifAvg (fun auxL : Aux k d =>
                unifAvg (fun auxR : Aux k d =>
                  F (combineBranch
                    (ggmTree G d (min (c + 1) (2 ^ d - 1)) r.1 auxL)
                    (ggmTree G d ((c + 1) - (2 ^ d - 1)) r.2 auxR))))) := by
        rw [unifAvg_prod]
        trans unifAvg (fun _ : Seed k =>
          unifAvg (fun r : Seed k × Seed k =>
            unifAvg (fun auxL : Aux k d =>
              unifAvg (fun auxR : Aux k d =>
                F (combineBranch
                  (ggmTree G d (min (c + 1) (2 ^ d - 1)) r.1 auxL)
                  (ggmTree G d ((c + 1) - (2 ^ d - 1)) r.2 auxR))))))
        · apply unifAvg_congr
          intro _
          rw [← unifAvg_equiv (splitAuxEquiv d).symm, unifAvg_prod]
          apply unifAvg_congr
          intro r
          rw [unifAvg_prod]
          apply unifAvg_congr
          intro auxL
          apply unifAvg_congr
          intro auxR
          have hrt : auxRoot ((splitAuxEquiv d).symm (r, auxL, auxR)) = r :=
            congrArg Prod.fst ((splitAuxEquiv d).apply_symm_apply (r, auxL, auxR))
          have hlt : auxLeft ((splitAuxEquiv d).symm (r, auxL, auxR)) = auxL :=
            congrArg (fun t => t.2.1) ((splitAuxEquiv d).apply_symm_apply (r, auxL, auxR))
          have hri : auxRight ((splitAuxEquiv d).symm (r, auxL, auxR)) = auxR :=
            congrArg (fun t => t.2.2) ((splitAuxEquiv d).apply_symm_apply (r, auxL, auxR))
          change F (combineBranch
            (ggmTree G d (min (c + 1) (2 ^ d - 1))
              (auxRoot ((splitAuxEquiv d).symm (r, auxL, auxR))).1
              (auxLeft ((splitAuxEquiv d).symm (r, auxL, auxR))))
            (ggmTree G d ((c + 1) - (2 ^ d - 1))
              (auxRoot ((splitAuxEquiv d).symm (r, auxL, auxR))).2
              (auxRight ((splitAuxEquiv d).symm (r, auxL, auxR))))) = _
          rw [hrt, hlt, hri]
        · exact unifAvg_const _
      rw [hRHS]
      by_cases hc : c < 2 ^ d - 1
      · have hmin : min (c + 1) (2 ^ d - 1) = c + 1 := Nat.min_eq_left hc
        have hdiff : (c + 1) - (2 ^ d - 1) = 0 := Nat.sub_eq_zero_of_le hc
        trans unifAvg (fun r : Seed k × Seed k =>
          unifAvg (fun auxR : Aux k d =>
            unifAvg (fun auxL : Aux k d =>
              unifAvg (fun z : Seed k × Seed k =>
                F (combineBranch (ggmPlug G d c z auxL) (ggmEval G d r.2))))))
        · apply unifAvg_congr
          intro r
          rw [unifAvg_prod, unifAvg_prod_comm]
          apply unifAvg_congr
          intro auxR
          apply unifAvg_congr
          intro auxL
          apply unifAvg_congr
          intro z
          have hrt : auxRoot ((splitAuxEquiv d).symm (r, auxL, auxR)) = r :=
            congrArg Prod.fst ((splitAuxEquiv d).apply_symm_apply (r, auxL, auxR))
          have hlt : auxLeft ((splitAuxEquiv d).symm (r, auxL, auxR)) = auxL :=
            congrArg (fun t => t.2.1) ((splitAuxEquiv d).apply_symm_apply (r, auxL, auxR))
          change F (fun x =>
            if c < 2 ^ d - 1 then
              if x 0 = false then
                ggmPlug G d c z (auxLeft ((splitAuxEquiv d).symm (r, auxL, auxR))) (fun j => x j.succ)
              else
                ggmEval G d (auxRoot ((splitAuxEquiv d).symm (r, auxL, auxR))).2 (fun j => x j.succ)
            else _) = _
          simp only [hc, ↓reduceIte, hrt, hlt]
          rfl
        · rw [unifAvg_prod]
          trans unifAvg (fun r2 : Seed k =>
            unifAvg (fun auxR : Aux k d =>
              unifAvg (fun pL : Seed k × Aux k d =>
                F (combineBranch (ggmTree G d (c + 1) pL.1 pL.2) (ggmEval G d r2)))))
          · rw [unifAvg_prod_comm]
            apply unifAvg_congr
            intro r2
            trans unifAvg (fun _ : Seed k =>
              unifAvg (fun auxR : Aux k d =>
                unifAvg (fun pL : Seed k × Aux k d =>
                  F (combineBranch (ggmTree G d (c + 1) pL.1 pL.2) (ggmEval G d r2)))))
            · apply unifAvg_congr
              intro _
              apply unifAvg_congr
              intro auxR
              exact avg_ggmPlug_unif G d c hc (fun LL => F (combineBranch LL (ggmEval G d r2)))
            · exact unifAvg_const _
          · trans unifAvg (fun r2 : Seed k =>
              unifAvg (fun r1 : Seed k =>
                unifAvg (fun auxL : Aux k d =>
                  unifAvg (fun auxR : Aux k d =>
                    F (combineBranch (ggmTree G d (c + 1) r1 auxL) (ggmEval G d r2))))))
            · apply unifAvg_congr
              intro r2
              trans unifAvg (fun auxR : Aux k d =>
                unifAvg (fun r1 : Seed k =>
                  unifAvg (fun auxL : Aux k d =>
                    F (combineBranch (ggmTree G d (c + 1) r1 auxL) (ggmEval G d r2)))))
              · apply unifAvg_congr
                intro auxR
                exact unifAvg_prod _
              · rw [unifAvg_prod_comm]
                apply unifAvg_congr
                intro r1
                exact unifAvg_prod_comm _
            · rw [unifAvg_prod_comm]
              symm
              rw [unifAvg_prod]
              apply unifAvg_congr
              intro r1
              apply unifAvg_congr
              intro r2
              apply unifAvg_congr
              intro auxL
              apply unifAvg_congr
              intro auxR
              rw [hmin, hdiff, ggmTree_zero_eq_ggmEval]
      · have hc2 : c - (2 ^ d - 1) < 2 ^ d - 1 := by omega
        have hmin : min (c + 1) (2 ^ d - 1) = 2 ^ d - 1 := by omega
        have hdiff : (c + 1) - (2 ^ d - 1) = (c - (2 ^ d - 1)) + 1 := by omega
        trans unifAvg (fun r : Seed k × Seed k =>
          unifAvg (fun auxL : Aux k d =>
            unifAvg (fun auxR : Aux k d =>
              unifAvg (fun z : Seed k × Seed k =>
                F (combineBranch
                  (ggmTree G d (2 ^ d - 1) r.1 auxL)
                  (ggmPlug G d (c - (2 ^ d - 1)) z auxR))))))
        · apply unifAvg_congr
          intro r
          rw [unifAvg_prod]
          apply unifAvg_congr
          intro auxL
          apply unifAvg_congr
          intro auxR
          apply unifAvg_congr
          intro z
          have hrt : auxRoot ((splitAuxEquiv d).symm (r, auxL, auxR)) = r :=
            congrArg Prod.fst ((splitAuxEquiv d).apply_symm_apply (r, auxL, auxR))
          have hlt : auxLeft ((splitAuxEquiv d).symm (r, auxL, auxR)) = auxL :=
            congrArg (fun t => t.2.1) ((splitAuxEquiv d).apply_symm_apply (r, auxL, auxR))
          have hri : auxRight ((splitAuxEquiv d).symm (r, auxL, auxR)) = auxR :=
            congrArg (fun t => t.2.2) ((splitAuxEquiv d).apply_symm_apply (r, auxL, auxR))
          change F (fun x =>
            if c < 2 ^ d - 1 then _
            else
              if x 0 = false then
                ggmTree G d (2 ^ d - 1) (auxRoot ((splitAuxEquiv d).symm (r, auxL, auxR))).1
                  (auxLeft ((splitAuxEquiv d).symm (r, auxL, auxR))) (fun j => x j.succ)
              else
                ggmPlug G d (c - (2 ^ d - 1)) z
                  (auxRight ((splitAuxEquiv d).symm (r, auxL, auxR))) (fun j => x j.succ)) = _
          simp only [hc, ↓reduceIte, hrt, hlt, hri]
          rfl
        · rw [unifAvg_prod]
          trans unifAvg (fun r1 : Seed k =>
            unifAvg (fun auxL : Aux k d =>
              unifAvg (fun pR : Seed k × Aux k d =>
                F (combineBranch
                  (ggmTree G d (2 ^ d - 1) r1 auxL)
                  (ggmTree G d ((c - (2 ^ d - 1)) + 1) pR.1 pR.2)))))
          · apply unifAvg_congr
            intro r1
            trans unifAvg (fun _ : Seed k =>
              unifAvg (fun auxL : Aux k d =>
                unifAvg (fun pR : Seed k × Aux k d =>
                  F (combineBranch
                    (ggmTree G d (2 ^ d - 1) r1 auxL)
                    (ggmTree G d ((c - (2 ^ d - 1)) + 1) pR.1 pR.2)))))
            · apply unifAvg_congr
              intro _
              apply unifAvg_congr
              intro auxL
              exact avg_ggmPlug_unif G d (c - (2 ^ d - 1)) hc2
                (fun LR => F (combineBranch (ggmTree G d (2 ^ d - 1) r1 auxL) LR))
            · exact unifAvg_const _
          · symm
            rw [unifAvg_prod]
            symm
            apply unifAvg_congr
            intro r1
            trans unifAvg (fun auxL : Aux k d =>
              unifAvg (fun r2 : Seed k =>
                unifAvg (fun auxR : Aux k d =>
                  F (combineBranch
                    (ggmTree G d (2 ^ d - 1) r1 auxL)
                    (ggmTree G d ((c - (2 ^ d - 1)) + 1) r2 auxR)))))
            · apply unifAvg_congr
              intro auxL
              exact unifAvg_prod _
            · rw [unifAvg_prod_comm]
              apply unifAvg_congr
              intro r2
              apply unifAvg_congr
              intro auxL
              apply unifAvg_congr
              intro auxR
              rw [hmin, hdiff]

private lemma sum_telescope (h : ℕ → ℚ) :
    ∀ n : ℕ, ∑ i : Fin n, (h (i.1 + 1) - h i.1) = h n - h 0
  | 0 => by simp
  | n + 1 => by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [sum_telescope h n]
      simp [sub_add_sub_cancel']

private lemma abs_telescope (h : ℕ → ℚ) (n : ℕ) :
    |h n - h 0| ≤ ∑ i : Fin n, |h (i.1 + 1) - h i.1| := by
  rw [← sum_telescope h n]
  exact Finset.abs_sum_le_sum_abs (fun i : Fin n => h (i.1 + 1) - h i.1) Finset.univ

private theorem main_proof :
    ∀ (k m : ℕ), 1 ≤ m →
    ∀ (G : (Fin (k + 1) → Bool) → (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool))
      (C : ((Fin m → Bool) → Bool) → Bool),
      (boolProb (fun p : (Fin (k + 1) → Bool) ×
          (Fin (2 ^ m - 1) → (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool)) =>
          C (hybridFunc G m 0 p.1 p.2)) =
        boolProb (fun s => C (ggmFunc G m s))) ∧
      (boolProb (fun p : (Fin (k + 1) → Bool) ×
          (Fin (2 ^ m - 1) → (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool)) =>
          C (hybridFunc G m (2 ^ m - 1) p.1 p.2)) =
        boolProb C) ∧
      (∀ i : ℕ, i < 2 ^ m - 1 →
        (unifAvg (fun ω : Fin (2 ^ m - 1) → (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool) =>
            boolProb (fun s => C (plugFunc G m i (G s) ω))) =
          boolProb (fun p : (Fin (k + 1) → Bool) ×
            (Fin (2 ^ m - 1) → (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool)) =>
            C (hybridFunc G m i p.1 p.2))) ∧
        (unifAvg (fun ω : Fin (2 ^ m - 1) → (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool) =>
            boolProb (fun z => C (plugFunc G m i z ω))) =
          boolProb (fun p : (Fin (k + 1) → Bool) ×
            (Fin (2 ^ m - 1) → (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool)) =>
            C (hybridFunc G m (i + 1) p.1 p.2)))) ∧
      (∃ (i : Fin (2 ^ m - 1))
          (ω : Fin (2 ^ m - 1) → (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool)),
        |boolProb C - boolProb (fun s => C (ggmFunc G m s))| / ((2 ^ m - 1 : ℕ) : ℚ) ≤
          |boolProb (fun z => C (plugFunc G m i.1 z ω)) -
           boolProb (fun s => C (plugFunc G m i.1 (G s) ω))|) ∧
      (∀ δ : ℚ,
        (∀ s, C (ggmFunc G m s) = false) →
        δ ≤ boolProb C →
        ∃ (i : Fin (2 ^ m - 1))
            (ω : Fin (2 ^ m - 1) → (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool)),
          δ / ((2 ^ m - 1 : ℕ) : ℚ) ≤
            |boolProb (fun z => C (plugFunc G m i.1 z ω)) -
             boolProb (fun s => C (plugFunc G m i.1 (G s) ω))|) := by
  intro k m hm G C
  let F : ((Fin m → Bool) → Seed k) → ℚ :=
    fun L => if C (fun x => L x 0) then (1 : ℚ) else 0
  have h1 :
      boolProb (fun p : Seed k × Aux k m => C (hybridFunc G m 0 p.1 p.2)) =
        boolProb (fun s => C (ggmFunc G m s)) :=
    avg_ggmTree_zero G m F
  have h2 :
      boolProb (fun p : Seed k × Aux k m => C (hybridFunc G m (2 ^ m - 1) p.1 p.2)) =
        boolProb C := by
    calc boolProb (fun p : Seed k × Aux k m => C (hybridFunc G m (2 ^ m - 1) p.1 p.2))
        = unifAvg (fun L : (Fin m → Bool) → Seed k => F L) := avg_ggmTree_full G m F
      _ = boolProb C := avg_firstBit_leaves (fun f => if C f then (1 : ℚ) else 0)
  have h3 :
      ∀ i : ℕ, i < 2 ^ m - 1 →
        (unifAvg (fun ω : Aux k m => boolProb (fun s => C (plugFunc G m i (G s) ω))) =
          boolProb (fun p : Seed k × Aux k m => C (hybridFunc G m i p.1 p.2))) ∧
        (unifAvg (fun ω : Aux k m => boolProb (fun z => C (plugFunc G m i z ω))) =
          boolProb (fun p : Seed k × Aux k m => C (hybridFunc G m (i + 1) p.1 p.2))) := by
    intro i hi
    exact ⟨avg_ggmPlug_prg G m i hi F, avg_ggmPlug_unif G m i hi F⟩
  have hTpos : 0 < 2 ^ m - 1 := by
    have h2m : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
    omega
  have : Nonempty (Fin (2 ^ m - 1)) := ⟨⟨0, hTpos⟩⟩
  have h4 :
      ∃ (i : Fin (2 ^ m - 1)) (ω : Aux k m),
        |boolProb C - boolProb (fun s => C (ggmFunc G m s))| / ((2 ^ m - 1 : ℕ) : ℚ) ≤
          |boolProb (fun z => C (plugFunc G m i.1 z ω)) -
           boolProb (fun s => C (plugFunc G m i.1 (G s) ω))| := by
    let hseq : ℕ → ℚ := fun j =>
      boolProb (fun p : Seed k × Aux k m => C (hybridFunc G m j p.1 p.2))
    have htele :
        |boolProb C - boolProb (fun s => C (ggmFunc G m s))| / ((2 ^ m - 1 : ℕ) : ℚ) ≤
          unifAvg (fun i : Fin (2 ^ m - 1) => |hseq (i.1 + 1) - hseq i.1|) := by
      unfold unifAvg
      rw [Fintype.card_fin]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      rw [← h1, ← h2]
      exact abs_telescope hseq (2 ^ m - 1)
    obtain ⟨i, hi_adv⟩ := exists_le_of_le_unifAvg htele
    obtain ⟨hprg, hunif⟩ := h3 i.1 i.2
    have hdiff_eq :
        hseq (i.1 + 1) - hseq i.1 =
          unifAvg (fun ω : Aux k m =>
            boolProb (fun z => C (plugFunc G m i.1 z ω)) -
            boolProb (fun s => C (plugFunc G m i.1 (G s) ω))) := by
      rw [unifAvg_sub, hunif, hprg]
    have havg_le :
        |boolProb C - boolProb (fun s => C (ggmFunc G m s))| / ((2 ^ m - 1 : ℕ) : ℚ) ≤
          unifAvg (fun ω : Aux k m =>
            |boolProb (fun z => C (plugFunc G m i.1 z ω)) -
             boolProb (fun s => C (plugFunc G m i.1 (G s) ω))|) := by
      calc |boolProb C - boolProb (fun s => C (ggmFunc G m s))| / ((2 ^ m - 1 : ℕ) : ℚ)
          ≤ |hseq (i.1 + 1) - hseq i.1| := hi_adv
        _ = |unifAvg (fun ω : Aux k m =>
              boolProb (fun z => C (plugFunc G m i.1 z ω)) -
              boolProb (fun s => C (plugFunc G m i.1 (G s) ω)))| := by rw [hdiff_eq]
        _ ≤ unifAvg (fun ω : Aux k m =>
              |boolProb (fun z => C (plugFunc G m i.1 z ω)) -
               boolProb (fun s => C (plugFunc G m i.1 (G s) ω))|) := abs_unifAvg_le _
    obtain ⟨ω, hω⟩ := exists_le_of_le_unifAvg havg_le
    exact ⟨i, ω, hω⟩
  have h5 :
      ∀ δ : ℚ,
        (∀ s, C (ggmFunc G m s) = false) →
        δ ≤ boolProb C →
        ∃ (i : Fin (2 ^ m - 1)) (ω : Aux k m),
          δ / ((2 ^ m - 1 : ℕ) : ℚ) ≤
            |boolProb (fun z => C (plugFunc G m i.1 z ω)) -
             boolProb (fun s => C (plugFunc G m i.1 (G s) ω))| := by
    intro δ huseful hlarge
    obtain ⟨i, ω, hadv⟩ := h4
    refine ⟨i, ω, le_trans ?_ hadv⟩
    have hggm0 : boolProb (fun s => C (ggmFunc G m s)) = 0 :=
      boolProb_false _ huseful
    rw [hggm0, sub_zero, abs_of_nonneg (boolProb_nonneg C)]
    exact div_le_div_of_nonneg_right hlarge (Nat.cast_nonneg _)
  exact ⟨h1, h2, h3, h4, h5⟩

end OMA.P_mo_151848

theorem OMA.solution : type_of% @OMA.S_mo_151848.main :=
  OMA.P_mo_151848.main_proof
