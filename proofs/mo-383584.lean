import OMAStatements.S_mo_383584
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Proof of MathOverflow 383584

We prove all four conjuncts of `OMA.S_mo_383584.main`:
1. **`part1_firstOrder_iff_cocycle`**: Associativity of `firstOrderMul h` on `A × A`
   is equivalent to `IsHochschildCocycle h`.
2. **`part2_charP_cupPow_coboundary`**: Using the Hochschild cup-product Leibniz rule
   and induction on `m ≥ 1`, any divided power system satisfies
   `[h^{⌣m}] = m! · [dp m]` in `HH^{2m}(A)`; in characteristic `p > 0`, `p! = 0` in `k`,
   forcing `[h^{⌣p}] = 0`.
3. **`part3_dualNumber_no_dp`**: On `DualNumber k`, `dualDefCocycle k` is a `2`-cocycle,
   yet `(dualDefCocycle k)^{⌣p}` evaluates to `1` on `(ε, ..., ε)` while every coboundary
   evaluates to `fst = 0` on `(ε, ..., ε)`, contradicting Part 2.
4. **`part4_hasseSchmidt_dp`**: For any commutative `k`-algebra `A` and derivations
   `D_r, E_r` with second-order Hasse–Schmidt lifts, each `h_r = D_r ⌣ E_r` is a square-zero
   `2`-cocycle in `HH^*(A)`. Combined with Gerstenhaber's degree-`2` cup commutativity
   `δ(f ∘ g) = g ⌣ f - f ⌣ g`, the Pfaffian cup sums `h^{[m]} = ∑_{|S|=m} ⌣_{r ∈ S} h_r`
   satisfy all divided power axioms in arbitrary characteristic.
-/

namespace OMA.P_mo_383584

open scoped BigOperators
open OMA.S_mo_383584

/-! ### 0. Basic Hochschild cochain and cup-product lemmas -/

private lemma mapp_congr {k A : Type*} [Field k] [Ring A] [Algebra k A] {n : ℕ}
    (f : MultilinearMap k (fun _ : Fin n => A) A) {x y : Fin n → A}
    (h : ∀ i, x i = y i) : f x = f y :=
  congrArg f (funext h)

private lemma hochschildDiff_zero {A : Type*} [Ring A] {n : ℕ} :
    hochschildDiff (A := A) (n := n) 0 = 0 := by
  funext x
  simp [hochschildDiff]

private lemma hochschildDiff_add {A : Type*} [Ring A] {n : ℕ} (f g : (Fin n → A) → A) :
    hochschildDiff (f + g) = hochschildDiff f + hochschildDiff g := by
  funext x
  simp only [hochschildDiff, Pi.add_apply, mul_add, add_mul, smul_add, Finset.sum_add_distrib]
  abel

private lemma hochschildDiff_neg {A : Type*} [Ring A] {n : ℕ} (f : (Fin n → A) → A) :
    hochschildDiff (-f) = -hochschildDiff f := by
  funext x
  simp only [hochschildDiff, Pi.neg_apply, mul_neg, neg_mul, smul_neg, Finset.sum_neg_distrib]
  abel

private lemma hochschildDiff_smul {k A : Type*} [Field k] [Ring A] [Algebra k A] {n : ℕ}
    (c : k) (f : (Fin n → A) → A) :
    hochschildDiff (fun x => c • f x) = fun x => c • hochschildDiff f x := by
  funext x
  simp only [hochschildDiff, mul_smul_comm, smul_mul_assoc, Finset.smul_sum, smul_add]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (smul_comm c ((-1 : ℤ) ^ ((i : ℕ) + 1)) (f (faceMul i x))).symm
  · exact (smul_comm c ((-1 : ℤ) ^ (n + 1)) (f (fun j => x j.castSucc) * x (Fin.last n))).symm

private lemma hochschildDiff_const_one {k A : Type*} [Field k] [Ring A] [Algebra k A] :
    IsHochschildCocycle (MultilinearMap.constOfIsEmpty k (fun _ : Fin 0 => A) (1 : A)) := by
  funext x
  simp [hochschildDiff]

private lemma isHochschildCocycle_domDomCongr {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {m n : ℕ} (h : m = n) {f : MultilinearMap k (fun _ : Fin m => A) A}
    (hf : IsHochschildCocycle f) :
    IsHochschildCocycle (f.domDomCongr (finCongr h)) := by
  subst h
  exact hf

private lemma isHochschildCoboundary_domDomCongr {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {m n : ℕ} (h : m + 1 = n + 1) {f : MultilinearMap k (fun _ : Fin (m + 1) => A) A}
    (hf : IsHochschildCoboundary f) :
    IsHochschildCoboundary (f.domDomCongr (finCongr h)) := by
  have h' : m = n := Nat.succ.inj h
  subst h'
  exact hf

private lemma isHochschildCoboundary_zero {k A : Type*} [Field k] [Ring A] [Algebra k A] {n : ℕ} :
    IsHochschildCoboundary (0 : MultilinearMap k (fun _ : Fin (n + 1) => A) A) :=
  ⟨0, hochschildDiff_zero⟩

private lemma isHochschildCoboundary_add {k A : Type*} [Field k] [Ring A] [Algebra k A] {n : ℕ}
    {f g : MultilinearMap k (fun _ : Fin (n + 1) => A) A}
    (hf : IsHochschildCoboundary f) (hg : IsHochschildCoboundary g) :
    IsHochschildCoboundary (f + g) := by
  rcases hf with ⟨bf, hbf⟩
  rcases hg with ⟨bg, hbg⟩
  refine ⟨bf + bg, ?_⟩
  change hochschildDiff ((fun x => bf x) + (fun x => bg x)) = (fun x => f x) + (fun x => g x)
  rw [hochschildDiff_add, hbf, hbg]

private lemma isHochschildCoboundary_neg {k A : Type*} [Field k] [Ring A] [Algebra k A] {n : ℕ}
    {f : MultilinearMap k (fun _ : Fin (n + 1) => A) A}
    (hf : IsHochschildCoboundary f) :
    IsHochschildCoboundary (-f) := by
  rcases hf with ⟨bf, hbf⟩
  refine ⟨-bf, ?_⟩
  change hochschildDiff (-(fun x => bf x)) = -(fun x => f x)
  rw [hochschildDiff_neg, hbf]

private lemma isHochschildCoboundary_smul {k A : Type*} [Field k] [Ring A] [Algebra k A] {n : ℕ}
    (c : k) {f : MultilinearMap k (fun _ : Fin (n + 1) => A) A}
    (hf : IsHochschildCoboundary f) :
    IsHochschildCoboundary (c • f) := by
  rcases hf with ⟨bf, hbf⟩
  refine ⟨c • bf, ?_⟩
  change hochschildDiff (fun x => c • bf x) = fun x => c • f x
  rw [hochschildDiff_smul, hbf]

private lemma isHochschildCocycle_add {k A : Type*} [Field k] [Ring A] [Algebra k A] {n : ℕ}
    {f g : MultilinearMap k (fun _ : Fin n => A) A}
    (hf : IsHochschildCocycle f) (hg : IsHochschildCocycle g) :
    IsHochschildCocycle (f + g) := by
  change hochschildDiff ((fun x => f x) + (fun x => g x)) = 0
  rw [hochschildDiff_add, hf, hg, add_zero]

private lemma isHochschildCocycle_smul {k A : Type*} [Field k] [Ring A] [Algebra k A] {n : ℕ}
    (c : k) {f : MultilinearMap k (fun _ : Fin n => A) A}
    (hf : IsHochschildCocycle f) :
    IsHochschildCocycle (c • f) := by
  change hochschildDiff (fun x => c • f x) = 0
  rw [hochschildDiff_smul, hf]
  funext x
  simp

private lemma isHochschildCocycle_sum {k A : Type*} [Field k] [Ring A] [Algebra k A] {n : ℕ}
    {ι : Type*} (s : Finset ι) (f : ι → MultilinearMap k (fun _ : Fin n => A) A)
    (hf : ∀ r ∈ s, IsHochschildCocycle (f r)) :
    IsHochschildCocycle (∑ r ∈ s, f r) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact hochschildDiff_zero
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact isHochschildCocycle_add (hf a (Finset.mem_insert_self a t))
      (ih fun r hr => hf r (Finset.mem_insert_of_mem hr))

private lemma cohomologous_refl {k A : Type*} [Field k] [Ring A] [Algebra k A] {n : ℕ}
    (f : MultilinearMap k (fun _ : Fin (n + 1) => A) A) : Cohomologous f f := by
  unfold Cohomologous
  rw [sub_self]
  exact isHochschildCoboundary_zero

private lemma cohomologous_symm {k A : Type*} [Field k] [Ring A] [Algebra k A] {n : ℕ}
    {f g : MultilinearMap k (fun _ : Fin (n + 1) => A) A} (h : Cohomologous f g) :
    Cohomologous g f := by
  unfold Cohomologous at h ⊢
  rw [← neg_sub]
  exact isHochschildCoboundary_neg h

private lemma cohomologous_trans {k A : Type*} [Field k] [Ring A] [Algebra k A] {n : ℕ}
    {f g h : MultilinearMap k (fun _ : Fin (n + 1) => A) A}
    (h1 : Cohomologous f g) (h2 : Cohomologous g h) : Cohomologous f h := by
  unfold Cohomologous at h1 h2 ⊢
  have heq : f - h = (f - g) + (g - h) := by abel
  rw [heq]
  exact isHochschildCoboundary_add h1 h2

private lemma cohomologous_add {k A : Type*} [Field k] [Ring A] [Algebra k A] {n : ℕ}
    {f₁ f₂ g₁ g₂ : MultilinearMap k (fun _ : Fin (n + 1) => A) A}
    (hf : Cohomologous f₁ f₂) (hg : Cohomologous g₁ g₂) :
    Cohomologous (f₁ + g₁) (f₂ + g₂) := by
  unfold Cohomologous at hf hg ⊢
  have heq : (f₁ + g₁) - (f₂ + g₂) = (f₁ - f₂) + (g₁ - g₂) := by abel
  rw [heq]
  exact isHochschildCoboundary_add hf hg

private lemma cohomologous_smul {k A : Type*} [Field k] [Ring A] [Algebra k A] {n : ℕ}
    (c : k) {f g : MultilinearMap k (fun _ : Fin (n + 1) => A) A} (h : Cohomologous f g) :
    Cohomologous (c • f) (c • g) := by
  unfold Cohomologous at h ⊢
  have heq : c • f - c • g = c • (f - g) := (smul_sub c f g).symm
  rw [heq]
  exact isHochschildCoboundary_smul c h

private lemma cohomologous_sum {k A : Type*} [Field k] [Ring A] [Algebra k A] {n : ℕ}
    {ι : Type*} (s : Finset ι)
    (f g : ι → MultilinearMap k (fun _ : Fin (n + 1) => A) A)
    (h : ∀ r ∈ s, Cohomologous (f r) (g r)) :
    Cohomologous (∑ r ∈ s, f r) (∑ r ∈ s, g r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using cohomologous_refl 0
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact cohomologous_add (h a (Finset.mem_insert_self a t))
      (ih fun r hr => h r (Finset.mem_insert_of_mem hr))

private lemma cohomologous_domDomCongr {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {m n : ℕ} (h : m + 1 = n + 1)
    {f g : MultilinearMap k (fun _ : Fin (m + 1) => A) A}
    (hfg : Cohomologous f g) :
    Cohomologous (f.domDomCongr (finCongr h)) (g.domDomCongr (finCongr h)) := by
  have h' : m = n := Nat.succ.inj h
  subst h'
  exact hfg

/-! ### Cup product Leibniz rule -/

private lemma hochschildDiff_cup {k A : Type*} [Field k] [Ring A] [Algebra k A] {m n : ℕ}
    (f : MultilinearMap k (fun _ : Fin m => A) A)
    (g : MultilinearMap k (fun _ : Fin n => A) A)
    (x : Fin (m + n + 1) → A) :
    hochschildDiff (fun y => hochschildCup f g y) x =
      hochschildDiff (fun y => f y) (fun i => x ⟨i, by omega⟩) *
        g (fun j => x ⟨m + 1 + j, by omega⟩) +
      ((-1 : ℤ) ^ m) •
        (f (fun i => x ⟨i, by omega⟩) *
          hochschildDiff (fun y => g y) (fun j => x ⟨m + j, by omega⟩)) := by
  unfold hochschildDiff hochschildCup
  simp only [MultilinearMap.coe_mk]
  have hsum_split :
      ∑ i : Fin (m + n), ((-1 : ℤ) ^ ((i : ℕ) + 1)) •
          (f (fun a => faceMul i x (Fin.castAdd n a)) *
            g (fun b => faceMul i x (Fin.natAdd m b))) =
      (∑ i : Fin m, ((-1 : ℤ) ^ ((i : ℕ) + 1)) •
          f (faceMul i (fun a => x ⟨a, by omega⟩))) *
          g (fun j => x ⟨m + 1 + j, by omega⟩) +
      ((-1 : ℤ) ^ m) •
        (f (fun i => x ⟨i, by omega⟩) *
          ∑ j : Fin n, ((-1 : ℤ) ^ ((j : ℕ) + 1)) •
            g (faceMul j (fun b => x ⟨m + b, by omega⟩))) := by
    rw [Fin.sum_univ_add, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_mul_assoc]
      refine congrArg₂ (· • ·) (by simp only [Fin.val_castAdd]) (congrArg₂ (· * ·) ?_ ?_)
      · refine mapp_congr f fun a => ?_
        dsimp only [faceMul]
        simp only [Fin.val_castAdd]
      · refine mapp_congr g fun b => ?_
        dsimp only [faceMul]
        simp only [Fin.val_natAdd, Fin.val_castAdd]
        have h1 : ¬ m + (b : ℕ) < (i : ℕ) := by omega
        have h2 : ¬ m + (b : ℕ) = (i : ℕ) := by omega
        rw [if_neg h1, if_neg h2]
        exact congrArg x (Fin.ext (by dsimp only; omega))
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_smul_comm, smul_smul, ← pow_add]
      refine congrArg₂ (· • ·) (by simp only [Fin.val_natAdd, add_assoc]) (congrArg₂ (· * ·) ?_ ?_)
      · refine mapp_congr f fun a => ?_
        dsimp only [faceMul]
        simp only [Fin.val_castAdd, Fin.val_natAdd]
        have h1 : (a : ℕ) < m + (j : ℕ) := by omega
        rw [if_pos h1]
      · refine mapp_congr g fun b => ?_
        dsimp only [faceMul]
        simp only [Fin.val_natAdd]
        by_cases hlt : (b : ℕ) < (j : ℕ)
        · have hlt' : m + (b : ℕ) < m + (j : ℕ) := by omega
          rw [if_pos hlt', if_pos hlt]
        · by_cases heq : (b : ℕ) = (j : ℕ)
          · have hlt' : ¬ m + (b : ℕ) < m + (j : ℕ) := by omega
            have heq' : m + (b : ℕ) = m + (j : ℕ) := by omega
            rw [if_neg hlt', if_pos heq', if_neg hlt, if_pos heq]
            exact congrArg₂ (· * ·)
              (congrArg x (Fin.ext rfl))
              (congrArg x (Fin.ext (by dsimp only; omega)))
          · have hlt' : ¬ m + (b : ℕ) < m + (j : ℕ) := by omega
            have heq' : ¬ m + (b : ℕ) = m + (j : ℕ) := by omega
            rw [if_neg hlt', if_neg heq', if_neg hlt, if_neg heq]
            exact congrArg x (Fin.ext (by dsimp only; omega))
  rw [hsum_split]
  have hfirst : x 0 * (f (fun i => x (Fin.castAdd n i).succ) * g (fun j => x (Fin.natAdd m j).succ)) =
      x ⟨0, by omega⟩ * f (fun j => x ⟨(j.succ : ℕ), by omega⟩) *
        g (fun j => x ⟨m + 1 + j, by omega⟩) := by
    rw [← mul_assoc]
    exact congrArg₂ (· * ·)
      (congrArg₂ (· * ·) (congrArg x (Fin.ext rfl))
        (mapp_congr f fun j => congrArg x (Fin.ext (by simp))))
      (mapp_congr g fun j => congrArg x (Fin.ext (by simp; omega)))
  have hlast : ((-1 : ℤ) ^ (m + n + 1)) •
      (f (fun i => x (Fin.castAdd n i).castSucc) * g (fun j => x (Fin.natAdd m j).castSucc) *
        x (Fin.last (m + n))) =
      ((-1 : ℤ) ^ m) • (f (fun i => x ⟨i, by omega⟩) *
        (((-1 : ℤ) ^ (n + 1)) •
          (g (fun j => x ⟨m + (j.castSucc : ℕ), by omega⟩) * x ⟨m + (Fin.last n : ℕ), by omega⟩))) := by
    rw [mul_smul_comm, smul_smul, ← pow_add, mul_assoc]
    refine congrArg₂ (· • ·) (by rw [add_assoc]) ?_
    exact congrArg₂ (· * ·)
      (mapp_congr f fun i => congrArg x (Fin.ext (by simp)))
      (congrArg₂ (· * ·)
        (mapp_congr g fun j => congrArg x (Fin.ext (by simp)))
        (congrArg x (Fin.ext (by simp))))
  have hmid :
      (((-1 : ℤ) ^ (m + 1)) •
          (f (fun j => x ⟨(j.castSucc : ℕ), by omega⟩) * x ⟨(Fin.last m : ℕ), by omega⟩)) *
          g (fun j => x ⟨m + 1 + j, by omega⟩) +
      ((-1 : ℤ) ^ m) •
        (f (fun i => x ⟨i, by omega⟩) *
          (x ⟨m + 0, by omega⟩ * g (fun j => x ⟨m + (j.succ : ℕ), by omega⟩))) = 0 := by
    have h1 : (fun j : Fin m => x ⟨(j.castSucc : ℕ), by omega⟩) =
        fun i : Fin m => x ⟨i, by omega⟩ := rfl
    have h2 : x ⟨(Fin.last m : ℕ), by omega⟩ = x ⟨m + 0, by omega⟩ :=
      congrArg x (Fin.ext (by simp))
    have h3 : (fun j : Fin n => x ⟨m + 1 + j, by omega⟩) =
        fun j : Fin n => x ⟨m + (j.succ : ℕ), by omega⟩ := by
      funext j; exact congrArg x (Fin.ext (by simp; omega))
    rw [h1, h2, h3, smul_mul_assoc, mul_assoc, pow_succ,
      show ((-1 : ℤ) ^ m * -1) = -((-1 : ℤ) ^ m) by ring, neg_smul, neg_add_cancel]
  rw [hfirst, hlast]
  simp only [add_mul, mul_add, smul_add]
  calc
    x ⟨0, by omega⟩ * f (fun j => x ⟨(j.succ : ℕ), by omega⟩) * g (fun j => x ⟨m + 1 + ↑j, by omega⟩) +
      ((∑ i : Fin m, (-1 : ℤ) ^ ((i : ℕ) + 1) • f (faceMul i fun a => x ⟨↑a, by omega⟩)) *
          g (fun j => x ⟨m + 1 + ↑j, by omega⟩) +
        (-1 : ℤ) ^ m • (f (fun i => x ⟨↑i, by omega⟩) *
          ∑ j : Fin n, (-1 : ℤ) ^ ((j : ℕ) + 1) • g (faceMul j fun b => x ⟨m + ↑b, by omega⟩))) +
      (-1 : ℤ) ^ m • (f (fun i => x ⟨↑i, by omega⟩) *
        (-1 : ℤ) ^ (n + 1) • (g (fun j => x ⟨m + (j.castSucc : ℕ), by omega⟩) *
          x ⟨m + (Fin.last n : ℕ), by omega⟩))
      = x ⟨0, by omega⟩ * f (fun j => x ⟨(j.succ : ℕ), by omega⟩) * g (fun j => x ⟨m + 1 + ↑j, by omega⟩) +
        (∑ i : Fin m, (-1 : ℤ) ^ ((i : ℕ) + 1) • f (faceMul i fun a => x ⟨↑a, by omega⟩)) *
          g (fun j => x ⟨m + 1 + ↑j, by omega⟩) +
        (((-1 : ℤ) ^ (m + 1) • (f (fun j => x ⟨(j.castSucc : ℕ), by omega⟩) * x ⟨(Fin.last m : ℕ), by omega⟩)) *
            g (fun j => x ⟨m + 1 + ↑j, by omega⟩) +
          (-1 : ℤ) ^ m • (f (fun i => x ⟨↑i, by omega⟩) *
            (x ⟨m + 0, by omega⟩ * g (fun j => x ⟨m + (j.succ : ℕ), by omega⟩)))) +
        (-1 : ℤ) ^ m • (f (fun i => x ⟨↑i, by omega⟩) *
          ∑ j : Fin n, (-1 : ℤ) ^ ((j : ℕ) + 1) • g (faceMul j fun b => x ⟨m + ↑b, by omega⟩)) +
        (-1 : ℤ) ^ m • (f (fun i => x ⟨↑i, by omega⟩) *
          (-1 : ℤ) ^ (n + 1) • (g (fun j => x ⟨m + (j.castSucc : ℕ), by omega⟩) *
            x ⟨m + (Fin.last n : ℕ), by omega⟩)) := by
        rw [hmid]; abel
    _ = _ := by simp only [Fin.val_zero, add_zero]; abel

private lemma isHochschildCocycle_cup {k A : Type*} [Field k] [Ring A] [Algebra k A] {m n : ℕ}
    {f : MultilinearMap k (fun _ : Fin m => A) A}
    {g : MultilinearMap k (fun _ : Fin n => A) A}
    (hf : IsHochschildCocycle f) (hg : IsHochschildCocycle g) :
    IsHochschildCocycle (hochschildCup f g) := by
  funext x
  rw [hochschildDiff_cup, hf, hg]
  simp

private lemma isHochschildCoboundary_cup_left {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {m n : ℕ} {f : MultilinearMap k (fun _ : Fin (m + 1) => A) A}
    {g : MultilinearMap k (fun _ : Fin n => A) A}
    (hf : IsHochschildCoboundary f) (hg : IsHochschildCocycle g) :
    IsHochschildCoboundary (n := m + n)
      ((hochschildCup f g).domDomCongr (finCongr (by omega))) := by
  rcases hf with ⟨b, hb⟩
  refine ⟨hochschildCup b g, ?_⟩
  funext x
  rw [hochschildDiff_cup, hb, hg]
  simp only [Pi.zero_apply, mul_zero, smul_zero, add_zero, MultilinearMap.domDomCongr_apply,
    hochschildCup, MultilinearMap.coe_mk]
  exact congrArg₂ (· * ·)
    (mapp_congr f fun i => congrArg x (Fin.ext (by simp)))
    (mapp_congr g fun j => congrArg x (Fin.ext (by simp)))

private lemma isHochschildCoboundary_cup_right {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {m n : ℕ} {f : MultilinearMap k (fun _ : Fin m => A) A}
    {g : MultilinearMap k (fun _ : Fin (n + 1) => A) A}
    (hf : IsHochschildCocycle f) (hg : IsHochschildCoboundary g) :
    IsHochschildCoboundary (n := m + n)
      ((hochschildCup f g).domDomCongr (finCongr (by omega))) := by
  rcases hg with ⟨b, hb⟩
  refine ⟨((-1 : k) ^ m) • hochschildCup f b, ?_⟩
  funext x
  change hochschildDiff (fun y => ((-1 : k) ^ m) • hochschildCup f b y) x = _
  rw [hochschildDiff_smul]
  dsimp only
  rw [hochschildDiff_cup, hf, hb]
  simp only [Pi.zero_apply, zero_mul, zero_add, MultilinearMap.domDomCongr_apply,
    hochschildCup, MultilinearMap.coe_mk]
  have hsign : ((-1 : k) ^ m) • (((-1 : ℤ) ^ m) •
      (f (fun i => x ⟨↑i, by omega⟩) * g (fun j => x ⟨m + ↑j, by omega⟩))) =
      f (fun i => x ⟨↑i, by omega⟩) * g (fun j => x ⟨m + ↑j, by omega⟩) := by
    have hcast : ∀ a : A, ((-1 : ℤ) ^ m) • a = ((-1 : k) ^ m) • a := fun a => by
      rw [← Int.cast_smul_eq_zsmul k]
      simp
    rw [hcast, smul_smul, ← mul_pow]
    norm_num
  rw [hsign]
  exact congrArg₂ (· * ·)
    (mapp_congr f fun i => congrArg x (Fin.ext (by simp)))
    (mapp_congr g fun j => congrArg x (Fin.ext (by simp)))

private lemma hochschildCup_sum_left {k A : Type*} [Field k] [Ring A] [Algebra k A] {m n : ℕ}
    {ι : Type*} (s : Finset ι) (f : ι → MultilinearMap k (fun _ : Fin m => A) A)
    (g : MultilinearMap k (fun _ : Fin n => A) A) :
    hochschildCup (∑ r ∈ s, f r) g = ∑ r ∈ s, hochschildCup (f r) g := by
  ext x
  simp [hochschildCup, Finset.sum_mul]

private lemma hochschildCup_sum_right {k A : Type*} [Field k] [Ring A] [Algebra k A] {m n : ℕ}
    {ι : Type*} (s : Finset ι) (f : MultilinearMap k (fun _ : Fin m => A) A)
    (g : ι → MultilinearMap k (fun _ : Fin n => A) A) :
    hochschildCup f (∑ r ∈ s, g r) = ∑ r ∈ s, hochschildCup f (g r) := by
  ext x
  simp [hochschildCup, Finset.mul_sum]

private lemma hochschildCup_one_left {k A : Type*} [Field k] [Ring A] [Algebra k A] {n : ℕ}
    (f : MultilinearMap k (fun _ : Fin n => A) A) :
    (hochschildCup (MultilinearMap.constOfIsEmpty k (fun _ : Fin 0 => A) (1 : A)) f).domDomCongr
        (finCongr (zero_add n)) = f := by
  ext x
  simp only [MultilinearMap.domDomCongr_apply, hochschildCup, MultilinearMap.coe_mk,
    MultilinearMap.constOfIsEmpty_apply, Function.const_apply, one_mul]
  exact mapp_congr f fun i => congrArg x (Fin.ext (by simp))

private lemma cohomologous_cup {k A : Type*} [Field k] [Ring A] [Algebra k A] {m n : ℕ}
    {f₁ f₂ : MultilinearMap k (fun _ : Fin (m + 1) => A) A}
    {g₁ g₂ : MultilinearMap k (fun _ : Fin (n + 1) => A) A}
    (hf₂ : IsHochschildCocycle f₂) (hg₁ : IsHochschildCocycle g₁)
    (hf : Cohomologous f₁ f₂) (hg : Cohomologous g₁ g₂) :
    Cohomologous (n := m + 1 + n)
      ((hochschildCup f₁ g₁).domDomCongr (finCongr (by omega)))
      ((hochschildCup f₂ g₂).domDomCongr (finCongr (by omega))) := by
  have h1 : Cohomologous (n := m + 1 + n)
      ((hochschildCup f₁ g₁).domDomCongr (finCongr (by omega)))
      ((hochschildCup f₂ g₁).domDomCongr (finCongr (by omega))) := by
    unfold Cohomologous
    have hsub :
        (hochschildCup f₁ g₁).domDomCongr (finCongr (by omega : m + 1 + (n + 1) = m + 1 + n + 1)) -
        (hochschildCup f₂ g₁).domDomCongr (finCongr (by omega : m + 1 + (n + 1) = m + 1 + n + 1)) =
        (hochschildCup (f₁ - f₂) g₁).domDomCongr (finCongr (by omega : m + 1 + (n + 1) = m + 1 + n + 1)) := by
      ext x; simp [hochschildCup, sub_mul]
    rw [hsub]
    have hcb := isHochschildCoboundary_cup_left hf hg₁
    have hcb' := isHochschildCoboundary_domDomCongr (by omega : (m + (n + 1)) + 1 = (m + 1 + n) + 1) hcb
    convert hcb' using 1
    ext x
    simp only [MultilinearMap.domDomCongr_apply]
    exact mapp_congr _ fun i => congrArg x (Fin.ext (by simp))
  have h2 : Cohomologous (n := m + 1 + n)
      ((hochschildCup f₂ g₁).domDomCongr (finCongr (by omega)))
      ((hochschildCup f₂ g₂).domDomCongr (finCongr (by omega))) := by
    unfold Cohomologous
    have hsub :
        (hochschildCup f₂ g₁).domDomCongr (finCongr (by omega : m + 1 + (n + 1) = m + 1 + n + 1)) -
        (hochschildCup f₂ g₂).domDomCongr (finCongr (by omega : m + 1 + (n + 1) = m + 1 + n + 1)) =
        (hochschildCup f₂ (g₁ - g₂)).domDomCongr (finCongr (by omega : m + 1 + (n + 1) = m + 1 + n + 1)) := by
      ext x; simp [hochschildCup, mul_sub]
    rw [hsub]
    exact isHochschildCoboundary_cup_right hf₂ hg
  exact cohomologous_trans h1 h2

/-! ### Part 1: First-order flat deformations ↔ Hochschild 2-cocycles -/

theorem part1_firstOrder_iff_cocycle :
    ∀ {k A : Type*} [Field k] [Ring A] [Algebra k A]
      (h : MultilinearMap k (fun _ : Fin 2 => A) A),
      (∀ x y z : A × A,
        firstOrderMul h (firstOrderMul h x y) z = firstOrderMul h x (firstOrderMul h y z)) ↔
      IsHochschildCocycle h := by
  intro k A _ _ _ h
  constructor
  · intro hassoc
    funext x
    have h1 := congr_arg Prod.snd (hassoc (x 0, 0) (x 1, 0) (x 2, 0))
    simp only [firstOrderMul, mul_zero, zero_mul, add_zero, zero_add] at h1
    unfold hochschildDiff
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, zero_add, pow_one, neg_one_smul,
      show (-1 : ℤ) ^ 2 = 1 by norm_num, one_smul, show (-1 : ℤ) ^ (2 + 1) = -1 by norm_num,
      Pi.zero_apply]
    have hsucc : (fun j : Fin 2 => x j.succ) = ![x 1, x 2] := by
      funext j; fin_cases j <;> rfl
    have hcast : (fun j : Fin 2 => x j.castSucc) = ![x 0, x 1] := by
      funext j; fin_cases j <;> rfl
    have hface0 : faceMul 0 x = ![x 0 * x 1, x 2] := by
      funext j; fin_cases j <;> simp [faceMul]
    have hface1 : faceMul 1 x = ![x 0, x 1 * x 2] := by
      funext j; fin_cases j <;> simp [faceMul]
    rw [hsucc, hcast, hface0, hface1]
    have hlast : x (Fin.last 2) = x 2 := rfl
    rw [hlast]
    have hdiff : x 0 * h ![x 1, x 2] + (-h ![x 0 * x 1, x 2] + h ![x 0, x 1 * x 2]) +
        -(h ![x 0, x 1] * x 2) =
        (x 0 * h ![x 1, x 2] + h ![x 0, x 1 * x 2]) - (h ![x 0, x 1] * x 2 + h ![x 0 * x 1, x 2]) := by
      abel
    rw [hdiff, sub_eq_zero]
    exact h1.symm
  · intro hcoc x y z
    apply Prod.ext
    · exact mul_assoc x.1 y.1 z.1
    · have h0 := congr_fun hcoc ![x.1, y.1, z.1]
      unfold hochschildDiff at h0
      rw [Fin.sum_univ_two] at h0
      simp only [Fin.val_zero, Fin.val_one, zero_add, pow_one, neg_one_smul,
        show (-1 : ℤ) ^ 2 = 1 by norm_num, one_smul, show (-1 : ℤ) ^ (2 + 1) = -1 by norm_num,
        Pi.zero_apply] at h0
      have hsucc : (fun j : Fin 2 => (![x.1, y.1, z.1] : Fin 3 → A) j.succ) = ![y.1, z.1] := by
        funext j; fin_cases j <;> rfl
      have hcast : (fun j : Fin 2 => (![x.1, y.1, z.1] : Fin 3 → A) j.castSucc) = ![x.1, y.1] := by
        funext j; fin_cases j <;> rfl
      have hface0 : faceMul 0 (![x.1, y.1, z.1] : Fin 3 → A) = ![x.1 * y.1, z.1] := by
        funext j; fin_cases j <;> simp [faceMul]
      have hface1 : faceMul 1 (![x.1, y.1, z.1] : Fin 3 → A) = ![x.1, y.1 * z.1] := by
        funext j; fin_cases j <;> simp [faceMul]
      rw [hsucc, hcast, hface0, hface1] at h0
      have hx0 : (![x.1, y.1, z.1] : Fin 3 → A) 0 = x.1 := rfl
      have hx2 : (![x.1, y.1, z.1] : Fin 3 → A) (Fin.last 2) = z.1 := rfl
      rw [hx0, hx2] at h0
      have heq : h ![x.1, y.1] * z.1 + h ![x.1 * y.1, z.1] =
          x.1 * h ![y.1, z.1] + h ![x.1, y.1 * z.1] := by
        have hsub : (x.1 * h ![y.1, z.1] + h ![x.1, y.1 * z.1]) -
            (h ![x.1, y.1] * z.1 + h ![x.1 * y.1, z.1]) = 0 := by
          calc
            (x.1 * h ![y.1, z.1] + h ![x.1, y.1 * z.1]) -
                (h ![x.1, y.1] * z.1 + h ![x.1 * y.1, z.1])
              = x.1 * h ![y.1, z.1] + (-h ![x.1 * y.1, z.1] + h ![x.1, y.1 * z.1]) +
                  -(h ![x.1, y.1] * z.1) := by abel
            _ = 0 := h0
        exact (sub_eq_zero.mp hsub).symm
      simp only [firstOrderMul, mul_add, add_mul, mul_assoc]
      calc
        x.1 * (y.1 * z.2) + (x.1 * (y.2 * z.1) + x.2 * (y.1 * z.1) + h ![x.1, y.1] * z.1) +
            h ![x.1 * y.1, z.1]
          = x.1 * (y.1 * z.2) + x.1 * (y.2 * z.1) + x.2 * (y.1 * z.1) +
              (h ![x.1, y.1] * z.1 + h ![x.1 * y.1, z.1]) := by abel
        _ = x.1 * (y.1 * z.2) + x.1 * (y.2 * z.1) + x.2 * (y.1 * z.1) +
              (x.1 * h ![y.1, z.1] + h ![x.1, y.1 * z.1]) := by rw [heq]
        _ = _ := by abel

/-! ### Part 2: Necessary vanishing `[h^{⌣p}] = 0` in characteristic `p > 0` -/

private lemma cupPow_cohomologous_factorial_dp {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {h : MultilinearMap k (fun _ : Fin 2 => A) A} (hh : IsHochschildCocycle h)
    (dp : ∀ m : ℕ, MultilinearMap k (fun _ : Fin (2 * m) => A) A)
    (hdp_coc : ∀ m : ℕ, IsHochschildCocycle (dp m))
    (hdp1 : Cohomologous (dp 1) h)
    (hdp_mul : ∀ m n : ℕ, (hmn : 0 < m + n) →
      Cohomologous (n := 2 * (m + n) - 1)
        ((hochschildCup (dp m) (dp n)).domDomCongr (finCongr (by omega)))
        (((Nat.choose (m + n) m : k) • dp (m + n)).domDomCongr (finCongr (by omega)))) :
    ∀ m : ℕ, (hm : 0 < m) →
      Cohomologous (n := 2 * m - 1)
        ((hochschildCupPow h m).domDomCongr (finCongr (by omega)))
        (((Nat.factorial m : k) • dp m).domDomCongr (finCongr (by omega))) := by
  intro m hm
  induction m with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero =>
      have h1 : (hochschildCupPow h 1).domDomCongr (finCongr (by omega : 2 * 1 = 2 * 1 - 1 + 1)) =
          h := by
        simpa [hochschildCupPow] using hochschildCup_one_left h
      have h2 : (((Nat.factorial 1 : k) • dp 1).domDomCongr
          (finCongr (by omega : 2 * 1 = 2 * 1 - 1 + 1))) = dp 1 := by
        ext x; simp
      rw [h1, h2]
      exact cohomologous_symm hdp1
    | succ s =>
      have hs : 0 < s + 1 := Nat.succ_pos s
      have hih := ih hs
      have hcup := cohomologous_cup
        (f₁ := (hochschildCupPow h (s + 1)).domDomCongr (finCongr (by omega : 2 * (s + 1) = (2 * (s + 1) - 1) + 1)))
        (f₂ := ((Nat.factorial (s + 1) : k) • dp (s + 1)).domDomCongr (finCongr (by omega : 2 * (s + 1) = (2 * (s + 1) - 1) + 1)))
        (g₁ := h) (g₂ := dp 1)
        (isHochschildCocycle_domDomCongr _ (isHochschildCocycle_smul _ (hdp_coc (s + 1))))
        hh hih (cohomologous_symm hdp1)
      have hcup' : Cohomologous (n := 2 * (s + 2) - 1)
          ((hochschildCupPow h (s + 2)).domDomCongr (finCongr (by omega)))
          (((Nat.factorial (s + 1) : k) • hochschildCup (dp (s + 1)) (dp 1)).domDomCongr
            (finCongr (by omega))) := by
        have hL : ((hochschildCup
            ((hochschildCupPow h (s + 1)).domDomCongr (finCongr (by omega : 2 * (s + 1) = (2 * (s + 1) - 1) + 1)))
            h).domDomCongr (finCongr (by omega : (2 * (s + 1) - 1 + 1) + 2 = (2 * (s + 1) - 1 + 1 + 1) + 1))).domDomCongr
            (finCongr (by omega : (2 * (s + 1) - 1 + 1 + 1) + 1 = 2 * (s + 2) - 1 + 1)) =
            (hochschildCupPow h (s + 2)).domDomCongr (finCongr (by omega)) := by
          ext x
          simp only [hochschildCupPow, MultilinearMap.domDomCongr_apply, hochschildCup,
            MultilinearMap.coe_mk]
          exact congrArg₂ (· * ·)
            (congrArg₂ (· * ·)
              (mapp_congr _ fun i => congrArg x (Fin.ext (by simp)))
              (mapp_congr _ fun j => congrArg x (Fin.ext (by simp))))
            (mapp_congr _ fun j => congrArg x (Fin.ext (by simp; omega)))
        have hR : ((hochschildCup
            (((Nat.factorial (s + 1) : k) • dp (s + 1)).domDomCongr
              (finCongr (by omega : 2 * (s + 1) = (2 * (s + 1) - 1) + 1)))
            (dp 1)).domDomCongr (finCongr (by omega : (2 * (s + 1) - 1 + 1) + 2 = (2 * (s + 1) - 1 + 1 + 1) + 1))).domDomCongr
            (finCongr (by omega : (2 * (s + 1) - 1 + 1 + 1) + 1 = 2 * (s + 2) - 1 + 1)) =
            ((Nat.factorial (s + 1) : k) • hochschildCup (dp (s + 1)) (dp 1)).domDomCongr
              (finCongr (by omega)) := by
          ext x
          simp only [MultilinearMap.domDomCongr_apply, smul_apply, hochschildCup,
            MultilinearMap.coe_mk, smul_mul_assoc]
          exact congrArg ((Nat.factorial (s + 1) : k) • ·) (congrArg₂ (· * ·)
            (mapp_congr _ fun i => congrArg x (Fin.ext (by simp)))
            (mapp_congr _ fun j => congrArg x (Fin.ext (by simp; omega))))
        rw [← hL, ← hR]
        exact cohomologous_domDomCongr (by omega) hcup
      have hmul := cohomologous_smul (Nat.factorial (s + 1) : k) (hdp_mul (s + 1) 1 (by omega))
      have hsmul_L :
          (Nat.factorial (s + 1) : k) •
            ((hochschildCup (dp (s + 1)) (dp 1)).domDomCongr (finCongr (by omega : 2 * (s + 1) + 2 * 1 = 2 * (s + 1 + 1) - 1 + 1))) =
          ((Nat.factorial (s + 1) : k) • hochschildCup (dp (s + 1)) (dp 1)).domDomCongr (finCongr (by omega)) := by
        ext x; simp
      have hsmul_R :
          (Nat.factorial (s + 1) : k) •
            (((Nat.choose (s + 1 + 1) (s + 1) : k) • dp (s + 1 + 1)).domDomCongr
              (finCongr (by omega : 2 * (s + 1 + 1) = 2 * (s + 1 + 1) - 1 + 1))) =
          ((Nat.factorial (s + 2) : k) • dp (s + 2)).domDomCongr (finCongr (by omega)) := by
        ext x
        simp only [MultilinearMap.domDomCongr_apply, smul_apply, smul_smul]
        have hch : Nat.choose (s + 2) (s + 1) = s + 2 := Nat.choose_succ_self_right (s + 1)
        have hsc : (Nat.factorial (s + 1) : k) * (Nat.choose (s + 1 + 1) (s + 1) : k) =
            (Nat.factorial (s + 2) : k) := by
          rw [show s + 1 + 1 = s + 2 by omega, hch, Nat.factorial_succ (s + 1)]
          push_cast
          ring
        rw [hsc]
      rw [hsmul_L, hsmul_R] at hmul
      exact cohomologous_trans hcup' hmul

theorem part2_charP_cupPow_coboundary :
    ∀ {k A : Type*} [Field k] [Ring A] [Algebra k A] (p : ℕ) [CharP k p]
      (hp : 0 < p) (h : MultilinearMap k (fun _ : Fin 2 => A) A),
      IsHochschildCocycle h →
      HasDividedPowers h →
      IsHochschildCoboundary (n := 2 * p - 1)
        ((hochschildCupPow h p).domDomCongr (finCongr (by omega))) := by
  intro k A _ _ _ p _ hp h hh ⟨dp, hdp_coc, _, hdp1, hdp_mul⟩
  have hcoh := cupPow_cohomologous_factorial_dp hh dp hdp_coc hdp1 hdp_mul p hp
  have hfac : (Nat.factorial p : k) = 0 :=
    (CharP.cast_eq_zero_iff k p (Nat.factorial p)).mpr (Nat.dvd_factorial hp le_rfl)
  unfold Cohomologous at hcoh
  have hzero : (((Nat.factorial p : k) • dp p).domDomCongr (finCongr (by omega : 2 * p = 2 * p - 1 + 1))) = 0 := by
    ext x
    simp [hfac]
  rw [hzero, sub_zero] at hcoh
  exact hcoh

/-! ### Part 3: Flat deformation of `DualNumber k` without divided powers -/

private lemma dualDefCocycle_cocycle (k : Type*) [Field k] :
    IsHochschildCocycle (dualDefCocycle k) := by
  unfold IsHochschildCocycle
  funext x
  unfold hochschildDiff
  dsimp only
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, zero_add, pow_one, neg_one_smul,
    show (-1 : ℤ) ^ 2 = 1 by norm_num, one_smul, show (-1 : ℤ) ^ (2 + 1) = -1 by norm_num,
    Pi.zero_apply]
  apply TrivSqZeroExt.ext
  · simp [dualDefCocycle, faceMul]
    ring
  · simp [dualDefCocycle, faceMul]
    ring

private lemma dualDefCocycle_cupPow_eps (k : Type*) [Field k] (m : ℕ) :
    hochschildCupPow (dualDefCocycle k) m (fun _ => DualNumber.eps) = 1 := by
  induction m with
  | zero =>
    simp [hochschildCupPow]
  | succ r ih =>
    change hochschildCupPow (dualDefCocycle k) r (fun _ => DualNumber.eps) *
        dualDefCocycle k (fun _ => DualNumber.eps) = 1
    rw [ih, one_mul]
    apply TrivSqZeroExt.ext
    · simp only [dualDefCocycle, MultilinearMap.coe_mk, TrivSqZeroExt.fst_inl,
        DualNumber.snd_eps, mul_one, TrivSqZeroExt.fst_one]
    · simp only [dualDefCocycle, MultilinearMap.coe_mk, TrivSqZeroExt.snd_inl,
        TrivSqZeroExt.snd_one]

theorem part3_dualNumber_no_dp :
    ∀ {k : Type*} [Field k] (p : ℕ) [CharP k p],
      0 < p →
      IsHochschildCocycle (dualDefCocycle k) ∧
      ¬ HasDividedPowers (dualDefCocycle k) := by
  intro k _ p _ hp
  refine ⟨dualDefCocycle_cocycle k, ?_⟩
  intro hdp
  have hcb := part2_charP_cupPow_coboundary p hp (dualDefCocycle k) (dualDefCocycle_cocycle k) hdp
  rcases hcb with ⟨g, hg⟩
  have heval := congr_arg TrivSqZeroExt.fst (congr_fun hg (fun _ => DualNumber.eps))
  have hR : TrivSqZeroExt.fst
      (((hochschildCupPow (dualDefCocycle k) p).domDomCongr (finCongr (by omega : 2 * p = 2 * p - 1 + 1)))
        (fun _ => DualNumber.eps)) = 1 := by
    change TrivSqZeroExt.fst (hochschildCupPow (dualDefCocycle k) p (fun _ => DualNumber.eps)) = 1
    rw [dualDefCocycle_cupPow_eps k p]
    rfl
  have hL : TrivSqZeroExt.fst
      (hochschildDiff (fun y => g y) (fun _ : Fin (2 * p - 1 + 1) => DualNumber.eps)) = 0 := by
    unfold hochschildDiff
    have hmid : ∀ i : Fin (2 * p - 1),
        g (faceMul i (fun _ : Fin (2 * p - 1 + 1) => DualNumber.eps)) = 0 := by
      intro i
      refine g.map_coord_zero i ?_
      dsimp only [faceMul]
      rw [if_neg (lt_irrefl _), if_pos rfl]
      exact DualNumber.eps_mul_eps
    simp_rw [hmid, smul_zero, Finset.sum_const_zero, add_zero]
    rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul, DualNumber.fst_eps, zero_mul, zero_add]
    have hz : ∀ (c : ℤ) (a : DualNumber k),
        TrivSqZeroExt.fst (c • a) = c • TrivSqZeroExt.fst a := fun c a => by
      rw [← Int.cast_smul_eq_zsmul k, ← Int.cast_smul_eq_zsmul k, TrivSqZeroExt.fst_smul]
    rw [hz, TrivSqZeroExt.fst_mul, DualNumber.fst_eps, mul_zero, smul_zero]
  rw [hL, hR] at heval
  exact zero_ne_one heval

/-! ### Part 4: Hasse–Schmidt biderivation deformations induce canonical divided powers -/

private lemma linToCochain1_cocycle {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {D₁ D₂ : A →ₗ[k] A} (hD : IsHasseSchmidt2 D₁ D₂) :
    IsHochschildCocycle (linToCochain1 D₁) := by
  unfold IsHochschildCocycle
  funext x
  unfold hochschildDiff
  dsimp only
  rw [Fin.sum_univ_one]
  simp only [Fin.val_zero, zero_add, pow_one, neg_one_smul, show (-1 : ℤ) ^ 2 = 1 by norm_num,
    one_smul, Pi.zero_apply, linToCochain1, MultilinearMap.coe_mk, faceMul, lt_irrefl, ↓reduceIte]
  have h1 : x (0 : Fin 1).succ = x 1 := rfl
  have h2 : x (0 : Fin 1).castSucc = x 0 := rfl
  have h3 : x (Fin.last 1) = x 1 := rfl
  have h4 : x ⟨0, Nat.lt_trans (0 : Fin 1).isLt (Nat.lt_succ_self 1)⟩ = x 0 := rfl
  have h5 : x ⟨0 + 1, Nat.succ_lt_succ (0 : Fin 1).isLt⟩ = x 1 := rfl
  rw [h1, h2, h3, h4, h5, hD.1 (x 0) (x 1)]
  abel

private lemma hasseSchmidt_cup_self_coboundary {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {D₁ D₂ : A →ₗ[k] A} (hD : IsHasseSchmidt2 D₁ D₂) :
    IsHochschildCoboundary (n := 1) (hochschildCup (linToCochain1 D₁) (linToCochain1 D₁)) := by
  refine ⟨-linToCochain1 D₂, ?_⟩
  funext x
  change hochschildDiff (-(fun y => linToCochain1 D₂ y)) x = _
  rw [hochschildDiff_neg, Pi.neg_apply]
  unfold hochschildDiff
  dsimp only
  rw [Fin.sum_univ_one]
  simp only [Fin.val_zero, zero_add, pow_one, neg_one_smul, show (-1 : ℤ) ^ 2 = 1 by norm_num,
    one_smul, linToCochain1, hochschildCup, MultilinearMap.coe_mk, faceMul, lt_irrefl, ↓reduceIte]
  have h1 : x (0 : Fin 1).succ = x 1 := rfl
  have h2 : x (0 : Fin 1).castSucc = x 0 := rfl
  have h3 : x (Fin.last 1) = x 1 := rfl
  have h4 : x ⟨0, Nat.lt_trans (0 : Fin 1).isLt (Nat.lt_succ_self 1)⟩ = x 0 := rfl
  have h5 : x ⟨0 + 1, Nat.succ_lt_succ (0 : Fin 1).isLt⟩ = x 1 := rfl
  have h6 : x (Fin.castAdd 1 0) = x 0 := rfl
  have h7 : x (Fin.natAdd 1 0) = x 1 := rfl
  rw [h1, h2, h3, h4, h5, h6, h7, hD.2 (x 0) (x 1)]
  abel

private lemma der_cup_anticomm {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    {D E : A →ₗ[k] A}
    (hD : ∀ a b : A, D (a * b) = a * D b + D a * b)
    (hE : ∀ a b : A, E (a * b) = a * E b + E a * b) :
    IsHochschildCoboundary (n := 1)
      (hochschildCup (linToCochain1 D) (linToCochain1 E) +
        hochschildCup (linToCochain1 E) (linToCochain1 D)) := by
  refine ⟨-linToCochain1 (D.comp E), ?_⟩
  funext x
  change hochschildDiff (-(fun y => linToCochain1 (D.comp E) y)) x = _
  rw [hochschildDiff_neg, Pi.neg_apply]
  unfold hochschildDiff
  dsimp only
  rw [Fin.sum_univ_one]
  simp only [Fin.val_zero, zero_add, pow_one, neg_one_smul, show (-1 : ℤ) ^ 2 = 1 by norm_num,
    one_smul, linToCochain1, hochschildCup, add_apply, MultilinearMap.coe_mk,
    LinearMap.comp_apply, faceMul, lt_irrefl, ↓reduceIte]
  have h1 : x (0 : Fin 1).succ = x 1 := rfl
  have h2 : x (0 : Fin 1).castSucc = x 0 := rfl
  have h3 : x (Fin.last 1) = x 1 := rfl
  have h4 : x ⟨0, Nat.lt_trans (0 : Fin 1).isLt (Nat.lt_succ_self 1)⟩ = x 0 := rfl
  have h5 : x ⟨0 + 1, Nat.succ_lt_succ (0 : Fin 1).isLt⟩ = x 1 := rfl
  have h6 : x (Fin.castAdd 1 0) = x 0 := rfl
  have h7 : x (Fin.natAdd 1 0) = x 1 := rfl
  rw [h1, h2, h3, h4, h5, h6, h7, hE (x 0) (x 1), map_add, hD (x 0) (E (x 1)), hD (E (x 0)) (x 1)]
  ring

private lemma bider_cup_self_coboundary {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    {D₁ D₂ E₁ E₂ : A →ₗ[k] A} (hD : IsHasseSchmidt2 D₁ D₂) (hE : IsHasseSchmidt2 E₁ E₂) :
    IsHochschildCoboundary (n := 3)
      (hochschildCup (m := 2) (n := 2)
        (hochschildCup (linToCochain1 D₁) (linToCochain1 E₁))
        (hochschildCup (linToCochain1 D₁) (linToCochain1 E₁))) := by
  let d := linToCochain1 D₁
  let e := linToCochain1 E₁
  have hd : IsHochschildCocycle d := linToCochain1_cocycle hD
  have he : IsHochschildCocycle e := linToCochain1_cocycle hE
  have hanti : IsHochschildCoboundary (n := 1) (hochschildCup e d + hochschildCup d e) := by
    rw [add_comm]
    exact der_cup_anticomm hD.1 hE.1
  have hstep1 : IsHochschildCoboundary (n := 2)
      ((hochschildCup (hochschildCup e d + hochschildCup d e) e).domDomCongr (finCongr (by omega : 2 + 1 = 2 + 1))) :=
    isHochschildCoboundary_cup_left hanti he
  have hstep2 : IsHochschildCoboundary (n := 3)
      ((hochschildCup d
        ((hochschildCup (hochschildCup e d + hochschildCup d e) e).domDomCongr (finCongr (by omega : 2 + 1 = 2 + 1)))).domDomCongr
        (finCongr (by omega : 1 + 3 = 3 + 1))) :=
    isHochschildCoboundary_cup_right hd hstep1
  have hdd : IsHochschildCoboundary (n := 1) (hochschildCup d d) :=
    hasseSchmidt_cup_self_coboundary hD
  have hee_coc : IsHochschildCocycle (hochschildCup e e) := isHochschildCocycle_cup he he
  have hstep3 : IsHochschildCoboundary (n := 3)
      ((hochschildCup (hochschildCup d d) (hochschildCup e e)).domDomCongr (finCongr (by omega : 2 + 2 = 3 + 1))) :=
    isHochschildCoboundary_cup_left hdd hee_coc
  have hdiff :
      hochschildCup (hochschildCup d e) (hochschildCup d e) =
        ((hochschildCup d
          ((hochschildCup (hochschildCup e d + hochschildCup d e) e).domDomCongr (finCongr (by omega : 2 + 1 = 2 + 1)))).domDomCongr
          (finCongr (by omega : 1 + 3 = 3 + 1))) -
        ((hochschildCup (hochschildCup d d) (hochschildCup e e)).domDomCongr (finCongr (by omega : 2 + 2 = 3 + 1))) := by
    ext x
    simp only [sub_apply, MultilinearMap.domDomCongr_apply, hochschildCup,
      add_apply, MultilinearMap.coe_mk, d, e, linToCochain1]
    have h0 : x (Fin.castAdd 2 (Fin.castAdd 1 0)) = x 0 := congrArg x (Fin.ext (by simp))
    have h1 : x (Fin.castAdd 2 (Fin.natAdd 1 0)) = x 1 := congrArg x (Fin.ext (by simp))
    have h2 : x (Fin.natAdd 2 (Fin.castAdd 1 0)) = x 2 := congrArg x (Fin.ext (by simp))
    have h3 : x (Fin.natAdd 2 (Fin.natAdd 1 0)) = x 3 := congrArg x (Fin.ext (by simp))
    have ha0 : x (finCongr (by omega : 1 + 3 = 3 + 1) (Fin.castAdd 3 0)) = x 0 := congrArg x (Fin.ext (by simp))
    have ha1 : x (finCongr (by omega : 1 + 3 = 3 + 1) (Fin.natAdd 1 (finCongr (by omega : 2 + 1 = 2 + 1) (Fin.castAdd 1 (Fin.castAdd 1 0))))) = x 1 := congrArg x (Fin.ext (by simp))
    have ha2 : x (finCongr (by omega : 1 + 3 = 3 + 1) (Fin.natAdd 1 (finCongr (by omega : 2 + 1 = 2 + 1) (Fin.castAdd 1 (Fin.natAdd 1 (0 : Fin 1)))))) = x 2 := congrArg x (Fin.ext (by simp))
    have ha3 : x (finCongr (by omega : 1 + 3 = 3 + 1) (Fin.natAdd 1 (finCongr (by omega : 2 + 1 = 2 + 1) (Fin.natAdd 2 0)))) = x 3 := congrArg x (Fin.ext (by simp))
    have hb0 : x (finCongr (by omega : 2 + 2 = 3 + 1) (Fin.castAdd 2 (Fin.castAdd 1 0))) = x 0 := congrArg x (Fin.ext (by simp))
    have hb1 : x (finCongr (by omega : 2 + 2 = 3 + 1) (Fin.castAdd 2 (Fin.natAdd 1 (0 : Fin 1)))) = x 1 := congrArg x (Fin.ext (by simp))
    have hb2 : x (finCongr (by omega : 2 + 2 = 3 + 1) (Fin.natAdd 2 (Fin.castAdd 1 0))) = x 2 := congrArg x (Fin.ext (by simp))
    have hb3 : x (finCongr (by omega : 2 + 2 = 3 + 1) (Fin.natAdd 2 (Fin.natAdd 1 (0 : Fin 1)))) = x 3 := congrArg x (Fin.ext (by simp))
    rw [h0, h1, h2, h3, ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3]
    ring
  rw [hdiff, sub_eq_add_neg]
  exact isHochschildCoboundary_add hstep2 (isHochschildCoboundary_neg hstep3)

/-- Gerstenhaber's circle product `f ∘ g ∈ C³(A, A)` for `2`-cochains `f, g`. -/
private def circleProd2 {k A : Type*} [Field k] [Ring A] [Algebra k A]
    (f g : MultilinearMap k (fun _ : Fin 2 => A) A) :
    MultilinearMap k (fun _ : Fin 3 => A) A where
  toFun x := f ![g ![x 0, x 1], x 2] - f ![x 0, g ![x 1, x 2]]
  map_update_add' := by
    intro inst x idx a b
    have hinst : inst = instDecidableEqFin 3 := Subsingleton.elim _ _
    subst hinst
    have hidx : idx = 0 ∨ idx = 1 ∨ idx = 2 := by fin_cases idx <;> simp
    rcases hidx with rfl | rfl | rfl
    · have h0 : ∀ c : A, ![g ![Function.update x 0 c 0, Function.update x 0 c 1], Function.update x 0 c 2] =
          Function.update ![g ![x 0, x 1], x 2] 0 (g ![c, x 1]) := by
        intro c; funext j; fin_cases j <;> simp
      have h0g : ∀ c : A, ![c, x 1] = Function.update ![x 0, x 1] 0 c := by
        intro c; funext j; fin_cases j <;> simp
      have h1 : ∀ c : A, ![Function.update x 0 c 0, g ![Function.update x 0 c 1, Function.update x 0 c 2]] =
          Function.update ![x 0, g ![x 1, x 2]] 0 c := by
        intro c; funext j; fin_cases j <;> simp
      rw [h0 (a + b), h0 a, h0 b, h1 (a + b), h1 a, h1 b, h0g (a + b), h0g a, h0g b,
        g.map_update_add, f.map_update_add, f.map_update_add]
      abel
    · have h0 : ∀ c : A, ![g ![Function.update x 1 c 0, Function.update x 1 c 1], Function.update x 1 c 2] =
          Function.update ![g ![x 0, x 1], x 2] 0 (g ![x 0, c]) := by
        intro c; funext j; fin_cases j <;> simp
      have h0g : ∀ c : A, ![x 0, c] = Function.update ![x 0, x 1] 1 c := by
        intro c; funext j; fin_cases j <;> simp
      have h1 : ∀ c : A, ![Function.update x 1 c 0, g ![Function.update x 1 c 1, Function.update x 1 c 2]] =
          Function.update ![x 0, g ![x 1, x 2]] 1 (g ![c, x 2]) := by
        intro c; funext j; fin_cases j <;> simp
      have h1g : ∀ c : A, ![c, x 2] = Function.update ![x 1, x 2] 0 c := by
        intro c; funext j; fin_cases j <;> simp
      rw [h0 (a + b), h0 a, h0 b, h1 (a + b), h1 a, h1 b, h0g (a + b), h0g a, h0g b,
        h1g (a + b), h1g a, h1g b, g.map_update_add, g.map_update_add,
        f.map_update_add, f.map_update_add]
      abel
    · have h0 : ∀ c : A, ![g ![Function.update x 2 c 0, Function.update x 2 c 1], Function.update x 2 c 2] =
          Function.update ![g ![x 0, x 1], x 2] 1 c := by
        intro c; funext j; fin_cases j <;> simp
      have h1 : ∀ c : A, ![Function.update x 2 c 0, g ![Function.update x 2 c 1, Function.update x 2 c 2]] =
          Function.update ![x 0, g ![x 1, x 2]] 1 (g ![x 1, c]) := by
        intro c; funext j; fin_cases j <;> simp
      have h1g : ∀ c : A, ![x 1, c] = Function.update ![x 1, x 2] 1 c := by
        intro c; funext j; fin_cases j <;> simp
      rw [h0 (a + b), h0 a, h0 b, h1 (a + b), h1 a, h1 b, h1g (a + b), h1g a, h1g b,
        g.map_update_add, f.map_update_add, f.map_update_add]
      abel
  map_update_smul' := by
    intro inst x idx r a
    have hinst : inst = instDecidableEqFin 3 := Subsingleton.elim _ _
    subst hinst
    have hidx : idx = 0 ∨ idx = 1 ∨ idx = 2 := by fin_cases idx <;> simp
    rcases hidx with rfl | rfl | rfl
    · have h0 : ∀ c : A, ![g ![Function.update x 0 c 0, Function.update x 0 c 1], Function.update x 0 c 2] =
          Function.update ![g ![x 0, x 1], x 2] 0 (g ![c, x 1]) := by
        intro c; funext j; fin_cases j <;> simp
      have h0g : ∀ c : A, ![c, x 1] = Function.update ![x 0, x 1] 0 c := by
        intro c; funext j; fin_cases j <;> simp
      have h1 : ∀ c : A, ![Function.update x 0 c 0, g ![Function.update x 0 c 1, Function.update x 0 c 2]] =
          Function.update ![x 0, g ![x 1, x 2]] 0 c := by
        intro c; funext j; fin_cases j <;> simp
      rw [h0 (r • a), h0 a, h1 (r • a), h1 a, h0g (r • a), h0g a,
        g.map_update_smul, f.map_update_smul, f.map_update_smul, smul_sub]
    · have h0 : ∀ c : A, ![g ![Function.update x 1 c 0, Function.update x 1 c 1], Function.update x 1 c 2] =
          Function.update ![g ![x 0, x 1], x 2] 0 (g ![x 0, c]) := by
        intro c; funext j; fin_cases j <;> simp
      have h0g : ∀ c : A, ![x 0, c] = Function.update ![x 0, x 1] 1 c := by
        intro c; funext j; fin_cases j <;> simp
      have h1 : ∀ c : A, ![Function.update x 1 c 0, g ![Function.update x 1 c 1, Function.update x 1 c 2]] =
          Function.update ![x 0, g ![x 1, x 2]] 1 (g ![c, x 2]) := by
        intro c; funext j; fin_cases j <;> simp
      have h1g : ∀ c : A, ![c, x 2] = Function.update ![x 1, x 2] 0 c := by
        intro c; funext j; fin_cases j <;> simp
      rw [h0 (r • a), h0 a, h1 (r • a), h1 a, h0g (r • a), h0g a, h1g (r • a), h1g a,
        g.map_update_smul, g.map_update_smul, f.map_update_smul, f.map_update_smul, smul_sub]
    · have h0 : ∀ c : A, ![g ![Function.update x 2 c 0, Function.update x 2 c 1], Function.update x 2 c 2] =
          Function.update ![g ![x 0, x 1], x 2] 1 c := by
        intro c; funext j; fin_cases j <;> simp
      have h1 : ∀ c : A, ![Function.update x 2 c 0, g ![Function.update x 2 c 1, Function.update x 2 c 2]] =
          Function.update ![x 0, g ![x 1, x 2]] 1 (g ![x 1, c]) := by
        intro c; funext j; fin_cases j <;> simp
      have h1g : ∀ c : A, ![x 1, c] = Function.update ![x 1, x 2] 1 c := by
        intro c; funext j; fin_cases j <;> simp
      rw [h0 (r • a), h0 a, h1 (r • a), h1 a, h1g (r • a), h1g a,
        g.map_update_smul, f.map_update_smul, f.map_update_smul, smul_sub]

/-- Gerstenhaber's degree-2 cup commutativity: `[f ⌣ g] = [g ⌣ f]` in `HH⁴(A)`. -/
private lemma cohomologous_cup_comm_two {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {f g : MultilinearMap k (fun _ : Fin 2 => A) A}
    (hf : IsHochschildCocycle f) (hg : IsHochschildCocycle g) :
    Cohomologous (n := 3) (hochschildCup (m := 2) (n := 2) f g)
      (hochschildCup (m := 2) (n := 2) g f) := by
  refine ⟨-circleProd2 f g, ?_⟩
  funext x
  change hochschildDiff (-(fun y => circleProd2 f g y)) x = _
  rw [hochschildDiff_neg, Pi.neg_apply]
  have coc_eval : ∀ (φ : MultilinearMap k (fun _ : Fin 2 => A) A),
      IsHochschildCocycle φ → ∀ a b c : A,
      a * φ ![b, c] - φ ![a * b, c] + φ ![a, b * c] - φ ![a, b] * c = 0 := by
    intro φ hφ a b c
    have h0 := congr_fun hφ ![a, b, c]
    unfold hochschildDiff at h0
    dsimp only at h0
    rw [Fin.sum_univ_two] at h0
    simp only [Fin.val_zero, Fin.val_one, zero_add, pow_one, neg_one_smul,
      show (-1 : ℤ) ^ 2 = 1 by norm_num, one_smul, show (-1 : ℤ) ^ (2 + 1) = -1 by norm_num,
      Pi.zero_apply] at h0
    have hs : (fun j : Fin 2 => (![a, b, c] : Fin 3 → A) j.succ) = ![b, c] := by
      funext j; fin_cases j <;> rfl
    have hc : (fun j : Fin 2 => (![a, b, c] : Fin 3 → A) j.castSucc) = ![a, b] := by
      funext j; fin_cases j <;> rfl
    have hf0 : faceMul 0 (![a, b, c] : Fin 3 → A) = ![a * b, c] := by
      funext j; fin_cases j <;> simp [faceMul]
    have hf1 : faceMul 1 (![a, b, c] : Fin 3 → A) = ![a, b * c] := by
      funext j; fin_cases j <;> simp [faceMul]
    rw [hs, hc, hf0, hf1] at h0
    have h0' : a * φ ![b, c] - φ ![a * b, c] + φ ![a, b * c] - φ ![a, b] * c =
        a * φ ![b, c] + (-φ ![a * b, c] + φ ![a, b * c]) + -(φ ![a, b] * c) := by abel
    rw [h0']
    exact h0
  have hf_left : ∀ u₁ u₂ u₃ u₄ d : A, u₁ - u₂ + u₃ - u₄ = 0 →
      f ![u₁, d] - f ![u₂, d] + f ![u₃, d] - f ![u₄, d] = 0 := by
    intro u₁ u₂ u₃ u₄ d hu
    have hlin : ∀ u v : A, f ![u + v, d] = f ![u, d] + f ![v, d] := fun u v => by
      have hupd : ∀ c : A, ![c, d] = Function.update ![u, d] 0 c := fun c => by
        funext j; fin_cases j <;> simp
      conv_lhs => rw [hupd (u + v)]
      rw [f.map_update_add, ← hupd u, ← hupd v]
    have hzero : f ![0, d] = 0 := f.map_coord_zero 0 rfl
    have hneg : ∀ u : A, f ![-u, d] = -f ![u, d] := fun u => by
      have h0 : f ![u + (-u), d] = 0 := by rw [add_neg_cancel, hzero]
      rw [hlin] at h0
      exact eq_neg_of_add_eq_zero_right h0
    have hsub : ∀ u v : A, f ![u - v, d] = f ![u, d] - f ![v, d] := fun u v => by
      rw [sub_eq_add_neg, hlin, hneg, ← sub_eq_add_neg]
    rw [← hsub, ← hlin, ← hsub, hu, hzero]
  have hf_right : ∀ a u₁ u₂ u₃ u₄ : A, u₁ - u₂ + u₃ - u₄ = 0 →
      f ![a, u₁] - f ![a, u₂] + f ![a, u₃] - f ![a, u₄] = 0 := by
    intro a u₁ u₂ u₃ u₄ hu
    have hlin : ∀ u v : A, f ![a, u + v] = f ![a, u] + f ![a, v] := fun u v => by
      have hupd : ∀ c : A, ![a, c] = Function.update ![a, u] 1 c := fun c => by
        funext j; fin_cases j <;> simp
      conv_lhs => rw [hupd (u + v)]
      rw [f.map_update_add, ← hupd u, ← hupd v]
    have hzero : f ![a, 0] = 0 := f.map_coord_zero 1 rfl
    have hneg : ∀ u : A, f ![a, -u] = -f ![a, u] := fun u => by
      have h0 : f ![a, u + (-u)] = 0 := by rw [add_neg_cancel, hzero]
      rw [hlin] at h0
      exact eq_neg_of_add_eq_zero_right h0
    have hsub : ∀ u v : A, f ![a, u - v] = f ![a, u] - f ![a, v] := fun u v => by
      rw [sub_eq_add_neg, hlin, hneg, ← sub_eq_add_neg]
    rw [← hsub, ← hlin, ← hsub, hu, hzero]
  let a := x 0; let b := x 1; let c := x 2; let d := x 3
  have e1 := coc_eval f hf (g ![a, b]) c d
  have e2 := coc_eval f hf a (g ![b, c]) d
  have e3 := coc_eval f hf a b (g ![c, d])
  have e4 := hf_left _ _ _ _ d (coc_eval g hg a b c)
  have e5 := hf_right a _ _ _ _ (coc_eval g hg b c d)
  unfold hochschildDiff
  dsimp only
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, zero_add, pow_one, neg_one_smul,
    show (-1 : ℤ) ^ 2 = 1 by norm_num, one_smul, show (-1 : ℤ) ^ 3 = -1 by norm_num,
    show (-1 : ℤ) ^ (3 + 1) = 1 by norm_num, sub_apply, hochschildCup,
    circleProd2, MultilinearMap.coe_mk]
  have hs0 : x (Fin.succ 0) = b := rfl
  have hs1 : x (Fin.succ 1) = c := rfl
  have hs2 : x (Fin.succ 2) = d := rfl
  have hc0 : x (Fin.castSucc 0) = a := rfl
  have hc1 : x (Fin.castSucc 1) = b := rfl
  have hc2 : x (Fin.castSucc 2) = c := rfl
  have hfl : x (Fin.last 3) = d := rfl
  have hf00 : faceMul 0 x 0 = a * b := by simp [faceMul, a, b]
  have hf01 : faceMul 0 x 1 = c := by simp [faceMul, c]
  have hf02 : faceMul 0 x 2 = d := by simp [faceMul, d]
  have hf10 : faceMul 1 x 0 = a := by simp [faceMul, a]
  have hf11 : faceMul 1 x 1 = b * c := by simp [faceMul, b, c]
  have hf12 : faceMul 1 x 2 = d := by simp [faceMul, d]
  have hf20 : faceMul 2 x 0 = a := by simp [faceMul, a]
  have hf21 : faceMul 2 x 1 = b := by simp [faceMul, b]
  have hf22 : faceMul 2 x 2 = c * d := by simp [faceMul, c, d]
  have hca : (fun i : Fin 2 => x (Fin.castAdd 2 i)) = ![a, b] := by
    funext i; fin_cases i <;> rfl
  have hna : (fun j : Fin 2 => x (Fin.natAdd 2 j)) = ![c, d] := by
    funext j; fin_cases j <;> rfl
  rw [hs0, hs1, hs2, hc0, hc1, hc2, hfl, hf00, hf01, hf02, hf10, hf11, hf12, hf20, hf21, hf22,
    hca, hna]
  have halg :
      -(a * (f ![g ![b, c], d] - f ![b, g ![c, d]]) +
          (-(f ![g ![a * b, c], d] - f ![a * b, g ![c, d]]) +
            (f ![g ![a, b * c], d] - f ![a, g ![b * c, d]]) +
            -(f ![g ![a, b], c * d] - f ![a, g ![b, c * d]])) +
          (f ![g ![a, b], c] - f ![a, g ![b, c]]) * d) -
        (f ![a, b] * g ![c, d] - g ![a, b] * f ![c, d]) =
      (g ![a, b] * f ![c, d] - f ![g ![a, b] * c, d] + f ![g ![a, b], c * d] - f ![g ![a, b], c] * d) -
      (a * f ![g ![b, c], d] - f ![a * g ![b, c], d] + f ![a, g ![b, c] * d] - f ![a, g ![b, c]] * d) +
      (a * f ![b, g ![c, d]] - f ![a * b, g ![c, d]] + f ![a, b * g ![c, d]] - f ![a, b] * g ![c, d]) -
      (f ![a * g ![b, c], d] - f ![g ![a * b, c], d] + f ![g ![a, b * c], d] - f ![g ![a, b] * c, d]) -
      (f ![a, b * g ![c, d]] - f ![a, g ![b * c, d]] + f ![a, g ![b, c * d]] - f ![a, g ![b, c] * d]) := by
    simp only [mul_sub, sub_mul]
    abel
  exact sub_eq_zero.mp (halg.trans (by rw [e1, e2, e3, e4, e5]; abel))

/-- Iterated cup product of `2`-cochains indexed by a list `l : List (Fin N)`. -/
private def cupList {k A : Type*} [Field k] [Ring A] [Algebra k A] {N : ℕ}
    (H : Fin N → MultilinearMap k (fun _ : Fin 2 => A) A) :
    (l : List (Fin N)) → MultilinearMap k (fun _ : Fin (2 * l.length) => A) A
  | [] => MultilinearMap.constOfIsEmpty k (fun _ : Fin 0 => A) (1 : A)
  | r :: l => (hochschildCup (H r) (cupList H l)).domDomCongr (finCongr (by simp; omega))

private lemma isHochschildCocycle_cupList {k A : Type*} [Field k] [Ring A] [Algebra k A] {N : ℕ}
    (H : Fin N → MultilinearMap k (fun _ : Fin 2 => A) A)
    (hH : ∀ r : Fin N, IsHochschildCocycle (H r)) :
    ∀ l : List (Fin N), IsHochschildCocycle (cupList H l)
  | [] => hochschildDiff_const_one
  | r :: l =>
    isHochschildCocycle_domDomCongr _ (isHochschildCocycle_cup (hH r) (isHochschildCocycle_cupList H hH l))

private lemma cupList_append {k A : Type*} [Field k] [Ring A] [Algebra k A] {N : ℕ}
    (H : Fin N → MultilinearMap k (fun _ : Fin 2 => A) A) (l₁ l₂ : List (Fin N)) :
    (hochschildCup (cupList H l₁) (cupList H l₂)).domDomCongr
        (finCongr (by simp [mul_add])) =
      cupList H (l₁ ++ l₂) := by
  induction l₁ with
  | nil =>
    ext x
    simp only [cupList, List.nil_append, MultilinearMap.domDomCongr_apply, hochschildCup,
      MultilinearMap.coe_mk, MultilinearMap.constOfIsEmpty_apply, Function.const_apply, one_mul]
    exact mapp_congr _ fun i => congrArg x (Fin.ext (by simp))
  | cons r t ih =>
    ext x
    have hih := congr_arg (fun F => F (fun j => x (finCongr (by simp [List.length_append]; omega) (Fin.natAdd 2 j)))) ih
    simp only [cupList, List.cons_append, MultilinearMap.domDomCongr_apply, hochschildCup,
      MultilinearMap.coe_mk, mul_assoc] at hih ⊢
    rw [← hih]
    exact congrArg₂ (· * ·)
      (mapp_congr _ fun i => congrArg x (Fin.ext (by simp)))
      (congrArg₂ (· * ·)
        (mapp_congr _ fun i => congrArg x (Fin.ext (by simp)))
        (mapp_congr _ fun j => congrArg x (Fin.ext (by simp; omega))))

private lemma cupList_perm {k A : Type*} [Field k] [Ring A] [Algebra k A] {N : ℕ}
    (H : Fin N → MultilinearMap k (fun _ : Fin 2 => A) A)
    (hH : ∀ r : Fin N, IsHochschildCocycle (H r))
    {l₁ l₂ : List (Fin N)} (hperm : l₁.Perm l₂) (hlen : 0 < l₁.length) :
    Cohomologous (n := 2 * l₁.length - 1)
      ((cupList H l₁).domDomCongr (finCongr (by omega)))
      ((cupList H l₂).domDomCongr (finCongr (by have := hperm.length_eq; omega))) := by
  induction hperm with
  | nil => simp at hlen
  | cons a hp ih =>
    rename_i t₁ t₂
    cases t₁ with
    | nil =>
      have ht2 : t₂ = [] := (List.Perm.nil_eq hp).symm
      subst ht2
      exact cohomologous_refl _
    | cons b t₁' =>
      have ht1_pos : 0 < (b :: t₁').length := Nat.succ_pos _
      have hih := ih ht1_pos
      have hcup := cohomologous_cup
        (f₁ := H a) (f₂ := H a)
        (g₁ := (cupList H (b :: t₁')).domDomCongr (finCongr (by omega : 2 * (b :: t₁').length = 2 * (b :: t₁').length - 1 + 1)))
        (g₂ := (cupList H t₂).domDomCongr (finCongr (by have := hp.length_eq; omega : 2 * t₂.length = 2 * (b :: t₁').length - 1 + 1)))
        (hH a)
        (isHochschildCocycle_domDomCongr _ (isHochschildCocycle_cupList H hH (b :: t₁')))
        (cohomologous_refl (H a)) hih
      have hL : ((hochschildCup (H a)
          ((cupList H (b :: t₁')).domDomCongr (finCongr (by omega : 2 * (b :: t₁').length = 2 * (b :: t₁').length - 1 + 1)))).domDomCongr
          (finCongr (by omega : 2 + (2 * (b :: t₁').length - 1 + 1) = (1 + 1 + (2 * (b :: t₁').length - 1)) + 1))).domDomCongr
          (finCongr (by simp; omega : (1 + 1 + (2 * (b :: t₁').length - 1)) + 1 = 2 * (a :: b :: t₁').length - 1 + 1)) =
          (cupList H (a :: b :: t₁')).domDomCongr (finCongr (by omega)) := by
        ext x
        simp only [cupList, MultilinearMap.domDomCongr_apply, hochschildCup, MultilinearMap.coe_mk]
        exact congrArg₂ (· * ·)
          (mapp_congr _ fun i => congrArg x (Fin.ext (by simp)))
          (congrArg₂ (· * ·)
            (mapp_congr _ fun i => congrArg x (Fin.ext (by simp)))
            (mapp_congr _ fun j => congrArg x (Fin.ext (by simp))))
      have hR : ((hochschildCup (H a)
          ((cupList H t₂).domDomCongr (finCongr (by have := hp.length_eq; omega : 2 * t₂.length = 2 * (b :: t₁').length - 1 + 1)))).domDomCongr
          (finCongr (by omega : 2 + (2 * (b :: t₁').length - 1 + 1) = (1 + 1 + (2 * (b :: t₁').length - 1)) + 1))).domDomCongr
          (finCongr (by simp; omega : (1 + 1 + (2 * (b :: t₁').length - 1)) + 1 = 2 * (a :: b :: t₁').length - 1 + 1)) =
          (cupList H (a :: t₂)).domDomCongr (finCongr (by have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega)) := by
        ext x
        simp only [cupList, MultilinearMap.domDomCongr_apply, hochschildCup, MultilinearMap.coe_mk]
        exact congrArg₂ (· * ·)
          (mapp_congr _ fun i => congrArg x (Fin.ext (by simp)))
          (mapp_congr _ fun j => congrArg x (Fin.ext (by simp)))
      rw [← hL, ← hR]
      exact cohomologous_domDomCongr (by simp; omega) hcup
  | swap x y t =>
    have hsw : Cohomologous (n := 3) (hochschildCup (m := 2) (n := 2) (H y) (H x))
        (hochschildCup (m := 2) (n := 2) (H x) (H y)) :=
      cohomologous_cup_comm_two (hH y) (hH x)
    have hcb : IsHochschildCoboundary (n := 3 + 2 * t.length)
        ((hochschildCup (hochschildCup (H y) (H x) - hochschildCup (H x) (H y)) (cupList H t)).domDomCongr
          (finCongr (by omega : 4 + 2 * t.length = 3 + 2 * t.length + 1))) :=
      isHochschildCoboundary_cup_left hsw (isHochschildCocycle_cupList H hH t)
    unfold Cohomologous
    have heq :
        (cupList H (y :: x :: t)).domDomCongr (finCongr (by simp; omega : 2 * (y :: x :: t).length = 2 * (y :: x :: t).length - 1 + 1)) -
        (cupList H (x :: y :: t)).domDomCongr (finCongr (by simp; omega : 2 * (x :: y :: t).length = 2 * (y :: x :: t).length - 1 + 1)) =
        ((hochschildCup (hochschildCup (H y) (H x) - hochschildCup (H x) (H y)) (cupList H t)).domDomCongr
          (finCongr (by omega : 4 + 2 * t.length = 3 + 2 * t.length + 1))).domDomCongr
          (finCongr (by simp; omega : 3 + 2 * t.length + 1 = 2 * (y :: x :: t).length - 1 + 1)) := by
      ext z
      simp only [cupList, sub_apply, MultilinearMap.domDomCongr_apply,
        hochschildCup, MultilinearMap.coe_mk, sub_mul, mul_assoc]
      exact congrArg₂ (· - ·)
        (congrArg₂ (· * ·)
          (mapp_congr _ fun i => congrArg z (Fin.ext (by simp)))
          (congrArg₂ (· * ·)
            (mapp_congr _ fun i => congrArg z (Fin.ext (by simp)))
            (mapp_congr _ fun j => congrArg z (Fin.ext (by simp)))))
        (congrArg₂ (· * ·)
          (mapp_congr _ fun i => congrArg z (Fin.ext (by simp)))
          (congrArg₂ (· * ·)
            (mapp_congr _ fun i => congrArg z (Fin.ext (by simp)))
            (mapp_congr _ fun j => congrArg z (Fin.ext (by simp)))))
    rw [heq]
    exact isHochschildCoboundary_domDomCongr (by simp; omega) hcb
  | trans hp₁ hp₂ ih₁ ih₂ =>
    rename_i l₁' l₂' l₃'
    have hlen₂ : 0 < l₂'.length := by rw [← hp₁.length_eq]; exact hlen
    have h1 := ih₁ hlen
    have h2 := ih₂ hlen₂
    have h2' := cohomologous_domDomCongr (n := 2 * l₁'.length - 1) (by have := hp₁.length_eq; omega) h2
    refine cohomologous_trans h1 ?_
    convert h2' using 1 <;> (ext x; simp only [MultilinearMap.domDomCongr_apply]; exact mapp_congr _ fun i => congrArg x (Fin.ext (by simp)))

private lemma cupList_not_nodup_coboundary {k A : Type*} [Field k] [Ring A] [Algebra k A] {N : ℕ}
    (H : Fin N → MultilinearMap k (fun _ : Fin 2 => A) A)
    (hH : ∀ r : Fin N, IsHochschildCocycle (H r))
    (hHsq : ∀ r : Fin N, IsHochschildCoboundary (n := 3) (hochschildCup (m := 2) (n := 2) (H r) (H r)))
    {l : List (Fin N)} (hnd : ¬ l.Nodup) :
    IsHochschildCoboundary (n := 2 * l.length - 1)
      ((cupList H l).domDomCongr (finCongr (by
        have : l ≠ [] := fun h => hnd (by simp [h])
        have := List.length_pos_of_ne_nil this
        omega))) := by
  have hex : ∃ (r : Fin N) (t : List (Fin N)), l.Perm (r :: r :: t) := by
    induction l with
    | nil => exact absurd List.nodup_nil hnd
    | cons a s ih =>
      rw [List.nodup_cons] at hnd
      push Not at hnd
      by_cases ha : a ∈ s
      · exact ⟨a, s.erase a, (List.perm_cons_erase ha).cons a⟩
      · obtain ⟨r, t, hrt⟩ := ih (hnd ha)
        exact ⟨r, a :: t, (hrt.cons a).trans (List.Perm.swap r a (r :: t) |>.trans
          ((List.Perm.swap r a t).cons r))⟩
  rcases hex with ⟨r, t, hperm⟩
  have hlen : 0 < l.length := by
    rw [hperm.length_eq]; simp
  have hcoh := cupList_perm H hH hperm hlen
  have hcb_rr : IsHochschildCoboundary (n := 3 + 2 * t.length)
      ((hochschildCup (hochschildCup (H r) (H r)) (cupList H t)).domDomCongr
        (finCongr (by omega : 4 + 2 * t.length = 3 + 2 * t.length + 1))) :=
    isHochschildCoboundary_cup_left (hHsq r) (isHochschildCocycle_cupList H hH t)
  have hcb_rr' : IsHochschildCoboundary (n := 2 * l.length - 1)
      ((cupList H (r :: r :: t)).domDomCongr (finCongr (by have := hperm.length_eq; omega))) := by
    have heq :
        (cupList H (r :: r :: t)).domDomCongr (finCongr (by have := hperm.length_eq; omega : 2 * (r :: r :: t).length = 2 * l.length - 1 + 1)) =
        ((hochschildCup (hochschildCup (H r) (H r)) (cupList H t)).domDomCongr
          (finCongr (by omega : 4 + 2 * t.length = 3 + 2 * t.length + 1))).domDomCongr
          (finCongr (by have := hperm.length_eq; simp at this; omega : 3 + 2 * t.length + 1 = 2 * l.length - 1 + 1)) := by
      ext z
      simp only [cupList, MultilinearMap.domDomCongr_apply, hochschildCup, MultilinearMap.coe_mk,
        mul_assoc]
      exact congrArg₂ (· * ·)
        (mapp_congr _ fun i => congrArg z (Fin.ext (by simp)))
        (congrArg₂ (· * ·)
          (mapp_congr _ fun i => congrArg z (Fin.ext (by simp)))
          (mapp_congr _ fun j => congrArg z (Fin.ext (by simp; omega))))
    rw [heq]
    exact isHochschildCoboundary_domDomCongr (by have := hperm.length_eq; simp at this; omega) hcb_rr
  have hsum := isHochschildCoboundary_add hcoh hcb_rr'
  simpa [sub_add_cancel] using hsum

/-- Cup product over a `Finset` of cardinality `m`, ordered by `≤`. -/
private def cupFinset {k A : Type*} [Field k] [Ring A] [Algebra k A] {N : ℕ}
    (H : Fin N → MultilinearMap k (fun _ : Fin 2 => A) A)
    (m : ℕ) (s : Finset (Fin N)) (hs : s.card = m) :
    MultilinearMap k (fun _ : Fin (2 * m) => A) A :=
  (cupList H (s.sort (· ≤ ·))).domDomCongr (finCongr (by rw [Finset.length_sort, hs]))

theorem part4_hasseSchmidt_dp :
    ∀ {k A : Type*} [Field k] [CommRing A] [Algebra k A] {N : ℕ}
      (D₁ D₂ E₁ E₂ : Fin N → (A →ₗ[k] A)),
      (∀ r : Fin N, IsHasseSchmidt2 (D₁ r) (D₂ r)) →
      (∀ r : Fin N, IsHasseSchmidt2 (E₁ r) (E₂ r)) →
      let h : MultilinearMap k (fun _ : Fin 2 => A) A :=
        ∑ r : Fin N, hochschildCup (linToCochain1 (D₁ r)) (linToCochain1 (E₁ r))
      IsHochschildCocycle h ∧ HasDividedPowers h := by
  intro k A _ _ _ N D₁ D₂ E₁ E₂ hD hE
  let H : Fin N → MultilinearMap k (fun _ : Fin 2 => A) A :=
    fun r => hochschildCup (linToCochain1 (D₁ r)) (linToCochain1 (E₁ r))
  have hH : ∀ r : Fin N, IsHochschildCocycle (H r) :=
    fun r => isHochschildCocycle_cup (linToCochain1_cocycle (hD r)) (linToCochain1_cocycle (hE r))
  have hHsq : ∀ r : Fin N, IsHochschildCoboundary (n := 3) (hochschildCup (m := 2) (n := 2) (H r) (H r)) :=
    fun r => bider_cup_self_coboundary (hD r) (hE r)
  have hh_coc : IsHochschildCocycle (∑ r : Fin N, H r) :=
    isHochschildCocycle_sum Finset.univ H fun r _ => hH r
  refine ⟨hh_coc, ?_⟩
  let dp : ∀ m : ℕ, MultilinearMap k (fun _ : Fin (2 * m) => A) A :=
    fun m =>
      ∑ s ∈ ((Finset.univ : Finset (Fin N)).powersetCard m).attach,
        cupFinset H m s.1 (Finset.mem_powersetCard.mp s.2).2
  refine ⟨dp, ?_, ?_, ?_, ?_⟩
  · intro m
    refine isHochschildCocycle_sum _ _ fun s _ => ?_
    exact isHochschildCocycle_domDomCongr _ (isHochschildCocycle_cupList H hH _)
  · dsimp only [dp]
    have h0 : ((Finset.univ : Finset (Fin N)).powersetCard 0).attach =
        {⟨∅, Finset.mem_powersetCard.mpr ⟨Finset.empty_subset _, Finset.card_empty⟩⟩} := by
      ext ⟨s, hs⟩
      simp only [Finset.mem_attach, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
      exact Finset.card_eq_zero.mp (Finset.mem_powersetCard.mp hs).2
    rw [h0, Finset.sum_singleton]
    ext x
    simp only [cupFinset, MultilinearMap.domDomCongr_apply, MultilinearMap.constOfIsEmpty_apply,
      Function.const_apply]
    have h0_eval : ∀ (l : List (Fin N)) (hl : l = []) (y : Fin (2 * l.length) → A), cupList H l y = 1 := by
      intro l hl y; subst hl; rfl
    exact h0_eval _ (Finset.sort_empty _) _
  · have hdp1_eq : dp 1 = ∑ r : Fin N, H r := by
      dsimp only [dp]
      refine Finset.sum_bij
        (fun s _ => (Finset.card_eq_one.mp (Finset.mem_powersetCard.mp s.2).2).choose)
        (fun _ _ => Finset.mem_univ _)
        (fun s₁ _ s₂ _ heq => ?_)
        (fun r _ => ?_)
        (fun s _ => ?_)
      · have hs1 := (Finset.card_eq_one.mp (Finset.mem_powersetCard.mp s₁.2).2).choose_spec
        have hs2 := (Finset.card_eq_one.mp (Finset.mem_powersetCard.mp s₂.2).2).choose_spec
        exact Subtype.ext (by rw [hs1, hs2, heq])
      · refine ⟨⟨{r}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_singleton r⟩⟩,
          Finset.mem_attach _ _, ?_⟩
        have hs := (Finset.card_eq_one.mp (Finset.mem_powersetCard.mp
          (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ {r}, Finset.card_singleton r⟩)).2).choose_spec
        exact Finset.singleton_injective hs.symm
      · set r := (Finset.card_eq_one.mp (Finset.mem_powersetCard.mp s.2).2).choose
        have hs : s.1 = {r} := (Finset.card_eq_one.mp (Finset.mem_powersetCard.mp s.2).2).choose_spec
        have hsort : s.1.sort (· ≤ ·) = [r] := by
          rw [hs, Finset.sort_singleton]
        ext x
        simp only [cupFinset, MultilinearMap.domDomCongr_apply]
        have hcup1 : ∀ (l : List (Fin N)) (hl : l = [r]) (y : Fin (2 * l.length) → A),
            cupList H l y = H r (fun i => y ⟨i, by subst hl; simp⟩) := by
          intro l hl y
          subst hl
          simp only [cupList, MultilinearMap.domDomCongr_apply, hochschildCup,
            MultilinearMap.coe_mk, MultilinearMap.constOfIsEmpty_apply, Function.const_apply, mul_one]
          exact mapp_congr _ fun i => congrArg y (Fin.ext (by simp))
        rw [hcup1 _ hsort]
        exact mapp_congr _ fun i => congrArg x (Fin.ext (by simp))
    rw [hdp1_eq]
    exact cohomologous_refl _
  · intro m n hmn
    let Sm := ((Finset.univ : Finset (Fin N)).powersetCard m).attach
    let Sn := ((Finset.univ : Finset (Fin N)).powersetCard n).attach
    let Smn := ((Finset.univ : Finset (Fin N)).powersetCard (m + n)).attach
    have hLHS :
        (hochschildCup (dp m) (dp n)).domDomCongr (finCongr (by omega : 2 * m + 2 * n = 2 * (m + n) - 1 + 1)) =
        ∑ p ∈ Sm ×ˢ Sn,
          (hochschildCup
            (cupFinset H m p.1.1 (Finset.mem_powersetCard.mp p.1.2).2)
            (cupFinset H n p.2.1 (Finset.mem_powersetCard.mp p.2.2).2)).domDomCongr
            (finCongr (by omega)) := by
      dsimp only [dp]
      rw [hochschildCup_sum_left]
      simp_rw [hochschildCup_sum_right]
      ext x
      simp only [MultilinearMap.domDomCongr_apply, sum_apply, Finset.sum_product]
      rfl
    let term : {x // x ∈ (Finset.univ : Finset (Fin N)).powersetCard m} ×
               {x // x ∈ (Finset.univ : Finset (Fin N)).powersetCard n} →
               MultilinearMap k (fun _ : Fin (2 * (m + n) - 1 + 1) => A) A :=
      fun p =>
        if hdisj : Disjoint p.1.1 p.2.1 then
          (cupFinset H (m + n) (p.1.1 ∪ p.2.1)
            (by rw [Finset.card_union_of_disjoint hdisj,
                    (Finset.mem_powersetCard.mp p.1.2).2,
                    (Finset.mem_powersetCard.mp p.2.2).2])).domDomCongr
            (finCongr (by omega))
        else
          0
    have hpair_coh : ∀ p ∈ Sm ×ˢ Sn,
        Cohomologous (n := 2 * (m + n) - 1)
          ((hochschildCup
            (cupFinset H m p.1.1 (Finset.mem_powersetCard.mp p.1.2).2)
            (cupFinset H n p.2.1 (Finset.mem_powersetCard.mp p.2.2).2)).domDomCongr
            (finCongr (by omega)))
          (term p) := by
      intro p _
      rcases p with ⟨⟨s, hs⟩, ⟨t, ht⟩⟩
      have hsc : s.card = m := (Finset.mem_powersetCard.mp hs).2
      have htc : t.card = n := (Finset.mem_powersetCard.mp ht).2
      have hlen_app : (s.sort (· ≤ ·) ++ t.sort (· ≤ ·)).length = m + n := by
        rw [List.length_append, Finset.length_sort, Finset.length_sort, hsc, htc]
      have happ_eq :
          (hochschildCup (cupFinset H m s hsc) (cupFinset H n t htc)).domDomCongr
            (finCongr (by omega : 2 * m + 2 * n = 2 * (m + n) - 1 + 1)) =
          (cupList H (s.sort (· ≤ ·) ++ t.sort (· ≤ ·))).domDomCongr
            (finCongr (by rw [hlen_app]; omega)) := by
        have hbase := cupList_append H (s.sort (· ≤ ·)) (t.sort (· ≤ ·))
        ext x
        have hx := congr_arg (fun F => F (fun i => x (finCongr (by rw [hlen_app]; omega) i))) hbase
        simp only [MultilinearMap.domDomCongr_apply, hochschildCup, MultilinearMap.coe_mk,
          cupFinset] at hx ⊢
        rw [← hx]
        exact congrArg₂ (· * ·)
          (mapp_congr _ fun i => congrArg x (Fin.ext (by simp)))
          (mapp_congr _ fun j => congrArg x (Fin.ext (by simp [Finset.length_sort, hsc])))
      rw [happ_eq]
      dsimp only [term]
      by_cases hdisj : Disjoint s t
      · rw [dif_pos hdisj]
        have hnd_app : (s.sort (· ≤ ·) ++ t.sort (· ≤ ·)).Nodup := by
          rw [List.nodup_append]
          refine ⟨Finset.sort_nodup _ _, Finset.sort_nodup _ _, fun a ha b hb hab => ?_⟩
          subst hab
          exact Finset.disjoint_left.mp hdisj ((Finset.mem_sort (· ≤ ·)).mp ha)
            ((Finset.mem_sort (· ≤ ·)).mp hb)
        have hperm : (s.sort (· ≤ ·) ++ t.sort (· ≤ ·)).Perm ((s ∪ t).sort (· ≤ ·)) := by
          rw [List.perm_ext_iff_of_nodup hnd_app (Finset.sort_nodup _ _)]
          intro a
          simp [List.mem_append, Finset.mem_sort, Finset.mem_union]
        have hpos : 0 < (s.sort (· ≤ ·) ++ t.sort (· ≤ ·)).length := by
          rw [hlen_app]; exact hmn
        have hp := cupList_perm H hH hperm hpos
        have hp' := cohomologous_domDomCongr (by rw [hlen_app]) hp
        convert hp' using 1
        · ext x
          simp only [MultilinearMap.domDomCongr_apply]
          exact mapp_congr _ fun i => congrArg x (Fin.ext (by simp))
        · ext x
          simp only [MultilinearMap.domDomCongr_apply, cupFinset]
          exact mapp_congr _ fun i => congrArg x (Fin.ext (by simp))
      · rw [dif_neg hdisj]
        unfold Cohomologous
        rw [sub_zero]
        have hnd : ¬ (s.sort (· ≤ ·) ++ t.sort (· ≤ ·)).Nodup := by
          intro hnd_app
          apply hdisj
          rw [Finset.disjoint_left]
          intro a has hat
          have hdis := (List.nodup_append.mp hnd_app).2.2
          exact hdis a ((Finset.mem_sort (· ≤ ·)).mpr has) a ((Finset.mem_sort (· ≤ ·)).mpr hat) rfl
        have hcb := cupList_not_nodup_coboundary H hH hHsq hnd
        have hcb' := isHochschildCoboundary_domDomCongr (by rw [hlen_app]) hcb
        convert hcb' using 1
        ext x
        simp only [MultilinearMap.domDomCongr_apply]
        exact mapp_congr _ fun i => congrArg x (Fin.ext (by simp))
    have hRHS_eq :
        ∑ p ∈ Sm ×ˢ Sn, term p =
        (((Nat.choose (m + n) m : k) • dp (m + n)).domDomCongr (finCongr (by omega))) := by
      have hfilt : ∑ p ∈ Sm ×ˢ Sn, term p =
          ∑ p ∈ (Sm ×ˢ Sn).filter (fun p => Disjoint p.1.1 p.2.1), term p := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ => ?_
        dsimp only [term]
        split_ifs <;> rfl
      rw [hfilt]
      have hRHS_exp :
          (((Nat.choose (m + n) m : k) • dp (m + n)).domDomCongr (finCongr (by omega : 2 * (m + n) = 2 * (m + n) - 1 + 1))) =
          ∑ q ∈ Smn.sigma (fun u => u.1.powersetCard m),
            (cupFinset H (m + n) q.1.1 (Finset.mem_powersetCard.mp q.1.2).2).domDomCongr
              (finCongr (by omega)) := by
        rw [Finset.sum_sigma]
        ext x
        simp only [dp, MultilinearMap.domDomCongr_apply, smul_apply,
          sum_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        have hcard : (u.1.powersetCard m).card = Nat.choose (m + n) m := by
          rw [Finset.card_powersetCard, (Finset.mem_powersetCard.mp u.2).2]
        rw [← hcard, Nat.cast_smul_eq_nsmul k, ← Finset.sum_const]
      rw [hRHS_exp]
      refine Finset.sum_bij
        (fun p hp =>
          ⟨⟨p.1.1 ∪ p.2.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
              have hd := (Finset.mem_filter.mp hp).2
              rw [Finset.card_union_of_disjoint hd,
                  (Finset.mem_powersetCard.mp p.1.2).2,
                  (Finset.mem_powersetCard.mp p.2.2).2]⟩⟩,
           p.1.1⟩)
        (fun p _ => ?_) (fun p₁ hp₁ p₂ hp₂ heq => ?_) (fun q hq => ?_) (fun p hp => ?_)
      · simp only [Finset.mem_sigma, Finset.mem_attach, true_and, Finset.mem_powersetCard, Smn]
        exact ⟨Finset.subset_union_left, (Finset.mem_powersetCard.mp p.1.2).2⟩
      · have hd₁ := (Finset.mem_filter.mp hp₁).2
        have hd₂ := (Finset.mem_filter.mp hp₂).2
        have hu : p₁.1.1 ∪ p₁.2.1 = p₂.1.1 ∪ p₂.2.1 := congr_arg (fun z => z.1.1) heq
        have hs : p₁.1.1 = p₂.1.1 := by simpa using congr_arg Sigma.snd heq
        have ht : p₁.2.1 = p₂.2.1 := by
          have h1 : (p₁.1.1 ∪ p₁.2.1) \ p₁.1.1 = p₁.2.1 := Finset.union_sdiff_cancel_left hd₁
          have h2 : (p₂.1.1 ∪ p₂.2.1) \ p₂.1.1 = p₂.2.1 := Finset.union_sdiff_cancel_left hd₂
          rw [← h1, ← h2, hu, hs]
        exact Prod.ext (Subtype.ext hs) (Subtype.ext ht)
      · rcases q with ⟨⟨u, hu⟩, s⟩
        simp only [Finset.mem_sigma, Finset.mem_attach, true_and, Finset.mem_powersetCard, Smn] at hq
        have huc : u.card = m + n := (Finset.mem_powersetCard.mp hu).2
        have hsc : s.card = m := hq.2
        have htc : (u \ s).card = n := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hq.1]
          omega
        refine ⟨(⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hsc⟩⟩,
                 ⟨u \ s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, htc⟩⟩), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_attach, true_and, Sm, Sn]
          exact Finset.disjoint_sdiff
        · refine Sigma.ext (Subtype.ext (Finset.union_sdiff_of_subset hq.1)) (heq_of_eq rfl)
      · have hd := (Finset.mem_filter.mp hp).2
        dsimp only [term]
        rw [dif_pos hd]
    rw [hLHS, ← hRHS_eq]
    exact cohomologous_sum _ _ _ hpair_coh

end OMA.P_mo_383584

theorem OMA.solution : type_of% @OMA.S_mo_383584.main :=
  ⟨OMA.P_mo_383584.part1_firstOrder_iff_cocycle,
   OMA.P_mo_383584.part2_charP_cupPow_coboundary,
   OMA.P_mo_383584.part3_dualNumber_no_dp,
   OMA.P_mo_383584.part4_hasseSchmidt_dp⟩
