import OMAStatements.S_mo_393308
import Mathlib

/-!
# Proof for MathOverflow 393308: Zonal polynomial substitution projections at α = 2

We prove all five parts of `OMA.S_mo_393308.main`:
1. `mobius * (1 - X) = X` from the formal inverse `invOneSubPow ℚ 1`.
2. `coeff j (mobius ^ r) = (j - 1).choose (r - 1)` for `r ≤ j` (and `0` otherwise), proved by
   induction via the Pascal recurrence extracted from `mobius ^ (r + 1) * (1 - X) = X * mobius ^ r`.
3. General `transform d f` projection formula by expanding `hall` and exchanging finite sums.
4–5. Exact closed forms for `row` and `col` projections by factoring out the allocation sum
   `∑ a : Alloc p d, weight p a = coeff (n + d) (mobius ^ n)` and evaluating the partition sum
   `∑ p : Nat.Partition n, t ^ p.parts.card / z n p.parts = (∏ j ∈ range n, (t + j)) / n!`
   via the bijection `{p : Nat.Partition n // r ∈ p.parts} ≃ Nat.Partition (n - r)`.
-/

namespace OMA.P_mo_393308

open Finset PowerSeries OMA.S_mo_393308

private lemma factor_ne_zero (r a : ℕ) (hr : 0 < r) : factor r a ≠ 0 := by
  dsimp [factor]
  positivity

private lemma z_ne_zero (N : ℕ) (s : Multiset ℕ) : z N s ≠ 0 := by
  dsimp [z]
  refine Finset.prod_ne_zero_iff.mpr fun r hr => ?_
  exact factor_ne_zero r (s.count r) (Finset.mem_Icc.mp hr).1

private lemma density_ne_zero {n : ℕ} (p : Nat.Partition n) : density p ≠ 0 := by
  dsimp [density]
  exact mul_ne_zero (by positivity) (z_ne_zero n p.parts)

private lemma doubleFactorial_ne_zero (k : ℕ) : Nat.doubleFactorial k ≠ 0 := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
      rcases k with _ | _ | k
      · simp
      · simp
      · change (k + 2) * Nat.doubleFactorial k ≠ 0
        exact mul_ne_zero (Nat.succ_ne_zero _) (ih k (by omega))

private lemma coeff_mul_X_zero (f : PowerSeries ℚ) : coeff 0 (f * X) = 0 := by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  simp only [HasAntidiagonal.mem_antidiagonal] at hx
  have hx2 : x.2 = 0 := by omega
  simp [hx2, coeff_X]

private lemma coeff_mul_X_succ (f : PowerSeries ℚ) (j : ℕ) :
    coeff (j + 1) (f * X) = coeff j f := by
  rw [coeff_mul]
  have hmem : (j, 1) ∈ HasAntidiagonal.antidiagonal (j + 1) := by simp
  rw [Finset.sum_eq_single (j, 1) ?_ (fun h => absurd hmem h)]
  · simp [coeff_X]
  · rintro ⟨a, b⟩ hab hne
    simp only [HasAntidiagonal.mem_antidiagonal] at hab
    have hb : b ≠ 1 := fun hb1 => hne (Prod.ext (by omega) hb1)
    simp [coeff_X, hb]

private lemma part1_mobius_mul : mobius * (1 - X) = X := by
  dsimp [mobius]
  have hinv : (invOneSubPow ℚ 1).val * (1 - X) = 1 := by
    unfold invOneSubPow
    dsimp
    simp only [Nat.choose_zero_right, Nat.cast_one]
    rw [mul_sub, mul_one]
    ext n
    rw [map_sub]
    cases n with
    | zero => simp [coeff_mul_X_zero]
    | succ k => rw [coeff_mul_X_succ]; simp
  rw [mul_assoc, hinv, mul_one]

private lemma coeff_mobius (j : ℕ) :
    coeff j mobius = if 1 ≤ j then 1 else 0 := by
  have hrel : mobius = X + mobius * X := by
    have h := part1_mobius_mul
    rw [mul_sub, mul_one] at h
    exact eq_add_of_sub_eq h
  induction j with
  | zero =>
      rw [hrel, map_add, coeff_zero_X, coeff_mul_X_zero, zero_add]
      simp
  | succ j ih =>
      rw [hrel, map_add, coeff_X, coeff_mul_X_succ]
      rcases j with _ | j
      · simp [ih]
      · simp [ih]

private lemma part2_coeff_mobius_pow :
    ∀ r j : ℕ, 0 < r → coeff j (mobius ^ r) = if r ≤ j then ((j - 1).choose (r - 1) : ℚ) else 0 := by
  intro r
  induction r with
  | zero =>
      intro j hr
      exact absurd hr (Nat.lt_irrefl 0)
  | succ r ih =>
      intro j _
      rcases r with _ | r
      · simpa using coeff_mobius j
      · have hr : 0 < r + 1 := Nat.succ_pos r
        have hrel : mobius ^ (r + 2) = mobius ^ (r + 1) * X + mobius ^ (r + 2) * X := by
          have h := congrArg (mobius ^ (r + 1) * ·) part1_mobius_mul
          rw [← mul_assoc, ← pow_succ, mul_sub, mul_one] at h
          exact eq_add_of_sub_eq h
        induction j with
        | zero =>
            rw [hrel, map_add, coeff_mul_X_zero, coeff_mul_X_zero, add_zero]
            simp
        | succ j ihj =>
            rw [hrel, map_add, coeff_mul_X_succ, coeff_mul_X_succ, ih j hr, ihj]
            rcases lt_trichotomy j (r + 1) with hlt | heq | hgt
            · have h1 : ¬ r + 1 ≤ j := by omega
              have h2 : ¬ r + 2 ≤ j := by omega
              have h3 : ¬ r + 2 ≤ j + 1 := by omega
              simp [h1, h2, h3]
            · subst heq
              have h2 : ¬ r + 2 ≤ r + 1 := by omega
              simp [h2]
            · have h1 : r + 1 ≤ j := by omega
              have h2 : r + 2 ≤ j := by omega
              have h3 : r + 2 ≤ j + 1 := by omega
              simp only [h1, h2, h3, ↓reduceIte]
              have hchoose : j.choose (r + 1) = (j - 1).choose r + (j - 1).choose (r + 1) := by
                obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
                subst hj'
                simpa using Nat.choose_succ_succ j' r
              have hj1 : j + 1 - 1 = j := by omega
              have hr1 : r + 2 - 1 = r + 1 := by omega
              have hr0 : r + 1 - 1 = r := by omega
              rw [hj1, hr1, hr0, hchoose, Nat.cast_add]

private lemma part3_proj_transform :
    ∀ n d : ℕ, ∀ f : Profile n, ∀ g : Profile (n + d),
      projection (transform d f) g =
        (∑ p : Nat.Partition n, f p * ∑ a : Alloc p d,
          weight p a * g (shape p a) * density (shape p a)) / hall g g := by
  intro n d f g
  dsimp only [projection]
  congr 1
  dsimp only [hall, transform, density]
  calc
    ∑ q : Nat.Partition (n + d),
        (∑ p : Nat.Partition n, f p * ∑ a : Alloc p d, if shape p a = q then weight p a else 0) *
          g q * (2 ^ q.parts.card * z (n + d) q.parts)
        = ∑ q : Nat.Partition (n + d), ∑ p : Nat.Partition n,
            f p * ∑ a : Alloc p d,
              (if shape p a = q then weight p a * g q * (2 ^ q.parts.card * z (n + d) q.parts) else 0) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [mul_assoc, mul_assoc]
          refine congrArg (f p * ·) ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          split_ifs <;> ring
    _ = ∑ p : Nat.Partition n, f p * ∑ a : Alloc p d, ∑ q : Nat.Partition (n + d),
          (if shape p a = q then weight p a * g q * (2 ^ q.parts.card * z (n + d) q.parts) else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
    _ = ∑ p : Nat.Partition n, f p * ∑ a : Alloc p d,
          weight p a * g (shape p a) * (2 ^ (shape p a).parts.card * z (n + d) (shape p a).parts) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          refine congrArg (f p * ·) ?_
          refine Finset.sum_congr rfl fun a _ => ?_
          simp

private lemma part_pos {n : ℕ} (p : Nat.Partition n) (i : Idx p) : 0 < part p i :=
  p.parts_pos (Multiset.mem_toList.mp (List.get_mem ..))

private lemma sum_part {n : ℕ} (p : Nat.Partition n) : ∑ i : Idx p, part p i = n := by
  rw [← List.sum_ofFn]
  change (List.ofFn p.parts.toList.get).sum = n
  rw [List.ofFn_get, ← Multiset.sum_coe, Multiset.coe_toList, p.parts_sum]

private lemma sum_alloc_weight {n d : ℕ} (hn : 0 < n) (p : Nat.Partition n) :
    ∑ a : Alloc p d, weight p a = ((n + d - 1).choose (n - 1) : ℚ) := by
  have hpow : mobius ^ n = ∏ i : Idx p, mobius ^ (part p i) := by
    rw [Finset.prod_pow_eq_pow_sum, sum_part]
  have hcoeff := congrArg (coeff (n + d)) hpow
  rw [part2_coeff_mobius_pow n (n + d) hn, if_pos (Nat.le_add_right n d), coeff_prod] at hcoeff
  let S := (univ : Finset (Idx p)).finsuppAntidiag (n + d)
  let Sf := S.filter fun l => ∀ i : Idx p, part p i ≤ l i
  have hfilter : ∑ l ∈ S, ∏ i : Idx p, coeff (l i) (mobius ^ (part p i)) =
      ∑ l ∈ Sf, ∏ i : Idx p, coeff (l i) (mobius ^ (part p i)) := by
    symm
    refine Finset.sum_filter_of_ne fun l _ hne => ?_
    intro i
    by_contra hlt
    apply hne
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [part2_coeff_mobius_pow (part p i) (l i) (part_pos p i), if_neg hlt]
  rw [hcoeff, hfilter]
  let wfun : (Idx p →₀ ℕ) → ℚ := fun a =>
    ∏ i : Idx p, ((part p i - 1 + a i).choose (part p i - 1) : ℚ)
  change ∑ a : Alloc p d, wfun a.1 = ∑ l ∈ Sf, ∏ i : Idx p, coeff (l i) (mobius ^ (part p i))
  have hsymm : ∀ (φ : Idx p → ℕ) (i : Idx p), (Finsupp.equivFunOnFinite.symm φ) i = φ i :=
    fun φ i => congrFun (Finsupp.equivFunOnFinite.apply_symm_apply φ) i
  rw [Finset.sum_coe_sort (allocations p d)]
  refine Finset.sum_bij
    (fun a _ => Finsupp.equivFunOnFinite.symm fun i => part p i + a i) ?_ ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_finsuppAntidiag.mpr ⟨?_, fun i _ => Finset.mem_univ i⟩, fun i => ?_⟩
    · simp only [hsymm, Finset.sum_add_distrib, sum_part,
        (Finset.mem_finsuppAntidiag.mp ha).1]
    · simp only [hsymm]
      omega
  · intro a₁ _ a₂ _ heq
    ext i
    have h := congrArg (fun f : Idx p →₀ ℕ => f i) heq
    simp only [hsymm] at h
    omega
  · intro l hl
    rw [Finset.mem_filter, Finset.mem_finsuppAntidiag] at hl
    refine ⟨Finsupp.equivFunOnFinite.symm fun i => l i - part p i, ?_, ?_⟩
    · refine Finset.mem_finsuppAntidiag.mpr ⟨?_, fun i _ => Finset.mem_univ i⟩
      have hsum : ∑ i : Idx p, (l i - part p i + part p i) = ∑ i : Idx p, l i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have := hl.2 i
        omega
      rw [Finset.sum_add_distrib, sum_part, hl.1.1] at hsum
      simp only [hsymm]
      omega
    · ext i
      have := hl.2 i
      simp only [hsymm]
      omega
  · intro a _
    dsimp only [wfun]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [hsymm]
    rw [part2_coeff_mobius_pow (part p i) (part p i + a i) (part_pos p i), if_pos (by omega)]
    have hp_pos := part_pos p i
    rw [show part p i - 1 + a i = part p i + a i - 1 by omega]

private lemma multiset_sum_eq_sum_count {A : Finset ℕ} {s : Multiset ℕ} (hs : ∀ x ∈ s, x ∈ A) :
    s.sum = ∑ r ∈ A, r * s.count r := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      have ha : a ∈ A := hs a (Multiset.mem_cons_self a s)
      have ihs := ih fun x hx => hs x (Multiset.mem_cons_of_mem hx)
      rw [Multiset.sum_cons, ihs]
      have hite : ∑ r ∈ A, r * (Multiset.count r (a ::ₘ s)) =
          ∑ r ∈ A, (r * s.count r + if r = a then a else 0) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Multiset.count_cons]
        split_ifs with h
        · subst h; ring
        · ring
      rw [hite, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos ha, add_comm]

private lemma z_eq_of_subset_le {M N : ℕ} (hMN : M ≤ N) {s : Multiset ℕ} (hs : ∀ x ∈ s, x ≤ M) :
    z N s = z M s := by
  dsimp only [z]
  symm
  refine Finset.prod_subset (Finset.Icc_subset_Icc_right hMN) fun r hr hnr => ?_
  rw [Finset.mem_Icc] at hr hnr
  have hrM : M < r := by omega
  have hcnt : s.count r = 0 := Multiset.count_eq_zero.mpr fun hmem => absurd (hs r hmem) (not_le.mpr hrM)
  simp [hcnt, factor]

private lemma z_erase_eq {n r : ℕ} (p : Nat.Partition n) (hr : r ∈ p.parts) :
    (r : ℚ) * (p.parts.count r : ℚ) * z (n - r) (p.parts.erase r) = z n p.parts := by
  have hr_pos : 0 < r := p.parts_pos hr
  have hr_le : r ≤ n := p.parts_sum ▸ Multiset.le_sum_of_mem hr
  have hr_icc : r ∈ Icc 1 n := Finset.mem_Icc.mpr ⟨hr_pos, hr_le⟩
  have hsum_er : (p.parts.erase r).sum = n - r := by
    have h := congrArg Multiset.sum (Multiset.cons_erase hr)
    rw [Multiset.sum_cons, p.parts_sum] at h
    omega
  have hz_er : z (n - r) (p.parts.erase r) = z n (p.parts.erase r) :=
    (z_eq_of_subset_le (Nat.sub_le n r) fun x hx =>
      hsum_er ▸ Multiset.le_sum_of_mem hx).symm
  rw [hz_er, z, z, ← Finset.mul_prod_erase (Icc 1 n) _ hr_icc,
    ← Finset.mul_prod_erase (Icc 1 n) _ hr_icc]
  have hprod_rest : ∏ x ∈ (Icc 1 n).erase r, factor x ((p.parts.erase r).count x) =
      ∏ x ∈ (Icc 1 n).erase r, factor x (p.parts.count x) := by
    refine Finset.prod_congr rfl fun x hx => ?_
    rw [Multiset.count_erase_of_ne (Finset.ne_of_mem_erase hx)]
  rw [hprod_rest]
  have hcnt : p.parts.count r = (p.parts.erase r).count r + 1 := by
    rw [Multiset.count_erase_self]
    have hc : 0 < p.parts.count r := Multiset.count_pos.mpr hr
    omega
  rw [hcnt, factor, factor, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  ring

private lemma partition_ext {n : ℕ} {p q : Nat.Partition n} (h : p.parts = q.parts) : p = q := by
  cases p
  cases q
  subst h
  rfl

private def partitionEraseEquiv {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    {p : Nat.Partition n // r ∈ p.parts} ≃ Nat.Partition (n - r) where
  toFun p :=
    { parts := p.1.parts.erase r
      parts_pos := fun hx => p.1.parts_pos (Multiset.mem_of_mem_erase hx)
      parts_sum := by
        have h := congrArg Multiset.sum (Multiset.cons_erase p.2)
        rw [Multiset.sum_cons, p.1.parts_sum] at h
        omega }
  invFun q :=
    ⟨{ parts := r ::ₘ q.parts
       parts_pos := fun hx => by
         rcases Multiset.mem_cons.mp hx with rfl | hq
         · exact hr1
         · exact q.parts_pos hq
       parts_sum := by
         rw [Multiset.sum_cons, q.parts_sum]
         omega }, Multiset.mem_cons_self r q.parts⟩
  left_inv p := by
    apply Subtype.ext
    apply partition_ext
    exact Multiset.cons_erase p.2
  right_inv q := by
    apply partition_ext
    exact Multiset.erase_cons_head r q.parts

private noncomputable def partWeightSum (t : ℚ) (n : ℕ) : ℚ :=
  ∑ p : Nat.Partition n, t ^ p.parts.card / z n p.parts

private def emptyPart : Nat.Partition 0 where
  parts := 0
  parts_pos h := absurd h (Multiset.notMem_zero _)
  parts_sum := rfl

private lemma partWeightSum_zero (t : ℚ) : partWeightSum t 0 = 1 := by
  dsimp [partWeightSum]
  have hunique : ∀ p : Nat.Partition 0, p = emptyPart := by
    intro p
    apply partition_ext
    change p.parts = 0
    by_contra hne
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
    have h1 : 0 < a := p.parts_pos ha
    have h2 : a ≤ p.parts.sum := Multiset.le_sum_of_mem ha
    rw [p.parts_sum] at h2
    omega
  have huniq : (Finset.univ : Finset (Nat.Partition 0)) = {emptyPart} := by
    ext p
    rw [Finset.mem_singleton]
    exact ⟨fun _ => hunique p, fun _ => Finset.mem_univ p⟩
  rw [huniq, Finset.sum_singleton]
  simp [emptyPart, z]

private lemma mul_partWeightSum_rec (t : ℚ) (n : ℕ) :
    (n : ℚ) * partWeightSum t n = t * ∑ k ∈ range n, partWeightSum t k := by
  dsimp only [partWeightSum]
  rw [Finset.mul_sum]
  have hstep1 : ∑ p : Nat.Partition n, (n : ℚ) * (t ^ p.parts.card / z n p.parts) =
      ∑ p : Nat.Partition n, ∑ r ∈ Icc 1 n,
        (r : ℚ) * (p.parts.count r : ℚ) * (t ^ p.parts.card / z n p.parts) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    have hn_sum : n = ∑ r ∈ Icc 1 n, r * p.parts.count r := by
      trans p.parts.sum
      · exact p.parts_sum.symm
      · exact multiset_sum_eq_sum_count fun r hr =>
          Finset.mem_Icc.mpr ⟨p.parts_pos hr, p.parts_sum ▸ Multiset.le_sum_of_mem hr⟩
    have hn_q : (n : ℚ) = ∑ r ∈ Icc 1 n, (r : ℚ) * (p.parts.count r : ℚ) := by
      exact_mod_cast hn_sum
    rw [hn_q, Finset.sum_mul]
  rw [hstep1, Finset.sum_comm]
  have hstep2 : ∑ r ∈ Icc 1 n, ∑ p : Nat.Partition n,
        (r : ℚ) * (p.parts.count r : ℚ) * (t ^ p.parts.card / z n p.parts) =
      ∑ r ∈ Icc 1 n, t * ∑ q : Nat.Partition (n - r), t ^ q.parts.card / z (n - r) q.parts := by
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_Icc] at hr
    have hsplit : ∑ p : Nat.Partition n,
          (r : ℚ) * (p.parts.count r : ℚ) * (t ^ p.parts.card / z n p.parts) =
        ∑ p : {p : Nat.Partition n // r ∈ p.parts},
          (r : ℚ) * (p.1.parts.count r : ℚ) * (t ^ p.1.parts.card / z n p.1.parts) := by
      have hflt : ∑ p ∈ univ.filter (fun p : Nat.Partition n => r ∈ p.parts),
            (r : ℚ) * (p.parts.count r : ℚ) * (t ^ p.parts.card / z n p.parts) =
          ∑ p : Nat.Partition n,
            (r : ℚ) * (p.parts.count r : ℚ) * (t ^ p.parts.card / z n p.parts) := by
        refine Finset.sum_filter_of_ne fun p _ hne => ?_
        by_contra hnr
        apply hne
        rw [Multiset.count_eq_zero.mpr hnr]
        simp
      rw [← hflt]
      exact (Finset.sum_subtype (univ.filter fun p : Nat.Partition n => r ∈ p.parts)
        (p := fun p : Nat.Partition n => r ∈ p.parts)
        (fun _ => by simp) fun p =>
          (r : ℚ) * (p.parts.count r : ℚ) * (t ^ p.parts.card / z n p.parts))
    rw [hsplit, Finset.mul_sum]
    refine Fintype.sum_equiv (partitionEraseEquiv hr.1 hr.2) _ _ fun ⟨p, hp⟩ => ?_
    have hz : (r : ℚ) * (p.parts.count r : ℚ) * z (n - r) (p.parts.erase r) = z n p.parts :=
      z_erase_eq p hp
    have hcard : p.parts.card = (p.parts.erase r).card + 1 :=
      (Multiset.card_erase_add_one hp).symm
    have hq_parts : (partitionEraseEquiv hr.1 hr.2 ⟨p, hp⟩).parts = p.parts.erase r := rfl
    rw [hq_parts, hcard, pow_succ']
    have hz1 : z n p.parts ≠ 0 := z_ne_zero n p.parts
    have hz2 : z (n - r) (p.parts.erase r) ≠ 0 := z_ne_zero (n - r) (p.parts.erase r)
    have hr_ne : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hc_ne : (p.parts.count r : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Multiset.count_pos.mpr hp))
    rw [← hz]
    field_simp
  rw [hstep2, ← Finset.mul_sum]
  congr 1
  refine Finset.sum_bij (fun r hr => n - r) ?_ ?_ ?_ ?_
  · intro r hr
    rw [Finset.mem_Icc] at hr
    rw [Finset.mem_range]
    omega
  · intro r₁ hr₁ r₂ hr₂ heq
    rw [Finset.mem_Icc] at hr₁ hr₂
    omega
  · intro k hk
    rw [Finset.mem_range] at hk
    refine ⟨n - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro r _
    rfl

private lemma partWeightSum_eq (t : ℚ) (n : ℕ) :
    partWeightSum t n = (∏ j ∈ range n, (t + j)) / (n.factorial : ℚ) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      rcases n with _ | n
      · simp [partWeightSum_zero]
      · have hrec := mul_partWeightSum_rec t (n + 1)
        have hsum : ∑ k ∈ range (n + 1), partWeightSum t k =
            ∑ k ∈ range (n + 1), (∏ j ∈ range k, (t + j)) / (k.factorial : ℚ) :=
          Finset.sum_congr rfl fun k hk => ih k (Finset.mem_range.mp hk)
        rw [hsum] at hrec
        have hclosed : ∀ m : ℕ, t * ∑ k ∈ range (m + 1), (∏ j ∈ range k, (t + j)) / (k.factorial : ℚ) =
            (∏ j ∈ range (m + 1), (t + j)) / (m.factorial : ℚ) := by
          intro m
          induction m with
          | zero => simp
          | succ m ihm =>
              rw [Finset.sum_range_succ, mul_add, ihm,
                Finset.prod_range_succ (fun j => t + (j : ℚ)) (m + 1)]
              set P := ∏ j ∈ range (m + 1), (t + (j : ℚ))
              have hm : (m.factorial : ℚ) ≠ 0 := by positivity
              have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
              rw [Nat.factorial_succ, Nat.cast_mul]
              field_simp
              push_cast
              ring
        rw [hclosed n] at hrec
        have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        have hfac : ((n + 1).factorial : ℚ) ≠ 0 := by positivity
        apply eq_div_of_mul_eq hfac
        have heq1 := hrec
        rw [Nat.factorial_succ, Nat.cast_mul]
        calc
          partWeightSum t (n + 1) * ((↑(n + 1) : ℚ) * (n.factorial : ℚ))
              = (((n + 1 : ℕ) : ℚ) * partWeightSum t (n + 1)) * (n.factorial : ℚ) := by ring
          _ = ((∏ j ∈ range (n + 1), (t + j)) / (n.factorial : ℚ)) * (n.factorial : ℚ) := by rw [heq1]
          _ = ∏ j ∈ range (n + 1), (t + j) := div_mul_cancel₀ _ (by positivity)

private lemma prod_half_add (n : ℕ) :
    ∏ j ∈ range n, ((1 / 2 : ℚ) + j) = (Nat.doubleFactorial (2 * n - 1) : ℚ) / (2 : ℚ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.prod_range_succ, ih]
      rcases n with _ | n
      · norm_num
      · have hidx : 2 * (n + 2) - 1 = (2 * (n + 1) - 1) + 2 := by omega
        have hdf : Nat.doubleFactorial ((2 * (n + 1) - 1) + 2) =
            (2 * (n + 1) + 1) * Nat.doubleFactorial (2 * (n + 1) - 1) := by
          change ((2 * (n + 1) - 1) + 2) * Nat.doubleFactorial (2 * (n + 1) - 1) = _
          congr 1
        rw [hidx, hdf, Nat.cast_mul, pow_succ']
        push_cast
        field_simp
        ring

private lemma prod_two_add (n : ℕ) :
    ∏ j ∈ range n, ((2 : ℚ) + j) = ((n + 1).factorial : ℚ) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.prod_range_succ, ih, Nat.factorial_succ (n + 1), Nat.cast_mul]
      push_cast
      ring

private lemma hall_row_self (m : ℕ) :
    hall (row m) (row m) =
      (rowScale m : ℚ) * (Nat.doubleFactorial (2 * m - 1) : ℚ) := by
  have h1 : hall (row m) (row m) = (rowScale m) ^ 2 * partWeightSum (1 / 2 : ℚ) m := by
    dsimp only [hall, row, partWeightSum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hz : z m p.parts ≠ 0 := z_ne_zero m p.parts
    have hp2 : (2 : ℚ) ^ p.parts.card ≠ 0 := by positivity
    rw [one_div, inv_pow]
    field_simp
  rw [h1, partWeightSum_eq, prod_half_add]
  dsimp only [rowScale]
  have hfac : (m.factorial : ℚ) ≠ 0 := by positivity
  have h2m : (2 : ℚ) ^ m ≠ 0 := by positivity
  field_simp

private lemma hall_col_self (m : ℕ) :
    hall (col m) (col m) = (m.factorial : ℚ) * ((m + 1).factorial : ℚ) := by
  have h1 : hall (col m) (col m) = (m.factorial : ℚ) ^ 2 * partWeightSum (2 : ℚ) m := by
    dsimp only [hall, col, partWeightSum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hz : z m p.parts ≠ 0 := z_ne_zero m p.parts
    have hsign : (-1 : ℚ) ^ (m + p.parts.card) * (-1 : ℚ) ^ (m + p.parts.card) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    calc
      ((-1 : ℚ) ^ (m + p.parts.card) * (m.factorial : ℚ) / z m p.parts) *
          ((-1 : ℚ) ^ (m + p.parts.card) * (m.factorial : ℚ) / z m p.parts) *
          ((2 : ℚ) ^ p.parts.card * z m p.parts)
          = (m.factorial : ℚ) ^ 2 *
              ((-1 : ℚ) ^ (m + p.parts.card) * (-1 : ℚ) ^ (m + p.parts.card)) *
              ((2 : ℚ) ^ p.parts.card * z m p.parts / (z m p.parts * z m p.parts)) := by ring
      _ = (m.factorial : ℚ) ^ 2 * ((2 : ℚ) ^ p.parts.card / z m p.parts) := by
            rw [hsign, mul_one]
            field_simp
  rw [h1, partWeightSum_eq, prod_two_add]
  have hfac : (m.factorial : ℚ) ≠ 0 := by positivity
  field_simp

private lemma shape_parts_card {n d : ℕ} (p : Nat.Partition n) (a : Alloc p d) :
    (shape p a).parts.card = p.parts.card := by
  dsimp only [shape]
  simp [Idx]

private lemma part4_row_proj :
    ∀ n d : ℕ, 0 < n →
      projection (transform d (row n)) (row (n + d)) =
        ((n + d - 1).choose (n - 1) : ℚ) * Nat.doubleFactorial (2 * n - 1) /
          Nat.doubleFactorial (2 * (n + d) - 1) := by
  intro n d hn
  rw [part3_proj_transform n d (row n) (row (n + d)), hall_row_self]
  have hnum : ∑ p : Nat.Partition n, row n p * ∑ a : Alloc p d,
        weight p a * row (n + d) (shape p a) * density (shape p a) =
      rowScale (n + d) * ((n + d - 1).choose (n - 1) : ℚ) *
        Nat.doubleFactorial (2 * n - 1) := by
    have hinner : ∀ p : Nat.Partition n,
        ∑ a : Alloc p d, weight p a * row (n + d) (shape p a) * density (shape p a) =
          rowScale (n + d) * ((n + d - 1).choose (n - 1) : ℚ) := by
      intro p
      have hterm : ∀ a : Alloc p d,
          weight p a * row (n + d) (shape p a) * density (shape p a) =
            rowScale (n + d) * weight p a := by
        intro a
        dsimp only [row, density]
        have hz : z (n + d) (shape p a).parts ≠ 0 := z_ne_zero (n + d) (shape p a).parts
        have h2s : (2 : ℚ) ^ (shape p a).parts.card ≠ 0 := by positivity
        field_simp
      calc
        ∑ a : Alloc p d, weight p a * row (n + d) (shape p a) * density (shape p a)
            = ∑ a : Alloc p d, rowScale (n + d) * weight p a := Finset.sum_congr rfl fun a _ => hterm a
        _ = rowScale (n + d) * ∑ a : Alloc p d, weight p a := (Finset.mul_sum ..).symm
        _ = rowScale (n + d) * ((n + d - 1).choose (n - 1) : ℚ) := by rw [sum_alloc_weight hn p]
    simp_rw [hinner]
    have hpsum : ∑ p : Nat.Partition n, row n p =
        (Nat.doubleFactorial (2 * n - 1) : ℚ) := by
      have h1 : ∑ p : Nat.Partition n, row n p =
          rowScale n * partWeightSum (1 / 2 : ℚ) n := by
        dsimp only [row, partWeightSum]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [one_div, inv_pow]
        have hz : z n p.parts ≠ 0 := z_ne_zero n p.parts
        have h2p : (2 : ℚ) ^ p.parts.card ≠ 0 := by positivity
        field_simp
      rw [h1, partWeightSum_eq, prod_half_add]
      dsimp only [rowScale]
      have hfac : (n.factorial : ℚ) ≠ 0 := by positivity
      have h2n : (2 : ℚ) ^ n ≠ 0 := by positivity
      field_simp
    calc
      ∑ p : Nat.Partition n, row n p * (rowScale (n + d) * ((n + d - 1).choose (n - 1) : ℚ))
          = (∑ p : Nat.Partition n, row n p) *
              (rowScale (n + d) * ((n + d - 1).choose (n - 1) : ℚ)) := (Finset.sum_mul ..).symm
      _ = rowScale (n + d) * ((n + d - 1).choose (n - 1) : ℚ) *
            Nat.doubleFactorial (2 * n - 1) := by rw [hpsum]; ring
  rw [hnum]
  have hrs : rowScale (n + d) ≠ 0 := by dsimp [rowScale]; positivity
  have hdf : (Nat.doubleFactorial (2 * (n + d) - 1) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (doubleFactorial_ne_zero _)
  field_simp

private lemma part5_col_proj :
    ∀ n d : ℕ, 0 < n →
      projection (transform d (col n)) (col (n + d)) =
        (-1 : ℚ) ^ (n + (n + d)) * ((n + d - 1).choose (n - 1) : ℚ) * (n + 1).factorial /
          (n + d + 1).factorial := by
  intro n d hn
  rw [part3_proj_transform n d (col n) (col (n + d)), hall_col_self]
  have hnum : ∑ p : Nat.Partition n, col n p * ∑ a : Alloc p d,
        weight p a * col (n + d) (shape p a) * density (shape p a) =
      (-1 : ℚ) ^ (n + (n + d)) * ((n + d - 1).choose (n - 1) : ℚ) *
        ((n + 1).factorial : ℚ) * ((n + d).factorial : ℚ) := by
    have hinner : ∀ p : Nat.Partition n,
        ∑ a : Alloc p d, weight p a * col (n + d) (shape p a) * density (shape p a) =
          (-1 : ℚ) ^ ((n + d) + p.parts.card) * ((n + d).factorial : ℚ) *
            (2 : ℚ) ^ p.parts.card * ((n + d - 1).choose (n - 1) : ℚ) := by
      intro p
      have hterm : ∀ a : Alloc p d,
          weight p a * col (n + d) (shape p a) * density (shape p a) =
            ((-1 : ℚ) ^ ((n + d) + p.parts.card) * ((n + d).factorial : ℚ) *
              (2 : ℚ) ^ p.parts.card) * weight p a := by
        intro a
        dsimp only [col, density]
        rw [shape_parts_card]
        have hz : z (n + d) (shape p a).parts ≠ 0 := z_ne_zero (n + d) (shape p a).parts
        field_simp
      calc
        ∑ a : Alloc p d, weight p a * col (n + d) (shape p a) * density (shape p a)
            = ∑ a : Alloc p d,
                ((-1 : ℚ) ^ ((n + d) + p.parts.card) * ((n + d).factorial : ℚ) *
                  (2 : ℚ) ^ p.parts.card) * weight p a :=
              Finset.sum_congr rfl fun a _ => hterm a
        _ = ((-1 : ℚ) ^ ((n + d) + p.parts.card) * ((n + d).factorial : ℚ) *
              (2 : ℚ) ^ p.parts.card) * ∑ a : Alloc p d, weight p a := (Finset.mul_sum ..).symm
        _ = (-1 : ℚ) ^ ((n + d) + p.parts.card) * ((n + d).factorial : ℚ) *
              (2 : ℚ) ^ p.parts.card * ((n + d - 1).choose (n - 1) : ℚ) := by
            rw [sum_alloc_weight hn p]
    simp_rw [hinner]
    have hpsum : ∑ p : Nat.Partition n, col n p *
          ((-1 : ℚ) ^ ((n + d) + p.parts.card) * (2 : ℚ) ^ p.parts.card) =
        (-1 : ℚ) ^ (n + (n + d)) * ((n + 1).factorial : ℚ) := by
      have h1 : ∀ p : Nat.Partition n,
          col n p * ((-1 : ℚ) ^ ((n + d) + p.parts.card) * (2 : ℚ) ^ p.parts.card) =
            ((-1 : ℚ) ^ (n + (n + d)) * (n.factorial : ℚ)) * ((2 : ℚ) ^ p.parts.card / z n p.parts) := by
        intro p
        dsimp only [col]
        have hsign : (-1 : ℚ) ^ (n + p.parts.card) * (-1 : ℚ) ^ ((n + d) + p.parts.card) =
            (-1 : ℚ) ^ (n + (n + d)) := by
          rw [← pow_add, show (n + p.parts.card) + ((n + d) + p.parts.card) =
              n + (n + d) + 2 * p.parts.card by omega, pow_add]
          have h2p : (-1 : ℚ) ^ (2 * p.parts.card) = 1 := by
            rw [pow_mul]
            norm_num
          rw [h2p, mul_one]
        calc
          ((-1 : ℚ) ^ (n + p.parts.card) * (n.factorial : ℚ) / z n p.parts) *
              ((-1 : ℚ) ^ ((n + d) + p.parts.card) * (2 : ℚ) ^ p.parts.card)
              = ((-1 : ℚ) ^ (n + p.parts.card) * (-1 : ℚ) ^ ((n + d) + p.parts.card)) *
                  (n.factorial : ℚ) * ((2 : ℚ) ^ p.parts.card / z n p.parts) := by ring
          _ = ((-1 : ℚ) ^ (n + (n + d)) * (n.factorial : ℚ)) *
                ((2 : ℚ) ^ p.parts.card / z n p.parts) := by rw [hsign]
      calc
        ∑ p : Nat.Partition n, col n p * ((-1 : ℚ) ^ ((n + d) + p.parts.card) * (2 : ℚ) ^ p.parts.card)
            = ∑ p : Nat.Partition n,
                ((-1 : ℚ) ^ (n + (n + d)) * (n.factorial : ℚ)) *
                  ((2 : ℚ) ^ p.parts.card / z n p.parts) := Finset.sum_congr rfl fun p _ => h1 p
        _ = ((-1 : ℚ) ^ (n + (n + d)) * (n.factorial : ℚ)) * partWeightSum (2 : ℚ) n :=
              (Finset.mul_sum ..).symm
        _ = (-1 : ℚ) ^ (n + (n + d)) * ((n + 1).factorial : ℚ) := by
              rw [partWeightSum_eq, prod_two_add]
              have hfac : (n.factorial : ℚ) ≠ 0 := by positivity
              field_simp
    calc
      ∑ p : Nat.Partition n, col n p *
            ((-1 : ℚ) ^ ((n + d) + p.parts.card) * ((n + d).factorial : ℚ) *
              (2 : ℚ) ^ p.parts.card * ((n + d - 1).choose (n - 1) : ℚ))
          = (∑ p : Nat.Partition n,
              col n p * ((-1 : ℚ) ^ ((n + d) + p.parts.card) * (2 : ℚ) ^ p.parts.card)) *
              (((n + d).factorial : ℚ) * ((n + d - 1).choose (n - 1) : ℚ)) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun p _ => ?_
              ring
      _ = (-1 : ℚ) ^ (n + (n + d)) * ((n + d - 1).choose (n - 1) : ℚ) *
            ((n + 1).factorial : ℚ) * ((n + d).factorial : ℚ) := by
              rw [hpsum]; ring
  rw [hnum]
  have hfac1 : ((n + d).factorial : ℚ) ≠ 0 := by positivity
  have hfac2 : ((n + d + 1).factorial : ℚ) ≠ 0 := by positivity
  field_simp

private lemma main_body :
    mobius * (1 - X) = X ∧
    (∀ r j : ℕ, 0 < r → coeff j (mobius ^ r) =
      if r ≤ j then ((j - 1).choose (r - 1) : ℚ) else 0) ∧
    (∀ n d : ℕ, ∀ f : Profile n, ∀ g : Profile (n + d),
      projection (transform d f) g =
        (∑ p : Nat.Partition n, f p * ∑ a : Alloc p d,
          weight p a * g (shape p a) * density (shape p a)) / hall g g) ∧
    (∀ n d : ℕ, 0 < n →
      projection (transform d (row n)) (row (n + d)) =
        ((n + d - 1).choose (n - 1) : ℚ) * Nat.doubleFactorial (2 * n - 1) /
          Nat.doubleFactorial (2 * (n + d) - 1)) ∧
    (∀ n d : ℕ, 0 < n →
      projection (transform d (col n)) (col (n + d)) =
        (-1 : ℚ) ^ (n + (n + d)) * ((n + d - 1).choose (n - 1) : ℚ) * (n + 1).factorial /
          (n + d + 1).factorial) :=
  ⟨part1_mobius_mul, part2_coeff_mobius_pow, part3_proj_transform, part4_row_proj, part5_col_proj⟩

end OMA.P_mo_393308

theorem OMA.solution : type_of% @OMA.S_mo_393308.main :=
  OMA.P_mo_393308.main_body
