import OMAStatements.S_mo_380244
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

open OMA.S_mo_380244

/-!
Complete proof of `OMA.S_mo_380244.main`.
-/

private lemma permSignQ_one {n : ℕ} : permSignQ (1 : Equiv.Perm (Fin n)) = 1 := by
  unfold permSignQ
  simp

private lemma permSignQ_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    permSignQ (σ * τ) = permSignQ σ * permSignQ τ := by
  unfold permSignQ
  rw [map_mul, Units.val_mul, Int.cast_mul]

private lemma permSignQ_sq {n : ℕ} (w : Equiv.Perm (Fin n)) :
    permSignQ w * permSignQ w = 1 := by
  unfold permSignQ
  have h : Equiv.Perm.sign w * Equiv.Perm.sign w = 1 := Int.units_mul_self _
  have h1 : ((Equiv.Perm.sign w : ℤ) : ℚ) * ((Equiv.Perm.sign w : ℤ) : ℚ) =
      (((Equiv.Perm.sign w * Equiv.Perm.sign w : ℤˣ) : ℤ) : ℚ) := by
    rw [Units.val_mul, Int.cast_mul]
  rw [h1, h]
  simp

private lemma permSignQ_swap {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    permSignQ (Equiv.swap a b) = -1 := by
  unfold permSignQ
  rw [Equiv.Perm.sign_swap hab]
  simp

private lemma weylDenom_swap_lt {n : ℕ} {a b : Fin n} (hab : a < b) (z : Fin n → ℚ) :
    weylDenom (z ∘ Equiv.swap a b) = -weylDenom z := by
  set τ : Equiv.Perm (Fin n) := Equiv.swap a b
  have hτ_inv : ∀ x, τ (τ x) = x := Equiv.swap_apply_self a b
  let normPair : Fin n × Fin n → Fin n × Fin n := fun p =>
    if τ p.1 < τ p.2 then (τ p.1, τ p.2) else (τ p.2, τ p.1)
  let sgnPair : Fin n × Fin n → ℚ := fun p =>
    if τ p.1 < τ p.2 then 1 else -1
  have hfactor : ∀ p ∈ posRoots n,
      z (τ p.1) - z (τ p.2) = sgnPair p * (z (normPair p).1 - z (normPair p).2) := by
    intro p _
    dsimp only [sgnPair, normPair]
    split_ifs <;> ring
  have hprod_eq : weylDenom (z ∘ τ) =
      (∏ p ∈ posRoots n, sgnPair p) * ∏ p ∈ posRoots n, (z (normPair p).1 - z (normPair p).2) := by
    unfold weylDenom
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    exact hfactor p hp
  have hbij : ∏ p ∈ posRoots n, (z (normPair p).1 - z (normPair p).2) = weylDenom z := by
    unfold weylDenom
    refine Finset.prod_bij (fun p _ => normPair p) ?_ ?_ ?_ ?_
    · intro p hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      have hne : τ p.1 ≠ τ p.2 := fun h => ne_of_lt hlt (τ.injective h)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only [normPair]
      split_ifs with h1
      · exact h1
      · exact lt_of_le_of_ne (not_lt.mp h1) hne.symm
    · intro p₁ hp₁ p₂ hp₂ heq
      have hlt₁ : p₁.1 < p₁.2 := (Finset.mem_filter.mp hp₁).2
      have hlt₂ : p₂.1 < p₂.2 := (Finset.mem_filter.mp hp₂).2
      dsimp only [normPair] at heq
      split_ifs at heq with h1 h2 h2
      · have e1 : p₁.1 = p₂.1 := τ.injective (congrArg Prod.fst heq)
        have e2 : p₁.2 = p₂.2 := τ.injective (congrArg Prod.snd heq)
        exact Prod.ext e1 e2
      · have e1 : p₁.1 = p₂.2 := τ.injective (congrArg Prod.fst heq)
        have e2 : p₁.2 = p₂.1 := τ.injective (congrArg Prod.snd heq)
        omega
      · have e1 : p₁.2 = p₂.1 := τ.injective (congrArg Prod.fst heq)
        have e2 : p₁.1 = p₂.2 := τ.injective (congrArg Prod.snd heq)
        omega
      · have e1 : p₁.2 = p₂.2 := τ.injective (congrArg Prod.fst heq)
        have e2 : p₁.1 = p₂.1 := τ.injective (congrArg Prod.snd heq)
        exact Prod.ext e2 e1
    · intro q hq
      have hlt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
      have hne : τ q.1 ≠ τ q.2 := fun h => ne_of_lt hlt (τ.injective h)
      by_cases h1 : τ q.1 < τ q.2
      · refine ⟨(τ q.1, τ q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, ?_⟩
        dsimp only [normPair]
        rw [hτ_inv, hτ_inv, if_pos hlt]
      · have h2 : τ q.2 < τ q.1 := lt_of_le_of_ne (not_lt.mp h1) hne.symm
        refine ⟨(τ q.2, τ q.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, ?_⟩
        dsimp only [normPair]
        rw [hτ_inv, hτ_inv, if_neg (not_lt_of_gt hlt)]
    · intro _ _; rfl
  let invSet : Finset (Fin n × Fin n) := (posRoots n).filter (fun p => ¬ (τ p.1 < τ p.2))
  have hsgn_prod : ∏ p ∈ posRoots n, sgnPair p = (-1 : ℚ) ^ invSet.card := by
    have h1 : ∏ p ∈ posRoots n, sgnPair p =
        (∏ p ∈ invSet, (-1 : ℚ)) * ∏ p ∈ (posRoots n).filter (fun p => τ p.1 < τ p.2), (1 : ℚ) := by
      rw [← Finset.prod_filter_mul_prod_filter_not (posRoots n) (fun p => ¬ (τ p.1 < τ p.2)) sgnPair]
      congr 1
      · refine Finset.prod_congr rfl fun p hp => ?_
        have hnot : ¬ (τ p.1 < τ p.2) := (Finset.mem_filter.mp hp).2
        dsimp only [sgnPair]
        rw [if_neg hnot]
      · refine Finset.prod_congr ?_ ?_
        · ext p; simp
        · intro p hp
          have hpos : τ p.1 < τ p.2 := (Finset.mem_filter.mp hp).2
          dsimp only [sgnPair]
          rw [if_pos hpos]
    rw [h1, Finset.prod_const_one, mul_one, Finset.prod_const]
  let mid : Finset (Fin n) := Finset.univ.filter (fun k => a < k ∧ k < b)
  let leftMid : Finset (Fin n × Fin n) := mid.image (fun k => (a, k))
  let rightMid : Finset (Fin n × Fin n) := mid.image (fun k => (k, b))
  have hinv_eq : invSet = insert (a, b) (leftMid ∪ rightMid) := by
    ext ⟨i, j⟩
    simp only [invSet, posRoots, leftMid, rightMid, mid, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨hij, hnot⟩
      by_cases hia : i = a
      · subst i
        by_cases hjb : j = b
        · exact Or.inl ⟨rfl, hjb⟩
        · have hltb : j < b := by
            have hτi : τ a = b := Equiv.swap_apply_left a b
            have hτj : τ j = j := Equiv.swap_apply_of_ne_of_ne (ne_of_gt hij) hjb
            rw [hτi, hτj] at hnot
            exact lt_of_le_of_ne (not_lt.mp hnot) hjb
          exact Or.inr (Or.inl ⟨j, ⟨hij, hltb⟩, rfl, rfl⟩)
      · by_cases hjb : j = b
        · subst j
          have hgta : a < i := by
            have hτj : τ b = a := Equiv.swap_apply_right a b
            have hτi : τ i = i := Equiv.swap_apply_of_ne_of_ne hia (ne_of_lt hij)
            rw [hτi, hτj] at hnot
            exact lt_of_le_of_ne (not_lt.mp hnot) (Ne.symm hia)
          exact Or.inr (Or.inr ⟨i, ⟨hgta, hij⟩, rfl, rfl⟩)
        · exfalso
          by_cases hib : i = b
          · subst i
            have hτi : τ b = a := Equiv.swap_apply_right a b
            have hτj : τ j = j := Equiv.swap_apply_of_ne_of_ne (ne_of_gt (lt_trans hab hij)) hjb
            rw [hτi, hτj] at hnot
            exact hnot (lt_trans hab hij)
          · by_cases hja : j = a
            · subst j
              have hτi : τ i = i := Equiv.swap_apply_of_ne_of_ne hia hib
              have hτj : τ a = b := Equiv.swap_apply_left a b
              rw [hτi, hτj] at hnot
              exact hnot (lt_trans hij hab)
            · have hτi : τ i = i := Equiv.swap_apply_of_ne_of_ne hia hib
              have hτj : τ j = j := Equiv.swap_apply_of_ne_of_ne hja hjb
              rw [hτi, hτj] at hnot
              exact hnot hij
    · rintro (⟨rfl, rfl⟩ | ⟨k, ⟨hak, hkb⟩, rfl, rfl⟩ | ⟨k, ⟨hak, hkb⟩, rfl, rfl⟩)
      · refine ⟨hab, ?_⟩
        rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
        exact not_lt_of_gt hab
      · refine ⟨hak, ?_⟩
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (ne_of_gt hak) (ne_of_lt hkb)]
        exact not_lt_of_gt hkb
      · refine ⟨hkb, ?_⟩
        rw [Equiv.swap_apply_of_ne_of_ne (ne_of_gt hak) (ne_of_lt hkb), Equiv.swap_apply_right]
        exact not_lt_of_gt hak
  have hnot_mem : (a, b) ∉ leftMid ∪ rightMid := by
    simp only [leftMid, rightMid, mid, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, Prod.mk.injEq]
    rintro (⟨k, ⟨_, hkb⟩, hkb_eq⟩ | ⟨k, ⟨hak, _⟩, hka_eq⟩)
    · rw [hkb_eq] at hkb; exact lt_irrefl b hkb
    · rw [hka_eq.1] at hak; exact lt_irrefl a hak
  have hdisj : Disjoint leftMid rightMid := by
    rw [Finset.disjoint_left]
    intro ⟨i, j⟩ h1 h2
    simp only [leftMid, rightMid, mid, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨k₁, ⟨_, _⟩, hia, _⟩
    rcases h2 with ⟨k₂, ⟨ha2, _⟩, hk2i, _⟩
    rw [← hia] at hk2i
    rw [hk2i] at ha2
    exact lt_irrefl a ha2
  have hcard_left : leftMid.card = mid.card :=
    Finset.card_image_of_injective mid (fun _ _ h => congrArg Prod.snd h)
  have hcard_right : rightMid.card = mid.card :=
    Finset.card_image_of_injective mid (fun _ _ h => congrArg Prod.fst h)
  have hinv_card : invSet.card = 2 * mid.card + 1 := by
    rw [hinv_eq, Finset.card_insert_of_notMem hnot_mem, Finset.card_union_of_disjoint hdisj,
      hcard_left, hcard_right]
    omega
  rw [hprod_eq, hbij, hsgn_prod, hinv_card]
  have hpow : (-1 : ℚ) ^ (2 * mid.card + 1) = -1 := by
    rw [pow_succ, pow_mul]
    norm_num
  rw [hpow]
  ring

private lemma weylDenom_swap {n : ℕ} {a b : Fin n} (hab : a ≠ b) (z : Fin n → ℚ) :
    weylDenom (z ∘ Equiv.swap a b) = -weylDenom z := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact weylDenom_swap_lt hlt z
  · rw [Equiv.swap_comm]
    exact weylDenom_swap_lt hgt z

private lemma weylDenom_comp {n : ℕ} (z : Fin n → ℚ) (w : Equiv.Perm (Fin n)) :
    weylDenom (z ∘ w) = permSignQ w * weylDenom z := by
  induction w using Equiv.Perm.swap_induction_on generalizing z with
  | one =>
    rw [permSignQ_one, one_mul]
    rfl
  | swap_mul f a b hab ih =>
    have hcomp : z ∘ (Equiv.swap a b * f : Equiv.Perm (Fin n)) = (z ∘ Equiv.swap a b) ∘ f := rfl
    rw [hcomp, ih (z ∘ Equiv.swap a b), weylDenom_swap hab z, permSignQ_mul, permSignQ_swap hab]
    ring

private lemma weylDenom_ne_zero {n : ℕ} {z : Fin n → ℚ} (hz : Function.Injective z) :
    weylDenom z ≠ 0 := by
  unfold weylDenom
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  exact sub_ne_zero.mpr (fun h => ne_of_lt hlt (hz h))

private lemma weylAlternant_comp {n : ℕ} (lam : Fin n → ℕ) (z : Fin n → ℚ)
    (σ : Equiv.Perm (Fin n)) :
    weylAlternant lam (z ∘ σ) = permSignQ σ * weylAlternant lam z := by
  unfold weylAlternant
  symm
  rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulLeft σ)]
  refine Finset.sum_congr rfl fun w _ => ?_
  change permSignQ σ * (permSignQ (σ * w) * ∏ i : Fin n, z (σ (w i)) ^ (lam i + rhoWeight n i)) =
      permSignQ w * ∏ i : Fin n, z (σ (w i)) ^ (lam i + rhoWeight n i)
  rw [permSignQ_mul]
  have hsq := permSignQ_sq σ
  calc permSignQ σ * (permSignQ σ * permSignQ w *
          ∏ i : Fin n, z (σ (w i)) ^ (lam i + rhoWeight n i))
      = (permSignQ σ * permSignQ σ) * (permSignQ w *
          ∏ i : Fin n, z (σ (w i)) ^ (lam i + rhoWeight n i)) := by ring
    _ = 1 * (permSignQ w *
          ∏ i : Fin n, z (σ (w i)) ^ (lam i + rhoWeight n i)) := by rw [hsq]
    _ = permSignQ w * ∏ i : Fin n, z (σ (w i)) ^ (lam i + rhoWeight n i) := one_mul _

private lemma schurVal_comp {n : ℕ} (lam : Fin n → ℕ) {z : Fin n → ℚ}
    (hz : Function.Injective z) (σ : Equiv.Perm (Fin n)) :
    schurVal lam (z ∘ σ) = schurVal lam z := by
  unfold schurVal
  rw [weylAlternant_comp, weylDenom_comp]
  have hne : permSignQ σ ≠ 0 := by
    intro h0
    have hsq := permSignQ_sq σ
    rw [h0, zero_mul] at hsq
    exact zero_ne_one hsq
  have hd : weylDenom z ≠ 0 := weylDenom_ne_zero hz
  field_simp

private lemma macdonaldSum_comp {n : ℕ} (t : ℚ) (lam : Fin n → ℕ) (z : Fin n → ℚ)
    (σ : Equiv.Perm (Fin n)) :
    macdonaldSum t lam (z ∘ σ) = macdonaldSum t lam z := by
  unfold macdonaldSum
  symm
  rw [← Equiv.sum_comp (Equiv.mulLeft σ)]
  rfl

private lemma whittakerCS_zero {n : ℕ} (lam : Fin n → ℕ) (z : Fin n → ℚ) :
    whittakerCS 0 lam z = schurVal lam z := by
  unfold whittakerCS csDeformedDenom
  simp

private lemma card_gt_fin (n : ℕ) (i : Fin n) :
    (Finset.univ.filter (fun j : Fin n => i < j)).card = rhoWeight n i := by
  unfold rhoWeight
  have h1 : (Finset.univ.filter (fun j : Fin n => i < j)).card =
      ((Finset.range n).filter (fun k => i.1 < k)).card := by
    refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.2, (Finset.mem_filter.mp hj).2⟩
    · intro j₁ _ j₂ _ h; exact Fin.ext h
    · intro k hk
      have hkf := Finset.mem_filter.mp hk
      exact ⟨⟨k, Finset.mem_range.mp hkf.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkf.2⟩, rfl⟩
  rw [h1]
  have h2 : ∀ m, i.1 < m → ((Finset.range m).filter (fun k => i.1 < k)).card = m - 1 - i.1 := by
    intro m
    induction m with
    | zero => intro h; omega
    | succ m ih =>
      intro hm
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases hlt : i.1 < m
      · rw [if_pos hlt, Finset.card_insert_of_notMem]
        · rw [ih hlt]; omega
        · intro hmem
          have := Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
          omega
      · rw [if_neg hlt]
        have hzero : (Finset.range m).filter (fun k => i.1 < k) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro k hk
          have := Finset.mem_range.mp hk
          omega
        rw [hzero, Finset.card_empty]
        omega
  exact h2 n i.2

private lemma prod_posRoots_fst {n : ℕ} (u : Fin n → ℚ) :
    ∏ p ∈ posRoots n, u p.1 = ∏ i : Fin n, u i ^ rhoWeight n i := by
  have h1 : ∏ p ∈ posRoots n, u p.1 =
      ∏ i : Fin n, ∏ p ∈ (posRoots n).filter (fun p => p.1 = i), u p.1 := by
    rw [Finset.prod_fiberwise_of_maps_to (g := Prod.fst) (t := Finset.univ)]
    intro _ _; exact Finset.mem_univ _
  rw [h1]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hconst : ∏ p ∈ (posRoots n).filter (fun p => p.1 = i), u p.1 =
      ∏ _p ∈ (posRoots n).filter (fun p => p.1 = i), u i :=
    Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
  rw [hconst, Finset.prod_const]
  congr 1
  rw [← card_gt_fin n i]
  refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
  · intro p hp
    have hpf := Finset.mem_filter.mp hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hpf.1).2
    rw [hpf.2] at hlt
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    have e1 : p₁.1 = p₂.1 := by
      rw [(Finset.mem_filter.mp hp₁).2, (Finset.mem_filter.mp hp₂).2]
    exact Prod.ext e1 heq
  · intro j hj
    have hlt : i < j := (Finset.mem_filter.mp hj).2
    refine ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩, rfl⟩

private lemma macdonaldSum_zero {n : ℕ} (lam : Fin n → ℕ) {z : Fin n → ℚ}
    (hz : Function.Injective z) (hz0 : ∀ i, z i ≠ 0) :
    macdonaldSum 0 lam z = schurVal lam z := by
  unfold macdonaldSum schurVal weylAlternant
  rw [div_eq_mul_inv, Finset.sum_mul]
  simp_rw [← div_eq_mul_inv]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hterm : ∏ p ∈ posRoots n, (1 - 0 * (z (w p.2) / z (w p.1))) / (1 - z (w p.2) / z (w p.1)) =
      (∏ i : Fin n, z (w i) ^ rhoWeight n i) / (permSignQ w * weylDenom z) := by
    have hrewrite : ∀ p ∈ posRoots n,
        (1 - 0 * (z (w p.2) / z (w p.1))) / (1 - z (w p.2) / z (w p.1)) =
          z (w p.1) / (z (w p.1) - z (w p.2)) := by
      intro p hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      have hne : z (w p.1) - z (w p.2) ≠ 0 :=
        sub_ne_zero.mpr (fun h => ne_of_lt hlt (w.injective (hz h)))
      have hz1 : z (w p.1) ≠ 0 := hz0 (w p.1)
      field_simp
      ring
    rw [Finset.prod_congr rfl hrewrite, Finset.prod_div_distrib, prod_posRoots_fst (fun i => z (w i))]
    have hden : ∏ p ∈ posRoots n, (z (w p.1) - z (w p.2)) = permSignQ w * weylDenom z :=
      weylDenom_comp z w
    rw [hden]
  rw [hterm]
  have hpow : (∏ i : Fin n, z (w i) ^ lam i) * (∏ i : Fin n, z (w i) ^ rhoWeight n i) =
      ∏ i : Fin n, z (w i) ^ (lam i + rhoWeight n i) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => (pow_add _ _ _).symm
  have hsgn_sq : permSignQ w * permSignQ w = 1 := permSignQ_sq w
  have hsgn_ne : permSignQ w ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hsgn_sq; exact zero_ne_one hsgn_sq
  have hd_ne : weylDenom z ≠ 0 := weylDenom_ne_zero hz
  rw [← mul_div_assoc, hpow, div_eq_div_iff (mul_ne_zero hsgn_ne hd_ne) hd_ne]
  calc (∏ i : Fin n, z (w i) ^ (lam i + rhoWeight n i)) * weylDenom z
      = (permSignQ w * permSignQ w) * (∏ i : Fin n, z (w i) ^ (lam i + rhoWeight n i)) *
          weylDenom z := by rw [hsgn_sq, one_mul]
    _ = permSignQ w * (∏ i : Fin n, z (w i) ^ (lam i + rhoWeight n i)) *
          (permSignQ w * weylDenom z) := by ring

private lemma one_le_prod_rat {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℚ)
    (hf : ∀ x ∈ s, 1 ≤ f x) : 1 ≤ ∏ x ∈ s, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih =>
    rw [Finset.prod_insert hxs]
    have hx : 1 ≤ f x := hf x (Finset.mem_insert_self x s)
    have hs : 1 ≤ ∏ y ∈ s, f y := ih (fun y hy => hf y (Finset.mem_insert_of_mem hy))
    nlinarith

private lemma abs_prod_one_sub_sub_one_le {α : Type*} [DecidableEq α] (s : Finset α)
    (a : α → ℚ) {t : ℚ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |(∏ x ∈ s, (1 - t * a x)) - 1| ≤ t * ((∏ x ∈ s, (1 + |a x|)) - 1) := by
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert x s hxs ih =>
    rw [Finset.prod_insert hxs, Finset.prod_insert hxs]
    set P := ∏ y ∈ s, (1 - t * a y)
    set Q := ∏ y ∈ s, (1 + |a y|)
    have hQ1 : 1 ≤ Q := one_le_prod_rat s (fun y => 1 + |a y|) (fun y _ => by linarith [abs_nonneg (a y)])
    have hdecomp : (1 - t * a x) * P - 1 = (1 - t * a x) * (P - 1) - t * a x := by ring
    have h1 : |(1 - t * a x) * P - 1| ≤ |1 - t * a x| * |P - 1| + |t * a x| := by
      rw [hdecomp]
      calc |(1 - t * a x) * (P - 1) - t * a x|
          ≤ |(1 - t * a x) * (P - 1)| + |t * a x| := abs_sub _ _
        _ = |1 - t * a x| * |P - 1| + |t * a x| := by rw [abs_mul]
    have h2 : |1 - t * a x| ≤ 1 + |a x| := by
      calc |1 - t * a x| ≤ |1| + |t * a x| := abs_sub _ _
        _ = 1 + t * |a x| := by rw [abs_one, abs_mul, abs_of_nonneg ht0]
        _ ≤ 1 + 1 * |a x| := by nlinarith [abs_nonneg (a x)]
        _ = 1 + |a x| := by ring
    have h3 : |t * a x| = t * |a x| := by rw [abs_mul, abs_of_nonneg ht0]
    have h4 : |1 - t * a x| * |P - 1| ≤ (1 + |a x|) * (t * (Q - 1)) := by
      have hnonneg : 0 ≤ 1 + |a x| := by linarith [abs_nonneg (a x)]
      calc |1 - t * a x| * |P - 1|
          ≤ (1 + |a x|) * |P - 1| := mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
        _ ≤ (1 + |a x|) * (t * (Q - 1)) := mul_le_mul_of_nonneg_left ih hnonneg
    calc |(1 - t * a x) * P - 1|
        ≤ |1 - t * a x| * |P - 1| + |t * a x| := h1
      _ ≤ (1 + |a x|) * (t * (Q - 1)) + t * |a x| := by linarith
      _ = t * ((1 + |a x|) * Q - 1) := by ring

private lemma whittakerCS_tendsto_q {n : ℕ} (lam : Fin n → ℕ) (z : Fin n → ℚ)
    {ε : ℚ} (hε : 0 < ε) :
    ∃ Q₀ : ℕ, 0 < Q₀ ∧
      ∀ q : ℕ, Q₀ ≤ q → |whittakerCS (1 / (q : ℚ)) lam z - schurVal lam z| < ε := by
  set M : ℚ := ((∏ p ∈ posRoots n, (1 + |z p.1 / z p.2|)) - 1) * |schurVal lam z|
  have hQ1 : 1 ≤ ∏ p ∈ posRoots n, (1 + |z p.1 / z p.2|) :=
    one_le_prod_rat (posRoots n) (fun p => 1 + |z p.1 / z p.2|)
      (fun p _ => by linarith [abs_nonneg (z p.1 / z p.2)])
  have hM0 : 0 ≤ M := mul_nonneg (by linarith) (abs_nonneg _)
  set B : ℚ := (M + 1) / ε
  have hB0 : 0 < B := div_pos (by linarith) hε
  refine ⟨B.num.toNat + 2, by omega, ?_⟩
  intro q hq
  have hq_pos : (0 : ℚ) < (q : ℚ) := by
    have : 0 < q := by omega
    exact Nat.cast_pos.mpr this
  have hq_ge1 : (1 : ℚ) ≤ (q : ℚ) := by
    have : 1 ≤ q := by omega
    exact_mod_cast this
  have ht0 : (0 : ℚ) ≤ 1 / (q : ℚ) := div_nonneg zero_le_one (le_of_lt hq_pos)
  have ht1 : 1 / (q : ℚ) ≤ 1 := (div_le_one hq_pos).mpr hq_ge1
  have hdiff : whittakerCS (1 / (q : ℚ)) lam z - schurVal lam z =
      (csDeformedDenom (1 / (q : ℚ)) z - 1) * schurVal lam z := by
    unfold whittakerCS; ring
  rw [hdiff, abs_mul]
  have hprod_bd := abs_prod_one_sub_sub_one_le (posRoots n) (fun p => z p.1 / z p.2) ht0 ht1
  have hle1 : |csDeformedDenom (1 / (q : ℚ)) z - 1| * |schurVal lam z| ≤
      (1 / (q : ℚ)) * M := by
    calc |csDeformedDenom (1 / (q : ℚ)) z - 1| * |schurVal lam z|
        ≤ (1 / (q : ℚ) * ((∏ p ∈ posRoots n, (1 + |z p.1 / z p.2|)) - 1)) * |schurVal lam z| :=
          mul_le_mul_of_nonneg_right hprod_bd (abs_nonneg _)
      _ = (1 / (q : ℚ)) * M := by ring
  have hB_lt_q : B < (q : ℚ) := by
    have hnum_pos : 0 < B.num := Rat.num_pos.mpr hB0
    have hden_ge1 : (1 : ℚ) ≤ (B.den : ℚ) := by
      have : 1 ≤ B.den := B.den_pos
      exact_mod_cast this
    have hnum_nonneg : (0 : ℚ) ≤ (B.num : ℚ) := by exact_mod_cast le_of_lt hnum_pos
    have hB_le_num : B ≤ (B.num : ℚ) :=
      calc B = (B.num : ℚ) / (B.den : ℚ) := (Rat.num_div_den B).symm
        _ ≤ (B.num : ℚ) := div_le_self hnum_nonneg hden_ge1
    have hnum_lt_q : (B.num : ℚ) < (q : ℚ) := by
      have h1 : (B.num : ℤ) ≤ (B.num.toNat : ℤ) := Int.self_le_toNat B.num
      have h2 : (B.num.toNat : ℚ) + 2 ≤ (q : ℚ) := by exact_mod_cast hq
      have h3 : (B.num : ℚ) ≤ (B.num.toNat : ℚ) := by exact_mod_cast h1
      linarith
    linarith
  have hM1_lt : M + 1 < (q : ℚ) * ε := by
    have := (div_lt_iff₀ hε).mp hB_lt_q
    linarith
  have hlt2 : (1 / (q : ℚ)) * M < ε := by
    rw [one_div, inv_mul_lt_iff₀ hq_pos]
    linarith
  linarith

private lemma comp_adjSwap_self {n : ℕ} (z : Fin n → ℚ) (i : ℕ) (hi : i + 1 < n) :
    (z ∘ adjSwap i hi) ∘ adjSwap i hi = z := by
  funext k
  simp [Function.comp, adjSwap]

private lemma adjSwap_far_comm {n : ℕ} {i j : ℕ} (hi : i + 1 < n) (hj : j + 1 < n)
    (hij : i + 1 < j) :
    adjSwap i hi * adjSwap j hj = adjSwap j hj * adjSwap i hi := by
  ext k
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, adjSwap, Equiv.swap_apply_def]
  have h1 : (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin n) ≠ ⟨j, Nat.lt_of_succ_lt hj⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have h2 : (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin n) ≠ ⟨j + 1, hj⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have h3 : (⟨i + 1, hi⟩ : Fin n) ≠ ⟨j, Nat.lt_of_succ_lt hj⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have h4 : (⟨i + 1, hi⟩ : Fin n) ≠ ⟨j + 1, hj⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  split_ifs <;> simp_all

private lemma adjSwap_braid {n : ℕ} {i : ℕ} (h1 : i + 1 < n) (h2 : i + 2 < n) :
    adjSwap i h1 * adjSwap (i + 1) h2 * adjSwap i h1 =
      adjSwap (i + 1) h2 * adjSwap i h1 * adjSwap (i + 1) h2 := by
  let a : Fin n := ⟨i, Nat.lt_of_succ_lt h1⟩
  let b : Fin n := ⟨i + 1, h1⟩
  let c : Fin n := ⟨i + 2, h2⟩
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; dsimp [a, b] at this; omega
  have hbc : b ≠ c := by intro h; have := congrArg Fin.val h; dsimp [b, c] at this; omega
  have hac : a ≠ c := by intro h; have := congrArg Fin.val h; dsimp [a, c] at this; omega
  have hs1 : adjSwap i h1 = Equiv.swap a b := rfl
  have hs2 : adjSwap (i + 1) h2 = Equiv.swap b c := rfl
  ext k
  rw [hs1, hs2]
  simp only [Equiv.Perm.coe_mul, Function.comp_apply]
  by_cases hka : k = a
  · subst hka
    rw [Equiv.swap_apply_left, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm,
      Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_left, Equiv.swap_apply_left]
  · by_cases hkb : k = b
    · subst hkb
      rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_left,
        Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm,
        Equiv.swap_apply_right]
    · by_cases hkc : k = c
      · subst hkc
        rw [Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm, Equiv.swap_apply_right,
          Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hab hac]
      · simp only [Equiv.swap_apply_of_ne_of_ne hka hkb, Equiv.swap_apply_of_ne_of_ne hkb hkc]

private lemma demazureLusztig_quad {n : ℕ} (t : ℚ) (f : (Fin n → ℚ) → ℚ) {z : Fin n → ℚ}
    (hz : Function.Injective z) (i : ℕ) (hi : i + 1 < n) :
    demazureLusztig t i hi (demazureLusztig t i hi f) z =
      (1 - t) * demazureLusztig t i hi f z + t * f z := by
  dsimp only [demazureLusztig]
  rw [comp_adjSwap_self z i hi]
  set a : Fin n := ⟨i, Nat.lt_of_succ_lt hi⟩
  set b : Fin n := ⟨i + 1, hi⟩
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; dsimp [a, b] at this; omega
  have hne : z a - z b ≠ 0 := sub_ne_zero.mpr (fun h => hab (hz h))
  have hne' : z b - z a ≠ 0 := sub_ne_zero.mpr (fun h => hab (hz h.symm))
  have ha : (z ∘ adjSwap i hi) a = z b := congrArg z (Equiv.swap_apply_left a b)
  have hb : (z ∘ adjSwap i hi) b = z a := congrArg z (Equiv.swap_apply_right a b)
  rw [ha, hb]
  field_simp
  ring

private lemma demazureLusztig_far_comm {n : ℕ} (t : ℚ) (f : (Fin n → ℚ) → ℚ) {z : Fin n → ℚ}
    (hz : Function.Injective z) {i j : ℕ} (hi : i + 1 < n) (hj : j + 1 < n) (hij : i + 1 < j) :
    demazureLusztig t i hi (demazureLusztig t j hj f) z =
      demazureLusztig t j hj (demazureLusztig t i hi f) z := by
  have hcomp_eq : (z ∘ adjSwap i hi) ∘ adjSwap j hj = (z ∘ adjSwap j hj) ∘ adjSwap i hi := by
    have hc := adjSwap_far_comm hi hj hij
    funext k
    change z ((adjSwap i hi * adjSwap j hj) k) = z ((adjSwap j hj * adjSwap i hi) k)
    rw [hc]
  dsimp only [demazureLusztig]
  rw [hcomp_eq]
  set a : Fin n := ⟨i, Nat.lt_of_succ_lt hi⟩
  set b : Fin n := ⟨i + 1, hi⟩
  set c : Fin n := ⟨j, Nat.lt_of_succ_lt hj⟩
  set d : Fin n := ⟨j + 1, hj⟩
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; dsimp [a, b] at this; omega
  have hcd : c ≠ d := by intro h; have := congrArg Fin.val h; dsimp [c, d] at this; omega
  have hac : a ≠ c := by intro h; have := congrArg Fin.val h; dsimp [a, c] at this; omega
  have had : a ≠ d := by intro h; have := congrArg Fin.val h; dsimp [a, d] at this; omega
  have hbc : b ≠ c := by intro h; have := congrArg Fin.val h; dsimp [b, c] at this; omega
  have hbd : b ≠ d := by intro h; have := congrArg Fin.val h; dsimp [b, d] at this; omega
  have hne_ab : z a - z b ≠ 0 := sub_ne_zero.mpr (fun h => hab (hz h))
  have hne_cd : z c - z d ≠ 0 := sub_ne_zero.mpr (fun h => hcd (hz h))
  have hca : (z ∘ adjSwap i hi) c = z c := congrArg z (Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm)
  have hda : (z ∘ adjSwap i hi) d = z d := congrArg z (Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm)
  have hac' : (z ∘ adjSwap j hj) a = z a := congrArg z (Equiv.swap_apply_of_ne_of_ne hac had)
  have hbc' : (z ∘ adjSwap j hj) b = z b := congrArg z (Equiv.swap_apply_of_ne_of_ne hbc hbd)
  rw [hca, hda, hac', hbc']
  field_simp
  ring

private lemma demazureLusztig_braid {n : ℕ} (t : ℚ) (f : (Fin n → ℚ) → ℚ) {z : Fin n → ℚ}
    (hz : Function.Injective z) (i : ℕ) (h1 : i + 1 < n) (h2 : i + 2 < n) :
    demazureLusztig t i h1 (demazureLusztig t (i + 1) h2 (demazureLusztig t i h1 f)) z =
      demazureLusztig t (i + 1) h2 (demazureLusztig t i h1 (demazureLusztig t (i + 1) h2 f)) z := by
  have hs11 : (z ∘ adjSwap i h1) ∘ adjSwap i h1 = z := comp_adjSwap_self z i h1
  have hs22 : (z ∘ adjSwap (i + 1) h2) ∘ adjSwap (i + 1) h2 = z := comp_adjSwap_self z (i + 1) h2
  have hbr : ((z ∘ adjSwap i h1) ∘ adjSwap (i + 1) h2) ∘ adjSwap i h1 =
      ((z ∘ adjSwap (i + 1) h2) ∘ adjSwap i h1) ∘ adjSwap (i + 1) h2 := by
    have h := adjSwap_braid h1 h2
    funext k
    change z ((adjSwap i h1 * adjSwap (i + 1) h2 * adjSwap i h1) k) =
      z ((adjSwap (i + 1) h2 * adjSwap i h1 * adjSwap (i + 1) h2) k)
    rw [h]
  dsimp only [demazureLusztig]
  rw [hs11, hs22, hbr]
  set a : Fin n := ⟨i, Nat.lt_of_succ_lt h1⟩
  set b : Fin n := ⟨i + 1, h1⟩
  set c : Fin n := ⟨i + 2, h2⟩
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; dsimp [a, b] at this; omega
  have hbc : b ≠ c := by intro h; have := congrArg Fin.val h; dsimp [b, c] at this; omega
  have hac : a ≠ c := by intro h; have := congrArg Fin.val h; dsimp [a, c] at this; omega
  have hxy : z a - z b ≠ 0 := sub_ne_zero.mpr (fun h => hab (hz h))
  have hyx : z b - z a ≠ 0 := sub_ne_zero.mpr (fun h => hab (hz h.symm))
  have hyw : z b - z c ≠ 0 := sub_ne_zero.mpr (fun h => hbc (hz h))
  have hwy : z c - z b ≠ 0 := sub_ne_zero.mpr (fun h => hbc (hz h.symm))
  have hxw : z a - z c ≠ 0 := sub_ne_zero.mpr (fun h => hac (hz h))
  have hwx : z c - z a ≠ 0 := sub_ne_zero.mpr (fun h => hac (hz h.symm))
  have ha1 : adjSwap i h1 a = b := Equiv.swap_apply_left a b
  have hb1 : adjSwap i h1 b = a := Equiv.swap_apply_right a b
  have hc1 : adjSwap i h1 c = c := Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm
  have ha2 : adjSwap (i + 1) h2 a = a := Equiv.swap_apply_of_ne_of_ne hab hac
  have hb2 : adjSwap (i + 1) h2 b = c := Equiv.swap_apply_left b c
  have hc2 : adjSwap (i + 1) h2 c = b := Equiv.swap_apply_right b c
  simp only [Function.comp_apply, ha1, hb1, hc1, ha2, hb2, hc2]
  field_simp
  ring

private lemma demazure_zero_and_idem {n : ℕ} (f : (Fin n → ℚ) → ℚ) {z : Fin n → ℚ}
    (hz : Function.Injective z) (i : ℕ) (hi : i + 1 < n) :
    demazureLusztig 0 i hi f z = demazureOp i hi (fun w => f (w ∘ adjSwap i hi)) z ∧
    demazureOp i hi (demazureOp i hi f) z = demazureOp i hi f z := by
  constructor
  · dsimp only [demazureLusztig, demazureOp]
    rw [comp_adjSwap_self z i hi]
    set a : Fin n := ⟨i, Nat.lt_of_succ_lt hi⟩
    set b : Fin n := ⟨i + 1, hi⟩
    have hab : a ≠ b := by intro h; have := congrArg Fin.val h; dsimp [a, b] at this; omega
    have hne : z a - z b ≠ 0 := sub_ne_zero.mpr (fun h => hab (hz h))
    field_simp
    ring
  · dsimp only [demazureOp]
    rw [comp_adjSwap_self z i hi]
    set a : Fin n := ⟨i, Nat.lt_of_succ_lt hi⟩
    set b : Fin n := ⟨i + 1, hi⟩
    have hab : a ≠ b := by intro h; have := congrArg Fin.val h; dsimp [a, b] at this; omega
    have hne : z a - z b ≠ 0 := sub_ne_zero.mpr (fun h => hab (hz h))
    have hne' : z b - z a ≠ 0 := sub_ne_zero.mpr (fun h => hab (hz h.symm))
    have ha : (z ∘ adjSwap i hi) a = z b := congrArg z (Equiv.swap_apply_left a b)
    have hb : (z ∘ adjSwap i hi) b = z a := congrArg z (Equiv.swap_apply_right a b)
    rw [ha, hb]
    field_simp
    ring

private lemma demazureOp_braid {n : ℕ} (f : (Fin n → ℚ) → ℚ) {z : Fin n → ℚ}
    (hz : Function.Injective z) (i : ℕ) (h1 : i + 1 < n) (h2 : i + 2 < n) :
    demazureOp i h1 (demazureOp (i + 1) h2 (demazureOp i h1 f)) z =
      demazureOp (i + 1) h2 (demazureOp i h1 (demazureOp (i + 1) h2 f)) z := by
  have hs11 : (z ∘ adjSwap i h1) ∘ adjSwap i h1 = z := comp_adjSwap_self z i h1
  have hs22 : (z ∘ adjSwap (i + 1) h2) ∘ adjSwap (i + 1) h2 = z := comp_adjSwap_self z (i + 1) h2
  have hbr : ((z ∘ adjSwap i h1) ∘ adjSwap (i + 1) h2) ∘ adjSwap i h1 =
      ((z ∘ adjSwap (i + 1) h2) ∘ adjSwap i h1) ∘ adjSwap (i + 1) h2 := by
    have h := adjSwap_braid h1 h2
    funext k
    change z ((adjSwap i h1 * adjSwap (i + 1) h2 * adjSwap i h1) k) =
      z ((adjSwap (i + 1) h2 * adjSwap i h1 * adjSwap (i + 1) h2) k)
    rw [h]
  dsimp only [demazureOp]
  rw [hs11, hs22, hbr]
  set a : Fin n := ⟨i, Nat.lt_of_succ_lt h1⟩
  set b : Fin n := ⟨i + 1, h1⟩
  set c : Fin n := ⟨i + 2, h2⟩
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; dsimp [a, b] at this; omega
  have hbc : b ≠ c := by intro h; have := congrArg Fin.val h; dsimp [b, c] at this; omega
  have hac : a ≠ c := by intro h; have := congrArg Fin.val h; dsimp [a, c] at this; omega
  have hxy : z a - z b ≠ 0 := sub_ne_zero.mpr (fun h => hab (hz h))
  have hyx : z b - z a ≠ 0 := sub_ne_zero.mpr (fun h => hab (hz h.symm))
  have hyw : z b - z c ≠ 0 := sub_ne_zero.mpr (fun h => hbc (hz h))
  have hwy : z c - z b ≠ 0 := sub_ne_zero.mpr (fun h => hbc (hz h.symm))
  have hxw : z a - z c ≠ 0 := sub_ne_zero.mpr (fun h => hac (hz h))
  have hwx : z c - z a ≠ 0 := sub_ne_zero.mpr (fun h => hac (hz h.symm))
  have ha1 : adjSwap i h1 a = b := Equiv.swap_apply_left a b
  have hb1 : adjSwap i h1 b = a := Equiv.swap_apply_right a b
  have hc1 : adjSwap i h1 c = c := Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm
  have ha2 : adjSwap (i + 1) h2 a = a := Equiv.swap_apply_of_ne_of_ne hab hac
  have hb2 : adjSwap (i + 1) h2 b = c := Equiv.swap_apply_left b c
  have hc2 : adjSwap (i + 1) h2 c = b := Equiv.swap_apply_right b c
  simp only [Function.comp_apply, ha1, hb1, hc1, ha2, hb2, hc2]
  field_simp
  ring

private lemma symmetric_fixed {n : ℕ} (t : ℚ) (f : (Fin n → ℚ) → ℚ) {z : Fin n → ℚ}
    (hz : Function.Injective z) (hsym : ∀ σ : Equiv.Perm (Fin n), ∀ w, f (w ∘ σ) = f w)
    (i : ℕ) (hi : i + 1 < n) :
    demazureLusztig t i hi f z = f z ∧ demazureOp i hi f z = f z := by
  constructor
  · dsimp only [demazureLusztig]
    rw [hsym (adjSwap i hi) z]
    set a : Fin n := ⟨i, Nat.lt_of_succ_lt hi⟩
    set b : Fin n := ⟨i + 1, hi⟩
    have hab : a ≠ b := by intro h; have := congrArg Fin.val h; dsimp [a, b] at this; omega
    have hne : z a - z b ≠ 0 := sub_ne_zero.mpr (fun h => hab (hz h))
    field_simp
    ring
  · dsimp only [demazureOp]
    rw [hsym (adjSwap i hi) z]
    set a : Fin n := ⟨i, Nat.lt_of_succ_lt hi⟩
    set b : Fin n := ⟨i + 1, hi⟩
    have hab : a ≠ b := by intro h; have := congrArg Fin.val h; dsimp [a, b] at this; omega
    have hne : z a - z b ≠ 0 := sub_ne_zero.mpr (fun h => hab (hz h))
    field_simp

theorem OMA.solution : type_of% @OMA.S_mo_380244.main := by
  refine ⟨?_, ?_⟩
  · intro n lam z hz hz0
    refine ⟨whittakerCS_zero lam z, macdonaldSum_zero lam hz hz0, ?_, ?_⟩
    · intro σ
      exact ⟨schurVal_comp lam hz σ, fun t => macdonaldSum_comp t lam z σ⟩
    · intro ε hε
      exact whittakerCS_tendsto_q lam z hε
  · intro n t f z hz
    refine ⟨fun i hi => demazureLusztig_quad t f hz i hi,
      fun i j hi hj hij => demazureLusztig_far_comm t f hz hi hj hij,
      fun i h1 h2 => demazureLusztig_braid t f hz i h1 h2,
      fun i hi => demazure_zero_and_idem f hz i hi,
      fun i h1 h2 => demazureOp_braid f hz i h1 h2,
      fun hsym i hi => symmetric_fixed t f hz hsym i hi⟩
