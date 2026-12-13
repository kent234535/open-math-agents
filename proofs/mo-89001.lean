import OMAStatements.S_mo_89001

open OMA.S_mo_89001

namespace MO89001Proof

section RingHelpers

private lemma ring_deg3_part1 {R : Type*} [CommRing R] (s21 h1 h2 h3 e2 e3 : R)
    (hp2 : s21 = e2 * h1 - e3) (hK3 : h3 - h2 * h1 + h1 * e2 - e3 = 0) :
    s21 = h2 * h1 - h3 := by
  have h1' : e2 * h1 - e3 = h2 * h1 - h3 := by
    rw [sub_eq_zero] at hK3
    rw [mul_comm e2 h1]
    have h2' : h1 * e2 - e3 = h2 * h1 - h3 := by
      rw [sub_eq_iff_eq_add]
      have h3' : h3 + h1 * e2 = e3 + h2 * h1 := by
        calc h3 + h1 * e2 = (h3 - h2 * h1 + h1 * e2) + h2 * h1 := by
              rw [add_right_comm, sub_add_cancel]
          _ = e3 + h2 * h1 := by rw [hK3]
      calc h1 * e2 = (h3 + h1 * e2) - h3 := by rw [add_sub_cancel_left]
        _ = (e3 + h2 * h1) - h3 := by rw [h3']
        _ = h2 * h1 - h3 + e3 := by rw [add_comm e3, add_sub_right_comm]
    exact h2'
  exact hp2.trans h1'

private lemma ring_deg3_part3 {R : Type*} [CommRing R] (s21 h1 h2 h3 e2 e3 : R)
    (hp1 : s21 = h2 * h1 - h3) (hp2 : s21 = e2 * h1 - e3)
    (hK2 : h2 - h1 * h1 + e2 = 0) :
    h1 ^ 3 = h3 + e3 + 2 * s21 := by
  have hsq : h1 * h1 = h2 + e2 := by
    have h := eq_of_sub_eq_zero (show h2 + e2 - h1 * h1 = 0 by
      rw [sub_add_eq_add_sub] at hK2; exact hK2)
    exact h.symm
  have hcube : h1 ^ 3 = h2 * h1 + e2 * h1 := by
    rw [pow_succ, sq, hsq, add_mul]
  have hs1 : h2 * h1 = h3 + s21 := by rw [hp1, add_sub_cancel]
  have hs2 : e2 * h1 = e3 + s21 := by rw [hp2, add_sub_cancel]
  rw [hcube, hs1, hs2, two_mul, add_assoc, add_assoc, add_left_comm s21 e3 s21, ← add_assoc h3]

private lemma ring_deg3_all {R : Type*} [CommRing R] (s21 h1 e1 h2 h3 e2 e3 b c : R)
    (h1eq : h1 = e1)
    (hS : s21 = b + 2 * c) (hE : e2 * e1 = b + 3 * c) (hE3 : e3 = c)
    (hK2 : h2 - h1 * e1 + e2 = 0)
    (hK3 : h3 - h2 * e1 + h1 * e2 - e3 = 0) :
    s21 = h2 * h1 - h3 ∧ s21 = e2 * e1 - e3 ∧ h1 ^ 3 = h3 + e3 + 2 * s21 := by
  subst h1eq
  have hp2 : s21 = e2 * h1 - e3 := by
    rw [hS, hE, hE3]
    have h3' : (3 : R) = 2 + 1 := by norm_num
    rw [h3', add_mul, one_mul, ← add_assoc, add_sub_cancel_right]
  have hp1 : s21 = h2 * h1 - h3 := ring_deg3_part1 s21 h1 h2 h3 e2 e3 hp2 hK3
  have hp3 : h1 ^ 3 = h3 + e3 + 2 * s21 := ring_deg3_part3 s21 h1 h2 h3 e2 e3 hp1 hp2 hK2
  exact ⟨hp1, hp2, hp3⟩

private lemma ring_cauchy_sym {R : Type*} [CommRing R]
    (s1 e1 p1 q1 s2 e2 p2 q2 sw : R)
    (hS1 : 2 * s1 = p1 ^ 2 + q1) (hE1 : 2 * e1 = p1 ^ 2 - q1)
    (hS2 : 2 * s2 = p2 ^ 2 + q2) (hE2 : 2 * e2 = p2 ^ 2 - q2)
    (hSw : 2 * sw = (p1 * p2) ^ 2 + q1 * q2) :
    4 * sw = 4 * (s1 * s2 + e1 * e2) := by
  have h4 : (4 : R) = 2 * 2 := by norm_num
  have hmul : 4 * (s1 * s2 + e1 * e2) = (2 * s1) * (2 * s2) + (2 * e1) * (2 * e2) := by
    rw [mul_add, h4, mul_mul_mul_comm 2 2 s1 s2, mul_mul_mul_comm 2 2 e1 e2]
  rw [hmul, hS1, hS2, hE1, hE2, h4, mul_assoc, hSw, mul_pow]
  have hcancel : ∀ a b c d : R,
      (a + b) * (c + d) + (a - b) * (c - d) = 2 * (a * c + b * d) := by
    intro a b c d
    rw [add_mul, mul_add, mul_add, sub_mul, mul_sub, mul_sub, mul_add, two_mul, two_mul]
    rw [sub_eq_add_neg (a * c), sub_eq_add_neg (b * c), sub_eq_add_neg (a * c + -(a * d)),
      neg_add, neg_neg]
    calc
      (a * c + a * d + (b * c + b * d)) + (a * c + -(a * d) + (-(b * c) + b * d))
        = (a * c + a * c) + (b * d + b * d) + (a * d + -(a * d)) + (b * c + -(b * c)) := by
          simp only [add_assoc, add_left_comm, add_comm]
      _ = (a * c + a * c) + (b * d + b * d) := by simp
  exact (hcancel (p1 ^ 2) q1 (p2 ^ 2) q2).symm

private lemma ring_cauchy_ext {R : Type*} [CommRing R]
    (s1 e1 p1 q1 s2 e2 p2 q2 ew : R)
    (hS1 : 2 * s1 = p1 ^ 2 + q1) (hE1 : 2 * e1 = p1 ^ 2 - q1)
    (hS2 : 2 * s2 = p2 ^ 2 + q2) (hE2 : 2 * e2 = p2 ^ 2 - q2)
    (hEw : 2 * ew = (p1 * p2) ^ 2 - q1 * q2) :
    4 * ew = 4 * (s1 * e2 + e1 * s2) := by
  have h4 : (4 : R) = 2 * 2 := by norm_num
  have hmul : 4 * (s1 * e2 + e1 * s2) = (2 * s1) * (2 * e2) + (2 * e1) * (2 * s2) := by
    rw [mul_add, h4, mul_mul_mul_comm 2 2 s1 e2, mul_mul_mul_comm 2 2 e1 s2]
  rw [hmul, hS1, hS2, hE1, hE2, h4, mul_assoc, hEw, mul_pow]
  have hcancel : ∀ a b c d : R,
      (a + b) * (c - d) + (a - b) * (c + d) = 2 * (a * c - b * d) := by
    intro a b c d
    rw [add_mul, mul_sub, mul_sub, sub_mul, mul_add, mul_add, mul_sub, two_mul, two_mul]
    rw [sub_eq_add_neg (a * c), sub_eq_add_neg (b * c), sub_eq_add_neg (a * c + a * d),
      neg_add, sub_eq_add_neg (a * c + a * c), neg_add]
    calc
      (a * c + -(a * d) + (b * c + -(b * d))) + (a * c + a * d + (-(b * c) + -(b * d)))
        = (a * c + a * c) + (-(b * d) + -(b * d)) + (-(a * d) + a * d) + (b * c + -(b * c)) := by
          simp only [add_assoc, add_left_comm, add_comm]
      _ = (a * c + a * c) + (-(b * d) + -(b * d)) := by simp
  exact (hcancel (p1 ^ 2) q1 (p2 ^ 2) q2).symm

private lemma ring_two_sum {R : Type*} [CommRing R] (s e p q : R)
    (h1 : 2 * e = p ^ 2 - q) (h2 : s = q + e) :
    s + e = p ^ 2 := by
  rw [h2, add_assoc, ← two_mul, h1, add_sub_cancel]

private lemma ring_two_sym {R : Type*} [CommRing R] (s e p q : R)
    (h1 : 2 * e = p ^ 2 - q) (h2 : s = q + e) :
    2 * s = p ^ 2 + q := by
  rw [h2, mul_add, h1, two_mul, add_assoc, ← add_sub_assoc, add_sub_cancel_left, add_comm]

end RingHelpers

section KoszulRelation

private lemma extChar_eq_sum_powersetCard (d n : ℕ) :
    extChar d n =
      ∑ s ∈ (Finset.univ : Finset (Fin d)).powersetCard n, ∏ i ∈ s, MvPolynomial.X i := by
  unfold extChar extWeights
  exact Finset.sum_coe_sort ((Finset.univ : Finset (Fin d)).powersetCard n)
    (fun s => ∏ i ∈ s, MvPolynomial.X i)

private lemma koszul_relation (d n : ℕ) (hn : 0 < n) :
    ∑ i ∈ Finset.range (n + 1), ((-1 : ℤ) ^ i) • (symChar d (n - i) * extChar d i) = 0 := by
  classical
  have hterm : ∀ i ∈ Finset.range (n + 1),
      ((-1 : ℤ) ^ i) • (symChar d (n - i) * extChar d i) =
      ∑ p ∈ (Finset.univ : Finset (Sym (Fin d) (n - i))) ×ˢ
          ((Finset.univ : Finset (Fin d)).powersetCard i),
        ((-1 : ℤ) ^ i) • ((p.1.1.map MvPolynomial.X).prod * ∏ a ∈ p.2, MvPolynomial.X a) := by
    intro i _
    rw [symChar, extChar_eq_sum_powersetCard, Finset.sum_mul_sum, ← Finset.sum_product']
    rw [Finset.smul_sum]
    rfl
  rw [Finset.sum_congr rfl hterm]
  let S : Finset (Σ i : ℕ, Sym (Fin d) (n - i) × Finset (Fin d)) :=
    (Finset.range (n + 1)).sigma fun i =>
      (Finset.univ : Finset (Sym (Fin d) (n - i))) ×ˢ
        ((Finset.univ : Finset (Fin d)).powersetCard i)
  let T : (Σ i : ℕ, Sym (Fin d) (n - i) × Finset (Fin d)) → MvPolynomial (Fin d) ℤ :=
    fun x => ((-1 : ℤ) ^ x.1) •
      ((x.2.1.1.map MvPolynomial.X).prod * ∏ a ∈ x.2.2, MvPolynomial.X a)
  have hsig : (∑ x ∈ S, T x) = ∑ i ∈ Finset.range (n + 1),
      ∑ p ∈ (Finset.univ : Finset (Sym (Fin d) (n - i))) ×ˢ ((Finset.univ : Finset (Fin d)).powersetCard i),
        T ⟨i, p⟩ := Finset.sum_sigma (Finset.range (n + 1)) _ T
  rw [← hsig]
  have hnonempty : ∀ x ∈ S, (x.2.1.1.toFinset ∪ x.2.2).Nonempty := by
    intro x hx
    rcases Finset.mem_sigma.mp hx with ⟨hi, hp⟩
    rcases Finset.mem_product.mp hp with ⟨_, hs⟩
    have hi_le : x.1 ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hcard_s : x.2.2.card = x.1 := (Finset.mem_powersetCard.mp hs).2
    by_cases h0 : x.1 = 0
    · have hm : x.2.1.1.card = n := by rw [x.2.1.2, h0, Nat.sub_zero]
      have hne : x.2.1.1 ≠ 0 := by intro h; rw [h, Multiset.card_zero] at hm; omega
      rcases Multiset.exists_mem_of_ne_zero hne with ⟨a, ha⟩
      exact ⟨a, Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ha)⟩
    · have hne : x.2.2.Nonempty := Finset.card_pos.mp (by omega)
      rcases hne with ⟨a, ha⟩
      exact ⟨a, Finset.mem_union_right _ ha⟩
  let P : (Σ i : ℕ, Sym (Fin d) (n - i) × Finset (Fin d)) → Prop :=
    fun x => ∃ hne : (x.2.1.1.toFinset ∪ x.2.2).Nonempty,
      (x.2.1.1.toFinset ∪ x.2.2).min' hne ∈ x.2.2
  rw [← Finset.sum_filter_add_sum_filter_not S P T]
  have hpair : ∑ x ∈ S.filter P, T x = - ∑ x ∈ S.filter (fun x => ¬ P x), T x := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij
      (fun x hx =>
        let hne := hnonempty x (Finset.mem_filter.mp hx).1
        let a := (x.2.1.1.toFinset ∪ x.2.2).min' hne
        ⟨x.1 - 1,
          (⟨a ::ₘ x.2.1.1, by
              have hP := (Finset.mem_filter.mp hx).2
              rcases hP with ⟨hne', ha_in_s⟩
              have ha_s : a ∈ x.2.2 := ha_in_s
              rcases Finset.mem_sigma.mp (Finset.mem_filter.mp hx).1 with ⟨hi, hp⟩
              have hi_le : x.1 ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              have hcard_s : x.2.2.card = x.1 :=
                (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).2).2
              have hpos : 0 < x.1 := by rw [← hcard_s]; exact Finset.card_pos.mpr ⟨a, ha_s⟩
              rw [Multiset.card_cons, x.2.1.2]; omega⟩,
            x.2.2.erase a)⟩)
      ?_ ?_ ?_ ?_
    · intro x hx
      have hxS : x ∈ S := (Finset.mem_filter.mp hx).1
      have hne := hnonempty x hxS
      set a := (x.2.1.1.toFinset ∪ x.2.2).min' hne
      have ha_s : a ∈ x.2.2 := by
        rcases (Finset.mem_filter.mp hx).2 with ⟨_, h⟩; exact h
      rcases Finset.mem_sigma.mp hxS with ⟨hi, hp⟩
      have hi_le : x.1 ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hcard_s : x.2.2.card = x.1 :=
        (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).2).2
      have hpos : 0 < x.1 := by rw [← hcard_s]; exact Finset.card_pos.mpr ⟨a, ha_s⟩
      have hunion : (a ::ₘ x.2.1.1).toFinset ∪ x.2.2.erase a = x.2.1.1.toFinset ∪ x.2.2 := by
        ext b
        simp only [Multiset.toFinset_cons, Finset.mem_union, Finset.mem_insert,
          Finset.mem_erase, Multiset.mem_toFinset]
        by_cases hba : b = a
        · subst hba; simp [ha_s]
        · simp [hba]
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
          Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩⟩⟩
        dsimp only
        rw [Finset.card_erase_of_mem ha_s, hcard_s]
      · rintro ⟨hne', hmem⟩
        have hmin : ((a ::ₘ x.2.1.1).toFinset ∪ x.2.2.erase a).min' hne' = a := by
          simp only [hunion, a]
        rw [hmin] at hmem
        exact (Finset.notMem_erase a x.2.2) hmem
    · intro x hx y hy hxy
      have hxS : x ∈ S := (Finset.mem_filter.mp hx).1
      have hyS : y ∈ S := (Finset.mem_filter.mp hy).1
      have hnex := hnonempty x hxS
      have hney := hnonempty y hyS
      set ax := (x.2.1.1.toFinset ∪ x.2.2).min' hnex
      set ay := (y.2.1.1.toFinset ∪ y.2.2).min' hney
      have hax_s : ax ∈ x.2.2 := by rcases (Finset.mem_filter.mp hx).2 with ⟨_, h⟩; exact h
      have hay_s : ay ∈ y.2.2 := by rcases (Finset.mem_filter.mp hy).2 with ⟨_, h⟩; exact h
      have hx_pos : 0 < x.1 := by
        rcases Finset.mem_sigma.mp hxS with ⟨_, hp⟩
        have hc := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).2).2
        rw [← hc]; exact Finset.card_pos.mpr ⟨ax, hax_s⟩
      have hy_pos : 0 < y.1 := by
        rcases Finset.mem_sigma.mp hyS with ⟨_, hp⟩
        have hc := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).2).2
        rw [← hc]; exact Finset.card_pos.mpr ⟨ay, hay_s⟩
      have hfst : x.1 - 1 = y.1 - 1 := congrArg Sigma.fst hxy
      have h1 : x.1 = y.1 := by omega
      have hunion_x : (ax ::ₘ x.2.1.1).toFinset ∪ x.2.2.erase ax = x.2.1.1.toFinset ∪ x.2.2 := by
        ext b
        simp only [Multiset.toFinset_cons, Finset.mem_union, Finset.mem_insert,
          Finset.mem_erase, Multiset.mem_toFinset]
        by_cases hba : b = ax
        · subst hba; simp [hax_s]
        · simp [hba]
      have hunion_y : (ay ::ₘ y.2.1.1).toFinset ∪ y.2.2.erase ay = y.2.1.1.toFinset ∪ y.2.2 := by
        ext b
        simp only [Multiset.toFinset_cons, Finset.mem_union, Finset.mem_insert,
          Finset.mem_erase, Multiset.mem_toFinset]
        by_cases hba : b = ay
        · subst hba; simp [hay_s]
        · simp [hba]
      have hset_eq : (ax ::ₘ x.2.1.1).toFinset ∪ x.2.2.erase ax =
          (ay ::ₘ y.2.1.1).toFinset ∪ y.2.2.erase ay := by
        have := congrArg (fun z : Σ i : ℕ, Sym (Fin d) (n - i) × Finset (Fin d) =>
          z.2.1.1.toFinset ∪ z.2.2) hxy
        exact this
      have ha_eq : ax = ay := by
        have hU : x.2.1.1.toFinset ∪ x.2.2 = y.2.1.1.toFinset ∪ y.2.2 := by
          rw [← hunion_x, ← hunion_y, hset_eq]
        simp only [ax, ay, hU]
      have hs_eq : x.2.2 = y.2.2 := by
        have hse : x.2.2.erase ax = y.2.2.erase ay :=
          congrArg (fun z : Σ i : ℕ, Sym (Fin d) (n - i) × Finset (Fin d) => z.2.2) hxy
        rw [← Finset.insert_erase hax_s, ← Finset.insert_erase hay_s, hse, ha_eq]
      have hm_eq : x.2.1.1 = y.2.1.1 := by
        have hme : ax ::ₘ x.2.1.1 = ay ::ₘ y.2.1.1 :=
          congrArg (fun z : Σ i : ℕ, Sym (Fin d) (n - i) × Finset (Fin d) => z.2.1.1) hxy
        rw [ha_eq] at hme
        exact Multiset.cons_inj_right ay |>.mp hme
      rcases x with ⟨ix, ⟨mx, sx⟩⟩
      rcases y with ⟨iy, ⟨my, sy⟩⟩
      dsimp at h1 hs_eq hm_eq
      subst h1
      congr 1
      exact Prod.ext (Subtype.ext hm_eq) hs_eq
    · intro y hy
      have hyS : y ∈ S := (Finset.mem_filter.mp hy).1
      have hny : ¬ P y := (Finset.mem_filter.mp hy).2
      have hney := hnonempty y hyS
      set a := (y.2.1.1.toFinset ∪ y.2.2).min' hney
      have ha_not_s : a ∉ y.2.2 := fun h => hny ⟨hney, h⟩
      have ha_m : a ∈ y.2.1.1 := by
        have hmem := Finset.min'_mem (y.2.1.1.toFinset ∪ y.2.2) hney
        rcases Finset.mem_union.mp hmem with hm | hs
        · exact Multiset.mem_toFinset.mp hm
        · exact (ha_not_s hs).elim
      rcases Finset.mem_sigma.mp hyS with ⟨hi, hp⟩
      have hi_le : y.1 ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hcard_s : y.2.2.card = y.1 :=
        (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).2).2
      have hm_pos : 0 < n - y.1 := by
        rw [← y.2.1.2]
        exact Multiset.card_pos_iff_exists_mem.mpr ⟨a, ha_m⟩
      have hlt : y.1 < n := by omega
      let x : Σ i : ℕ, Sym (Fin d) (n - i) × Finset (Fin d) :=
        ⟨y.1 + 1,
          (⟨y.2.1.1.erase a, by
              rw [Multiset.card_erase_of_mem ha_m, y.2.1.2, Nat.pred_eq_sub_one]; omega⟩,
            insert a y.2.2)⟩
      have hunion : (y.2.1.1.erase a).toFinset ∪ insert a y.2.2 = y.2.1.1.toFinset ∪ y.2.2 := by
        ext b
        simp only [Finset.mem_union, Finset.mem_insert, Multiset.mem_toFinset]
        by_cases hba : b = a
        · subst hba; exact ⟨fun _ => Or.inl ha_m, fun _ => Or.inr (Or.inl rfl)⟩
        · simp [hba, Multiset.mem_erase_of_ne hba]
      have hxS : x ∈ S := by
        refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp [x]; omega),
          Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩⟩⟩
        rw [Finset.card_insert_of_notMem ha_not_s, hcard_s]
      have hxP : P x := by
        refine ⟨hnonempty x hxS, ?_⟩
        change ((y.2.1.1.erase a).toFinset ∪ insert a y.2.2).min' _ ∈ insert a y.2.2
        have hmin : ((y.2.1.1.erase a).toFinset ∪ insert a y.2.2).min' (hnonempty x hxS) = a := by
          simp only [hunion, a]
        rw [hmin]
        exact Finset.mem_insert_self a y.2.2
      refine ⟨x, Finset.mem_filter.mpr ⟨hxS, hxP⟩, ?_⟩
      have hmin : (x.2.1.1.toFinset ∪ x.2.2).min' (hnonempty x hxS) = a := by
        simp only [x, hunion, a]
      rcases y with ⟨iy, ⟨my, sy⟩⟩
      dsimp only [x] at hmin ⊢
      have hsub : iy + 1 - 1 = iy := by omega
      have hmerase : a ::ₘ my.1.erase a = my.1 := Multiset.cons_erase ha_m
      have hserase : (insert a sy).erase a = sy := Finset.erase_insert ha_not_s
      simp only [hmin]
      refine Sigma.ext hsub ?_
      rw [heq_eq_eq]
      exact Prod.ext (Subtype.ext hmerase) hserase
    · intro x hx
      have hxS : x ∈ S := (Finset.mem_filter.mp hx).1
      have hne := hnonempty x hxS
      set a := (x.2.1.1.toFinset ∪ x.2.2).min' hne
      have ha_s : a ∈ x.2.2 := by rcases (Finset.mem_filter.mp hx).2 with ⟨_, h⟩; exact h
      have hpos : 0 < x.1 := by
        rcases Finset.mem_sigma.mp hxS with ⟨_, hp⟩
        have hc := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).2).2
        rw [← hc]; exact Finset.card_pos.mpr ⟨a, ha_s⟩
      dsimp only [T]
      have hprod : ((a ::ₘ x.2.1.1).map (MvPolynomial.X (R := ℤ))).prod *
          ∏ b ∈ x.2.2.erase a, (MvPolynomial.X (R := ℤ) b) =
          (x.2.1.1.map (MvPolynomial.X (R := ℤ))).prod * ∏ b ∈ x.2.2, (MvPolynomial.X (R := ℤ) b) := by
        rw [Multiset.map_cons, Multiset.prod_cons, mul_assoc, mul_left_comm,
          Finset.mul_prod_erase x.2.2 MvPolynomial.X ha_s]
      rw [hprod]
      have hsign : ((-1 : ℤ) ^ x.1) = - ((-1 : ℤ) ^ (x.1 - 1)) := by
        have hx1 : x.1 = (x.1 - 1) + 1 := by omega
        conv_lhs => rw [hx1]
        rw [pow_succ, mul_neg_one]
      rw [hsign, neg_smul]
  rw [hpair, neg_add_cancel]

end KoszulRelation

section DegreeThreeSchur

private lemma symChar_one (d : ℕ) : symChar d 1 = ∑ i : Fin d, MvPolynomial.X i := by
  unfold symChar symWeights
  symm
  refine Finset.sum_bij (fun i _ => Sym.cons i ∅) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro i₁ _ i₂ _ h
    have hm : (i₁ ::ₘ (0 : Multiset (Fin d))) = i₂ ::ₘ 0 := congrArg Subtype.val h
    exact (Multiset.singleton_inj.mp hm)
  · intro m _
    rcases Sym.exists_eq_cons_of_succ m with ⟨a, t, rfl⟩
    have ht : t = ∅ := Subsingleton.elim _ _
    subst ht
    exact ⟨a, Finset.mem_univ _, rfl⟩
  · intro i _
    change MvPolynomial.X i = ((i ::ₘ (0 : Multiset (Fin d))).map MvPolynomial.X).prod
    simp

private lemma extChar_one (d : ℕ) : extChar d 1 = ∑ i : Fin d, MvPolynomial.X i := by
  rw [extChar_eq_sum_powersetCard]
  refine Finset.sum_bij (fun s hs => s.min' (Finset.card_pos.mp (by
      rw [(Finset.mem_powersetCard.mp hs).2]; exact Nat.one_pos)))
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro s₁ hs₁ s₂ hs₂ h
    rcases Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hs₁).2 with ⟨a₁, rfl⟩
    rcases Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hs₂).2 with ⟨a₂, rfl⟩
    simp only [Finset.min'_singleton] at h
    subst h; rfl
  · intro i _
    refine ⟨{i}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_singleton i⟩, ?_⟩
    simp
  · intro s hs
    rcases Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hs).2 with ⟨a, rfl⟩
    simp

private lemma extChar_two (d : ℕ) :
    extChar d 2 = ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p => p.1 < p.2),
      MvPolynomial.X p.1 * MvPolynomial.X p.2 := by
  rw [extChar_eq_sum_powersetCard]
  symm
  refine Finset.sum_bij (fun p _ => ({p.1, p.2} : Finset (Fin d))) ?_ ?_ ?_ ?_
  · intro p hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_pair (ne_of_lt hlt)]
  · intro p hp q hq hpq
    have hltp : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hltq : q.1 < q.2 := (Finset.mem_filter.mp hq).2
    have h1 : p.1 ∈ ({q.1, q.2} : Finset (Fin d)) := hpq ▸ Finset.mem_insert_self p.1 {p.2}
    have h2 : p.2 ∈ ({q.1, q.2} : Finset (Fin d)) :=
      hpq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p.2)
    have h3 : q.1 ∈ ({p.1, p.2} : Finset (Fin d)) := hpq.symm ▸ Finset.mem_insert_self q.1 {q.2}
    have h4 : q.2 ∈ ({p.1, p.2} : Finset (Fin d)) :=
      hpq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q.2)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3 h4
    rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
    dsimp at hltp hltq h1 h2 h3 h4
    have hp1 : p1 = q1 := by
      rcases h1 with rfl | rfl
      · rfl
      · rcases h2 with rfl | rfl
        · exfalso; exact lt_asymm hltp hltq
        · exfalso; exact lt_irrefl _ hltp
    have hp2 : p2 = q2 := by
      subst hp1
      rcases h2 with h2' | rfl
      · exfalso; exact ne_of_lt hltp h2'.symm
      · rfl
    exact Prod.ext hp1 hp2
  · intro s hs
    rcases Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2 with ⟨a, b, hab, rfl⟩
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
    · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm b a⟩
  · intro p hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    rw [Finset.prod_pair (ne_of_lt hlt)]

private lemma extChar_three (d : ℕ) :
    extChar d 3 = ∑ t ∈ (Finset.univ : Finset (Fin d × Fin d × Fin d)).filter
      (fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2),
      MvPolynomial.X t.1 * MvPolynomial.X t.2.1 * MvPolynomial.X t.2.2 := by
  rw [extChar_eq_sum_powersetCard]
  symm
  refine Finset.sum_bij (fun t _ => ({t.1, t.2.1, t.2.2} : Finset (Fin d))) ?_ ?_ ?_ ?_
  · intro t ht
    rcases (Finset.mem_filter.mp ht).2 with ⟨h12, h23⟩
    have h13 : t.1 < t.2.2 := lt_trans h12 h23
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_insert_of_notMem, Finset.card_pair (ne_of_lt h23)]
    simp [ne_of_lt h12, ne_of_lt h13]
  · intro t ht u hu htu
    rcases (Finset.mem_filter.mp ht).2 with ⟨ht12, ht23⟩
    rcases (Finset.mem_filter.mp hu).2 with ⟨hu12, hu23⟩
    rcases t with ⟨a, b, c⟩; rcases u with ⟨a', b', c'⟩
    dsimp at ht12 ht23 hu12 hu23 htu
    have ha : a ∈ ({a', b', c'} : Finset (Fin d)) := htu ▸ by simp
    have hb : b ∈ ({a', b', c'} : Finset (Fin d)) := htu ▸ by simp
    have hc : c ∈ ({a', b', c'} : Finset (Fin d)) := htu ▸ by simp
    have ha' : a' ∈ ({a, b, c} : Finset (Fin d)) := htu.symm ▸ by simp
    have hb' : b' ∈ ({a, b, c} : Finset (Fin d)) := htu.symm ▸ by simp
    have hc' : c' ∈ ({a, b, c} : Finset (Fin d)) := htu.symm ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc ha' hb' hc'
    have ha1 : a.1 < b.1 := ht12
    have hb1 : b.1 < c.1 := ht23
    have ha2 : a'.1 < b'.1 := hu12
    have hb2 : b'.1 < c'.1 := hu23
    have hha : a.1 = a'.1 ∨ a.1 = b'.1 ∨ a.1 = c'.1 := by
      rcases ha with rfl | rfl | rfl <;> simp
    have hhb : b.1 = a'.1 ∨ b.1 = b'.1 ∨ b.1 = c'.1 := by
      rcases hb with rfl | rfl | rfl <;> simp
    have hhc : c.1 = a'.1 ∨ c.1 = b'.1 ∨ c.1 = c'.1 := by
      rcases hc with rfl | rfl | rfl <;> simp
    have hha' : a'.1 = a.1 ∨ a'.1 = b.1 ∨ a'.1 = c.1 := by
      rcases ha' with rfl | rfl | rfl <;> simp
    have hhb' : b'.1 = a.1 ∨ b'.1 = b.1 ∨ b'.1 = c.1 := by
      rcases hb' with rfl | rfl | rfl <;> simp
    have hhc' : c'.1 = a.1 ∨ c'.1 = b.1 ∨ c'.1 = c.1 := by
      rcases hc' with rfl | rfl | rfl <;> simp
    have ha_eq : a.1 = a'.1 := by omega
    have hb_eq : b.1 = b'.1 := by omega
    have hc_eq : c.1 = c'.1 := by omega
    exact Prod.ext (Fin.ext ha_eq) (Prod.ext (Fin.ext hb_eq) (Fin.ext hc_eq))
  · intro s hs
    have hcard : s.card = 3 := (Finset.mem_powersetCard.mp hs).2
    have hne1 : s.Nonempty := Finset.card_pos.mp (by omega)
    let a := s.min' hne1
    have ha : a ∈ s := Finset.min'_mem s hne1
    let s1 := s.erase a
    have hc1 : s1.card = 2 := by rw [Finset.card_erase_of_mem ha, hcard]
    rcases Finset.card_eq_two.mp hc1 with ⟨b, c, hbc, hs1⟩
    have ha_lt_b : a < b := by
      have hb1 : b ∈ s1 := hs1 ▸ Finset.mem_insert_self b {c}
      have hbs : b ∈ s := Finset.mem_of_mem_erase hb1
      have hne : b ≠ a := Finset.ne_of_mem_erase hb1
      exact lt_of_le_of_ne (Finset.min'_le s b hbs) (Ne.symm hne)
    have ha_lt_c : a < c := by
      have hc1' : c ∈ s1 := hs1 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c)
      have hcs : c ∈ s := Finset.mem_of_mem_erase hc1'
      have hne : c ≠ a := Finset.ne_of_mem_erase hc1'
      exact lt_of_le_of_ne (Finset.min'_le s c hcs) (Ne.symm hne)
    have hs_eq : s = {a, b, c} := by rw [← Finset.insert_erase ha]; exact congrArg (insert a) hs1
    rcases lt_or_gt_of_ne hbc with hlt | hgt
    · exact ⟨(a, b, c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_lt_b, hlt⟩, hs_eq.symm⟩
    · refine ⟨(a, c, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_lt_c, hgt⟩, ?_⟩
      rw [hs_eq]; ext x; simp; tauto
  · intro t ht
    rcases (Finset.mem_filter.mp ht).2 with ⟨h12, h23⟩
    have h13 : t.1 < t.2.2 := lt_trans h12 h23
    rw [Finset.prod_insert, Finset.prod_pair (ne_of_lt h23), mul_assoc]
    simp [ne_of_lt h12, ne_of_lt h13]

private noncomputable def deg3B (d : ℕ) : MvPolynomial (Fin d) ℤ :=
  ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p => p.1 < p.2),
    ((MvPolynomial.X p.1) ^ 2 * MvPolynomial.X p.2 +
     MvPolynomial.X p.1 * (MvPolynomial.X p.2) ^ 2)

private noncomputable def deg3C (d : ℕ) : MvPolynomial (Fin d) ℤ :=
  ∑ t ∈ (Finset.univ : Finset (Fin d × Fin d × Fin d)).filter
    (fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2),
    MvPolynomial.X t.1 * MvPolynomial.X t.2.1 * MvPolynomial.X t.2.2

private lemma schur21Char_eq_BC (d : ℕ) :
    schur21Char d = deg3B d + 2 * deg3C d := by
  classical
  let B := deg3B d
  let C := deg3C d
  show schur21Char d = B + 2 * C
  have hS21 : schur21Char d = B + 2 * C := by
    unfold schur21Char
    let S := (Finset.univ : Finset (Fin d × Fin d × Fin d)).filter
      (fun t => t.1 ≤ t.2.1 ∧ t.1 < t.2.2)
    let F : Fin d × Fin d × Fin d → MvPolynomial (Fin d) ℤ :=
      fun t => MvPolynomial.X t.1 * MvPolynomial.X t.2.1 * MvPolynomial.X t.2.2
    rw [← Finset.sum_filter_add_sum_filter_not S (fun t => t.1 = t.2.1 ∨ t.2.1 = t.2.2) F]
    congr 1
    · rw [← Finset.sum_filter_add_sum_filter_not (S.filter (fun t => t.1 = t.2.1 ∨ t.2.1 = t.2.2))
        (fun t => t.1 = t.2.1) F]
      dsimp only [B, deg3B]
      rw [Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_bij (fun t _ => (t.1, t.2.2)) ?_ ?_ ?_ ?_
        · intro t ht
          have hS := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hS).2.2⟩
        · intro t ht u hu htu
          have ht1 : t.1 = t.2.1 := (Finset.mem_filter.mp ht).2
          have hu1 : u.1 = u.2.1 := (Finset.mem_filter.mp hu).2
          rcases t with ⟨a, b, c⟩; rcases u with ⟨a', b', c'⟩
          dsimp at ht1 hu1 htu
          rcases Prod.mk.inj htu with ⟨rfl, rfl⟩
          rw [← ht1, ← hu1]
        · intro p hp
          have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
          refine ⟨(p.1, p.1, p.2), ?_, rfl⟩
          simp [S, hlt]
        · intro t ht
          have ht1 : t.1 = t.2.1 := (Finset.mem_filter.mp ht).2
          dsimp only [F]; rw [← ht1, sq]
      · refine Finset.sum_bij (fun t _ => (t.1, t.2.2)) ?_ ?_ ?_ ?_
        · intro t ht
          have hS := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hS).2.2⟩
        · intro t ht u hu htu
          have htor := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
          have htn := (Finset.mem_filter.mp ht).2
          have ht2 : t.2.1 = t.2.2 := htor.resolve_left htn
          have huor := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
          have hun := (Finset.mem_filter.mp hu).2
          have hu2 : u.2.1 = u.2.2 := huor.resolve_left hun
          rcases t with ⟨a, b, c⟩; rcases u with ⟨a', b', c'⟩
          dsimp at ht2 hu2 htu
          rcases Prod.mk.inj htu with ⟨rfl, rfl⟩
          rw [ht2, hu2]
        · intro p hp
          have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
          refine ⟨(p.1, p.2, p.2), ?_, rfl⟩
          simp [S, le_of_lt hlt, hlt, ne_of_lt hlt]
        · intro t ht
          have htor := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
          have htn := (Finset.mem_filter.mp ht).2
          have ht2 : t.2.1 = t.2.2 := htor.resolve_left htn
          dsimp only [F]; rw [ht2, mul_assoc, sq]
    · rw [← Finset.sum_filter_add_sum_filter_not (S.filter (fun t => ¬(t.1 = t.2.1 ∨ t.2.1 = t.2.2)))
        (fun t => t.2.1 < t.2.2) F]
      rw [two_mul]
      congr 1
      · refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext ⟨a, b, c⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
        constructor
        · rintro ⟨⟨⟨hab, _⟩, hne⟩, hbc⟩
          exact ⟨lt_of_le_of_ne hab (fun h => hne (Or.inl h)), hbc⟩
        · rintro ⟨hab, hbc⟩
          exact ⟨⟨⟨le_of_lt hab, lt_trans hab hbc⟩,
            not_or.mpr ⟨ne_of_lt hab, ne_of_lt hbc⟩⟩, hbc⟩
      · refine Finset.sum_bij (fun t _ => (t.1, t.2.2, t.2.1)) ?_ ?_ ?_ ?_
        · intro t ht
          rcases Finset.mem_filter.mp ht with ⟨h1, hnot⟩
          rcases Finset.mem_filter.mp h1 with ⟨hS, hne⟩
          rcases (Finset.mem_filter.mp hS).2 with ⟨_, hac⟩
          have hcb : t.2.2 < t.2.1 := lt_of_le_of_ne (not_lt.mp hnot) (fun h => hne (Or.inr h.symm))
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hac, hcb⟩
        · intro t _ u _ h
          rcases t with ⟨a, b, c⟩; rcases u with ⟨a', b', c'⟩
          dsimp at h
          rcases Prod.mk.inj h with ⟨rfl, h'⟩
          rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
          rfl
        · intro t ht
          rcases (Finset.mem_filter.mp ht).2 with ⟨hab, hbc⟩
          refine ⟨(t.1, t.2.2, t.2.1), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
          exact ⟨⟨⟨le_of_lt (lt_trans hab hbc), hab⟩,
            not_or.mpr ⟨ne_of_lt (lt_trans hab hbc), ne_of_gt hbc⟩⟩, not_lt.mpr (le_of_lt hbc)⟩
        · intro t _; dsimp only [F]; rw [mul_assoc, mul_comm (MvPolynomial.X t.2.1), ← mul_assoc]
  exact hS21

private lemma extChar_two_mul_one_eq_BC (d : ℕ) :
    extChar d 2 * extChar d 1 = deg3B d + 3 * deg3C d := by
  classical
  let B := deg3B d
  let C := deg3C d
  show extChar d 2 * extChar d 1 = B + 3 * C
  have hE2E1 : extChar d 2 * extChar d 1 = B + 3 * C := by
    rw [extChar_two, extChar_one, Finset.sum_mul_sum, ← Finset.sum_product']
    let P2 := (Finset.univ : Finset (Fin d × Fin d)).filter (fun p => p.1 < p.2) ×ˢ
      (Finset.univ : Finset (Fin d))
    let G : (Fin d × Fin d) × Fin d → MvPolynomial (Fin d) ℤ :=
      fun p => MvPolynomial.X p.1.1 * MvPolynomial.X p.1.2 * MvPolynomial.X p.2
    change ∑ p ∈ P2, G p = B + 3 * C
    rw [← Finset.sum_filter_add_sum_filter_not P2 (fun p => p.2 = p.1.1 ∨ p.2 = p.1.2) G]
    congr 1
    · rw [← Finset.sum_filter_add_sum_filter_not (P2.filter (fun p => p.2 = p.1.1 ∨ p.2 = p.1.2))
        (fun p => p.2 = p.1.1) G]
      dsimp only [B, deg3B]
      rw [Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
        · intro p hp
          exact (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
        · intro p hp q hq h
          have hp2 : p.2 = p.1.1 := (Finset.mem_filter.mp hp).2
          have hq2 : q.2 = q.1.1 := (Finset.mem_filter.mp hq).2
          exact Prod.ext h (by rw [hp2, hq2, h])
        · intro p hp
          refine ⟨(p, p.1), ?_, rfl⟩
          simp [P2, hp]
        · intro p hp
          have hp2 : p.2 = p.1.1 := (Finset.mem_filter.mp hp).2
          dsimp only [G]; rw [hp2, mul_right_comm, ← sq]
      · refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
        · intro p hp
          exact (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
        · intro p hp q hq h
          have hp2 : p.2 = p.1.2 :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.resolve_left
              (Finset.mem_filter.mp hp).2
          have hq2 : q.2 = q.1.2 :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.resolve_left
              (Finset.mem_filter.mp hq).2
          exact Prod.ext h (by rw [hp2, hq2, h])
        · intro p hp
          have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
          refine ⟨(p, p.2), ?_, rfl⟩
          simp [P2, hp, ne_of_gt hlt]
        · intro p hp
          have hp2 : p.2 = p.1.2 :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.resolve_left
              (Finset.mem_filter.mp hp).2
          dsimp only [G]; rw [hp2, mul_assoc, ← sq]
    · let R := P2.filter (fun p => ¬(p.2 = p.1.1 ∨ p.2 = p.1.2))
      rw [← Finset.sum_filter_add_sum_filter_not R (fun p => p.2 < p.1.1) G]
      rw [← Finset.sum_filter_add_sum_filter_not (R.filter (fun p => ¬ p.2 < p.1.1))
        (fun p => p.2 < p.1.2) G]
      have h3 : 3 * C = C + (C + C) := by rw [show (3 : MvPolynomial (Fin d) ℤ) = 1 + (1 + 1) by norm_num, add_mul, add_mul, one_mul]
      rw [h3]
      congr 1
      · refine Finset.sum_bij (fun p _ => (p.2, p.1.1, p.1.2)) ?_ ?_ ?_ ?_
        · intro p hp
          have hlt1 : p.2 < p.1.1 := (Finset.mem_filter.mp hp).2
          have hlt2 : p.1.1 < p.1.2 :=
            (Finset.mem_filter.mp (Finset.mem_product.mp
              (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt1, hlt2⟩
        · intro p _ q _ h
          rcases p with ⟨⟨a, b⟩, c⟩; rcases q with ⟨⟨a', b'⟩, c'⟩
          dsimp at h
          rcases Prod.mk.inj h with ⟨rfl, h'⟩
          rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
          rfl
        · intro t ht
          rcases (Finset.mem_filter.mp ht).2 with ⟨h12, h23⟩
          refine ⟨((t.2.1, t.2.2), t.1), ?_, rfl⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h23⟩, Finset.mem_univ _⟩,
            not_or.mpr ⟨ne_of_lt h12, ne_of_lt (lt_trans h12 h23)⟩⟩, h12⟩
        · intro p _; dsimp only [G]; rw [mul_comm (MvPolynomial.X p.1.1 * MvPolynomial.X p.1.2), ← mul_assoc]
      · congr 1
        · refine Finset.sum_bij (fun p _ => (p.1.1, p.2, p.1.2)) ?_ ?_ ?_ ?_
          · intro p hp
            have hlt2 : p.2 < p.1.2 := (Finset.mem_filter.mp hp).2
            have hn1 : ¬ p.2 < p.1.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
            have hne := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2
            have hlt1 : p.1.1 < p.2 := lt_of_le_of_ne (not_lt.mp hn1) (fun h => hne (Or.inl h.symm))
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt1, hlt2⟩
          · intro p _ q _ h
            rcases p with ⟨⟨a, b⟩, c⟩; rcases q with ⟨⟨a', b'⟩, c'⟩
            dsimp at h
            rcases Prod.mk.inj h with ⟨rfl, h'⟩
            rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
            rfl
          · intro t ht
            rcases (Finset.mem_filter.mp ht).2 with ⟨h12, h23⟩
            refine ⟨((t.1, t.2.2), t.2.1), ?_, rfl⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans h12 h23⟩,
                Finset.mem_univ _⟩,
               not_or.mpr ⟨ne_of_gt h12, ne_of_lt h23⟩⟩, not_lt.mpr (le_of_lt h12)⟩, h23⟩
          · intro p _; dsimp only [G]; rw [mul_right_comm]
        · refine Finset.sum_bij (fun p _ => (p.1.1, p.1.2, p.2)) ?_ ?_ ?_ ?_
          · intro p hp
            have hn2 : ¬ p.2 < p.1.2 := (Finset.mem_filter.mp hp).2
            have hne := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2
            have hlt1 : p.1.1 < p.1.2 :=
              (Finset.mem_filter.mp (Finset.mem_product.mp
                (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1).1).2
            have hlt2 : p.1.2 < p.2 := lt_of_le_of_ne (not_lt.mp hn2) (fun h => hne (Or.inr h.symm))
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt1, hlt2⟩
          · intro p _ q _ h
            rcases p with ⟨⟨a, b⟩, c⟩; rcases q with ⟨⟨a', b'⟩, c'⟩
            dsimp at h
            rcases Prod.mk.inj h with ⟨rfl, h'⟩
            rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
            rfl
          · intro t ht
            rcases (Finset.mem_filter.mp ht).2 with ⟨h12, h23⟩
            refine ⟨((t.1, t.2.1), t.2.2), ?_, rfl⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h12⟩,
                Finset.mem_univ _⟩,
               not_or.mpr ⟨ne_of_gt (lt_trans h12 h23), ne_of_gt h23⟩⟩,
              not_lt.mpr (le_of_lt (lt_trans h12 h23))⟩, not_lt.mpr (le_of_lt h23)⟩
          · intro p _; dsimp only [G]
  exact hE2E1

private lemma degree3_relations (d : ℕ) :
    schur21Char d = symChar d 2 * symChar d 1 - symChar d 3 ∧
    schur21Char d = extChar d 2 * extChar d 1 - extChar d 3 ∧
    (symChar d 1) ^ 3 = symChar d 3 + extChar d 3 + 2 * schur21Char d := by
  have hE3 : extChar d 3 = deg3C d := extChar_three d
  have hS21 : schur21Char d = deg3B d + 2 * deg3C d := schur21Char_eq_BC d
  have hE2E1 : extChar d 2 * extChar d 1 = deg3B d + 3 * deg3C d := extChar_two_mul_one_eq_BC d
  have hKosz2 := koszul_relation d 2 (by omega)
  have hKosz3 := koszul_relation d 3 (by omega)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hKosz2 hKosz3
  have hsym0 : symChar d 0 = 1 := by
    unfold symChar symWeights
    have hu : (Finset.univ : Finset (Sym (Fin d) 0)) = {∅} := by
      ext m
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim m ∅
    rw [hu, Finset.sum_singleton]; rfl
  have hext0 : extChar d 0 = 1 := by
    rw [extChar_eq_sum_powersetCard, Finset.powersetCard_zero, Finset.sum_singleton]; rfl
  rw [hsym0, hext0] at hKosz2 hKosz3
  have h1eq : symChar d 1 = extChar d 1 := by rw [symChar_one, extChar_one]
  have hK2 : symChar d 2 - symChar d 1 * extChar d 1 + extChar d 2 = 0 := by
    simp only [Nat.sub_zero, show (2 - 1 : ℕ) = 1 from rfl,
      pow_zero, pow_one, one_zsmul, neg_zsmul, show ((-1 : ℤ) ^ 2) = 1 from rfl,
      mul_one, one_mul, ← sub_eq_add_neg] at hKosz2
    exact hKosz2
  have hK3 : symChar d 3 - symChar d 2 * extChar d 1 + symChar d 1 * extChar d 2 - extChar d 3 = 0 := by
    simp only [Nat.sub_zero, show (3 - 1 : ℕ) = 2 from rfl,
      show (3 - 2 : ℕ) = 1 from rfl, pow_zero, pow_one, one_zsmul, neg_zsmul,
      show ((-1 : ℤ) ^ 2) = 1 from rfl, show ((-1 : ℤ) ^ 3) = -1 from rfl,
      mul_one, one_mul, ← sub_eq_add_neg] at hKosz3
    exact hKosz3
  exact ring_deg3_all (schur21Char d) (symChar d 1) (extChar d 1) (symChar d 2)
    (symChar d 3) (extChar d 2) (extChar d 3) (deg3B d) (deg3C d)
    h1eq hS21 hE2E1 hE3 hK2 hK3

end DegreeThreeSchur

section PlethysmLaws

private lemma two_mul_compExt_two {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → MvPolynomial (Fin d) ℤ) :
    2 * compExt 2 w = (∑ i : ι, w i) ^ 2 - ∑ i : ι, (w i) ^ 2 := by
  classical
  have hsq : (∑ i : ι, w i) ^ 2 =
      (∑ i : ι, (w i) ^ 2) +
        ∑ p ∈ (Finset.univ : Finset (ι × ι)).filter (fun p => p.1 ≠ p.2), w p.1 * w p.2 := by
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
    have huniv : (Finset.univ : Finset ι) ×ˢ (Finset.univ : Finset ι) = Finset.univ := by
      ext ⟨a, b⟩; simp
    rw [huniv, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : ι × ι => p.1 = p.2)]
    congr 1
    · refine Finset.sum_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro p hp q hq h
        have hp1 : p.1 = p.2 := (Finset.mem_filter.mp hp).2
        have hq1 : q.1 = q.2 := (Finset.mem_filter.mp hq).2
        exact Prod.ext h (by rw [← hp1, ← hq1, h])
      · intro i _; exact ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
      · intro p hp; rw [← (Finset.mem_filter.mp hp).2, sq]
  rw [hsq, add_sub_cancel_left]
  unfold compExt
  have hfib : ∑ p ∈ (Finset.univ : Finset (ι × ι)).filter (fun p => p.1 ≠ p.2), w p.1 * w p.2 =
      ∑ s ∈ (Finset.univ : Finset ι).powersetCard 2,
        ∑ p ∈ ((Finset.univ : Finset (ι × ι)).filter (fun p => p.1 ≠ p.2)).filter
          (fun p => ({p.1, p.2} : Finset ι) = s), w p.1 * w p.2 := by
    symm
    refine Finset.sum_fiberwise_of_maps_to ?_ _
    intro p hp
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair (Finset.mem_filter.mp hp).2⟩
  rw [hfib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rcases Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2 with ⟨a, b, hab, rfl⟩
  have hset : ((Finset.univ : Finset (ι × ι)).filter (fun p => p.1 ≠ p.2)).filter
      (fun p => ({p.1, p.2} : Finset ι) = {a, b}) = {(a, b), (b, a)} := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · rintro ⟨hxy, hpair⟩
      have hx : x ∈ ({a, b} : Finset ι) := hpair ▸ Finset.mem_insert_self x {y}
      have hy : y ∈ ({a, b} : Finset ι) := hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hxy rfl).elim
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact (hxy rfl).elim
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨hab, rfl⟩
      · exact ⟨Ne.symm hab, Finset.pair_comm _ _⟩
  rw [hset, Finset.sum_pair (by intro h; exact hab (Prod.mk.inj h).1),
    Finset.prod_pair hab, two_mul]
  congr 1
  exact mul_comm _ _

private lemma compSym_two_eq (d : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → MvPolynomial (Fin d) ℤ) :
    compSym 2 w = (∑ i : ι, (w i) ^ 2) + compExt 2 w := by
  classical
  unfold compSym compExt
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun m : Sym ι 2 => m.1.Nodup)]
  rw [add_comm]
  congr 1
  · symm
    refine Finset.sum_bij (fun i _ => Sym.cons i (Sym.cons i ∅)) ?_ ?_ ?_ ?_
    · intro i _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro h; change (i ::ₘ i ::ₘ (0 : Multiset ι)).Nodup at h; simp at h
    · intro i₁ _ i₂ _ h
      have hm : (i₁ ::ₘ i₁ ::ₘ (0 : Multiset ι)) = i₂ ::ₘ i₂ ::ₘ 0 := congrArg Subtype.val h
      have hmem : i₁ ∈ (i₂ ::ₘ i₂ ::ₘ (0 : Multiset ι)) := hm ▸ Multiset.mem_cons_self i₁ _
      simpa using hmem
    · intro m hm
      have hn : ¬ m.1.Nodup := (Finset.mem_filter.mp hm).2
      rcases Sym.exists_eq_cons_of_succ m with ⟨a, t, rfl⟩
      rcases Sym.exists_eq_cons_of_succ t with ⟨b, u, rfl⟩
      have hu : u = ∅ := Subsingleton.elim _ _
      subst hu
      have heq : a = b := by
        by_contra hne; exact hn (by change (a ::ₘ b ::ₘ (0 : Multiset ι)).Nodup; simp [hne])
      subst heq
      exact ⟨a, Finset.mem_univ _, rfl⟩
    · intro i _
      change (w i) ^ 2 = ((i ::ₘ i ::ₘ (0 : Multiset ι)).map w).prod
      simp [sq]
  · refine Finset.sum_bij (fun m _ => m.1.toFinset) ?_ ?_ ?_ ?_
    · intro m hm
      have hnd : m.1.Nodup := (Finset.mem_filter.mp hm).2
      refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
      rw [Multiset.toFinset_card_of_nodup hnd, m.2]
    · intro m₁ hm₁ m₂ hm₂ h
      have hnd1 : m₁.1.Nodup := (Finset.mem_filter.mp hm₁).2
      have hnd2 : m₂.1.Nodup := (Finset.mem_filter.mp hm₂).2
      apply Subtype.ext
      rw [← Multiset.dedup_eq_self.mpr hnd1, ← Multiset.dedup_eq_self.mpr hnd2]
      exact congrArg Finset.val h
    · intro s hs
      have hcard : s.card = 2 := (Finset.mem_powersetCard.mp hs).2
      refine ⟨⟨s.val, hcard⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.nodup⟩, ?_⟩
      ext a; simp
    · intro m hm
      have hnd : m.1.Nodup := (Finset.mem_filter.mp hm).2
      rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnd]

private lemma compSym_add_compExt_two (d : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → MvPolynomial (Fin d) ℤ) :
    compSym 2 w + compExt 2 w = (∑ i : ι, w i) ^ 2 :=
  ring_two_sum _ _ _ _ (two_mul_compExt_two w) (compSym_two_eq d w)

private lemma four_mul_cancel {d : ℕ} {p q : MvPolynomial (Fin d) ℤ}
    (h : (4 : MvPolynomial (Fin d) ℤ) * p = 4 * q) : p = q := by
  ext m
  have hm := congrArg (MvPolynomial.coeff m) h
  have h4 : (4 : MvPolynomial (Fin d) ℤ) = MvPolynomial.C 4 := by simp
  rw [h4, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul] at hm
  omega

private lemma cauchy_deg2_laws (d : ℕ) {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂]
    (w₁ : ι₁ → MvPolynomial (Fin d) ℤ) (w₂ : ι₂ → MvPolynomial (Fin d) ℤ) :
    compSym 2 (fun p : ι₁ × ι₂ => w₁ p.1 * w₂ p.2) =
      compSym 2 w₁ * compSym 2 w₂ + compExt 2 w₁ * compExt 2 w₂ ∧
    compExt 2 (fun p : ι₁ × ι₂ => w₁ p.1 * w₂ p.2) =
      compSym 2 w₁ * compExt 2 w₂ + compExt 2 w₁ * compSym 2 w₂ := by
  have hE1 := two_mul_compExt_two w₁
  have hE2 := two_mul_compExt_two w₂
  have hS1 : 2 * compSym 2 w₁ = (∑ i, w₁ i) ^ 2 + ∑ i, (w₁ i) ^ 2 :=
    ring_two_sym _ _ _ _ hE1 (compSym_two_eq d w₁)
  have hS2 : 2 * compSym 2 w₂ = (∑ i, w₂ i) ^ 2 + ∑ i, (w₂ i) ^ 2 :=
    ring_two_sym _ _ _ _ hE2 (compSym_two_eq d w₂)
  let w : ι₁ × ι₂ → MvPolynomial (Fin d) ℤ := fun p => w₁ p.1 * w₂ p.2
  have hEw := two_mul_compExt_two w
  have hSw : 2 * compSym 2 w = (∑ p, w p) ^ 2 + ∑ p, (w p) ^ 2 :=
    ring_two_sym _ _ _ _ hEw (compSym_two_eq d w)
  have hP : ∑ p : ι₁ × ι₂, w p = (∑ i, w₁ i) * (∑ j, w₂ j) := by
    have hu : (Finset.univ : Finset (ι₁ × ι₂)) = Finset.univ ×ˢ Finset.univ := by
      ext ⟨a, b⟩; simp
    rw [hu, Finset.sum_product, Finset.sum_mul_sum]
  have hQ : ∑ p : ι₁ × ι₂, (w p) ^ 2 = (∑ i, (w₁ i) ^ 2) * (∑ j, (w₂ j) ^ 2) := by
    have hu : (Finset.univ : Finset (ι₁ × ι₂)) = Finset.univ ×ˢ Finset.univ := by
      ext ⟨a, b⟩; simp
    rw [hu, Finset.sum_product, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp [w]; rw [mul_pow]
  constructor
  · apply four_mul_cancel
    rw [hP, hQ] at hSw
    exact ring_cauchy_sym _ _ _ _ _ _ _ _ _ hS1 hE1 hS2 hE2 hSw
  · apply four_mul_cancel
    rw [hP, hQ] at hEw
    exact ring_cauchy_ext _ _ _ _ _ _ _ _ _ hS1 hE1 hS2 hE2 hEw

private lemma multiset_sum_split {ι₁ ι₂ : Type*} (m : Multiset (ι₁ ⊕ ι₂)) :
    (m.filterMap Sum.getLeft?).map Sum.inl + (m.filterMap Sum.getRight?).map Sum.inr = m := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      rcases a with a | b
      · simp [Multiset.filterMap_cons, ih]
      · simp [Multiset.filterMap_cons, ih]

private lemma compSym_coproduct (d n : ℕ) {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂]
    (w₁ : ι₁ → MvPolynomial (Fin d) ℤ) (w₂ : ι₂ → MvPolynomial (Fin d) ℤ) :
    compSym n (Sum.elim w₁ w₂) =
      ∑ i ∈ Finset.range (n + 1), compSym i w₁ * compSym (n - i) w₂ := by
  classical
  have hterm : ∀ i ∈ Finset.range (n + 1),
      compSym i w₁ * compSym (n - i) w₂ =
      ∑ p ∈ (Finset.univ : Finset (Sym ι₁ i)) ×ˢ (Finset.univ : Finset (Sym ι₂ (n - i))),
        (p.1.1.map w₁).prod * (p.2.1.map w₂).prod := by
    intro i _
    unfold compSym
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
  rw [Finset.sum_congr rfl hterm]
  have hsig : (∑ x ∈ (Finset.range (n + 1)).sigma (fun i =>
      (Finset.univ : Finset (Sym ι₁ i)) ×ˢ (Finset.univ : Finset (Sym ι₂ (n - i)))),
      (x.2.1.1.map w₁).prod * (x.2.2.1.map w₂).prod) =
      ∑ i ∈ Finset.range (n + 1),
        ∑ p ∈ (Finset.univ : Finset (Sym ι₁ i)) ×ˢ (Finset.univ : Finset (Sym ι₂ (n - i))),
          (p.1.1.map w₁).prod * (p.2.1.map w₂).prod :=
    Finset.sum_sigma (Finset.range (n + 1)) _ (fun x : Σ i : ℕ, Sym ι₁ i × Sym ι₂ (n - i) => (x.2.1.1.map w₁).prod * (x.2.2.1.map w₂).prod)
  rw [← hsig]
  unfold compSym
  symm
  refine Finset.sum_bij
    (fun x hx =>
      ⟨x.2.1.1.map Sum.inl + x.2.2.1.map Sum.inr, by
        have hi : x.1 ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hx).1)
        rw [Multiset.card_add, Multiset.card_map, Multiset.card_map, x.2.1.2, x.2.2.2]
        omega⟩)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro x _ y _ h
    have hm : x.2.1.1.map Sum.inl + x.2.2.1.map Sum.inr =
        y.2.1.1.map Sum.inl + y.2.2.1.map Sum.inr := congrArg Subtype.val h
    have hfl_inl : ∀ s : Multiset ι₁, (s.map (@Sum.inl ι₁ ι₂)).filterMap Sum.getLeft? = s := by
      intro s; induction s using Multiset.induction_on with
      | empty => simp
      | cons a t ih => rw [Multiset.map_cons, Multiset.filterMap_cons_some (f := Sum.getLeft?) (a := Sum.inl a) (b := a) (h := rfl), ih]
    have hfl_inr : ∀ s : Multiset ι₂, (s.map (@Sum.inr ι₁ ι₂)).filterMap Sum.getLeft? = 0 := by
      intro s; induction s using Multiset.induction_on with
      | empty => simp
      | cons b t ih => rw [Multiset.map_cons, Multiset.filterMap_cons_none (h := rfl), ih]
    have hfr_inl : ∀ s : Multiset ι₁, (s.map (@Sum.inl ι₁ ι₂)).filterMap Sum.getRight? = 0 := by
      intro s; induction s using Multiset.induction_on with
      | empty => simp
      | cons a t ih => rw [Multiset.map_cons, Multiset.filterMap_cons_none (h := rfl), ih]
    have hfr_inr : ∀ s : Multiset ι₂, (s.map (@Sum.inr ι₁ ι₂)).filterMap Sum.getRight? = s := by
      intro s; induction s using Multiset.induction_on with
      | empty => simp
      | cons b t ih => rw [Multiset.map_cons, Multiset.filterMap_cons_some (f := Sum.getRight?) (a := Sum.inr b) (b := b) (h := rfl), ih]
    have hl : x.2.1.1 = y.2.1.1 := by
      have := congrArg (Multiset.filterMap Sum.getLeft?) hm
      simpa [Multiset.filterMap_add, hfl_inl, hfl_inr] using this
    have hr : x.2.2.1 = y.2.2.1 := by
      have := congrArg (Multiset.filterMap Sum.getRight?) hm
      simpa [Multiset.filterMap_add, hfr_inl, hfr_inr] using this
    have h1 : x.1 = y.1 := by
      rw [← x.2.1.2, ← y.2.1.2, hl]
    rcases x with ⟨ix, ⟨mx1, mx2⟩⟩; rcases y with ⟨iy, ⟨my1, my2⟩⟩
    dsimp at h1 hl hr
    subst h1
    congr 1
    exact Prod.ext (Subtype.ext hl) (Subtype.ext hr)
  · intro m _
    let m₁ := m.1.filterMap Sum.getLeft?
    let m₂ := m.1.filterMap Sum.getRight?
    have hsplit : m₁.map Sum.inl + m₂.map Sum.inr = m.1 := multiset_sum_split m.1
    have hcard : m₁.card + m₂.card = n := by
      have := congrArg Multiset.card hsplit
      rw [Multiset.card_add, Multiset.card_map, Multiset.card_map, m.2] at this
      exact this
    refine ⟨⟨m₁.card, (⟨m₁, rfl⟩, ⟨m₂, by omega⟩)⟩, ?_, Subtype.ext hsplit⟩
    exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (show m₁.card < n + 1 by omega),
      Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
  · intro x _
    rw [Multiset.map_add, Multiset.prod_add, Multiset.map_map, Multiset.map_map]
    rfl

private lemma compExt_coproduct (d n : ℕ) {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂]
    (w₁ : ι₁ → MvPolynomial (Fin d) ℤ) (w₂ : ι₂ → MvPolynomial (Fin d) ℤ) :
    compExt n (Sum.elim w₁ w₂) =
      ∑ i ∈ Finset.range (n + 1), compExt i w₁ * compExt (n - i) w₂ := by
  classical
  have hterm : ∀ i ∈ Finset.range (n + 1),
      compExt i w₁ * compExt (n - i) w₂ =
      ∑ p ∈ ((Finset.univ : Finset ι₁).powersetCard i) ×ˢ
          ((Finset.univ : Finset ι₂).powersetCard (n - i)),
        (∏ a ∈ p.1, w₁ a) * (∏ b ∈ p.2, w₂ b) := by
    intro i _
    unfold compExt
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
  rw [Finset.sum_congr rfl hterm]
  have hsig : (∑ x ∈ (Finset.range (n + 1)).sigma (fun i =>
      ((Finset.univ : Finset ι₁).powersetCard i) ×ˢ ((Finset.univ : Finset ι₂).powersetCard (n - i))),
      (∏ a ∈ x.2.1, w₁ a) * (∏ b ∈ x.2.2, w₂ b)) =
      ∑ i ∈ Finset.range (n + 1),
        ∑ p ∈ ((Finset.univ : Finset ι₁).powersetCard i) ×ˢ ((Finset.univ : Finset ι₂).powersetCard (n - i)),
          (∏ a ∈ p.1, w₁ a) * (∏ b ∈ p.2, w₂ b) :=
    Finset.sum_sigma (Finset.range (n + 1)) _ (fun x : Σ i : ℕ, Finset ι₁ × Finset ι₂ => (∏ a ∈ x.2.1, w₁ a) * (∏ b ∈ x.2.2, w₂ b))
  rw [← hsig]
  unfold compExt
  symm
  refine Finset.sum_bij
    (fun x _ => x.2.1.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ x.2.2.map ⟨Sum.inr, Sum.inr_injective⟩)
    ?_ ?_ ?_ ?_
  · intro x hx
    rcases Finset.mem_sigma.mp hx with ⟨hi, hp⟩
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    have hi_le : x.1 ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hdisj : Disjoint (x.2.1.map ⟨Sum.inl, Sum.inl_injective⟩)
        (x.2.2.map ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rcases Finset.mem_map.mp hz1 with ⟨a, _, rfl⟩
      rcases Finset.mem_map.mp hz2 with ⟨b, _, h⟩
      simp at h
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
      (Finset.mem_powersetCard.mp h1).2, (Finset.mem_powersetCard.mp h2).2]
    omega
  · intro x hx y hy h
    have hl : x.2.1 = y.2.1 := by
      ext a
      have ha := Finset.ext_iff.mp h (Sum.inl a)
      simpa using ha
    have hr : x.2.2 = y.2.2 := by
      ext b
      have hb := Finset.ext_iff.mp h (Sum.inr b)
      simpa using hb
    have h1 : x.1 = y.1 := by
      have hx1 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hx).2).1).2
      have hy1 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hy).2).1).2
      rw [← hx1, ← hy1, hl]
    rcases x with ⟨ix, ⟨s1, s2⟩⟩; rcases y with ⟨iy, ⟨t1, t2⟩⟩
    dsimp at h1 hl hr
    subst h1; subst hl; subst hr; rfl
  · intro s hs
    have hcard : s.card = n := (Finset.mem_powersetCard.mp hs).2
    let s₁ : Finset ι₁ := Finset.univ.filter (fun a => Sum.inl a ∈ s)
    let s₂ : Finset ι₂ := Finset.univ.filter (fun b => Sum.inr b ∈ s)
    have hunion : s₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ s₂.map ⟨Sum.inr, Sum.inr_injective⟩ = s := by
      ext z; rcases z with a | b <;> simp [s₁, s₂]
    have hdisj : Disjoint (s₁.map ⟨Sum.inl, Sum.inl_injective⟩)
        (s₂.map ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rcases Finset.mem_map.mp hz1 with ⟨a, _, rfl⟩
      rcases Finset.mem_map.mp hz2 with ⟨b, _, h⟩
      simp at h
    have hc : s₁.card + s₂.card = n := by
      have := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map, hcard] at this
      exact this
    refine ⟨⟨s₁.card, (s₁, s₂)⟩, ?_, hunion⟩
    exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (show s₁.card < n + 1 by omega),
      Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, show s₂.card = n - s₁.card by omega⟩⟩⟩
  · intro x _
    have hdisj : Disjoint (x.2.1.map ⟨Sum.inl, Sum.inl_injective⟩)
        (x.2.2.map ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rcases Finset.mem_map.mp hz1 with ⟨a, _, rfl⟩
      rcases Finset.mem_map.mp hz2 with ⟨b, _, h⟩
      simp at h
    rw [Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map]
    rfl

end PlethysmLaws

section CommutativityAndNonCommutativity

private lemma adams_comm (d m n : ℕ) :
    compPow m (fun i : Fin d => (MvPolynomial.X i : MvPolynomial (Fin d) ℤ) ^ n) =
      powChar d (m * n) ∧
    compPow m (fun i : Fin d => (MvPolynomial.X i : MvPolynomial (Fin d) ℤ) ^ n) =
      compPow n (fun i : Fin d => (MvPolynomial.X i : MvPolynomial (Fin d) ℤ) ^ m) := by
  have h1 : compPow m (fun i : Fin d => (MvPolynomial.X i : MvPolynomial (Fin d) ℤ) ^ n) =
      powChar d (m * n) := by
    unfold compPow powChar
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← pow_mul, mul_comm]
  have h2 : compPow n (fun i : Fin d => (MvPolynomial.X i : MvPolynomial (Fin d) ℤ) ^ m) =
      powChar d (m * n) := by
    unfold compPow powChar
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← pow_mul]
  exact ⟨h1, h1.trans h2.symm⟩

private lemma coeff_monomial_eq {d : ℕ} (s : Fin d →₀ ℕ) (a : ℤ) :
    AddMonoidAlgebra.coeff (MvPolynomial.monomial s a) = Finsupp.single s a := by
  ext k
  change MvPolynomial.coeff k (MvPolynomial.monomial s a) = Finsupp.single s a k
  rw [MvPolynomial.coeff_monomial, Finsupp.single_apply]

private noncomputable def evalOne (d : ℕ) : MvPolynomial (Fin d) ℤ →+* ℤ where
  toFun p := (AddMonoidAlgebra.coeff p).sum fun _ c => c
  map_one' := by
    change (AddMonoidAlgebra.coeff (MvPolynomial.monomial (0 : Fin d →₀ ℕ) (1 : ℤ))).sum (fun _ c => c) = 1
    rw [coeff_monomial_eq, Finsupp.sum_single_index rfl]
  map_mul' p q := by
    classical
    rw [MvPolynomial.mul_def]
    have hcoeff_finset : ∀ (s : Finset (Fin d →₀ ℕ)) (g : (Fin d →₀ ℕ) → MvPolynomial (Fin d) ℤ),
        (AddMonoidAlgebra.coeff (∑ x ∈ s, g x)).sum (fun _ c => c) =
          ∑ x ∈ s, (AddMonoidAlgebra.coeff (g x)).sum (fun _ c => c) := by
      intro s g
      induction s using Finset.induction_on with
      | empty =>
          have h0 : AddMonoidAlgebra.coeff (0 : MvPolynomial (Fin d) ℤ) = 0 := rfl
          simp only [Finset.sum_empty, h0]
          exact Finsupp.sum_zero_index
      | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
          have hadd : AddMonoidAlgebra.coeff (g a + ∑ x ∈ s, g x) =
              AddMonoidAlgebra.coeff (g a) + AddMonoidAlgebra.coeff (∑ x ∈ s, g x) := rfl
          rw [hadd, Finsupp.sum_add_index (by intro _ _; rfl) (by intro _ _ _ _; rfl)]
    have hcoeff_sum : ∀ (f : (Fin d →₀ ℕ) →₀ ℤ) (g : (Fin d →₀ ℕ) → ℤ → MvPolynomial (Fin d) ℤ),
        (AddMonoidAlgebra.coeff (f.sum g)).sum (fun _ c => c) =
          f.sum (fun a b => (AddMonoidAlgebra.coeff (g a b)).sum (fun _ c => c)) := by
      intro f g
      exact hcoeff_finset f.support (fun a => g a (f a))
    rw [hcoeff_sum]
    have hinner : ∀ m a, (AddMonoidAlgebra.coeff ((AddMonoidAlgebra.coeff q).sum
        fun n b => (MvPolynomial.monomial (m + n)) (a * b))).sum (fun _ c => c) =
        a * (AddMonoidAlgebra.coeff q).sum fun _ b => b := by
      intro m a
      rw [hcoeff_sum]
      have hterm : ∀ n b, (AddMonoidAlgebra.coeff ((MvPolynomial.monomial (m + n)) (a * b))).sum
          (fun _ c => c) = a * b := by
        intro n b
        rw [coeff_monomial_eq, Finsupp.sum_single_index rfl]
      simp_rw [hterm]
      rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
    simp_rw [hinner]
    simp_rw [Finsupp.sum]
    exact (Finset.sum_mul _ _ _).symm
  map_zero' := by
    have h0 : AddMonoidAlgebra.coeff (0 : MvPolynomial (Fin d) ℤ) = 0 := rfl
    rw [h0]; exact Finsupp.sum_zero_index
  map_add' p q := by
    classical
    have hadd : AddMonoidAlgebra.coeff (p + q) = AddMonoidAlgebra.coeff p + AddMonoidAlgebra.coeff q := rfl
    rw [hadd]
    exact Finsupp.sum_add_index (by intro _ _; rfl) (by intro _ _ _ _; rfl)

private lemma evalOne_X (d : ℕ) (i : Fin d) : evalOne d (MvPolynomial.X i) = 1 := by
  change (AddMonoidAlgebra.coeff (MvPolynomial.monomial (Finsupp.single i 1) (1 : ℤ))).sum (fun _ c => c) = 1
  rw [coeff_monomial_eq, Finsupp.sum_single_index rfl]

private lemma eval_one_symWeights (d n : ℕ) (m : Sym (Fin d) n) :
    evalOne d (symWeights d n m) = 1 := by
  unfold symWeights
  rw [map_multiset_prod, Multiset.map_map]
  have hfun : (⇑(evalOne d) ∘ MvPolynomial.X) = fun _ => (1 : ℤ) :=
    funext (evalOne_X d)
  rw [hfun, Multiset.map_const', m.2, Multiset.prod_replicate, one_pow]

private lemma eval_one_extWeights (d n : ℕ)
    (s : { s : Finset (Fin d) // s ∈ (Finset.univ : Finset (Fin d)).powersetCard n }) :
    evalOne d (extWeights d n s) = 1 := by
  unfold extWeights
  rw [map_prod]
  simp [evalOne_X]

private lemma eval_one_compSym {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (w : ι → MvPolynomial (Fin d) ℤ)
    (hw : ∀ i, evalOne d (w i) = 1) :
    evalOne d (compSym k w) = ((Fintype.card ι + k - 1).choose k : ℤ) := by
  unfold compSym
  rw [map_sum]
  have hterm : ∀ m : Sym ι k, evalOne d ((m.1.map w).prod) = 1 := by
    intro m
    rw [map_multiset_prod, Multiset.map_map]
    have hfun : (⇑(evalOne d) ∘ w) = fun _ => (1 : ℤ) := funext hw
    rw [hfun, Multiset.map_const', m.2, Multiset.prod_replicate, one_pow]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Sym.card_sym_eq_choose]

private lemma eval_one_compExt {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (w : ι → MvPolynomial (Fin d) ℤ)
    (hw : ∀ i, evalOne d (w i) = 1) :
    evalOne d (compExt k w) = ((Fintype.card ι).choose k : ℤ) := by
  unfold compExt
  rw [map_sum]
  have hterm : ∀ s ∈ (Finset.univ : Finset ι).powersetCard k,
      evalOne d (∏ i ∈ s, w i) = 1 := by
    intro s _
    rw [map_prod]
    simp [hw]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, nsmul_eq_mul, mul_one]

private lemma noncomm_sym2_ext2 :
    compSym 2 (extWeights 2 2) ≠ compExt 2 (symWeights 2 2) := by
  intro h
  have hev := congrArg (evalOne 2) h
  rw [eval_one_compSym 2 (extWeights 2 2) (eval_one_extWeights 2 2),
      eval_one_compExt 2 (symWeights 2 2) (eval_one_symWeights 2 2)] at hev
  have hc1 : Fintype.card { s : Finset (Fin 2) // s ∈ (Finset.univ : Finset (Fin 2)).powersetCard 2 } = 1 := by
    rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    decide
  have hc2 : Fintype.card (Sym (Fin 2) 2) = 3 := by
    rw [Sym.card_sym_eq_choose, Fintype.card_fin]
    decide
  rw [hc1, hc2] at hev
  exact absurd hev (by decide)

private lemma noncomm_sym2_sym3 :
    compSym 2 (symWeights 3 3) ≠ compSym 3 (symWeights 3 2) := by
  intro h
  have hev := congrArg (evalOne 3) h
  rw [eval_one_compSym 2 (symWeights 3 3) (eval_one_symWeights 3 3),
      eval_one_compSym 3 (symWeights 3 2) (eval_one_symWeights 3 2)] at hev
  have hc1 : Fintype.card (Sym (Fin 3) 3) = 10 := by
    rw [Sym.card_sym_eq_choose, Fintype.card_fin]
    decide
  have hc2 : Fintype.card (Sym (Fin 3) 2) = 6 := by
    rw [Sym.card_sym_eq_choose, Fintype.card_fin]
    decide
  rw [hc1, hc2] at hev
  exact absurd hev (by decide)

end CommutativityAndNonCommutativity

section HermiteReciprocity

private def sym2ToFin (n : ℕ) (m : Sym (Fin 2) n) : Fin (n + 1) :=
  ⟨m.1.count (1 : Fin 2), by
    have hle : m.1.count (1 : Fin 2) ≤ m.1.card := Multiset.count_le_card 1 m.1
    rw [m.2] at hle
    omega⟩

private def finToSym2 (n : ℕ) (k : Fin (n + 1)) : Sym (Fin 2) n :=
  ⟨Multiset.replicate (n - k.1) (0 : Fin 2) + Multiset.replicate k.1 (1 : Fin 2), by
    rw [Multiset.card_add, Multiset.card_replicate, Multiset.card_replicate]
    omega⟩

private lemma finToSym2_sym2ToFin (n : ℕ) (m : Sym (Fin 2) n) :
    finToSym2 n (sym2ToFin n m) = m := by
  apply Subtype.ext
  ext a
  have hcard : m.1.count (0 : Fin 2) + m.1.count (1 : Fin 2) = n := by
    have h := m.2
    have hsum : ∑ i : Fin 2, m.1.count i = m.1.card := by
      rw [← Multiset.toFinset_sum_count_eq m.1]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      exact Multiset.count_eq_zero.mpr (by simpa using hi)
    have h2 : (Finset.univ : Finset (Fin 2)) = {0, 1} := by
      ext i; refine Fin.cases (by simp) (fun b => by simp [Subsingleton.elim b 0]) i
    rw [h2, Finset.sum_pair (by decide)] at hsum
    omega
  refine Fin.cases ?_ (fun b => ?_) a
  · simp only [finToSym2, sym2ToFin, Multiset.count_add, Multiset.count_replicate]
    change (if (0 : Fin 2) = 0 then n - m.1.count 1 else 0) +
        (if (1 : Fin 2) = 0 then m.1.count 1 else 0) = m.1.count 0
    have hne : (1 : Fin 2) ≠ 0 := by decide
    simp only [↓reduceIte, hne, add_zero]
    omega
  · have hb : b = 0 := Subsingleton.elim b 0
    subst hb
    simp only [finToSym2, sym2ToFin, Multiset.count_add, Multiset.count_replicate]
    change (if (0 : Fin 2) = 1 then n - m.1.count 1 else 0) +
        (if (1 : Fin 2) = 1 then m.1.count 1 else 0) = m.1.count 1
    simp

private lemma sym2ToFin_finToSym2 (n : ℕ) (k : Fin (n + 1)) :
    sym2ToFin n (finToSym2 n k) = k := by
  apply Fin.ext
  simp [sym2ToFin, finToSym2, Multiset.count_add, Multiset.count_replicate]

private lemma symWeights_two_eq (n : ℕ) (m : Sym (Fin 2) n) :
    symWeights 2 n m =
      (MvPolynomial.X (0 : Fin 2)) ^ (n - (sym2ToFin n m).1) *
      (MvPolynomial.X (1 : Fin 2)) ^ (sym2ToFin n m).1 := by
  have h := finToSym2_sym2ToFin n m
  conv_lhs => rw [← h]
  unfold symWeights finToSym2
  rw [Multiset.map_add, Multiset.prod_add, Multiset.map_replicate, Multiset.map_replicate,
    Multiset.prod_replicate, Multiset.prod_replicate]

private lemma compSym_two_eq_fin (m n : ℕ) :
    compSym m (symWeights 2 n) =
      ∑ M : Sym (Fin (n + 1)) m,
        (MvPolynomial.X (0 : Fin 2)) ^ (m * n - (M.1.map Fin.val).sum) *
        (MvPolynomial.X (1 : Fin 2)) ^ (M.1.map Fin.val).sum := by
  classical
  unfold compSym
  refine Finset.sum_bij
    (fun N _ => ⟨N.1.map (sym2ToFin n), by rw [Multiset.card_map, N.2]⟩)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro N₁ _ N₂ _ h
    have hm : N₁.1.map (sym2ToFin n) = N₂.1.map (sym2ToFin n) := congrArg Subtype.val h
    apply Subtype.ext
    have := congrArg (Multiset.map (finToSym2 n)) hm
    simpa [Multiset.map_map, Function.comp_def, finToSym2_sym2ToFin] using this
  · intro M _
    refine ⟨⟨M.1.map (finToSym2 n), by rw [Multiset.card_map, M.2]⟩, Finset.mem_univ _, ?_⟩
    apply Subtype.ext
    simp [Multiset.map_map, sym2ToFin_finToSym2]
  · intro N _
    have hsum_le : (N.1.map (fun s => (sym2ToFin n s).1)).sum ≤ m * n := by
      have h1 : ∀ s ∈ N.1, (sym2ToFin n s).1 ≤ n := fun s _ => Nat.lt_succ_iff.mp (sym2ToFin n s).2
      have h2 := Multiset.sum_le_card_nsmul (N.1.map (fun s => (sym2ToFin n s).1)) n (by
        intro a ha
        rcases Multiset.mem_map.mp ha with ⟨s, hs, rfl⟩
        exact h1 s hs)
      simpa [Multiset.card_map, N.2, smul_eq_mul] using h2
    have hprod : ∀ (S : Multiset (Sym (Fin 2) n)),
        (S.map (symWeights 2 n)).prod =
          (MvPolynomial.X (0 : Fin 2)) ^ (S.card * n - (S.map (fun s => (sym2ToFin n s).1)).sum) *
          (MvPolynomial.X (1 : Fin 2)) ^ (S.map (fun s => (sym2ToFin n s).1)).sum := by
      intro S
      induction S using Multiset.induction_on with
      | empty => simp
      | cons s t ih =>
          rw [Multiset.map_cons, Multiset.prod_cons, ih, symWeights_two_eq]
          have hst : (t.map (fun s => (sym2ToFin n s).1)).sum ≤ t.card * n := by
            have h2 := Multiset.sum_le_card_nsmul (t.map (fun s => (sym2ToFin n s).1)) n (by
              intro a ha
              rcases Multiset.mem_map.mp ha with ⟨u, _, rfl⟩
              exact Nat.lt_succ_iff.mp (sym2ToFin n u).2)
            simpa [Multiset.card_map, smul_eq_mul] using h2
          have hs : (sym2ToFin n s).1 ≤ n := Nat.lt_succ_iff.mp (sym2ToFin n s).2
          have hexp : n - (sym2ToFin n s).1 + (t.card * n - (t.map (fun s => (sym2ToFin n s).1)).sum) =
              (t.card + 1) * n - ((sym2ToFin n s).1 + (t.map (fun s => (sym2ToFin n s).1)).sum) := by
            have : (t.card + 1) * n = n + t.card * n := by rw [add_mul, one_mul, add_comm]
            omega
          simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
          rw [mul_mul_mul_comm, ← pow_add, ← pow_add, hexp]
    rw [hprod N.1]
    simp only [N.2, Multiset.map_map]
    rfl

private lemma list_finRange_sum (n : ℕ) (f : Fin n → ℕ) :
    ((List.finRange n).map f).sum = ∑ j : Fin n, f j := by
  have huniv : (Finset.univ : Finset (Fin n)) = ⟨List.finRange n, List.nodup_finRange n⟩ := by
    ext j; exact ⟨fun _ => List.mem_finRange j, fun _ => Finset.mem_univ j⟩
  rw [huniv]
  rfl

private lemma multiset_countP_coe {α : Type*} (p : α → Prop) [DecidablePred p] (l : List α) :
    (l : Multiset α).countP p = l.countP (fun a => decide (p a)) := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [← Multiset.cons_coe, Multiset.countP_cons, List.countP_cons, ih]
      by_cases h : p a <;> simp [h]

private def conjSym (m n : ℕ) (M : Sym (Fin (n + 1)) m) : Sym (Fin (m + 1)) n :=
  ⟨((List.finRange n).map fun j : Fin n =>
      (⟨M.1.countP (fun k : Fin (n + 1) => j.1 < k.1), by
        have h := Multiset.countP_le_card (fun k : Fin (n + 1) => j.1 < k.1) M.1
        rw [M.2] at h; omega⟩ : Fin (m + 1)) : Multiset (Fin (m + 1))), by
    simp⟩

private lemma conjSym_sum (m n : ℕ) (M : Sym (Fin (n + 1)) m) :
    ((conjSym m n M).1.map Fin.val).sum = (M.1.map Fin.val).sum := by
  have h1 : ((conjSym m n M).1.map Fin.val).sum =
      ∑ j : Fin n, M.1.countP (fun k : Fin (n + 1) => j.1 < k.1) := by
    unfold conjSym
    rw [Multiset.map_coe, Multiset.sum_coe, List.map_map]
    exact list_finRange_sum n (fun j : Fin n => M.1.countP (fun k : Fin (n + 1) => j.1 < k.1))
  rw [h1]
  have hcount : ∀ (S : Multiset (Fin (n + 1))),
      ∑ j : Fin n, S.countP (fun k : Fin (n + 1) => j.1 < k.1) = (S.map Fin.val).sum := by
    intro S
    induction S using Multiset.induction_on with
    | empty => simp
    | cons k t ih =>
        simp only [Multiset.countP_cons, Multiset.map_cons, Multiset.sum_cons,
          Finset.sum_add_distrib, ih]
        rw [add_comm]
        congr 1
        have hsum : (∑ j : Fin n, if j.1 < k.1 then 1 else 0) =
            ((Finset.univ : Finset (Fin n)).filter (fun j => j.1 < k.1)).card := by
          simp [Finset.sum_boole]
        rw [hsum]
        have hbij : ((Finset.univ : Finset (Fin n)).filter (fun j => j.1 < k.1)).card = k.1 := by
          conv_rhs => rw [← Finset.card_range k.1]
          refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
          · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
          · intro j₁ _ j₂ _ h; exact Fin.ext h
          · intro r hr
            have hrk : r < k.1 := Finset.mem_range.mp hr
            exact ⟨⟨r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrk⟩, rfl⟩
        exact hbij
  exact hcount M.1

private lemma countP_gt_conjSym (m n : ℕ) (M : Sym (Fin (n + 1)) m) (j : Fin n) :
    (conjSym n m (conjSym m n M)).1.countP (fun k : Fin (n + 1) => j.1 < k.1) =
      M.1.countP (fun k : Fin (n + 1) => j.1 < k.1) := by
  let c : Fin n → ℕ := fun j' => M.1.countP (fun k : Fin (n + 1) => j'.1 < k.1)
  have hc_anti : ∀ j₁ j₂ : Fin n, j₁.1 ≤ j₂.1 → c j₂ ≤ c j₁ := by
    intro j₁ j₂ hle
    dsimp [c]
    have hsub : M.1.filter (fun k : Fin (n + 1) => j₂.1 < k.1) ≤
        M.1.filter (fun k : Fin (n + 1) => j₁.1 < k.1) := by
      rw [Multiset.le_iff_count]
      intro k
      rw [Multiset.count_filter, Multiset.count_filter]
      split_ifs with h2 h1
      · exact le_rfl
      · exfalso; exact h1 (lt_of_le_of_lt hle h2)
      · exact Nat.zero_le _
      · exact le_rfl
    simpa [Multiset.countP_eq_card_filter] using Multiset.card_le_card hsub
  have hc_le : ∀ j' : Fin n, c j' ≤ m := by
    intro j'
    have h := Multiset.countP_le_card (fun k : Fin (n + 1) => j'.1 < k.1) M.1
    rw [M.2] at h; exact h
  have hstep1 : ∀ i : Fin m,
      (conjSym m n M).1.countP (fun r : Fin (m + 1) => i.1 < r.1) =
        ((Finset.univ : Finset (Fin n)).filter (fun j' => i.1 < c j')).card := by
    intro i
    unfold conjSym
    rw [multiset_countP_coe, List.countP_map]
    have hlist : (List.finRange n).countP (fun j' : Fin n => decide (i.1 < c j')) =
        ((Finset.univ : Finset (Fin n)).filter (fun j' => i.1 < c j')).card := by
      rw [← multiset_countP_coe, Multiset.countP_eq_card_filter]
      have huniv : (Finset.univ : Finset (Fin n)).val = (List.finRange n : Multiset (Fin n)) := by
        have h : (Finset.univ : Finset (Fin n)) = ⟨List.finRange n, List.nodup_finRange n⟩ := by
          ext j'; exact ⟨fun _ => List.mem_finRange j', fun _ => Finset.mem_univ j'⟩
        exact congrArg Finset.val h
      rw [← huniv]
      rfl
    exact hlist
  have hiff : ∀ i : Fin m,
      j.1 < ((Finset.univ : Finset (Fin n)).filter (fun j' => i.1 < c j')).card ↔ i.1 < c j := by
    intro i
    constructor
    · intro hlt
      by_contra hnot
      have hsub : (Finset.univ : Finset (Fin n)).filter (fun j' => i.1 < c j') ⊆
          (Finset.univ : Finset (Fin n)).filter (fun j' => j'.1 < j.1) := by
        intro j' hj'
        have hi_lt : i.1 < c j' := (Finset.mem_filter.mp hj').2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_contra hge
        have hcle := hc_anti j j' (not_lt.mp hge)
        omega
      have hcard_le := Finset.card_le_card hsub
      have hcard_lt : ((Finset.univ : Finset (Fin n)).filter (fun j' => j'.1 < j.1)).card = j.1 := by
        conv_rhs => rw [← Finset.card_range j.1]
        refine Finset.card_bij (fun j' _ => j'.1) ?_ ?_ ?_
        · intro j' hj'; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj').2
        · intro a _ b _ h; exact Fin.ext h
        · intro r hr
          exact ⟨⟨r, by have := Finset.mem_range.mp hr; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩, rfl⟩
      omega
    · intro hi_lt
      have hsub : (Finset.univ : Finset (Fin n)).filter (fun j' => j'.1 ≤ j.1) ⊆
          (Finset.univ : Finset (Fin n)).filter (fun j' => i.1 < c j') := by
        intro j' hj'
        have hle : j'.1 ≤ j.1 := (Finset.mem_filter.mp hj').2
        have hcle := hc_anti j' j hle
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le hi_lt hcle⟩
      have hcard_le := Finset.card_le_card hsub
      have hcard_le_eq : ((Finset.univ : Finset (Fin n)).filter (fun j' => j'.1 ≤ j.1)).card = j.1 + 1 := by
        conv_rhs => rw [← Finset.card_range (j.1 + 1)]
        refine Finset.card_bij (fun j' _ => j'.1) ?_ ?_ ?_
        · intro j' hj'; exact Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (Finset.mem_filter.mp hj').2)
        · intro a _ b _ h; exact Fin.ext h
        · intro r hr
          exact ⟨⟨r, by have := Finset.mem_range.mp hr; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)⟩, rfl⟩
      omega
  have hstep2 : (conjSym n m (conjSym m n M)).1.countP (fun k : Fin (n + 1) => j.1 < k.1) =
      ((Finset.univ : Finset (Fin m)).filter (fun i => i.1 < c j)).card := by
    unfold conjSym
    rw [multiset_countP_coe, List.countP_map]
    have hlist : (List.finRange m).countP
        (fun i : Fin m => decide (j.1 < (conjSym m n M).1.countP (fun r : Fin (m + 1) => i.1 < r.1))) =
        ((Finset.univ : Finset (Fin m)).filter (fun i => i.1 < c j)).card := by
      rw [← multiset_countP_coe, Multiset.countP_eq_card_filter]
      have huniv : (Finset.univ : Finset (Fin m)).val = (List.finRange m : Multiset (Fin m)) := by
        have h : (Finset.univ : Finset (Fin m)) = ⟨List.finRange m, List.nodup_finRange m⟩ := by
          ext i; exact ⟨fun _ => List.mem_finRange i, fun _ => Finset.mem_univ i⟩
        exact congrArg Finset.val h
      rw [← huniv]
      change ((Finset.univ : Finset (Fin m)).filter
          (fun i : Fin m => j.1 < (conjSym m n M).1.countP (fun r : Fin (m + 1) => i.1 < r.1))).card = _
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hstep1 i, hiff i]
    exact hlist
  rw [hstep2]
  change ((Finset.univ : Finset (Fin m)).filter (fun i => i.1 < c j)).card = c j
  conv_rhs => rw [← Finset.card_range (c j)]
  refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
  · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
  · intro a _ b _ h; exact Fin.ext h
  · intro r hr
    have hrc : r < c j := Finset.mem_range.mp hr
    have hcm : c j ≤ m := hc_le j
    exact ⟨⟨r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrc⟩, rfl⟩

private lemma sym_fin_eq_of_countP_gt (m n : ℕ) (M₁ M₂ : Sym (Fin (n + 1)) m)
    (h : ∀ j : Fin n, M₁.1.countP (fun k : Fin (n + 1) => j.1 < k.1) =
      M₂.1.countP (fun k : Fin (n + 1) => j.1 < k.1)) : M₁ = M₂ := by
  have hge : ∀ r : ℕ, r ≤ n + 1 →
      M₁.1.countP (fun k : Fin (n + 1) => r ≤ k.1) =
      M₂.1.countP (fun k : Fin (n + 1) => r ≤ k.1) := by
    intro r hr
    rcases r with _ | r
    · have htr : ∀ S : Multiset (Fin (n + 1)), S.countP (fun _ => True) = S.card := fun S => by
        rw [Multiset.countP_eq_card_filter]; simp
      simp only [Nat.zero_le, htr, M₁.2, M₂.2]
    · by_cases hlt : r < n
      · exact h ⟨r, hlt⟩
      · have heq : r = n := by omega
        rw [heq]
        have h0 : ∀ M : Sym (Fin (n + 1)) m,
            M.1.countP (fun k : Fin (n + 1) => n + 1 ≤ k.1) = 0 := by
          intro M
          rw [Multiset.countP_eq_zero]
          intro k _
          have hk := k.2; omega
        rw [h0 M₁, h0 M₂]
  apply Subtype.ext
  ext k
  have hsplit : ∀ M : Sym (Fin (n + 1)) m,
      M.1.countP (fun x : Fin (n + 1) => k.1 ≤ x.1) =
      M.1.count k + M.1.countP (fun x : Fin (n + 1) => k.1 + 1 ≤ x.1) := by
    intro M
    induction M.1 using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
        simp only [Multiset.countP_cons, Multiset.count_cons]
        by_cases ha : a = k
        · rw [ha]
          have h1 : k.1 ≤ k.1 := le_rfl
          have h2 : ¬ (k.1 + 1 ≤ k.1) := by omega
          simp only [h1, h2, ↓reduceIte, add_zero, ih]
          omega
        · have hne : a.1 ≠ k.1 := fun h => ha (Fin.ext h)
          have hka : k ≠ a := Ne.symm ha
          by_cases hlt : k.1 < a.1
          · have h1 : k.1 ≤ a.1 := le_of_lt hlt
            have h2 : k.1 + 1 ≤ a.1 := hlt
            simp only [hka, h1, h2, ↓reduceIte, add_zero, ih]
            omega
          · have h1 : ¬ (k.1 ≤ a.1) := by omega
            have h2 : ¬ (k.1 + 1 ≤ a.1) := by omega
            simp only [hka, h1, h2, ↓reduceIte, add_zero, ih]
  have hs1 := hsplit M₁
  have hs2 := hsplit M₂
  have h1 := hge k.1 (by omega)
  have h2 := hge (k.1 + 1) k.2
  omega

private lemma conjSym_invol (m n : ℕ) (M : Sym (Fin (n + 1)) m) :
    conjSym n m (conjSym m n M) = M := by
  apply sym_fin_eq_of_countP_gt
  intro j
  exact countP_gt_conjSym m n M j

private lemma hermite_reciprocity (m n : ℕ) :
    compSym m (symWeights 2 n) = compSym n (symWeights 2 m) := by
  rw [compSym_two_eq_fin m n, compSym_two_eq_fin n m]
  refine Finset.sum_bij (fun M _ => conjSym m n M) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro M₁ _ M₂ _ h
    have := congrArg (conjSym n m) h
    rwa [conjSym_invol, conjSym_invol] at this
  · intro N _
    exact ⟨conjSym n m N, Finset.mem_univ _, conjSym_invol n m N⟩
  · intro M _
    rw [conjSym_sum, mul_comm m n]

end HermiteReciprocity

end MO89001Proof

theorem OMA.solution : type_of% @OMA.S_mo_89001.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact MO89001Proof.koszul_relation
  · exact MO89001Proof.degree3_relations
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro d ι _ _ w
      exact MO89001Proof.compSym_add_compExt_two d w
    · intro d n ι₁ ι₂ _ _ _ _ w₁ w₂
      exact MO89001Proof.compSym_coproduct d n w₁ w₂
    · intro d n ι₁ ι₂ _ _ _ _ w₁ w₂
      exact MO89001Proof.compExt_coproduct d n w₁ w₂
    · intro d ι₁ ι₂ _ _ _ _ w₁ w₂
      exact MO89001Proof.cauchy_deg2_laws d w₁ w₂
  · refine ⟨?_, ?_, ?_⟩
    · exact MO89001Proof.adams_comm
    · exact MO89001Proof.noncomm_sym2_ext2
    · exact MO89001Proof.noncomm_sym2_sym3
  · exact MO89001Proof.hermite_reciprocity
