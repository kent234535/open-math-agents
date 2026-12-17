import OMAStatements.S_mo_278808

namespace OMA.P_mo_278808

open OMA.S_mo_278808

private lemma coeff_sum_single_sum {ι M : Type 0} [DecidableEq ι]
    (t : Finset ι) (e : ι → M) :
    (∑ s ∈ t, AddMonoidAlgebra.single (e s) (1 : ℤ)).coeff.sum (fun _ c => c) = (t.card : ℤ) := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    change ((AddMonoidAlgebra.single (e a) (1 : ℤ)).coeff +
      (∑ s ∈ t, AddMonoidAlgebra.single (e s) (1 : ℤ)).coeff).sum (fun _ c => c) =
      (t.card : ℤ) + 1
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), ih,
      AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index rfl, add_comm]

private lemma two_mul_pairs_card (n : ℕ) :
    2 * ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)).card + n = n ^ 2 := by
  let P := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)
  let Q := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.2 < p.1)
  let D := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 = p.2)
  have hQ : Q.card = P.card := by
    have heq : Q = P.image Prod.swap := by
      ext ⟨i, j⟩
      simp [P, Q, Prod.swap]
    rw [heq, Finset.card_image_of_injective _ Prod.swap_injective]
  have hD : D.card = n := by
    have heq : D = (Finset.univ : Finset (Fin n)).image (fun i => (i, i)) := by
      ext ⟨i, j⟩
      simp [D, eq_comm]
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
      Finset.card_univ, Fintype.card_fin]
  have hPQ : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro p hp hq
    simp only [P, Q, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    exact lt_asymm hp hq
  have hPQD : Disjoint (P ∪ Q) D := by
    rw [Finset.disjoint_left]
    intro p hpq hd
    simp only [P, Q, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hpq hd
    rcases hpq with h | h <;> exact (ne_of_lt h) (by simpa [eq_comm] using hd)
  have hunion : P ∪ Q ∪ D = Finset.univ := by
    ext ⟨i, j⟩
    simp only [P, Q, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases lt_trichotomy i j with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have hcard : (P ∪ Q ∪ D).card = n ^ 2 := by
    rw [hunion, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]
  rw [Finset.card_union_of_disjoint hPQD, Finset.card_union_of_disjoint hPQ, hQ, hD] at hcard
  change 2 * P.card + n = n ^ 2
  omega

private lemma pairsA_card (n : ℕ) : (pairsA n).card = (n + 1).choose 2 := by
  have h1 := two_mul_pairs_card (n + 1)
  have h2 : (n + 1).choose 2 = (n + 1) * n / 2 := Nat.choose_two_right (n + 1)
  have h3 : (n + 1) * n + (n + 1) = (n + 1) ^ 2 := by ring
  change 2 * (pairsA n).card + (n + 1) = (n + 1) ^ 2 at h1
  omega

private lemma prod_X_eq_monomial {α : Type 0} [DecidableEq α] {n : ℕ}
    (T : Finset α) (f : α → Fin (n + 1)) :
    (∏ p ∈ T, (MvPolynomial.X (f p) : MvPolynomial (Fin (n + 1)) ℤ)) =
      MvPolynomial.monomial (∑ p ∈ T, Finsupp.single (f p) 1) (1 : ℤ) := by
  induction T using Finset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | insert a T ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
      MvPolynomial.monomial_mul, mul_one]

private lemma charRhoA_expand (n : ℕ) :
    charRhoA n =
      ∑ S ∈ (pairsA n).powerset,
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (outdegA n S)) (1 : ℤ) := by
  rw [charRhoA, Finset.prod_add]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [prod_X_eq_monomial S Prod.fst, prod_X_eq_monomial (pairsA n \ S) Prod.snd,
    MvPolynomial.monomial_mul, mul_one]
  refine congrArg (fun e => MvPolynomial.monomial e (1 : ℤ)) ?_
  ext i
  change ((∑ p ∈ S, Finsupp.single p.1 (1 : ℕ)) +
    (∑ p ∈ pairsA n \ S, Finsupp.single p.2 (1 : ℕ))) i = outdegA n S i
  simp only [Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply, outdegA]
  simp only [Finset.sum_boole, Nat.cast_id]

private lemma typeA_main (n : ℕ) :
    weylDenomA n * charRhoA n = weylNumRhoA n ∧
    (∀ d : Fin (n + 1) → ℕ,
      MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm d) (charRhoA n) =
        (((pairsA n).powerset.filter (fun S => outdegA n S = d)).card : ℤ)) ∧
    (AddMonoidAlgebra.coeff (charRhoA n)).sum (fun _ c => c) = (2 : ℤ) ^ (n + 1).choose 2 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold weylDenomA charRhoA weylNumRhoA
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => by ring
  · intro d
    rw [charRhoA_expand]
    have hcoeff :
        MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm d)
          (∑ S ∈ (pairsA n).powerset,
            MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (outdegA n S)) (1 : ℤ)) =
        ∑ S ∈ (pairsA n).powerset,
          MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm d)
            (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (outdegA n S)) (1 : ℤ)) := by
      induction (pairsA n).powerset using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, MvPolynomial.coeff_add, ih]
    rw [hcoeff]
    simp only [MvPolynomial.coeff_monomial, Finsupp.equivFunOnFinite.symm.injective.eq_iff,
      Finset.sum_boole]
  · rw [charRhoA_expand]
    have hsum := coeff_sum_single_sum (pairsA n).powerset
      (fun S => Finsupp.equivFunOnFinite.symm (outdegA n S))
    change (AddMonoidAlgebra.coeff (∑ S ∈ (pairsA n).powerset,
      AddMonoidAlgebra.single (Finsupp.equivFunOnFinite.symm (outdegA n S)) (1 : ℤ))).sum
      (fun _ c => c) = (2 : ℤ) ^ (n + 1).choose 2
    rw [hsum, Finset.card_powerset, pairsA_card, Nat.cast_pow, Nat.cast_ofNat]

private lemma stdVec_sub_inj (n : ℕ) :
    Set.InjOn (fun p : Fin n × Fin n => stdVec n p.1 - stdVec n p.2)
      ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)) := by
  intro p hp q hq heq
  simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hp hq
  have h1 := congrFun heq p.1
  have h2 := congrFun heq p.2
  simp only [Pi.sub_apply, stdVec, if_true, if_neg (ne_of_lt hp), if_neg (ne_of_gt hp)] at h1 h2
  have hp1 : p.1 = q.1 := by
    by_contra hne
    simp only [if_neg hne] at h1
    split_ifs at h1 <;> omega
  have hp2 : p.2 = q.2 := by
    by_contra hne
    simp only [if_neg hne] at h2
    split_ifs at h2 <;> omega
  exact Prod.ext hp1 hp2

private lemma stdVec_add_inj (n : ℕ) :
    Set.InjOn (fun p : Fin n × Fin n => stdVec n p.1 + stdVec n p.2)
      ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)) := by
  intro p hp q hq heq
  simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hp hq
  have h1 := congrFun heq p.1
  have h2 := congrFun heq p.2
  simp only [Pi.add_apply, stdVec, if_true, if_neg (ne_of_lt hp), if_neg (ne_of_gt hp)] at h1 h2
  have hmem1 : p.1 = q.1 ∨ p.1 = q.2 := by
    by_contra h
    have hn1 : p.1 ≠ q.1 := fun hc => h (Or.inl hc)
    have hn2 : p.1 ≠ q.2 := fun hc => h (Or.inr hc)
    simp only [if_neg hn1, if_neg hn2] at h1
    omega
  have hmem2 : p.2 = q.1 ∨ p.2 = q.2 := by
    by_contra h
    have hn1 : p.2 ≠ q.1 := fun hc => h (Or.inl hc)
    have hn2 : p.2 ≠ q.2 := fun hc => h (Or.inr hc)
    simp only [if_neg hn1, if_neg hn2] at h2
    omega
  rcases hmem1 with h1' | h1' <;> rcases hmem2 with h2' | h2'
  · exfalso; exact (ne_of_lt hp) (h1'.trans h2'.symm)
  · exact Prod.ext h1' h2'
  · exfalso; rw [h1', h2'] at hp; exact lt_asymm hp hq
  · exfalso; exact (ne_of_lt hp) (h1'.trans h2'.symm)

private lemma two_smul_stdVec_inj (n : ℕ) :
    Function.Injective (fun i : Fin n => (2 : ℤ) • stdVec n i) := by
  intro i j heq
  have h := congrFun heq i
  simp only [Pi.smul_apply, smul_eq_mul, stdVec, if_true] at h
  by_contra hne
  simp only [if_neg hne] at h
  omega

private lemma posRootsC_disj12 (n : ℕ) :
    let pairs := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)
    Disjoint (pairs.image (fun p => stdVec n p.1 - stdVec n p.2))
      (pairs.image (fun p => stdVec n p.1 + stdVec n p.2)) := by
  intro pairs
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  rcases Finset.mem_image.mp hv1 with ⟨p, hp, rfl⟩
  rcases Finset.mem_image.mp hv2 with ⟨q, _, hq⟩
  simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  have h := congrFun hq p.2
  simp only [Pi.sub_apply, Pi.add_apply, stdVec, if_true, if_neg (ne_of_gt hp)] at h
  split_ifs at h <;> omega

private lemma posRootsC_disj123 (n : ℕ) :
    let pairs := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)
    Disjoint ((pairs.image (fun p => stdVec n p.1 - stdVec n p.2)) ∪
        (pairs.image (fun p => stdVec n p.1 + stdVec n p.2)))
      ((Finset.univ : Finset (Fin n)).image (fun i => (2 : ℤ) • stdVec n i)) := by
  intro pairs
  rw [Finset.disjoint_left]
  intro v hv12 hv3
  rcases Finset.mem_image.mp hv3 with ⟨i, _, rfl⟩
  rcases Finset.mem_union.mp hv12 with hv1 | hv2
  · rcases Finset.mem_image.mp hv1 with ⟨p, hp, hpeq⟩
    simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have h := congrFun hpeq i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, stdVec, if_true] at h
    split_ifs at h <;> omega
  · rcases Finset.mem_image.mp hv2 with ⟨p, hp, hpeq⟩
    simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have h := congrFun hpeq i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdVec, if_true] at h
    have hne : p.1 ≠ p.2 := ne_of_lt hp
    split_ifs at h with h1 h2
    · exact absurd (h1.symm.trans h2) hne
    · omega
    · omega
    · omega

private lemma posRootsC_card (n : ℕ) : (posRootsC n).card = n ^ 2 := by
  unfold posRootsC
  dsimp only
  rw [Finset.card_union_of_disjoint (posRootsC_disj123 n),
    Finset.card_union_of_disjoint (posRootsC_disj12 n),
    Finset.card_image_of_injOn (stdVec_sub_inj n),
    Finset.card_image_of_injOn (stdVec_add_inj n),
    Finset.card_image_of_injective _ (two_smul_stdVec_inj n),
    Finset.card_univ, Fintype.card_fin]
  have h := two_mul_pairs_card n
  omega

private lemma two_smul_rhoC (n : ℕ) : 2 • rhoC n = ∑ α ∈ posRootsC n, α := by
  unfold posRootsC
  dsimp only
  rw [Finset.sum_union (posRootsC_disj123 n),
    Finset.sum_union (posRootsC_disj12 n),
    Finset.sum_image (stdVec_sub_inj n),
    Finset.sum_image (stdVec_add_inj n),
    Finset.sum_image (fun i _ j _ h => two_smul_stdVec_inj n h)]
  ext k
  simp only [Pi.smul_apply, Pi.add_apply, Finset.sum_apply, Pi.sub_apply]
  rw [← Finset.sum_add_distrib]
  have hpair :
      (∑ x ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
        (stdVec n x.1 k - stdVec n x.2 k + (stdVec n x.1 k + stdVec n x.2 k))) =
      2 * (((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)).filter
        (fun p => p.1 = k)).card := by
    have h1 :
        (∑ x ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
          (stdVec n x.1 k - stdVec n x.2 k + (stdVec n x.1 k + stdVec n x.2 k))) =
        ∑ x ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
          2 * stdVec n x.1 k := by
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [h1, ← Finset.mul_sum]
    congr 1
    simp only [stdVec, Finset.sum_boole, eq_comm]
  have hfilt :
      (((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)).filter
        (fun p => p.1 = k)).card = n - 1 - (k : ℕ) := by
    have hbij :
        (((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)).filter
          (fun p => p.1 = k)).card =
        ((Finset.univ : Finset (Fin n)).filter (fun j => k < j)).card := by
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        rw [← hp.2]
        exact hp.1
      · intro p hp q hq heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
        exact Prod.ext (hp.2.trans hq.2.symm) heq
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨(k, j), by simp [hj], rfl⟩
    rw [hbij]
    have hIoo :
        ((Finset.univ : Finset (Fin n)).filter (fun j => k < j)).card =
        (Finset.Ioo (k : ℕ) n).card := by
      refine Finset.card_bij (fun j _ => (j : ℕ)) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_Ioo.mpr ⟨hj, j.2⟩
      · intro a _ b _ heq
        exact Fin.ext heq
      · intro m hm
        rcases Finset.mem_Ioo.mp hm with ⟨hm1, hm2⟩
        refine ⟨⟨m, hm2⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hm1
    rw [hIoo, Nat.card_Ioo]
    omega
  have hdiag : (∑ x : Fin n, (2 : ℤ) • stdVec n x k) = 2 := by
    rw [Finset.sum_eq_single k]
    · simp [stdVec]
    · intro j _ hj
      simp [stdVec, Ne.symm hj]
    · intro hmem
      exact absurd (Finset.mem_univ k) hmem
  rw [hpair, hfilt, hdiag, rhoC, nsmul_eq_mul]
  have hk : (k : ℕ) < n := k.2
  omega

private lemma prod_single_neg (n : ℕ) (S : Finset (Fin n → ℤ)) :
    (∏ α ∈ S, AddMonoidAlgebra.single (-α) (1 : ℤ)) =
      AddMonoidAlgebra.single (-(∑ α ∈ S, α)) (1 : ℤ) := by
  induction S using Finset.induction_on with
  | empty => simp [AddMonoidAlgebra.one_def]
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, AddMonoidAlgebra.single_mul_single,
      mul_one, neg_add]

private lemma charRhoC_expand (n : ℕ) :
    charRhoC n =
      ∑ S ∈ (posRootsC n).powerset,
        AddMonoidAlgebra.single (rhoC n - ∑ α ∈ S, α) (1 : ℤ) := by
  rw [charRhoC]
  have hcomm :
      (∏ α ∈ posRootsC n, (1 + AddMonoidAlgebra.single (-α) (1 : ℤ))) =
      ∏ α ∈ posRootsC n, (AddMonoidAlgebra.single (-α) (1 : ℤ) + 1) := by
    refine Finset.prod_congr rfl fun _ _ => add_comm _ _
  rw [hcomm, Finset.prod_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.prod_const_one, mul_one, prod_single_neg, AddMonoidAlgebra.single_mul_single,
    mul_one, sub_eq_add_neg]

private lemma typeC_main (n : ℕ) :
    2 • rhoC n = ∑ α ∈ posRootsC n, α ∧
    (posRootsC n).card = n ^ 2 ∧
    weylDenomC n * charRhoC n = weylNumRhoC n ∧
    (∀ μ : Fin n → ℤ,
      (charRhoC n).coeff μ =
        (((posRootsC n).powerset.filter (fun S => rhoC n - ∑ α ∈ S, α = μ)).card : ℤ)) ∧
    (charRhoC n).coeff.sum (fun _ c => c) = (2 : ℤ) ^ (n ^ 2) := by
  refine ⟨two_smul_rhoC n, posRootsC_card n, ?_, ?_, ?_⟩
  · unfold weylDenomC charRhoC weylNumRhoC
    rw [mul_mul_mul_comm, AddMonoidAlgebra.single_mul_single, mul_one, ← two_smul ℕ (rhoC n),
      ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun α _ => ?_
    have hsq : AddMonoidAlgebra.single (-α) (1 : ℤ) * AddMonoidAlgebra.single (-α) (1 : ℤ) =
        AddMonoidAlgebra.single (-(2 • α)) (1 : ℤ) := by
      rw [AddMonoidAlgebra.single_mul_single, mul_one, ← neg_add, two_smul]
    calc
      (1 - AddMonoidAlgebra.single (-α) (1 : ℤ)) * (1 + AddMonoidAlgebra.single (-α) (1 : ℤ))
          = 1 - AddMonoidAlgebra.single (-α) (1 : ℤ) * AddMonoidAlgebra.single (-α) (1 : ℤ) := by
            ring
      _ = 1 - AddMonoidAlgebra.single (-(2 • α)) (1 : ℤ) := by rw [hsq]
  · intro μ
    rw [charRhoC_expand]
    have hcoeff :
        (∑ S ∈ (posRootsC n).powerset,
          AddMonoidAlgebra.single (rhoC n - ∑ α ∈ S, α) (1 : ℤ)).coeff μ =
        ∑ S ∈ (posRootsC n).powerset,
          (AddMonoidAlgebra.single (rhoC n - ∑ α ∈ S, α) (1 : ℤ)).coeff μ := by
      have hmap :
          (∑ S ∈ (posRootsC n).powerset,
            AddMonoidAlgebra.single (rhoC n - ∑ α ∈ S, α) (1 : ℤ)).coeff =
          ∑ S ∈ (posRootsC n).powerset,
            (AddMonoidAlgebra.single (rhoC n - ∑ α ∈ S, α) (1 : ℤ)).coeff := by
        induction (posRootsC n).powerset using Finset.induction_on with
        | empty => rfl
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact congrArg ((AddMonoidAlgebra.single (rhoC n - ∑ α ∈ a, α) (1 : ℤ)).coeff + ·) ih
      rw [hmap, Finsupp.finsetSum_apply]
    rw [hcoeff]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finset.sum_boole]
  · rw [charRhoC_expand, coeff_sum_single_sum, Finset.card_powerset, posRootsC_card,
      Nat.cast_pow, Nat.cast_ofNat]

end OMA.P_mo_278808

theorem OMA.solution : type_of% @OMA.S_mo_278808.main :=
  ⟨OMA.P_mo_278808.typeA_main, OMA.P_mo_278808.typeC_main⟩
