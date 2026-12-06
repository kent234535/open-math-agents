import OMAStatements.S_mo_409036

/-!
# Proof of MathOverflow 409036 (Counting ordered triples of k-subsets with zero total sum)

1. For a finite abelian group `G` and `k : ℕ`, expanding `generating` via `Finset.prod_one_add`
   identifies the coefficient of `t^k` with `∑ A ∈ Finset.univ.powerset.filter (·.card = k),
   AddMonoidAlgebra.single (∑ x ∈ A, x) 1`. Cubing and extracting the coefficient at `0` counts
   ordered triples `(A, B, C)` of `k`-subsets summing to `0`, matching `Nat.card (Triples G k)`.
2. For an infinite abelian group `G`:
   - `Triples G 0` is uniquely inhabited by `(∅, ∅, ∅)`, so its cardinality is `1`.
   - For `k ≥ 1`, `Triples G k` receives a surjection from `(Fin k → G) × (Fin k → G) × (Fin k → G)`
     (giving `#(Triples G k) ≤ #G`) and an injection from `{g : G // g ∉ bad}` for a fixed finite
     `bad : Finset G` (using `insert g F`, `insert (-g - 3 * ∑ F) F`, `insert 0 F`), giving
     `#G ≤ #(Triples G k)`.
-/

namespace OMA.P_mo_409036

open OMA.S_mo_409036
open scoped BigOperators Cardinal

private lemma prod_monomial_single {G : Type} [AddCommGroup G] (A : Finset G) :
    (∏ x ∈ A, Polynomial.monomial 1 (AddMonoidAlgebra.single x (1 : ℕ))) =
      Polynomial.monomial A.card (AddMonoidAlgebra.single (∑ x ∈ A, x) (1 : ℕ)) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, Finset.sum_empty]
    have h1 : AddMonoidAlgebra.single (0 : G) (1 : ℕ) = 1 := rfl
    rw [h1]
    simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Polynomial.monomial_mul_monomial,
      AddMonoidAlgebra.single_mul_single]
    simp [ha, add_comm]

private lemma generating_coeff_eq {G : Type} [AddCommGroup G] [Fintype G] (k : ℕ) :
    (generating (G := G)).coeff k =
      ∑ A ∈ Finset.univ.powerset.filter (fun A : Finset G => A.card = k),
        AddMonoidAlgebra.single (∑ x ∈ A, x) (1 : ℕ) := by
  classical
  have hgen : generating (G := G) =
      ∑ A ∈ (Finset.univ : Finset G).powerset,
        Polynomial.monomial A.card (AddMonoidAlgebra.single (∑ x ∈ A, x) (1 : ℕ)) := by
    unfold generating
    trans ∑ A ∈ (Finset.univ : Finset G).powerset,
        ∏ x ∈ A, Polynomial.monomial 1 (AddMonoidAlgebra.single x (1 : ℕ))
    · exact Finset.prod_one_add (Finset.univ : Finset G)
    · exact Finset.sum_congr rfl fun A _ => prod_monomial_single A
  rw [hgen, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_monomial]
  rw [← Finset.sum_filter]

private lemma finite_part (G : Type) [AddCommGroup G] [Fintype G] (k : ℕ) :
    Nat.card (Triples G k) = (((generating (G := G)).coeff k) ^ 3).coeff 0 := by
  classical
  let S : Finset (Finset G) := Finset.univ.powerset.filter (fun A : Finset G => A.card = k)
  have hc : (generating (G := G)).coeff k =
      ∑ A ∈ S, AddMonoidAlgebra.single (∑ x ∈ A, x) (1 : ℕ) :=
    generating_coeff_eq k
  have hcube : ((generating (G := G)).coeff k) ^ 3 =
      ∑ A ∈ S, ∑ B ∈ S, ∑ C ∈ S,
        AddMonoidAlgebra.single ((∑ x ∈ A, x) + (∑ x ∈ B, x) + (∑ x ∈ C, x)) (1 : ℕ) := by
    rw [hc, pow_three]
    simp_rw [Finset.sum_mul, Finset.mul_sum, AddMonoidAlgebra.single_mul_single]
    simp only [mul_one, add_assoc]
  have hcoeff0 : (((generating (G := G)).coeff k) ^ 3).coeff 0 =
      ∑ p ∈ S ×ˢ S ×ˢ S, if total p = 0 then (1 : ℕ) else 0 := by
    rw [hcube]
    conv_lhs => simp [AddMonoidAlgebra.coeff_sum, Finsupp.single_apply]
    conv_rhs => simp [Finset.sum_product, total]
    refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun C _ => ?_
    by_cases h : (∑ x ∈ A, x) + (∑ x ∈ B, x) + (∑ x ∈ C, x) = 0 <;> simp [h]
  rw [hcoeff0, Finset.sum_boole, Nat.cast_id]
  let Tset := (S ×ˢ S ×ˢ S).filter (fun p => total p = 0)
  have heq : Triples G k ≃ {p // p ∈ Tset} :=
    { toFun := fun ⟨p, hp⟩ => ⟨p, by
        simp only [Tset, S, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset,
          Finset.subset_univ, true_and]
        exact ⟨⟨hp.1, hp.2.1, hp.2.2.1⟩, hp.2.2.2⟩⟩
      invFun := fun ⟨p, hp⟩ => ⟨p, by
        simp only [Tset, S, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset,
          Finset.subset_univ, true_and] at hp
        exact ⟨hp.1.1, hp.1.2.1, hp.1.2.2, hp.2⟩⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe]

private lemma card_arrow_le_of_infinite {G : Type} [Infinite G] (m : ℕ) :
    #(Fin m → G) ≤ #G := by
  induction m with
  | zero =>
    have h1 : #(Fin 0 → G) = 1 := by simp
    rw [h1]
    exact le_trans (by norm_num) (Cardinal.aleph0_le_mk_iff.mpr inferInstance)
  | succ m ih =>
    have heq : (Fin (m + 1) → G) ≃ G × (Fin m → G) :=
      { toFun := fun f => (f 0, fun i => f i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun f => by
          ext i
          refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun ⟨a, f⟩ => by
          ext <;> simp }
    rw [Cardinal.mk_congr heq, Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    have hale : ℵ₀ ≤ #G := Cardinal.aleph0_le_mk_iff.mpr inferInstance
    calc #G * #(Fin m → G)
        ≤ #G * #G := mul_le_mul' (le_refl _) ih
      _ = #G := Cardinal.mul_eq_self hale

private lemma infinite_part (G : Type) [AddCommGroup G] [Infinite G] (k : ℕ) :
    #(Triples G k) = if k = 0 then 1 else #G := by
  classical
  by_cases hk : k = 0
  · subst hk
    rw [if_pos rfl]
    have huniq : Unique (Triples G 0) :=
      { default := ⟨(∅, ∅, ∅), rfl, rfl, rfl, by simp [total]⟩
        uniq := fun ⟨⟨A, B, C⟩, hA, hB, hC, _⟩ => by
          dsimp only at hA hB hC
          rw [Finset.card_eq_zero] at hA hB hC
          subst hA; subst hB; subst hC
          rfl }
    exact Cardinal.mk_eq_one (Triples G 0)
  · rw [if_neg hk]
    have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
    apply le_antisymm
    · let toMaps : Triples G k → (Fin k → G) × (Fin k → G) × (Fin k → G) := fun p =>
        (fun i => ((p.1.1.equivFinOfCardEq p.2.1).symm i).1,
         fun i => ((p.1.2.1.equivFinOfCardEq p.2.2.1).symm i).1,
         fun i => ((p.1.2.2.equivFinOfCardEq p.2.2.2.1).symm i).1)
      have hrecover : ∀ (A : Finset G) (hA : A.card = k),
          Finset.univ.image (fun i => ((A.equivFinOfCardEq hA).symm i).1) = A := by
        intro A hA
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩
          exact ((A.equivFinOfCardEq hA).symm i).2
        · intro hx
          refine ⟨A.equivFinOfCardEq hA ⟨x, hx⟩, ?_⟩
          simp
      have hinj : Function.Injective toMaps := by
        intro ⟨⟨A1, B1, C1⟩, hA1, hB1, hC1, ht1⟩ ⟨⟨A2, B2, C2⟩, hA2, hB2, hC2, ht2⟩ heq
        have h1 := congrArg (fun p => Finset.univ.image p.1) heq
        have h2 := congrArg (fun p => Finset.univ.image p.2.1) heq
        have h3 := congrArg (fun p => Finset.univ.image p.2.2) heq
        dsimp [toMaps] at h1 h2 h3
        rw [hrecover A1 hA1, hrecover A2 hA2] at h1
        rw [hrecover B1 hB1, hrecover B2 hB2] at h2
        rw [hrecover C1 hC1, hrecover C2 hC2] at h3
        subst h1; subst h2; subst h3
        rfl
      have hle_prod := Cardinal.mk_le_of_injective hinj
      simp only [Cardinal.mk_prod, Cardinal.lift_id] at hle_prod
      have hle_k := card_arrow_le_of_infinite (G := G) k
      have hale : ℵ₀ ≤ #G := Cardinal.aleph0_le_mk_iff.mpr inferInstance
      calc #(Triples G k)
          ≤ #(Fin k → G) * (#(Fin k → G) * #(Fin k → G)) := hle_prod
        _ ≤ #G * (#G * #G) := mul_le_mul' hle_k (mul_le_mul' hle_k hle_k)
        _ = #G := by rw [Cardinal.mul_eq_self hale, Cardinal.mul_eq_self hale]
    · let G0 := {x : G // x ≠ 0}
      have hinf0 : Infinite G0 := by
        rw [← not_finite_iff_infinite]
        intro hfin0
        have heq0 : G ≃ G0 ⊕ Unit :=
          { toFun := fun x => if hx : x = 0 then Sum.inr () else Sum.inl ⟨x, hx⟩
            invFun := fun s => match s with | Sum.inl ⟨x, _⟩ => x | Sum.inr () => 0
            left_inv := fun x => by by_cases hx : x = 0 <;> simp [hx]
            right_inv := fun s => by
              cases s with
              | inl x =>
                rcases x with ⟨v, hv⟩
                simp [hv]
              | inr u => cases u; simp }
        have : Finite G := Finite.of_equiv (G0 ⊕ Unit) heq0.symm
        exact not_finite G
      let emb : ℕ ↪ G0 := Infinite.natEmbedding G0
      let F : Finset G := (Finset.range (k - 1)).image (fun i => (emb i).1)
      have hF_inj : Function.Injective (fun i => (emb i).1) :=
        Subtype.val_injective.comp emb.injective
      have hF_card : F.card = k - 1 := by
        dsimp [F]
        rw [Finset.card_image_of_injective _ hF_inj, Finset.card_range]
      have h0F : (0 : G) ∉ F := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
        exact (emb i).2 hi
      let S : G := ∑ x ∈ F, x
      let bad : Finset G := F ∪ F.image (fun y => -y - 3 • S)
      let Good := {g : G // g ∉ bad}
      have hφ : Function.Injective (fun g : Good =>
          (⟨(insert g.1 F, insert (-g.1 - 3 • S) F, insert 0 F), by
            have hgbad : g.1 ∉ bad := g.2
            have hgF : g.1 ∉ F := fun h => hgbad (Finset.mem_union_left _ h)
            have hnegF : -g.1 - 3 • S ∉ F := by
              intro hmem
              apply hgbad
              refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨-g.1 - 3 • S, hmem, ?_⟩)
              abel
            have hA : (insert g.1 F).card = k := by
              rw [Finset.card_insert_of_notMem hgF, hF_card]; omega
            have hB : (insert (-g.1 - 3 • S) F).card = k := by
              rw [Finset.card_insert_of_notMem hnegF, hF_card]; omega
            have hC : (insert (0 : G) F).card = k := by
              rw [Finset.card_insert_of_notMem h0F, hF_card]; omega
            refine ⟨hA, hB, hC, ?_⟩
            dsimp [total]
            rw [Finset.sum_insert hgF, Finset.sum_insert hnegF, Finset.sum_insert h0F]
            change (g.1 + S) + ((-g.1 - 3 • S) + S) + (0 + S) = 0
            abel⟩ : Triples G k)) := by
        intro ⟨g1, hg1⟩ ⟨g2, hg2⟩ heq
        have h1 : insert g1 F = insert g2 F := congrArg (fun p => p.1.1) heq
        have hg1F : g1 ∉ F := fun h => hg1 (Finset.mem_union_left _ h)
        have hmem : g1 ∈ insert g2 F := by rw [← h1]; exact Finset.mem_insert_self _ _
        rcases Finset.mem_insert.mp hmem with rfl | hmemF
        · rfl
        · exact absurd hmemF hg1F
      have hle_good := Cardinal.mk_le_of_injective hφ
      have hgood_eq : #Good = #G := by
        have heq_sum : G ≃ Good ⊕ bad :=
          { toFun := fun g => if h : g ∈ bad then Sum.inr ⟨g, h⟩ else Sum.inl ⟨g, h⟩
            invFun := fun s => match s with | Sum.inl g => g.1 | Sum.inr g => g.1
            left_inv := fun g => by by_cases h : g ∈ bad <;> simp [h]
            right_inv := fun s => by
              cases s with
              | inl g => simp [g.2]
              | inr g => simp [g.2] }
        have hsum_card := Cardinal.mk_congr heq_sum
        rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id] at hsum_card
        apply le_antisymm
        · exact Cardinal.mk_le_of_injective Subtype.val_injective
        · by_contra hlt
          rw [not_le] at hlt
          have hale : ℵ₀ ≤ #G := Cardinal.aleph0_le_mk_iff.mpr inferInstance
          have hfin_bad : #bad < ℵ₀ := Cardinal.lt_aleph0_of_finite _
          have hadd_lt := Cardinal.add_lt_of_lt hale hlt (lt_of_lt_of_le hfin_bad hale)
          rw [← hsum_card] at hadd_lt
          exact lt_irrefl _ hadd_lt
      rw [← hgood_eq]
      exact hle_good

end OMA.P_mo_409036

theorem OMA.solution : type_of% @OMA.S_mo_409036.main :=
  ⟨OMA.P_mo_409036.finite_part, OMA.P_mo_409036.infinite_part⟩
