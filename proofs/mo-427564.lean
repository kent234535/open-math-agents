import OMAStatements.S_mo_427564

open OMA.S_mo_427564

namespace MO427564Proof

section Helpers

private lemma sum_finsupp_single_apply {α β M : Type*} [DecidableEq α] [DecidableEq β]
    [AddCommMonoid M] (g : α → β) (hg : Function.Injective g) (c : α →₀ M) (a₀ : α) :
    (c.sum fun a k => Finsupp.single (g a) k) (g a₀) = c a₀ := by
  rw [Finsupp.sum_apply, Finsupp.sum, Finset.sum_eq_single a₀]
  · simp
  · intro a _ ha
    simp [hg.ne ha]
  · intro ha0
    simp [Finsupp.notMem_support_iff.mp ha0]

private lemma cubicalMap_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : ContinuousMap X Y) {n : ℕ} (c : CubicalChain X n) :
    cubicalMap f c = c.sum fun σ k => Finsupp.single ⟨f ∘ σ.1, f.continuous.comp σ.2⟩ k := rfl

private lemma sLast_apply {X : Type*} [TopologicalSpace X] {n : ℕ} (c : CubicalChain X n) :
    sLast c = c.sum fun σ k =>
      Finsupp.single
        ⟨fun t => σ.1 (t ∘ Fin.castSucc),
          σ.2.comp (continuous_pi fun j => continuous_apply j.castSucc)⟩ k := rfl

private lemma cubicalBoundary_apply {X : Type*} [TopologicalSpace X] {n : ℕ}
    (c : CubicalChain X (n + 1)) :
    cubicalBoundary c = c.sum fun σ k =>
      k • ∑ i : Fin (n + 1), ((-1 : ℤ) ^ (i : ℕ)) •
        (Finsupp.single (faceCube i 0 σ) (1 : ℤ) - Finsupp.single (faceCube i 1 σ) (1 : ℤ)) := rfl

private lemma cubicalPrism_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (H : ContinuousMap (unitInterval × X) Y) {n : ℕ} (c : CubicalChain X n) :
    cubicalPrism H c = c.sum fun σ k =>
      Finsupp.single
        ⟨fun t => H (t 0, σ.1 (t ∘ Fin.succ)),
          H.continuous.comp
            ((continuous_apply 0).prodMk (σ.2.comp (continuous_pi fun j => continuous_apply j.succ)))⟩
        k := rfl

private lemma cubicalMap_single {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : ContinuousMap X Y) {n : ℕ} (σ : SingularCube X n) (k : ℤ) :
    cubicalMap f (Finsupp.single σ k) =
      Finsupp.single ⟨f ∘ σ.1, f.continuous.comp σ.2⟩ k := by
  classical
  rw [cubicalMap_apply, Finsupp.sum_single_index (by simp)]

private lemma cubicalBoundary_single {X : Type*} [TopologicalSpace X] {n : ℕ}
    (σ : SingularCube X (n + 1)) (k : ℤ) :
    cubicalBoundary (Finsupp.single σ k) =
      k • ∑ i : Fin (n + 1), ((-1 : ℤ) ^ (i : ℕ)) •
        (Finsupp.single (faceCube i 0 σ) (1 : ℤ) - Finsupp.single (faceCube i 1 σ) (1 : ℤ)) := by
  classical
  rw [cubicalBoundary_apply, Finsupp.sum_single_index (by simp)]

private lemma cubicalPrism_single {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (H : ContinuousMap (unitInterval × X) Y) {n : ℕ} (σ : SingularCube X n) (k : ℤ) :
    cubicalPrism H (Finsupp.single σ k) =
      Finsupp.single
        ⟨fun t => H (t 0, σ.1 (t ∘ Fin.succ)),
          H.continuous.comp
            ((continuous_apply 0).prodMk (σ.2.comp (continuous_pi fun j => continuous_apply j.succ)))⟩
        k := by
  classical
  rw [cubicalPrism_apply, Finsupp.sum_single_index (by simp)]

private lemma sLast_single {X : Type*} [TopologicalSpace X] {n : ℕ}
    (σ : SingularCube X n) (k : ℤ) :
    sLast (Finsupp.single σ k) =
      Finsupp.single
        ⟨fun t => σ.1 (t ∘ Fin.castSucc),
          σ.2.comp (continuous_pi fun j => continuous_apply j.castSucc)⟩
        k := by
  classical
  rw [sLast_apply, Finsupp.sum_single_index (by simp)]

private lemma fin_sum_univ_succ {n : ℕ} {V : Type*} [AddCommMonoid V] (f : Fin (n + 1) → V) :
    ∑ i : Fin (n + 1), f i = f 0 + ∑ i : Fin n, f i.succ := by
  have h1 : (Finset.univ : Finset (Fin (n + 1))) =
      insert 0 (Finset.univ.map ⟨Fin.succ, Fin.succ_injective n⟩) := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk,
      true_and, true_iff]
    refine Fin.cases (Or.inl rfl) (fun m => Or.inr ⟨m, rfl⟩) k
  have h0 : (0 : Fin (n + 1)) ∉ Finset.univ.map ⟨Fin.succ, Fin.succ_injective n⟩ := by
    simp
  rw [h1, Finset.sum_insert h0, Finset.sum_map]
  rfl

private lemma addSubgroup_sum_mem {G ι : Type*} [AddCommGroup G] (H : AddSubgroup G)
    (s : Finset ι) (f : ι → G) (hf : ∀ i ∈ s, f i ∈ H) : (∑ i ∈ s, f i) ∈ H := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [H.zero_mem]
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact H.add_mem (hf a (Finset.mem_insert_self a t))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma fin_sum_univ_one {V : Type*} [AddCommMonoid V] (f : Fin 1 → V) :
    ∑ i : Fin 1, f i = f 0 := by
  have h : (Finset.univ : Finset (Fin 1)) = {0} := by
    ext i; simp [Subsingleton.elim i 0]
  rw [h, Finset.sum_singleton]

private lemma fin_sum_univ_castSucc {n : ℕ} {V : Type*} [AddCommMonoid V] (f : Fin (n + 1) → V) :
    ∑ i : Fin (n + 1), f i = (∑ i : Fin n, f i.castSucc) + f (Fin.last n) := by
  have h1 : (Finset.univ : Finset (Fin (n + 1))) =
      insert (Fin.last n) (Finset.univ.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩) := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk,
      true_and, true_iff]
    refine Fin.lastCases (Or.inl rfl) (fun m => Or.inr ⟨m, rfl⟩) k
  have hlast : Fin.last n ∉ Finset.univ.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ := by
    simp [Fin.castSucc_ne_last]
  rw [h1, Finset.sum_insert hlast, Finset.sum_map, add_comm]
  rfl

private lemma insertCoord_self {n : ℕ} (i : Fin (n + 1)) (b : unitInterval)
    (t : Fin n → unitInterval) : insertCoord i b t i = b := by
  dsimp [insertCoord]; rw [dif_pos rfl]

private lemma insertCoord_lt {n : ℕ} (i k : Fin (n + 1)) (h : k.1 < i.1) (b : unitInterval)
    (t : Fin n → unitInterval) : insertCoord i b t k = t ⟨k.1, by omega⟩ := by
  have hne : k ≠ i := fun heq => by subst heq; omega
  dsimp [insertCoord]; rw [dif_neg hne, dif_pos h]

private lemma insertCoord_gt {n : ℕ} (i k : Fin (n + 1)) (h : i.1 < k.1) (b : unitInterval)
    (t : Fin n → unitInterval) : insertCoord i b t k = t ⟨k.1 - 1, by omega⟩ := by
  have hne : k ≠ i := fun heq => by subst heq; omega
  have hnlt : ¬ (k.1 < i.1) := by omega
  dsimp [insertCoord]; rw [dif_neg hne, dif_neg hnlt]

private lemma zsmul_sum {ι V : Type*} [AddCommGroup V]
    (s : Finset ι) (z : ℤ) (f : ι → V) :
    z • ∑ i ∈ s, f i = ∑ i ∈ s, z • f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, smul_add, ih]

private lemma neg_one_pow_add_pred {a b : ℕ} (h : b < a) :
    ((-1 : ℤ) ^ (a + b)) = - ((-1 : ℤ) ^ (b + (a - 1))) := by
  have heq : a + b = (b + (a - 1)) + 1 := by omega
  rw [heq, pow_succ, mul_neg_one]

end Helpers

section BoundarySquared

private lemma insertCoord_insertCoord_lt {n : ℕ} (j : Fin (n + 2)) (i : Fin (n + 1))
    (h : i.1 < j.1) (b₁ b₂ : unitInterval) (t : Fin n → unitInterval) :
    insertCoord j b₁ (insertCoord i b₂ t) =
      insertCoord i.castSucc b₂ (insertCoord (j.pred (by intro hj; subst hj; simp at h)) b₁ t) := by
  funext k
  have hj0 : j ≠ 0 := by intro hj; subst hj; simp at h
  by_cases hkj : k = j
  · subst k
    have hgt : i.castSucc.1 < j.1 := by simp [Fin.val_castSucc, h]
    rw [insertCoord_self, insertCoord_gt i.castSucc j hgt]
    have hpred : (⟨j.1 - 1, by omega⟩ : Fin (n + 1)) = j.pred hj0 := by
      ext; simp [Fin.val_pred]
    rw [hpred, insertCoord_self]
  · by_cases hki : k = i.castSucc
    · subst k
      have hklt : i.castSucc.1 < j.1 := by simp [Fin.val_castSucc, h]
      rw [insertCoord_lt j i.castSucc hklt, insertCoord_self]
      have hieq : (⟨i.castSucc.1, by omega⟩ : Fin (n + 1)) = i := by
        ext; simp [Fin.val_castSucc]
      rw [hieq, insertCoord_self]
    · have hkj_val : k.1 ≠ j.1 := fun heq => hkj (Fin.ext heq)
      have hki_val : k.1 ≠ i.1 := fun heq => hki (Fin.ext (by simp [Fin.val_castSucc, heq]))
      by_cases h1 : k.1 < i.1
      · have h1' : k.1 < j.1 := by omega
        have h1'' : k.1 < i.castSucc.1 := by simp [Fin.val_castSucc, h1]
        rw [insertCoord_lt j k h1', insertCoord_lt i.castSucc k h1'']
        rw [insertCoord_lt i _ h1, insertCoord_lt (j.pred hj0) _ (by simp [Fin.val_pred]; omega)]
      · have hki_gt : i.1 < k.1 := by omega
        have h1'' : i.castSucc.1 < k.1 := by simp [Fin.val_castSucc]; omega
        rw [insertCoord_gt i.castSucc k h1'']
        by_cases h2 : k.1 < j.1
        · rw [insertCoord_lt j k h2]
          rw [insertCoord_gt i _ hki_gt,
            insertCoord_lt (j.pred hj0) _ (by simp [Fin.val_pred]; omega)]
        · have hkj_gt : j.1 < k.1 := by omega
          rw [insertCoord_gt j k hkj_gt]
          rw [insertCoord_gt i _ (by simp; omega),
            insertCoord_gt (j.pred hj0) _ (by simp [Fin.val_pred]; omega)]

private lemma faceCube_faceCube_lt {X : Type*} [TopologicalSpace X] {n : ℕ}
    (j : Fin (n + 2)) (i : Fin (n + 1)) (h : i.1 < j.1)
    (b₁ b₂ : unitInterval) (σ : SingularCube X (n + 2)) :
    faceCube i b₂ (faceCube j b₁ σ) =
      faceCube (j.pred (by intro hj; subst hj; simp at h)) b₁ (faceCube i.castSucc b₂ σ) := by
  apply Subtype.ext
  funext t
  exact congrArg σ.1 (insertCoord_insertCoord_lt j i h b₁ b₂ t)

private lemma cubicalBoundary_cubicalBoundary {X : Type*} [TopologicalSpace X] {n : ℕ}
    (c : CubicalChain X (n + 2)) :
    cubicalBoundary (cubicalBoundary c) = 0 := by
  classical
  induction c using Finsupp.induction with
  | zero => simp
  | single_add σ k c _ _ ih =>
      rw [map_add, map_add, ih, add_zero]
      rw [cubicalBoundary_single, map_zsmul, map_sum]
      suffices hsingle :
          ∑ j : Fin (n + 2), ((-1 : ℤ) ^ (j : ℕ)) •
            cubicalBoundary (Finsupp.single (faceCube j 0 σ) (1 : ℤ) -
              Finsupp.single (faceCube j 1 σ) (1 : ℤ)) = 0 by
        have hstep :
            ∑ x : Fin (n + 2), cubicalBoundary (((-1 : ℤ) ^ (x : ℕ)) •
              (Finsupp.single (faceCube x 0 σ) (1 : ℤ) - Finsupp.single (faceCube x 1 σ) (1 : ℤ))) = 0 := by
          convert hsingle using 2 with j
          rw [map_zsmul]
        rw [hstep, smul_zero]
      have hterm : ∀ j : Fin (n + 2),
          ((-1 : ℤ) ^ (j : ℕ)) •
            cubicalBoundary (Finsupp.single (faceCube j 0 σ) (1 : ℤ) -
              Finsupp.single (faceCube j 1 σ) (1 : ℤ)) =
          ∑ i : Fin (n + 1), ((-1 : ℤ) ^ (j.1 + i.1)) •
            ((Finsupp.single (faceCube i 0 (faceCube j 0 σ)) (1 : ℤ) -
              Finsupp.single (faceCube i 1 (faceCube j 0 σ)) (1 : ℤ)) -
             (Finsupp.single (faceCube i 0 (faceCube j 1 σ)) (1 : ℤ) -
              Finsupp.single (faceCube i 1 (faceCube j 1 σ)) (1 : ℤ))) := by
        intro j
        rw [map_sub, cubicalBoundary_single, cubicalBoundary_single, one_smul, one_smul]
        rw [← Finset.sum_sub_distrib, zsmul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← smul_sub, smul_smul, ← pow_add]
      simp_rw [hterm]
      set T : Fin (n + 2) × Fin (n + 1) → CubicalChain X n := fun ji =>
        ((-1 : ℤ) ^ (ji.1.1 + ji.2.1)) •
          ((Finsupp.single (faceCube ji.2 0 (faceCube ji.1 0 σ)) (1 : ℤ) -
            Finsupp.single (faceCube ji.2 1 (faceCube ji.1 0 σ)) (1 : ℤ)) -
           (Finsupp.single (faceCube ji.2 0 (faceCube ji.1 1 σ)) (1 : ℤ) -
            Finsupp.single (faceCube ji.2 1 (faceCube ji.1 1 σ)) (1 : ℤ)))
      have huniv : (Finset.univ : Finset (Fin (n + 2) × Fin (n + 1))) =
          Finset.univ ×ˢ Finset.univ := by
        ext ⟨a, b⟩; simp
      have hprod : (∑ j : Fin (n + 2), ∑ i : Fin (n + 1), T (j, i)) =
          ∑ ji : Fin (n + 2) × Fin (n + 1), T ji := by
        rw [huniv, Finset.sum_product]
      rw [hprod]
      set S₁ : Finset (Fin (n + 2) × Fin (n + 1)) :=
        Finset.univ.filter (fun ji => ji.2.1 < ji.1.1)
      set S₂ : Finset (Fin (n + 2) × Fin (n + 1)) :=
        Finset.univ.filter (fun ji => ¬ (ji.2.1 < ji.1.1))
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ji => ji.2.1 < ji.1.1) T]
      change (∑ ji ∈ S₁, T ji) + (∑ ji ∈ S₂, T ji) = 0
      have hpair : ∑ ji ∈ S₁, T ji = - ∑ ji ∈ S₂, T ji := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_bij
          (fun ji hji => (ji.2.castSucc,
            ji.1.pred (by
              have hlt : ji.2.1 < ji.1.1 := (Finset.mem_filter.mp hji).2
              intro hj; have := congrArg Fin.val hj; simp only [Fin.val_zero] at this; omega)))
          ?_ ?_ ?_ ?_
        · intro ji hji
          have hlt : ji.2.1 < ji.1.1 := (Finset.mem_filter.mp hji).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simp only [Fin.val_castSucc, Fin.val_pred]
          omega
        · intro a ha b hb hab
          have ha_lt : a.2.1 < a.1.1 := (Finset.mem_filter.mp ha).2
          have hb_lt : b.2.1 < b.1.1 := (Finset.mem_filter.mp hb).2
          have h1 : a.2 = b.2 := by
            have := congrArg (fun p => p.1.1) hab
            simp only [Fin.val_castSucc] at this
            exact Fin.ext this
          have h2 : a.1 = b.1 := by
            have := congrArg (fun p => p.2.1) hab
            simp only [Fin.val_pred] at this
            exact Fin.ext (by omega)
          exact Prod.ext h2 h1
        · intro p hp
          have hp_le : p.1.1 ≤ p.2.1 := by
            have := (Finset.mem_filter.mp hp).2
            omega
          refine ⟨(p.2.succ, ⟨p.1.1, by omega⟩), ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            simp [Fin.val_succ]
            omega
          · exact Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp))
        · intro ji hji
          have hlt : ji.2.1 < ji.1.1 := (Finset.mem_filter.mp hji).2
          dsimp [T]
          rw [faceCube_faceCube_lt ji.1 ji.2 hlt 0 0 σ,
              faceCube_faceCube_lt ji.1 ji.2 hlt 0 1 σ,
              faceCube_faceCube_lt ji.1 ji.2 hlt 1 0 σ,
              faceCube_faceCube_lt ji.1 ji.2 hlt 1 1 σ]
          rw [neg_one_pow_add_pred hlt, neg_smul]
          abel_nf
      rw [hpair, neg_add_cancel]

end BoundarySquared

section PointAndDegenerate

private lemma punit_cubicalBoundary_zero (n : ℕ) (c : CubicalChain PUnit (n + 1)) :
    cubicalBoundary c = 0 := by
  classical
  induction c using Finsupp.induction with
  | zero => simp
  | single_add σ k c _ _ ih =>
      rw [map_add, ih, add_zero, cubicalBoundary_single]
      have heq : ∀ i : Fin (n + 1), faceCube i 0 σ = faceCube i 1 σ := by
        intro i; apply Subtype.ext; funext t; rfl
      simp [heq]

private noncomputable def punit_chain_equiv (n : ℕ) : CubicalChain PUnit n ≃+ ℤ where
  toFun c := c ⟨fun _ => PUnit.unit, continuous_const⟩
  invFun k := Finsupp.single ⟨fun _ => PUnit.unit, continuous_const⟩ k
  left_inv c := by
    ext σ
    have hσ : σ = ⟨fun _ => PUnit.unit, continuous_const⟩ := by
      apply Subtype.ext; funext t; rfl
    subst hσ
    simp
  right_inv k := by simp
  map_add' a b := by simp

private lemma faceCube_isDegenerate {X : Type*} [TopologicalSpace X] {n : ℕ}
    (σ : SingularCube X (n + 1)) (i₀ : Fin (n + 1))
    (hdeg : ∀ t s : Fin (n + 1) → unitInterval, (∀ j ≠ i₀, t j = s j) → σ.1 t = σ.1 s)
    (i : Fin (n + 1)) (hne : i ≠ i₀) (b : unitInterval) :
    IsDegenerate (faceCube i b σ) := by
  have hne_val : i.1 ≠ i₀.1 := fun h => hne (Fin.ext h)
  by_cases hlt : i₀.1 < i.1
  · refine ⟨⟨i₀.1, by omega⟩, fun t s hts => ?_⟩
    apply hdeg
    intro j hj
    dsimp [insertCoord]
    split_ifs with h1 h2
    · rfl
    · exact hts ⟨j.1, by omega⟩ (fun heq => hj (Fin.ext (by simpa using congrArg Fin.val heq)))
    · exact hts ⟨j.1 - 1, by
        have : j.1 ≠ i.1 := fun heq => h1 (Fin.ext heq)
        omega⟩ (fun heq => by
        have := congrArg Fin.val heq
        simp at this
        omega)
  · have hgt : i.1 < i₀.1 := by omega
    refine ⟨⟨i₀.1 - 1, by omega⟩, fun t s hts => ?_⟩
    apply hdeg
    intro j hj
    dsimp [insertCoord]
    split_ifs with h1 h2
    · rfl
    · exact hts ⟨j.1, by omega⟩ (fun heq => by
        have := congrArg Fin.val heq
        simp at this
        omega)
    · exact hts ⟨j.1 - 1, by
        have : j.1 ≠ i.1 := fun heq => h1 (Fin.ext heq)
        omega⟩ (fun heq => by
        have := congrArg Fin.val heq
        simp at this
        apply hj; ext; omega)

private lemma cubicalBoundary_mem_degenerate {X : Type*} [TopologicalSpace X] {n : ℕ}
    (c : CubicalChain X (n + 1)) (hc : c ∈ DegenerateSubgroup X (n + 1)) :
    cubicalBoundary c ∈ DegenerateSubgroup X n := by
  classical
  refine AddSubgroup.closure_induction
    (p := fun x _ => cubicalBoundary x ∈ DegenerateSubgroup X n)
    ?_ ?_ ?_ ?_ hc
  · rintro _ ⟨σ, ⟨i₀, hdeg⟩, rfl⟩
    rw [cubicalBoundary_single, one_smul]
    refine addSubgroup_sum_mem (DegenerateSubgroup X n) Finset.univ _ fun i _ => ?_
    refine AddSubgroup.zsmul_mem _ ?_ _
    by_cases heq : i = i₀
    · subst heq
      have hface : faceCube i 0 σ = faceCube i 1 σ := by
        apply Subtype.ext; funext t
        apply hdeg
        intro j hj
        dsimp [insertCoord]
        rw [dif_neg hj, dif_neg hj]
      rw [hface, sub_self]
      exact AddSubgroup.zero_mem _
    · refine AddSubgroup.sub_mem _ ?_ ?_
      · exact AddSubgroup.subset_closure ⟨faceCube i 0 σ, faceCube_isDegenerate σ i₀ hdeg i heq 0, rfl⟩
      · exact AddSubgroup.subset_closure ⟨faceCube i 1 σ, faceCube_isDegenerate σ i₀ hdeg i heq 1, rfl⟩
  · simp
  · intro x y _ _ hx hy
    rw [map_add]
    exact AddSubgroup.add_mem _ hx hy
  · intro x _ hx
    rw [map_neg]
    exact AddSubgroup.neg_mem _ hx

private lemma punit_degenerate_succ (n : ℕ) : DegenerateSubgroup PUnit (n + 1) = ⊤ := by
  rw [eq_top_iff]
  intro c _
  have hc : c = c ⟨fun _ => PUnit.unit, continuous_const⟩ •
      Finsupp.single ⟨fun _ => PUnit.unit, continuous_const⟩ (1 : ℤ) := by
    ext σ
    have hσ : σ = ⟨fun _ => PUnit.unit, continuous_const⟩ := by
      apply Subtype.ext; funext t; rfl
    subst hσ
    simp
  rw [hc]
  refine AddSubgroup.zsmul_mem _ ?_ _
  refine AddSubgroup.subset_closure ⟨⟨fun _ => PUnit.unit, continuous_const⟩, ?_, rfl⟩
  exact ⟨0, fun _ _ _ => rfl⟩

private lemma punit_degenerate_zero : DegenerateSubgroup PUnit 0 = ⊥ := by
  have hempty : { c : CubicalChain PUnit 0 |
      ∃ σ : SingularCube PUnit 0, IsDegenerate σ ∧ c = Finsupp.single σ (1 : ℤ) } = ∅ := by
    ext c
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨σ, ⟨i, _⟩, _⟩
    exact Fin.elim0 i
  rw [DegenerateSubgroup, hempty, AddSubgroup.closure_empty]

end PointAndDegenerate

section AxiomsAndSuspension

private lemma faceCube_cubicalMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : ContinuousMap X Y) {n : ℕ} (i : Fin (n + 1)) (b : unitInterval)
    (σ : SingularCube X (n + 1)) :
    faceCube i b ⟨f ∘ σ.1, f.continuous.comp σ.2⟩ =
      ⟨f ∘ (faceCube i b σ).1, f.continuous.comp (faceCube i b σ).2⟩ := rfl

private lemma cubicalBoundary_cubicalMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : ContinuousMap X Y) (n : ℕ) (c : CubicalChain X (n + 1)) :
    cubicalBoundary (cubicalMap f c) = cubicalMap f (cubicalBoundary c) := by
  classical
  induction c using Finsupp.induction with
  | zero => simp
  | single_add σ k c _ _ ih =>
      rw [map_add, map_add, map_add, map_add, ih, cubicalMap_single, cubicalBoundary_single,
          cubicalBoundary_single, map_zsmul, map_sum]
      congr 1
      congr 1
      exact Finset.sum_congr rfl fun i _ => by
        rw [map_zsmul, map_sub, cubicalMap_single, cubicalMap_single,
          faceCube_cubicalMap, faceCube_cubicalMap]

private lemma cubicalPrism_zero_boundary {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (H : ContinuousMap (unitInterval × X) Y) (c : CubicalChain X 0) :
    let f0 : ContinuousMap X Y := ⟨fun x => H (0, x), H.continuous.comp (continuous_const.prodMk continuous_id)⟩
    let f1 : ContinuousMap X Y := ⟨fun x => H (1, x), H.continuous.comp (continuous_const.prodMk continuous_id)⟩
    cubicalBoundary (cubicalPrism H c) = cubicalMap f0 c - cubicalMap f1 c := by
  classical
  intro f0 f1
  induction c using Finsupp.induction with
  | zero => simp
  | single_add σ k c _ _ ih =>
      rw [map_add, map_add, ih, map_add, map_add, add_sub_add_comm]
      congr 1
      rw [cubicalPrism_single, cubicalBoundary_single, fin_sum_univ_one]
      rw [cubicalMap_single, cubicalMap_single]
      simp only [Fin.val_zero, pow_zero, one_smul]
      have h0 : faceCube 0 0
          ⟨fun t => H (t 0, σ.1 (t ∘ Fin.succ)),
            H.continuous.comp ((continuous_apply 0).prodMk (σ.2.comp (continuous_pi fun j => continuous_apply j.succ)))⟩ =
          ⟨f0 ∘ σ.1, f0.continuous.comp σ.2⟩ := by
        apply Subtype.ext; funext t
        have h1 : insertCoord (0 : Fin 1) 0 t 0 = 0 := by simp [insertCoord]
        have h2 : (insertCoord (0 : Fin 1) 0 t ∘ Fin.succ) = t := by funext j; exact Fin.elim0 j
        dsimp [faceCube, f0]; rw [h1, h2]
      have h1 : faceCube 0 1
          ⟨fun t => H (t 0, σ.1 (t ∘ Fin.succ)),
            H.continuous.comp ((continuous_apply 0).prodMk (σ.2.comp (continuous_pi fun j => continuous_apply j.succ)))⟩ =
          ⟨f1 ∘ σ.1, f1.continuous.comp σ.2⟩ := by
        apply Subtype.ext; funext t
        have h1' : insertCoord (0 : Fin 1) 1 t 0 = 1 := by simp [insertCoord]
        have h2' : (insertCoord (0 : Fin 1) 1 t ∘ Fin.succ) = t := by funext j; exact Fin.elim0 j
        dsimp [faceCube, f1]; rw [h1', h2']
      rw [h0, h1, smul_sub, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, mul_one]

private lemma insertCoord_succ_zero {n : ℕ} (k : Fin (n + 1)) (b : unitInterval)
    (t : Fin (n + 1) → unitInterval) :
    insertCoord k.succ b t 0 = t 0 := by
  have hlt : (0 : Fin (n + 2)).1 < k.succ.1 := by simp
  rw [insertCoord_lt k.succ 0 hlt]
  rfl

private lemma insertCoord_succ_comp_succ {n : ℕ} (k : Fin (n + 1)) (b : unitInterval)
    (t : Fin (n + 1) → unitInterval) :
    (insertCoord k.succ b t) ∘ Fin.succ = insertCoord k b (t ∘ Fin.succ) := by
  funext j
  dsimp [Function.comp]
  by_cases hj : j = k
  · subst hj
    rw [insertCoord_self, insertCoord_self]
  · by_cases hlt : j.1 < k.1
    · have hlts : j.succ.1 < k.succ.1 := by simp [Fin.val_succ, hlt]
      rw [insertCoord_lt k.succ j.succ hlts, insertCoord_lt k j hlt]
      rfl
    · have hgt : k.1 < j.1 := by
        have : j.1 ≠ k.1 := fun h => hj (Fin.ext h)
        omega
      have hgts : k.succ.1 < j.succ.1 := by simp [Fin.val_succ, hgt]
      rw [insertCoord_gt k.succ j.succ hgts, insertCoord_gt k j hgt]
      congr 1; ext; simp; omega

private lemma cubicalPrism_succ_boundary {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (H : ContinuousMap (unitInterval × X) Y) (n : ℕ) (c : CubicalChain X (n + 1)) :
    let f0 : ContinuousMap X Y := ⟨fun x => H (0, x), H.continuous.comp (continuous_const.prodMk continuous_id)⟩
    let f1 : ContinuousMap X Y := ⟨fun x => H (1, x), H.continuous.comp (continuous_const.prodMk continuous_id)⟩
    cubicalBoundary (cubicalPrism H c) + cubicalPrism H (cubicalBoundary c) =
      cubicalMap f0 c - cubicalMap f1 c := by
  classical
  intro f0 f1
  induction c using Finsupp.induction with
  | zero => simp
  | single_add σ k c _ _ ih =>
      rw [map_add, map_add, map_add, map_add, add_add_add_comm, ih, map_add, map_add, add_sub_add_comm]
      congr 1
      rw [cubicalPrism_single, cubicalBoundary_single, fin_sum_univ_succ]
      rw [cubicalBoundary_single, map_zsmul, map_sum, cubicalMap_single, cubicalMap_single]
      have h0 : faceCube 0 0
          ⟨fun t => H (t 0, σ.1 (t ∘ Fin.succ)),
            H.continuous.comp ((continuous_apply 0).prodMk (σ.2.comp (continuous_pi fun j => continuous_apply j.succ)))⟩ =
          ⟨f0 ∘ σ.1, f0.continuous.comp σ.2⟩ := by
        apply Subtype.ext; funext t
        have h1' : insertCoord (0 : Fin (n + 2)) 0 t 0 = 0 := by simp [insertCoord]
        have h2' : (insertCoord (0 : Fin (n + 2)) 0 t ∘ Fin.succ) = t := by
          funext j
          dsimp [Function.comp]
          have hgt : (0 : Fin (n + 2)).1 < j.succ.1 := by simp
          rw [insertCoord_gt 0 j.succ hgt]
          rfl
        dsimp [faceCube, f0]; rw [h1', h2']
      have h1 : faceCube 0 1
          ⟨fun t => H (t 0, σ.1 (t ∘ Fin.succ)),
            H.continuous.comp ((continuous_apply 0).prodMk (σ.2.comp (continuous_pi fun j => continuous_apply j.succ)))⟩ =
          ⟨f1 ∘ σ.1, f1.continuous.comp σ.2⟩ := by
        apply Subtype.ext; funext t
        have h1' : insertCoord (0 : Fin (n + 2)) 1 t 0 = 1 := by simp [insertCoord]
        have h2' : (insertCoord (0 : Fin (n + 2)) 1 t ∘ Fin.succ) = t := by
          funext j
          dsimp [Function.comp]
          have hgt : (0 : Fin (n + 2)).1 < j.succ.1 := by simp
          rw [insertCoord_gt 0 j.succ hgt]
          rfl
        dsimp [faceCube, f1]; rw [h1', h2']
      have hsucc : ∀ i : Fin (n + 1),
          ((-1 : ℤ) ^ (i.succ : ℕ)) •
            (Finsupp.single (faceCube i.succ 0
              ⟨fun t => H (t 0, σ.1 (t ∘ Fin.succ)),
                H.continuous.comp ((continuous_apply 0).prodMk (σ.2.comp (continuous_pi fun j => continuous_apply j.succ)))⟩) (1 : ℤ) -
             Finsupp.single (faceCube i.succ 1
              ⟨fun t => H (t 0, σ.1 (t ∘ Fin.succ)),
                H.continuous.comp ((continuous_apply 0).prodMk (σ.2.comp (continuous_pi fun j => continuous_apply j.succ)))⟩) (1 : ℤ)) +
          cubicalPrism H (((-1 : ℤ) ^ (i : ℕ)) •
            (Finsupp.single (faceCube i 0 σ) (1 : ℤ) - Finsupp.single (faceCube i 1 σ) (1 : ℤ))) = 0 := by
        intro i
        rw [map_zsmul, map_sub, cubicalPrism_single, cubicalPrism_single]
        have hf0 : faceCube i.succ 0
            ⟨fun t => H (t 0, σ.1 (t ∘ Fin.succ)),
              H.continuous.comp ((continuous_apply 0).prodMk (σ.2.comp (continuous_pi fun j => continuous_apply j.succ)))⟩ =
            ⟨fun t => H (t 0, (faceCube i 0 σ).1 (t ∘ Fin.succ)),
              H.continuous.comp ((continuous_apply 0).prodMk ((faceCube i 0 σ).2.comp (continuous_pi fun j => continuous_apply j.succ)))⟩ := by
          apply Subtype.ext; funext t
          dsimp [faceCube]
          rw [insertCoord_succ_zero, insertCoord_succ_comp_succ]
        have hf1 : faceCube i.succ 1
            ⟨fun t => H (t 0, σ.1 (t ∘ Fin.succ)),
              H.continuous.comp ((continuous_apply 0).prodMk (σ.2.comp (continuous_pi fun j => continuous_apply j.succ)))⟩ =
            ⟨fun t => H (t 0, (faceCube i 1 σ).1 (t ∘ Fin.succ)),
              H.continuous.comp ((continuous_apply 0).prodMk ((faceCube i 1 σ).2.comp (continuous_pi fun j => continuous_apply j.succ)))⟩ := by
          apply Subtype.ext; funext t
          dsimp [faceCube]
          rw [insertCoord_succ_zero, insertCoord_succ_comp_succ]
        rw [hf0, hf1]
        rw [Fin.val_succ, pow_succ, mul_neg_one, neg_smul, neg_add_cancel]
      rw [h0, h1]
      simp only [Fin.val_zero, pow_zero, one_smul]
      rw [← smul_add, add_assoc]
      have hsum0 : ∑ i : Fin (n + 1),
          (((-1 : ℤ) ^ (i.succ : ℕ)) •
            (Finsupp.single (faceCube i.succ 0
              ⟨fun t => H (t 0, σ.1 (t ∘ Fin.succ)),
                H.continuous.comp ((continuous_apply 0).prodMk (σ.2.comp (continuous_pi fun j => continuous_apply j.succ)))⟩) (1 : ℤ) -
             Finsupp.single (faceCube i.succ 1
              ⟨fun t => H (t 0, σ.1 (t ∘ Fin.succ)),
                H.continuous.comp ((continuous_apply 0).prodMk (σ.2.comp (continuous_pi fun j => continuous_apply j.succ)))⟩) (1 : ℤ)) +
           cubicalPrism H (((-1 : ℤ) ^ (i : ℕ)) •
            (Finsupp.single (faceCube i 0 σ) (1 : ℤ) - Finsupp.single (faceCube i 1 σ) (1 : ℤ)))) = 0 := by
        refine Finset.sum_eq_zero fun i _ => hsucc i
      have hsum0' : ∑ i : Fin (n + 1),
          ((-1 : ℤ) ^ (i.succ : ℕ)) •
            (Finsupp.single (faceCube i.succ 0
              ⟨fun t => H (t 0, σ.1 (t ∘ Fin.succ)),
                H.continuous.comp ((continuous_apply 0).prodMk (σ.2.comp (continuous_pi fun j => continuous_apply j.succ)))⟩) (1 : ℤ) -
             Finsupp.single (faceCube i.succ 1
              ⟨fun t => H (t 0, σ.1 (t ∘ Fin.succ)),
                H.continuous.comp ((continuous_apply 0).prodMk (σ.2.comp (continuous_pi fun j => continuous_apply j.succ)))⟩) (1 : ℤ)) +
          ∑ x : Fin (n + 1), cubicalPrism H (((-1 : ℤ) ^ (x : ℕ)) •
            (Finsupp.single (faceCube x 0 σ) (1 : ℤ) - Finsupp.single (faceCube x 1 σ) (1 : ℤ))) = 0 := by
        rw [← Finset.sum_add_distrib]
        exact hsum0
      rw [hsum0', add_zero, smul_sub, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, mul_one]

private lemma cubicalMap_subtype_inj {X : Type*} [TopologicalSpace X] (A : Set X) (n : ℕ) :
    Function.Injective (cubicalMap (⟨Subtype.val, continuous_subtype_val⟩ : ContinuousMap A X) (n := n)) := by
  classical
  let f : ContinuousMap A X := ⟨Subtype.val, continuous_subtype_val⟩
  let g : SingularCube A n → SingularCube X n := fun σ => ⟨f ∘ σ.1, f.continuous.comp σ.2⟩
  have hg : Function.Injective g := by
    intro σ₁ σ₂ h
    apply Subtype.ext; funext t
    exact Subtype.val_injective (congrFun (congrArg Subtype.val h) t)
  intro c₁ c₂ h
  ext σ
  have h1 := congrFun (congrArg DFunLike.coe h) (g σ)
  rw [cubicalMap_apply, cubicalMap_apply] at h1
  rw [sum_finsupp_single_apply (M := ℤ) g hg c₁ σ, sum_finsupp_single_apply (M := ℤ) g hg c₂ σ] at h1
  exact h1

private lemma insertCoord_castSucc_comp_castSucc {n : ℕ} (i : Fin (n + 1)) (b : unitInterval)
    (t : Fin (n + 1) → unitInterval) :
    (insertCoord i.castSucc b t) ∘ Fin.castSucc = insertCoord i b (t ∘ Fin.castSucc) := by
  funext j
  dsimp [Function.comp]
  by_cases hj : j = i
  · subst hj
    rw [insertCoord_self, insertCoord_self]
  · by_cases hlt : j.1 < i.1
    · have hltc : j.castSucc.1 < i.castSucc.1 := by simp [Fin.val_castSucc, hlt]
      rw [insertCoord_lt i.castSucc j.castSucc hltc, insertCoord_lt i j hlt]
      rfl
    · have hgt : i.1 < j.1 := by
        have : j.1 ≠ i.1 := fun h => hj (Fin.ext h)
        omega
      have hgtc : i.castSucc.1 < j.castSucc.1 := by simp [Fin.val_castSucc, hgt]
      rw [insertCoord_gt i.castSucc j.castSucc hgtc, insertCoord_gt i j hgt]
      rfl

private lemma insertCoord_last_comp_castSucc {n : ℕ} (b : unitInterval)
    (t : Fin (n + 1) → unitInterval) :
    (insertCoord (Fin.last (n + 1)) b t) ∘ Fin.castSucc = t := by
  funext j
  dsimp [Function.comp]
  have hlt : j.castSucc.1 < (Fin.last (n + 1)).1 := by simp [Fin.val_castSucc, j.isLt]
  rw [insertCoord_lt (Fin.last (n + 1)) j.castSucc hlt]
  rfl

private lemma sLast_zero_boundary {X : Type*} [TopologicalSpace X] (c : CubicalChain X 0) :
    cubicalBoundary (sLast c) = 0 := by
  classical
  induction c using Finsupp.induction with
  | zero => simp
  | single_add σ k c _ _ ih =>
      rw [map_add, map_add, ih, add_zero, sLast_single, cubicalBoundary_single, fin_sum_univ_one]
      have heq : faceCube 0 0
          ⟨fun t => σ.1 (t ∘ Fin.castSucc),
            σ.2.comp (continuous_pi fun j => continuous_apply j.castSucc)⟩ =
          faceCube 0 1
          ⟨fun t => σ.1 (t ∘ Fin.castSucc),
            σ.2.comp (continuous_pi fun j => continuous_apply j.castSucc)⟩ := by
        apply Subtype.ext; funext t
        have h0 : (insertCoord (0 : Fin 1) 0 t ∘ Fin.castSucc) = (fun j => Fin.elim0 j) := by
          funext j; exact Fin.elim0 j
        have h1 : (insertCoord (0 : Fin 1) 1 t ∘ Fin.castSucc) = (fun j => Fin.elim0 j) := by
          funext j; exact Fin.elim0 j
        dsimp [faceCube]; rw [h0, h1]
      simp [heq]

private lemma sLast_succ_boundary {X : Type*} [TopologicalSpace X] (n : ℕ)
    (c : CubicalChain X (n + 1)) :
    cubicalBoundary (sLast c) = sLast (cubicalBoundary c) := by
  classical
  induction c using Finsupp.induction with
  | zero => simp
  | single_add σ k c _ _ ih =>
      rw [map_add, map_add, map_add, map_add, ih]
      congr 1
      rw [sLast_single, cubicalBoundary_single, fin_sum_univ_castSucc,
          cubicalBoundary_single, map_zsmul, map_sum]
      have hlast :
          ((-1 : ℤ) ^ ((Fin.last (n + 1) : Fin (n + 2)) : ℕ)) •
            (Finsupp.single (faceCube (Fin.last (n + 1)) 0
              ⟨fun t => σ.1 (t ∘ Fin.castSucc),
                σ.2.comp (continuous_pi fun j => continuous_apply j.castSucc)⟩) (1 : ℤ) -
             Finsupp.single (faceCube (Fin.last (n + 1)) 1
              ⟨fun t => σ.1 (t ∘ Fin.castSucc),
                σ.2.comp (continuous_pi fun j => continuous_apply j.castSucc)⟩) (1 : ℤ)) = 0 := by
        have heq : faceCube (Fin.last (n + 1)) 0
            ⟨fun t => σ.1 (t ∘ Fin.castSucc),
              σ.2.comp (continuous_pi fun j => continuous_apply j.castSucc)⟩ =
            faceCube (Fin.last (n + 1)) 1
            ⟨fun t => σ.1 (t ∘ Fin.castSucc),
              σ.2.comp (continuous_pi fun j => continuous_apply j.castSucc)⟩ := by
          apply Subtype.ext; funext t
          dsimp [faceCube]
          rw [insertCoord_last_comp_castSucc, insertCoord_last_comp_castSucc]
        rw [heq, sub_self, smul_zero]
      rw [hlast, add_zero]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by
        rw [map_zsmul, map_sub, sLast_single, sLast_single]
        have hf0 : faceCube i.castSucc 0
            ⟨fun t => σ.1 (t ∘ Fin.castSucc),
              σ.2.comp (continuous_pi fun j => continuous_apply j.castSucc)⟩ =
            ⟨fun t => (faceCube i 0 σ).1 (t ∘ Fin.castSucc),
              (faceCube i 0 σ).2.comp (continuous_pi fun j => continuous_apply j.castSucc)⟩ := by
          apply Subtype.ext; funext t
          dsimp [faceCube]
          rw [insertCoord_castSucc_comp_castSucc]
        have hf1 : faceCube i.castSucc 1
            ⟨fun t => σ.1 (t ∘ Fin.castSucc),
              σ.2.comp (continuous_pi fun j => continuous_apply j.castSucc)⟩ =
            ⟨fun t => (faceCube i 1 σ).1 (t ∘ Fin.castSucc),
              (faceCube i 1 σ).2.comp (continuous_pi fun j => continuous_apply j.castSucc)⟩ := by
          apply Subtype.ext; funext t
          dsimp [faceCube]
          rw [insertCoord_castSucc_comp_castSucc]
        rw [hf0, hf1, show (i.castSucc : ℕ) = (i : ℕ) from Fin.val_castSucc i]

private lemma sLast_inj {X : Type*} [TopologicalSpace X] (n : ℕ) :
    Function.Injective (sLast (X := X) (n := n)) := by
  classical
  let g : SingularCube X n → SingularCube X (n + 1) := fun σ =>
    ⟨fun t => σ.1 (t ∘ Fin.castSucc),
      σ.2.comp (continuous_pi fun j => continuous_apply j.castSucc)⟩
  have hg : Function.Injective g := by
    intro σ₁ σ₂ h
    apply Subtype.ext; funext t
    have hval := congrFun (congrArg Subtype.val h) (insertCoord (Fin.last n) 0 t)
    dsimp [g] at hval
    have hcomp : insertCoord (Fin.last n) 0 t ∘ Fin.castSucc = t := by
      funext j
      dsimp [Function.comp]
      have hlt : j.castSucc.1 < (Fin.last n).1 := by simp [Fin.val_castSucc, j.isLt]
      rw [insertCoord_lt (Fin.last n) j.castSucc hlt]
      rfl
    rwa [hcomp] at hval
  intro c₁ c₂ h
  ext σ
  have h1 := congrFun (congrArg DFunLike.coe h) (g σ)
  rw [sLast_apply, sLast_apply] at h1
  rw [sum_finsupp_single_apply (M := ℤ) g hg c₁ σ, sum_finsupp_single_apply (M := ℤ) g hg c₂ σ] at h1
  exact h1

end AxiomsAndSuspension

end MO427564Proof

theorem OMA.solution : type_of% @OMA.S_mo_427564.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X _ n c
    exact MO427564Proof.cubicalBoundary_cubicalBoundary c
  · intro n
    exact ⟨MO427564Proof.punit_cubicalBoundary_zero n, ⟨MO427564Proof.punit_chain_equiv n⟩⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro X _ n c hc
      exact MO427564Proof.cubicalBoundary_mem_degenerate c hc
    · exact MO427564Proof.punit_degenerate_succ
    · exact MO427564Proof.punit_degenerate_zero
  · refine ⟨?_, ?_, ?_⟩
    · intro X Y _ _ f n c
      exact MO427564Proof.cubicalBoundary_cubicalMap f n c
    · intro X Y _ _ H
      exact ⟨MO427564Proof.cubicalPrism_zero_boundary H,
        fun n c => MO427564Proof.cubicalPrism_succ_boundary H n c⟩
    · intro X _ A n
      exact MO427564Proof.cubicalMap_subtype_inj A n
  · refine ⟨?_, ?_, ?_⟩
    · intro X _ c
      exact MO427564Proof.sLast_zero_boundary c
    · intro X _ n c
      exact MO427564Proof.sLast_succ_boundary n c
    · intro X _ n
      exact MO427564Proof.sLast_inj n
