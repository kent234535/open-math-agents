import OMAStatements.S_mo_280674

open OMA.S_mo_280674

namespace MO280674Proof

section FinHelpers

private lemma succAbove_succAbove_lt {p : ℕ} (j : Fin (p + 3)) (k : Fin (p + 2))
    (h : k.1 < j.1) (m : Fin (p + 1)) :
    j.succAbove (k.succAbove m) =
      k.castSucc.succAbove ((j.pred (by intro hj; subst hj; simp at h)).succAbove m) := by
  have hj0 : j ≠ 0 := by intro hj; subst hj; simp at h
  apply Fin.ext
  by_cases hm1 : m.1 < k.1
  · have h1 : (k.succAbove m).1 = m.1 := by
      rw [Fin.succAbove_of_castSucc_lt k m (Fin.lt_def.mpr hm1)]; rfl
    have h2 : (j.succAbove (k.succAbove m)).1 = m.1 := by
      rw [Fin.succAbove_of_castSucc_lt j (k.succAbove m)
        (Fin.lt_def.mpr (by rw [Fin.val_castSucc, h1]; omega))]
      exact h1
    have h3 : ((j.pred hj0).succAbove m).1 = m.1 := by
      rw [Fin.succAbove_of_castSucc_lt (j.pred hj0) m
        (Fin.lt_def.mpr (by rw [Fin.val_castSucc, Fin.val_pred]; omega))]
      rfl
    have h4 : (k.castSucc.succAbove ((j.pred hj0).succAbove m)).1 = m.1 := by
      rw [Fin.succAbove_of_castSucc_lt k.castSucc _
        (Fin.lt_def.mpr (by rw [Fin.val_castSucc, Fin.val_castSucc, h3]; omega))]
      exact h3
    omega
  · by_cases hm2 : m.1 + 1 < j.1
    · have h1 : (k.succAbove m).1 = m.1 + 1 := by
        rw [Fin.succAbove_of_le_castSucc k m (Fin.le_def.mpr (by rw [Fin.val_castSucc]; omega))]; rfl
      have h2 : (j.succAbove (k.succAbove m)).1 = m.1 + 1 := by
        rw [Fin.succAbove_of_castSucc_lt j (k.succAbove m)
          (Fin.lt_def.mpr (by rw [Fin.val_castSucc, h1]; omega))]
        exact h1
      have h3 : ((j.pred hj0).succAbove m).1 = m.1 := by
        rw [Fin.succAbove_of_castSucc_lt (j.pred hj0) m
          (Fin.lt_def.mpr (by rw [Fin.val_castSucc, Fin.val_pred]; omega))]
        rfl
      have h4 : (k.castSucc.succAbove ((j.pred hj0).succAbove m)).1 = m.1 + 1 := by
        rw [Fin.succAbove_of_le_castSucc k.castSucc _
          (Fin.le_def.mpr (by rw [Fin.val_castSucc, Fin.val_castSucc, h3]; omega))]
        simp [h3]
      omega
    · have h1 : (k.succAbove m).1 = m.1 + 1 := by
        rw [Fin.succAbove_of_le_castSucc k m (Fin.le_def.mpr (by rw [Fin.val_castSucc]; omega))]; rfl
      have h2 : (j.succAbove (k.succAbove m)).1 = m.1 + 2 := by
        rw [Fin.succAbove_of_le_castSucc j (k.succAbove m)
          (Fin.le_def.mpr (by rw [Fin.val_castSucc, h1]; omega))]
        simp [h1]
      have h3 : ((j.pred hj0).succAbove m).1 = m.1 + 1 := by
        rw [Fin.succAbove_of_le_castSucc (j.pred hj0) m
          (Fin.le_def.mpr (by rw [Fin.val_castSucc, Fin.val_pred]; omega))]
        rfl
      have h4 : (k.castSucc.succAbove ((j.pred hj0).succAbove m)).1 = m.1 + 2 := by
        rw [Fin.succAbove_of_le_castSucc k.castSucc _
          (Fin.le_def.mpr (by rw [Fin.val_castSucc, Fin.val_castSucc, h3]; omega))]
        simp [h3]
      omega

private lemma neg_one_pow_add_pred {a b : ℕ} (h : b < a) :
    ((-1 : ℤ) ^ (a + b)) = - ((-1 : ℤ) ^ (b + (a - 1))) := by
  have heq : a + b = (b + (a - 1)) + 1 := by omega
  rw [heq, pow_succ, mul_neg_one]

private lemma fin_cons_comp_succAbove_zero {I : Type*} {p : ℕ}
    (α : I) (σ : Fin (p + 1) → I) :
    Fin.cons α σ ∘ (0 : Fin (p + 2)).succAbove = σ := by
  funext k
  simp [Fin.succAbove_zero]

private lemma fin_cons_comp_succAbove_succ {I : Type*} {p : ℕ}
    (α : I) (σ : Fin (p + 1) → I) (j : Fin (p + 1)) :
    Fin.cons α σ ∘ j.succ.succAbove = Fin.cons α (σ ∘ j.succAbove) := by
  funext k
  refine Fin.cases ?_ ?_ k
  · have h0 : j.succ.succAbove 0 = 0 := by
      rw [Fin.succAbove_of_castSucc_lt j.succ 0 (Fin.lt_def.mpr (by simp))]
      rfl
    simp only [Function.comp_apply, h0, Fin.cons_zero]
  · intro m
    have hs : j.succ.succAbove m.succ = (j.succAbove m).succ := by
      by_cases hm : m.castSucc < j
      · rw [Fin.succAbove_of_castSucc_lt j m hm]
        have hm' : m.succ.castSucc < j.succ := by
          rw [Fin.lt_def] at hm ⊢
          simp only [Fin.val_castSucc, Fin.val_succ] at hm ⊢
          omega
        rw [Fin.succAbove_of_castSucc_lt j.succ m.succ hm']
        ext; simp
      · have hle : j ≤ m.castSucc := le_of_not_gt hm
        rw [Fin.succAbove_of_le_castSucc j m hle]
        have hle' : j.succ ≤ m.succ.castSucc := by
          rw [Fin.le_def] at hle ⊢
          simp only [Fin.val_castSucc, Fin.val_succ] at hle ⊢
          omega
        rw [Fin.succAbove_of_le_castSucc j.succ m.succ hle']
    simp only [Function.comp_apply, hs, Fin.cons_succ]

private lemma fin_cons_comp_swap_succ {I : Type*} {p : ℕ}
    (α : I) (σ : Fin (p + 1) → I) (i : Fin p) :
    Fin.cons α (σ ∘ Equiv.swap i.castSucc i.succ) =
      Fin.cons α σ ∘ Equiv.swap i.succ.castSucc i.succ.succ := by
  funext k
  refine Fin.cases ?_ ?_ k
  · have h1 : (0 : Fin (p + 2)) ≠ i.succ.castSucc := by
      intro h; have := congrArg Fin.val h
      simp only [Fin.val_zero, Fin.val_castSucc, Fin.val_succ] at this; omega
    have h2 : (0 : Fin (p + 2)) ≠ i.succ.succ := by
      intro h; have := congrArg Fin.val h
      simp only [Fin.val_zero, Fin.val_succ] at this; omega
    simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h1 h2, Fin.cons_zero]
  · intro m
    simp only [Function.comp_apply, Fin.cons_succ]
    by_cases hm1 : m = i.castSucc
    · subst hm1
      have heq : i.castSucc.succ = i.succ.castSucc := by ext; simp
      rw [Equiv.swap_apply_left, heq, Equiv.swap_apply_left, Fin.cons_succ]
    · by_cases hm2 : m = i.succ
      · subst hm2
        rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
        have heq : i.succ.castSucc = i.castSucc.succ := by ext; simp
        rw [heq, Fin.cons_succ]
      · have hs1 : m.succ ≠ i.succ.castSucc := by
          intro h; apply hm1; ext; have := congrArg Fin.val h
          simp only [Fin.val_succ, Fin.val_castSucc] at this ⊢; omega
        have hs2 : m.succ ≠ i.succ.succ := by
          intro h; exact hm2 (Fin.succ_injective _ h)
        rw [Equiv.swap_apply_of_ne_of_ne hm1 hm2,
          Equiv.swap_apply_of_ne_of_ne hs1 hs2, Fin.cons_succ]

end FinHelpers

section SumHelpers

private lemma my_smul_sum {ι R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    (s : Finset ι) (r : R) (f : ι → V) :
    r • ∑ i ∈ s, f i = ∑ i ∈ s, r • f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, smul_add, ih]

private lemma my_zsmul_sum {ι V : Type*} [AddCommGroup V]
    (s : Finset ι) (z : ℤ) (f : ι → V) :
    z • ∑ i ∈ s, f i = ∑ i ∈ s, z • f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, smul_add, ih]

private lemma my_sum_smul {ι R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    (s : Finset ι) (f : ι → R) (v : V) :
    (∑ i ∈ s, f i) • v = ∑ i ∈ s, f i • v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_smul, ih]

private lemma my_sum_univ_succ {n : ℕ} {V : Type*} [AddCommMonoid V] (f : Fin (n + 1) → V) :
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

private lemma my_sum_univ_two {V : Type*} [AddCommMonoid V] (f : Fin 2 → V) :
    ∑ i : Fin 2, f i = f 0 + f 1 := by
  rw [my_sum_univ_succ, my_sum_univ_succ]
  simp

end SumHelpers

section CechComplex

private lemma cechDiff_cechDiff {M I V : Type*} [AddCommGroup V] {p : ℕ}
    (c : (Fin (p + 1) → I) → M → V) (σ : Fin (p + 3) → I) (x : M) :
    cechDiff (cechDiff c) σ x = 0 := by
  unfold cechDiff
  have h1 : (∑ j : Fin (p + 3), ((-1 : ℤ) ^ (j : ℕ)) •
      ∑ k : Fin (p + 2), ((-1 : ℤ) ^ (k : ℕ)) • c ((σ ∘ j.succAbove) ∘ k.succAbove) x) =
      ∑ jk : Fin (p + 3) × Fin (p + 2),
        ((-1 : ℤ) ^ (jk.1.1 + jk.2.1)) • c (σ ∘ jk.1.succAbove ∘ jk.2.succAbove) x := by
    have huniv : (Finset.univ : Finset (Fin (p + 3) × Fin (p + 2))) =
        Finset.univ ×ˢ Finset.univ := by
      ext ⟨a, b⟩; simp
    rw [huniv, Finset.sum_product]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [my_zsmul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul, ← pow_add]
    rfl
  rw [h1]
  set T : Fin (p + 3) × Fin (p + 2) → V :=
    fun jk => ((-1 : ℤ) ^ (jk.1.1 + jk.2.1)) • c (σ ∘ jk.1.succAbove ∘ jk.2.succAbove) x
  set S₁ : Finset (Fin (p + 3) × Fin (p + 2)) :=
    Finset.univ.filter (fun jk => jk.2.1 < jk.1.1)
  set S₂ : Finset (Fin (p + 3) × Fin (p + 2)) :=
    Finset.univ.filter (fun jk => ¬ (jk.2.1 < jk.1.1))
  have hsplit : ∑ jk : Fin (p + 3) × Fin (p + 2), T jk =
      (∑ jk ∈ S₁, T jk) + (∑ jk ∈ S₂, T jk) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun jk => jk.2.1 < jk.1.1) T).symm
  rw [hsplit]
  have hpair : ∑ jk ∈ S₁, T jk = - ∑ jk ∈ S₂, T jk := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun jk hjk =>
      (jk.2.castSucc, jk.1.pred (by
        have hlt : jk.2.1 < jk.1.1 := (Finset.mem_filter.mp hjk).2
        intro h0; rw [h0] at hlt; simp at hlt))) ?_ ?_ ?_ ?_
    · intro jk hjk
      have hlt : jk.2.1 < jk.1.1 := (Finset.mem_filter.mp hjk).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [Fin.val_castSucc, Fin.val_pred]
      omega
    · intro a ha b hb heq
      have ha' : a.2.1 < a.1.1 := (Finset.mem_filter.mp ha).2
      have hb' : b.2.1 < b.1.1 := (Finset.mem_filter.mp hb).2
      have hfst := congrArg Prod.fst heq
      have hsnd := congrArg Prod.snd heq
      have h2 : a.2 = b.2 := Fin.ext (by have := congrArg Fin.val hfst; simpa using this)
      have h1 : a.1 = b.1 := Fin.ext (by
        have := congrArg Fin.val hsnd; simp at this; omega)
      exact Prod.ext h1 h2
    · intro jk hjk
      have hge : ¬ (jk.2.1 < jk.1.1) := (Finset.mem_filter.mp hjk).2
      have hj_lt : jk.1.1 < p + 2 := by omega
      refine ⟨(jk.2.succ, ⟨jk.1.1, hj_lt⟩), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [Fin.val_succ]
        omega
      · ext <;> simp
    · intro jk hjk
      have hlt : jk.2.1 < jk.1.1 := (Finset.mem_filter.mp hjk).2
      have hcomp : σ ∘ jk.1.succAbove ∘ jk.2.succAbove =
          σ ∘ jk.2.castSucc.succAbove ∘
            (jk.1.pred (by intro h0; rw [h0] at hlt; simp at hlt)).succAbove := by
        funext m
        exact congrArg σ (succAbove_succAbove_lt jk.1 jk.2 hlt m)
      dsimp only [T]
      rw [hcomp, Fin.val_castSucc, Fin.val_pred, neg_one_pow_add_pred hlt, neg_smul]
  rw [hpair, neg_add_cancel]

private lemma cechDiff_cechAug {M I V : Type*} [AddCommGroup V]
    (f : M → V) (σ : Fin 2 → I) (x : M) :
    cechDiff (cechAug (I := I) f) σ x = 0 := by
  unfold cechDiff cechAug
  rw [my_sum_univ_two]
  simp

private lemma cechGlue_agree {M I R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {U : I → Set M} {ρ : M → (I →₀ R)} (hρ : IsPartitionOfUnity U ρ)
    {c : (Fin 1 → I) → M → V}
    (hc : ∀ (σ : Fin 2 → I) (x : M), x ∈ CechOverlap U σ → cechDiff c σ x = 0)
    (i : I) (x : M) (hx : x ∈ U i) :
    cechAug (cechGlue ρ c) (fun _ => i) x = c (fun _ => i) x := by
  unfold cechAug cechGlue
  have hcongr : ∀ α ∈ (ρ x).support,
      ρ x α • c (fun _ => α) x = ρ x α • c (fun _ => i) x := by
    intro α hα
    have hα_ne : ρ x α ≠ 0 := Finsupp.mem_support_iff.mp hα
    have hxα : x ∈ U α := hρ.1 x α hα_ne
    let σ : Fin 2 → I := Fin.cons α (fun _ => i)
    have hxσ : x ∈ CechOverlap U σ := by
      refine Set.mem_iInter.mpr fun k => ?_
      refine Fin.cases ?_ ?_ k
      · simpa [σ] using hxα
      · intro m; simpa [σ] using hx
    have hdiff := hc σ x hxσ
    unfold cechDiff at hdiff
    rw [my_sum_univ_two] at hdiff
    have h0 : σ ∘ (0 : Fin 2).succAbove = fun _ => i := by
      funext k; simp [σ, Fin.succAbove_zero]
    have h1 : σ ∘ (1 : Fin 2).succAbove = fun _ => α := by
      funext k
      have hk : k = 0 := Subsingleton.elim k 0
      subst hk
      simp [σ]
    rw [h0, h1] at hdiff
    simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_smul,
      one_zsmul] at hdiff
    have heq : c (fun _ => α) x = c (fun _ => i) x := (sub_eq_zero.mp (by
      rw [sub_eq_add_neg]; exact hdiff)).symm
    rw [heq]
  unfold Finsupp.sum
  rw [Finset.sum_congr rfl hcongr, ← my_sum_smul]
  have hsum1 : ∑ α ∈ (ρ x).support, ρ x α = 1 := hρ.2 x
  rw [hsum1, one_smul]

private lemma cechGlue_unique {M I R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {U : I → Set M} {ρ : M → (I →₀ R)} (hρ : IsPartitionOfUnity U ρ)
    {c : (Fin 1 → I) → M → V} {g : M → V}
    (hg : ∀ (i : I) (x : M), x ∈ U i → g x = c (fun _ => i) x) :
    g = cechGlue ρ c := by
  funext x
  unfold cechGlue Finsupp.sum
  have hcongr : ∀ α ∈ (ρ x).support, ρ x α • c (fun _ => α) x = ρ x α • g x := by
    intro α hα
    have hxα : x ∈ U α := hρ.1 x α (Finsupp.mem_support_iff.mp hα)
    rw [← hg α x hxα]
  rw [Finset.sum_congr rfl hcongr, ← my_sum_smul]
  have hsum1 : ∑ α ∈ (ρ x).support, ρ x α = 1 := hρ.2 x
  rw [hsum1, one_smul]

private lemma cechHomotopy_alt {M I R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {p : ℕ} (ρ : M → (I →₀ R)) {c : (Fin (p + 2) → I) → M → V}
    (halt : IsAlternatingCochain c) :
    IsAlternatingCochain (cechHomotopy ρ c) := by
  refine ⟨?_, ?_⟩
  · intro σ i j hij hσ x
    unfold cechHomotopy Finsupp.sum
    refine Finset.sum_eq_zero fun α _ => ?_
    dsimp only
    have hrep : c (Fin.cons α σ) x = 0 :=
      halt.1 (Fin.cons α σ) i.succ j.succ (fun h => hij (Fin.succ_injective _ h))
        (by simpa using hσ) x
    rw [hrep, smul_zero]
  · intro σ i x
    unfold cechHomotopy Finsupp.sum
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    dsimp only
    rw [fin_cons_comp_swap_succ, halt.2 (Fin.cons α σ) i.succ x, smul_neg]

private lemma cechDiff_cechHomotopy {M I R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {U : I → Set M} {ρ : M → (I →₀ R)} (hρ : IsPartitionOfUnity U ρ)
    {p : ℕ} {c : (Fin (p + 2) → I) → M → V}
    (hc : ∀ (σ : Fin (p + 3) → I) (x : M), x ∈ CechOverlap U σ → cechDiff c σ x = 0)
    (σ : Fin (p + 2) → I) (x : M) (hx : x ∈ CechOverlap U σ) :
    cechDiff (cechHomotopy ρ c) σ x = c σ x := by
  have hterm : ∀ α ∈ (ρ x).support,
      c σ x = ∑ j : Fin (p + 2), ((-1 : ℤ) ^ (j : ℕ)) • c (Fin.cons α (σ ∘ j.succAbove)) x := by
    intro α hα
    have hxα : x ∈ U α := hρ.1 x α (Finsupp.mem_support_iff.mp hα)
    have hxcons : x ∈ CechOverlap U (Fin.cons α σ) := by
      refine Set.mem_iInter.mpr fun k => ?_
      refine Fin.cases ?_ ?_ k
      · simpa using hxα
      · intro m
        simpa using Set.mem_iInter.mp hx m
    have h0 := hc (Fin.cons α σ) x hxcons
    unfold cechDiff at h0
    rw [my_sum_univ_succ] at h0
    simp only [Fin.val_zero, pow_zero, one_zsmul, fin_cons_comp_succAbove_zero] at h0
    have hsum_neg :
        (∑ j : Fin (p + 2), ((-1 : ℤ) ^ (j.succ : ℕ)) • c (Fin.cons α σ ∘ j.succ.succAbove) x) =
        - ∑ j : Fin (p + 2), ((-1 : ℤ) ^ (j : ℕ)) • c (Fin.cons α (σ ∘ j.succAbove)) x := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [fin_cons_comp_succAbove_succ, Fin.val_succ, pow_succ, mul_neg_one, neg_smul]
    rw [hsum_neg] at h0
    exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact h0)
  unfold cechDiff cechHomotopy Finsupp.sum
  calc ∑ j : Fin (p + 2), ((-1 : ℤ) ^ (j : ℕ)) •
        ∑ α ∈ (ρ x).support, ρ x α • c (Fin.cons α (σ ∘ j.succAbove)) x
      = ∑ j : Fin (p + 2), ∑ α ∈ (ρ x).support,
          ρ x α • (((-1 : ℤ) ^ (j : ℕ)) • c (Fin.cons α (σ ∘ j.succAbove)) x) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [my_zsmul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        exact (smul_comm (ρ x α) ((-1 : ℤ) ^ (j : ℕ)) _).symm
    _ = ∑ α ∈ (ρ x).support, ∑ j : Fin (p + 2),
          ρ x α • (((-1 : ℤ) ^ (j : ℕ)) • c (Fin.cons α (σ ∘ j.succAbove)) x) := Finset.sum_comm
    _ = ∑ α ∈ (ρ x).support, ρ x α • c σ x := by
        refine Finset.sum_congr rfl fun α hα => ?_
        rw [← my_smul_sum, ← hterm α hα]
    _ = (∑ α ∈ (ρ x).support, ρ x α) • c σ x := (my_sum_smul _ _ _).symm
    _ = c σ x := by
        have hsum1 : ∑ α ∈ (ρ x).support, ρ x α = 1 := hρ.2 x
        rw [hsum1, one_smul]

end CechComplex

section SecondCountableGoodCover

private lemma exists_countable_good_subcover {M I : Type*}
    [TopologicalSpace M] [SecondCountableTopology M]
    (U : I → Set M) (P : Set M → Prop) (hgood : IsGoodCover U P) :
    ∃ J : Set I, J.Countable ∧ IsGoodCover (fun j : J => U j.1) P := by
  rcases TopologicalSpace.isOpen_iUnion_countable U hgood.1.1 with ⟨J, hJ_cnt, hJ_union⟩
  refine ⟨J, hJ_cnt, ⟨fun j => hgood.1.1 j.1, ?_⟩, ?_⟩
  · have hEq : (⋃ j : J, U j.1) = ⋃ i ∈ J, U i := by
      ext x
      simp
    rw [hEq, hJ_union, hgood.1.2]
  · intro s hs hne
    let t : Finset I := s.map ⟨Subtype.val, Subtype.val_injective⟩
    have ht_ne : t.Nonempty := hs.map
    have hinter : (⋂ j ∈ s, U j.1) = ⋂ i ∈ t, U i := by
      ext x
      simp [t]
    rw [hinter] at hne ⊢
    exact hgood.2 t ht_ne hne

private lemma cechGlue_subcover_eq {M I R V : Type*}
    [CommRing R] [AddCommGroup V] [Module R V]
    (U : I → Set M) (J : Set I)
    (ρ : M → (I →₀ R)) (ρJ : M → (J →₀ R))
    (hρ : IsPartitionOfUnity U ρ)
    (hρJ : IsPartitionOfUnity (fun j : J => U j.1) ρJ)
    (c : (Fin 1 → I) → M → V)
    (hc : ∀ (σ : Fin 2 → I) (x : M), x ∈ CechOverlap U σ → cechDiff c σ x = 0) :
    cechGlue ρJ (fun σ x => c (fun k => (σ k).1) x) = cechGlue ρ c := by
  symm
  refine cechGlue_unique hρJ fun j x hx => ?_
  exact cechGlue_agree hρ hc j.1 x hx

end SecondCountableGoodCover

end MO280674Proof

theorem OMA.solution : type_of% @OMA.S_mo_280674.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M I V _ p c σ x
    exact MO280674Proof.cechDiff_cechDiff c σ x
  · intro M I R V _ _ _ U ρ hρ
    refine ⟨fun f σ x => MO280674Proof.cechDiff_cechAug f σ x, ?_, ?_⟩
    · intro c hc
      exact ⟨fun i x hx => MO280674Proof.cechGlue_agree hρ hc i x hx,
        fun g hg => MO280674Proof.cechGlue_unique hρ hg⟩
    · intro p c
      exact ⟨fun halt => MO280674Proof.cechHomotopy_alt ρ halt,
        fun hc σ x hx => MO280674Proof.cechDiff_cechHomotopy hρ hc σ x hx⟩
  · intro M I _ _ U P hgood
    exact MO280674Proof.exists_countable_good_subcover U P hgood
  · intro M I R V _ _ _ U J ρ ρJ hρ hρJ c hc
    exact MO280674Proof.cechGlue_subcover_eq U J ρ ρJ hρ hρJ c hc
