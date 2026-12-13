import OMAStatements.S_mo_91580

open OMA.S_mo_91580

namespace OMA.P_mo_91580

private def diagEquiv {K : Type} [Field K] {n : ℕ} (d : Fin n → Kˣ) :
    (Fin n → K) ≃ₗ[K] (Fin n → K) where
  toFun v i := (d i : K) * v i
  map_add' u v := by ext i; simp [mul_add]
  map_smul' a v := by ext i; simp [mul_left_comm]
  invFun v i := ((d i)⁻¹ : Kˣ) * v i
  left_inv v := by
    ext i
    simp
  right_inv v := by
    ext i
    simp

private lemma diagEquiv_mem_diagTorus {K : Type} [Field K] {n : ℕ} (d : Fin n → Kˣ) :
    diagEquiv d ∈ diagTorus K n :=
  ⟨d, fun _ _ => rfl⟩

private lemma single_mem_coordSubspace {K : Type} [Field K] {n : ℕ}
    {I : Finset (Fin n)} {i : Fin n} (hi : i ∈ I) (a : K) :
    Pi.single i a ∈ coordSubspace K I := by
  intro j hj
  exact Pi.single_eq_of_ne (M := fun _ => K) (fun h : j = i => hj (h ▸ hi)) a

private lemma eq_sum_single_of_mem_coordSubspace {K : Type} [Field K] {n : ℕ}
    {I : Finset (Fin n)} {v : Fin n → K} (hv : v ∈ coordSubspace K I) :
    v = ∑ i ∈ I, v i • Pi.single i (1 : K) := by
  ext j
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
  by_cases hj : j ∈ I
  · rw [Finset.sum_ite_eq I j (fun i => v i)]
    simp [hj]
  · rw [hv j hj]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    have hji : j ≠ i := fun h => hj (h ▸ hi)
    simp [hji]

private def coordSubspaceEquiv {K : Type} [Field K] {n : ℕ} (I : Finset (Fin n)) :
    (I → K) ≃ₗ[K] coordSubspace K I where
  toFun f := ⟨fun j => if h : j ∈ I then f ⟨j, h⟩ else 0, fun j hj => dif_neg hj⟩
  map_add' f g := by
    ext j
    by_cases hj : j ∈ I <;> simp [hj]
  map_smul' c f := by
    ext j
    by_cases hj : j ∈ I <;> simp [hj]
  invFun v i := v.1 i.1
  left_inv f := by
    ext ⟨j, hj⟩
    simp [hj]
  right_inv v := by
    ext j
    by_cases hj : j ∈ I
    · simp [hj]
    · simp [hj, v.2 j hj]

private lemma finrank_coordSubspace {K : Type} [Field K] {n : ℕ} (I : Finset (Fin n)) :
    Module.finrank K (coordSubspace K I) = I.card := by
  rw [← (coordSubspaceEquiv I).finrank_eq, Module.finrank_pi, Fintype.card_coe]

private lemma coordSubspace_injective {K : Type} [Field K] {n : ℕ} :
    Function.Injective (coordSubspace K (n := n)) := by
  intro I J hIJ
  ext i
  constructor
  · intro hi
    by_contra hiJ
    have hmem : Pi.single i (1 : K) ∈ coordSubspace K J :=
      hIJ ▸ single_mem_coordSubspace hi (1 : K)
    have h0 := hmem i hiJ
    simp at h0
  · intro hi
    by_contra hiI
    have hmem : Pi.single i (1 : K) ∈ coordSubspace K I :=
      hIJ.symm ▸ single_mem_coordSubspace hi (1 : K)
    have h0 := hmem i hiI
    simp at h0

private lemma coordSubspace_empty {K : Type} [Field K] {n : ℕ} :
    coordSubspace K (∅ : Finset (Fin n)) = ⊥ := by
  ext v
  simp [coordSubspace, funext_iff]

private lemma coordSubspace_univ {K : Type} [Field K] {n : ℕ} :
    coordSubspace K (Finset.univ : Finset (Fin n)) = ⊤ := by
  ext v
  simp [coordSubspace]

private lemma coordSubspace_le_iff {K : Type} [Field K] {n : ℕ} {I J : Finset (Fin n)} :
    coordSubspace K I ≤ coordSubspace K J ↔ I ⊆ J := by
  constructor
  · intro h i hi
    by_contra hiJ
    have hmem : Pi.single i (1 : K) ∈ coordSubspace K J :=
      h (single_mem_coordSubspace hi (1 : K))
    have h0 := hmem i hiJ
    simp at h0
  · intro h v hv i hiJ
    exact hv i (fun hiI => hiJ (h hiI))

private lemma diagTorus_le_stabSubspace_coordSubspace {K : Type} [Field K] {n : ℕ}
    (I : Finset (Fin n)) : diagTorus K n ≤ stabSubspace (coordSubspace K I) := by
  rintro g ⟨d, hd⟩
  change (coordSubspace K I).map g.toLinearMap = coordSubspace K I
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩ i hi
    change g w i = 0
    rw [hd w i, hw i hi, mul_zero]
  · intro hv
    refine ⟨g.symm v, ?_, ?_⟩
    · intro i hi
      have h0 : (d i : K) * g.symm v i = 0 := by
        have h := hd (g.symm v) i
        rw [g.apply_symm_apply] at h
        rw [← h]
        exact hv i hi
      exact (mul_eq_zero.mp h0).resolve_left (d i).ne_zero
    · exact g.apply_symm_apply v

private lemma diagTorus_le_stabSubspace_iff {K : Type} [Field K]
    (hc : ∃ c : K, c ≠ 0 ∧ c ≠ 1) {n : ℕ} (U : Submodule K (Fin n → K)) :
    diagTorus K n ≤ stabSubspace U ↔ ∃ I : Finset (Fin n), U = coordSubspace K I := by
  classical
  constructor
  · intro hU
    rcases hc with ⟨c, hc0, hc1⟩
    let cu : Kˣ := Units.mk0 c hc0
    let I : Finset (Fin n) := Finset.univ.filter (fun i => ∃ v ∈ U, v i ≠ 0)
    refine ⟨I, le_antisymm ?_ ?_⟩
    · intro v hv i hi
      by_contra hvi
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, v, hv, hvi⟩)
    · intro x hx
      have hsingle : ∀ i ∈ I, Pi.single i (1 : K) ∈ U := by
        intro i hi
        rcases (Finset.mem_filter.mp hi).2 with ⟨v, hv, hvi⟩
        let d : Fin n → Kˣ := fun j => if j = i then cu else 1
        have hgd : diagEquiv d ∈ stabSubspace U := hU (diagEquiv_mem_diagTorus d)
        have hgv : diagEquiv d v ∈ U := by
          have hmem : diagEquiv d v ∈ U.map (diagEquiv d).toLinearMap := ⟨v, hv, rfl⟩
          exact hgd ▸ hmem
        have hw : diagEquiv d v - v ∈ U := U.sub_mem hgv hv
        have hw_eq : diagEquiv d v - v = Pi.single i ((c - 1) * v i) := by
          ext j
          by_cases hji : j = i
          · subst hji
            simp [diagEquiv, d, cu, sub_mul]
          · simp [diagEquiv, d, hji]
        have ha : (c - 1) * v i ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hc1) hvi
        have hsmul : ((c - 1) * v i)⁻¹ • (diagEquiv d v - v) ∈ U := U.smul_mem _ hw
        rw [hw_eq] at hsmul
        have hres : ((c - 1) * v i)⁻¹ • Pi.single i ((c - 1) * v i) = Pi.single i (1 : K) := by
          ext j
          by_cases hji : j = i
          · subst hji
            rw [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, Pi.single_eq_same, inv_mul_cancel₀ ha]
          · simp [hji]
        rwa [hres] at hsmul
      rw [eq_sum_single_of_mem_coordSubspace hx]
      exact Submodule.sum_mem U (fun i hi => U.smul_mem (x i) (hsingle i hi))
  · rintro ⟨I, rfl⟩
    exact diagTorus_le_stabSubspace_coordSubspace I

private lemma part1 (K : Type) [Field K] (hc : ∃ c : K, c ≠ 0 ∧ c ≠ 1) (n : ℕ) :
    (∀ U : Submodule K (Fin n → K), U ≠ ⊥ → U ≠ ⊤ →
      (diagTorus K n ≤ stabSubspace U ↔
        ∃ I : Finset (Fin n), I.Nonempty ∧ I ≠ Finset.univ ∧ U = coordSubspace K I)) ∧
    Function.Injective (coordSubspace K (n := n)) ∧
    (1 ≤ n →
      ((Finset.univ : Finset (Finset (Fin n))).filter
        (fun I => I.Nonempty ∧ I ≠ Finset.univ)).card = 2 ^ n - 2) := by
  refine ⟨?_, coordSubspace_injective, ?_⟩
  · intro U hbot htop
    rw [diagTorus_le_stabSubspace_iff hc U]
    constructor
    · rintro ⟨I, rfl⟩
      refine ⟨I, ?_, ?_, rfl⟩
      · rw [Finset.nonempty_iff_ne_empty]
        intro hI
        exact hbot (hI ▸ coordSubspace_empty)
      · intro hI
        exact htop (hI ▸ coordSubspace_univ)
    · rintro ⟨I, _, _, rfl⟩
      exact ⟨I, rfl⟩
  · intro hn
    have hne : (∅ : Finset (Fin n)) ≠ Finset.univ := by
      intro h
      have hmem : (⟨0, hn⟩ : Fin n) ∈ (∅ : Finset (Fin n)) := h ▸ Finset.mem_univ _
      exact Finset.notMem_empty _ hmem
    have hfilt :
        (Finset.univ : Finset (Finset (Fin n))).filter (fun I => I.Nonempty ∧ I ≠ Finset.univ) =
        ((Finset.univ : Finset (Finset (Fin n))).erase ∅).erase Finset.univ := by
      ext I
      simp [Finset.nonempty_iff_ne_empty, and_comm]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_finset,
      Fintype.card_fin]
    omega

private lemma comap_eq_map_symm {K : Type} [Field K] {n : ℕ}
    (g : (Fin n → K) ≃ₗ[K] (Fin n → K)) (U : Submodule K (Fin n → K)) :
    U.comap g.toLinearMap = U.map g.symm.toLinearMap := by
  ext v
  constructor
  · intro hv
    exact ⟨g v, hv, g.symm_apply_apply v⟩
  · rintro ⟨w, hw, rfl⟩
    change g (g.symm w) ∈ U
    rwa [g.apply_symm_apply]

private lemma part2 (K : Type) [Field K] (n : ℕ) (g : (Fin n → K) ≃ₗ[K] (Fin n → K))
    (U : Submodule K (Fin n → K)) :
    Subgroup.map (MulAut.conj g).toMonoidHom (diagTorus K n) ≤ stabSubspace U ↔
      diagTorus K n ≤ stabSubspace (U.comap g.toLinearMap) := by
  rw [Subgroup.map_le_iff_le_comap]
  constructor
  · intro h t ht
    have hgt : U.map (g * t * g⁻¹).toLinearMap = U := h ht
    change (U.comap g.toLinearMap).map t.toLinearMap = U.comap g.toLinearMap
    rw [comap_eq_map_symm]
    calc (U.map g.symm.toLinearMap).map t.toLinearMap
        = ((U.map g.symm.toLinearMap).map t.toLinearMap).map (g.symm.toLinearMap.comp g.toLinearMap) := by
            have hcomp : g.symm.toLinearMap.comp g.toLinearMap = LinearMap.id := by
              ext v i; simp
            rw [hcomp, Submodule.map_id]
      _ = (((U.map g.symm.toLinearMap).map t.toLinearMap).map g.toLinearMap).map g.symm.toLinearMap := by
            rw [Submodule.map_comp]
      _ = (U.map (g * t * g⁻¹).toLinearMap).map g.symm.toLinearMap := by
            congr 1
            rw [← Submodule.map_comp, ← Submodule.map_comp]
            rfl
      _ = U.map g.symm.toLinearMap := by rw [hgt]
  · intro h t ht
    have htu : (U.comap g.toLinearMap).map t.toLinearMap = U.comap g.toLinearMap := h ht
    rw [comap_eq_map_symm] at htu
    change U.map (g * t * g⁻¹).toLinearMap = U
    calc U.map (g * t * g⁻¹).toLinearMap
        = (((U.map g.symm.toLinearMap).map t.toLinearMap).map g.toLinearMap) := by
            rw [← Submodule.map_comp, ← Submodule.map_comp]
            rfl
      _ = (U.map g.symm.toLinearMap).map g.toLinearMap := by rw [htu]
      _ = U.map (g.toLinearMap.comp g.symm.toLinearMap) := by rw [← Submodule.map_comp]
      _ = U := by
            have hcomp : g.toLinearMap.comp g.symm.toLinearMap = LinearMap.id := by
              ext v i; simp
            rw [hcomp, Submodule.map_id]

private lemma card_filter_lt {n : ℕ} (k : Fin (n + 1)) :
    (Finset.univ.filter (fun i : Fin n => i.1 < k.1)).card = k.1 := by
  have h : (Finset.univ.filter (fun i : Fin n => i.1 < k.1)) =
      (Finset.range k.1).attach.image
        (fun x => (⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) (Nat.lt_succ_iff.mp k.2)⟩ : Fin n)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, Subtype.exists, Finset.mem_range]
    constructor
    · intro hi
      exact ⟨i.1, hi, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ha
  rw [h, Finset.card_image_of_injective]
  · rw [Finset.card_attach, Finset.card_range]
  · intro a b hab
    ext
    exact congrArg Fin.val hab

private lemma card_filter_perm_lt {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin (n + 1)) :
    (Finset.univ.filter (fun i : Fin n => (σ.symm i).1 < k.1)).card = k.1 := by
  have h : (Finset.univ.filter (fun i : Fin n => (σ.symm i).1 < k.1)) =
      (Finset.univ.filter (fun j : Fin n => j.1 < k.1)).image σ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hi
      exact ⟨σ.symm i, hi, σ.apply_symm_apply i⟩
    · rintro ⟨j, hj, rfl⟩
      simpa using hj
  rw [h, Finset.card_image_of_injective _ σ.injective, card_filter_lt]

private lemma part3 (K : Type) [Field K] (hc : ∃ c : K, c ≠ 0 ∧ c ≠ 1) (n : ℕ)
    (U : Fin (n + 1) → Submodule K (Fin n → K)) (hU : IsCompleteFlag U) :
    (∀ k : Fin (n + 1), diagTorus K n ≤ stabSubspace (U k)) ↔
      ∃! σ : Equiv.Perm (Fin n), ∀ k : Fin (n + 1),
        U k = coordSubspace K (Finset.univ.filter (fun i : Fin n => (σ.symm i).1 < k.1)) := by
  classical
  constructor
  · intro hT
    have hI_ex : ∀ k : Fin (n + 1), ∃ I : Finset (Fin n), U k = coordSubspace K I :=
      fun k => (diagTorus_le_stabSubspace_iff hc (U k)).mp (hT k)
    choose I hI using hI_ex
    have hImono : Monotone I := by
      intro k₁ k₂ hk
      rw [← coordSubspace_le_iff (K := K), ← hI k₁, ← hI k₂]
      exact hU.1 hk
    have hIcard : ∀ k : Fin (n + 1), (I k).card = k.1 := by
      intro k
      rw [← finrank_coordSubspace (K := K), ← hI k]
      exact hU.2 k
    have hdiff_card : ∀ j : Fin n, (I j.succ \ I j.castSucc).card = 1 := by
      intro j
      have hsub : I j.castSucc ⊆ I j.succ := hImono (Fin.castSucc_le_succ j)
      rw [Finset.card_sdiff_of_subset hsub, hIcard j.succ, hIcard j.castSucc]
      simp
    have hf_ex : ∀ j : Fin n, ∃ a : Fin n, I j.succ \ I j.castSucc = {a} :=
      fun j => Finset.card_eq_one.mp (hdiff_card j)
    choose f hf using hf_ex
    have hf_mem_succ : ∀ j : Fin n, f j ∈ I j.succ := by
      intro j
      have hmem : f j ∈ I j.succ \ I j.castSucc := by rw [hf j]; exact Finset.mem_singleton_self _
      exact (Finset.mem_sdiff.mp hmem).1
    have hf_not_cast : ∀ j : Fin n, f j ∉ I j.castSucc := by
      intro j
      have hmem : f j ∈ I j.succ \ I j.castSucc := by rw [hf j]; exact Finset.mem_singleton_self _
      exact (Finset.mem_sdiff.mp hmem).2
    have hf_inj : Function.Injective f := by
      intro j₁ j₂ hfeq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hle : j₁.succ ≤ j₂.castSucc := Fin.succ_le_castSucc_iff.mpr hlt
        have hmem : f j₁ ∈ I j₂.castSucc := hImono hle (hf_mem_succ j₁)
        exact hf_not_cast j₂ (hfeq ▸ hmem)
      · have hle : j₂.succ ≤ j₁.castSucc := Fin.succ_le_castSucc_iff.mpr hlt
        have hmem : f j₂ ∈ I j₁.castSucc := hImono hle (hf_mem_succ j₂)
        exact hf_not_cast j₁ (hfeq.symm ▸ hmem)
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    have hσ_apply : ∀ j : Fin n, σ j = f j := fun _ => rfl
    have hI_eq : ∀ k : Fin (n + 1), I k = Finset.univ.filter (fun i : Fin n => (σ.symm i).1 < k.1) := by
      intro ⟨k, hk⟩
      induction k with
      | zero =>
        have h0 : (I ⟨0, hk⟩).card = 0 := hIcard ⟨0, hk⟩
        rw [Finset.card_eq_zero.mp h0]
        ext i
        simp
      | succ m ih =>
        have hm : m < n := Nat.lt_of_succ_lt_succ hk
        let j : Fin n := ⟨m, hm⟩
        have hsub : I j.castSucc ⊆ I j.succ := hImono (Fin.castSucc_le_succ j)
        have hunion : I j.succ = I j.castSucc ∪ {f j} := by
          rw [← hf j, Finset.union_sdiff_of_subset hsub]
        have hih : I j.castSucc = Finset.univ.filter (fun i : Fin n => (σ.symm i).1 < m) :=
          ih (Nat.lt_trans (Nat.lt_succ_self m) hk)
        change I j.succ = Finset.univ.filter (fun i : Fin n => (σ.symm i).1 < m + 1)
        rw [hunion, hih]
        ext i
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, Nat.lt_succ_iff_lt_or_eq]
        constructor
        · rintro (h | rfl)
          · exact Or.inl h
          · right
            have : σ.symm (f j) = j := by rw [← hσ_apply j]; exact σ.symm_apply_apply j
            rw [this]
        · rintro (h | h)
          · exact Or.inl h
          · right
            have hjeq : σ.symm i = j := Fin.ext h
            rw [← hσ_apply j, ← hjeq, σ.apply_symm_apply]
    refine ⟨σ, fun k => by rw [hI k, hI_eq k], ?_⟩
    intro τ hτ
    ext j
    have heq_succ :
        Finset.univ.filter (fun i : Fin n => (τ.symm i).1 < j.succ.1) =
        Finset.univ.filter (fun i : Fin n => (σ.symm i).1 < j.succ.1) :=
      coordSubspace_injective (K := K) ((hτ j.succ).symm.trans (by rw [hI j.succ, hI_eq j.succ]))
    have heq_cast :
        Finset.univ.filter (fun i : Fin n => (τ.symm i).1 < j.castSucc.1) =
        Finset.univ.filter (fun i : Fin n => (σ.symm i).1 < j.castSucc.1) :=
      coordSubspace_injective (K := K) ((hτ j.castSucc).symm.trans (by rw [hI j.castSucc, hI_eq j.castSucc]))
    have h1 : τ j ∈ Finset.univ.filter (fun i : Fin n => (σ.symm i).1 < j.succ.1) := by
      rw [← heq_succ]
      simp
    have h2 : τ j ∉ Finset.univ.filter (fun i : Fin n => (σ.symm i).1 < j.castSucc.1) := by
      rw [← heq_cast]
      simp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ, Fin.val_castSucc] at h1 h2
    have hval : (σ.symm (τ j)).1 = j.1 := by omega
    have hfin : σ.symm (τ j) = j := Fin.ext hval
    have hτj : τ j = σ j := by simpa using congrArg σ hfin
    exact congrArg Fin.val hτj
  · rintro ⟨σ, hσ, _⟩ k
    rw [hσ k]
    exact diagTorus_le_stabSubspace_coordSubspace _

private lemma flag_zero {K : Type} [Field K] {n : ℕ}
    {U : Fin (n + 1) → Submodule K (Fin n → K)} (hU : IsCompleteFlag U) :
    U 0 = ⊥ := by
  have h0 : Module.finrank K (U 0) = 0 := hU.2 0
  exact Submodule.finrank_eq_zero.mp h0

private lemma flag_last {K : Type} [Field K] {n : ℕ}
    {U : Fin (n + 1) → Submodule K (Fin n → K)} (hU : IsCompleteFlag U) :
    U (Fin.last n) = ⊤ := by
  have hn : Module.finrank K (U (Fin.last n)) = Module.finrank K (Fin n → K) := by
    rw [hU.2 (Fin.last n), Module.finrank_pi, Fintype.card_fin]
    rfl
  exact Submodule.eq_top_of_finrank_eq hn

private lemma part4 (K : Type) [Field K] (n : ℕ)
    (U V : Fin (n + 1) → Submodule K (Fin n → K))
    (hU : IsCompleteFlag U) (hV : IsCompleteFlag V) :
    ∃ (g : (Fin n → K) ≃ₗ[K] (Fin n → K)) (σ : Equiv.Perm (Fin n)),
      ∀ k : Fin (n + 1),
        U k = (coordSubspace K (Finset.univ.filter (fun i : Fin n => i.1 < k.1))).map g.toLinearMap ∧
        V k = (coordSubspace K (Finset.univ.filter (fun i : Fin n => (σ.symm i).1 < k.1))).map g.toLinearMap := by
  classical
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨LinearEquiv.refl K _, Equiv.refl _, fun k => ?_⟩
    have hk : k = 0 := Fin.ext (by omega)
    subst hk
    rw [flag_zero hU, flag_zero hV]
    simp [coordSubspace_empty]
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn0⟩⟩
  let S : Fin n → Finset (Fin n) :=
    fun i => Finset.univ.filter (fun j : Fin n => ¬ (U j.succ ⊓ V i.succ ≤ V i.castSucc))
  have hS_nonempty : ∀ i : Fin n, (S i).Nonempty := by
    intro i
    have hn : 0 < n := Nat.pos_of_ne_zero hn0
    let jmax : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    refine ⟨jmax, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hjmax : jmax.succ = Fin.last n := by
      ext
      simp only [jmax, Fin.val_succ, Fin.val_last]
      omega
    rw [hjmax, flag_last hU, top_inf_eq]
    intro hle
    have hfr := Submodule.finrank_mono hle
    rw [hV.2 i.succ, hV.2 i.castSucc] at hfr
    simp at hfr
  let f : Fin n → Fin n := fun i => (S i).min' (hS_nonempty i)
  have hf_not_le : ∀ i : Fin n, ¬ (U (f i).succ ⊓ V i.succ ≤ V i.castSucc) :=
    fun i => (Finset.mem_filter.mp (Finset.min'_mem (S i) (hS_nonempty i))).2
  have hf_min_le : ∀ i : Fin n, U (f i).castSucc ⊓ V i.succ ≤ V i.castSucc := by
    intro i
    by_cases h0 : (f i).1 = 0
    · have hcast : (f i).castSucc = 0 := Fin.ext h0
      rw [hcast, flag_zero hU, bot_inf_eq]
      exact bot_le
    · let jprev : Fin n := ⟨(f i).1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) (f i).2⟩
      have hjprev_lt : jprev < f i := by
        change (f i).1 - 1 < (f i).1
        omega
      have hjprev_succ : jprev.succ = (f i).castSucc := by
        ext
        simp only [jprev, Fin.val_succ, Fin.val_castSucc]
        omega
      have hnotmem : jprev ∉ S i := fun hmem =>
        not_le_of_gt hjprev_lt (Finset.min'_le (S i) jprev hmem)
      rw [← hjprev_succ]
      by_contra h
      exact hnotmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hw_ex : ∀ i : Fin n, ∃ w : Fin n → K, w ∈ U (f i).succ ∧ w ∈ V i.succ ∧ w ∉ V i.castSucc := by
    intro i
    obtain ⟨w, hw1, hw2⟩ := SetLike.not_le_iff_exists.mp (hf_not_le i)
    exact ⟨w, hw1.1, hw1.2, hw2⟩
  choose w hwU hwV hwVnot using hw_ex
  have hwUnot : ∀ i : Fin n, w i ∉ U (f i).castSucc := by
    intro i hmem
    exact hwVnot i (hf_min_le i ⟨hmem, hwV i⟩)
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ hfeq
    by_contra hne
    have hstep : ∀ a b : Fin n, a < b → f a = f b → False := by
      intro a b hab hfab
      let j : Fin n := f a
      have hwaU : w a ∈ U j.succ := hwU a
      have hwaUnot : w a ∉ U j.castSucc := hwUnot a
      have hwbU : w b ∈ U j.succ := by simpa [j, hfab] using hwU b
      let M : Submodule K (Fin n → K) := U j.castSucc ⊔ Submodule.span K {w a}
      have hlt : U j.castSucc < M := by
        refine lt_of_le_of_ne le_sup_left ?_
        intro heq
        have hmem : w a ∈ M := Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
        exact hwaUnot (heq ▸ hmem)
      have hle : M ≤ U j.succ :=
        sup_le (hU.1 (Fin.castSucc_le_succ j)) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hwaU))
      have hfr_lt : Module.finrank K (U j.castSucc) < Module.finrank K M :=
        Submodule.finrank_lt_finrank_of_lt hlt
      have hfr_le : Module.finrank K M ≤ Module.finrank K (U j.succ) :=
        Submodule.finrank_mono hle
      rw [hU.2 j.castSucc] at hfr_lt
      rw [hU.2 j.succ] at hfr_le
      have hfr_eq : Module.finrank K M = Module.finrank K (U j.succ) := by
        rw [hU.2 j.succ]
        simp only [Fin.val_castSucc, Fin.val_succ] at hfr_lt hfr_le ⊢
        omega
      have hM_eq : M = U j.succ := Submodule.eq_of_le_of_finrank_eq hle hfr_eq
      have hwbM : w b ∈ M := hM_eq ▸ hwbU
      rcases Submodule.mem_sup.mp hwbM with ⟨u, hu, y, hy, huy⟩
      rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
      have hwaVb : w a ∈ V b.castSucc :=
        hV.1 (Fin.succ_le_castSucc_iff.mpr hab) (hwV a)
      have huVb_succ : u ∈ V b.succ := by
        have h1 : c • w a ∈ V b.succ :=
          (V b.succ).smul_mem c (hV.1 (Fin.castSucc_le_succ b) hwaVb)
        have hu_eq : u = w b - c • w a := eq_sub_of_add_eq huy
        rw [hu_eq]
        exact (V b.succ).sub_mem (hwV b) h1
      have huVb_cast : u ∈ V b.castSucc :=
        hf_min_le b ⟨hfab ▸ hu, huVb_succ⟩
      have hwb_cast : w b ∈ V b.castSucc := by
        rw [← huy]
        exact (V b.castSucc).add_mem huVb_cast ((V b.castSucc).smul_mem c hwaVb)
      exact hwVnot b hwb_cast
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hstep i₁ i₂ hlt hfeq
    · exact hstep i₂ i₁ hlt hfeq.symm
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hσ_apply : ∀ i : Fin n, σ i = f i := fun _ => rfl
  let e : Fin n → (Fin n → K) := fun j => w (σ.symm j)
  have heU : ∀ j : Fin n, e j ∈ U j.succ := by
    intro j
    have hfj : f (σ.symm j) = j := by rw [← hσ_apply]; exact σ.apply_symm_apply j
    simpa [e, hfj] using hwU (σ.symm j)
  have heUnot : ∀ j : Fin n, e j ∉ U j.castSucc := by
    intro j
    have hfj : f (σ.symm j) = j := by rw [← hσ_apply]; exact σ.apply_symm_apply j
    simpa [e, hfj] using hwUnot (σ.symm j)
  have he_linIndep : LinearIndependent K e := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    push Not at hne
    let T : Finset (Fin n) := Finset.univ.filter (fun j => c j ≠ 0)
    have hT : T.Nonempty := by
      rcases hne with ⟨j, hj⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    let j₀ : Fin n := T.max' hT
    have hj₀_ne : c j₀ ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem T hT)).2
    have hsum_eq : c j₀ • e j₀ + ∑ j ∈ Finset.univ.erase j₀, c j • e j = 0 := by
      rw [Finset.add_sum_erase Finset.univ (fun j => c j • e j) (Finset.mem_univ j₀)]
      exact hc
    have hrest_mem : ∑ j ∈ Finset.univ.erase j₀, c j • e j ∈ U j₀.castSucc := by
      apply Submodule.sum_mem
      intro j hj
      by_cases hcj : c j = 0
      · simp [hcj]
      · have hj_le : j ≤ j₀ := Finset.le_max' T j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcj⟩)
        have hj_lt : j < j₀ := lt_of_le_of_ne hj_le (Finset.ne_of_mem_erase hj)
        exact (U j₀.castSucc).smul_mem (c j) (hU.1 (Fin.succ_le_castSucc_iff.mpr hj_lt) (heU j))
    have hcj₀_mem : c j₀ • e j₀ ∈ U j₀.castSucc := by
      have heq : c j₀ • e j₀ = -(∑ j ∈ Finset.univ.erase j₀, c j • e j) :=
        eq_neg_of_add_eq_zero_left hsum_eq
      rw [heq]
      exact (U j₀.castSucc).neg_mem hrest_mem
    have hej₀_mem : e j₀ ∈ U j₀.castSucc := by
      have hsmul := (U j₀.castSucc).smul_mem (c j₀)⁻¹ hcj₀_mem
      rwa [inv_smul_smul₀ hj₀_ne] at hsmul
    exact heUnot j₀ hej₀_mem
  have hcard : Fintype.card (Fin n) = Module.finrank K (Fin n → K) := by
    rw [Module.finrank_pi]
  let b : Module.Basis (Fin n) K (Fin n → K) :=
    basisOfLinearIndependentOfCardEqFinrank he_linIndep hcard
  let g : (Fin n → K) ≃ₗ[K] (Fin n → K) := b.equivFun.symm
  have hg_single : ∀ j : Fin n, g (Pi.single j (1 : K)) = e j := by
    intro j
    change b.equivFun.symm (Pi.single j (1 : K)) = e j
    have h1 : b.equivFun (b j) = Pi.single j (1 : K) := by
      ext i
      rw [b.equivFun_self]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    rw [← h1, b.equivFun.symm_apply_apply]
    simp [b]
  refine ⟨g, σ, fun k => ⟨?_, ?_⟩⟩
  · symm
    have hle : (coordSubspace K (Finset.univ.filter (fun i : Fin n => i.1 < k.1))).map g.toLinearMap ≤ U k := by
      rintro _ ⟨v, hv, rfl⟩
      rw [eq_sum_single_of_mem_coordSubspace hv, map_sum]
      apply Submodule.sum_mem
      intro j hj
      rw [map_smul]
      have hjk : j.succ ≤ k := by
        change j.1 + 1 ≤ k.1
        have hlt : j.1 < k.1 := (Finset.mem_filter.mp hj).2
        omega
      exact (U k).smul_mem (v j) (hU.1 hjk (by rw [LinearEquiv.coe_coe, hg_single]; exact heU j))
    have hfr : Module.finrank K
        ((coordSubspace K (Finset.univ.filter (fun i : Fin n => i.1 < k.1))).map g.toLinearMap) =
        Module.finrank K (U k) := by
      rw [LinearEquiv.finrank_map_eq, finrank_coordSubspace, card_filter_lt, hU.2 k]
    exact Submodule.eq_of_le_of_finrank_eq hle hfr
  · symm
    have hle : (coordSubspace K (Finset.univ.filter (fun i : Fin n => (σ.symm i).1 < k.1))).map g.toLinearMap ≤ V k := by
      rintro _ ⟨v, hv, rfl⟩
      rw [eq_sum_single_of_mem_coordSubspace hv, map_sum]
      apply Submodule.sum_mem
      intro j hj
      rw [map_smul]
      have hjk : (σ.symm j).succ ≤ k := by
        change (σ.symm j).1 + 1 ≤ k.1
        have hlt : (σ.symm j).1 < k.1 := (Finset.mem_filter.mp hj).2
        omega
      exact (V k).smul_mem (v j) (hV.1 hjk (by rw [LinearEquiv.coe_coe, hg_single]; exact hwV (σ.symm j)))
    have hfr : Module.finrank K
        ((coordSubspace K (Finset.univ.filter (fun i : Fin n => (σ.symm i).1 < k.1))).map g.toLinearMap) =
        Module.finrank K (V k) := by
      rw [LinearEquiv.finrank_map_eq, finrank_coordSubspace, card_filter_perm_lt, hV.2 k]
    exact Submodule.eq_of_le_of_finrank_eq hle hfr

end OMA.P_mo_91580

theorem OMA.solution : type_of% @OMA.S_mo_91580.main :=
  ⟨OMA.P_mo_91580.part1, OMA.P_mo_91580.part2, OMA.P_mo_91580.part3, OMA.P_mo_91580.part4⟩
