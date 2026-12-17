import OMAStatements.S_mo_225740
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open OMA.S_mo_225740

private lemma completeFlag_ext {F : Type*} [Field F] {n : ℕ}
    {V W : CompleteFlag F n} (h : ∀ k : Fin (n + 1), V.subspace k = W.subspace k) : V = W := by
  cases V
  cases W
  congr 1
  funext k
  exact h k

private lemma mem_adjFinset {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {i : Fin (n - 1)} {V W : CompleteFlag F n} :
    W ∈ adjFinset i V ↔ AdjFlag i V W := by
  unfold adjFinset
  simp

private lemma adjFlag_symm {F : Type*} [Field F] {n : ℕ}
    {i : Fin (n - 1)} {V W : CompleteFlag F n} (h : AdjFlag i V W) : AdjFlag i W V :=
  ⟨fun k hk => (h.1 k hk).symm, h.2.symm⟩

private lemma adjFlag_ne {F : Type*} [Field F] {n : ℕ}
    {i : Fin (n - 1)} {V W : CompleteFlag F n} (h : AdjFlag i V W) : V ≠ W := by
  intro heq
  subst heq
  exact h.2 rfl

private lemma flagAction_symm_apply {F : Type*} [Field F] {n : ℕ}
    (g : (Fin n → F) ≃ₗ[F] (Fin n → F)) (V : CompleteFlag F n) :
    flagAction g.symm (flagAction g V) = V := by
  apply completeFlag_ext
  intro k
  ext x
  simp [flagAction]

private lemma flagAction_apply_symm {F : Type*} [Field F] {n : ℕ}
    (g : (Fin n → F) ≃ₗ[F] (Fin n → F)) (V : CompleteFlag F n) :
    flagAction g (flagAction g.symm V) = V := by
  apply completeFlag_ext
  intro k
  ext x
  simp [flagAction]

private lemma flagAction_injective {F : Type*} [Field F] {n : ℕ}
    (g : (Fin n → F) ≃ₗ[F] (Fin n → F)) :
    Function.Injective (flagAction (n := n) g) := by
  intro V W h
  have := congrArg (flagAction g.symm) h
  rwa [flagAction_symm_apply, flagAction_symm_apply] at this

private lemma map_eq_map_iff {F : Type*} [Field F] {n : ℕ}
    (g : (Fin n → F) ≃ₗ[F] (Fin n → F)) (S T : Submodule F (Fin n → F)) :
    Submodule.map g.toLinearMap S = Submodule.map g.toLinearMap T ↔ S = T := by
  constructor
  · intro h
    ext x
    have hx : g x ∈ Submodule.map g.toLinearMap S ↔ g x ∈ Submodule.map g.toLinearMap T := by
      rw [h]
    simpa [Submodule.mem_map] using hx
  · intro h
    rw [h]

private lemma adjFlag_flagAction {F : Type*} [Field F] {n : ℕ}
    (g : (Fin n → F) ≃ₗ[F] (Fin n → F)) (i : Fin (n - 1)) (V W : CompleteFlag F n) :
    AdjFlag i (flagAction g V) (flagAction g W) ↔ AdjFlag i V W := by
  unfold AdjFlag flagAction
  simp only [ne_eq, map_eq_map_iff]

/-- Part 1: $\mathrm{GL}_n(F)$-equivariance of $T_{s_i}$. -/
private lemma heckeOp_comm_flagPullback {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (g : (Fin n → F) ≃ₗ[F] (Fin n → F)) (i : Fin (n - 1)) :
    heckeOp (F := F) i ∘ₗ flagPullback g = flagPullback g ∘ₗ heckeOp (F := F) i := by
  ext f V
  simp only [LinearMap.comp_apply, heckeOp, flagPullback, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_bij (fun W _ => flagAction g W) ?_ ?_ ?_ ?_
  · intro W hW
    rw [mem_adjFinset] at hW ⊢
    exact (adjFlag_flagAction g i V W).mpr hW
  · intro W₁ _ W₂ _ h
    exact flagAction_injective g h
  · intro W hW
    refine ⟨flagAction g.symm W, ?_, flagAction_apply_symm g W⟩
    rw [mem_adjFinset] at hW ⊢
    have h' : AdjFlag i (flagAction g V) (flagAction g (flagAction g.symm W)) := by
      rwa [flagAction_apply_symm]
    exact (adjFlag_flagAction g i V (flagAction g.symm W)).mp h'
  · intro _ _; rfl

/-- Replace the subspace at index `idx` in a complete flag. -/
private def replaceStep {F : Type*} [Field F] {n : ℕ}
    (V : CompleteFlag F n) (idx : Fin (n + 1)) (M : Submodule F (Fin n → F))
    (hlo : ∀ k : Fin (n + 1), k < idx → V.subspace k ≤ M)
    (hhi : ∀ k : Fin (n + 1), idx < k → M ≤ V.subspace k)
    (hdim : Module.finrank F M = idx.val) : CompleteFlag F n where
  subspace k := if k = idx then M else V.subspace k
  mono a b hab := by
    by_cases ha : a = idx
    · subst ha
      by_cases hb : b = a
      · subst hb; simp
      · have hlt : a < b := lt_of_le_of_ne hab (Ne.symm hb)
        simp only [↓reduceIte, hb]
        exact hhi b hlt
    · by_cases hb : b = idx
      · subst hb
        have hlt : a < b := lt_of_le_of_ne hab ha
        simp only [ha, ↓reduceIte]
        exact hlo a hlt
      · simp only [ha, hb, ↓reduceIte]
        exact V.mono hab
  finrank_eq k := by
    by_cases hk : k = idx
    · subst hk
      exact (if_pos rfl : (if k = k then M else V.subspace k) = M).symm ▸ hdim
    · exact (if_neg hk : (if k = idx then M else V.subspace k) = V.subspace k).symm ▸ V.finrank_eq k

private lemma finrank_sup_span_singleton {F : Type*} [Field F] {n : ℕ}
    (A : Submodule F (Fin n → F)) {v : Fin n → F} (hv : v ∉ A) :
    Module.finrank F (A ⊔ Submodule.span F {v} : Submodule F (Fin n → F)) =
      Module.finrank F A + 1 := by
  have hv0 : v ≠ 0 := fun h => hv (h ▸ A.zero_mem)
  have hinf : A ⊓ Submodule.span F {v} = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_inf, Submodule.mem_span_singleton] at hx
    rcases hx with ⟨hxA, c, rfl⟩
    by_cases hc : c = 0
    · simp [hc]
    · exfalso
      have := A.smul_mem c⁻¹ hxA
      rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
      exact hv this
  have hspan : Module.finrank F (Submodule.span F ({v} : Set (Fin n → F))) = 1 :=
    finrank_span_singleton hv0
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq A (Submodule.span F {v})
  rw [hinf, finrank_bot, add_zero, hspan] at hsum
  exact hsum

private lemma exists_mem_not_mem_of_lt {F : Type*} [Field F] {n : ℕ}
    {A B : Submodule F (Fin n → F)} (hle : A ≤ B)
    (hlt : Module.finrank F A < Module.finrank F B) :
    ∃ v ∈ B, v ∉ A := by
  by_contra h
  push Not at h
  have hBA : B ≤ A := fun v hv => h v hv
  have heq : A = B := le_antisymm hle hBA
  rw [heq] at hlt
  exact lt_irrefl _ hlt

/-- Every flag has exactly `q = Fintype.card F` neighbors under `AdjFlag i`. -/
private lemma card_adjFinset {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (i : Fin (n - 1)) (V : CompleteFlag F n) :
    (adjFinset i V).card = Fintype.card F := by
  let k0 : Fin (n + 1) := ⟨i.val, by omega⟩
  let k1 : Fin (n + 1) := ⟨i.val + 1, by omega⟩
  let k2 : Fin (n + 1) := ⟨i.val + 2, by omega⟩
  let A := V.subspace k0
  let L0 := V.subspace k1
  let B := V.subspace k2
  have hAL : A ≤ L0 := V.mono (by change i.val ≤ i.val + 1; omega)
  have hLB : L0 ≤ B := V.mono (by change i.val + 1 ≤ i.val + 2; omega)
  have hdimA : Module.finrank F A = i.val := V.finrank_eq k0
  have hdimL : Module.finrank F L0 = i.val + 1 := V.finrank_eq k1
  have hdimB : Module.finrank F B = i.val + 2 := V.finrank_eq k2
  obtain ⟨e1, he1L, he1A⟩ := exists_mem_not_mem_of_lt hAL (by omega)
  obtain ⟨e2, he2B, he2L⟩ := exists_mem_not_mem_of_lt hLB (by omega)
  have hL0_eq : A ⊔ Submodule.span F {e1} = L0 := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact sup_le hAL ((Submodule.span_singleton_le_iff_mem _ _).mpr he1L)
    · rw [finrank_sup_span_singleton A he1A, hdimA, hdimL]
  have hB_eq : L0 ⊔ Submodule.span F {e2} = B := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact sup_le hLB ((Submodule.span_singleton_le_iff_mem _ _).mpr he2B)
    · rw [finrank_sup_span_singleton L0 he2L, hdimL, hdimB]
  let mkSub : F → Submodule F (Fin n → F) := fun c => A ⊔ Submodule.span F {c • e1 + e2}
  have hnotL : ∀ c : F, c • e1 + e2 ∉ L0 := by
    intro c hc
    have h1 : c • e1 ∈ L0 := L0.smul_mem c he1L
    have h2 : (c • e1 + e2) - c • e1 ∈ L0 := L0.sub_mem hc h1
    rw [add_sub_cancel_left] at h2
    exact he2L h2
  have hnotA : ∀ c : F, c • e1 + e2 ∉ A := fun c hc => hnotL c (hAL hc)
  have hmk_leB : ∀ c : F, mkSub c ≤ B := by
    intro c
    exact sup_le (le_trans hAL hLB)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (B.add_mem (B.smul_mem c (hLB he1L)) he2B))
  have hmk_dim : ∀ c : F, Module.finrank F (mkSub c) = k1.val := by
    intro c
    change Module.finrank F (A ⊔ Submodule.span F {c • e1 + e2} : Submodule F (Fin n → F)) = i.val + 1
    rw [finrank_sup_span_singleton A (hnotA c), hdimA]
  have hmk_ne : ∀ c : F, mkSub c ≠ L0 := by
    intro c heq
    have hmem : c • e1 + e2 ∈ mkSub c :=
      Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
    rw [heq] at hmem
    exact hnotL c hmem
  let mkFlag : F → CompleteFlag F n := fun c =>
    replaceStep V k1 (mkSub c)
      (fun k hk => le_trans (V.mono (by change k.val ≤ k0.val; exact Nat.le_of_lt_succ hk)) le_sup_left)
      (fun k hk => le_trans (hmk_leB c) (V.mono (by change k2.val ≤ k.val; exact hk)))
      (hmk_dim c)
  symm
  rw [← Finset.card_univ]
  refine Finset.card_bij (fun c _ => mkFlag c) ?_ ?_ ?_
  · intro c _
    rw [mem_adjFinset]
    refine ⟨?_, ?_⟩
    · intro k hk
      have hne : k ≠ k1 := fun h => hk (congrArg Fin.val h)
      simp [mkFlag, replaceStep, hne]
    · simp only [mkFlag, replaceStep, k1, ↓reduceIte]
      exact (hmk_ne c).symm
  · intro c1 _ c2 _ heq
    have hsub : mkSub c1 = mkSub c2 := by
      have := congrArg (fun U : CompleteFlag F n => U.subspace k1) heq
      simpa [mkFlag, replaceStep] using this
    have hmem : c1 • e1 + e2 ∈ mkSub c2 := by
      rw [← hsub]
      exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
    rw [Submodule.mem_sup] at hmem
    rcases hmem with ⟨a, haA, w, hw, hsum⟩
    rw [Submodule.mem_span_singleton] at hw
    rcases hw with ⟨t, rfl⟩
    have ht : t = 1 := by
      by_contra hne
      have h1t : (1 - t) • e2 = a + (t * c2 - c1) • e1 := by
        rw [sub_smul, one_smul, sub_smul, mul_smul]
        have h' : a + t • (c2 • e1 + e2) = c1 • e1 + e2 := hsum
        rw [smul_add] at h'
        have hsub' : e2 - t • e2 = a + (t • (c2 • e1) - c1 • e1) := by
          rw [← sub_eq_zero]
          have : (a + (t • (c2 • e1) + t • e2)) - (c1 • e1 + e2) = 0 := by rw [h', sub_self]
          calc e2 - t • e2 - (a + (t • (c2 • e1) - c1 • e1))
              = -((a + (t • (c2 • e1) + t • e2)) - (c1 • e1 + e2)) := by abel
            _ = 0 := by rw [this, neg_zero]
        exact hsub'
      have hmemL : (1 - t) • e2 ∈ L0 := by
        rw [h1t]
        exact L0.add_mem (hAL haA) (L0.smul_mem _ he1L)
      have h1t_ne : (1 : F) - t ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      have := L0.smul_mem (1 - t)⁻¹ hmemL
      rw [smul_smul, inv_mul_cancel₀ h1t_ne, one_smul] at this
      exact he2L this
    subst ht
    simp only [one_smul] at hsum
    have hdiff : (c1 - c2) • e1 = a := by
      rw [sub_smul]
      have : (a + (c2 • e1 + e2)) - (c2 • e1 + e2) = (c1 • e1 + e2) - (c2 • e1 + e2) :=
        congrArg (· - (c2 • e1 + e2)) hsum
      simpa using this.symm
    by_contra hcne
    have hsub_ne : c1 - c2 ≠ 0 := sub_ne_zero.mpr hcne
    have hmemA : e1 ∈ A := by
      have := A.smul_mem (c1 - c2)⁻¹ (hdiff ▸ haA)
      rwa [smul_smul, inv_mul_cancel₀ hsub_ne, one_smul] at this
    exact he1A hmemA
  · intro W hW
    rw [mem_adjFinset] at hW
    let M := W.subspace k1
    have hAM : A ≤ M := by
      have := W.mono (show k0 ≤ k1 by change i.val ≤ i.val + 1; omega)
      rwa [← hW.1 k0 (by change i.val ≠ i.val + 1; omega)] at this
    have hMB : M ≤ B := by
      have := W.mono (show k1 ≤ k2 by change i.val + 1 ≤ i.val + 2; omega)
      rwa [← hW.1 k2 (by change i.val + 2 ≠ i.val + 1; omega)] at this
    have hdimM : Module.finrank F M = i.val + 1 := W.finrank_eq k1
    have hM_not_le : ¬(M ≤ L0) := by
      intro hle
      exact hW.2 (Submodule.eq_of_le_of_finrank_eq hle (by rw [hdimM, hdimL])).symm
    rw [SetLike.not_le_iff_exists] at hM_not_le
    obtain ⟨v, hvM, hvL⟩ := hM_not_le
    have hvB : v ∈ L0 ⊔ Submodule.span F {e2} := hB_eq.symm ▸ hMB hvM
    rw [Submodule.mem_sup] at hvB
    rcases hvB with ⟨u, huL, w, hw, huv⟩
    rw [Submodule.mem_span_singleton] at hw
    rcases hw with ⟨y, rfl⟩
    have hy : y ≠ 0 := by
      intro hy0
      subst hy0
      simp only [zero_smul, add_zero] at huv
      exact hvL (huv ▸ huL)
    have huL' : u ∈ A ⊔ Submodule.span F {e1} := hL0_eq.symm ▸ huL
    rw [Submodule.mem_sup] at huL'
    rcases huL' with ⟨a, haA, w1, hw1, hau⟩
    rw [Submodule.mem_span_singleton] at hw1
    rcases hw1 with ⟨x, rfl⟩
    refine ⟨y⁻¹ * x, Finset.mem_univ _, ?_⟩
    have hvec : (y⁻¹ * x) • e1 + e2 ∈ M := by
      have hv_a : v - a ∈ M := M.sub_mem hvM (hAM haA)
      have hsc : y⁻¹ • (v - a) ∈ M := M.smul_mem y⁻¹ hv_a
      have heq_v : v - a = x • e1 + y • e2 := by
        rw [← huv, ← hau]
        abel
      rw [heq_v, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hy, one_smul] at hsc
      exact hsc
    have hle : mkSub (y⁻¹ * x) ≤ M :=
      sup_le hAM ((Submodule.span_singleton_le_iff_mem _ _).mpr hvec)
    have hMeq : mkSub (y⁻¹ * x) = M :=
      Submodule.eq_of_le_of_finrank_eq hle (by rw [hmk_dim, hdimM])
    apply completeFlag_ext
    intro k
    by_cases hk : k = k1
    · subst hk; simpa [mkFlag, replaceStep] using hMeq
    · have hkval : k.val ≠ i.val + 1 := fun h => hk (Fin.ext h)
      simp only [mkFlag, replaceStep, hk, ↓reduceIte]
      exact hW.1 k hkval

/-- Part 2: Iwahori–Hecke quadratic relation $T_{s_i}^2 = (q - 1) T_{s_i} + q \cdot 1$. -/
private lemma heckeOp_sq {F : Type*} [Field F] [Fintype F] {n : ℕ} (i : Fin (n - 1)) :
    heckeOp (F := F) i * heckeOp (F := F) i =
      ((Fintype.card F : ℤ) - 1) • heckeOp (F := F) i +
        (Fintype.card F : ℤ) • (1 : Module.End ℤ (CompleteFlag F n → ℤ)) := by
  ext f V
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
    Module.End.one_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    heckeOp, LinearMap.coe_mk, AddHom.coe_mk]
  have hinner : ∀ U ∈ adjFinset i V,
      ∑ W ∈ adjFinset i U, f W = f V + (∑ W ∈ adjFinset i V, f W) - f U := by
    intro U hU
    rw [mem_adjFinset] at hU
    have : DecidableEq (CompleteFlag F n) := Classical.decEq _
    have hset : adjFinset i U = insert V ((adjFinset i V).erase U) := by
      ext W
      simp only [mem_adjFinset, Finset.mem_insert, Finset.mem_erase]
      constructor
      · intro hUW
        by_cases hVW : W = V
        · exact Or.inl hVW
        · refine Or.inr ⟨(adjFlag_ne hUW).symm, ?_⟩
          refine ⟨fun k hk => (hU.1 k hk).trans (hUW.1 k hk), ?_⟩
          intro heq
          apply hVW
          apply completeFlag_ext
          intro k
          by_cases hk : k.val = i.val + 1
          · have hk' : k = ⟨i.val + 1, by omega⟩ := Fin.ext hk
            rw [hk']; exact heq.symm
          · exact ((hU.1 k hk).trans (hUW.1 k hk)).symm
      · rintro (rfl | ⟨hWU, hVW⟩)
        · exact adjFlag_symm hU
        · refine ⟨fun k hk => (hU.1 k hk).symm.trans (hVW.1 k hk), ?_⟩
          intro heq
          apply hWU
          apply completeFlag_ext
          intro k
          by_cases hk : k.val = i.val + 1
          · have hk' : k = ⟨i.val + 1, by omega⟩ := Fin.ext hk
            rw [hk']; exact heq.symm
          · exact ((hU.1 k hk).symm.trans (hVW.1 k hk)).symm
    have hVnot : V ∉ (adjFinset i V).erase U := by
      simp only [Finset.mem_erase, mem_adjFinset]
      intro h
      exact h.2.2 rfl
    have hUmem : U ∈ adjFinset i V := mem_adjFinset.mpr hU
    rw [hset, Finset.sum_insert hVnot]
    have herase := Finset.add_sum_erase (adjFinset i V) f hUmem
    omega
  rw [Finset.sum_congr rfl hinner]
  have hsplit : ∑ U ∈ adjFinset i V, (f V + (∑ W ∈ adjFinset i V, f W) - f U) =
      ∑ _U ∈ adjFinset i V, (f V + ∑ W ∈ adjFinset i V, f W) - ∑ U ∈ adjFinset i V, f U :=
    Finset.sum_sub_distrib _ _
  rw [hsplit, Finset.sum_const, card_adjFinset i V, nsmul_eq_mul]
  rw [mul_add, sub_mul, one_mul]
  abel

/-- Part 3: Far commutation $T_{s_i} T_{s_j} = T_{s_j} T_{s_i}$ for $i + 1 < j$. -/
private lemma heckeOp_comm_far {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (i j : Fin (n - 1)) (hij : i.val + 1 < j.val) :
    heckeOp (F := F) i * heckeOp (F := F) j = heckeOp (F := F) j * heckeOp (F := F) i := by
  ext f V
  simp only [Module.End.mul_apply, heckeOp, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  let ki : Fin (n + 1) := ⟨i.val + 1, by omega⟩
  let kj : Fin (n + 1) := ⟨j.val + 1, by omega⟩
  have hmk : ∀ (U W : CompleteFlag F n), AdjFlag i V U → AdjFlag j U W →
      ∃ U' : CompleteFlag F n,
        AdjFlag j V U' ∧ AdjFlag i U' W ∧
        (∀ k : Fin (n + 1), U'.subspace k = if k = kj then W.subspace kj else V.subspace k) := by
    intro U W hVU hUW
    have hlo : ∀ k : Fin (n + 1), k < kj → V.subspace k ≤ W.subspace kj := by
      intro k hk
      have hk_le : k.val ≤ j.val := Nat.le_of_lt_succ hk
      have hkj_ne : j.val ≠ i.val + 1 := by omega
      have h1 : V.subspace k ≤ V.subspace ⟨j.val, by omega⟩ :=
        V.mono (by change k.val ≤ j.val; exact hk_le)
      have h2 : V.subspace ⟨j.val, by omega⟩ = U.subspace ⟨j.val, by omega⟩ :=
        hVU.1 ⟨j.val, by omega⟩ hkj_ne
      have h3 : U.subspace ⟨j.val, by omega⟩ = W.subspace ⟨j.val, by omega⟩ :=
        hUW.1 ⟨j.val, by omega⟩ (by change j.val ≠ j.val + 1; omega)
      have h4 : W.subspace ⟨j.val, by omega⟩ ≤ W.subspace kj :=
        W.mono (by change j.val ≤ j.val + 1; omega)
      exact le_trans h1 (h2 ▸ h3 ▸ h4)
    have hhi : ∀ k : Fin (n + 1), kj < k → W.subspace kj ≤ V.subspace k := by
      intro k hk
      have hk_ge : j.val + 2 ≤ k.val := hk
      have h1 : W.subspace kj ≤ W.subspace k := W.mono (le_of_lt hk)
      have h2 : U.subspace k = W.subspace k := hUW.1 k (by omega)
      have h3 : V.subspace k = U.subspace k := hVU.1 k (by omega)
      exact h3 ▸ h2 ▸ h1
    let U' : CompleteFlag F n := replaceStep V kj (W.subspace kj) hlo hhi (W.finrank_eq kj)
    refine ⟨U', ?_, ?_, fun _ => rfl⟩
    · refine ⟨?_, ?_⟩
      · intro k hk
        have hne : k ≠ kj := fun h => hk (congrArg Fin.val h)
        simp [U', replaceStep, hne]
      · simp only [U', replaceStep, kj, ↓reduceIte]
        have hVU_j : V.subspace kj = U.subspace kj := hVU.1 kj (by change j.val + 1 ≠ i.val + 1; omega)
        change V.subspace kj ≠ W.subspace kj
        rw [hVU_j]
        exact hUW.2
    · refine ⟨?_, ?_⟩
      · intro k hk
        by_cases hkj : k = kj
        · subst hkj; simp [U', replaceStep]
        · simp only [U', replaceStep, hkj, ↓reduceIte]
          have hkj_val : k.val ≠ j.val + 1 := fun h => hkj (Fin.ext h)
          exact (hVU.1 k hk).trans (hUW.1 k hkj_val)
      · have hne : ki ≠ kj := fun h => by have := congrArg Fin.val h; dsimp [ki, kj] at this; omega
        change (if ki = kj then W.subspace kj else V.subspace ki) ≠ W.subspace ki
        simp only [hne, ↓reduceIte]
        have hUW_i : U.subspace ki = W.subspace ki :=
          hUW.1 ki (by change i.val + 1 ≠ j.val + 1; omega)
        rw [← hUW_i]
        exact hVU.2
  have hmk_rev : ∀ (U' W : CompleteFlag F n), AdjFlag j V U' → AdjFlag i U' W →
      ∃ U : CompleteFlag F n,
        AdjFlag i V U ∧ AdjFlag j U W ∧
        (∀ k : Fin (n + 1), U.subspace k = if k = ki then W.subspace ki else V.subspace k) := by
    intro U' W hVU' hU'W
    have hlo : ∀ k : Fin (n + 1), k < ki → V.subspace k ≤ W.subspace ki := by
      intro k hk
      have hk_le : k.val ≤ i.val := Nat.le_of_lt_succ hk
      have h1 : V.subspace k ≤ V.subspace ⟨i.val, by omega⟩ :=
        V.mono (by change k.val ≤ i.val; exact hk_le)
      have h2 : V.subspace ⟨i.val, by omega⟩ = U'.subspace ⟨i.val, by omega⟩ :=
        hVU'.1 ⟨i.val, by omega⟩ (by change i.val ≠ j.val + 1; omega)
      have h3 : U'.subspace ⟨i.val, by omega⟩ = W.subspace ⟨i.val, by omega⟩ :=
        hU'W.1 ⟨i.val, by omega⟩ (by change i.val ≠ i.val + 1; omega)
      have h4 : W.subspace ⟨i.val, by omega⟩ ≤ W.subspace ki :=
        W.mono (by change i.val ≤ i.val + 1; omega)
      exact le_trans h1 (h2 ▸ h3 ▸ h4)
    have hhi : ∀ k : Fin (n + 1), ki < k → W.subspace ki ≤ V.subspace k := by
      intro k hk
      have h1 : W.subspace ki ≤ W.subspace ⟨i.val + 2, by omega⟩ :=
        W.mono (by change i.val + 1 ≤ i.val + 2; omega)
      have h2 : U'.subspace ⟨i.val + 2, by omega⟩ = W.subspace ⟨i.val + 2, by omega⟩ :=
        hU'W.1 ⟨i.val + 2, by omega⟩ (by change i.val + 2 ≠ i.val + 1; omega)
      have h3 : V.subspace ⟨i.val + 2, by omega⟩ = U'.subspace ⟨i.val + 2, by omega⟩ :=
        hVU'.1 ⟨i.val + 2, by omega⟩ (by change i.val + 2 ≠ j.val + 1; omega)
      have h4 : V.subspace ⟨i.val + 2, by omega⟩ ≤ V.subspace k :=
        V.mono (by change i.val + 2 ≤ k.val; exact hk)
      exact le_trans (h3 ▸ h2 ▸ h1) h4
    let U : CompleteFlag F n := replaceStep V ki (W.subspace ki) hlo hhi (W.finrank_eq ki)
    refine ⟨U, ?_, ?_, fun _ => rfl⟩
    · refine ⟨?_, ?_⟩
      · intro k hk
        have hne : k ≠ ki := fun h => hk (congrArg Fin.val h)
        simp [U, replaceStep, hne]
      · simp only [U, replaceStep, ki, ↓reduceIte]
        have hVU'_i : V.subspace ki = U'.subspace ki :=
          hVU'.1 ki (by change i.val + 1 ≠ j.val + 1; omega)
        change V.subspace ki ≠ W.subspace ki
        rw [hVU'_i]
        exact hU'W.2
    · refine ⟨?_, ?_⟩
      · intro k hk
        by_cases hki : k = ki
        · subst hki; simp [U, replaceStep]
        · simp only [U, replaceStep, hki, ↓reduceIte]
          have hki_val : k.val ≠ i.val + 1 := fun h => hki (Fin.ext h)
          exact (hVU'.1 k hk).trans (hU'W.1 k hki_val)
      · have hne : kj ≠ ki := fun h => by have := congrArg Fin.val h; dsimp [ki, kj] at this; omega
        change (if kj = ki then W.subspace ki else V.subspace kj) ≠ W.subspace kj
        simp only [hne, ↓reduceIte]
        have hU'W_j : U'.subspace kj = W.subspace kj :=
          hU'W.1 kj (by change j.val + 1 ≠ i.val + 1; omega)
        rw [← hU'W_j]
        exact hVU'.2
  refine Finset.sum_bij
    (fun p hp =>
      have hp' := Finset.mem_sigma.mp hp
      ⟨(hmk p.1 p.2 (mem_adjFinset.mp hp'.1) (mem_adjFinset.mp hp'.2)).choose, p.2⟩)
    ?_ ?_ ?_ ?_
  · intro p hp
    have hp' := Finset.mem_sigma.mp hp
    have hspec := (hmk p.1 p.2 (mem_adjFinset.mp hp'.1) (mem_adjFinset.mp hp'.2)).choose_spec
    exact Finset.mem_sigma.mpr ⟨mem_adjFinset.mpr hspec.1, mem_adjFinset.mpr hspec.2.1⟩
  · intro p1 hp1 p2 hp2 heq
    have hp1' := Finset.mem_sigma.mp hp1
    have hp2' := Finset.mem_sigma.mp hp2
    have h2 : p1.2 = p2.2 := by
      cases p1; cases p2
      exact congrArg Sigma.snd heq
    have h1 : p1.1 = p2.1 := by
      apply completeFlag_ext
      intro k
      by_cases hki : k.val = i.val + 1
      · have hki' : k = ki := Fin.ext hki
        subst hki'
        have h1w := (mem_adjFinset.mp hp1'.2).1 ki (by change i.val + 1 ≠ j.val + 1; omega)
        have h2w := (mem_adjFinset.mp hp2'.2).1 ki (by change i.val + 1 ≠ j.val + 1; omega)
        rw [h1w, h2w, h2]
      · exact ((mem_adjFinset.mp hp1'.1).1 k hki).symm.trans ((mem_adjFinset.mp hp2'.1).1 k hki)
    cases p1; cases p2
    simp only at h1 h2
    subst h1; subst h2; rfl
  · intro q hq
    have hq' := Finset.mem_sigma.mp hq
    obtain ⟨U, hVU, hUW, _⟩ := hmk_rev q.1 q.2 (mem_adjFinset.mp hq'.1) (mem_adjFinset.mp hq'.2)
    refine ⟨⟨U, q.2⟩, Finset.mem_sigma.mpr ⟨mem_adjFinset.mpr hVU, mem_adjFinset.mpr hUW⟩, ?_⟩
    have hspec := (hmk U q.2 hVU hUW).choose_spec
    have hU' : (hmk U q.2 hVU hUW).choose = q.1 := by
      apply completeFlag_ext
      intro k
      rw [hspec.2.2 k]
      by_cases hkj : k = kj
      · subst hkj
        simp only [↓reduceIte]
        exact ((mem_adjFinset.mp hq'.2).1 kj (by change j.val + 1 ≠ i.val + 1; omega)).symm
      · simp only [hkj, ↓reduceIte]
        exact (mem_adjFinset.mp hq'.1).1 k (fun h => hkj (Fin.ext h))
    cases q
    simp only [Sigma.mk.inj_iff, heq_eq_eq, and_true]
    exact hU'
  · intro _ _; rfl

/-- Part 4: Braid relation $T_{s_i} T_{s_{i+1}} T_{s_i} = T_{s_{i+1}} T_{s_i} T_{s_{i+1}}$. -/
private lemma heckeOp_braid {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (i j : Fin (n - 1)) (hij : j.val = i.val + 1) :
    heckeOp (F := F) i * heckeOp (F := F) j * heckeOp (F := F) i =
      heckeOp (F := F) j * heckeOp (F := F) i * heckeOp (F := F) j := by
  ext f V
  simp only [Module.End.mul_apply, heckeOp, LinearMap.coe_mk, AddHom.coe_mk]
  -- Flatten triple sums into Sigma finsets
  have hflat : ∀ (a b c : Fin (n - 1)),
      (∑ U1 ∈ adjFinset a V, ∑ U2 ∈ adjFinset b U1, ∑ W ∈ adjFinset c U2, f W) =
        ∑ t ∈ ((adjFinset a V).sigma (fun U1 => adjFinset b U1)).sigma (fun p => adjFinset c p.2),
          f t.2 := by
    intro a b c
    rw [Finset.sum_sigma', Finset.sum_sigma']
  rw [hflat i j i, hflat j i j]
  let k0 : Fin (n + 1) := ⟨i.val, by omega⟩
  let k1 : Fin (n + 1) := ⟨i.val + 1, by omega⟩
  let k2 : Fin (n + 1) := ⟨i.val + 2, by omega⟩
  let k3 : Fin (n + 1) := ⟨i.val + 3, by omega⟩
  -- Helper: from an LHS triple (U1, U2, W), deduce the geometric position of (V, W) and build RHS (U1', U2')
  have hlhs_to_rhs : ∀ (U1 U2 W : CompleteFlag F n),
      AdjFlag i V U1 → AdjFlag j U1 U2 → AdjFlag i U2 W →
      ∃ (U1' U2' : CompleteFlag F n),
        AdjFlag j V U1' ∧ AdjFlag i U1' U2' ∧ AdjFlag j U2' W ∧
        U1'.subspace k2 = V.subspace k1 ⊔ W.subspace k1 ∧
        U2'.subspace k2 = V.subspace k1 ⊔ W.subspace k1 ∧
        U1.subspace k1 = V.subspace k2 ⊓ W.subspace k2 ∧
        U2.subspace k1 = V.subspace k2 ⊓ W.subspace k2 := by
    intro U1 U2 W h1 h2 h3
    have hL_ne : V.subspace k1 ≠ U1.subspace k1 := h1.2
    have hP_eq1 : V.subspace k2 = U1.subspace k2 := h1.1 k2 (by change i.val + 2 ≠ i.val + 1; omega)
    have hL'_eq : U1.subspace k1 = U2.subspace k1 := h2.1 k1 (by change i.val + 1 ≠ j.val + 1; omega)
    have hP_ne : U1.subspace k2 ≠ U2.subspace k2 := by
      simpa [k2, hij] using h2.2
    have hP'_eq : U2.subspace k2 = W.subspace k2 := h3.1 k2 (by change i.val + 2 ≠ i.val + 1; omega)
    have hL''_ne : U2.subspace k1 ≠ W.subspace k1 := h3.2
    have hV0_eq : V.subspace k0 = W.subspace k0 := by
      have a1 := h1.1 k0 (by change i.val ≠ i.val + 1; omega)
      have a2 := h2.1 k0 (by change i.val ≠ j.val + 1; omega)
      have a3 := h3.1 k0 (by change i.val ≠ i.val + 1; omega)
      exact a1.trans (a2.trans a3)
    have hV3_eq : V.subspace k3 = W.subspace k3 := by
      have a1 := h1.1 k3 (by change i.val + 3 ≠ i.val + 1; omega)
      have a2 := h2.1 k3 (by change i.val + 3 ≠ j.val + 1; omega)
      have a3 := h3.1 k3 (by change i.val + 3 ≠ i.val + 1; omega)
      exact a1.trans (a2.trans a3)
    have hP_ne_W : V.subspace k2 ≠ W.subspace k2 := by
      rw [hP_eq1, ← hP'_eq]; exact hP_ne
    -- V.subspace k1 ≰ W.subspace k2
    have hL_not_P' : ¬(V.subspace k1 ≤ W.subspace k2) := by
      intro hle
      have hL'_le_P : U1.subspace k1 ≤ V.subspace k2 := by
        rw [hP_eq1]; exact U1.mono (by change i.val + 1 ≤ i.val + 2; omega)
      have hL'_le_P' : U1.subspace k1 ≤ W.subspace k2 := by
        rw [hL'_eq, ← hP'_eq]; exact U2.mono (by change i.val + 1 ≤ i.val + 2; omega)
      have hsup_le : V.subspace k1 ⊔ U1.subspace k1 ≤ V.subspace k2 ⊓ W.subspace k2 :=
        sup_le (le_inf (V.mono (by change i.val + 1 ≤ i.val + 2; omega)) hle) (le_inf hL'_le_P hL'_le_P')
      have hdim_sup : i.val + 2 ≤ Module.finrank F (V.subspace k1 ⊔ U1.subspace k1 : Submodule F (Fin n → F)) := by
        have hlt : V.subspace k1 < V.subspace k1 ⊔ U1.subspace k1 := by
          refine lt_of_le_of_ne le_sup_left ?_
          intro heq
          have hle' : U1.subspace k1 ≤ V.subspace k1 := heq ▸ le_sup_right
          exact hL_ne (Submodule.eq_of_le_of_finrank_eq hle' (by rw [U1.finrank_eq, V.finrank_eq])).symm
        have h1lt := Submodule.finrank_lt_finrank_of_lt hlt
        rw [V.finrank_eq k1] at h1lt
        exact h1lt
      have hinf_le : Module.finrank F (V.subspace k2 ⊓ W.subspace k2 : Submodule F (Fin n → F)) ≤ i.val + 2 := by
        have := Submodule.finrank_mono (inf_le_left : V.subspace k2 ⊓ W.subspace k2 ≤ V.subspace k2)
        rwa [V.finrank_eq k2] at this
      have hdim_inf : Module.finrank F (V.subspace k2 ⊓ W.subspace k2 : Submodule F (Fin n → F)) = i.val + 2 :=
        le_antisymm hinf_le (le_trans hdim_sup (Submodule.finrank_mono hsup_le))
      have h1eq : V.subspace k2 ⊓ W.subspace k2 = V.subspace k2 :=
        Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [hdim_inf, V.finrank_eq k2])
      have h2eq : V.subspace k2 ⊓ W.subspace k2 = W.subspace k2 :=
        Submodule.eq_of_le_of_finrank_eq inf_le_right (by rw [hdim_inf, W.finrank_eq k2])
      exact hP_ne_W (h1eq.symm.trans h2eq)
    -- W.subspace k1 ≰ V.subspace k2
    have hL''_not_P : ¬(W.subspace k1 ≤ V.subspace k2) := by
      intro hle
      have hL'_le_P : U2.subspace k1 ≤ V.subspace k2 := by
        rw [← hL'_eq, hP_eq1]; exact U1.mono (by change i.val + 1 ≤ i.val + 2; omega)
      have hL'_le_P' : U2.subspace k1 ≤ W.subspace k2 := by
        rw [← hP'_eq]; exact U2.mono (by change i.val + 1 ≤ i.val + 2; omega)
      have hsup_le : U2.subspace k1 ⊔ W.subspace k1 ≤ V.subspace k2 ⊓ W.subspace k2 :=
        sup_le (le_inf hL'_le_P hL'_le_P') (le_inf hle (W.mono (by change i.val + 1 ≤ i.val + 2; omega)))
      have hdim_sup : i.val + 2 ≤ Module.finrank F (U2.subspace k1 ⊔ W.subspace k1 : Submodule F (Fin n → F)) := by
        have hlt : U2.subspace k1 < U2.subspace k1 ⊔ W.subspace k1 := by
          refine lt_of_le_of_ne le_sup_left ?_
          intro heq
          have hle' : W.subspace k1 ≤ U2.subspace k1 := heq ▸ le_sup_right
          exact hL''_ne (Submodule.eq_of_le_of_finrank_eq hle' (by rw [W.finrank_eq, U2.finrank_eq])).symm
        have h1lt := Submodule.finrank_lt_finrank_of_lt hlt
        rw [U2.finrank_eq k1] at h1lt
        exact h1lt
      have hinf_le : Module.finrank F (V.subspace k2 ⊓ W.subspace k2 : Submodule F (Fin n → F)) ≤ i.val + 2 := by
        have := Submodule.finrank_mono (inf_le_left : V.subspace k2 ⊓ W.subspace k2 ≤ V.subspace k2)
        rwa [V.finrank_eq k2] at this
      have hdim_inf : Module.finrank F (V.subspace k2 ⊓ W.subspace k2 : Submodule F (Fin n → F)) = i.val + 2 :=
        le_antisymm hinf_le (le_trans hdim_sup (Submodule.finrank_mono hsup_le))
      have h1eq : V.subspace k2 ⊓ W.subspace k2 = V.subspace k2 :=
        Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [hdim_inf, V.finrank_eq k2])
      have h2eq : V.subspace k2 ⊓ W.subspace k2 = W.subspace k2 :=
        Submodule.eq_of_le_of_finrank_eq inf_le_right (by rw [hdim_inf, W.finrank_eq k2])
      exact hP_ne_W (h1eq.symm.trans h2eq)
    -- U1.subspace k1 = V.subspace k2 ⊓ W.subspace k2
    have hU1_eq : U1.subspace k1 = V.subspace k2 ⊓ W.subspace k2 := by
      have hle : U1.subspace k1 ≤ V.subspace k2 ⊓ W.subspace k2 :=
        le_inf (hP_eq1 ▸ U1.mono (by change i.val + 1 ≤ i.val + 2; omega))
          (hL'_eq ▸ hP'_eq ▸ U2.mono (by change i.val + 1 ≤ i.val + 2; omega))
      have hlt : V.subspace k2 ⊓ W.subspace k2 < V.subspace k2 := by
        refine lt_of_le_of_ne inf_le_left ?_
        intro heq
        have hle' : V.subspace k2 ≤ W.subspace k2 := heq ▸ inf_le_right
        exact hP_ne_W (Submodule.eq_of_le_of_finrank_eq hle' (by rw [V.finrank_eq, W.finrank_eq]))
      have hdim_lt := Submodule.finrank_lt_finrank_of_lt hlt
      rw [V.finrank_eq k2] at hdim_lt
      have hdim_ge : i.val + 1 ≤ Module.finrank F (V.subspace k2 ⊓ W.subspace k2 : Submodule F (Fin n → F)) := by
        have := Submodule.finrank_mono hle
        rwa [U1.finrank_eq k1] at this
      have hdim_lt' : Module.finrank F (V.subspace k2 ⊓ W.subspace k2 : Submodule F (Fin n → F)) < i.val + 2 := hdim_lt
      exact Submodule.eq_of_le_of_finrank_eq hle (by rw [U1.finrank_eq k1]; change i.val + 1 = _; omega)
    -- Compute dim(V.subspace k1 ⊔ W.subspace k1) = i + 2
    have hL_ne_W : V.subspace k1 ≠ W.subspace k1 := fun heq =>
      hL_not_P' (heq ▸ W.mono (by change i.val + 1 ≤ i.val + 2; omega))
    have hinf_L : V.subspace k1 ⊓ W.subspace k1 = V.subspace k0 := by
      have hle : V.subspace k0 ≤ V.subspace k1 ⊓ W.subspace k1 :=
        le_inf (V.mono (by change i.val ≤ i.val + 1; omega))
          (hV0_eq ▸ W.mono (by change i.val ≤ i.val + 1; omega))
      have hlt : V.subspace k1 ⊓ W.subspace k1 < V.subspace k1 := by
        refine lt_of_le_of_ne inf_le_left ?_
        intro heq
        have hle' : V.subspace k1 ≤ W.subspace k1 := heq ▸ inf_le_right
        exact hL_ne_W (Submodule.eq_of_le_of_finrank_eq hle' (by rw [V.finrank_eq, W.finrank_eq]))
      have hdim_lt := Submodule.finrank_lt_finrank_of_lt hlt
      rw [V.finrank_eq k1] at hdim_lt
      have hdim_ge := Submodule.finrank_mono hle
      rw [V.finrank_eq k0] at hdim_ge
      exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [V.finrank_eq k0]; dsimp [k0, k1] at hdim_lt hdim_ge ⊢; omega)).symm
    let Q := V.subspace k1 ⊔ W.subspace k1
    have hdimQ : Module.finrank F Q = k2.val := by
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq (V.subspace k1) (W.subspace k1)
      rw [hinf_L, V.finrank_eq k1, W.finrank_eq k1, V.finrank_eq k0] at hsum
      have hsum' : Module.finrank F (V.subspace k1 ⊔ W.subspace k1 : Submodule F (Fin n → F)) + i.val =
          (i.val + 1) + (i.val + 1) := hsum
      change Module.finrank F (V.subspace k1 ⊔ W.subspace k1 : Submodule F (Fin n → F)) = i.val + 2
      omega
    have hQ_le_V3 : Q ≤ V.subspace k3 :=
      sup_le (V.mono (by change i.val + 1 ≤ i.val + 3; omega))
        (hV3_eq ▸ W.mono (by change i.val + 1 ≤ i.val + 3; omega))
    let U1' : CompleteFlag F n := replaceStep V k2 Q
      (fun k hk => le_trans (V.mono (by change k.val ≤ k1.val; exact Nat.le_of_lt_succ hk)) le_sup_left)
      (fun k hk => le_trans hQ_le_V3 (V.mono (by change k3.val ≤ k.val; exact hk)))
      hdimQ
    let U2' : CompleteFlag F n := replaceStep W k2 Q
      (fun k hk => le_trans (W.mono (by change k.val ≤ k1.val; exact Nat.le_of_lt_succ hk)) le_sup_right)
      (fun k hk => le_trans (hV3_eq ▸ hQ_le_V3) (W.mono (by change k3.val ≤ k.val; exact hk)))
      hdimQ
    have hVW_other : ∀ k : Fin (n + 1), k.val ≠ i.val + 1 → k.val ≠ i.val + 2 →
        V.subspace k = W.subspace k := by
      intro k hk1 hk2
      have a1 := h1.1 k hk1
      have a2 := h2.1 k (by omega)
      have a3 := h3.1 k hk1
      exact a1.trans (a2.trans a3)
    refine ⟨U1', U2', ?_, ?_, ?_, by simp [U1', replaceStep, Q], by simp [U2', replaceStep, Q], hU1_eq, hL'_eq ▸ hU1_eq⟩
    · refine ⟨?_, ?_⟩
      · intro k hk
        have hne : k ≠ k2 := fun h => hk (by rw [h]; change i.val + 2 = j.val + 1; omega)
        simp [U1', replaceStep, hne]
      · have hk2j : (⟨j.val + 1, by omega⟩ : Fin (n + 1)) = k2 := Fin.ext (by dsimp [k2]; omega)
        rw [hk2j]
        simp only [U1', replaceStep, ↓reduceIte]
        intro heq
        exact hL''_not_P (heq ▸ le_sup_right)
    · refine ⟨?_, ?_⟩
      · intro k hk
        by_cases hk2 : k = k2
        · subst hk2; simp [U1', U2', replaceStep]
        · simp only [U1', U2', replaceStep, hk2, ↓reduceIte]
          exact hVW_other k hk (fun h => hk2 (Fin.ext h))
      · have hne : k1 ≠ k2 := fun h => by have := congrArg Fin.val h; dsimp [k1, k2] at this; omega
        change (if k1 = k2 then Q else V.subspace k1) ≠ (if k1 = k2 then Q else W.subspace k1)
        simp only [hne, ↓reduceIte]
        exact hL_ne_W
    · refine ⟨?_, ?_⟩
      · intro k hk
        have hne : k ≠ k2 := fun h => hk (by rw [h]; change i.val + 2 = j.val + 1; omega)
        simp [U2', replaceStep, hne]
      · have hk2j : (⟨j.val + 1, by omega⟩ : Fin (n + 1)) = k2 := Fin.ext (by dsimp [k2]; omega)
        rw [hk2j]
        simp only [U2', replaceStep, ↓reduceIte]
        intro heq
        exact hL_not_P' (heq ▸ le_sup_left)
  -- Symmetric direction: from an RHS triple (U1', U2', W), build LHS (U1, U2)
  have hrhs_to_lhs : ∀ (U1' U2' W : CompleteFlag F n),
      AdjFlag j V U1' → AdjFlag i U1' U2' → AdjFlag j U2' W →
      ∃ (U1 U2 : CompleteFlag F n),
        AdjFlag i V U1 ∧ AdjFlag j U1 U2 ∧ AdjFlag i U2 W ∧
        U1'.subspace k2 = V.subspace k1 ⊔ W.subspace k1 ∧
        U2'.subspace k2 = V.subspace k1 ⊔ W.subspace k1 := by
    intro U1' U2' W h1 h2 h3
    have hL_eq1 : V.subspace k1 = U1'.subspace k1 := h1.1 k1 (by change i.val + 1 ≠ j.val + 1; omega)
    have hP_ne1 : V.subspace k2 ≠ U1'.subspace k2 := by simpa [k2, hij] using h1.2
    have hL_ne2 : U1'.subspace k1 ≠ U2'.subspace k1 := h2.2
    have hP_eq2 : U1'.subspace k2 = U2'.subspace k2 := h2.1 k2 (by change i.val + 2 ≠ i.val + 1; omega)
    have hL_eq3 : U2'.subspace k1 = W.subspace k1 := h3.1 k1 (by change i.val + 1 ≠ j.val + 1; omega)
    have hP_ne3 : U2'.subspace k2 ≠ W.subspace k2 := by simpa [k2, hij] using h3.2
    have hV0_eq : V.subspace k0 = W.subspace k0 := by
      have a1 := h1.1 k0 (by change i.val ≠ j.val + 1; omega)
      have a2 := h2.1 k0 (by change i.val ≠ i.val + 1; omega)
      have a3 := h3.1 k0 (by change i.val ≠ j.val + 1; omega)
      exact a1.trans (a2.trans a3)
    have hV3_eq : V.subspace k3 = W.subspace k3 := by
      have a1 := h1.1 k3 (by change i.val + 3 ≠ j.val + 1; omega)
      have a2 := h2.1 k3 (by change i.val + 3 ≠ i.val + 1; omega)
      have a3 := h3.1 k3 (by change i.val + 3 ≠ j.val + 1; omega)
      exact a1.trans (a2.trans a3)
    have hL_ne_W : V.subspace k1 ≠ W.subspace k1 := by
      rw [hL_eq1, ← hL_eq3]; exact hL_ne2
    -- U1'.subspace k2 = V.subspace k1 ⊔ W.subspace k1
    have hU1'_eq : U1'.subspace k2 = V.subspace k1 ⊔ W.subspace k1 := by
      have hle : V.subspace k1 ⊔ W.subspace k1 ≤ U1'.subspace k2 :=
        sup_le (hL_eq1 ▸ U1'.mono (by change i.val + 1 ≤ i.val + 2; omega))
          (hL_eq3 ▸ hP_eq2 ▸ U2'.mono (by change i.val + 1 ≤ i.val + 2; omega))
      have hlt : V.subspace k1 < V.subspace k1 ⊔ W.subspace k1 := by
        refine lt_of_le_of_ne le_sup_left ?_
        intro heq
        have hle' : W.subspace k1 ≤ V.subspace k1 := heq ▸ le_sup_right
        exact hL_ne_W (Submodule.eq_of_le_of_finrank_eq hle' (by rw [W.finrank_eq, V.finrank_eq])).symm
      have hdim_lt := Submodule.finrank_lt_finrank_of_lt hlt
      rw [V.finrank_eq k1] at hdim_lt
      have hdim_le := Submodule.finrank_mono hle
      rw [U1'.finrank_eq k2] at hdim_le
      exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [U1'.finrank_eq k2]; dsimp [k1, k2] at hdim_lt hdim_le ⊢; omega)).symm
    have hL_not_P' : ¬(V.subspace k1 ≤ W.subspace k2) := by
      intro hle
      have hsup_le : U1'.subspace k2 ≤ W.subspace k2 := by
        rw [hU1'_eq]
        exact sup_le hle (W.mono (by change i.val + 1 ≤ i.val + 2; omega))
      have heq := Submodule.eq_of_le_of_finrank_eq hsup_le (by rw [U1'.finrank_eq, W.finrank_eq])
      exact hP_ne3 (hP_eq2.symm.trans heq)
    have hL''_not_P : ¬(W.subspace k1 ≤ V.subspace k2) := by
      intro hle
      have hsup_le : U1'.subspace k2 ≤ V.subspace k2 := by
        rw [hU1'_eq]
        exact sup_le (V.mono (by change i.val + 1 ≤ i.val + 2; omega)) hle
      have heq := Submodule.eq_of_le_of_finrank_eq hsup_le (by rw [U1'.finrank_eq, V.finrank_eq])
      exact hP_ne1 heq.symm
    have hP_ne_W : V.subspace k2 ≠ W.subspace k2 := fun heq =>
      hL_not_P' (heq ▸ V.mono (by change i.val + 1 ≤ i.val + 2; omega))
    -- Compute dim(V.subspace k2 ⊓ W.subspace k2) = i + 1
    let R := V.subspace k2 ⊓ W.subspace k2
    have hsup_P : V.subspace k2 ⊔ W.subspace k2 = V.subspace k3 := by
      have hle : V.subspace k2 ⊔ W.subspace k2 ≤ V.subspace k3 :=
        sup_le (V.mono (by change i.val + 2 ≤ i.val + 3; omega))
          (hV3_eq ▸ W.mono (by change i.val + 2 ≤ i.val + 3; omega))
      have hlt : V.subspace k2 < V.subspace k2 ⊔ W.subspace k2 := by
        refine lt_of_le_of_ne le_sup_left ?_
        intro heq
        have hle' : W.subspace k2 ≤ V.subspace k2 := heq ▸ le_sup_right
        exact hP_ne_W (Submodule.eq_of_le_of_finrank_eq hle' (by rw [W.finrank_eq, V.finrank_eq])).symm
      have hdim_lt := Submodule.finrank_lt_finrank_of_lt hlt
      rw [V.finrank_eq k2] at hdim_lt
      have hdim_le := Submodule.finrank_mono hle
      rw [V.finrank_eq k3] at hdim_le
      exact Submodule.eq_of_le_of_finrank_eq hle (by rw [V.finrank_eq k3]; dsimp [k2, k3] at hdim_lt hdim_le ⊢; omega)
    have hdimR : Module.finrank F R = k1.val := by
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq (V.subspace k2) (W.subspace k2)
      rw [hsup_P, V.finrank_eq k2, W.finrank_eq k2, V.finrank_eq k3] at hsum
      have hsum' : (i.val + 3) + Module.finrank F (V.subspace k2 ⊓ W.subspace k2 : Submodule F (Fin n → F)) =
          (i.val + 2) + (i.val + 2) := hsum
      change Module.finrank F (V.subspace k2 ⊓ W.subspace k2 : Submodule F (Fin n → F)) = i.val + 1
      omega
    have hV0_le_R : V.subspace k0 ≤ R :=
      le_inf (V.mono (by change i.val ≤ i.val + 2; omega))
        (hV0_eq ▸ W.mono (by change i.val ≤ i.val + 2; omega))
    let U1 : CompleteFlag F n := replaceStep V k1 R
      (fun k hk => le_trans (V.mono (by change k.val ≤ k0.val; exact Nat.le_of_lt_succ hk)) hV0_le_R)
      (fun k hk => le_trans inf_le_left (V.mono (by change k2.val ≤ k.val; exact hk)))
      hdimR
    let U2 : CompleteFlag F n := replaceStep W k1 R
      (fun k hk => le_trans (W.mono (by change k.val ≤ k0.val; exact Nat.le_of_lt_succ hk)) (hV0_eq ▸ hV0_le_R))
      (fun k hk => le_trans inf_le_right (W.mono (by change k2.val ≤ k.val; exact hk)))
      hdimR
    have hVW_other : ∀ k : Fin (n + 1), k.val ≠ i.val + 1 → k.val ≠ i.val + 2 →
        V.subspace k = W.subspace k := by
      intro k hk1 hk2
      have a1 := h1.1 k (by omega)
      have a2 := h2.1 k hk1
      have a3 := h3.1 k (by omega)
      exact a1.trans (a2.trans a3)
    refine ⟨U1, U2, ?_, ?_, ?_, hU1'_eq, hP_eq2 ▸ hU1'_eq⟩
    · refine ⟨?_, ?_⟩
      · intro k hk
        have hne : k ≠ k1 := fun h => hk (congrArg Fin.val h)
        simp [U1, replaceStep, hne]
      · simp only [U1, replaceStep, k1, ↓reduceIte]
        intro heq
        exact hL_not_P' (heq ▸ inf_le_right)
    · refine ⟨?_, ?_⟩
      · intro k hk
        by_cases hk1 : k = k1
        · subst hk1; simp [U1, U2, replaceStep]
        · simp only [U1, U2, replaceStep, hk1, ↓reduceIte]
          exact hVW_other k (fun h => hk1 (Fin.ext h)) (by omega)
      · have hk2j : (⟨j.val + 1, by omega⟩ : Fin (n + 1)) = k2 := Fin.ext (by dsimp [k2]; omega)
        rw [hk2j]
        have hne : k2 ≠ k1 := fun h => by have := congrArg Fin.val h; dsimp [k1, k2] at this; omega
        simp only [U1, U2, replaceStep, hne, ↓reduceIte]
        exact hP_ne_W
    · refine ⟨?_, ?_⟩
      · intro k hk
        have hne : k ≠ k1 := fun h => hk (congrArg Fin.val h)
        simp [U2, replaceStep, hne]
      · simp only [U2, replaceStep, k1, ↓reduceIte]
        intro heq
        exact hL''_not_P (heq.symm ▸ inf_le_left)
  -- Bijection between LHS triple finset and RHS triple finset preserving the endpoint W
  refine Finset.sum_bij
    (fun t ht =>
      have ht1 := Finset.mem_sigma.mp ht
      have ht2 := Finset.mem_sigma.mp ht1.1
      have hex := hlhs_to_rhs t.1.1 t.1.2 t.2
        (mem_adjFinset.mp ht2.1) (mem_adjFinset.mp ht2.2) (mem_adjFinset.mp ht1.2)
      ⟨⟨hex.choose, hex.choose_spec.choose⟩, t.2⟩)
    ?_ ?_ ?_ ?_
  · intro t ht
    have ht1 := Finset.mem_sigma.mp ht
    have ht2 := Finset.mem_sigma.mp ht1.1
    have hex := hlhs_to_rhs t.1.1 t.1.2 t.2
      (mem_adjFinset.mp ht2.1) (mem_adjFinset.mp ht2.2) (mem_adjFinset.mp ht1.2)
    have hsp := hex.choose_spec.choose_spec
    exact Finset.mem_sigma.mpr
      ⟨Finset.mem_sigma.mpr ⟨mem_adjFinset.mpr hsp.1, mem_adjFinset.mpr hsp.2.1⟩,
       mem_adjFinset.mpr hsp.2.2.1⟩
  · intro t1 ht1 t2 ht2 heq
    have h1a := Finset.mem_sigma.mp ht1
    have h1b := Finset.mem_sigma.mp h1a.1
    have h2a := Finset.mem_sigma.mp ht2
    have h2b := Finset.mem_sigma.mp h2a.1
    have hsp1 := (hlhs_to_rhs t1.1.1 t1.1.2 t1.2
      (mem_adjFinset.mp h1b.1) (mem_adjFinset.mp h1b.2) (mem_adjFinset.mp h1a.2)).choose_spec.choose_spec
    have hsp2 := (hlhs_to_rhs t2.1.1 t2.1.2 t2.2
      (mem_adjFinset.mp h2b.1) (mem_adjFinset.mp h2b.2) (mem_adjFinset.mp h2a.2)).choose_spec.choose_spec
    have hW : t1.2 = t2.2 := by
      cases t1; cases t2; exact congrArg Sigma.snd heq
    have hU1 : t1.1.1 = t2.1.1 := by
      apply completeFlag_ext
      intro k
      by_cases hk : k = k1
      · subst hk; rw [hsp1.2.2.2.2.2.1, hsp2.2.2.2.2.2.1, hW]
      · have hk' : k.val ≠ i.val + 1 := fun h => hk (Fin.ext h)
        exact ((mem_adjFinset.mp h1b.1).1 k hk').symm.trans ((mem_adjFinset.mp h2b.1).1 k hk')
    have hU2 : t1.1.2 = t2.1.2 := by
      apply completeFlag_ext
      intro k
      by_cases hk : k = k1
      · subst hk; rw [hsp1.2.2.2.2.2.2, hsp2.2.2.2.2.2.2, hW]
      · have hk' : k.val ≠ i.val + 1 := fun h => hk (Fin.ext h)
        rw [(mem_adjFinset.mp h1a.2).1 k hk', (mem_adjFinset.mp h2a.2).1 k hk', hW]
    rcases t1 with ⟨⟨a1, b1⟩, c1⟩
    rcases t2 with ⟨⟨a2, b2⟩, c2⟩
    simp only at hU1 hU2 hW
    subst hU1; subst hU2; subst hW; rfl
  · intro s hs
    have hs1 := Finset.mem_sigma.mp hs
    have hs2 := Finset.mem_sigma.mp hs1.1
    obtain ⟨U1, U2, hVU1, hU1U2, hU2W, hU1'k2, hU2'k2⟩ :=
      hrhs_to_lhs s.1.1 s.1.2 s.2
        (mem_adjFinset.mp hs2.1) (mem_adjFinset.mp hs2.2) (mem_adjFinset.mp hs1.2)
    refine ⟨⟨⟨U1, U2⟩, s.2⟩,
      Finset.mem_sigma.mpr
        ⟨Finset.mem_sigma.mpr ⟨mem_adjFinset.mpr hVU1, mem_adjFinset.mpr hU1U2⟩,
         mem_adjFinset.mpr hU2W⟩, ?_⟩
    have hex := hlhs_to_rhs U1 U2 s.2 hVU1 hU1U2 hU2W
    have hsp := hex.choose_spec.choose_spec
    have hA : hex.choose = s.1.1 := by
      apply completeFlag_ext
      intro k
      by_cases hk : k = k2
      · subst hk; rw [hsp.2.2.2.1, hU1'k2]
      · have hk' : k.val ≠ j.val + 1 := fun h => hk (Fin.ext (by dsimp [k2]; omega))
        exact (hsp.1.1 k hk').symm.trans ((mem_adjFinset.mp hs2.1).1 k hk')
    have hB : hex.choose_spec.choose = s.1.2 := by
      apply completeFlag_ext
      intro k
      by_cases hk : k = k2
      · subst hk; rw [hsp.2.2.2.2.1, hU2'k2]
      · have hk' : k.val ≠ j.val + 1 := fun h => hk (Fin.ext (by dsimp [k2]; omega))
        rw [hsp.2.2.1.1 k hk', (mem_adjFinset.mp hs1.2).1 k hk']
    rcases s with ⟨⟨a, b⟩, c⟩
    simp only [Sigma.mk.inj_iff, heq_eq_eq, and_true] at hA hB ⊢
    exact ⟨hA, hB⟩
  · intro _ _; rfl

/-- Standard coordinate flag $0 \subset F e_0 \subset F^2$ in $F^2$. -/
private def stdFlag2_0 (F : Type*) [Field F] : CompleteFlag F 2 where
  subspace k :=
    if k.val = 0 then ⊥
    else if k.val = 1 then Submodule.span F ({Pi.single 0 (1 : F)} : Set (Fin 2 → F))
    else ⊤
  mono a b hab := by
    fin_cases a <;> fin_cases b <;> simp_all
  finrank_eq k := by
    fin_cases k
    · simp
    · simp only [Fin.mk_one, Fin.val_one]
      exact finrank_span_singleton (by
        intro h
        have := congrFun h 0
        simp at this)
    · simp

/-- Second coordinate flag $0 \subset F e_1 \subset F^2$ in $F^2$. -/
private def stdFlag2_1 (F : Type*) [Field F] : CompleteFlag F 2 where
  subspace k :=
    if k.val = 0 then ⊥
    else if k.val = 1 then Submodule.span F ({Pi.single 1 (1 : F)} : Set (Fin 2 → F))
    else ⊤
  mono a b hab := by
    fin_cases a <;> fin_cases b <;> simp_all
  finrank_eq k := by
    fin_cases k
    · simp
    · simp only [Fin.mk_one, Fin.val_one]
      exact finrank_span_singleton (by
        intro h
        have := congrFun h 1
        simp at this)
    · simp

private lemma stdFlag2_ne (F : Type*) [Field F] :
    stdFlag2_0 F ≠ stdFlag2_1 F := by
  intro h
  have h1 := congrArg (fun V : CompleteFlag F 2 => V.subspace 1) h
  have hmem : Pi.single (0 : Fin 2) (1 : F) ∈ (stdFlag2_1 F).subspace 1 := by
    rw [← h1]
    exact Submodule.subset_span (Set.mem_singleton _)
  simp only [stdFlag2_1, Fin.val_one, one_ne_zero, ↓reduceIte, Submodule.mem_span_singleton] at hmem
  rcases hmem with ⟨c, hc⟩
  have h0 := congrFun hc 0
  simp at h0

/-- For $n = 2$, $\mathrm{AdjFlag}\, 0\, V\, W$ is simply $V \neq W$. -/
private lemma adjFlag2_iff {F : Type*} [Field F] (V W : CompleteFlag F 2) :
    AdjFlag (n := 2) ⟨0, by decide⟩ V W ↔ V ≠ W := by
  constructor
  · exact adjFlag_ne
  · intro hne
    have h0 : V.subspace 0 = W.subspace 0 := by
      have hV := Submodule.finrank_eq_zero.mp (V.finrank_eq 0)
      have hW := Submodule.finrank_eq_zero.mp (W.finrank_eq 0)
      exact hV.trans hW.symm
    have h2 : V.subspace 2 = W.subspace 2 := by
      have hV : V.subspace 2 = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [V.finrank_eq 2, Module.finrank_pi]; simp)
      have hW : W.subspace 2 = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [W.finrank_eq 2, Module.finrank_pi]; simp)
      exact hV.trans hW.symm
    refine ⟨?_, ?_⟩
    · intro k hk
      fin_cases k
      · exact h0
      · exfalso; exact hk rfl
      · exact h2
    · intro h1
      apply hne
      apply completeFlag_ext
      intro k
      fin_cases k
      · exact h0
      · exact h1
      · exact h2

/-- $\mathrm{GL}_2(F)$ acts doubly transitively on distinct pairs of flags in $\mathrm{Fl}_2(F)$. -/
private lemma gl2_double_trans {F : Type*} [Field F]
    {V W : CompleteFlag F 2} (hne : V ≠ W) :
    ∃ g : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F),
      flagAction g (stdFlag2_0 F) = V ∧ flagAction g (stdFlag2_1 F) = W := by
  have hV1_dim : Module.finrank F (V.subspace 1) = 1 := V.finrank_eq 1
  have hW1_dim : Module.finrank F (W.subspace 1) = 1 := W.finrank_eq 1
  obtain ⟨v, hvV, hv0⟩ : ∃ v ∈ V.subspace 1, v ≠ 0 := by
    obtain ⟨v, hv, hnb⟩ := exists_mem_not_mem_of_lt (bot_le : ⊥ ≤ V.subspace 1)
      (by rw [finrank_bot, hV1_dim]; omega)
    exact ⟨v, hv, fun h => hnb (h ▸ Submodule.zero_mem _)⟩
  obtain ⟨w, hwW, hw0⟩ : ∃ w ∈ W.subspace 1, w ≠ 0 := by
    obtain ⟨w, hw, hnb⟩ := exists_mem_not_mem_of_lt (bot_le : ⊥ ≤ W.subspace 1)
      (by rw [finrank_bot, hW1_dim]; omega)
    exact ⟨w, hw, fun h => hnb (h ▸ Submodule.zero_mem _)⟩
  have hV1_eq : V.subspace 1 = Submodule.span F {v} :=
    (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hvV)
      (by rw [finrank_span_singleton hv0, hV1_dim])).symm
  have hW1_eq : W.subspace 1 = Submodule.span F {w} :=
    (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hwW)
      (by rw [finrank_span_singleton hw0, hW1_dim])).symm
  have hw_not_V : w ∉ V.subspace 1 := by
    intro hmem
    have hle : W.subspace 1 ≤ V.subspace 1 := by
      rw [hW1_eq]; exact (Submodule.span_singleton_le_iff_mem _ _).mpr hmem
    have heq1 : W.subspace 1 = V.subspace 1 :=
      Submodule.eq_of_le_of_finrank_eq hle (by rw [hW1_dim, hV1_dim])
    exact ((adjFlag2_iff V W).mpr hne).2 heq1.symm
  -- Build the linear map sending e0 ↦ v, e1 ↦ w
  let f : (Fin 2 → F) →ₗ[F] (Fin 2 → F) :=
    { toFun := fun x => x 0 • v + x 1 • w
      map_add' := fun x y => by simp [add_smul]; abel
      map_smul' := fun c x => by simp [smul_add, smul_smul] }
  have hfinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    change x 0 • v + x 1 • w = 0 at hx
    have hx1 : x 1 = 0 := by
      by_contra h1
      have hmem : x 1 • w ∈ V.subspace 1 := by
        have : x 1 • w = -(x 0 • v) := eq_neg_of_add_eq_zero_right hx
        rw [this]
        exact (V.subspace 1).neg_mem ((V.subspace 1).smul_mem _ hvV)
      have := (V.subspace 1).smul_mem (x 1)⁻¹ hmem
      rw [smul_smul, inv_mul_cancel₀ h1, one_smul] at this
      exact hw_not_V this
    have hx0 : x 0 = 0 := by
      rw [hx1, zero_smul, add_zero] at hx
      exact (smul_eq_zero.mp hx).resolve_right hv0
    ext k
    fin_cases k
    · exact hx0
    · exact hx1
  have hfsurj : Function.Surjective f :=
    LinearMap.surjective_of_injective hfinj
  let g : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F) := LinearEquiv.ofBijective f ⟨hfinj, hfsurj⟩
  refine ⟨g, ?_, ?_⟩
  · apply completeFlag_ext
    intro k
    fin_cases k
    · simp only [flagAction, stdFlag2_0, Fin.isValue, ↓reduceIte, Submodule.map_bot]
      exact (Submodule.finrank_eq_zero.mp (V.finrank_eq 0)).symm
    · simp only [flagAction, stdFlag2_0, Fin.mk_one, Fin.val_one, one_ne_zero, ↓reduceIte,
        Submodule.map_span, Set.image_singleton]
      have hg0 : g (Pi.single (M := fun _ : Fin 2 => F) 0 1) = v := by
        change (Pi.single (M := fun _ : Fin 2 => F) 0 1 0) • v +
          (Pi.single (M := fun _ : Fin 2 => F) 0 1 1) • w = v
        simp
      rw [LinearEquiv.coe_coe, hg0, hV1_eq]
    · have htop : (flagAction g (stdFlag2_0 F)).subspace 2 = ⊤ :=
        Submodule.eq_top_of_finrank_eq
          (by rw [(flagAction g (stdFlag2_0 F)).finrank_eq 2, Module.finrank_pi]; simp)
      have hVtop : V.subspace 2 = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [V.finrank_eq 2, Module.finrank_pi]; simp)
      exact htop.trans hVtop.symm
  · apply completeFlag_ext
    intro k
    fin_cases k
    · simp only [flagAction, stdFlag2_1, Fin.isValue, ↓reduceIte, Submodule.map_bot]
      exact (Submodule.finrank_eq_zero.mp (W.finrank_eq 0)).symm
    · simp only [flagAction, stdFlag2_1, Fin.mk_one, Fin.val_one, one_ne_zero, ↓reduceIte,
        Submodule.map_span, Set.image_singleton]
      have hg1 : g (Pi.single (M := fun _ : Fin 2 => F) 1 1) = w := by
        change (Pi.single (M := fun _ : Fin 2 => F) 1 1 0) • v +
          (Pi.single (M := fun _ : Fin 2 => F) 1 1 1) • w = w
        simp
      rw [LinearEquiv.coe_coe, hg1, hW1_eq]
    · have htop : (flagAction g (stdFlag2_1 F)).subspace 2 = ⊤ :=
        Submodule.eq_top_of_finrank_eq
          (by rw [(flagAction g (stdFlag2_1 F)).finrank_eq 2, Module.finrank_pi]; simp)
      have hWtop : W.subspace 2 = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [W.finrank_eq 2, Module.finrank_pi]; simp)
      exact htop.trans hWtop.symm

/-- Part 5: For $n = 2$, $\mathrm{End}_{\mathbb{Z}[\mathrm{GL}_2(F)]}(\mathbb{Z}[\mathrm{Fl}_2(F)])$
is free of rank $2$ with basis $\{1, T_{s_0}\}$. -/
private lemma heckeOp_rank2_basis {F : Type*} [Field F] [Fintype F]
    (Φ : Module.End ℤ (CompleteFlag F 2 → ℤ))
    (hΦ : ∀ g : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F), Φ ∘ₗ flagPullback g = flagPullback g ∘ₗ Φ) :
    ∃! ab : ℤ × ℤ,
      Φ = ab.1 • (1 : Module.End ℤ (CompleteFlag F 2 → ℤ)) +
        ab.2 • heckeOp (F := F) (n := 2) ⟨0, by decide⟩ := by
  have : DecidableEq (CompleteFlag F 2) := Classical.decEq _
  have : Finite (CompleteFlag F 2) :=
    Finite.of_injective
      (fun U : CompleteFlag F 2 => fun k : Fin 3 => (U.subspace k : Set (Fin 2 → F)))
      (fun U W h => completeFlag_ext fun k => SetLike.coe_injective (congrFun h k))
  let : Fintype (CompleteFlag F 2) := Fintype.ofFinite (CompleteFlag F 2)
  let δ : CompleteFlag F 2 → (CompleteFlag F 2 → ℤ) := fun W U => if U = W then 1 else 0
  have hpull_δ : ∀ (g : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F)) (U : CompleteFlag F 2),
      flagPullback g (δ (flagAction g U)) = δ U := by
    intro g U
    funext X
    simp only [flagPullback, LinearMap.coe_mk, AddHom.coe_mk, δ]
    have hiff : flagAction g X = flagAction g U ↔ X = U :=
      ⟨fun h => flagAction_injective g h, fun h => congrArg (flagAction g) h⟩
    simp [hiff]
  have hΦ_inv : ∀ (g : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F)) (U X : CompleteFlag F 2),
      Φ (δ (flagAction g U)) (flagAction g X) = Φ (δ U) X := by
    intro g U X
    have h1 := congrFun (congrArg (fun ψ => ψ (δ (flagAction g U))) (hΦ g)) X
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hpull_δ g U] at h1
    exact h1.symm
  let V0 := stdFlag2_0 F
  let V1 := stdFlag2_1 F
  let a : ℤ := Φ (δ V0) V0
  let b : ℤ := Φ (δ V1) V0
  have hdiag : ∀ V : CompleteFlag F 2, Φ (δ V) V = a := by
    intro V
    by_cases hV : V = V0
    · subst hV; rfl
    · obtain ⟨g, hg0, _⟩ := gl2_double_trans hV
      have := hΦ_inv g V0 V0
      rwa [hg0] at this
  have hoff : ∀ V W : CompleteFlag F 2, V ≠ W → Φ (δ W) V = b := by
    intro V W hVW
    obtain ⟨g, hg0, hg1⟩ := gl2_double_trans hVW
    have := hΦ_inv g V1 V0
    rwa [hg0, hg1] at this
  refine ⟨(a, b), ?_, ?_⟩
  · apply LinearMap.ext
    intro f
    funext V
    have hf : f = ∑ W : CompleteFlag F 2, f W • δ W := by
      funext X
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, δ, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq Finset.univ X f]
      simp
    conv_lhs => rw [hf]
    rw [map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul,
      LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
      Pi.add_apply, heckeOp, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← Finset.add_sum_erase Finset.univ (fun W => f W * Φ (δ W) V) (Finset.mem_univ V)]
    rw [hdiag V, mul_comm (f V) a]
    congr 1
    have herase : Finset.univ.erase V = adjFinset (n := 2) ⟨0, by decide⟩ V := by
      ext W
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, mem_adjFinset, adjFlag2_iff]
      exact ne_comm
    rw [herase, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro W hW
    rw [mem_adjFinset, adjFlag2_iff] at hW
    rw [hoff V W hW, mul_comm]
  · rintro ⟨a', b'⟩ hEq
    have ha : a' = a := by
      have h0 := congrFun (congrArg (fun ψ => ψ (δ V0)) hEq) V0
      simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, heckeOp, LinearMap.coe_mk, AddHom.coe_mk] at h0
      have hsum0 : ∑ W ∈ adjFinset (n := 2) ⟨0, by decide⟩ V0, δ V0 W = 0 := by
        apply Finset.sum_eq_zero
        intro W hW
        rw [mem_adjFinset, adjFlag2_iff] at hW
        simp [δ, Ne.symm hW]
      rw [hsum0, mul_zero, add_zero] at h0
      simpa [a, δ] using h0.symm
    have hb : b' = b := by
      have h1 := congrFun (congrArg (fun ψ => ψ (δ V1)) hEq) V0
      simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, heckeOp, LinearMap.coe_mk, AddHom.coe_mk] at h1
      have hV1mem : V1 ∈ adjFinset (n := 2) ⟨0, by decide⟩ V0 := by
        rw [mem_adjFinset, adjFlag2_iff]
        exact stdFlag2_ne F
      have hsum1 : ∑ W ∈ adjFinset (n := 2) ⟨0, by decide⟩ V0, δ V1 W = 1 := by
        rw [Finset.sum_eq_single V1]
        · simp [δ]
        · intro W _ hne; simp [δ, hne]
        · intro h; exact absurd hV1mem h
      have hδ0 : δ V1 V0 = 0 := by simp [δ, V0, V1, stdFlag2_ne F]
      rw [hδ0, mul_zero, zero_add, hsum1, mul_one] at h1
      exact h1.symm
    exact Prod.ext ha hb

/-- Part 6: Specialization at $q = 1$ in $\mathbb{Z}[S_n]$. -/
private lemma weylGen_relations (n : ℕ) :
    (∀ i : Fin (n - 1),
      weylGen n i * weylGen n i =
        ((1 : ℤ) - 1) • weylGen n i + (1 : ℤ) • (1 : MonoidAlgebra ℤ (Equiv.Perm (Fin n)))) ∧
    (∀ i j : Fin (n - 1), i.val + 1 < j.val →
      weylGen n i * weylGen n j = weylGen n j * weylGen n i) ∧
    (∀ i j : Fin (n - 1), j.val = i.val + 1 →
      weylGen n i * weylGen n j * weylGen n i =
        weylGen n j * weylGen n i * weylGen n j) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    unfold weylGen
    rw [← map_mul, Equiv.swap_mul_self, map_one]
    simp
  · intro i j hij
    unfold weylGen
    rw [← map_mul, ← map_mul]
    congr 1
    set a1 : Fin n := ⟨i.val, by omega⟩
    set a2 : Fin n := ⟨i.val + 1, by omega⟩
    set b1 : Fin n := ⟨j.val, by omega⟩
    set b2 : Fin n := ⟨j.val + 1, by omega⟩
    have h1 : a1 ≠ b1 := by intro h; have := congrArg Fin.val h; dsimp [a1, b1] at this; omega
    have h2 : a1 ≠ b2 := by intro h; have := congrArg Fin.val h; dsimp [a1, b2] at this; omega
    have h3 : a2 ≠ b1 := by intro h; have := congrArg Fin.val h; dsimp [a2, b1] at this; omega
    have h4 : a2 ≠ b2 := by intro h; have := congrArg Fin.val h; dsimp [a2, b2] at this; omega
    apply Equiv.ext
    intro x
    simp only [Equiv.Perm.mul_apply]
    by_cases hx1 : x = a1
    · rw [hx1, Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne h3 h4]
    · by_cases hx2 : x = a2
      · rw [hx2, Equiv.swap_apply_of_ne_of_ne h3 h4, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne h1 h2]
      · by_cases hx3 : x = b1
        · rw [hx3, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h2.symm h4.symm,
            Equiv.swap_apply_of_ne_of_ne h1.symm h3.symm, Equiv.swap_apply_left]
        · by_cases hx4 : x = b2
          · rw [hx4, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h1.symm h3.symm,
              Equiv.swap_apply_of_ne_of_ne h2.symm h4.symm, Equiv.swap_apply_right]
          · rw [Equiv.swap_apply_of_ne_of_ne hx3 hx4, Equiv.swap_apply_of_ne_of_ne hx1 hx2,
              Equiv.swap_apply_of_ne_of_ne hx3 hx4]
  · intro i j hij
    unfold weylGen
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul]
    congr 1
    set a : Fin n := ⟨i.val, by omega⟩
    set b : Fin n := ⟨i.val + 1, by omega⟩
    set c : Fin n := ⟨i.val + 2, by omega⟩
    have hjb : (⟨j.val, by omega⟩ : Fin n) = b := Fin.ext (by dsimp [b]; exact hij)
    have hjc : (⟨j.val + 1, by omega⟩ : Fin n) = c := Fin.ext (by dsimp [c]; omega)
    rw [hjb, hjc]
    have hab : a ≠ b := by intro h; have := congrArg Fin.val h; dsimp [a, b] at this; omega
    have hac : a ≠ c := by intro h; have := congrArg Fin.val h; dsimp [a, c] at this; omega
    have hbc : b ≠ c := by intro h; have := congrArg Fin.val h; dsimp [b, c] at this; omega
    apply Equiv.ext
    intro x
    simp only [Equiv.Perm.mul_apply]
    by_cases hxa : x = a
    · rw [hxa, Equiv.swap_apply_left, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm,
        Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_left, Equiv.swap_apply_left]
    · by_cases hxb : x = b
      · rw [hxb, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hab hac,
          Equiv.swap_apply_left, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm, Equiv.swap_apply_right]
      · by_cases hxc : x = c
        · rw [hxc, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm, Equiv.swap_apply_right,
            Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hab hac]
        · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb, Equiv.swap_apply_of_ne_of_ne hxb hxc,
            Equiv.swap_apply_of_ne_of_ne hxa hxb, Equiv.swap_apply_of_ne_of_ne hxb hxc]

theorem OMA.solution : type_of% @OMA.S_mo_225740.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro F _ _ n
    exact ⟨fun g i => heckeOp_comm_flagPullback g i,
      fun i => heckeOp_sq i,
      fun i j hij => heckeOp_comm_far i j hij,
      fun i j hij => heckeOp_braid i j hij⟩
  · intro F _ _ Φ hΦ
    exact heckeOp_rank2_basis Φ hΦ
  · intro n
    exact weylGen_relations n
