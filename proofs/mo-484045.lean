import OMAStatements.S_mo_484045

open scoped unitInterval NNReal

namespace OMA.P_mo_484045

open OMA.S_mo_484045

/-! ### Part 1: Compact-open exponential law and homotopy invariance -/

private def prodCommHomeo (X Z Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] : C(X × Z, Y) ≃ₜ C(Z × X, Y) where
  toFun f := f.comp ⟨Prod.swap, continuous_swap⟩
  invFun g := g.comp ⟨Prod.swap, continuous_swap⟩
  left_inv f := by
    ext ⟨x, z⟩
    rfl
  right_inv g := by
    ext ⟨z, x⟩
    rfl
  continuous_toFun := ContinuousMap.continuous_precomp ⟨Prod.swap, continuous_swap⟩
  continuous_invFun := ContinuousMap.continuous_precomp ⟨Prod.swap, continuous_swap⟩

private theorem compactOpen_exp_homeo (X Y Z : Type) [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [LocallyCompactSpace X] [LocallyCompactSpace Z] :
    Nonempty (C(X × Z, Y) ≃ₜ C(Z, C(X, Y))) :=
  ⟨(prodCommHomeo X Z Y).trans (Homeomorph.curry (X := Z) (Y := X) (Z := Y))⟩

private theorem continuous_postcomp_homotopy {X Y₁ Y₂ : Type}
    [TopologicalSpace X] [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    (H : C(I × Y₁, Y₂)) :
    Continuous (fun p : I × C(X, Y₁) =>
      (⟨fun x => H (p.1, p.2 x),
        H.continuous.comp (continuous_const.prodMk p.2.continuous)⟩ : C(X, Y₂))) := by
  rw [ContinuousMap.continuous_compactOpen]
  intro K hK U hU
  rw [isOpen_iff_mem_nhds]
  rintro ⟨t₀, φ₀⟩ hmem
  have hsub : ({t₀} : Set I) ×ˢ (φ₀ '' K) ⊆ H ⁻¹' U := by
    rintro ⟨t, y⟩ ⟨ht, ⟨x, hx, rfl⟩⟩
    rw [Set.mem_singleton_iff] at ht
    subst ht
    exact hmem hx
  obtain ⟨V, W, hV, hW, ht₀V, hφK, hVW⟩ :=
    generalized_tube_lemma isCompact_singleton (hK.image φ₀.continuous)
      (hU.preimage H.continuous) hsub
  have hgen : IsOpen {φ : C(X, Y₁) | Set.MapsTo φ K W} :=
    ContinuousMap.isOpen_setOfPred_mapsTo hK hW
  have hmem' : (t₀, φ₀) ∈ V ×ˢ {φ : C(X, Y₁) | Set.MapsTo φ K W} := by
    refine ⟨ht₀V (Set.mem_singleton t₀), ?_⟩
    intro x hx
    exact hφK ⟨x, hx, rfl⟩
  refine Filter.mem_of_superset ((hV.prod hgen).mem_nhds hmem') ?_
  rintro ⟨t, φ⟩ ⟨ht, hφ⟩ x hx
  exact hVW ⟨ht, hφ hx⟩

private theorem homotopyEquiv_postcomp (X Y₁ Y₂ : Type)
    [TopologicalSpace X] [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    (he : Nonempty (HomotopyEquiv Y₁ Y₂)) :
    Nonempty (HomotopyEquiv C(X, Y₁) C(X, Y₂)) := by
  rcases he with ⟨e⟩
  refine ⟨{
    toFun := ⟨e.toFun.comp, ContinuousMap.continuous_postcomp e.toFun⟩
    invFun := ⟨e.invFun.comp, ContinuousMap.continuous_postcomp e.invFun⟩
    left_inv := by
      rcases e.left_inv with ⟨H⟩
      refine ⟨{
        toFun := fun p =>
          ⟨fun x => H (p.1, p.2 x),
           H.continuous.comp (continuous_const.prodMk p.2.continuous)⟩
        continuous_toFun := continuous_postcomp_homotopy H.toContinuousMap
        map_zero_left := fun φ => by
          ext x
          exact H.map_zero_left (φ x)
        map_one_left := fun φ => by
          ext x
          exact H.map_one_left (φ x) }⟩
    right_inv := by
      rcases e.right_inv with ⟨H⟩
      refine ⟨{
        toFun := fun p =>
          ⟨fun x => H (p.1, p.2 x),
           H.continuous.comp (continuous_const.prodMk p.2.continuous)⟩
        continuous_toFun := continuous_postcomp_homotopy H.toContinuousMap
        map_zero_left := fun φ => by
          ext x
          exact H.map_zero_left (φ x)
        map_one_left := fun φ => by
          ext x
          exact H.map_one_left (φ x) }⟩ }⟩

private theorem continuous_precomp_homotopy {X₁ X₂ Y : Type}
    [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace Y]
    (H : C(I × X₁, X₂)) :
    Continuous (fun p : I × C(X₂, Y) =>
      (⟨fun x => p.2 (H (p.1, x)),
        p.2.continuous.comp (H.continuous.comp (continuous_const.prodMk continuous_id))⟩ :
        C(X₁, Y))) := by
  rw [ContinuousMap.continuous_compactOpen]
  intro K hK U hU
  rw [isOpen_iff_mem_nhds]
  rintro ⟨t₀, φ₀⟩ hmem
  have hsub : ({t₀} : Set I) ×ˢ K ⊆ H ⁻¹' (φ₀ ⁻¹' U) := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    rw [Set.mem_singleton_iff] at ht
    subst ht
    exact hmem hx
  obtain ⟨V, W, hV, _, ht₀V, hKW, hVW⟩ :=
    generalized_tube_lemma isCompact_singleton hK
      ((hU.preimage φ₀.continuous).preimage H.continuous) hsub
  obtain ⟨N, hN_comp, ht₀_int, hN_sub⟩ :=
    exists_compact_subset hV (ht₀V (Set.mem_singleton t₀))
  have hN'_comp : IsCompact (H '' (N ×ˢ K)) :=
    (hN_comp.prod hK).image H.continuous
  have hgen : IsOpen {φ : C(X₂, Y) | Set.MapsTo φ (H '' (N ×ˢ K)) U} :=
    ContinuousMap.isOpen_setOfPred_mapsTo hN'_comp hU
  have hφ₀_mem : φ₀ ∈ {φ : C(X₂, Y) | Set.MapsTo φ (H '' (N ×ˢ K)) U} := by
    rintro _ ⟨⟨t, x⟩, ⟨htN, hxK⟩, rfl⟩
    exact hVW ⟨hN_sub htN, hKW hxK⟩
  have hmem' : (t₀, φ₀) ∈ interior N ×ˢ {φ : C(X₂, Y) | Set.MapsTo φ (H '' (N ×ˢ K)) U} :=
    ⟨ht₀_int, hφ₀_mem⟩
  refine Filter.mem_of_superset ((isOpen_interior.prod hgen).mem_nhds hmem') ?_
  rintro ⟨t, φ⟩ ⟨ht, hφ⟩ x hx
  exact hφ ⟨(t, x), ⟨interior_subset ht, hx⟩, rfl⟩

private theorem homotopyEquiv_precomp (X₁ X₂ Y : Type)
    [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace Y]
    (he : Nonempty (HomotopyEquiv X₁ X₂)) :
    Nonempty (HomotopyEquiv C(X₁, Y) C(X₂, Y)) := by
  rcases he with ⟨e⟩
  refine ⟨{
    toFun :=
      ⟨fun φ => φ.comp e.invFun, ContinuousMap.continuous_precomp e.invFun⟩
    invFun :=
      ⟨fun ψ => ψ.comp e.toFun, ContinuousMap.continuous_precomp e.toFun⟩
    left_inv := by
      rcases e.left_inv with ⟨H⟩
      refine ⟨{
        toFun := fun p =>
          ⟨fun x => p.2 (H (p.1, x)),
           p.2.continuous.comp (H.continuous.comp (continuous_const.prodMk continuous_id))⟩
        continuous_toFun := continuous_precomp_homotopy H.toContinuousMap
        map_zero_left := fun φ => by
          ext x
          exact congrArg φ (H.map_zero_left x)
        map_one_left := fun φ => by
          ext x
          exact congrArg φ (H.map_one_left x) }⟩
    right_inv := by
      rcases e.right_inv with ⟨H⟩
      refine ⟨{
        toFun := fun p =>
          ⟨fun x => p.2 (H (p.1, x)),
           p.2.continuous.comp (H.continuous.comp (continuous_const.prodMk continuous_id))⟩
        continuous_toFun := continuous_precomp_homotopy H.toContinuousMap
        map_zero_left := fun ψ => by
          ext x
          exact congrArg ψ (H.map_zero_left x)
        map_one_left := fun ψ => by
          ext x
          exact congrArg ψ (H.map_one_left x) }⟩ }⟩

/-! ### Part 2: James reduced product `J(K)` -/

private theorem jamesReduce_append {K : PointedSpace} (a b : JamesRaw K) :
    jamesReduce K (jamesRawAppend a b) = jamesReduce K a ++ jamesReduce K b := by
  unfold jamesReduce jamesRawAppend
  classical
  rw [List.ofFn_fin_append, List.filter_append]

private theorem jamesMul_assoc (K : PointedSpace) (a b c : (JamesSpace K).carrier) :
    jamesMul K (jamesMul K a b) c = jamesMul K a (jamesMul K b c) := by
  refine Quotient.inductionOn₃ a b c fun x y z => Quotient.sound ?_
  change jamesReduce K (jamesRawAppend (jamesRawAppend x y) z) =
    jamesReduce K (jamesRawAppend x (jamesRawAppend y z))
  rw [jamesReduce_append, jamesReduce_append, jamesReduce_append, jamesReduce_append,
    List.append_assoc]

private theorem jamesMul_one_left (K : PointedSpace) (a : (JamesSpace K).carrier) :
    jamesMul K (jamesOne K) a = a := by
  refine Quotient.inductionOn a fun x => Quotient.sound ?_
  change jamesReduce K (jamesRawAppend ⟨0, Fin.elim0⟩ x) = jamesReduce K x
  rw [jamesReduce_append]
  have h0 : jamesReduce K ⟨0, Fin.elim0⟩ = [] := by
    unfold jamesReduce
    classical
    simp
  rw [h0, List.nil_append]

private theorem jamesMul_one_right (K : PointedSpace) (a : (JamesSpace K).carrier) :
    jamesMul K a (jamesOne K) = a := by
  refine Quotient.inductionOn a fun x => Quotient.sound ?_
  change jamesReduce K (jamesRawAppend x ⟨0, Fin.elim0⟩) = jamesReduce K x
  rw [jamesReduce_append]
  have h0 : jamesReduce K ⟨0, Fin.elim0⟩ = [] := by
    unfold jamesReduce
    classical
    simp
  rw [h0, List.append_nil]

private theorem list_map_prod_filter_ne_pt {K : PointedSpace} {M : Type} [Monoid M]
    (f : K.carrier → M) (hf : f K.pt = 1) (l : List K.carrier) :
    (l.map f).prod = (by classical exact ((l.filter (fun x => decide (x ≠ K.pt))).map f).prod) := by
  classical
  induction l with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : x = K.pt
    · subst hx
      simp [hf, ih]
    · simp [hx, ih]

private theorem continuous_list_ofFn_prod {K : PointedSpace} {M : Type}
    [TopologicalSpace M] [Monoid M] [ContinuousMul M] (f : C(K.carrier, M)) :
    ∀ n : ℕ, Continuous (fun v : Fin n → K.carrier => (List.ofFn (fun i => f (v i))).prod)
  | 0 => by
    simpa using (continuous_const : Continuous fun _ : Fin 0 → K.carrier => (1 : M))
  | n + 1 => by
    have hEq : (fun v : Fin (n + 1) → K.carrier => (List.ofFn (fun i => f (v i))).prod) =
        fun v => f (v 0) * (List.ofFn (fun i : Fin n => f (v i.succ))).prod := by
      funext v
      rw [List.ofFn_succ, List.prod_cons]
    rw [hEq]
    exact (f.continuous.comp (continuous_apply 0)).mul
      ((continuous_list_ofFn_prod f n).comp (continuous_pi fun i => continuous_apply i.succ))

private theorem james_cons_eq_mul {K : PointedSpace} {n : ℕ} (v : Fin (n + 1) → K.carrier) :
    (Quotient.mk (jamesSetoid K) ⟨n + 1, v⟩ : (JamesSpace K).carrier) =
      jamesMul K ((jamesIncl K).toFun (v 0))
        (Quotient.mk (jamesSetoid K) ⟨n, fun i => v i.succ⟩) := by
  refine Quotient.sound ?_
  change jamesReduce K ⟨n + 1, v⟩ =
    jamesReduce K (jamesRawAppend ⟨1, fun _ => v 0⟩ ⟨n, fun i => v i.succ⟩)
  rw [jamesReduce_append]
  unfold jamesReduce
  classical
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.filter_cons, List.filter_cons,
    List.filter_nil]
  split_ifs <;> simp

private theorem james_universal (K : PointedSpace) (M : Type)
    [TopologicalSpace M] [Monoid M] [ContinuousMul M]
    (f : C(K.carrier, M)) (hf : f K.pt = 1) :
    ∃! F : C((JamesSpace K).carrier, M),
      (∀ x : K.carrier, F ((jamesIncl K).toFun x) = f x) ∧
      F (jamesOne K) = 1 ∧
      (∀ a b : (JamesSpace K).carrier, F (jamesMul K a b) = F a * F b) := by
  let rawProd : JamesRaw K → M := fun p => (List.ofFn (fun i => f (p.2 i))).prod
  have hraw : ∀ p : JamesRaw K, rawProd p = ((jamesReduce K p).map f).prod := by
    intro p
    have hmap : List.ofFn (fun i => f (p.2 i)) = (List.ofFn p.2).map f := by
      rw [List.map_ofFn]
      rfl
    change (List.ofFn (fun i => f (p.2 i))).prod = _
    rw [hmap]
    exact list_map_prod_filter_ne_pt f hf (List.ofFn p.2)
  let Ffun : (JamesSpace K).carrier → M :=
    Quotient.lift rawProd fun a b hab => by
      rw [hraw a, hraw b]
      exact congrArg (fun l => (l.map f).prod) hab
  have hFcont : Continuous Ffun :=
    continuous_quot_lift _ (continuous_sigma_iff.mpr fun n => continuous_list_ofFn_prod f n)
  let F : C((JamesSpace K).carrier, M) := ⟨Ffun, hFcont⟩
  have hFincl : ∀ x : K.carrier, F ((jamesIncl K).toFun x) = f x := fun x => by
    change (List.ofFn (fun _ : Fin 1 => f x)).prod = f x
    simp
  have hFone : F (jamesOne K) = 1 := by
    change (List.ofFn (fun i : Fin 0 => f (Fin.elim0 i))).prod = 1
    simp
  have hFmul : ∀ a b : (JamesSpace K).carrier, F (jamesMul K a b) = F a * F b := fun a b => by
    refine Quotient.inductionOn₂ a b fun x y => ?_
    change (List.ofFn (fun i => f (Fin.append x.2 y.2 i))).prod =
      (List.ofFn (fun i => f (x.2 i))).prod * (List.ofFn (fun i => f (y.2 i))).prod
    have h1 : (fun i => f (Fin.append x.2 y.2 i)) =
        Fin.append (fun i => f (x.2 i)) (fun i => f (y.2 i)) := by
      funext i
      exact Fin.addCases (fun j => by simp) (fun j => by simp) i
    rw [h1, List.ofFn_fin_append, List.prod_append]
  refine ⟨F, ⟨hFincl, hFone, hFmul⟩, ?_⟩
  intro G ⟨hGincl, hGone, hGmul⟩
  ext q
  refine Quotient.inductionOn q fun ⟨n, v⟩ => ?_
  induction n with
  | zero =>
    have hv : v = Fin.elim0 := Subsingleton.elim _ _
    subst hv
    change G (jamesOne K) = F (jamesOne K)
    rw [hGone, hFone]
  | succ n ih =>
    let tail : (JamesSpace K).carrier := Quotient.mk (jamesSetoid K) ⟨n, fun i => v i.succ⟩
    have hcons : (Quotient.mk (jamesSetoid K) ⟨n + 1, v⟩ : (JamesSpace K).carrier) =
        jamesMul K ((jamesIncl K).toFun (v 0)) tail := james_cons_eq_mul v
    change G (Quotient.mk (jamesSetoid K) ⟨n + 1, v⟩) =
      F (Quotient.mk (jamesSetoid K) ⟨n + 1, v⟩)
    rw [hcons, hGmul, hFmul, hGincl, hFincl, ih (fun i => v i.succ)]

/-! ### Part 3: James filtration and CW cell-counting combinatorics -/

private theorem jamesFiltration_props (K : PointedSpace) :
    (∀ m n : ℕ, m ≤ n → jamesFiltration K m ⊆ jamesFiltration K n) ∧
    (⋃ m : ℕ, jamesFiltration K m) = Set.univ ∧
    jamesFiltration K 0 = {jamesOne K} ∧
    jamesFiltration K 1 = Set.range (jamesIncl K).toFun := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m n hmn q ⟨k, v, hkm, hq⟩
    exact ⟨k, v, le_trans hkm hmn, hq⟩
  · refine Set.eq_univ_iff_forall.mpr fun q => ?_
    refine Quotient.inductionOn q fun ⟨n, v⟩ => Set.mem_iUnion.mpr ⟨n, n, v, le_rfl, rfl⟩
  · ext q
    constructor
    · rintro ⟨n, v, hn, rfl⟩
      have hn0 : n = 0 := Nat.eq_zero_of_le_zero hn
      subst hn0
      have hv : v = Fin.elim0 := Subsingleton.elim _ _
      subst hv
      rfl
    · rintro rfl
      exact ⟨0, Fin.elim0, le_rfl, rfl⟩
  · ext q
    constructor
    · rintro ⟨n, v, hn, rfl⟩
      cases n with
      | zero =>
        refine ⟨K.pt, ?_⟩
        rw [(jamesIncl K).map_pt]
        have hv : v = Fin.elim0 := Subsingleton.elim _ _
        subst hv
        rfl
      | succ n =>
        have hn0 : n = 0 := by omega
        subst hn0
        refine ⟨v 0, ?_⟩
        have hv : (fun _ : Fin 1 => v 0) = v := by
          funext i
          rw [Subsingleton.elim i 0]
        change Quotient.mk (jamesSetoid K) ⟨1, fun _ => v 0⟩ = _
        rw [hv]
    · rintro ⟨x, rfl⟩
      exact ⟨1, fun _ => x, le_rfl, rfl⟩

private def jamesCount {Cells : Type} [Fintype Cells] (dim : Cells → ℕ)
    (hdim : ∀ c : Cells, 1 ≤ dim c) : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
    ∑ c : Cells, if dim c ≤ k + 1 then jamesCount dim hdim (k + 1 - dim c) else 0
termination_by k => k
decreasing_by
  have := hdim c
  omega

private theorem jamesCount_zero {Cells : Type} [Fintype Cells] (dim : Cells → ℕ)
    (hdim : ∀ c : Cells, 1 ≤ dim c) :
    jamesCount dim hdim 0 = 1 := by
  rw [jamesCount]

private theorem jamesCount_succ {Cells : Type} [Fintype Cells] (dim : Cells → ℕ)
    (hdim : ∀ c : Cells, 1 ≤ dim c) (k : ℕ) :
    jamesCount dim hdim (k + 1) =
      ∑ c : Cells, if dim c ≤ k + 1 then jamesCount dim hdim (k + 1 - dim c) else 0 := by
  rw [jamesCount]

private theorem jamesCellsOfDim_equiv {Cells : Type} [Fintype Cells] (dim : Cells → ℕ)
    (hdim : ∀ c : Cells, 1 ≤ dim c) :
    ∀ k : ℕ, Nonempty ((jamesCellsOfDim dim k) ≃ Fin (jamesCount dim hdim k)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      rw [jamesCount_zero]
      refine ⟨{
        toFun := fun _ => 0
        invFun := fun _ => ⟨[], rfl⟩
        left_inv := fun ⟨w, hw⟩ => by
          ext
          cases w with
          | nil => rfl
          | cons c ws =>
            have h1 : dim c + wordDim dim ws = 0 := hw
            have h2 := hdim c
            omega
        right_inv := fun i => Subsingleton.elim _ _ }⟩
    | succ k =>
      have hpiece : ∀ c : Cells,
          Nonempty ({w' : List Cells // dim c ≤ k + 1 ∧ wordDim dim w' = k + 1 - dim c} ≃
            Fin (if dim c ≤ k + 1 then jamesCount dim hdim (k + 1 - dim c) else 0)) := by
        intro c
        by_cases hc : dim c ≤ k + 1
        · rw [if_pos hc]
          have hlt : k + 1 - dim c < k + 1 := by
            have := hdim c
            omega
          rcases ih (k + 1 - dim c) hlt with ⟨ec⟩
          refine ⟨(Equiv.subtypeEquivRight fun _ => ⟨fun h => h.2, fun h => ⟨hc, h⟩⟩).trans ec⟩
        · rw [if_neg hc]
          refine ⟨{
            toFun := fun ⟨_, h⟩ => (hc h.1).elim
            invFun := fun i => Fin.elim0 i
            left_inv := fun ⟨_, h⟩ => (hc h.1).elim
            right_inv := fun i => Fin.elim0 i }⟩
      let eSplit : jamesCellsOfDim dim (k + 1) ≃
          Σ c : Cells, {w' : List Cells // dim c ≤ k + 1 ∧ wordDim dim w' = k + 1 - dim c} :=
        { toFun := fun ⟨w, hw⟩ =>
            match w, hw with
            | [], hw => by simp [jamesCellsOfDim, wordDim] at hw
            | c :: w', hw =>
              have hsum : dim c + wordDim dim w' = k + 1 := hw
              ⟨c, ⟨w', by omega, by omega⟩⟩
          invFun := fun ⟨c, ⟨w', hle, hw'⟩⟩ =>
            ⟨c :: w', by
              change dim c + wordDim dim w' = k + 1
              omega⟩
          left_inv := fun ⟨w, hw⟩ => by
            cases w with
            | nil => simp [jamesCellsOfDim, wordDim] at hw
            | cons c w' => rfl
          right_inv := fun ⟨c, ⟨w', hle, hw'⟩⟩ => rfl }
      let eSigma : (Σ c : Cells,
            {w' : List Cells // dim c ≤ k + 1 ∧ wordDim dim w' = k + 1 - dim c}) ≃
          Σ c : Cells,
            Fin (if dim c ≤ k + 1 then jamesCount dim hdim (k + 1 - dim c) else 0) :=
        Equiv.sigmaCongrRight fun c => Classical.choice (hpiece c)
      have hcard :
          Fintype.card (Σ c : Cells,
            Fin (if dim c ≤ k + 1 then jamesCount dim hdim (k + 1 - dim c) else 0)) =
          jamesCount dim hdim (k + 1) := by
        rw [Fintype.card_sigma, jamesCount_succ]
        simp [Fintype.card_fin]
      exact ⟨(eSplit.trans eSigma).trans (Fintype.equivFinOfCardEq hcard)⟩

private theorem james_cell_count (Cells : Type) [Fintype Cells] (dim : Cells → ℕ)
    (hdim : ∀ c : Cells, 1 ≤ dim c) :
    ∃ count : ℕ → ℕ,
      (∀ k : ℕ, Nonempty ((jamesCellsOfDim dim k) ≃ Fin (count k))) ∧
      count 0 = 1 ∧
      (∀ k : ℕ, 1 ≤ k →
        count k = ∑ c : Cells, if dim c ≤ k then count (k - dim c) else 0) := by
  refine ⟨jamesCount dim hdim, jamesCellsOfDim_equiv dim hdim, jamesCount_zero dim hdim, ?_⟩
  intro k hk
  cases k with
  | zero => omega
  | succ k => exact jamesCount_succ dim hdim k

private theorem jamesCount_unit (r : ℕ) (hr : 1 ≤ r) :
    ∀ k : ℕ, jamesCount (fun _ : Unit => r) (fun _ => hr) k = if r ∣ k then 1 else 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      rw [jamesCount_zero]
      simp
    | succ k =>
      rw [jamesCount_succ]
      simp only [Fintype.sum_unique]
      by_cases hle : r ≤ k + 1
      · rw [if_pos hle, ih (k + 1 - r) (by omega)]
        have hdvd : r ∣ (k + 1 - r) ↔ r ∣ (k + 1) := by
          constructor
          · intro h1
            have h2 := Nat.dvd_add h1 (dvd_refl r)
            rwa [Nat.sub_add_cancel hle] at h2
          · intro h1
            exact Nat.dvd_sub h1 (dvd_refl r)
        simp [hdvd]
      · rw [if_neg hle]
        have hndvd : ¬ r ∣ (k + 1) := fun h => hle (Nat.le_of_dvd (Nat.succ_pos k) h)
        rw [if_neg hndvd]

private theorem james_sphere_cells (r : ℕ) (hr : 1 ≤ r) (k : ℕ) :
    Nonempty ((jamesCellsOfDim (fun _ : Unit => r) k) ≃ Fin (if r ∣ k then 1 else 0)) := by
  rcases jamesCellsOfDim_equiv (fun _ : Unit => r) (fun _ => hr) k with ⟨e⟩
  exact ⟨e.trans (finCongr (jamesCount_unit r hr k))⟩

/-! ### Part 4: Moore loop space `Ω_M Z` -/

private instance : LocallyCompactSpace ℝ≥0 :=
  isClosed_Ici.locallyCompactSpace

private theorem mooreLoop_ext {Z : PointedSpace} {a b : MooreLoop Z}
    (hlen : a.len = b.len) (hpath : a.path = b.path) : a = b := by
  cases a
  cases b
  simp only [MooreLoop.mk.injEq]
  exact ⟨hlen, hpath⟩

private theorem mooreMul_assoc {Z : PointedSpace} (a b c : MooreLoop Z) :
    mooreMul (mooreMul a b) c = mooreMul a (mooreMul b c) := by
  refine mooreLoop_ext (add_assoc a.len b.len c.len) ?_
  ext t
  change (if t ≤ a.len + b.len then (if t ≤ a.len then a.path t else b.path (t - a.len))
      else c.path (t - (a.len + b.len))) =
    (if t ≤ a.len then a.path t
      else if t - a.len ≤ b.len then b.path (t - a.len)
      else c.path (t - a.len - b.len))
  by_cases ha : t ≤ a.len
  · have hab : t ≤ a.len + b.len := le_trans ha le_self_add
    rw [if_pos hab, if_pos ha, if_pos ha]
  · rw [if_neg ha]
    by_cases hab : t ≤ a.len + b.len
    · have hsub : t - a.len ≤ b.len := tsub_le_iff_left.mpr hab
      rw [if_pos hab, if_neg ha, if_pos hsub]
    · have hsub : ¬ t - a.len ≤ b.len := fun h => hab (tsub_le_iff_left.mp h)
      rw [if_neg hab, if_neg ha, if_neg hsub, tsub_tsub]

private theorem mooreMul_one_left {Z : PointedSpace} (a : MooreLoop Z) :
    mooreMul (mooreOne Z) a = a := by
  refine mooreLoop_ext (zero_add a.len) ?_
  ext t
  change (if t ≤ 0 then Z.pt else a.path (t - 0)) = a.path t
  split_ifs with h
  · have ht : t = 0 := le_antisymm h zero_le
    subst ht
    exact a.source.symm
  · rw [tsub_zero]

private theorem mooreMul_one_right {Z : PointedSpace} (a : MooreLoop Z) :
    mooreMul a (mooreOne Z) = a := by
  refine mooreLoop_ext (add_zero a.len) ?_
  ext t
  change (if t ≤ a.len then a.path t else Z.pt) = a.path t
  split_ifs with h
  · rfl
  · exact (a.stop t (le_of_not_ge h)).symm

private theorem continuous_moore_len {Z : PointedSpace} :
    Continuous (fun m : MooreLoop Z => m.len) :=
  continuous_fst.comp (continuous_induced_dom (f := mooreToPair (Z := Z)))

private theorem continuous_moore_path {Z : PointedSpace} :
    Continuous (fun m : MooreLoop Z => m.path) :=
  continuous_snd.comp (continuous_induced_dom (f := mooreToPair (Z := Z)))

private theorem continuous_mooreMul (Z : PointedSpace) :
    Continuous (fun p : MooreLoop Z × MooreLoop Z => mooreMul p.1 p.2) := by
  rw [continuous_induced_rng]
  refine Continuous.prodMk
    ((continuous_moore_len.comp continuous_fst).add (continuous_moore_len.comp continuous_snd)) ?_
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have h1 : Continuous (fun q : (MooreLoop Z × MooreLoop Z) × ℝ≥0 => q.1.1.path q.2) :=
    continuous_eval.comp ((continuous_moore_path.comp (continuous_fst.comp continuous_fst)).prodMk
      continuous_snd)
  have h2 : Continuous (fun q : (MooreLoop Z × MooreLoop Z) × ℝ≥0 =>
      q.1.2.path (q.2 - q.1.1.len)) :=
    continuous_eval.comp ((continuous_moore_path.comp (continuous_snd.comp continuous_fst)).prodMk
      (continuous_snd.sub (continuous_moore_len.comp (continuous_fst.comp continuous_fst))))
  exact Continuous.if_le h1 h2 continuous_snd
    (continuous_moore_len.comp (continuous_fst.comp continuous_fst)) fun q hq => by
      rw [hq, q.1.1.stop q.1.1.len le_rfl, tsub_self, q.1.2.source]

private def unitToNNReal (s : I) : ℝ≥0 :=
  ⟨(s : ℝ), s.2.1⟩

private theorem continuous_unitToNNReal : Continuous unitToNNReal :=
  Continuous.subtype_mk continuous_subtype_val _

private theorem unitToNNReal_zero : unitToNNReal 0 = 0 := rfl

private theorem unitToNNReal_one : unitToNNReal 1 = 1 := rfl

private theorem unitToNNReal_symm_zero : unitToNNReal (unitInterval.symm 0) = 1 := by
  ext
  change (1 : ℝ) - 0 = 1
  ring

private theorem unitToNNReal_symm_one : unitToNNReal (unitInterval.symm 1) = 0 := by
  ext
  change (1 : ℝ) - 1 = 0
  ring

private noncomputable def nnrealClampUnit (t : ℝ≥0) : I :=
  Set.projIcc 0 1 zero_le_one (t : ℝ)

private theorem continuous_nnrealClampUnit : Continuous nnrealClampUnit :=
  (continuous_projIcc (h := zero_le_one)).comp continuous_subtype_val

private theorem nnrealClampUnit_zero : nnrealClampUnit 0 = 0 := by
  ext
  simp [nnrealClampUnit, Set.projIcc_left]

private theorem nnrealClampUnit_of_one_le {t : ℝ≥0} (ht : 1 ≤ t) :
    nnrealClampUnit t = 1 :=
  Set.projIcc_of_right_le zero_le_one (by exact_mod_cast ht)

private theorem nnrealClampUnit_unitToNNReal (s : I) :
    nnrealClampUnit (unitToNNReal s) = s :=
  Set.projIcc_of_mem zero_le_one s.2

private def mooreToLoop {Z : PointedSpace} (m : MooreLoop Z) : Path Z.pt Z.pt where
  toFun s := m.path (m.len * unitToNNReal s)
  continuous_toFun := m.path.continuous.comp (continuous_const.mul continuous_unitToNNReal)
  source' := by
    have h0 : unitToNNReal 0 = 0 := rfl
    rw [h0, mul_zero, m.source]
  target' := by
    have h1 : unitToNNReal 1 = 1 := rfl
    rw [h1, mul_one]
    exact m.stop m.len le_rfl

private noncomputable def loopToMoore {Z : PointedSpace} (ω : Path Z.pt Z.pt) : MooreLoop Z where
  len := 1
  path := ⟨fun t => ω (nnrealClampUnit t), ω.continuous.comp continuous_nnrealClampUnit⟩
  source := by
    change ω (nnrealClampUnit 0) = Z.pt
    rw [nnrealClampUnit_zero, ω.source]
  stop := fun t ht => by
    change ω (nnrealClampUnit t) = Z.pt
    rw [nnrealClampUnit_of_one_le ht, ω.target]

private theorem continuous_mooreToLoop (Z : PointedSpace) :
    Continuous (mooreToLoop (Z := Z)) := by
  rw [continuous_induced_rng]
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  exact continuous_eval.comp
    ((continuous_moore_path.comp continuous_fst).prodMk
      ((continuous_moore_len.comp continuous_fst).mul
        (continuous_unitToNNReal.comp continuous_snd)))

private theorem continuous_loopToMoore (Z : PointedSpace) :
    Continuous (loopToMoore (Z := Z)) := by
  rw [continuous_induced_rng]
  refine Continuous.prodMk continuous_const ?_
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  exact continuous_eval.comp
    (((continuous_induced_dom (f := (Path.toContinuousMap : Path Z.pt Z.pt → C(I, Z.carrier)))).comp
        continuous_fst).prodMk
      (continuous_nnrealClampUnit.comp continuous_snd))

private noncomputable def mooreHomotopyStep1 (Z : PointedSpace) (p : I × MooreLoop Z) :
    MooreLoop Z where
  len := 1 + unitToNNReal p.1 * p.2.len
  path :=
    ⟨fun t => p.2.path (p.2.len * unitToNNReal (nnrealClampUnit t)),
     p.2.path.continuous.comp
       (continuous_const.mul (continuous_unitToNNReal.comp continuous_nnrealClampUnit))⟩
  source := by
    change p.2.path (p.2.len * unitToNNReal (nnrealClampUnit 0)) = Z.pt
    rw [nnrealClampUnit_zero]
    have h0 : unitToNNReal 0 = 0 := rfl
    rw [h0, mul_zero, p.2.source]
  stop := fun t ht => by
    change p.2.path (p.2.len * unitToNNReal (nnrealClampUnit t)) = Z.pt
    have h1t : (1 : ℝ≥0) ≤ t := le_trans le_self_add ht
    rw [nnrealClampUnit_of_one_le h1t]
    have h1 : unitToNNReal 1 = 1 := rfl
    rw [h1, mul_one]
    exact p.2.stop p.2.len le_rfl

private noncomputable def mooreHomotopyStep2 (Z : PointedSpace) (p : I × MooreLoop Z) :
    MooreLoop Z where
  len := 1 + p.2.len
  path :=
    ⟨fun t => p.2.path
        (unitToNNReal (unitInterval.symm p.1) * (p.2.len * unitToNNReal (nnrealClampUnit t)) +
         unitToNNReal p.1 * t),
     p.2.path.continuous.comp
       ((continuous_const.mul
           (continuous_const.mul (continuous_unitToNNReal.comp continuous_nnrealClampUnit))).add
         (continuous_const.mul continuous_id))⟩
  source := by
    change p.2.path
      (unitToNNReal (unitInterval.symm p.1) * (p.2.len * unitToNNReal (nnrealClampUnit 0)) +
       unitToNNReal p.1 * 0) = Z.pt
    rw [nnrealClampUnit_zero]
    have h0 : unitToNNReal 0 = 0 := rfl
    rw [h0, mul_zero, mul_zero, mul_zero, add_zero, p.2.source]
  stop := fun t ht => by
    change p.2.path
      (unitToNNReal (unitInterval.symm p.1) * (p.2.len * unitToNNReal (nnrealClampUnit t)) +
       unitToNNReal p.1 * t) = Z.pt
    have h1t : (1 : ℝ≥0) ≤ t := le_trans le_self_add ht
    have hlt : p.2.len ≤ t := le_trans le_add_self ht
    rw [nnrealClampUnit_of_one_le h1t]
    have h1 : unitToNNReal 1 = 1 := rfl
    rw [h1, mul_one]
    have hsum1 : unitToNNReal (unitInterval.symm p.1) + unitToNNReal p.1 = 1 := by
      ext
      change (1 - (p.1 : ℝ)) + (p.1 : ℝ) = 1
      ring
    have hge : p.2.len ≤
        unitToNNReal (unitInterval.symm p.1) * p.2.len + unitToNNReal p.1 * t := by
      calc p.2.len = (unitToNNReal (unitInterval.symm p.1) + unitToNNReal p.1) * p.2.len := by
            rw [hsum1, one_mul]
        _ = unitToNNReal (unitInterval.symm p.1) * p.2.len + unitToNNReal p.1 * p.2.len :=
            add_mul _ _ _
        _ ≤ unitToNNReal (unitInterval.symm p.1) * p.2.len + unitToNNReal p.1 * t :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hlt zero_le)
    exact p.2.stop _ hge

private def mooreHomotopyStep3 (Z : PointedSpace) (p : I × MooreLoop Z) : MooreLoop Z where
  len := unitToNNReal (unitInterval.symm p.1) + p.2.len
  path := p.2.path
  source := p.2.source
  stop := fun t ht => p.2.stop t (le_trans le_add_self ht)

private theorem moore_homotopy_equiv_loop (Z : PointedSpace) :
    Nonempty (HomotopyEquiv (MooreLoop Z) (Path Z.pt Z.pt)) := by
  let toL : C(MooreLoop Z, Path Z.pt Z.pt) := ⟨mooreToLoop, continuous_mooreToLoop Z⟩
  let fromL : C(Path Z.pt Z.pt, MooreLoop Z) := ⟨loopToMoore, continuous_loopToMoore Z⟩
  have hStep1Cont : Continuous (mooreHomotopyStep1 Z) := by
    rw [continuous_induced_rng]
    refine Continuous.prodMk
      (continuous_const.add
        ((continuous_unitToNNReal.comp continuous_fst).mul
          (continuous_moore_len.comp continuous_snd))) ?_
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact continuous_eval.comp
      ((continuous_moore_path.comp (continuous_snd.comp continuous_fst)).prodMk
        ((continuous_moore_len.comp (continuous_snd.comp continuous_fst)).mul
          (continuous_unitToNNReal.comp (continuous_nnrealClampUnit.comp continuous_snd))))
  have hStep2Cont : Continuous (mooreHomotopyStep2 Z) := by
    rw [continuous_induced_rng]
    refine Continuous.prodMk
      (continuous_const.add (continuous_moore_len.comp continuous_snd)) ?_
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have hSymm : Continuous (fun q : (I × MooreLoop Z) × ℝ≥0 =>
        unitToNNReal (unitInterval.symm q.1.1)) :=
      continuous_unitToNNReal.comp
        (unitInterval.continuous_symm.comp (continuous_fst.comp continuous_fst))
    have hS : Continuous (fun q : (I × MooreLoop Z) × ℝ≥0 => unitToNNReal q.1.1) :=
      continuous_unitToNNReal.comp (continuous_fst.comp continuous_fst)
    have hLen : Continuous (fun q : (I × MooreLoop Z) × ℝ≥0 => q.1.2.len) :=
      continuous_moore_len.comp (continuous_snd.comp continuous_fst)
    have hClamp : Continuous (fun q : (I × MooreLoop Z) × ℝ≥0 =>
        unitToNNReal (nnrealClampUnit q.2)) :=
      continuous_unitToNNReal.comp (continuous_nnrealClampUnit.comp continuous_snd)
    exact continuous_eval.comp
      ((continuous_moore_path.comp (continuous_snd.comp continuous_fst)).prodMk
        ((hSymm.mul (hLen.mul hClamp)).add (hS.mul continuous_snd)))
  have hStep3Cont : Continuous (mooreHomotopyStep3 Z) := by
    rw [continuous_induced_rng]
    refine Continuous.prodMk ?_
      (show Continuous (fun p : I × MooreLoop Z => p.2.path) from
        continuous_moore_path.comp continuous_snd)
    exact (continuous_unitToNNReal.comp (unitInterval.continuous_symm.comp continuous_fst)).add
      (continuous_moore_len.comp continuous_snd)
  let mid1 : C(MooreLoop Z, MooreLoop Z) :=
    ⟨fun m => mooreHomotopyStep1 Z (1, m), hStep1Cont.comp (continuous_const.prodMk continuous_id)⟩
  let mid2 : C(MooreLoop Z, MooreLoop Z) :=
    ⟨fun m => mooreHomotopyStep3 Z (0, m), hStep3Cont.comp (continuous_const.prodMk continuous_id)⟩
  have h1 : ContinuousMap.Homotopic (fromL.comp toL) mid1 := by
    refine ⟨{
      toFun := mooreHomotopyStep1 Z
      continuous_toFun := hStep1Cont
      map_zero_left := fun m => by
        refine mooreLoop_ext ?_ ?_
        · change 1 + (0 : ℝ≥0) * m.len = 1
          simp
        · ext t
          rfl
      map_one_left := fun m => rfl }⟩
  have h2 : ContinuousMap.Homotopic mid1 mid2 := by
    refine ⟨{
      toFun := mooreHomotopyStep2 Z
      continuous_toFun := hStep2Cont
      map_zero_left := fun m => by
        refine mooreLoop_ext ?_ ?_
        · change 1 + m.len = 1 + unitToNNReal 1 * m.len
          rw [unitToNNReal_one, one_mul]
        · ext t
          change m.path (unitToNNReal (unitInterval.symm 0) *
              (m.len * unitToNNReal (nnrealClampUnit t)) + unitToNNReal 0 * t) =
            m.path (m.len * unitToNNReal (nnrealClampUnit t))
          rw [unitToNNReal_symm_zero, unitToNNReal_zero, one_mul, zero_mul, add_zero]
      map_one_left := fun m => by
        refine mooreLoop_ext ?_ ?_
        · change 1 + m.len = unitToNNReal (unitInterval.symm 0) + m.len
          rw [unitToNNReal_symm_zero]
        · ext t
          change m.path (unitToNNReal (unitInterval.symm 1) *
              (m.len * unitToNNReal (nnrealClampUnit t)) + unitToNNReal 1 * t) = m.path t
          rw [unitToNNReal_symm_one, unitToNNReal_one, zero_mul, one_mul, zero_add] }⟩
  have h3 : ContinuousMap.Homotopic mid2 (ContinuousMap.id (MooreLoop Z)) := by
    refine ⟨{
      toFun := mooreHomotopyStep3 Z
      continuous_toFun := hStep3Cont
      map_zero_left := fun m => rfl
      map_one_left := fun m => by
        refine mooreLoop_ext ?_ rfl
        change unitToNNReal (unitInterval.symm 1) + m.len = m.len
        rw [unitToNNReal_symm_one, zero_add] }⟩
  refine ⟨{
    toFun := toL
    invFun := fromL
    left_inv := (h1.trans h2).trans h3
    right_inv := by
      have hEq : toL.comp fromL = ContinuousMap.id (Path Z.pt Z.pt) := by
        ext ω s
        change ω (nnrealClampUnit (1 * unitToNNReal s)) = ω s
        rw [one_mul, nnrealClampUnit_unitToNNReal]
      rw [hEq] }⟩

/-! ### Part 5: Simplicial mapping complex `SimpMap K L` -/

private theorem simpHom_ext {K L : SimpSet} {f g : SimpHom K L}
    (h : ∀ n x, f.app n x = g.app n x) : f = g := by
  cases f
  cases g
  simp only [SimpHom.mk.injEq]
  funext n x
  exact h n x

private theorem simpMap_adjunction (A K L : SimpSet) :
    Nonempty (SimpHom (simpProd A K) L ≃ SimpHom A (simpMap K L)) :=
  ⟨{ toFun := fun Φ =>
       { app := fun n a =>
           { app := fun r p => Φ.app r (A.map p.1 a, p.2)
             natural := fun g p => by
               have h := Φ.natural g (A.map p.1 a, p.2)
               simpa [simpProd, stdSimplex, A.map_comp] using h }
         natural := fun f a => by
           refine simpHom_ext fun r p => ?_
           rcases p with ⟨u, x⟩
           exact congrArg (fun b => Φ.app r (b, x)) (A.map_comp f u a).symm }
     invFun := fun Ψ =>
       { app := fun n p => (Ψ.app n p.1).app n (OrderHom.id, p.2)
         natural := fun f p => by
           rcases p with ⟨a, x⟩
           change (Ψ.app _ (A.map f a)).app _ (OrderHom.id, K.map f x) =
             L.map f ((Ψ.app _ a).app _ (OrderHom.id, x))
           rw [Ψ.natural f a]
           have h3 := (Ψ.app _ a).natural f (OrderHom.id, x)
           simpa [simpMap, simpProd, stdSimplex] using h3 }
     left_inv := fun Φ => by
       refine simpHom_ext fun n p => ?_
       rcases p with ⟨a, x⟩
       change Φ.app n (A.map OrderHom.id a, x) = Φ.app n (a, x)
       rw [A.map_id]
     right_inv := fun Ψ => by
       refine simpHom_ext fun n a => simpHom_ext fun r p => ?_
       rcases p with ⟨u, x⟩
       change (Ψ.app r (A.map u a)).app r (OrderHom.id, x) = (Ψ.app n a).app r (u, x)
       rw [Ψ.natural u a]
       rfl }⟩

private theorem simpMap_zero_and_one (K L : SimpSet) :
    Nonempty ((simpMap K L).obj 0 ≃ SimpHom K L) ∧
    ∀ (h : (simpMap K L).obj 1),
      (∀ n (x : K.obj n), simpMapEval h n (faceOne.comp (OrderHom.const _ 0)) x =
        simpMapEval ((simpMap K L).map faceOne h) n (OrderHom.const _ 0) x) ∧
      (∀ n (x : K.obj n), simpMapEval h n (faceZero.comp (OrderHom.const _ 0)) x =
        simpMapEval ((simpMap K L).map faceZero h) n (OrderHom.const _ 0) x) := by
  refine ⟨⟨{
    toFun := fun Φ =>
      { app := fun n x => Φ.app n (OrderHom.const _ 0, x)
        natural := fun f x => by
          have h := Φ.natural f (OrderHom.const _ 0, x)
          have hu : (OrderHom.const (Fin (_ + 1)) (0 : Fin 1)).comp f =
              OrderHom.const _ 0 := by
            apply OrderHom.ext
            funext i
            exact Fin.eq_zero _
          simpa [simpProd, stdSimplex, hu] using h }
    invFun := fun Ψ =>
      { app := fun n p => Ψ.app n p.2
        natural := fun f p => Ψ.natural f p.2 }
    left_inv := fun Φ => by
      refine simpHom_ext fun n p => ?_
      rcases p with ⟨u, x⟩
      have hu : OrderHom.const (Fin (n + 1)) (0 : Fin 1) = u := by
        apply OrderHom.ext
        funext i
        exact (Fin.eq_zero _).symm
      change Φ.app n (OrderHom.const _ 0, x) = Φ.app n (u, x)
      rw [hu]
    right_inv := fun Ψ => by
      refine simpHom_ext fun n x => rfl }⟩, fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩

end OMA.P_mo_484045

theorem OMA.solution : type_of% @OMA.S_mo_484045.main :=
  ⟨OMA.P_mo_484045.compactOpen_exp_homeo,
   OMA.P_mo_484045.homotopyEquiv_postcomp,
   OMA.P_mo_484045.homotopyEquiv_precomp,
   fun K =>
     ⟨OMA.P_mo_484045.jamesMul_assoc K,
      OMA.P_mo_484045.jamesMul_one_left K,
      OMA.P_mo_484045.jamesMul_one_right K,
      OMA.P_mo_484045.james_universal K⟩,
   OMA.P_mo_484045.jamesFiltration_props,
   OMA.P_mo_484045.james_cell_count,
   OMA.P_mo_484045.james_sphere_cells,
   fun Z =>
     ⟨OMA.P_mo_484045.mooreMul_assoc,
      OMA.P_mo_484045.mooreMul_one_left,
      OMA.P_mo_484045.mooreMul_one_right,
      OMA.P_mo_484045.continuous_mooreMul Z,
      OMA.P_mo_484045.moore_homotopy_equiv_loop Z⟩,
   OMA.P_mo_484045.simpMap_adjunction,
   OMA.P_mo_484045.simpMap_zero_and_one⟩
