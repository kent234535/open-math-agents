import OMAStatements.S_mo_205998

open OMA.S_mo_205998

namespace OMA.P_mo_205998

private lemma exists_ne_zero_of_ne_bot {R M : Type} [Ring R] [AddCommGroup M] [Module R M]
    {U : Submodule R M} (hU : U ≠ ⊥) : ∃ u ∈ U, u ≠ 0 := by
  by_contra h
  apply hU
  rw [Submodule.eq_bot_iff]
  intro u hu
  by_contra hu0
  exact h ⟨u, hu, hu0⟩

private lemma part1 (K A M : Type) [Field K] [Ring A] [AddCommGroup M]
    [Module K M] [Module A M] (hB : IsBrick K A M) : IsIndecomposable A M := by
  refine ⟨hB.1, fun U V hUV => ?_⟩
  by_cases hU : U = ⊥
  · exact Or.inl hU
  · right
    let p : M →ₗ[A] M := U.subtype.comp (Submodule.projectionOnto U V hUV)
    rcases hB.2 p with ⟨c, hc⟩
    obtain ⟨u, huU, hu0⟩ := exists_ne_zero_of_ne_bot hU
    have hpu : p u = u := by
      change (Submodule.projectionOnto U V hUV u : M) = u
      have := Submodule.projectionOnto_apply_left hUV ⟨u, huU⟩
      exact congrArg Subtype.val this
    have hc1 : c = 1 := by
      have h1 : (c - 1) • u = 0 := by
        rw [sub_smul, one_smul, ← hc u, hpu, sub_self]
      rcases smul_eq_zero.mp h1 with h | h
      · exact sub_eq_zero.mp h
      · exact absurd h hu0
    rw [Submodule.eq_bot_iff]
    intro v hvV
    have hpv : p v = 0 := by
      change (Submodule.projectionOnto U V hUV v : M) = 0
      have := Submodule.projectionOnto_apply_right hUV ⟨v, hvV⟩
      exact congrArg Subtype.val this
    have := hc v
    rw [hpv, hc1, one_smul] at this
    exact this.symm

private lemma part2 (K A M : Type) [Field K] [Ring A] [Algebra K A] [AddCommGroup M]
    [Module K M] [Module A M] [IsScalarTower K A M] (h1 : Module.finrank K M = 1) :
    IsBrick K A M := by
  have : Module.Finite K M := Module.finite_of_finrank_pos (by omega)
  have hM : Nontrivial M := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have h0 : Module.finrank K M = 0 := Module.finrank_zero_of_subsingleton
    omega
  refine ⟨hM, fun f => ?_⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : M)
  have hspan : Submodule.span K ({v} : Set M) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_singleton hv, h1]
  have hfv : f v ∈ Submodule.span K ({v} : Set M) := by
    rw [hspan]; trivial
  rcases Submodule.mem_span_singleton.mp hfv with ⟨c, hc⟩
  refine ⟨c, fun x => ?_⟩
  have hx : x ∈ Submodule.span K ({v} : Set M) := by
    rw [hspan]; trivial
  rcases Submodule.mem_span_singleton.mp hx with ⟨a, rfl⟩
  calc f (a • v) = f (algebraMap K A a • v) := by rw [algebraMap_smul]
    _ = algebraMap K A a • f v := f.map_smul _ _
    _ = a • (c • v) := by rw [algebraMap_smul, hc]
    _ = c • (a • v) := smul_comm a c v

private lemma smul_eq_zero_of_finrank_one {K A M : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] [Module A M] [IsScalarTower K A M]
    {m : Ideal A} {r : ℕ} (hm_nil : m ^ r = ⊥) (h1 : Module.finrank K M = 1)
    {a : A} (ha : a ∈ m) (x : M) : a • x = 0 := by
  have : Module.Finite K M := Module.finite_of_finrank_pos (by omega)
  by_cases hx : x = 0
  · simp [hx]
  · have hspan : Submodule.span K ({x} : Set M) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_singleton hx, h1]
    have hax : a • x ∈ Submodule.span K ({x} : Set M) := by
      rw [hspan]; trivial
    rcases Submodule.mem_span_singleton.mp hax with ⟨c, hc⟩
    have hpow : ∀ k : ℕ, (a ^ k) • x = (c ^ k) • x := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', mul_smul, ih, smul_comm, ← hc, ← mul_smul, pow_succ', mul_comm]
    have har : a ^ r = 0 := by
      have hmem : a ^ r ∈ m ^ r := Ideal.pow_mem_pow ha r
      rwa [hm_nil, Ideal.mem_bot] at hmem
    have hcr : (c ^ r) • x = 0 := by
      rw [← hpow r, har, zero_smul]
    have hc0 : c = 0 := by
      rcases smul_eq_zero.mp hcr with h | h
      · exact eq_zero_of_pow_eq_zero h
      · exact absurd h hx
    rw [← hc, hc0, zero_smul]

private lemma finrank_one_iso_quotient {K A M : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] [Module A M] [IsScalarTower K A M]
    {m : Ideal A} (hm_split : ∀ a : A, ∃ c : K, a - algebraMap K A c ∈ m)
    {r : ℕ} (hm_nil : m ^ r = ⊥) (h1 : Module.finrank K M = 1) :
    Nonempty (M ≃ₗ[A] A ⧸ m) := by
  have : Module.Finite K M := Module.finite_of_finrank_pos (by omega)
  have hM : Nontrivial M := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have h0 : Module.finrank K M = 0 := Module.finrank_zero_of_subsingleton
    omega
  obtain ⟨v, hv⟩ := exists_ne (0 : M)
  have hspan : Submodule.span K ({v} : Set M) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_singleton hv, h1]
  let φ : A →ₗ[A] M := LinearMap.toSpanSingleton A M v
  have hker : m ≤ LinearMap.ker φ := by
    intro a ha
    change a • v = 0
    exact smul_eq_zero_of_finrank_one hm_nil h1 ha v
  let ψ : A ⧸ m →ₗ[A] M := Submodule.liftQ m φ hker
  have hinj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro q hq
    rcases Ideal.Quotient.mk_surjective q with ⟨a, rfl⟩
    have hav : a • v = 0 := hq
    rcases hm_split a with ⟨c, hc⟩
    have hsub : (a - algebraMap K A c) • v = 0 :=
      smul_eq_zero_of_finrank_one hm_nil h1 hc v
    have hcv : c • v = 0 := by
      rw [sub_smul, hav, zero_sub, neg_eq_zero, algebraMap_smul] at hsub
      exact hsub
    have hc0 : c = 0 := (smul_eq_zero.mp hcv).resolve_right hv
    have ham : a ∈ m := by
      simpa [hc0] using hc
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ham
  have hsurj : Function.Surjective ψ := by
    intro x
    have hx : x ∈ Submodule.span K ({v} : Set M) := by
      rw [hspan]; trivial
    rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
    refine ⟨Ideal.Quotient.mk m (algebraMap K A c), ?_⟩
    change algebraMap K A c • v = c • v
    rw [algebraMap_smul]
  exact ⟨(LinearEquiv.ofBijective ψ ⟨hinj, hsurj⟩).symm⟩

private lemma exists_functional_vanishing_on {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    (P : Submodule K M) (hP : P ≠ ⊤) :
    ∃ (φ : M →ₗ[K] K) (w₀ : M), (∀ p ∈ P, φ p = 0) ∧ φ w₀ = 1 := by
  classical
  obtain ⟨W, hPW⟩ := Submodule.exists_isCompl P
  have hW : W ≠ ⊥ := by
    intro h
    apply hP
    rw [← hPW.sup_eq_top, h, sup_bot_eq]
  obtain ⟨w₀, hw₀W, hw₀0⟩ := exists_ne_zero_of_ne_bot hW
  let w₀' : W := ⟨w₀, hw₀W⟩
  have hw₀'0 : w₀' ≠ 0 := fun h => hw₀0 (congrArg Subtype.val h)
  let L : Submodule K W := Submodule.span K ({w₀'} : Set W)
  obtain ⟨Q, hLQ⟩ := Submodule.exists_isCompl L
  let coordFun : L → K := fun y => (Submodule.mem_span_singleton.mp y.2).choose
  have hcoord : ∀ y : L, coordFun y • w₀' = y.1 :=
    fun y => (Submodule.mem_span_singleton.mp y.2).choose_spec
  let coord : L →ₗ[K] K :=
    { toFun := coordFun
      map_add' := fun y₁ y₂ => by
        apply smul_left_injective K hw₀'0
        dsimp only
        rw [add_smul, hcoord y₁, hcoord y₂, hcoord (y₁ + y₂)]
        rfl
      map_smul' := fun c y => by
        apply smul_left_injective K hw₀'0
        dsimp only [RingHom.id_apply, smul_eq_mul]
        rw [mul_smul, hcoord y, hcoord (c • y)]
        rfl }
  let φ : M →ₗ[K] K :=
    coord.comp ((Submodule.projectionOnto L Q hLQ).comp (Submodule.projectionOnto W P hPW.symm))
  refine ⟨φ, w₀, ?_, ?_⟩
  · intro p hp
    change coord (Submodule.projectionOnto L Q hLQ (Submodule.projectionOnto W P hPW.symm p)) = 0
    rw [Submodule.projectionOnto_apply_right hPW.symm ⟨p, hp⟩, map_zero, map_zero]
  · change coord (Submodule.projectionOnto L Q hLQ (Submodule.projectionOnto W P hPW.symm w₀)) = 1
    have h1 : Submodule.projectionOnto W P hPW.symm w₀ = w₀' :=
      Submodule.projectionOnto_apply_left hPW.symm w₀'
    rw [h1]
    have hw₀L : w₀' ∈ L := Submodule.subset_span (Set.mem_singleton _)
    have h2 : Submodule.projectionOnto L Q hLQ w₀' = ⟨w₀', hw₀L⟩ :=
      Submodule.projectionOnto_apply_left hLQ ⟨w₀', hw₀L⟩
    rw [h2]
    apply smul_left_injective K hw₀'0
    dsimp only
    rw [one_smul]
    exact hcoord ⟨w₀', hw₀L⟩

private lemma brick_finrank_one {K A M : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] [Module A M] [IsScalarTower K A M] [Module.Finite K M]
    {m : Ideal A} (hm_ne : m ≠ ⊤)
    (hm_split : ∀ a : A, ∃ c : K, a - algebraMap K A c ∈ m)
    {r : ℕ} (hm_nil : m ^ r = ⊥) (hB : IsBrick K A M) :
    Module.finrank K M = 1 := by
  classical
  have : Nontrivial M := hB.1
  by_contra hne1
  have hne0 : Module.finrank K M ≠ 0 := by
    intro h0
    have hsub : Subsingleton M := Module.finrank_zero_iff.mp h0
    exact false_of_nontrivial_of_subsingleton M
  have hge2 : 2 ≤ Module.finrank K M := by omega
  let mM : Submodule A M := m • (⊤ : Submodule A M)
  by_cases hmM_bot : mM = ⊥
  · have hm_ann : ∀ a ∈ m, ∀ x : M, a • x = 0 := by
      intro a ha x
      have hmem : a • x ∈ mM := Submodule.smul_mem_smul ha trivial
      rwa [hmM_bot, Submodule.mem_bot] at hmem
    obtain ⟨v, hv⟩ := exists_ne (0 : M)
    let U : Submodule K M := Submodule.span K ({v} : Set M)
    have hU_ne_top : U ≠ ⊤ := by
      intro htop
      have hfr : Module.finrank K U = Module.finrank K M := by
        rw [htop, finrank_top]
      rw [finrank_span_singleton hv] at hfr
      omega
    obtain ⟨V, hUV⟩ := Submodule.exists_isCompl U
    have hV_ne_bot : V ≠ ⊥ := by
      intro hbot
      apply hU_ne_top
      rw [← hUV.sup_eq_top, hbot, sup_bot_eq]
    let gK : M →ₗ[K] M := U.subtype.comp (Submodule.projectionOnto U V hUV)
    let gA : M →ₗ[A] M :=
      { toFun := gK
        map_add' := gK.map_add'
        map_smul' := fun a x => by
          rcases hm_split a with ⟨c, hc⟩
          have ha_eq : a = algebraMap K A c + (a - algebraMap K A c) := by ring
          have h1 : a • x = c • x := by
            conv_lhs => rw [ha_eq]
            rw [add_smul, algebraMap_smul, hm_ann _ hc x, add_zero]
          have h2 : a • gK x = c • gK x := by
            conv_lhs => rw [ha_eq]
            rw [add_smul, algebraMap_smul, hm_ann _ hc (gK x), add_zero]
          rw [RingHom.id_apply, h1, h2, gK.map_smul] }
    rcases hB.2 gA with ⟨c, hc⟩
    have hgv : gK v = v := by
      have hvU : v ∈ U := Submodule.subset_span (Set.mem_singleton _)
      exact congrArg Subtype.val (Submodule.projectionOnto_apply_left hUV ⟨v, hvU⟩)
    have hc1 : c = 1 := by
      have h1 : (c - 1) • v = 0 := by
        have hcv : gK v = c • v := hc v
        rw [sub_smul, one_smul, ← hcv, hgv, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hv)
    obtain ⟨w, hwV, hw0⟩ := exists_ne_zero_of_ne_bot hV_ne_bot
    have hgw : gK w = 0 :=
      congrArg Subtype.val (Submodule.projectionOnto_apply_right hUV ⟨w, hwV⟩)
    have hcw : gK w = c • w := hc w
    rw [hgw, hc1, one_smul] at hcw
    exact hw0 hcw.symm
  · have hr_pos : 1 ≤ r := by
      by_contra h
      have hr0 : r = 0 := by omega
      rw [hr0, pow_zero, Ideal.one_eq_top] at hm_nil
      have h1 : (1 : A) ∈ (⊥ : Ideal A) := hm_nil ▸ Submodule.mem_top
      rw [Ideal.mem_bot] at h1
      have : ∀ a : A, a = 0 := fun a => by rw [← mul_one a, h1, mul_zero]
      apply hm_ne
      ext a
      simp [this a]
    have hm_pow_r : (m ^ r) • (⊤ : Submodule A M) = ⊥ := by
      rw [hm_nil, Submodule.bot_smul]
    have hmM_ne_top : mM ≠ ⊤ := by
      intro htop
      have hall : ∀ k : ℕ, (m ^ k) • (⊤ : Submodule A M) = ⊤ := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', mul_smul, ih]
          exact htop
      have hbot_eq_top : (⊥ : Submodule A M) = ⊤ := by
        rw [← hm_pow_r, hall r]
      obtain ⟨v, hv⟩ := exists_ne (0 : M)
      have hv0 : v ∈ (⊥ : Submodule A M) := hbot_eq_top ▸ Submodule.mem_top
      rw [Submodule.mem_bot] at hv0
      exact hv hv0
    let S : Finset ℕ := (Finset.range (r + 1)).filter (fun k => (m ^ k) • (⊤ : Submodule A M) ≠ ⊥)
    have h1S : 1 ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      simpa [mM] using hmM_bot
    have hS : S.Nonempty := ⟨1, h1S⟩
    let s : ℕ := S.max' hS
    have hs_mem : s ∈ S := Finset.max'_mem S hS
    have hs_ne : (m ^ s) • (⊤ : Submodule A M) ≠ ⊥ := (Finset.mem_filter.mp hs_mem).2
    have hs_ge1 : 1 ≤ s := Finset.le_max' S 1 h1S
    have hs_lt_r : s < r := by
      have hs_le : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hs_mem).1)
      have hs_ne_r : s ≠ r := by
        intro hsr
        exact hs_ne (hsr ▸ hm_pow_r)
      omega
    have hs1_bot : (m ^ (s + 1)) • (⊤ : Submodule A M) = ⊥ := by
      by_contra hne
      have hs1S : s + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩
      have hle : s + 1 ≤ s := Finset.le_max' S (s + 1) hs1S
      omega
    obtain ⟨v, hvN, hv0⟩ := exists_ne_zero_of_ne_bot hs_ne
    have hv_mM : v ∈ mM := by
      have hle : (m ^ s) • (⊤ : Submodule A M) ≤ m • (⊤ : Submodule A M) :=
        Submodule.smul_mono_left (Ideal.pow_le_self (by omega))
      exact hle hvN
    have hv_ann : ∀ a ∈ m, a • v = 0 := by
      intro a ha
      have hmem : a • v ∈ m • ((m ^ s) • (⊤ : Submodule A M)) :=
        Submodule.smul_mem_smul ha hvN
      rw [← mul_smul, ← pow_succ', hs1_bot, Submodule.mem_bot] at hmem
      exact hmem
    let P : Submodule K M := mM.restrictScalars K
    have hP_ne_top : P ≠ ⊤ := by
      intro htop
      apply hmM_ne_top
      ext x
      have hx : x ∈ P := htop ▸ Submodule.mem_top
      exact ⟨fun _ => trivial, fun _ => hx⟩
    obtain ⟨φ, w₀, hφP, hφw₀⟩ := exists_functional_vanishing_on P hP_ne_top
    have hf_smul : ∀ (a : A) (x : M), φ (a • x) • v = a • (φ x • v) := by
      intro a x
      rcases hm_split a with ⟨c, hc⟩
      set b : A := a - algebraMap K A c
      have ha_eq : a = algebraMap K A c + b := by dsimp only [b]; ring
      have hbxM : b • x ∈ mM := Submodule.smul_mem_smul hc (Submodule.mem_top : x ∈ (⊤ : Submodule A M))
      have hbxP : b • x ∈ P := hbxM
      have hbv0 : b • (φ x • v) = 0 := by
        rw [← algebraMap_smul A (φ x) v, ← mul_smul, mul_comm, mul_smul, hv_ann b hc, smul_zero]
      have h1 : a • x = c • x + b • x := by
        rw [ha_eq, add_smul, algebraMap_smul]
      have h2 : φ (a • x) = c * φ x := by
        rw [h1, map_add, map_smul, hφP _ hbxP, add_zero, smul_eq_mul]
      rw [h2, mul_smul, ha_eq, add_smul, algebraMap_smul, hbv0, add_zero]
    let f : M →ₗ[A] M :=
      { toFun := fun x => φ x • v
        map_add' := fun x y => by rw [map_add, add_smul]
        map_smul' := fun a x => by rw [RingHom.id_apply]; exact hf_smul a x }
    rcases hB.2 f with ⟨c, hc⟩
    have hfv : f v = 0 := by
      change φ v • v = 0
      have hvP : v ∈ P := hv_mM
      rw [hφP v hvP, zero_smul]
    have hc0 : c = 0 := by
      have hcv : c • v = 0 := by rw [← hc v, hfv]
      exact (smul_eq_zero.mp hcv).resolve_right hv0
    have hfw₀ : f w₀ = v := by
      change φ w₀ • v = v
      rw [hφw₀, one_smul]
    have := hc w₀
    rw [hfw₀, hc0, zero_smul] at this
    exact hv0 this

private lemma part3 (K A : Type) [Field K] [CommRing A] [Algebra K A] (m : Ideal A)
    (hm_ne : m ≠ ⊤) (hm_split : ∀ a : A, ∃ c : K, a - algebraMap K A c ∈ m)
    (hm_nil : ∃ r : ℕ, m ^ r = ⊥) :
    IsBrick K A (A ⧸ m) ∧
    ∀ (M : Type) [AddCommGroup M] [Module K M] [Module A M]
      [IsScalarTower K A M] [Module.Finite K M],
      (IsBrick K A M ↔ Module.finrank K M = 1) ∧
      (IsBrick K A M → Nonempty (M ≃ₗ[A] A ⧸ m)) := by
  rcases hm_nil with ⟨r, hm_nil⟩
  have hquot_finrank : Module.finrank K (A ⧸ m) = 1 := by
    have h1ne : (1 : A ⧸ m) ≠ 0 := by
      intro h
      apply hm_ne
      rw [Ideal.eq_top_iff_one]
      exact Ideal.Quotient.eq_zero_iff_mem.mp h
    have hspan : Submodule.span K ({(1 : A ⧸ m)} : Set (A ⧸ m)) = ⊤ := by
      ext q
      simp only [Submodule.mem_top, iff_true]
      rcases Ideal.Quotient.mk_surjective q with ⟨a, rfl⟩
      rcases hm_split a with ⟨c, hc⟩
      rw [Submodule.mem_span_singleton]
      refine ⟨c, ?_⟩
      have heq : Ideal.Quotient.mk m a = Ideal.Quotient.mk m (algebraMap K A c) :=
        Ideal.Quotient.eq.mpr hc
      rw [heq]
      change c • Ideal.Quotient.mk m 1 = Ideal.Quotient.mk m (algebraMap K A c)
      rw [← algebraMap_smul A c (Ideal.Quotient.mk m 1)]
      change Ideal.Quotient.mk m (algebraMap K A c * 1) = Ideal.Quotient.mk m (algebraMap K A c)
      rw [mul_one]
    rw [← finrank_top K (A ⧸ m), ← hspan, finrank_span_singleton h1ne]
  refine ⟨part2 K A (A ⧸ m) hquot_finrank, fun M _ _ _ _ _ => ?_⟩
  refine ⟨⟨brick_finrank_one hm_ne hm_split hm_nil, part2 K A M⟩, fun hB => ?_⟩
  exact finrank_one_iso_quotient hm_split hm_nil (brick_finrank_one hm_ne hm_split hm_nil hB)

private def trivSqZeroEquivFin3 (K : Type) [Field K] :
    TrivSqZeroExt K (K × K) ≃ₗ[K] (Fin 3 → K) where
  toFun z := ![z.fst, z.snd.1, z.snd.2]
  map_add' x y := by
    ext i
    fin_cases i <;> simp
  map_smul' c x := by
    ext i
    fin_cases i <;> simp
  invFun v := TrivSqZeroExt.inl (v 0) + TrivSqZeroExt.inr (v 1, v 2)
  left_inv z := by
    ext <;> simp
  right_inv v := by
    ext i
    fin_cases i <;> simp

private def act {K : Type} [Field K] (μ : K) (z : TrivSqZeroExt K (K × K)) (p : K × K) : K × K :=
  (z.fst * p.1 + (z.snd.1 + μ * z.snd.2) * p.2, z.fst * p.2)

private lemma part4 (K : Type) [Field K] :
    Module.finrank K (TrivSqZeroExt K (K × K)) = 3 ∧
    (∃ m : Ideal (TrivSqZeroExt K (K × K)),
      m ≠ ⊤ ∧
      m ^ 2 = ⊥ ∧
      ∀ a : TrivSqZeroExt K (K × K),
        ∃ c : K, a - algebraMap K (TrivSqZeroExt K (K × K)) c ∈ m) ∧
    ∃ (F : K → Type) (_ : ∀ μ, AddCommGroup (F μ)) (_ : ∀ μ, Module K (F μ))
      (_ : ∀ μ, Module (TrivSqZeroExt K (K × K)) (F μ)),
      (∀ μ, IsScalarTower K (TrivSqZeroExt K (K × K)) (F μ)) ∧
      (∀ μ, Module.finrank K (F μ) = 2) ∧
      (∀ μ, IsIndecomposable (TrivSqZeroExt K (K × K)) (F μ)) ∧
      (∀ μ ν, μ ≠ ν → ¬ Nonempty (F μ ≃ₗ[TrivSqZeroExt K (K × K)] F ν)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [(trivSqZeroEquivFin3 K).finrank_eq, Module.finrank_pi, Fintype.card_fin]
  · let m : Ideal (TrivSqZeroExt K (K × K)) := RingHom.ker (TrivSqZeroExt.fstHom K K (K × K))
    refine ⟨m, ?_, ?_, ?_⟩
    · intro htop
      have h1 : (1 : TrivSqZeroExt K (K × K)) ∈ m := htop ▸ Submodule.mem_top
      change (1 : TrivSqZeroExt K (K × K)).fst = 0 at h1
      simp at h1
    · rw [eq_bot_iff, pow_two, Ideal.mul_le]
      intro x hx y hy
      rw [Ideal.mem_bot]
      have hx0 : x.fst = 0 := hx
      have hy0 : y.fst = 0 := hy
      apply TrivSqZeroExt.ext
      · rw [TrivSqZeroExt.fst_mul, hx0, zero_mul, TrivSqZeroExt.fst_zero]
      · rw [TrivSqZeroExt.snd_mul, hx0, hy0, zero_smul, op_smul_eq_smul, zero_smul, add_zero, TrivSqZeroExt.snd_zero]
    · intro a
      refine ⟨a.fst, ?_⟩
      change (a - TrivSqZeroExt.inl a.fst).fst = 0
      rw [TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_inl, sub_self]
  · let instA : ∀ _μ : K, Module (TrivSqZeroExt K (K × K)) (K × K) := fun μ =>
      { smul := act μ
        one_smul := fun p => by
          change act μ 1 p = p
          ext <;> simp [act]
        mul_smul := fun z₁ z₂ p => by
          change act μ (z₁ * z₂) p = act μ z₁ (act μ z₂ p)
          ext
          · simp only [act, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, Prod.fst_add,
              Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, op_smul_eq_smul]
            ring
          · simp only [act, TrivSqZeroExt.fst_mul]
            ring
        smul_zero := fun z => by
          change act μ z 0 = 0
          ext <;> simp [act]
        smul_add := fun z p₁ p₂ => by
          change act μ z (p₁ + p₂) = act μ z p₁ + act μ z p₂
          ext <;> simp only [act, Prod.fst_add, Prod.snd_add] <;> ring
        add_smul := fun z₁ z₂ p => by
          change act μ (z₁ + z₂) p = act μ z₁ p + act μ z₂ p
          ext <;> simp only [act, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add,
            Prod.fst_add, Prod.snd_add] <;> ring
        zero_smul := fun p => by
          change act μ 0 p = 0
          ext <;> simp [act] }
    refine ⟨fun _ => K × K, fun _ => inferInstance, fun _ => inferInstance, instA, ?_, ?_, ?_, ?_⟩
    · intro μ
      let _ : Module (TrivSqZeroExt K (K × K)) (K × K) := instA μ
      exact ⟨fun c z p => by
        change act μ (c • z) p = c • act μ z p
        ext
        · simp only [act, TrivSqZeroExt.fst_smul, TrivSqZeroExt.snd_smul, Prod.smul_fst,
            Prod.smul_snd, smul_eq_mul]
          ring
        · simp only [act, TrivSqZeroExt.fst_smul, Prod.smul_snd, smul_eq_mul]
          ring⟩
    · intro _
      rw [Module.finrank_prod, Module.finrank_self]
    · intro μ
      let _ : Module (TrivSqZeroExt K (K × K)) (K × K) := instA μ
      have : IsScalarTower K (TrivSqZeroExt K (K × K)) (K × K) :=
        ⟨fun c z p => by
          change act μ (c • z) p = c • act μ z p
          ext
          · simp only [act, TrivSqZeroExt.fst_smul, TrivSqZeroExt.snd_smul, Prod.smul_fst,
              Prod.smul_snd, smul_eq_mul]
            ring
          · simp only [act, TrivSqZeroExt.fst_smul, Prod.smul_snd, smul_eq_mul]
            ring⟩
      refine ⟨⟨⟨((0 : K), (0 : K)), ((1 : K), (0 : K)), by simp⟩⟩, fun U V hUV => ?_⟩
      by_contra hne
      push Not at hne
      rcases hne with ⟨hU, hV⟩
      have hU_pos : 1 ≤ Module.finrank K (U.restrictScalars K) := by
        by_contra h
        have h0 : Module.finrank K (U.restrictScalars K) = 0 := by omega
        have hbot : U.restrictScalars K = ⊥ := Submodule.finrank_eq_zero.mp h0
        apply hU
        ext x
        change x ∈ U.restrictScalars K ↔ x = 0
        rw [hbot, Submodule.mem_bot]
      have hV_pos : 1 ≤ Module.finrank K (V.restrictScalars K) := by
        by_contra h
        have h0 : Module.finrank K (V.restrictScalars K) = 0 := by omega
        have hbot : V.restrictScalars K = ⊥ := Submodule.finrank_eq_zero.mp h0
        apply hV
        ext x
        change x ∈ V.restrictScalars K ↔ x = 0
        rw [hbot, Submodule.mem_bot]
      have hsum : Module.finrank K (U.restrictScalars K) + Module.finrank K (V.restrictScalars K) = 2 := by
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq (U.restrictScalars K) (V.restrictScalars K)
        have hsup : U.restrictScalars K ⊔ V.restrictScalars K = ⊤ := by
          ext x
          simp only [Submodule.mem_top, iff_true]
          have hx : x ∈ U ⊔ V := hUV.sup_eq_top ▸ Submodule.mem_top
          rcases Submodule.mem_sup.mp hx with ⟨u, hu, v, hv, rfl⟩
          exact Submodule.add_mem_sup hu hv
        have hinf : U.restrictScalars K ⊓ V.restrictScalars K = ⊥ := by
          ext x
          simp only [Submodule.mem_bot]
          have hbot : U ⊓ V = ⊥ := hUV.inf_eq_bot
          constructor
          · rintro ⟨hu, hv⟩
            have hx : x ∈ U ⊓ V := ⟨hu, hv⟩
            rwa [hbot, Submodule.mem_bot] at hx
          · rintro rfl
            exact ⟨U.zero_mem, V.zero_mem⟩
        rw [hsup, hinf, finrank_top, finrank_bot, add_zero,
          Module.finrank_prod, Module.finrank_self] at h1
        exact h1.symm
      have hU1 : Module.finrank K (U.restrictScalars K) = 1 := by omega
      have hV1 : Module.finrank K (V.restrictScalars K) = 1 := by omega
      let xA : TrivSqZeroExt K (K × K) := TrivSqZeroExt.inr (1, 0)
      have hxA2 : xA * xA = 0 := by
        apply TrivSqZeroExt.ext
        · rw [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inr, zero_mul, TrivSqZeroExt.fst_zero]
        · rw [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inr, zero_smul, op_smul_eq_smul, zero_smul,
            add_zero, TrivSqZeroExt.snd_zero]
      have hann_of_dim1 : ∀ (W : Submodule (TrivSqZeroExt K (K × K)) (K × K)),
          Module.finrank K (W.restrictScalars K) = 1 → ∀ w ∈ W, xA • w = 0 := by
        intro W hW1 w hw
        by_cases hw0 : w = 0
        · simp [hw0]
        · let w' : W.restrictScalars K := ⟨w, hw⟩
          have hw'0 : w' ≠ 0 := fun h => hw0 (congrArg Subtype.val h)
          have hspan : Submodule.span K ({w'} : Set (W.restrictScalars K)) = ⊤ := by
            apply Submodule.eq_top_of_finrank_eq
            rw [finrank_span_singleton hw'0, hW1]
          have hxw : (⟨xA • w, W.smul_mem xA hw⟩ : W.restrictScalars K) ∈
              Submodule.span K ({w'} : Set (W.restrictScalars K)) := by
            rw [hspan]; trivial
          rcases Submodule.mem_span_singleton.mp hxw with ⟨c, hc⟩
          have hc' : c • w = xA • w := congrArg Subtype.val hc
          have h0 : (c * c) • w = 0 := by
            calc (c * c) • w = c • (c • w) := mul_smul c c w
              _ = c • (xA • w) := by rw [hc']
              _ = xA • (c • w) := smul_comm c xA w
              _ = xA • (xA • w) := by rw [hc']
              _ = (xA * xA) • w := (mul_smul xA xA w).symm
              _ = 0 := by rw [hxA2, zero_smul]
          have hc0 : c = 0 := by
            rcases smul_eq_zero.mp h0 with h | h
            · exact mul_self_eq_zero.mp h
            · exact absurd h hw0
          rw [← hc', hc0, zero_smul]
      have hp_mem : ((0 : K), (1 : K)) ∈ U ⊔ V := hUV.sup_eq_top ▸ Submodule.mem_top
      rcases Submodule.mem_sup.mp hp_mem with ⟨u, hu, v, hv, huv⟩
      have hzero : xA • ((0 : K), (1 : K)) = 0 := by
        rw [← huv, smul_add, hann_of_dim1 U hU1 u hu, hann_of_dim1 V hV1 v hv, add_zero]
      have hne0 : xA • ((0 : K), (1 : K)) = ((1 : K), (0 : K)) := by
        change act μ xA (0, 1) = (1, 0)
        ext <;> simp [act, xA]
      rw [hne0] at hzero
      have h10 : (1 : K) = 0 := congrArg Prod.fst hzero
      exact one_ne_zero h10
    · intro μ ν hne ⟨e⟩
      let a : TrivSqZeroExt K (K × K) := TrivSqZeroExt.inr (-μ, 1)
      have ha_ann : ∀ p : K × K, act μ a p = 0 := by
        intro p
        ext <;> simp [act, a]
      let q : K × K := (0, 1)
      have hq : act ν a q = 0 := by
        have h1 := e.map_smul a (e.symm q)
        change e (act μ a (e.symm q)) = act ν a (e (e.symm q)) at h1
        rw [ha_ann (e.symm q), map_zero, e.apply_symm_apply] at h1
        exact h1.symm
      have h1 : -μ + ν = 0 := by
        have := congrArg Prod.fst hq
        simpa [act, a, q] using this
      exact hne (neg_add_eq_zero.mp h1)

end OMA.P_mo_205998

theorem OMA.solution : type_of% @OMA.S_mo_205998.main :=
  ⟨OMA.P_mo_205998.part1, OMA.P_mo_205998.part2, OMA.P_mo_205998.part3, OMA.P_mo_205998.part4⟩
