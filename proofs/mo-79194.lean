import OMAStatements.S_mo_79194

namespace OMA.S_mo_79194

private lemma triv_proj_psi {E B F : Type} {p : E → B} {U : Set B}
    {φ : { e : E // p e ∈ U } → U × F} {ψ : U × F → { e : E // p e ∈ U }}
    (hφψ : ∀ y, φ (ψ y) = y) (hproj : ∀ x, (φ x).1.1 = p x.1)
    (u : U) (f : F) : p (ψ (u, f)).1 = u.1 := by
  have h1 := hproj (ψ (u, f))
  have h2 := congrArg (fun y => y.1.1) (hφψ (u, f))
  exact h1.symm.trans h2

private theorem part1_fiber_product
    (M₁ M₂ N F₁ F₂ : Type)
    [TopologicalSpace M₁] [TopologicalSpace M₂] [TopologicalSpace N]
    [TopologicalSpace F₁] [TopologicalSpace F₂]
    (p₁ : M₁ → N) (p₂ : M₂ → N)
    (hp₁ : IsLocTrivBundle (F := F₁) p₁) (hp₂ : IsLocTrivBundle (F := F₂) p₂) :
    IsLocTrivBundle (F := F₁ × F₂) (pullbackProj (f := p₁) (g := p₂)) ∧
    (∀ (T : Type) [TopologicalSpace T] (g₁ : T → M₁) (g₂ : T → M₂),
      Continuous g₁ → Continuous g₂ → (∀ t, p₁ (g₁ t) = p₂ (g₂ t)) →
      ∃! (h : T → PullbackSpace p₁ p₂),
        Continuous h ∧ (∀ t, (h t).1.1 = g₁ t) ∧ (∀ t, (h t).1.2 = g₂ t)) := by
  constructor
  · refine ⟨hp₁.1.comp (continuous_fst.comp continuous_subtype_val), ?_⟩
    intro b
    rcases hp₁.2 b with ⟨U₁, hU₁, hb₁, φ₁, ψ₁, hcφ₁, hcψ₁, hψφ₁, hφψ₁, hproj₁⟩
    rcases hp₂.2 b with ⟨U₂, hU₂, hb₂, φ₂, ψ₂, hcφ₂, hcψ₂, hψφ₂, hφψ₂, hproj₂⟩
    refine ⟨U₁ ∩ U₂, hU₁.inter hU₂, ⟨hb₁, hb₂⟩, ?_⟩
    let φ : { q : PullbackSpace p₁ p₂ // pullbackProj q ∈ U₁ ∩ U₂ } →
        (U₁ ∩ U₂ : Set N) × (F₁ × F₂) := fun x =>
      (⟨pullbackProj x.1, x.2⟩,
        ((φ₁ ⟨x.1.1.1, x.2.1⟩).2, (φ₂ ⟨x.1.1.2, by rw [← x.1.2]; exact x.2.2⟩).2))
    let ψ : (U₁ ∩ U₂ : Set N) × (F₁ × F₂) →
        { q : PullbackSpace p₁ p₂ // pullbackProj q ∈ U₁ ∩ U₂ } := fun y =>
      ⟨⟨((ψ₁ (⟨y.1.1, y.1.2.1⟩, y.2.1)).1, (ψ₂ (⟨y.1.1, y.1.2.2⟩, y.2.2)).1),
        by
          rw [triv_proj_psi hφψ₁ hproj₁, triv_proj_psi hφψ₂ hproj₂]⟩,
        by
          show p₁ (ψ₁ (⟨y.1.1, y.1.2.1⟩, y.2.1)).1 ∈ U₁ ∩ U₂
          rw [triv_proj_psi hφψ₁ hproj₁]
          exact y.1.2⟩
    refine ⟨φ, ψ, ?_, ?_, ?_, ?_, ?_⟩
    · have hProjC : Continuous (fun x : { q : PullbackSpace p₁ p₂ // pullbackProj q ∈ U₁ ∩ U₂ } =>
          (⟨pullbackProj x.1, x.2⟩ : (U₁ ∩ U₂ : Set N))) :=
        Continuous.subtype_mk
          (hp₁.1.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))) _
      have h1C : Continuous (fun x : { q : PullbackSpace p₁ p₂ // pullbackProj q ∈ U₁ ∩ U₂ } =>
          (φ₁ ⟨x.1.1.1, x.2.1⟩).2) :=
        continuous_snd.comp (hcφ₁.comp (Continuous.subtype_mk
          (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)) _))
      have h2C : Continuous (fun x : { q : PullbackSpace p₁ p₂ // pullbackProj q ∈ U₁ ∩ U₂ } =>
          (φ₂ ⟨x.1.1.2, by rw [← x.1.2]; exact x.2.2⟩).2) :=
        continuous_snd.comp (hcφ₂.comp (Continuous.subtype_mk
          (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)) _))
      exact hProjC.prodMk (h1C.prodMk h2C)
    · have h1C : Continuous (fun y : (U₁ ∩ U₂ : Set N) × (F₁ × F₂) =>
          (ψ₁ (⟨y.1.1, y.1.2.1⟩, y.2.1)).1) :=
        continuous_subtype_val.comp (hcψ₁.comp
          ((Continuous.subtype_mk (continuous_subtype_val.comp continuous_fst) _).prodMk
            (continuous_fst.comp continuous_snd)))
      have h2C : Continuous (fun y : (U₁ ∩ U₂ : Set N) × (F₁ × F₂) =>
          (ψ₂ (⟨y.1.1, y.1.2.2⟩, y.2.2)).1) :=
        continuous_subtype_val.comp (hcψ₂.comp
          ((Continuous.subtype_mk (continuous_subtype_val.comp continuous_fst) _).prodMk
            (continuous_snd.comp continuous_snd)))
      exact Continuous.subtype_mk (Continuous.subtype_mk (h1C.prodMk h2C) _) _
    · intro x
      apply Subtype.ext; apply Subtype.ext; apply Prod.ext
      · have harg : (⟨pullbackProj x.1, x.2.1⟩, (φ₁ ⟨x.1.1.1, x.2.1⟩).2) = φ₁ ⟨x.1.1.1, x.2.1⟩ := by
          apply Prod.ext
          · apply Subtype.ext
            exact (hproj₁ ⟨x.1.1.1, x.2.1⟩).symm
          · rfl
        show (ψ₁ (⟨pullbackProj x.1, x.2.1⟩, (φ₁ ⟨x.1.1.1, x.2.1⟩).2)).1 = x.1.1.1
        rw [harg, hψφ₁]
      · have harg : (⟨pullbackProj x.1, x.2.2⟩, (φ₂ ⟨x.1.1.2, by rw [← x.1.2]; exact x.2.2⟩).2) =
            φ₂ ⟨x.1.1.2, by rw [← x.1.2]; exact x.2.2⟩ := by
          apply Prod.ext
          · apply Subtype.ext
            exact x.1.2.trans (hproj₂ ⟨x.1.1.2, by rw [← x.1.2]; exact x.2.2⟩).symm
          · rfl
        show (ψ₂ (⟨pullbackProj x.1, x.2.2⟩,
            (φ₂ ⟨x.1.1.2, by rw [← x.1.2]; exact x.2.2⟩).2)).1 = x.1.1.2
        rw [harg, hψφ₂]
    · intro y
      apply Prod.ext
      · apply Subtype.ext
        exact triv_proj_psi hφψ₁ hproj₁ ⟨y.1.1, y.1.2.1⟩ y.2.1
      · apply Prod.ext
        · exact congrArg Prod.snd (hφψ₁ (⟨y.1.1, y.1.2.1⟩, y.2.1))
        · exact congrArg (fun p : U₂ × F₂ => p.2) (hφψ₂ (⟨y.1.1, y.1.2.2⟩, y.2.2))
    · intro x
      rfl
  · intro T _ g₁ g₂ hg₁ hg₂ hcomm
    refine ⟨fun t => ⟨(g₁ t, g₂ t), hcomm t⟩, ?_, ?_⟩
    · exact ⟨Continuous.subtype_mk (hg₁.prodMk hg₂) _, fun _ => rfl, fun _ => rfl⟩
    · intro h' ⟨_, h1, h2⟩
      funext t
      apply Subtype.ext
      exact Prod.ext (h1 t) (h2 t)

private theorem part2_bundle_pullback_univ
    (E₁ B₁ E₂ B₂ N L : Type)
    [TopologicalSpace E₁] [TopologicalSpace B₁]
    [TopologicalSpace E₂] [TopologicalSpace B₂]
    [TopologicalSpace N] [TopologicalSpace L]
    (p₁ : E₁ → B₁) (p₂ : E₂ → B₂) (pN : N → L)
    (f₁ : E₁ → N) (fB₁ : B₁ → L) (f₂ : E₂ → N) (fB₂ : B₂ → L)
    (hf₁ : IsBundleHom p₁ pN f₁ fB₁) (hf₂ : IsBundleHom p₂ pN f₂ fB₂)
    (hp₁ : Continuous p₁) (hp₂ : Continuous p₂) :
    Continuous (bundlePullbackProj hf₁.2.2 hf₂.2.2) ∧
    ∀ (W C : Type) [TopologicalSpace W] [TopologicalSpace C]
      (q : W → C) (g₁ : W → E₁) (gB₁ : C → B₁) (g₂ : W → E₂) (gB₂ : C → B₂),
      IsBundleHom q p₁ g₁ gB₁ → IsBundleHom q p₂ g₂ gB₂ →
      (∀ w, f₁ (g₁ w) = f₂ (g₂ w)) → (∀ c, fB₁ (gB₁ c) = fB₂ (gB₂ c)) →
      ∃! (h : (W → PullbackSpace f₁ f₂) × (C → PullbackSpace fB₁ fB₂)),
        IsBundleHom q (bundlePullbackProj hf₁.2.2 hf₂.2.2) h.1 h.2 ∧
        (∀ w, (h.1 w).1.1 = g₁ w) ∧ (∀ w, (h.1 w).1.2 = g₂ w) ∧
        (∀ c, (h.2 c).1.1 = gB₁ c) ∧ (∀ c, (h.2 c).1.2 = gB₂ c) := by
  constructor
  · exact Continuous.subtype_mk
      ((hp₁.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (hp₂.comp (continuous_snd.comp continuous_subtype_val))) _
  · intro W C _ _ q g₁ gB₁ g₂ gB₂ hg₁ hg₂ hfEq hfBEq
    refine ⟨(fun w => ⟨(g₁ w, g₂ w), hfEq w⟩, fun c => ⟨(gB₁ c, gB₂ c), hfBEq c⟩), ?_, ?_⟩
    · refine ⟨⟨Continuous.subtype_mk (hg₁.1.prodMk hg₂.1) _,
        Continuous.subtype_mk (hg₁.2.1.prodMk hg₂.2.1) _, ?_⟩,
        fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
      intro w
      apply Subtype.ext
      exact Prod.ext (hg₁.2.2 w) (hg₂.2.2 w)
    · intro h' ⟨_, h1, h2, hB1, hB2⟩
      apply Prod.ext
      · funext w; apply Subtype.ext; exact Prod.ext (h1 w) (h2 w)
      · funext c; apply Subtype.ext; exact Prod.ext (hB1 c) (hB2 c)

private theorem part3_obstruction :
    (∀ (K : Type) [CommRing K] [TopologicalSpace K],
      (0 : K) ≠ 1 → (∀ x y : K, x * y = 0 → x = 0 ∨ y = 0) →
      Continuous (fun p : K × K => p.1 * p.2) → ¬ IsOpen ({(0 : K)} : Set K) →
      let f₁ : K × K → K × K := fun p => (p.1, p.1 * p.2)
      let f₂ : K × Unit → K × K := fun p => (p.1, 0)
      IsBundleHom Prod.fst Prod.fst f₁ id ∧ IsBundleHom Prod.fst Prod.fst f₂ id ∧
      ∀ (F : Type) [TopologicalSpace F],
        ¬ IsLocTrivBundle (F := F) (fun q : PullbackSpace f₁ f₂ => q.1.1.1)) ∧
    (∃ (K : Type) (_ : CommRing K) (_ : TopologicalSpace K),
      (0 : K) ≠ 1 ∧ (∀ x y : K, x * y = 0 → x = 0 ∨ y = 0) ∧
      Continuous (fun p : K × K => p.1 * p.2) ∧ ¬ IsOpen ({(0 : K)} : Set K)) := by
  constructor
  · intro K _ _ h01 hdom hmul hnotopen
    dsimp only
    refine ⟨⟨continuous_fst.prodMk hmul, continuous_id, fun _ => rfl⟩,
      ⟨continuous_fst.prodMk continuous_const, continuous_id, fun _ => rfl⟩, ?_⟩
    intro F _ htriv
    rcases htriv.2 0 with ⟨U, hUopen, h0U, φ, ψ, _, _, hψφ, hφψ, hproj⟩
    have hxEx : ∃ x ∈ U, x ≠ (0 : K) := by
      by_contra hno
      have hUeq : U = {(0 : K)} := by
        ext x
        constructor
        · intro hxU
          by_contra hx0
          exact hno ⟨x, hxU, hx0⟩
        · intro hx0
          cases hx0
          exact h0U
      rw [hUeq] at hUopen
      exact hnotopen hUopen
    rcases hxEx with ⟨x, hxU, hx0⟩
    let f₁ : K × K → K × K := fun p => (p.1, p.1 * p.2)
    let f₂ : K × Unit → K × K := fun p => (p.1, 0)
    let q₀ : { q : PullbackSpace f₁ f₂ // q.1.1.1 ∈ U } :=
      ⟨⟨((0, 0), (0, ())), by simp [f₁, f₂]⟩, h0U⟩
    let q₁ : { q : PullbackSpace f₁ f₂ // q.1.1.1 ∈ U } :=
      ⟨⟨((0, 1), (0, ())), by simp [f₁, f₂]⟩, h0U⟩
    have hq01 : q₀ ≠ q₁ := by
      intro heq
      have h := congrArg (fun q => q.1.1.1.2) heq
      exact h01 h
    have hv01 : (φ q₀).2 ≠ (φ q₁).2 := by
      intro hv
      have hφeq : φ q₀ = φ q₁ := by
        apply Prod.ext
        · apply Subtype.ext
          rw [hproj q₀, hproj q₁]
        · exact hv
      have hqeq : q₀ = q₁ := by
        rw [← hψφ q₀, ← hψφ q₁, hφeq]
      exact hq01 hqeq
    let r₀ := ψ (⟨x, hxU⟩, (φ q₀).2)
    let r₁ := ψ (⟨x, hxU⟩, (φ q₁).2)
    have hr_unique : ∀ r : { q : PullbackSpace f₁ f₂ // q.1.1.1 ∈ U },
        r.1.1.1.1 = x → r.1.1 = ((x, 0), (x, ())) := by
      intro r hrx
      have heq := r.1.2
      have h1 : r.1.1.1.1 = r.1.1.2.1 := congrArg Prod.fst heq
      have h2 : r.1.1.1.1 * r.1.1.1.2 = 0 := congrArg Prod.snd heq
      rw [hrx] at h1 h2
      have hv0 : r.1.1.1.2 = 0 := by
        rcases hdom x r.1.1.1.2 h2 with h | h
        · exact absurd h hx0
        · exact h
      apply Prod.ext
      · exact Prod.ext hrx hv0
      · exact Prod.ext h1.symm rfl
    have hr0x : r₀.1.1.1.1 = x := triv_proj_psi hφψ hproj ⟨x, hxU⟩ (φ q₀).2
    have hr1x : r₁.1.1.1.1 = x := triv_proj_psi hφψ hproj ⟨x, hxU⟩ (φ q₁).2
    have hr01 : r₀ = r₁ := by
      apply Subtype.ext; apply Subtype.ext
      rw [hr_unique r₀ hr0x, hr_unique r₁ hr1x]
    have hveq : (φ q₀).2 = (φ q₁).2 := by
      have h := congrArg (fun r => (φ r).2) hr01
      simpa only [r₀, r₁, hφψ] using h
    exact hv01 hveq
  · let _ : Zero Bool := ⟨false⟩
    let _ : Add Bool := ⟨xor⟩
    let _ : Neg Bool := ⟨id⟩
    let ringBool : CommRing Bool :=
      { add := xor
        zero := false
        neg := id
        sub := xor
        mul := and
        one := true
        add_assoc := by decide
        zero_add := by decide
        add_zero := by decide
        add_comm := by decide
        neg_add_cancel := by decide
        sub_eq_add_neg := by decide
        mul_assoc := by decide
        one_mul := by decide
        mul_one := by decide
        mul_comm := by decide
        left_distrib := by decide
        right_distrib := by decide
        zero_mul := by decide
        mul_zero := by decide
        nsmul := nsmulRec
        nsmul_zero := fun _ => rfl
        nsmul_succ := fun _ _ => rfl
        zsmul := zsmulRec
        zsmul_zero' := fun _ => rfl
        zsmul_succ' := fun _ _ => rfl
        zsmul_neg' := fun _ _ => rfl }
    let topBool : TopologicalSpace Bool :=
      { IsOpen := fun s => s = ∅ ∨ s = Set.univ
        isOpen_univ := Or.inr rfl
        isOpen_inter := fun s t hs ht => by
          rcases hs with rfl | rfl
          · exact Or.inl (Set.empty_inter t)
          · rcases ht with rfl | rfl
            · exact Or.inl (Set.inter_empty Set.univ)
            · exact Or.inr (Set.univ_inter Set.univ)
        isOpen_sUnion := fun S hS => by
          by_cases h : ∃ s ∈ S, s = Set.univ
          · rcases h with ⟨s, hs, rfl⟩
            exact Or.inr (Set.eq_univ_of_forall fun _ => ⟨Set.univ, hs, trivial⟩)
          · refine Or.inl (Set.eq_empty_of_forall_notMem fun _ hx => ?_)
            rcases hx with ⟨s, hs, hxs⟩
            rcases hS s hs with rfl | rfl
            · exact hxs
            · exact h ⟨Set.univ, hs, rfl⟩ }
    refine ⟨Bool, ringBool, topBool, by decide, by decide, ?_, ?_⟩
    · rw [continuous_def]
      intro s hs
      rcases hs with rfl | rfl
      · exact isOpen_empty
      · exact isOpen_univ
    · intro hopen
      rcases hopen with h | h
      · have h0 : @OfNat.ofNat Bool 0 Zero.toOfNat0 ∈ ({@OfNat.ofNat Bool 0 Zero.toOfNat0} : Set Bool) := rfl
        rw [h] at h0
        exact h0
      · have h1 : true ∈ (Set.univ : Set Bool) := trivial
        rw [← h] at h1
        exact absurd h1 (by decide)

private lemma inv_linear_zero {K E B V : Type} [CommRing K]
    [AddCommMonoid V] [Module K V]
    {p : E → B} {zeroE : B → E} {U : Set B}
    {φ : { e : E // p e ∈ U } → U × V} {ψ : U × V → { e : E // p e ∈ U }}
    (hφψ : ∀ y, φ (ψ y) = y) (hzero : ∀ u : U, (ψ (u, 0)).1 = zeroE u.1)
    (u : U) (hmem : p (zeroE u.1) ∈ U) :
    (φ ⟨zeroE u.1, hmem⟩).2 = 0 := by
  have heq : (⟨zeroE u.1, hmem⟩ : { e : E // p e ∈ U }) = ψ (u, 0) :=
    Subtype.ext (hzero u).symm
  rw [heq, hφψ]

private lemma inv_linear_add {K E B V : Type} [CommRing K]
    [AddCommMonoid V] [Module K V]
    {p : E → B} {addE : E → E → E} {U : Set B}
    {φ : { e : E // p e ∈ U } → U × V} {ψ : U × V → { e : E // p e ∈ U }}
    (hψφ : ∀ x, ψ (φ x) = x) (hφψ : ∀ y, φ (ψ y) = y) (hproj : ∀ x, (φ x).1.1 = p x.1)
    (hadd : ∀ (u : U) (a b : V), (ψ (u, a + b)).1 = addE (ψ (u, a)).1 (ψ (u, b)).1)
    (x y : { e : E // p e ∈ U }) (hpxy : p x.1 = p y.1)
    (hmem : p (addE x.1 y.1) ∈ U) :
    (φ ⟨addE x.1 y.1, hmem⟩).2 = (φ x).2 + (φ y).2 := by
  have hu : (φ y).1 = (φ x).1 := by
    apply Subtype.ext
    rw [hproj y, hproj x, hpxy]
  have hx : (ψ ((φ x).1, (φ x).2)).1 = x.1 := congrArg Subtype.val (hψφ x)
  have hy : (ψ ((φ x).1, (φ y).2)).1 = y.1 := by
    rw [← hu]
    exact congrArg Subtype.val (hψφ y)
  have heq : (⟨addE x.1 y.1, hmem⟩ : { e : E // p e ∈ U }) = ψ ((φ x).1, (φ x).2 + (φ y).2) := by
    apply Subtype.ext
    rw [hadd (φ x).1 (φ x).2 (φ y).2, hx, hy]
  rw [heq, hφψ]

private lemma inv_linear_smul {K E B V : Type} [CommRing K]
    [AddCommMonoid V] [Module K V]
    {p : E → B} {smulE : K → E → E} {U : Set B}
    {φ : { e : E // p e ∈ U } → U × V} {ψ : U × V → { e : E // p e ∈ U }}
    (hψφ : ∀ x, ψ (φ x) = x) (hφψ : ∀ y, φ (ψ y) = y)
    (hsmul : ∀ (u : U) (c : K) (a : V), (ψ (u, c • a)).1 = smulE c (ψ (u, a)).1)
    (c : K) (x : { e : E // p e ∈ U }) (hmem : p (smulE c x.1) ∈ U) :
    (φ ⟨smulE c x.1, hmem⟩).2 = c • (φ x).2 := by
  have hx : (ψ ((φ x).1, (φ x).2)).1 = x.1 := congrArg Subtype.val (hψφ x)
  have heq : (⟨smulE c x.1, hmem⟩ : { e : E // p e ∈ U }) = ψ ((φ x).1, c • (φ x).2) := by
    apply Subtype.ext
    rw [hsmul (φ x).1 c (φ x).2, hx]
  rw [heq, hφψ]

private theorem part4_split_submersion_pullback
    (K : Type) [CommRing K]
    (E₁ B₁ E₂ B₂ N L V_N W₁ V₂ : Type)
    [TopologicalSpace E₁] [TopologicalSpace B₁]
    [TopologicalSpace E₂] [TopologicalSpace B₂]
    [TopologicalSpace N] [TopologicalSpace L]
    [TopologicalSpace V_N] [TopologicalSpace W₁] [TopologicalSpace V₂]
    [AddCommMonoid V_N] [Module K V_N]
    [AddCommMonoid W₁] [Module K W₁]
    [AddCommMonoid V₂] [Module K V₂]
    (p₁ : E₁ → B₁) (zero₁ : B₁ → E₁) (add₁ : E₁ → E₁ → E₁) (smul₁ : K → E₁ → E₁)
    (p₂ : E₂ → B₂) (zero₂ : B₂ → E₂) (add₂ : E₂ → E₂ → E₂) (smul₂ : K → E₂ → E₂)
    (pN : N → L) (zeroN : L → N) (addN : N → N → N) (smulN : K → N → N)
    (f₁ : E₁ → N) (fB₁ : B₁ → L) (f₂ : E₂ → N) (fB₂ : B₂ → L)
    (hf₁ : IsLocallySplitSubmersion K (V_N := V_N) (W₁ := W₁)
      p₁ zero₁ add₁ smul₁ pN zeroN addN smulN f₁ fB₁)
    (hp₂ : IsLocTrivVecBundle K (V := V₂) p₂ zero₂ add₂ smul₂)
    (hf₂ : IsVecBundleHom K p₂ zero₂ add₂ smul₂ pN zeroN addN smulN f₂ fB₂) :
    ∃ (addP : PullbackSpace f₁ f₂ → PullbackSpace f₁ f₂ → PullbackSpace f₁ f₂),
      (∀ q₁ q₂ (hp₁ : p₁ q₁.1.1 = p₁ q₂.1.1) (hp₂ : p₂ q₁.1.2 = p₂ q₂.1.2),
        addP q₁ q₂ = pullbackAdd add₁ add₂ addN hf₁.1.2.2.1 hf₂.2.2.1 q₁ q₂ hp₁ hp₂) ∧
      IsLocTrivVecBundle K (V := W₁ × V₂)
        (bundlePullbackProj hf₁.1.1.2.2 hf₂.1.2.2)
        (pullbackZero zero₁ zero₂ zeroN hf₁.1.2.1 hf₂.2.1)
        addP
        (pullbackSmul smul₁ smul₂ smulN hf₁.1.2.2.2 hf₂.2.2.2) := by
  classical
  let addP : PullbackSpace f₁ f₂ → PullbackSpace f₁ f₂ → PullbackSpace f₁ f₂ := fun q₁ q₂ =>
    if h : p₁ q₁.1.1 = p₁ q₂.1.1 ∧ p₂ q₁.1.2 = p₂ q₂.1.2 then
      pullbackAdd add₁ add₂ addN hf₁.1.2.2.1 hf₂.2.2.1 q₁ q₂ h.1 h.2
    else q₁
  refine ⟨addP, ?_, ?_⟩
  · intro q₁ q₂ hp₁Eq hp₂Eq
    simp only [addP, hp₁Eq, hp₂Eq, and_self, dite_true]
  · have hp₁ := hf₁.2.1
    refine ⟨Continuous.subtype_mk
        ((hp₁.1.comp (continuous_fst.comp continuous_subtype_val)).prodMk
          (hp₂.1.comp (continuous_snd.comp continuous_subtype_val))) _,
      ?_, ?_, ?_, ?_⟩
    · intro b
      apply Subtype.ext
      exact Prod.ext (hp₁.2.1 b.1.1) (hp₂.2.1 b.1.2)
    · intro q₁ q₂ hproj
      have hp₁Eq : p₁ q₁.1.1 = p₁ q₂.1.1 := congrArg (fun p => p.1.1) hproj
      have hp₂Eq : p₂ q₁.1.2 = p₂ q₂.1.2 := congrArg (fun p => p.1.2) hproj
      simp only [addP, hp₁Eq, hp₂Eq, and_self, dite_true]
      apply Subtype.ext
      exact Prod.ext (hp₁.2.2.1 q₁.1.1 q₂.1.1 hp₁Eq) (hp₂.2.2.1 q₁.1.2 q₂.1.2 hp₂Eq)
    · intro c q
      apply Subtype.ext
      exact Prod.ext (hp₁.2.2.2.1 c q.1.1) (hp₂.2.2.2.1 c q.1.2)
    · intro b
      rcases hf₁.2.2.2 b.1.1 with
        ⟨U₁, U_L, hU₁, hb₁, hU_L, _, hMap, φ₁, ψ₁, φN, ψN,
         hcφ₁, hcψ₁, hψφ₁, hφψ₁, hproj₁, hz₁, ha₁, hs₁,
         hcφN, hcψN, hψφN, hφψN, hprojN, hzN, haN, hsN, hsplit⟩
      rcases hp₂.2.2.2.2 b.1.2 with
        ⟨U₂, hU₂, hb₂, φ₂, ψ₂, hcφ₂, hcψ₂, hψφ₂, hφψ₂, hproj₂, hz₂, ha₂, hs₂⟩
      let U : Set (PullbackSpace fB₁ fB₂) := { y | y.1.1 ∈ U₁ ∧ y.1.2 ∈ U₂ }
      have hUopen : IsOpen U :=
        (hU₁.preimage (continuous_fst.comp continuous_subtype_val)).inter
          (hU₂.preimage (continuous_snd.comp continuous_subtype_val))
      have hbU : b ∈ U := ⟨hb₁, hb₂⟩
      refine ⟨U, hUopen, hbU, ?_⟩
      let p₁₂ := bundlePullbackProj hf₁.1.1.2.2 hf₂.1.2.2
      let φ : { q : PullbackSpace f₁ f₂ // p₁₂ q ∈ U } → U × (W₁ × V₂) := fun x =>
        (⟨p₁₂ x.1, x.2⟩, ((φ₁ ⟨x.1.1.1, x.2.1⟩).2.2, (φ₂ ⟨x.1.1.2, x.2.2⟩).2))
      have hf₂Mem : ∀ (u : U) (v₂ : V₂), pN (f₂ (ψ₂ (⟨u.1.1.2, u.2.2⟩, v₂)).1) ∈ U_L := by
        intro u v₂
        rw [hf₂.1.2.2, triv_proj_psi hφψ₂ hproj₂, ← u.1.2]
        exact hMap u.1.1.1 u.2.1
      let vNof : U × V₂ → V_N := fun uv =>
        (φN ⟨f₂ (ψ₂ (⟨uv.1.1.1.2, uv.1.2.2⟩, uv.2)).1, hf₂Mem uv.1 uv.2⟩).2
      let ψ : U × (W₁ × V₂) → { q : PullbackSpace f₁ f₂ // p₁₂ q ∈ U } := fun y =>
        ⟨⟨((ψ₁ (⟨y.1.1.1.1, y.1.2.1⟩, (vNof (y.1, y.2.2), y.2.1))).1,
           (ψ₂ (⟨y.1.1.1.2, y.1.2.2⟩, y.2.2)).1),
          by
            rw [hsplit ⟨y.1.1.1.1, y.1.2.1⟩ (vNof (y.1, y.2.2), y.2.1)]
            have harg : (⟨fB₁ y.1.1.1.1, hMap y.1.1.1.1 y.1.2.1⟩, vNof (y.1, y.2.2)) =
                φN ⟨f₂ (ψ₂ (⟨y.1.1.1.2, y.1.2.2⟩, y.2.2)).1, hf₂Mem y.1 y.2.2⟩ := by
              apply Prod.ext
              · apply Subtype.ext
                rw [hprojN, hf₂.1.2.2, triv_proj_psi hφψ₂ hproj₂, ← y.1.1.2]
              · rfl
            rw [harg, hψφN]⟩,
          by
            refine ⟨?_, ?_⟩
            · show p₁ (ψ₁ (⟨y.1.1.1.1, y.1.2.1⟩, (vNof (y.1, y.2.2), y.2.1))).1 ∈ U₁
              rw [triv_proj_psi hφψ₁ hproj₁]
              exact y.1.2.1
            · show p₂ (ψ₂ (⟨y.1.1.1.2, y.1.2.2⟩, y.2.2)).1 ∈ U₂
              rw [triv_proj_psi hφψ₂ hproj₂]
              exact y.1.2.2⟩
      refine ⟨φ, ψ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have hC0 : Continuous (fun x : { q : PullbackSpace f₁ f₂ // p₁₂ q ∈ U } =>
            (⟨p₁₂ x.1, x.2⟩ : U)) :=
          Continuous.subtype_mk (Continuous.subtype_mk
            ((hp₁.1.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))).prodMk
              (hp₂.1.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)))) _) _
        have hC1 : Continuous (fun x : { q : PullbackSpace f₁ f₂ // p₁₂ q ∈ U } =>
            (φ₁ ⟨x.1.1.1, x.2.1⟩).2.2) :=
          continuous_snd.comp (continuous_snd.comp (hcφ₁.comp (Continuous.subtype_mk
            (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)) _)))
        have hC2 : Continuous (fun x : { q : PullbackSpace f₁ f₂ // p₁₂ q ∈ U } =>
            (φ₂ ⟨x.1.1.2, x.2.2⟩).2) :=
          continuous_snd.comp (hcφ₂.comp (Continuous.subtype_mk
            (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)) _))
        exact hC0.prodMk (hC1.prodMk hC2)
      · have hψ₂C : Continuous (fun y : U × (W₁ × V₂) =>
            (ψ₂ (⟨y.1.1.1.2, y.1.2.2⟩, y.2.2)).1) :=
          continuous_subtype_val.comp (hcψ₂.comp
            ((Continuous.subtype_mk
              (continuous_snd.comp (continuous_subtype_val.comp
                (continuous_subtype_val.comp continuous_fst))) _).prodMk
              (continuous_snd.comp continuous_snd)))
        have hvNC : Continuous (fun y : U × (W₁ × V₂) => vNof (y.1, y.2.2)) :=
          continuous_snd.comp (hcφN.comp (Continuous.subtype_mk (hf₂.1.1.comp hψ₂C) _))
        have hψ₁C : Continuous (fun y : U × (W₁ × V₂) =>
            (ψ₁ (⟨y.1.1.1.1, y.1.2.1⟩, (vNof (y.1, y.2.2), y.2.1))).1) :=
          continuous_subtype_val.comp (hcψ₁.comp
            ((Continuous.subtype_mk
              (continuous_fst.comp (continuous_subtype_val.comp
                (continuous_subtype_val.comp continuous_fst))) _).prodMk
              (hvNC.prodMk (continuous_fst.comp continuous_snd))))
        exact Continuous.subtype_mk (Continuous.subtype_mk (hψ₁C.prodMk hψ₂C) _) _
      · intro x
        have he₂ : (ψ₂ (⟨p₂ x.1.1.2, x.2.2⟩, (φ₂ ⟨x.1.1.2, x.2.2⟩).2)).1 = x.1.1.2 := by
          have harg : (⟨p₂ x.1.1.2, x.2.2⟩, (φ₂ ⟨x.1.1.2, x.2.2⟩).2) = φ₂ ⟨x.1.1.2, x.2.2⟩ := by
            apply Prod.ext
            · apply Subtype.ext; exact (hproj₂ ⟨x.1.1.2, x.2.2⟩).symm
            · rfl
          rw [harg, hψφ₂]
        apply Subtype.ext; apply Subtype.ext; apply Prod.ext
        · have hvNeq : vNof (⟨p₁₂ x.1, x.2⟩, (φ₂ ⟨x.1.1.2, x.2.2⟩).2) =
              (φ₁ ⟨x.1.1.1, x.2.1⟩).2.1 := by
            have h1eq : x.1.1.1 = (ψ₁ (⟨p₁ x.1.1.1, x.2.1⟩, (φ₁ ⟨x.1.1.1, x.2.1⟩).2)).1 := by
              have harg : (⟨p₁ x.1.1.1, x.2.1⟩, (φ₁ ⟨x.1.1.1, x.2.1⟩).2) = φ₁ ⟨x.1.1.1, x.2.1⟩ := by
                apply Prod.ext
                · apply Subtype.ext; exact (hproj₁ ⟨x.1.1.1, x.2.1⟩).symm
                · rfl
              rw [harg, hψφ₁]
            have hsub : (⟨f₂ (ψ₂ (⟨p₂ x.1.1.2, x.2.2⟩, (φ₂ ⟨x.1.1.2, x.2.2⟩).2)).1,
                hf₂Mem ⟨p₁₂ x.1, x.2⟩ (φ₂ ⟨x.1.1.2, x.2.2⟩).2⟩ : { n : N // pN n ∈ U_L }) =
                ψN (⟨fB₁ (p₁ x.1.1.1), hMap (p₁ x.1.1.1) x.2.1⟩, (φ₁ ⟨x.1.1.1, x.2.1⟩).2.1) :=
              Subtype.ext ((congrArg f₂ he₂).trans (x.1.2.symm.trans
                ((congrArg f₁ h1eq).trans (hsplit ⟨p₁ x.1.1.1, x.2.1⟩ (φ₁ ⟨x.1.1.1, x.2.1⟩).2))))
            exact (congrArg (fun z => (φN z).2) hsub).trans (congrArg (fun p : U_L × V_N => p.2) (hφψN _))
          have harg : (⟨p₁ x.1.1.1, x.2.1⟩,
              (vNof (⟨p₁₂ x.1, x.2⟩, (φ₂ ⟨x.1.1.2, x.2.2⟩).2), (φ₁ ⟨x.1.1.1, x.2.1⟩).2.2)) =
              φ₁ ⟨x.1.1.1, x.2.1⟩ := by
            apply Prod.ext
            · apply Subtype.ext; exact (hproj₁ ⟨x.1.1.1, x.2.1⟩).symm
            · exact Prod.ext hvNeq rfl
          exact (congrArg (fun z => (ψ₁ z).1) harg).trans (congrArg Subtype.val (hψφ₁ ⟨x.1.1.1, x.2.1⟩))
        · exact he₂
      · intro y
        apply Prod.ext
        · apply Subtype.ext; apply Subtype.ext
          exact Prod.ext
            (triv_proj_psi hφψ₁ hproj₁ ⟨y.1.1.1.1, y.1.2.1⟩ (vNof (y.1, y.2.2), y.2.1))
            (triv_proj_psi hφψ₂ hproj₂ ⟨y.1.1.1.2, y.1.2.2⟩ y.2.2)
        · apply Prod.ext
          · exact congrArg (fun p => p.2.2)
              (hφψ₁ (⟨y.1.1.1.1, y.1.2.1⟩, (vNof (y.1, y.2.2), y.2.1)))
          · exact congrArg (fun p : U₂ × V₂ => p.2) (hφψ₂ (⟨y.1.1.1.2, y.1.2.2⟩, y.2.2))
      · intro x; rfl
      · intro u
        have hvN0 : vNof (u, 0) = 0 := by
          have hsub : (⟨f₂ (ψ₂ (⟨u.1.1.2, u.2.2⟩, 0)).1, hf₂Mem u 0⟩ : { n : N // pN n ∈ U_L }) =
              ⟨zeroN (fB₁ u.1.1.1), by rw [hf₁.2.2.1.2.1]; exact hMap u.1.1.1 u.2.1⟩ := by
            exact Subtype.ext ((congrArg f₂ (hz₂ ⟨u.1.1.2, u.2.2⟩)).trans ((hf₂.2.1 u.1.1.2).trans (congrArg zeroN u.1.2.symm)))
          show (φN _).2 = 0
          rw [hsub]
          exact inv_linear_zero (K := K) hφψN hzN ⟨fB₁ u.1.1.1, hMap u.1.1.1 u.2.1⟩ _
        apply Subtype.ext
        apply Prod.ext
        · show (ψ₁ (⟨u.1.1.1, u.2.1⟩, (vNof (u, 0), 0))).1 = zero₁ u.1.1.1
          rw [hvN0]
          exact hz₁ ⟨u.1.1.1, u.2.1⟩
        · exact hz₂ ⟨u.1.1.2, u.2.2⟩
      · intro u a b
        have hvNadd : vNof (u, a.2 + b.2) = vNof (u, a.2) + vNof (u, b.2) := by
          have hp2eq : p₂ (ψ₂ (⟨u.1.1.2, u.2.2⟩, a.2)).1 = p₂ (ψ₂ (⟨u.1.1.2, u.2.2⟩, b.2)).1 := by
            rw [triv_proj_psi hφψ₂ hproj₂, triv_proj_psi hφψ₂ hproj₂]
          have hsub : (⟨f₂ (ψ₂ (⟨u.1.1.2, u.2.2⟩, a.2 + b.2)).1, hf₂Mem u (a.2 + b.2)⟩ :
              { n : N // pN n ∈ U_L }) =
              ⟨addN (f₂ (ψ₂ (⟨u.1.1.2, u.2.2⟩, a.2)).1) (f₂ (ψ₂ (⟨u.1.1.2, u.2.2⟩, b.2)).1),
                by rw [← hf₂.2.2.1 _ _ hp2eq, ← ha₂]; exact hf₂Mem u (a.2 + b.2)⟩ := by
            exact Subtype.ext ((congrArg f₂ (ha₂ ⟨u.1.1.2, u.2.2⟩ a.2 b.2)).trans (hf₂.2.2.1 _ _ hp2eq))
          show (φN _).2 = vNof (u, a.2) + vNof (u, b.2)
          rw [hsub]
          exact inv_linear_add (K := K) hψφN hφψN hprojN haN
            ⟨f₂ (ψ₂ (⟨u.1.1.2, u.2.2⟩, a.2)).1, hf₂Mem u a.2⟩
            ⟨f₂ (ψ₂ (⟨u.1.1.2, u.2.2⟩, b.2)).1, hf₂Mem u b.2⟩
            (by rw [hf₂.1.2.2, hf₂.1.2.2, hp2eq]) _
        have hp1Eq : p₁ (ψ (u, a)).1.1.1 = p₁ (ψ (u, b)).1.1.1 := by
          show p₁ (ψ₁ _).1 = p₁ (ψ₁ _).1
          rw [triv_proj_psi hφψ₁ hproj₁, triv_proj_psi hφψ₁ hproj₁]
        have hp2Eq : p₂ (ψ (u, a)).1.1.2 = p₂ (ψ (u, b)).1.1.2 := by
          show p₂ (ψ₂ _).1 = p₂ (ψ₂ _).1
          rw [triv_proj_psi hφψ₂ hproj₂, triv_proj_psi hφψ₂ hproj₂]
        simp only [addP, hp1Eq, hp2Eq, and_self, dite_true]
        apply Subtype.ext
        apply Prod.ext
        · show (ψ₁ (⟨u.1.1.1, u.2.1⟩, (vNof (u, a.2 + b.2), a.1 + b.1))).1 =
            add₁ (ψ₁ (⟨u.1.1.1, u.2.1⟩, (vNof (u, a.2), a.1))).1
                 (ψ₁ (⟨u.1.1.1, u.2.1⟩, (vNof (u, b.2), b.1))).1
          rw [hvNadd]
          exact ha₁ ⟨u.1.1.1, u.2.1⟩ (vNof (u, a.2), a.1) (vNof (u, b.2), b.1)
        · exact ha₂ ⟨u.1.1.2, u.2.2⟩ a.2 b.2
      · intro u c a
        have hvNsmul : vNof (u, c • a.2) = c • vNof (u, a.2) := by
          have hsub : (⟨f₂ (ψ₂ (⟨u.1.1.2, u.2.2⟩, c • a.2)).1, hf₂Mem u (c • a.2)⟩ :
              { n : N // pN n ∈ U_L }) =
              ⟨smulN c (f₂ (ψ₂ (⟨u.1.1.2, u.2.2⟩, a.2)).1),
                by rw [← hf₂.2.2.2, ← hs₂]; exact hf₂Mem u (c • a.2)⟩ := by
            exact Subtype.ext ((congrArg f₂ (hs₂ ⟨u.1.1.2, u.2.2⟩ c a.2)).trans (hf₂.2.2.2 c _))
          show (φN _).2 = c • vNof (u, a.2)
          rw [hsub]
          exact inv_linear_smul hψφN hφψN hsN c
            ⟨f₂ (ψ₂ (⟨u.1.1.2, u.2.2⟩, a.2)).1, hf₂Mem u a.2⟩ _
        apply Subtype.ext
        apply Prod.ext
        · show (ψ₁ (⟨u.1.1.1, u.2.1⟩, (vNof (u, c • a.2), c • a.1))).1 =
            smul₁ c (ψ₁ (⟨u.1.1.1, u.2.1⟩, (vNof (u, a.2), a.1))).1
          rw [hvNsmul]
          exact hs₁ ⟨u.1.1.1, u.2.1⟩ c (vNof (u, a.2), a.1)
        · exact hs₂ ⟨u.1.1.2, u.2.2⟩ c a.2

private theorem part5_vector_bundle_tower
    (K : Type) [CommRing K]
    (M₁ M₂ N L V₁ V₂ : Type)
    [TopologicalSpace M₁] [TopologicalSpace M₂] [TopologicalSpace N]
    [TopologicalSpace V₁] [TopologicalSpace V₂]
    [AddCommMonoid V₁] [Module K V₁]
    [AddCommMonoid V₂] [Module K V₂]
    (p₁ : M₁ → N) (zero₁ : N → M₁) (add₁ : M₁ → M₁ → M₁) (smul₁ : K → M₁ → M₁)
    (p₂ : M₂ → N) (zero₂ : N → M₂) (add₂ : M₂ → M₂ → M₂) (smul₂ : K → M₂ → M₂)
    (pN : N → L)
    (hp₁ : IsLocTrivVecBundle K (V := V₁) p₁ zero₁ add₁ smul₁)
    (hp₂ : IsLocTrivVecBundle K (V := V₂) p₂ zero₂ add₂ smul₂) :
    (∃ (addW : PullbackSpace p₁ p₂ → PullbackSpace p₁ p₂ → PullbackSpace p₁ p₂),
      (∀ q₁ q₂, pullbackProj q₁ = pullbackProj q₂ →
        (addW q₁ q₂).1 = (add₁ q₁.1.1 q₂.1.1, add₂ q₁.1.2 q₂.1.2)) ∧
      IsLocTrivVecBundle K (V := V₁ × V₂) (pullbackProj (f := p₁) (g := p₂))
        (whitneyZero zero₁ zero₂ hp₁.2.1 hp₂.2.1)
        addW
        (whitneySmul smul₁ smul₂ hp₁.2.2.2.1 hp₂.2.2.2.1)) ∧
    ∀ (ℓ : L) (n₁ n₂ : N), pN n₁ = ℓ → pN n₂ = ℓ → n₁ ≠ n₂ →
      ¬ ∃ (z : { q : PullbackSpace p₁ p₂ // pN (pullbackProj q) = ℓ }),
        ∀ (x : { q : PullbackSpace p₁ p₂ // pN (pullbackProj q) = ℓ }),
          whitneySmul smul₁ smul₂ hp₁.2.2.2.1 hp₂.2.2.2.1 (0 : K) x.1 = z.1 := by
  classical
  constructor
  · let addW : PullbackSpace p₁ p₂ → PullbackSpace p₁ p₂ → PullbackSpace p₁ p₂ := fun q₁ q₂ =>
      if h : pullbackProj q₁ = pullbackProj q₂ then
        ⟨(add₁ q₁.1.1 q₂.1.1, add₂ q₁.1.2 q₂.1.2), by
          have hp2eq : p₂ q₁.1.2 = p₂ q₂.1.2 := q₁.2.symm.trans (h.trans q₂.2)
          rw [hp₁.2.2.1 _ _ h, hp₂.2.2.1 _ _ hp2eq, q₁.2]⟩
      else q₁
    refine ⟨addW, ?_, ?_⟩
    · intro q₁ q₂ h
      simp only [addW, h, dite_true]
    · refine ⟨hp₁.1.comp (continuous_fst.comp continuous_subtype_val), ?_, ?_, ?_, ?_⟩
      · intro n; exact hp₁.2.1 n
      · intro q₁ q₂ h
        show pullbackProj (addW q₁ q₂) = pullbackProj q₁
        simp only [addW]; rw [dif_pos h]
        exact hp₁.2.2.1 q₁.1.1 q₂.1.1 h
      · intro c q; exact hp₁.2.2.2.1 c q.1.1
      · intro b
        rcases hp₁.2.2.2.2 b with
          ⟨U₁, hU₁, hb₁, φ₁, ψ₁, hcφ₁, hcψ₁, hψφ₁, hφψ₁, hproj₁, hz₁, ha₁, hs₁⟩
        rcases hp₂.2.2.2.2 b with
          ⟨U₂, hU₂, hb₂, φ₂, ψ₂, hcφ₂, hcψ₂, hψφ₂, hφψ₂, hproj₂, hz₂, ha₂, hs₂⟩
        refine ⟨U₁ ∩ U₂, hU₁.inter hU₂, ⟨hb₁, hb₂⟩, ?_⟩
        let φ : { q : PullbackSpace p₁ p₂ // pullbackProj q ∈ U₁ ∩ U₂ } →
            (U₁ ∩ U₂ : Set N) × (V₁ × V₂) := fun x =>
          (⟨pullbackProj x.1, x.2⟩,
            ((φ₁ ⟨x.1.1.1, x.2.1⟩).2, (φ₂ ⟨x.1.1.2, by rw [← x.1.2]; exact x.2.2⟩).2))
        let ψ : (U₁ ∩ U₂ : Set N) × (V₁ × V₂) →
            { q : PullbackSpace p₁ p₂ // pullbackProj q ∈ U₁ ∩ U₂ } := fun y =>
          ⟨⟨((ψ₁ (⟨y.1.1, y.1.2.1⟩, y.2.1)).1, (ψ₂ (⟨y.1.1, y.1.2.2⟩, y.2.2)).1),
            by rw [triv_proj_psi hφψ₁ hproj₁, triv_proj_psi hφψ₂ hproj₂]⟩,
            by
              show p₁ (ψ₁ (⟨y.1.1, y.1.2.1⟩, y.2.1)).1 ∈ U₁ ∩ U₂
              rw [triv_proj_psi hφψ₁ hproj₁]
              exact y.1.2⟩
        refine ⟨φ, ψ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · have hProjC : Continuous (fun x : { q : PullbackSpace p₁ p₂ // pullbackProj q ∈ U₁ ∩ U₂ } =>
              (⟨pullbackProj x.1, x.2⟩ : (U₁ ∩ U₂ : Set N))) :=
            Continuous.subtype_mk
              (hp₁.1.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))) _
          have h1C : Continuous (fun x : { q : PullbackSpace p₁ p₂ // pullbackProj q ∈ U₁ ∩ U₂ } =>
              (φ₁ ⟨x.1.1.1, x.2.1⟩).2) :=
            continuous_snd.comp (hcφ₁.comp (Continuous.subtype_mk
              (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)) _))
          have h2C : Continuous (fun x : { q : PullbackSpace p₁ p₂ // pullbackProj q ∈ U₁ ∩ U₂ } =>
              (φ₂ ⟨x.1.1.2, by rw [← x.1.2]; exact x.2.2⟩).2) :=
            continuous_snd.comp (hcφ₂.comp (Continuous.subtype_mk
              (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)) _))
          exact hProjC.prodMk (h1C.prodMk h2C)
        · have h1C : Continuous (fun y : (U₁ ∩ U₂ : Set N) × (V₁ × V₂) =>
              (ψ₁ (⟨y.1.1, y.1.2.1⟩, y.2.1)).1) :=
            continuous_subtype_val.comp (hcψ₁.comp
              ((Continuous.subtype_mk (continuous_subtype_val.comp continuous_fst) _).prodMk
                (continuous_fst.comp continuous_snd)))
          have h2C : Continuous (fun y : (U₁ ∩ U₂ : Set N) × (V₁ × V₂) =>
              (ψ₂ (⟨y.1.1, y.1.2.2⟩, y.2.2)).1) :=
            continuous_subtype_val.comp (hcψ₂.comp
              ((Continuous.subtype_mk (continuous_subtype_val.comp continuous_fst) _).prodMk
                (continuous_snd.comp continuous_snd)))
          exact Continuous.subtype_mk (Continuous.subtype_mk (h1C.prodMk h2C) _) _
        · intro x
          apply Subtype.ext; apply Subtype.ext; apply Prod.ext
          · have harg : (⟨pullbackProj x.1, x.2.1⟩, (φ₁ ⟨x.1.1.1, x.2.1⟩).2) =
                φ₁ ⟨x.1.1.1, x.2.1⟩ := by
              apply Prod.ext
              · apply Subtype.ext; exact (hproj₁ ⟨x.1.1.1, x.2.1⟩).symm
              · rfl
            show (ψ₁ _).1 = x.1.1.1
            rw [harg, hψφ₁]
          · have harg : (⟨pullbackProj x.1, x.2.2⟩,
                (φ₂ ⟨x.1.1.2, by rw [← x.1.2]; exact x.2.2⟩).2) =
                φ₂ ⟨x.1.1.2, by rw [← x.1.2]; exact x.2.2⟩ := by
              apply Prod.ext
              · apply Subtype.ext
                exact x.1.2.trans (hproj₂ ⟨x.1.1.2, by rw [← x.1.2]; exact x.2.2⟩).symm
              · rfl
            show (ψ₂ _).1 = x.1.1.2
            rw [harg, hψφ₂]
        · intro y
          refine Prod.ext (Subtype.ext (triv_proj_psi hφψ₁ hproj₁ ⟨y.1.1, y.1.2.1⟩ y.2.1))
            (Prod.ext ?_ ?_)
          · exact congrArg Prod.snd (hφψ₁ (⟨y.1.1, y.1.2.1⟩, y.2.1))
          · exact congrArg (fun p : U₂ × V₂ => p.2) (hφψ₂ (⟨y.1.1, y.1.2.2⟩, y.2.2))
        · intro x; rfl
        · intro u
          apply Subtype.ext
          exact Prod.ext (hz₁ ⟨u.1, u.2.1⟩) (hz₂ ⟨u.1, u.2.2⟩)
        · intro u v₁ v₂
          have hpEq : pullbackProj (ψ (u, v₁)).1 = pullbackProj (ψ (u, v₂)).1 := by
            show p₁ (ψ₁ (⟨u.1, u.2.1⟩, v₁.1)).1 = p₁ (ψ₁ (⟨u.1, u.2.1⟩, v₂.1)).1
            rw [triv_proj_psi hφψ₁ hproj₁, triv_proj_psi hφψ₁ hproj₁]
          simp only [addW, hpEq, dite_true]
          apply Subtype.ext
          exact Prod.ext (ha₁ ⟨u.1, u.2.1⟩ v₁.1 v₂.1) (ha₂ ⟨u.1, u.2.2⟩ v₁.2 v₂.2)
        · intro u c v
          apply Subtype.ext
          exact Prod.ext (hs₁ ⟨u.1, u.2.1⟩ c v.1) (hs₂ ⟨u.1, u.2.2⟩ c v.2)
  · intro ℓ n₁ n₂ hn₁ hn₂ hne ⟨z, hz⟩
    let x₁ : { q : PullbackSpace p₁ p₂ // pN (pullbackProj q) = ℓ } :=
      ⟨whitneyZero zero₁ zero₂ hp₁.2.1 hp₂.2.1 n₁, by
        show pN (p₁ (zero₁ n₁)) = ℓ
        rw [hp₁.2.1, hn₁]⟩
    let x₂ : { q : PullbackSpace p₁ p₂ // pN (pullbackProj q) = ℓ } :=
      ⟨whitneyZero zero₁ zero₂ hp₁.2.1 hp₂.2.1 n₂, by
        show pN (p₁ (zero₁ n₂)) = ℓ
        rw [hp₁.2.1, hn₂]⟩
    have h1 : pullbackProj z.1 = n₁ := by
      have h := congrArg pullbackProj (hz x₁)
      have h' : p₁ (smul₁ 0 (zero₁ n₁)) = pullbackProj z.1 := h
      rw [hp₁.2.2.2.1, hp₁.2.1] at h'
      exact h'.symm
    have h2 : pullbackProj z.1 = n₂ := by
      have h := congrArg pullbackProj (hz x₂)
      have h' : p₁ (smul₁ 0 (zero₁ n₂)) = pullbackProj z.1 := h
      rw [hp₁.2.2.2.1, hp₁.2.1] at h'
      exact h'.symm
    exact hne (h1.symm.trans h2)

end OMA.S_mo_79194

theorem OMA.solution : type_of% @OMA.S_mo_79194.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.S_mo_79194.part1_fiber_product
  · exact OMA.S_mo_79194.part2_bundle_pullback_univ
  · exact OMA.S_mo_79194.part3_obstruction
  · exact OMA.S_mo_79194.part4_split_submersion_pullback
  · exact OMA.S_mo_79194.part5_vector_bundle_tower
