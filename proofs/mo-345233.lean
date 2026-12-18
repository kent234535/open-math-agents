import OMAStatements.S_mo_345233
import Mathlib.Topology.CompactOpen

namespace OMA.S_mo_345233

open unitInterval Topology

/-! ### 1. Basic coordinate projections and scaling on `Cone Y` and `Susp Y` -/

/-- Height projection `ρ : Cone Y → I`, `[y, t] ↦ t`. -/
private def coneHeight {Y : Type} : Cone Y → I :=
  Quotient.lift (fun p : Y × I => p.2) (fun _ _ h =>
    h.elim (fun heq => congrArg Prod.snd heq) (fun h0 => h0.1.trans h0.2.symm))

private theorem continuous_coneHeight {Y : Type} [TopologicalSpace Y] :
    Continuous (coneHeight (Y := Y)) :=
  continuous_quot_lift _ continuous_snd

/-- Height projection `Susp Y → I`, `[y, t] ↦ t`. -/
private def suspHeight {Y : Type} : Susp Y → I :=
  Quotient.lift (fun p : Y × I => p.2) (fun _ _ h =>
    h.elim (fun heq => congrArg Prod.snd heq) fun h' =>
      h'.elim (fun h0 => h0.1.trans h0.2.symm) (fun h1 => h1.1.trans h1.2.symm))

private theorem continuous_suspHeight {Y : Type} [TopologicalSpace Y] :
    Continuous (suspHeight (Y := Y)) :=
  continuous_quot_lift _ continuous_snd

/-- Canonical projection `Cone Y → Susp Y`. -/
private def coneToSusp {Y : Type} : Cone Y → Susp Y :=
  Quotient.lift (fun p : Y × I => Quotient.mk (suspSetoid Y) p) (fun _ _ h =>
    Quotient.sound (h.elim Or.inl (fun h0 => Or.inr (Or.inl h0))))

private theorem continuous_coneToSusp {Y : Type} [TopologicalSpace Y] :
    Continuous (coneToSusp (Y := Y)) :=
  continuous_quot_lift _ continuous_quot_mk

private theorem coneToSusp_eq_base_iff {Y : Type} (y₀ : Y) (x : Cone Y) :
    coneToSusp x = Quotient.mk (suspSetoid Y) (y₀, 1) ↔ coneHeight x = 1 := by
  refine Quotient.inductionOn x fun ⟨y, t⟩ => ?_
  constructor
  · intro h
    have hr := Quotient.exact h
    rcases hr with heq | ⟨h0, h1⟩ | ⟨ht, _⟩
    · exact congrArg Prod.snd heq
    · exact absurd h1 one_ne_zero
    · exact ht
  · intro ht
    exact Quotient.sound (Or.inr (Or.inr ⟨ht, rfl⟩))

private theorem coneToSusp_inj_of_height_lt_one {Y : Type} {x₁ x₂ : Cone Y}
    (h₁ : coneHeight x₁ ≠ 1) (h₂ : coneHeight x₂ ≠ 1)
    (heq : coneToSusp x₁ = coneToSusp x₂) : x₁ = x₂ := by
  refine Quotient.inductionOn₂ x₁ x₂ (fun ⟨y₁, t₁⟩ ⟨y₂, t₂⟩ h₁ h₂ heq => ?_) h₁ h₂ heq
  have hr := Quotient.exact heq
  rcases hr with h | ⟨ht₁, ht₂⟩ | ⟨ht₁, _⟩
  · exact congrArg (Quotient.mk (coneSetoid Y)) h
  · exact Quotient.sound (Or.inr ⟨ht₁, ht₂⟩)
  · exact absurd ht₁ h₁

/-- Radial scaling `I × Cone Y → Cone Y`, `(s, [y, t]) ↦ [y, s * t]`. -/
private def coneScale {Y : Type} (s : I) : Cone Y → Cone Y :=
  Quotient.lift (fun p : Y × I => Quotient.mk (coneSetoid Y) (p.1, s * p.2)) (fun p q h =>
    Quotient.sound <| h.elim (fun heq => Or.inl (by rw [heq])) fun ⟨hp, hq⟩ =>
      Or.inr ⟨by simp [hp], by simp [hq]⟩)

private theorem coneHeight_coneScale {Y : Type} (s : I) (x : Cone Y) :
    coneHeight (coneScale s x) = s * coneHeight x := by
  refine Quotient.inductionOn x fun ⟨y, t⟩ => rfl

private theorem coneScale_one {Y : Type} (x : Cone Y) : coneScale 1 x = x := by
  refine Quotient.inductionOn x fun ⟨y, t⟩ => ?_
  change Quotient.mk (coneSetoid Y) (y, 1 * t) = Quotient.mk (coneSetoid Y) (y, t)
  simp

private theorem coneScale_zero {Y : Type} (y₀ : Y) (x : Cone Y) :
    coneScale 0 x = Quotient.mk (coneSetoid Y) (y₀, 0) := by
  refine Quotient.inductionOn x fun ⟨y, t⟩ => ?_
  exact Quotient.sound (Or.inr ⟨by simp, rfl⟩)

private theorem coneScale_inj {Y : Type} {s : I} (hs : s ≠ 0) {x₁ x₂ : Cone Y}
    (h : coneScale s x₁ = coneScale s x₂) : x₁ = x₂ := by
  refine Quotient.inductionOn₂ x₁ x₂ (fun ⟨y₁, t₁⟩ ⟨y₂, t₂⟩ h => ?_) h
  have hsR : (s : ℝ) ≠ 0 := fun h0 => hs (Subtype.ext h0)
  have hr := Quotient.exact h
  rcases hr with heq | ⟨h₁, h₂⟩
  · have hy : y₁ = y₂ := congrArg Prod.fst heq
    have ht : s * t₁ = s * t₂ := congrArg Prod.snd heq
    have htR : (s : ℝ) * (t₁ : ℝ) = (s : ℝ) * (t₂ : ℝ) := congrArg Subtype.val ht
    have ht' : t₁ = t₂ := Subtype.ext (mul_left_cancel₀ hsR htR)
    rw [hy, ht']
  · have h₁R : (s : ℝ) * (t₁ : ℝ) = 0 := congrArg Subtype.val h₁
    have h₂R : (s : ℝ) * (t₂ : ℝ) = 0 := congrArg Subtype.val h₂
    have ht₁ : t₁ = 0 := Subtype.ext ((mul_eq_zero.mp h₁R).resolve_left hsR)
    have ht₂ : t₂ = 0 := Subtype.ext ((mul_eq_zero.mp h₂R).resolve_left hsR)
    exact Quotient.sound (Or.inr ⟨ht₁, ht₂⟩)

private theorem continuous_coneScale {Y : Type} [TopologicalSpace Y] :
    Continuous (fun p : I × Cone Y => coneScale p.1 p.2) := by
  refine isQuotientMap_quotient_mk'.continuous_lift_prod_right ?_
  change Continuous (fun p : I × (Y × I) => Quotient.mk (coneSetoid Y) (p.2.1, p.1 * p.2.2))
  have hmul : Continuous (fun p : I × (Y × I) => p.1 * p.2.2) :=
    Continuous.subtype_mk
      ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp continuous_snd.snd)) _
  exact continuous_quot_mk.comp (continuous_snd.fst.prodMk hmul)

/-! ### 2. Compactness and Hausdorff separation for `Susp Y`, `SmashProd n X`, `MappingCone μ` -/

private theorem compactSpace_susp {Y : Type} [TopologicalSpace Y] [CompactSpace Y] :
    CompactSpace (Susp Y) :=
  Quotient.compactSpace

private theorem t2Space_susp {Y : Type} [TopologicalSpace Y] [T2Space Y] :
    T2Space (Susp Y) := by
  refine ⟨fun a b hab => ?_⟩
  by_cases hh : suspHeight a ≠ suspHeight b
  · obtain ⟨U, V, hUo, hVo, haU, hbV, hUV⟩ := t2_separation hh
    exact ⟨suspHeight ⁻¹' U, suspHeight ⁻¹' V, hUo.preimage continuous_suspHeight,
      hVo.preimage continuous_suspHeight, haU, hbV, hUV.preimage _⟩
  · push Not at hh
    refine Quotient.inductionOn₂ a b (fun ⟨y₁, t₁⟩ ⟨y₂, t₂⟩ hab hh => ?_) hab hh
    have ht : t₁ = t₂ := hh
    subst ht
    have ht0 : t₁ ≠ 0 := fun h0 =>
      hab (Quotient.sound (Or.inr (Or.inl ⟨h0, h0⟩)))
    have ht1 : t₁ ≠ 1 := fun h1 =>
      hab (Quotient.sound (Or.inr (Or.inr ⟨h1, h1⟩)))
    have hy : y₁ ≠ y₂ := fun hy => hab (by rw [hy])
    obtain ⟨U, V, hUo, hVo, hy₁U, hy₂V, hUV⟩ := t2_separation hy
    let mkS : Y × I → Susp Y := Quotient.mk (suspSetoid Y)
    let W₁ : Set (Susp Y) := { z | ∃ y ∈ U, ∃ t : I, t ≠ 0 ∧ t ≠ 1 ∧ z = mkS (y, t) }
    let W₂ : Set (Susp Y) := { z | ∃ y ∈ V, ∃ t : I, t ≠ 0 ∧ t ≠ 1 ∧ z = mkS (y, t) }
    have hpre : ∀ (S : Set Y),
        mkS ⁻¹' ({ z : Susp Y | ∃ y ∈ S, ∃ t : I, t ≠ 0 ∧ t ≠ 1 ∧ z = mkS (y, t) }) =
        S ×ˢ ({ t : I | t ≠ 0 } ∩ { t : I | t ≠ 1 }) := by
      intro S
      ext ⟨y, t⟩
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_inter_iff]
      constructor
      · rintro ⟨y', hy', t', ht'0, ht'1, heq⟩
        have hr := Quotient.exact heq
        rcases hr with h | ⟨_, h0⟩ | ⟨_, h1⟩
        · have hy'e : y = y' := congrArg Prod.fst h
          have ht'e : t = t' := congrArg Prod.snd h
          exact ⟨hy'e ▸ hy', ht'e ▸ ht'0, ht'e ▸ ht'1⟩
        · exact absurd h0 ht'0
        · exact absurd h1 ht'1
      · rintro ⟨hyS, ht0', ht1'⟩
        exact ⟨y, hyS, t, ht0', ht1', rfl⟩
    have hopen01 : IsOpen ({ t : I | t ≠ 0 } ∩ { t : I | t ≠ 1 }) :=
      (isClosed_singleton (x := (0 : I))).isOpen_compl.inter
        (isClosed_singleton (x := (1 : I))).isOpen_compl
    have hW₁ : IsOpen W₁ := by
      change IsOpen (mkS ⁻¹' W₁)
      rw [show mkS ⁻¹' W₁ = U ×ˢ ({ t : I | t ≠ 0 } ∩ { t : I | t ≠ 1 }) from hpre U]
      exact hUo.prod hopen01
    have hW₂ : IsOpen W₂ := by
      change IsOpen (mkS ⁻¹' W₂)
      rw [show mkS ⁻¹' W₂ = V ×ˢ ({ t : I | t ≠ 0 } ∩ { t : I | t ≠ 1 }) from hpre V]
      exact hVo.prod hopen01
    have hdisj : Disjoint W₁ W₂ := by
      rw [Set.disjoint_left]
      rintro z ⟨y₁', hy₁', t₁', ht₁'0, ht₁'1, rfl⟩ ⟨y₂', hy₂', t₂', ht₂'0, ht₂'1, heq⟩
      have hr := Quotient.exact heq
      rcases hr with h | ⟨h0, _⟩ | ⟨h1, _⟩
      · have hy' : y₁' = y₂' := congrArg Prod.fst h
        exact Set.disjoint_left.mp hUV hy₁' (hy' ▸ hy₂')
      · exact ht₁'0 h0
      · exact ht₁'1 h1
    exact ⟨W₁, W₂, hW₁, hW₂, ⟨y₁, hy₁U, t₁, ht0, ht1, rfl⟩, ⟨y₂, hy₂V, t₁, ht0, ht1, rfl⟩, hdisj⟩

private theorem t2Space_smashProd {n : ℕ} (X : PointedSpace)
    [CompactSpace X.carrier] [T2Space X.carrier] :
    T2Space (SmashProd n X) := by
  let FW : Set (Fin n → X.carrier) := { f | ∃ i : Fin n, f i = X.base }
  have hFW_closed : IsClosed FW := by
    have hEq : FW = ⋃ i : Fin n, (fun f : Fin n → X.carrier => f i) ⁻¹' {X.base} := by
      ext f; simp [FW]
    rw [hEq]
    exact isClosed_iUnion_of_finite fun i => isClosed_singleton.preimage (continuous_apply i)
  have hsat_open : ∀ S : Set (Fin n → X.carrier), IsOpen S →
      (Disjoint S FW ∨ FW ⊆ S) → IsOpen (smashQuot n X '' S) := by
    intro S hSo hsat
    change IsOpen (smashQuot n X ⁻¹' (smashQuot n X '' S))
    have hpre : smashQuot n X ⁻¹' (smashQuot n X '' S) = S := by
      ext f
      constructor
      · rintro ⟨g, hgS, hgf⟩
        have hr := Quotient.exact hgf
        rcases hr with rfl | ⟨hgFW, hfFW⟩
        · exact hgS
        · rcases hsat with hdisj | hsub
          · exact absurd hgFW (Set.disjoint_left.mp hdisj hgS)
          · exact hsub hfFW
      · intro hfS
        exact ⟨f, hfS, rfl⟩
    rw [hpre]
    exact hSo
  have hdisj_img : ∀ {S T : Set (Fin n → X.carrier)}, Disjoint S T →
      (Disjoint S FW ∨ Disjoint T FW) → Disjoint (smashQuot n X '' S) (smashQuot n X '' T) := by
    intro S T hST hFWd
    rw [Set.disjoint_left]
    rintro _ ⟨f, hfS, rfl⟩ ⟨g, hgT, hgf⟩
    have hr := Quotient.exact hgf
    rcases hr with rfl | ⟨hgFW, hfFW⟩
    · exact Set.disjoint_left.mp hST hfS hgT
    · rcases hFWd with hS | hT
      · exact Set.disjoint_left.mp hS hfS hfFW
      · exact Set.disjoint_left.mp hT hgT hgFW
  refine ⟨fun a b hab => ?_⟩
  refine Quotient.inductionOn₂ a b (fun f g hab => ?_) hab
  by_cases hf : f ∈ FW
  · by_cases hg : g ∈ FW
    · exact absurd (Quotient.sound (Or.inr ⟨hf, hg⟩)) hab
    · obtain ⟨U, V, hUo, hVo, hFWU, hgV, hUV⟩ :=
        normal_separation hFW_closed isClosed_singleton (Set.disjoint_singleton_right.mpr hg)
      refine ⟨smashQuot n X '' U, smashQuot n X '' V,
        hsat_open U hUo (Or.inr hFWU),
        hsat_open V hVo (Or.inl (hUV.symm.mono_right hFWU)),
        ⟨f, hFWU hf, rfl⟩, ⟨g, hgV rfl, rfl⟩,
        hdisj_img hUV (Or.inr (hUV.symm.mono_right hFWU))⟩
  · by_cases hg : g ∈ FW
    · obtain ⟨U, V, hUo, hVo, hfU, hFWV, hUV⟩ :=
        normal_separation isClosed_singleton hFW_closed (Set.disjoint_singleton_left.mpr hf)
      refine ⟨smashQuot n X '' U, smashQuot n X '' V,
        hsat_open U hUo (Or.inl (hUV.mono_right hFWV)),
        hsat_open V hVo (Or.inr hFWV),
        ⟨f, hfU rfl, rfl⟩, ⟨g, hFWV hg, rfl⟩,
        hdisj_img hUV (Or.inl (hUV.mono_right hFWV))⟩
    · have hfg : f ≠ g := fun h => hab (by rw [h])
      obtain ⟨U, V, hUo, hVo, hfU, hgV, hUV⟩ := t2_separation hfg
      let U' := U ∩ FWᶜ
      let V' := V ∩ FWᶜ
      have hU'o : IsOpen U' := hUo.inter hFW_closed.isOpen_compl
      have hV'o : IsOpen V' := hVo.inter hFW_closed.isOpen_compl
      have hU'd : Disjoint U' FW := Set.disjoint_left.mpr fun _ hx => hx.2
      have hV'd : Disjoint V' FW := Set.disjoint_left.mpr fun _ hx => hx.2
      refine ⟨smashQuot n X '' U', smashQuot n X '' V',
        hsat_open U' hU'o (Or.inl hU'd),
        hsat_open V' hV'o (Or.inl hV'd),
        ⟨f, ⟨hfU, hf⟩, rfl⟩, ⟨g, ⟨hgV, hg⟩, rfl⟩,
        hdisj_img (hUV.mono Set.inter_subset_left Set.inter_subset_left) (Or.inl hU'd)⟩

private theorem compactSpace_joinSpace {n : ℕ} {Y : Type} [TopologicalSpace Y] [CompactSpace Y] :
    CompactSpace (JoinSpace n Y) := by
  have : CompactSpace (Cone Y) := Quotient.compactSpace
  have hclosed : IsClosed { z : Fin n → Cone Y |
      ∃ i : Fin n, ∃ y : Y, z i = Quotient.mk (coneSetoid Y) (y, 1) } := by
    have hEq : { z : Fin n → Cone Y |
        ∃ i : Fin n, ∃ y : Y, z i = Quotient.mk (coneSetoid Y) (y, 1) } =
        ⋃ i : Fin n, (fun z : Fin n → Cone Y => coneHeight (z i)) ⁻¹' {1} := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, y, hy⟩
        exact ⟨i, by rw [hy]; rfl⟩
      · rintro ⟨i, hi⟩
        refine ⟨i, ?_⟩
        obtain ⟨⟨y, t⟩, hzt⟩ := Quotient.exists_rep (z i)
        have ht : t = 1 := by rw [← hzt] at hi; exact hi
        subst ht
        exact ⟨y, hzt.symm⟩
    rw [hEq]
    exact isClosed_iUnion_of_finite fun i =>
      isClosed_singleton.preimage (continuous_coneHeight.comp (continuous_apply i))
  exact isCompact_iff_compactSpace.mp hclosed.isCompact

private theorem compactSpace_fatWedge {n : ℕ} (X : PointedSpace)
    [CompactSpace X.carrier] [T2Space X.carrier] :
    CompactSpace (FatWedge n X) := by
  have hclosed : IsClosed { f : Fin n → X.carrier | ∃ i : Fin n, f i = X.base } := by
    have hEq : { f : Fin n → X.carrier | ∃ i : Fin n, f i = X.base } =
        ⋃ i : Fin n, (fun f : Fin n → X.carrier => f i) ⁻¹' {X.base} := by
      ext f; simp
    rw [hEq]
    exact isClosed_iUnion_of_finite fun i => isClosed_singleton.preimage (continuous_apply i)
  exact isCompact_iff_compactSpace.mp hclosed.isCompact

private theorem compactSpace_mappingCone {C B : Type} [TopologicalSpace C] [TopologicalSpace B]
    [CompactSpace C] [CompactSpace B] (μ : C → B) :
    CompactSpace (MappingCone μ) :=
  Quotient.compactSpace

/-! ### 3. Radial parameterization of `C(Y)^n` by `C(J_n(Y))` and the generalized Whitehead map `μ` -/

/-- The generalized Whitehead attaching map `μ : J_n(Y) → FW^n(Σ Y)`. -/
private def whiteheadAttach {n : ℕ} {Y : Type} [TopologicalSpace Y] (y₀ : Y) :
    JoinSpace n Y → FatWedge n (pointedSusp Y y₀) :=
  fun u =>
    ⟨fun i => coneToSusp (u.val i), by
      obtain ⟨i, y, hy⟩ := u.property
      refine ⟨i, ?_⟩
      change coneToSusp (u.val i) = _
      rw [hy]
      exact Quotient.sound (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩

private theorem continuous_whiteheadAttach {n : ℕ} {Y : Type} [TopologicalSpace Y] (y₀ : Y) :
    Continuous (whiteheadAttach (n := n) y₀) := by
  refine Continuous.subtype_mk ?_ _
  exact continuous_pi fun i =>
    continuous_coneToSusp.comp ((continuous_apply i).comp continuous_subtype_val)

private theorem exists_join_scale {n : ℕ} {Y : Type} (hn : 1 ≤ n) (y₀ : Y)
    (z : Fin n → Cone Y) :
    ∃ (u : JoinSpace n Y) (s : I), ∀ i : Fin n, coneScale s (u.val i) = z i := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let r : I := Finset.univ.sup' hne (fun i : Fin n => coneHeight (z i))
  by_cases hr : r = 0
  · let u₀ : JoinSpace n Y :=
      ⟨fun _ => Quotient.mk (coneSetoid Y) (y₀, 1), ⟨⟨0, hn⟩, y₀, rfl⟩⟩
    refine ⟨u₀, 0, fun i => ?_⟩
    have hle : coneHeight (z i) ≤ 0 := hr ▸ Finset.le_sup' (fun j => coneHeight (z j)) (Finset.mem_univ i)
    have hzi0 : coneHeight (z i) = 0 := le_antisymm hle (coneHeight (z i)).2.1
    rw [coneScale_zero y₀]
    obtain ⟨⟨y, t⟩, hrep⟩ := Quotient.exists_rep (z i)
    rw [← hrep] at hzi0 ⊢
    exact Quotient.sound (Or.inr ⟨rfl, hzi0⟩)
  · have hr_pos : (0 : ℝ) < (r : ℝ) := lt_of_le_of_ne r.2.1 (fun h => hr (Subtype.ext h.symm))
    have hdiv_mem : ∀ i : Fin n, (coneHeight (z i) : ℝ) / (r : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
      intro i
      refine ⟨div_nonneg (coneHeight (z i)).2.1 (le_of_lt hr_pos), ?_⟩
      rw [div_le_one hr_pos]
      exact Finset.le_sup' (fun j => coneHeight (z j)) (Finset.mem_univ i)
    let mkI : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → I := fun x h0 h1 => ⟨x, h0, h1⟩
    let mkC : Y × I → Cone Y := Quotient.mk (coneSetoid Y)
    let divStep : Y × I → Cone Y := fun p =>
      if h : (p.2 : ℝ) ≤ (r : ℝ) then
        mkC
          (p.1, mkI ((p.2 : ℝ) / (r : ℝ))
            (div_nonneg (unitInterval.nonneg p.2) (le_of_lt hr_pos))
            ((div_le_one hr_pos).mpr h))
      else mkC (y₀, 0)
    let uFun : Fin n → Cone Y := fun i =>
      Quotient.liftOn (z i) divStep (fun p q hpq => by
        rcases hpq with rfl | ⟨hp0, hq0⟩
        · rfl
        · have hpR : (p.2 : ℝ) = 0 := congrArg Subtype.val hp0
          have hqR : (q.2 : ℝ) = 0 := congrArg Subtype.val hq0
          have hpr : (p.2 : ℝ) ≤ (r : ℝ) := by rw [hpR]; exact unitInterval.nonneg r
          have hqr : (q.2 : ℝ) ≤ (r : ℝ) := by rw [hqR]; exact unitInterval.nonneg r
          dsimp only [divStep]
          rw [dif_pos hpr, dif_pos hqr]
          exact Quotient.sound (Or.inr
            ⟨Subtype.ext (by change (p.2 : ℝ) / (r : ℝ) = 0; rw [hpR, zero_div]),
             Subtype.ext (by change (q.2 : ℝ) / (r : ℝ) = 0; rw [hqR, zero_div])⟩))
    have hu_scale : ∀ i : Fin n, coneScale r (uFun i) = z i := by
      intro i
      have hle : (coneHeight (z i) : ℝ) ≤ (r : ℝ) :=
        Finset.le_sup' (fun j => coneHeight (z j)) (Finset.mem_univ i)
      obtain ⟨⟨y, t⟩, hrep⟩ := Quotient.exists_rep (z i)
      dsimp only [uFun]
      rw [← hrep] at hle ⊢
      change (t : ℝ) ≤ (r : ℝ) at hle
      change coneScale r (divStep (y, t)) = Quotient.mk (coneSetoid Y) (y, t)
      dsimp only [divStep]
      rw [dif_pos hle]
      change Quotient.mk (coneSetoid Y) (y, r * ⟨(t : ℝ) / (r : ℝ), _⟩) =
        Quotient.mk (coneSetoid Y) (y, t)
      congr 1
      refine Prod.ext rfl (Subtype.ext ?_)
      change (r : ℝ) * ((t : ℝ) / (r : ℝ)) = (t : ℝ)
      exact mul_div_cancel₀ _ (ne_of_gt hr_pos)
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne (fun i : Fin n => coneHeight (z i))
    have hu_join : ∃ i : Fin n, ∃ y : Y, uFun i = Quotient.mk (coneSetoid Y) (y, 1) := by
      refine ⟨i₀, ?_⟩
      obtain ⟨⟨y, t⟩, hrep⟩ := Quotient.exists_rep (z i₀)
      have htr : t = r := by rw [← hrep] at hi₀; exact hi₀.symm
      refine ⟨y, ?_⟩
      dsimp only [uFun]
      rw [← hrep]
      change divStep (y, t) = Quotient.mk (coneSetoid Y) (y, 1)
      dsimp only [divStep]
      have hle : (t : ℝ) ≤ (r : ℝ) := by rw [htr]
      rw [dif_pos hle]
      congr 1
      refine Prod.ext rfl (Subtype.ext ?_)
      change (t : ℝ) / (r : ℝ) = 1
      rw [htr, div_self (ne_of_gt hr_pos)]
    exact ⟨⟨uFun, hu_join⟩, r, hu_scale⟩

/-- Forward map `C_μ → (Σ Y)^n` from the mapping cone of `whiteheadAttach`. -/
private def mappingConeToProd {n : ℕ} {Y : Type} [TopologicalSpace Y] (y₀ : Y) :
    MappingCone (whiteheadAttach (n := n) y₀) → (Fin n → (pointedSusp Y y₀).carrier) :=
  Quotient.lift
    (fun s =>
      match s with
      | Sum.inl (u, t) => fun i => coneToSusp (coneScale t (u.val i))
      | Sum.inr w => fatWedgeIncl n (pointedSusp Y y₀) w)
    (fun a b h => by
      rcases h with rfl | ⟨u₁, u₂, rfl, rfl⟩ | ⟨u₁, u₂, rfl, rfl, hμ⟩ | ⟨u, rfl, rfl⟩ | ⟨u, rfl, rfl⟩
      · rfl
      · funext i; simp only [coneScale_zero y₀]; rfl
      · funext i
        simp only [coneScale_one]
        exact congrFun (congrArg Subtype.val hμ) i
      · funext i; simp only [coneScale_one]; rfl
      · funext i; simp only [coneScale_one]; rfl)

private theorem continuous_mappingConeToProd {n : ℕ} {Y : Type} [TopologicalSpace Y] (y₀ : Y) :
    Continuous (mappingConeToProd (n := n) y₀) := by
  refine continuous_quot_lift _ (continuous_sum_dom.mpr ⟨?_, continuous_subtype_val⟩)
  exact continuous_pi fun i =>
    continuous_coneToSusp.comp
      (continuous_coneScale.comp
        (continuous_snd.prodMk ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst))))

private theorem bijective_mappingConeToProd {n : ℕ} {Y : Type} [TopologicalSpace Y]
    (hn : 1 ≤ n) (y₀ : Y) :
    Function.Bijective (mappingConeToProd (n := n) y₀) := by
  constructor
  · intro a b hab
    refine Quotient.inductionOn₂ a b (fun s₁ s₂ hab => ?_) hab
    cases s₁ with
    | inr w₁ =>
      cases s₂ with
      | inr w₂ =>
        exact congrArg (Quotient.mk _) (congrArg Sum.inr (Subtype.ext hab))
      | inl p₂ =>
        rcases p₂ with ⟨u₂, t₂⟩
        have hfw : ∃ i : Fin n, coneToSusp (coneScale t₂ (u₂.val i)) = (pointedSusp Y y₀).base := by
          obtain ⟨i, hi⟩ := w₁.property
          exact ⟨i, (congrFun hab i).symm.trans hi⟩
        obtain ⟨i, hi⟩ := hfw
        have hht : t₂ * coneHeight (u₂.val i) = 1 := by
          rw [← coneHeight_coneScale, ← coneToSusp_eq_base_iff y₀]; exact hi
        have ht₂1 : t₂ = 1 := by
          apply Subtype.ext
          apply le_antisymm t₂.2.2
          have h1 : (1 : ℝ) = (t₂ : ℝ) * (coneHeight (u₂.val i) : ℝ) :=
            (congrArg Subtype.val hht).symm
          have h2 : (t₂ : ℝ) * (coneHeight (u₂.val i) : ℝ) ≤ (t₂ : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left (coneHeight (u₂.val i)).2.2 t₂.2.1
          linarith
        subst ht₂1
        have hw : w₁ = whiteheadAttach y₀ u₂ := by
          apply Subtype.ext
          funext j
          have hj := congrFun hab j
          change w₁.val j = coneToSusp (coneScale 1 (u₂.val j)) at hj
          rw [coneScale_one] at hj
          exact hj
        rw [hw]
        exact Quotient.sound (Or.inr (Or.inr (Or.inr (Or.inr ⟨u₂, rfl, rfl⟩))))
    | inl p₁ =>
      rcases p₁ with ⟨u₁, t₁⟩
      cases s₂ with
      | inr w₂ =>
        have hfw : ∃ i : Fin n, coneToSusp (coneScale t₁ (u₁.val i)) = (pointedSusp Y y₀).base := by
          obtain ⟨i, hi⟩ := w₂.property
          exact ⟨i, (congrFun hab i).trans hi⟩
        obtain ⟨i, hi⟩ := hfw
        have hht : t₁ * coneHeight (u₁.val i) = 1 := by
          rw [← coneHeight_coneScale, ← coneToSusp_eq_base_iff y₀]; exact hi
        have ht₁1 : t₁ = 1 := by
          apply Subtype.ext
          apply le_antisymm t₁.2.2
          have h1 : (1 : ℝ) = (t₁ : ℝ) * (coneHeight (u₁.val i) : ℝ) :=
            (congrArg Subtype.val hht).symm
          have h2 : (t₁ : ℝ) * (coneHeight (u₁.val i) : ℝ) ≤ (t₁ : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left (coneHeight (u₁.val i)).2.2 t₁.2.1
          linarith
        subst ht₁1
        have hw : w₂ = whiteheadAttach y₀ u₁ := by
          apply Subtype.ext
          funext j
          have hj := congrFun hab j
          change coneToSusp (coneScale 1 (u₁.val j)) = w₂.val j at hj
          rw [coneScale_one] at hj
          exact hj.symm
        rw [hw]
        exact Quotient.sound (Or.inr (Or.inr (Or.inr (Or.inl ⟨u₁, rfl, rfl⟩))))
      | inl p₂ =>
        rcases p₂ with ⟨u₂, t₂⟩
        by_cases ht₁ : t₁ = 1
        · subst ht₁
          obtain ⟨i, y, hy⟩ := u₁.property
          have hi : coneToSusp (coneScale t₂ (u₂.val i)) = (pointedSusp Y y₀).base := by
            have habi : coneToSusp (coneScale 1 (u₁.val i)) = coneToSusp (coneScale t₂ (u₂.val i)) :=
              congrFun hab i
            rw [← habi, coneScale_one, hy]
            exact Quotient.sound (Or.inr (Or.inr ⟨rfl, rfl⟩))
          have hht : t₂ * coneHeight (u₂.val i) = 1 := by
            rw [← coneHeight_coneScale, ← coneToSusp_eq_base_iff y₀]; exact hi
          have ht₂1 : t₂ = 1 := by
            apply Subtype.ext
            apply le_antisymm t₂.2.2
            have h1 : (1 : ℝ) = (t₂ : ℝ) * (coneHeight (u₂.val i) : ℝ) :=
              (congrArg Subtype.val hht).symm
            have h2 : (t₂ : ℝ) * (coneHeight (u₂.val i) : ℝ) ≤ (t₂ : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left (coneHeight (u₂.val i)).2.2 t₂.2.1
            linarith
          subst ht₂1
          have hμ : whiteheadAttach y₀ u₁ = whiteheadAttach y₀ u₂ := by
            apply Subtype.ext
            funext j
            have hj := congrFun hab j
            change coneToSusp (coneScale 1 (u₁.val j)) = coneToSusp (coneScale 1 (u₂.val j)) at hj
            simp only [coneScale_one] at hj
            exact hj
          exact Quotient.sound (Or.inr (Or.inr (Or.inl ⟨u₁, u₂, rfl, rfl, hμ⟩)))
        · by_cases ht₂ : t₂ = 1
          · subst ht₂
            obtain ⟨i, y, hy⟩ := u₂.property
            have hi : coneToSusp (coneScale t₁ (u₁.val i)) = (pointedSusp Y y₀).base := by
              have habi : coneToSusp (coneScale t₁ (u₁.val i)) = coneToSusp (coneScale 1 (u₂.val i)) :=
                congrFun hab i
              rw [habi, coneScale_one, hy]
              exact Quotient.sound (Or.inr (Or.inr ⟨rfl, rfl⟩))
            have hht : t₁ * coneHeight (u₁.val i) = 1 := by
              rw [← coneHeight_coneScale, ← coneToSusp_eq_base_iff y₀]; exact hi
            have ht₁1 : t₁ = 1 := by
              apply Subtype.ext
              apply le_antisymm t₁.2.2
              have h1 : (1 : ℝ) = (t₁ : ℝ) * (coneHeight (u₁.val i) : ℝ) :=
                (congrArg Subtype.val hht).symm
              have h2 : (t₁ : ℝ) * (coneHeight (u₁.val i) : ℝ) ≤ (t₁ : ℝ) * 1 :=
                mul_le_mul_of_nonneg_left (coneHeight (u₁.val i)).2.2 t₁.2.1
              linarith
            exact absurd ht₁1 ht₁
          · have hlt₁ : ∀ i : Fin n, coneHeight (coneScale t₁ (u₁.val i)) ≠ 1 := by
              intro i h1
              rw [coneHeight_coneScale] at h1
              have ht₁_le : (t₁ : ℝ) < 1 := lt_of_le_of_ne t₁.2.2 (fun h => ht₁ (Subtype.ext h))
              have hle : (t₁ : ℝ) * (coneHeight (u₁.val i) : ℝ) ≤ (t₁ : ℝ) * 1 :=
                mul_le_mul_of_nonneg_left (coneHeight (u₁.val i)).2.2 t₁.2.1
              have h1R : (t₁ : ℝ) * (coneHeight (u₁.val i) : ℝ) = 1 := congrArg Subtype.val h1
              linarith
            have hlt₂ : ∀ i : Fin n, coneHeight (coneScale t₂ (u₂.val i)) ≠ 1 := by
              intro i h1
              rw [coneHeight_coneScale] at h1
              have ht₂_le : (t₂ : ℝ) < 1 := lt_of_le_of_ne t₂.2.2 (fun h => ht₂ (Subtype.ext h))
              have hle : (t₂ : ℝ) * (coneHeight (u₂.val i) : ℝ) ≤ (t₂ : ℝ) * 1 :=
                mul_le_mul_of_nonneg_left (coneHeight (u₂.val i)).2.2 t₂.2.1
              have h1R : (t₂ : ℝ) * (coneHeight (u₂.val i) : ℝ) = 1 := congrArg Subtype.val h1
              linarith
            have hcone : ∀ i : Fin n, coneScale t₁ (u₁.val i) = coneScale t₂ (u₂.val i) := fun i =>
              coneToSusp_inj_of_height_lt_one (hlt₁ i) (hlt₂ i) (congrFun hab i)
            have ht_eq : t₁ = t₂ := by
              have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
              have hsup1 : (Finset.univ.sup' hne fun i => coneHeight (coneScale t₁ (u₁.val i))) = t₁ := by
                apply le_antisymm
                · refine Finset.sup'_le _ _ fun i _ => ?_
                  rw [coneHeight_coneScale]
                  exact Subtype.mk_le_mk.mpr (by
                    have := mul_le_mul_of_nonneg_left (coneHeight (u₁.val i)).2.2 t₁.2.1
                    linarith)
                · obtain ⟨i, y, hy⟩ := u₁.property
                  have hi : coneHeight (coneScale t₁ (u₁.val i)) = t₁ := by
                    rw [coneHeight_coneScale, hy]; change t₁ * 1 = t₁; simp
                  calc t₁ = coneHeight (coneScale t₁ (u₁.val i)) := hi.symm
                    _ ≤ _ := Finset.le_sup' (fun j => coneHeight (coneScale t₁ (u₁.val j))) (Finset.mem_univ i)
              have hsup2 : (Finset.univ.sup' hne fun i => coneHeight (coneScale t₂ (u₂.val i))) = t₂ := by
                apply le_antisymm
                · refine Finset.sup'_le _ _ fun i _ => ?_
                  rw [coneHeight_coneScale]
                  exact Subtype.mk_le_mk.mpr (by
                    have := mul_le_mul_of_nonneg_left (coneHeight (u₂.val i)).2.2 t₂.2.1
                    linarith)
                · obtain ⟨i, y, hy⟩ := u₂.property
                  have hi : coneHeight (coneScale t₂ (u₂.val i)) = t₂ := by
                    rw [coneHeight_coneScale, hy]; change t₂ * 1 = t₂; simp
                  calc t₂ = coneHeight (coneScale t₂ (u₂.val i)) := hi.symm
                    _ ≤ _ := Finset.le_sup' (fun j => coneHeight (coneScale t₂ (u₂.val j))) (Finset.mem_univ i)
              rw [← hsup1, ← hsup2]
              congr 1; funext i; rw [hcone i]
            subst ht_eq
            by_cases ht0 : t₁ = 0
            · subst ht0
              exact Quotient.sound (Or.inr (Or.inl ⟨u₁, u₂, rfl, rfl⟩))
            · have hu : u₁ = u₂ := by
                apply Subtype.ext; funext i
                exact coneScale_inj ht0 (hcone i)
              rw [hu]
  · intro f
    by_cases hfw : ∃ i : Fin n, f i = (pointedSusp Y y₀).base
    · exact ⟨Quotient.mk _ (Sum.inr ⟨f, hfw⟩), rfl⟩
    · have hrep : ∀ i : Fin n, ∃ x : Cone Y, coneToSusp x = f i := fun i => by
        obtain ⟨p, hp⟩ := Quotient.exists_rep (f i)
        exact ⟨Quotient.mk (coneSetoid Y) p, hp⟩
      choose z hz using hrep
      obtain ⟨u, s, hus⟩ := exists_join_scale hn y₀ z
      refine ⟨Quotient.mk _ (Sum.inl (u, s)), ?_⟩
      funext i
      change coneToSusp (coneScale s (u.val i)) = f i
      rw [hus i, hz i]

/-- Forward map `Σ(J_n(Y)) → (Σ Y)^{∧ n}`. -/
private def suspJoinToSmash {n : ℕ} {Y : Type} [TopologicalSpace Y] (y₀ : Y) :
    Susp (JoinSpace n Y) → SmashProd n (pointedSusp Y y₀) :=
  Quotient.lift
    (fun p : JoinSpace n Y × I =>
      smashQuot n (pointedSusp Y y₀) (fun i => coneToSusp (coneScale p.2 (p.1.val i))))
    (fun p q hpq => by
      rcases hpq with rfl | ⟨hp0, hq0⟩ | ⟨hp1, hq1⟩
      · rfl
      · congr 1; funext i; rw [hp0, hq0, coneScale_zero y₀, coneScale_zero y₀]
      · refine Quotient.sound (Or.inr ⟨?_, ?_⟩)
        · obtain ⟨i, y, hy⟩ := p.1.property
          refine ⟨i, ?_⟩
          change coneToSusp (coneScale p.2 (p.1.val i)) = _
          rw [hp1, coneScale_one, hy]
          exact Quotient.sound (Or.inr (Or.inr ⟨rfl, rfl⟩))
        · obtain ⟨j, y, hy⟩ := q.1.property
          refine ⟨j, ?_⟩
          change coneToSusp (coneScale q.2 (q.1.val j)) = _
          rw [hq1, coneScale_one, hy]
          exact Quotient.sound (Or.inr (Or.inr ⟨rfl, rfl⟩)))

private theorem continuous_suspJoinToSmash {n : ℕ} {Y : Type} [TopologicalSpace Y] (y₀ : Y) :
    Continuous (suspJoinToSmash (n := n) y₀) := by
  refine continuous_quot_lift _ (continuous_quot_mk.comp ?_)
  exact continuous_pi fun i =>
    continuous_coneToSusp.comp
      (continuous_coneScale.comp
        (continuous_snd.prodMk ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst))))

private theorem bijective_suspJoinToSmash {n : ℕ} {Y : Type} [TopologicalSpace Y]
    (hn : 1 ≤ n) (y₀ : Y) :
    Function.Bijective (suspJoinToSmash (n := n) y₀) := by
  let c₀ : JoinSpace n Y :=
    ⟨fun _ => Quotient.mk (coneSetoid Y) (y₀, 1), ⟨⟨0, hn⟩, y₀, rfl⟩⟩
  have hcomm : ∀ z : MappingCone (whiteheadAttach (n := n) y₀),
      suspJoinToSmash y₀ (mappingConeCollapse (whiteheadAttach (n := n) y₀) c₀ z) =
        smashQuot n (pointedSusp Y y₀) (mappingConeToProd y₀ z) := by
    intro z
    refine Quotient.inductionOn z fun s => ?_
    cases s with
    | inl p => rfl
    | inr w =>
      refine Quotient.sound (Or.inr ⟨?_, w.property⟩)
      refine ⟨⟨0, hn⟩, ?_⟩
      exact congrArg coneToSusp (coneScale_one (Quotient.mk (coneSetoid Y) (y₀, 1) : Cone Y))
  constructor
  · intro a b hab
    refine Quotient.inductionOn₂ a b (fun ⟨u₁, t₁⟩ ⟨u₂, t₂⟩ hab => ?_) hab
    have hr := Quotient.exact hab
    rcases hr with heq | ⟨hfw₁, hfw₂⟩
    · have hmc : mappingConeToProd y₀ (Quotient.mk _ (Sum.inl (u₁, t₁))) =
          mappingConeToProd y₀ (Quotient.mk _ (Sum.inl (u₂, t₂))) := heq
      have hinj := (bijective_mappingConeToProd hn y₀).1 hmc
      exact congrArg (mappingConeCollapse (whiteheadAttach (n := n) y₀) c₀) hinj
    · obtain ⟨i, hi⟩ := hfw₁
      have ht₁1 : t₁ = 1 := by
        have hht : t₁ * coneHeight (u₁.val i) = 1 := by
          rw [← coneHeight_coneScale, ← coneToSusp_eq_base_iff y₀]; exact hi
        apply Subtype.ext
        apply le_antisymm t₁.2.2
        have h1 : (1 : ℝ) = (t₁ : ℝ) * (coneHeight (u₁.val i) : ℝ) :=
          (congrArg Subtype.val hht).symm
        have h2 : (t₁ : ℝ) * (coneHeight (u₁.val i) : ℝ) ≤ (t₁ : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left (coneHeight (u₁.val i)).2.2 t₁.2.1
        linarith
      obtain ⟨j, hj⟩ := hfw₂
      have ht₂1 : t₂ = 1 := by
        have hht : t₂ * coneHeight (u₂.val j) = 1 := by
          rw [← coneHeight_coneScale, ← coneToSusp_eq_base_iff y₀]; exact hj
        apply Subtype.ext
        apply le_antisymm t₂.2.2
        have h1 : (1 : ℝ) = (t₂ : ℝ) * (coneHeight (u₂.val j) : ℝ) :=
          (congrArg Subtype.val hht).symm
        have h2 : (t₂ : ℝ) * (coneHeight (u₂.val j) : ℝ) ≤ (t₂ : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left (coneHeight (u₂.val j)).2.2 t₂.2.1
        linarith
      exact Quotient.sound (Or.inr (Or.inr ⟨ht₁1, ht₂1⟩))
  · intro q
    obtain ⟨f, rfl⟩ := Quotient.exists_rep q
    obtain ⟨z, hz⟩ := (bijective_mappingConeToProd hn y₀).2 f
    exact ⟨mappingConeCollapse (whiteheadAttach (n := n) y₀) c₀ z, by rw [hcomm z, hz]; rfl⟩

private theorem part1_suspension_cofibration
    (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (y₀ : Y) (n : ℕ) (hn : 1 ≤ n) :
    ∃ (μ : JoinSpace n Y → FatWedge n (pointedSusp Y y₀)) (c₀ : JoinSpace n Y)
      (Φ : MappingCone μ ≃ₜ (Fin n → (pointedSusp Y y₀).carrier))
      (Ψ : Susp (JoinSpace n Y) ≃ₜ SmashProd n (pointedSusp Y y₀)),
      Continuous μ ∧
      (∀ w : FatWedge n (pointedSusp Y y₀),
        Φ (mappingConeIncl μ w) = fatWedgeIncl n (pointedSusp Y y₀) w) ∧
      (∀ z : MappingCone μ,
        Ψ (mappingConeCollapse μ c₀ z) = smashQuot n (pointedSusp Y y₀) (Φ z)) := by
  have : CompactSpace (pointedSusp Y y₀).carrier := compactSpace_susp
  have : T2Space (pointedSusp Y y₀).carrier := t2Space_susp
  have : CompactSpace (JoinSpace n Y) := compactSpace_joinSpace
  have : CompactSpace (FatWedge n (pointedSusp Y y₀)) := compactSpace_fatWedge (pointedSusp Y y₀)
  have : CompactSpace (MappingCone (whiteheadAttach (n := n) y₀)) :=
    compactSpace_mappingCone (whiteheadAttach (n := n) y₀)
  have : CompactSpace (Susp (JoinSpace n Y)) := compactSpace_susp
  have : T2Space (SmashProd n (pointedSusp Y y₀)) := t2Space_smashProd (pointedSusp Y y₀)
  let μ := whiteheadAttach (n := n) y₀
  let c₀ : JoinSpace n Y :=
    ⟨fun _ => Quotient.mk (coneSetoid Y) (y₀, 1), ⟨⟨0, hn⟩, y₀, rfl⟩⟩
  let Φ : MappingCone μ ≃ₜ (Fin n → (pointedSusp Y y₀).carrier) :=
    (continuous_mappingConeToProd (n := n) y₀).homeoOfEquivCompactToT2
      (f := Equiv.ofBijective (mappingConeToProd (n := n) y₀) (bijective_mappingConeToProd hn y₀))
  let Ψ : Susp (JoinSpace n Y) ≃ₜ SmashProd n (pointedSusp Y y₀) :=
    (continuous_suspJoinToSmash (n := n) y₀).homeoOfEquivCompactToT2
      (f := Equiv.ofBijective (suspJoinToSmash (n := n) y₀) (bijective_suspJoinToSmash hn y₀))
  refine ⟨μ, c₀, Φ, Ψ, continuous_whiteheadAttach y₀, fun _ => by rfl, fun z => ?_⟩
  refine Quotient.inductionOn z fun s => ?_
  cases s with
  | inl p => rfl
  | inr w =>
    change suspJoinToSmash y₀ (Quotient.mk (suspSetoid (JoinSpace n Y)) (c₀, 1)) =
      smashQuot n (pointedSusp Y y₀) w.val
    refine Quotient.sound (Or.inr ⟨?_, w.property⟩)
    refine ⟨⟨0, hn⟩, ?_⟩
    exact congrArg coneToSusp (coneScale_one (Quotient.mk (coneSetoid Y) (y₀, 1) : Cone Y))

/-! ### 4. Topological LS-category `≤ 1` for every suspension `Susp C` -/

/-- Piecewise-linear deformation on `I × I` fixing `0` and `1` and contracting `[0, 3/4]` to `0`
at `s = 1`. -/
private noncomputable def plLower (t s : I) : I :=
  ⟨if (t : ℝ) ≤ 3 / 4 then (1 - (s : ℝ)) * (t : ℝ)
   else (1 - (s : ℝ)) * (3 / 4) + (1 - (1 - (s : ℝ)) * (3 / 4)) * (4 * ((t : ℝ) - 3 / 4)), by
    have ht0 : (0 : ℝ) ≤ t := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hs0 : (0 : ℝ) ≤ s := s.2.1
    have hs1 : (s : ℝ) ≤ 1 := s.2.2
    split_ifs with h
    · constructor
      · exact mul_nonneg (by linarith) ht0
      · nlinarith
    · push Not at h
      constructor
      · nlinarith
      · nlinarith⟩

private theorem continuous_plLower : Continuous (fun p : I × I => plLower p.1 p.2) := by
  refine Continuous.subtype_mk ?_ _
  have h1 : Continuous (fun p : I × I => (1 - (p.2 : ℝ)) * (p.1 : ℝ)) :=
    (continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
      (continuous_subtype_val.comp continuous_fst)
  have h2 : Continuous (fun p : I × I =>
      (1 - (p.2 : ℝ)) * (3 / 4) +
        (1 - (1 - (p.2 : ℝ)) * (3 / 4)) * (4 * ((p.1 : ℝ) - 3 / 4))) := by
    have ha : Continuous (fun p : I × I => (1 - (p.2 : ℝ)) * ((3 : ℝ) / 4)) :=
      (continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul continuous_const
    have hb : Continuous (fun p : I × I => (4 : ℝ) * ((p.1 : ℝ) - 3 / 4)) :=
      continuous_const.mul ((continuous_subtype_val.comp continuous_fst).sub continuous_const)
    exact ha.add ((continuous_const.sub ha).mul hb)
  refine Continuous.if_le h1 h2 (continuous_subtype_val.comp continuous_fst) continuous_const ?_
  intro p hp
  simp only [hp]
  ring

private theorem plLower_zero (s : I) : plLower 0 s = 0 := by
  apply Subtype.ext
  change (if ((0 : I) : ℝ) ≤ 3 / 4 then _ else _) = (0 : ℝ)
  simp only [Set.Icc.coe_zero]
  rw [if_pos (by norm_num)]
  ring

private theorem plLower_one (s : I) : plLower 1 s = 1 := by
  apply Subtype.ext
  change (if ((1 : I) : ℝ) ≤ 3 / 4 then _ else _) = (1 : ℝ)
  simp only [Set.Icc.coe_one]
  rw [if_neg (by norm_num)]
  ring

private theorem plLower_at_zero (t : I) : plLower t 0 = t := by
  apply Subtype.ext
  change (if (t : ℝ) ≤ 3 / 4 then _ else _) = (t : ℝ)
  simp only [Set.Icc.coe_zero]
  split_ifs <;> ring

private theorem plLower_at_one {t : I} (ht : (t : ℝ) ≤ 3 / 4) : plLower t 1 = 0 := by
  apply Subtype.ext
  change (if (t : ℝ) ≤ 3 / 4 then _ else _) = (0 : ℝ)
  simp only [Set.Icc.coe_one]
  rw [if_pos ht]
  ring

/-- Dual piecewise-linear deformation on `I × I` fixing `0` and `1` and contracting `[1/4, 1]`
to `1` at `s = 1`. -/
private noncomputable def plUpper (t s : I) : I :=
  σ (plLower (σ t) s)

private theorem continuous_plUpper : Continuous (fun p : I × I => plUpper p.1 p.2) :=
  continuous_symm.comp (continuous_plLower.comp ((continuous_symm.comp continuous_fst).prodMk continuous_snd))

private theorem plUpper_zero (s : I) : plUpper 0 s = 0 := by
  simp [plUpper, plLower_one]

private theorem plUpper_one (s : I) : plUpper 1 s = 1 := by
  simp [plUpper, plLower_zero]

private theorem plUpper_at_zero (t : I) : plUpper t 0 = t := by
  simp [plUpper, plLower_at_zero]

private theorem plUpper_at_one {t : I} (ht : (1 / 4 : ℝ) ≤ (t : ℝ)) : plUpper t 1 = 1 := by
  have hsym : ((σ t : I) : ℝ) ≤ 3 / 4 := by
    change 1 - (t : ℝ) ≤ 3 / 4
    linarith
  simp [plUpper, plLower_at_one hsym]

private theorem part2_lsCatLeOne_susp (C : Type) [TopologicalSpace C] (hC : Nonempty C) :
    HasLSCatLeOne (Susp C) := by
  obtain ⟨c₀⟩ := hC
  let U₀ : Set (Susp C) := { z | (suspHeight z : ℝ) < 3 / 4 }
  let U₁ : Set (Susp C) := { z | (1 / 4 : ℝ) < (suspHeight z : ℝ) }
  have hU₀_open : IsOpen U₀ :=
    isOpen_Iio.preimage (continuous_subtype_val.comp continuous_suspHeight)
  have hU₁_open : IsOpen U₁ :=
    isOpen_Ioi.preimage (continuous_subtype_val.comp continuous_suspHeight)
  have hcov : ∀ z : Susp C, z ∈ U₀ ∨ z ∈ U₁ := by
    intro z
    by_cases h : (suspHeight z : ℝ) < 3 / 4
    · exact Or.inl h
    · exact Or.inr (by change (1 / 4 : ℝ) < (suspHeight z : ℝ); linarith)
  let H₀full : Susp C × I → Susp C := fun p =>
    Quotient.liftOn p.1 (fun q : C × I => Quotient.mk (suspSetoid C) (q.1, plLower q.2 p.2))
      (fun q₁ q₂ h => by
        rcases h with rfl | ⟨h0, h0'⟩ | ⟨h1, h1'⟩
        · rfl
        · exact Quotient.sound (Or.inr (Or.inl ⟨by rw [h0, plLower_zero], by rw [h0', plLower_zero]⟩))
        · exact Quotient.sound (Or.inr (Or.inr ⟨by rw [h1, plLower_one], by rw [h1', plLower_one]⟩)))
  have hH₀_cont : Continuous H₀full := by
    refine isQuotientMap_quotient_mk'.continuous_lift_prod_left ?_
    exact continuous_quot_mk.comp
      (continuous_fst.fst.prodMk (continuous_plLower.comp (continuous_fst.snd.prodMk continuous_snd)))
  let H₁full : Susp C × I → Susp C := fun p =>
    Quotient.liftOn p.1 (fun q : C × I => Quotient.mk (suspSetoid C) (q.1, plUpper q.2 p.2))
      (fun q₁ q₂ h => by
        rcases h with rfl | ⟨h0, h0'⟩ | ⟨h1, h1'⟩
        · rfl
        · exact Quotient.sound (Or.inr (Or.inl ⟨by rw [h0, plUpper_zero], by rw [h0', plUpper_zero]⟩))
        · exact Quotient.sound (Or.inr (Or.inr ⟨by rw [h1, plUpper_one], by rw [h1', plUpper_one]⟩)))
  have hH₁_cont : Continuous H₁full := by
    refine isQuotientMap_quotient_mk'.continuous_lift_prod_left ?_
    exact continuous_quot_mk.comp
      (continuous_fst.fst.prodMk (continuous_plUpper.comp (continuous_fst.snd.prodMk continuous_snd)))
  refine ⟨U₀, U₁, hU₀_open, hU₁_open, hcov, ?_, ?_⟩
  · refine ⟨Quotient.mk (suspSetoid C) (c₀, 0), fun p => H₀full (p.1.val, p.2),
      hH₀_cont.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd), ?_, ?_⟩
    · rintro ⟨z, hz⟩
      refine Quotient.inductionOn z (fun ⟨c, t⟩ _ => ?_) hz
      change Quotient.mk (suspSetoid C) (c, plLower t 0) = Quotient.mk (suspSetoid C) (c, t)
      rw [plLower_at_zero]
    · rintro ⟨z, hz⟩
      refine Quotient.inductionOn z (fun ⟨c, t⟩ ht => ?_) hz
      change (t : ℝ) < 3 / 4 at ht
      change Quotient.mk (suspSetoid C) (c, plLower t 1) = Quotient.mk (suspSetoid C) (c₀, 0)
      rw [plLower_at_one (le_of_lt ht)]
      exact Quotient.sound (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · refine ⟨Quotient.mk (suspSetoid C) (c₀, 1), fun p => H₁full (p.1.val, p.2),
      hH₁_cont.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd), ?_, ?_⟩
    · rintro ⟨z, hz⟩
      refine Quotient.inductionOn z (fun ⟨c, t⟩ _ => ?_) hz
      change Quotient.mk (suspSetoid C) (c, plUpper t 0) = Quotient.mk (suspSetoid C) (c, t)
      rw [plUpper_at_zero]
    · rintro ⟨z, hz⟩
      refine Quotient.inductionOn z (fun ⟨c, t⟩ ht => ?_) hz
      change (1 / 4 : ℝ) < (t : ℝ) at ht
      change Quotient.mk (suspSetoid C) (c, plUpper t 1) = Quotient.mk (suspSetoid C) (c₀, 1)
      rw [plUpper_at_one (le_of_lt ht)]
      exact Quotient.sound (Or.inr (Or.inr ⟨rfl, rfl⟩))

/-! ### 5. Cohomological cup-product obstruction on `(ℂP^2)^{∧ n}` and non-degenerate `S^1` instance -/

private theorem part3_cp2_obstruction (n : ℕ) (_hn : 1 ≤ n) :
    (∀ f g h : (Fin n → Fin 2) → ℤ,
      cp2SmashCup (cp2SmashCup f g) h = cp2SmashCup f (cp2SmashCup g h)) ∧
    (∀ f g : (Fin n → Fin 2) → ℤ, cp2SmashCup f g = cp2SmashCup g f) ∧
    (∃ u : (Fin n → Fin 2) → ℤ, cp2SmashCup u u ≠ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f g h
    funext k
    by_cases hk : ∀ i : Fin n, k i = 1
    · simp [cp2SmashCup, hk]
      split_ifs <;> ring
    · simp [cp2SmashCup, hk]
  · intro f g
    funext k
    simp only [cp2SmashCup]
    split_ifs
    · exact Int.mul_comm _ _
    · rfl
  · refine ⟨fun _ => 1, ?_⟩
    intro hzero
    have h1 := congrFun hzero (fun _ : Fin n => (1 : Fin 2))
    simp [cp2SmashCup] at h1

private theorem part4_bool_nondegenerate (n : ℕ) (_hn : 1 ≤ n) :
    ∃ x : Fin n → (pointedSusp Bool false).carrier,
      ¬ (∃ i : Fin n, x i = (pointedSusp Bool false).base) := by
  refine ⟨fun _ => Quotient.mk (suspSetoid Bool) (false, 0), ?_⟩
  rintro ⟨_, hi⟩
  have hr := Quotient.exact hi
  rcases hr with heq | ⟨_, h1⟩ | ⟨h0, _⟩
  · exact absurd (congrArg Prod.snd heq) zero_ne_one
  · exact absurd h1 one_ne_zero
  · exact absurd h0 zero_ne_one

end OMA.S_mo_345233

theorem OMA.solution : type_of% @OMA.S_mo_345233.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Y _ _ _ y₀ n hn
    exact OMA.S_mo_345233.part1_suspension_cofibration Y y₀ n hn
  · exact OMA.S_mo_345233.part2_lsCatLeOne_susp
  · exact OMA.S_mo_345233.part3_cp2_obstruction
  · exact OMA.S_mo_345233.part4_bool_nondegenerate
