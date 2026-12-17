import OMAStatements.S_mo_369828
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Proof for MathOverflow 369828: Recognizing Vector Bundles

We prove `OMA.S_mo_369828.main` in full:
1. Continuity of fiberwise scalar multiplication and zero section for any
   `VectorBundle ℝ F E`, yielding a strong deformation retraction onto `B`,
   homotopy equivalence `Bundle.TotalSpace F E ≃ₕ B`, connectedness equivalence,
   and the Grabowski-Rotkiewicz multiplicative `(ℝ, *)`-action.
2. Non-compactness of `Bundle.TotalSpace F E` for any positive-rank (`Nontrivial F`)
   real vector bundle over a nonempty `T1Space` base `B`.
3. Converse Grabowski-Rotkiewicz idempotent splitting on any topological space `X`
   equipped with a continuous multiplicative `(ℝ, *)`-action.
4. Connectedness, Grabowski-Rotkiewicz monoid action, retraction onto `S¹`, and
   the nowhere-vanishing section dichotomy between the cylinder `CircleBase × ℝ`
   and the open Mobius strip `MobiusTotal` (proved via `intermediate_value_Icc`).
-/

namespace OMA.P_mo_369828

open OMA.S_mo_369828

private lemma connectedSpace_iff_of_retract_homotopy
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (g : Y → X) (H : unitInterval × X → X)
    (hf : Continuous f) (hg : Continuous g) (hH : Continuous H)
    (hfg : ∀ y, f (g y) = y)
    (hH0 : ∀ x, H (0, x) = g (f x))
    (hH1 : ∀ x, H (1, x) = x) :
    ConnectedSpace X ↔ ConnectedSpace Y := by
  constructor
  · intro hX
    have hsurj : Function.Surjective f := fun y => ⟨g y, hfg y⟩
    have hconn : IsConnected (Set.univ : Set Y) := by
      rw [← hsurj.range_eq, ← Set.image_univ]
      exact isConnected_univ.image f hf.continuousOn
    exact { isPreconnected_univ := hconn.isPreconnected,
            toNonempty := ⟨hconn.nonempty.some⟩ }
  · intro hY
    have hne : Nonempty X := ⟨g (Classical.arbitrary Y)⟩
    rw [connectedSpace_iff_clopen]
    refine ⟨hne, fun s hs => ?_⟩
    have hsY : IsClopen (g ⁻¹' s) := hs.preimage hg
    rcases (connectedSpace_iff_clopen.mp hY).2 (g ⁻¹' s) hsY with hEmpty | hUniv
    · left
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      let γ : unitInterval → X := fun t => H (t, x)
      have hγ : Continuous γ := hH.comp (continuous_id.prodMk continuous_const)
      have hcl : IsClopen (γ ⁻¹' s) := hs.preimage hγ
      rcases (connectedSpace_iff_clopen.mp (inferInstance : ConnectedSpace unitInterval)).2
          (γ ⁻¹' s) hcl with hE | hU
      · have h1 : (1 : unitInterval) ∈ γ ⁻¹' s := by
          show H (1, x) ∈ s
          rw [hH1]
          exact hx
        rw [hE] at h1
        exact h1
      · have h0 : (0 : unitInterval) ∈ γ ⁻¹' s := by
          rw [hU]
          trivial
        have hgfx : f x ∈ g ⁻¹' s := by
          show g (f x) ∈ s
          rw [← hH0 x]
          exact h0
        rw [hEmpty] at hgfx
        exact hgfx
    · right
      ext x
      simp only [Set.mem_univ, iff_true]
      let γ : unitInterval → X := fun t => H (t, x)
      have hγ : Continuous γ := hH.comp (continuous_id.prodMk continuous_const)
      have hcl : IsClopen (γ ⁻¹' s) := hs.preimage hγ
      rcases (connectedSpace_iff_clopen.mp (inferInstance : ConnectedSpace unitInterval)).2
          (γ ⁻¹' s) hcl with hE | hU
      · have h0 : (0 : unitInterval) ∈ γ ⁻¹' s := by
          show H (0, x) ∈ s
          rw [hH0]
          have hmem : f x ∈ g ⁻¹' s := by
            rw [hUniv]
            trivial
          exact hmem
        rw [hE] at h0
        exact False.elim h0
      · have h1 : (1 : unitInterval) ∈ γ ⁻¹' s := by
          rw [hU]
          trivial
        show x ∈ s
        rw [← hH1 x]
        exact h1

private lemma vectorBundle_continuous_smul
    {B : Type} {F : Type} {E : B → Type}
    [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
    [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle F E] [VectorBundle ℝ F E] :
    Continuous (fun q : ℝ × Bundle.TotalSpace F E =>
      (Bundle.TotalSpace.mk q.2.proj (q.1 • q.2.snd) : Bundle.TotalSpace F E)) := by
  rw [continuous_iff_continuousAt]
  intro ⟨r₀, x₀⟩
  let e := trivializationAt F E x₀.proj
  have hb₀ : x₀.proj ∈ e.baseSet := mem_baseSet_trivializationAt F E x₀.proj
  have hx₀ : x₀ ∈ e.source := e.mem_source.mpr hb₀
  let mid : ℝ × Bundle.TotalSpace F E → B × F :=
    fun q => ((e q.2).1, q.1 • (e q.2).2)
  let g : ℝ × Bundle.TotalSpace F E → Bundle.TotalSpace F E :=
    fun q => e.invFun (mid q)
  have hcont_g : ContinuousAt g (r₀, x₀) := by
    have he_at : ContinuousAt e x₀ := e.toOpenPartialHomeomorph.continuousAt hx₀
    have hmid : ContinuousAt mid (r₀, x₀) := by
      have h1 : ContinuousAt (fun q : ℝ × Bundle.TotalSpace F E => (e q.2).1) (r₀, x₀) :=
        continuousAt_fst.comp (he_at.comp continuousAt_snd)
      have h2 : ContinuousAt (fun q : ℝ × Bundle.TotalSpace F E => q.1 • (e q.2).2) (r₀, x₀) :=
        continuousAt_fst.smul (continuousAt_snd.comp (he_at.comp continuousAt_snd))
      exact h1.prodMk h2
    have hmem_tgt : mid (r₀, x₀) ∈ e.target := by
      have hproj0 : (e x₀).1 = x₀.proj := e.proj_toFun x₀ hx₀
      rw [e.mem_target]
      show (e x₀).1 ∈ e.baseSet
      rw [hproj0]
      exact hb₀
    have hinv_at : ContinuousAt e.invFun (mid (r₀, x₀)) :=
      e.toOpenPartialHomeomorph.symm.continuousAt hmem_tgt
    exact ContinuousAt.comp (f := mid) hinv_at hmid
  have heq : g =ᶠ[nhds (r₀, x₀)]
      (fun q : ℝ × Bundle.TotalSpace F E =>
        (Bundle.TotalSpace.mk q.2.proj (q.1 • q.2.snd) : Bundle.TotalSpace F E)) := by
    have hopen : IsOpen ((Set.univ : Set ℝ) ×ˢ e.source) := isOpen_univ.prod e.open_source
    have hmem : (r₀, x₀) ∈ (Set.univ : Set ℝ) ×ˢ e.source := ⟨trivial, hx₀⟩
    filter_upwards [hopen.mem_nhds hmem] with q hq
    rcases q with ⟨r, x⟩
    have hx : x ∈ e.source := hq.2
    have hbx : x.proj ∈ e.baseSet := e.mem_source.mp hx
    have hsrc_smul : (Bundle.TotalSpace.mk x.proj (r • x.snd) : Bundle.TotalSpace F E) ∈ e.source :=
      e.mem_source.mpr hbx
    have he_eq : e (Bundle.TotalSpace.mk x.proj (r • x.snd)) = ((e x).1, r • (e x).2) := by
      apply Prod.ext
      · exact (e.proj_toFun _ hsrc_smul).trans (e.proj_toFun x hx).symm
      · have hlin := (e.linear ℝ hbx).map_smul r x.snd
        simpa [Bundle.TotalSpace.mk] using hlin
    show e.invFun ((e x).1, r • (e x).2) = Bundle.TotalSpace.mk x.proj (r • x.snd)
    rw [← he_eq]
    exact e.toOpenPartialHomeomorph.left_inv hsrc_smul
  exact hcont_g.congr heq

private lemma vectorBundle_continuous_zeroSection
    {B : Type} {F : Type} {E : B → Type}
    [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
    [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle F E] [VectorBundle ℝ F E] :
    Continuous (Bundle.zeroSection F E) := by
  rw [continuous_iff_continuousAt]
  intro b₀
  let e := trivializationAt F E b₀
  have hb₀ : b₀ ∈ e.baseSet := mem_baseSet_trivializationAt F E b₀
  let pair0 : B → B × F := fun b => (b, (0 : F))
  let g : B → Bundle.TotalSpace F E := fun b => e.invFun (pair0 b)
  have hcont_g : ContinuousAt g b₀ := by
    have hmem_tgt : pair0 b₀ ∈ e.target := e.mem_target.mpr hb₀
    have hinv_at : ContinuousAt e.invFun (pair0 b₀) :=
      e.toOpenPartialHomeomorph.symm.continuousAt hmem_tgt
    have hpair : ContinuousAt pair0 b₀ :=
      continuousAt_id.prodMk continuousAt_const
    exact ContinuousAt.comp (f := pair0) hinv_at hpair
  have heq : g =ᶠ[nhds b₀] Bundle.zeroSection F E := by
    filter_upwards [e.open_baseSet.mem_nhds hb₀] with b hb
    have hsrc : Bundle.zeroSection F E b ∈ e.source := e.mem_source.mpr hb
    have he_eq : e (Bundle.zeroSection F E b) = (b, (0 : F)) := by
      apply Prod.ext
      · exact e.proj_toFun _ hsrc
      · exact (e.linear ℝ hb).map_zero
    show e.invFun (b, (0 : F)) = Bundle.zeroSection F E b
    rw [← he_eq]
    exact e.toOpenPartialHomeomorph.left_inv hsrc
  exact hcont_g.congr heq

private lemma vectorBundle_not_compact
    {B : Type} {F : Type} {E : B → Type}
    [TopologicalSpace B] [T1Space B] [Nonempty B]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Nontrivial F]
    [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
    [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle F E] [VectorBundle ℝ F E] :
    ¬ CompactSpace (Bundle.TotalSpace F E) := by
  intro hcomp
  obtain ⟨b⟩ := ‹Nonempty B›
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : F)
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
  let e := trivializationAt F E b
  have hb : b ∈ e.baseSet := mem_baseSet_trivializationAt F E b
  let S : Set (Bundle.TotalSpace F E) := Bundle.TotalSpace.proj ⁻¹' {b}
  have hS_closed : IsClosed S := isClosed_singleton.preimage (FiberBundle.continuous_proj F E)
  have hS_comp : IsCompact S := hS_closed.isCompact
  have hS_sub : S ⊆ e.source := by
    intro x hx
    exact e.mem_source.mpr (by simpa [S] using hx ▸ hb)
  have hf_cont : ContinuousOn (fun x : Bundle.TotalSpace F E => ‖(e x).2‖) S :=
    ((continuous_norm.comp continuous_snd).comp_continuousOn
      (e.toOpenPartialHomeomorph.continuousOn.mono hS_sub))
  have himg_comp : IsCompact ((fun x : Bundle.TotalSpace F E => ‖(e x).2‖) '' S) :=
    hS_comp.image_of_continuousOn hf_cont
  obtain ⟨M, hM⟩ := himg_comp.bddAbove
  let t : ℝ := (max M 0 + 1) / ‖v₀‖
  have ht_nonneg : 0 ≤ t := by
    apply div_nonneg
    · linarith [le_max_right M 0]
    · exact le_of_lt hv₀_pos
  have hmem_tgt : (b, t • v₀) ∈ e.target := e.mem_target.mpr hb
  let xt : Bundle.TotalSpace F E := e.invFun (b, t • v₀)
  have hxt_src : xt ∈ e.source := e.toOpenPartialHomeomorph.map_target hmem_tgt
  have hxt_eq : e xt = (b, t • v₀) := e.toOpenPartialHomeomorph.right_inv hmem_tgt
  have hxt_S : xt ∈ S := by
    show xt.proj = b
    rw [← e.proj_toFun xt hxt_src]
    change (e xt).1 = b
    rw [hxt_eq]
  have hbound : ‖(e xt).2‖ ≤ M := hM ⟨xt, hxt_S, rfl⟩
  have hval : ‖(e xt).2‖ = max M 0 + 1 := by
    rw [hxt_eq, norm_smul, Real.norm_of_nonneg ht_nonneg]
    dsimp [t]
    field_simp [ne_of_gt hv₀_pos]
  linarith [le_max_left M 0]

private lemma monoid_action_splitting
    {X : Type} [TopologicalSpace X] (μ : ℝ × X → X)
    (hμ : Continuous μ)
    (h1 : ∀ x, μ (1, x) = x)
    (hmul : ∀ s t x, μ (s, μ (t, x)) = μ (s * t, x)) :
    let p : X → X := fun x => μ (0, x)
    Continuous p ∧
    (∀ x, p (p x) = p x) ∧
    Nonempty (ContinuousMap.HomotopyEquiv X (Set.range p)) ∧
    (ConnectedSpace X ↔ ConnectedSpace (Set.range p)) := by
  intro p
  have hp_cont : Continuous p := hμ.comp (continuous_const.prodMk continuous_id)
  have hp_idem : ∀ x, p (p x) = p x := fun x => by
    show μ (0, μ (0, x)) = μ (0, x)
    rw [hmul, zero_mul]
  let toF : C(X, Set.range p) :=
    ⟨fun x => ⟨p x, ⟨x, rfl⟩⟩, hp_cont.subtype_mk _⟩
  let invF : C(Set.range p, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hH_cont : Continuous (fun q : unitInterval × X => μ ((q.1 : ℝ), q.2)) :=
    hμ.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  let hLeft : (invF.comp toF).Homotopy (ContinuousMap.id X) :=
    { toFun := fun q => μ ((q.1 : ℝ), q.2)
      continuous_toFun := hH_cont
      map_zero_left := fun _ => rfl
      map_one_left := fun x => h1 x }
  have hRight_eq : toF.comp invF = ContinuousMap.id (Set.range p) := by
    ext ⟨y, x, rfl⟩
    exact hp_idem x
  let heq : ContinuousMap.HomotopyEquiv X (Set.range p) :=
    { toFun := toF
      invFun := invF
      left_inv := ⟨hLeft⟩
      right_inv := by rw [hRight_eq] }
  have hconn : ConnectedSpace X ↔ ConnectedSpace (Set.range p) :=
    connectedSpace_iff_of_retract_homotopy toF invF
      (fun q => μ ((q.1 : ℝ), q.2))
      toF.continuous invF.continuous hH_cont
      (fun ⟨y, x, hy⟩ => Subtype.ext (by subst hy; exact hp_idem x))
      (fun _ => rfl)
      (fun x => h1 x)
  exact ⟨hp_cont, hp_idem, ⟨heq⟩, hconn⟩

private lemma isOpenQuotientMap_mobius :
    IsOpenQuotientMap (Quotient.mk mobiusSetoid) := by
  refine ⟨Quotient.mk_surjective, continuous_quot_mk, ?_⟩
  intro U hU
  rw [isOpen_coinduced]
  have hpre : (Quotient.mk mobiusSetoid) ⁻¹' ((Quotient.mk mobiusSetoid) '' U) =
      ⋃ k : ℤ, (fun p : ℝ × ℝ => (p.1 + (k : ℝ), (-1 : ℝ) ^ k * p.2)) ⁻¹' U := by
    ext p
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨q, hqU, hqp⟩
      obtain ⟨k, h1, h2⟩ := Quotient.exact hqp
      refine ⟨-k, ?_⟩
      have hq_eq : (p.1 + ((-k : ℤ) : ℝ), (-1 : ℝ) ^ (-k) * p.2) = q := by
        apply Prod.ext
        · rw [h1]; push_cast; ring
        · rw [h2, ← mul_assoc, ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
          simp
      show (p.1 + ((-k : ℤ) : ℝ), (-1 : ℝ) ^ (-k) * p.2) ∈ U
      rwa [hq_eq]
    · rintro ⟨k, hkU⟩
      refine ⟨(p.1 + (k : ℝ), (-1 : ℝ) ^ k * p.2), hkU, Quotient.sound ?_⟩
      refine ⟨-k, by push_cast; ring, ?_⟩
      rw [← mul_assoc, ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
      simp
  change IsOpen ((Quotient.mk mobiusSetoid) ⁻¹' ((Quotient.mk mobiusSetoid) '' U))
  rw [hpre]
  apply isOpen_iUnion
  intro k
  exact hU.preimage ((continuous_fst.add continuous_const).prodMk
    (continuous_const.mul continuous_snd))

private lemma continuous_mobiusScale : Continuous mobiusScale := by
  have hqm : Topology.IsQuotientMap (Prod.map (id : ℝ → ℝ) (Quotient.mk mobiusSetoid)) :=
    (IsOpenQuotientMap.id.prodMap isOpenQuotientMap_mobius).isQuotientMap
  rw [hqm.continuous_iff]
  have hcomp : mobiusScale ∘ Prod.map id (Quotient.mk mobiusSetoid) =
      fun q : ℝ × ℝ × ℝ => Quotient.mk mobiusSetoid (q.2.1, q.1 * q.2.2) := by
    ext ⟨r, t, v⟩
    rfl
  rw [hcomp]
  exact continuous_quot_mk.comp
    ((continuous_fst.comp continuous_snd).prodMk
      (continuous_fst.mul (continuous_snd.comp continuous_snd)))

private noncomputable def mobiusEmbed : MobiusTotal → ℝ × ℝ :=
  Quotient.lift
    (fun p : ℝ × ℝ => (p.2 * Real.cos (Real.pi * p.1), p.2 * Real.sin (Real.pi * p.1)))
    (by
      intro p₁ p₂ ⟨k, h1, h2⟩
      have harg : Real.pi * p₂.1 = Real.pi * p₁.1 + (k : ℝ) * Real.pi := by
        rw [h1]; ring
      have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
        rw [← mul_zpow]
        norm_num
      apply Prod.ext
      · dsimp only
        rw [h2, harg, Real.cos_add_int_mul_pi]
        calc p₁.2 * Real.cos (Real.pi * p₁.1)
            = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * (p₁.2 * Real.cos (Real.pi * p₁.1)) := by
                rw [hsq, one_mul]
          _ = (-1 : ℝ) ^ k * p₁.2 * ((-1 : ℝ) ^ k * Real.cos (Real.pi * p₁.1)) := by ring
      · dsimp only
        rw [h2, harg, Real.sin_add_int_mul_pi]
        calc p₁.2 * Real.sin (Real.pi * p₁.1)
            = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * (p₁.2 * Real.sin (Real.pi * p₁.1)) := by
                rw [hsq, one_mul]
          _ = (-1 : ℝ) ^ k * p₁.2 * ((-1 : ℝ) ^ k * Real.sin (Real.pi * p₁.1)) := by ring)

private lemma mobius_section_vanishes
    (σ : CircleBase → MobiusTotal)
    (hσ : Continuous σ)
    (hsec : ∀ b, mobiusProj (σ b) = b) :
    ∃ b, σ b = mobiusZero b := by
  have hEmbed_cont : Continuous mobiusEmbed := by
    rw [(isQuotientMap_quotient_mk' (s := mobiusSetoid)).continuous_iff]
    exact (continuous_snd.mul (Real.continuous_cos.comp (continuous_const.mul continuous_fst))).prodMk
      (continuous_snd.mul (Real.continuous_sin.comp (continuous_const.mul continuous_fst)))
  let g : ℝ → ℝ := fun t =>
    (mobiusEmbed (σ (Quotient.mk circleSetoid t))).1 * Real.cos (Real.pi * t) +
    (mobiusEmbed (σ (Quotient.mk circleSetoid t))).2 * Real.sin (Real.pi * t)
  have hg_cont : Continuous g := by
    have hγ : Continuous (fun t : ℝ => mobiusEmbed (σ (Quotient.mk circleSetoid t))) :=
      hEmbed_cont.comp (hσ.comp continuous_quot_mk)
    exact ((continuous_fst.comp hγ).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).add
      ((continuous_snd.comp hγ).mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
  have hlift : ∀ t : ℝ, σ (Quotient.mk circleSetoid t) = Quotient.mk mobiusSetoid (t, g t) := by
    intro t
    obtain ⟨⟨s, w⟩, hsw⟩ := Quotient.exists_rep (σ (Quotient.mk circleSetoid t))
    have hproj : Quotient.mk circleSetoid s = Quotient.mk circleSetoid t := by
      have h := hsec (Quotient.mk circleSetoid t)
      rw [← hsw] at h
      exact h
    obtain ⟨k, hk⟩ := Quotient.exact hproj
    have hrep : σ (Quotient.mk circleSetoid t) =
        Quotient.mk mobiusSetoid (t, (-1 : ℝ) ^ k * w) := by
      rw [← hsw]
      exact Quotient.sound ⟨k, hk, rfl⟩
    have hgt : g t = (-1 : ℝ) ^ k * w := by
      dsimp only [g]
      rw [hrep]
      change ((-1 : ℝ) ^ k * w * Real.cos (Real.pi * t)) * Real.cos (Real.pi * t) +
        ((-1 : ℝ) ^ k * w * Real.sin (Real.pi * t)) * Real.sin (Real.pi * t) = (-1 : ℝ) ^ k * w
      calc ((-1 : ℝ) ^ k * w * Real.cos (Real.pi * t)) * Real.cos (Real.pi * t) +
            ((-1 : ℝ) ^ k * w * Real.sin (Real.pi * t)) * Real.sin (Real.pi * t)
          = (-1 : ℝ) ^ k * w * (Real.cos (Real.pi * t) ^ 2 + Real.sin (Real.pi * t) ^ 2) := by ring
        _ = (-1 : ℝ) ^ k * w := by rw [Real.cos_sq_add_sin_sq, mul_one]
    rw [hgt]
    exact hrep
  have h10 : Quotient.mk circleSetoid (1 : ℝ) = Quotient.mk circleSetoid (0 : ℝ) :=
    Quotient.sound ⟨-1, by push_cast; ring⟩
  have hRel : mobiusSetoid.r (1, g 1) (0, g 0) := by
    apply Quotient.exact
    rw [← hlift 1, ← hlift 0, h10]
  obtain ⟨k, hk1, hk2⟩ := hRel
  have hk_eq : k = -1 := by
    have hcast : (k : ℝ) = (-1 : ℤ) := by
      push_cast
      linarith
    exact Int.cast_injective hcast
  have hg_opp : g 0 = - g 1 := by
    dsimp only at hk2
    rw [hk2, hk_eq]
    norm_num
  have hzero : ∃ t ∈ Set.Icc (0 : ℝ) 1, g t = 0 := by
    by_cases hle : g 0 ≤ g 1
    · have hmem : (0 : ℝ) ∈ Set.Icc (g 0) (g 1) := ⟨by linarith, by linarith⟩
      exact intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hg_cont.continuousOn hmem
    · have hmem : (0 : ℝ) ∈ Set.Icc (g 1) (g 0) := ⟨by linarith, by linarith⟩
      exact intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hg_cont.continuousOn hmem
  obtain ⟨t₀, _, ht₀⟩ := hzero
  refine ⟨Quotient.mk circleSetoid t₀, ?_⟩
  rw [hlift t₀, ht₀]
  rfl

private theorem main_proof :
    (∀ {B : Type} {F : Type} {E : B → Type}
        [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
        [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
        [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
        [FiberBundle F E] [VectorBundle ℝ F E],
      Continuous (Bundle.zeroSection F E) ∧
      Nonempty (ContinuousMap.HomotopyEquiv (Bundle.TotalSpace F E) B) ∧
      (ConnectedSpace (Bundle.TotalSpace F E) ↔ ConnectedSpace B) ∧
      (let μ : ℝ × Bundle.TotalSpace F E → Bundle.TotalSpace F E :=
        fun q => Bundle.TotalSpace.mk q.2.proj (q.1 • q.2.snd)
       Continuous μ ∧
       (∀ x, μ (1, x) = x) ∧
       (∀ s t x, μ (s, μ (t, x)) = μ (s * t, x)) ∧
       Set.range (fun x => μ (0, x)) = Set.range (Bundle.zeroSection F E))) ∧
    (∀ {B : Type} {F : Type} {E : B → Type}
        [TopologicalSpace B] [T1Space B] [Nonempty B]
        [NormedAddCommGroup F] [NormedSpace ℝ F] [Nontrivial F]
        [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
        [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
        [FiberBundle F E] [VectorBundle ℝ F E],
      ¬ CompactSpace (Bundle.TotalSpace F E)) ∧
    (∀ {X : Type} [TopologicalSpace X] (μ : ℝ × X → X),
      Continuous μ →
      (∀ x, μ (1, x) = x) →
      (∀ s t x, μ (s, μ (t, x)) = μ (s * t, x)) →
      let p : X → X := fun x => μ (0, x)
      Continuous p ∧
      (∀ x, p (p x) = p x) ∧
      Nonempty (ContinuousMap.HomotopyEquiv X (Set.range p)) ∧
      (ConnectedSpace X ↔ ConnectedSpace (Set.range p))) ∧
    (ConnectedSpace (CircleBase × ℝ) ∧
     ConnectedSpace MobiusTotal ∧
     Continuous mobiusProj ∧
     Continuous mobiusZero ∧
     (∀ b, mobiusProj (mobiusZero b) = b) ∧
     Continuous mobiusScale ∧
     (∀ x, mobiusScale (1, x) = x) ∧
     (∀ s t x, mobiusScale (s, mobiusScale (t, x)) = mobiusScale (s * t, x)) ∧
     Nonempty (Set.range (fun x => mobiusScale (0, x)) ≃ₜ CircleBase) ∧
     (∃ σ : CircleBase → CircleBase × ℝ,
       Continuous σ ∧ (∀ b, (σ b).1 = b) ∧ (∀ b, (σ b).2 ≠ 0)) ∧
     (∀ σ : CircleBase → MobiusTotal,
       Continuous σ → (∀ b, mobiusProj (σ b) = b) → ∃ b, σ b = mobiusZero b)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro B F E _ _ _ _ _ _ _ _ _
    have hzero : Continuous (Bundle.zeroSection F E) := vectorBundle_continuous_zeroSection
    have hproj : Continuous (Bundle.TotalSpace.proj : Bundle.TotalSpace F E → B) :=
      FiberBundle.continuous_proj F E
    have hμ : Continuous (fun q : ℝ × Bundle.TotalSpace F E =>
        (Bundle.TotalSpace.mk q.2.proj (q.1 • q.2.snd) : Bundle.TotalSpace F E)) :=
      vectorBundle_continuous_smul
    have hH : Continuous (fun q : unitInterval × Bundle.TotalSpace F E =>
        (Bundle.TotalSpace.mk q.2.proj ((q.1 : ℝ) • q.2.snd) : Bundle.TotalSpace F E)) :=
      hμ.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    let toF : C(Bundle.TotalSpace F E, B) := ⟨Bundle.TotalSpace.proj, hproj⟩
    let invF : C(B, Bundle.TotalSpace F E) := ⟨Bundle.zeroSection F E, hzero⟩
    let hLeft : (invF.comp toF).Homotopy (ContinuousMap.id (Bundle.TotalSpace F E)) :=
      { toFun := fun q => Bundle.TotalSpace.mk q.2.proj ((q.1 : ℝ) • q.2.snd)
        continuous_toFun := hH
        map_zero_left := fun x => by
          show Bundle.TotalSpace.mk x.proj ((0 : ℝ) • x.snd) = Bundle.zeroSection F E x.proj
          simp [Bundle.zeroSection]
        map_one_left := fun x => by
          show Bundle.TotalSpace.mk x.proj ((1 : ℝ) • x.snd) = x
          cases x
          simp }
    have hRight_eq : toF.comp invF = ContinuousMap.id B := by
      ext b
      rfl
    let heq : ContinuousMap.HomotopyEquiv (Bundle.TotalSpace F E) B :=
      { toFun := toF
        invFun := invF
        left_inv := ⟨hLeft⟩
        right_inv := by rw [hRight_eq] }
    have hconn : ConnectedSpace (Bundle.TotalSpace F E) ↔ ConnectedSpace B :=
      connectedSpace_iff_of_retract_homotopy toF invF
        (fun q => Bundle.TotalSpace.mk q.2.proj ((q.1 : ℝ) • q.2.snd))
        hproj hzero hH
        (fun _ => rfl)
        (fun x => by
          show Bundle.TotalSpace.mk x.proj ((0 : ℝ) • x.snd) = Bundle.zeroSection F E x.proj
          simp [Bundle.zeroSection])
        (fun x => by
          show Bundle.TotalSpace.mk x.proj ((1 : ℝ) • x.snd) = x
          cases x
          simp)
    refine ⟨hzero, ⟨heq⟩, hconn, hμ, ?_, ?_, ?_⟩
    · intro x
      cases x
      simp
    · intro s t x
      simp [mul_smul]
    · ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact ⟨y.proj, by simp [Bundle.zeroSection]⟩
      · rintro ⟨b, rfl⟩
        exact ⟨Bundle.zeroSection F E b, by
          show Bundle.TotalSpace.mk b ((0 : ℝ) • (0 : E b)) = Bundle.TotalSpace.mk b 0
          rw [smul_zero]⟩
  · intro B F E _ _ _ _ _ _ _ _ _ _ _ _
    exact vectorBundle_not_compact
  · intro X _ μ hμ h1 hmul
    exact monoid_action_splitting μ hμ h1 hmul
  · have hCircle_conn : ConnectedSpace CircleBase := by
      have hconn : IsConnected (Set.univ : Set CircleBase) := by
        rw [← Quotient.mk_surjective.range_eq, ← Set.image_univ]
        exact isConnected_univ.image _ continuous_quot_mk.continuousOn
      exact { isPreconnected_univ := hconn.isPreconnected,
              toNonempty := ⟨hconn.nonempty.some⟩ }
    have hCyl_conn : ConnectedSpace (CircleBase × ℝ) := inferInstance
    have hMob_conn : ConnectedSpace MobiusTotal := by
      have hconn : IsConnected (Set.univ : Set MobiusTotal) := by
        rw [← Quotient.mk_surjective.range_eq, ← Set.image_univ]
        exact isConnected_univ.image _ continuous_quot_mk.continuousOn
      exact { isPreconnected_univ := hconn.isPreconnected,
              toNonempty := ⟨hconn.nonempty.some⟩ }
    have hProj_cont : Continuous mobiusProj :=
      (isQuotientMap_quotient_mk' (s := mobiusSetoid)).continuous_iff.mpr
        (continuous_quot_mk.comp continuous_fst)
    have hZero_cont : Continuous mobiusZero :=
      (isQuotientMap_quotient_mk' (s := circleSetoid)).continuous_iff.mpr
        (continuous_quot_mk.comp (continuous_id.prodMk continuous_const))
    have hProj_Zero : ∀ b, mobiusProj (mobiusZero b) = b := by
      intro b
      refine Quotient.inductionOn b (fun _ => rfl)
    have hScale_cont : Continuous mobiusScale := continuous_mobiusScale
    have hScale_one : ∀ x, mobiusScale (1, x) = x := by
      intro x
      refine Quotient.inductionOn x (fun ⟨t, v⟩ => ?_)
      change Quotient.mk mobiusSetoid (t, 1 * v) = Quotient.mk mobiusSetoid (t, v)
      rw [one_mul]
    have hScale_mul : ∀ s t x,
        mobiusScale (s, mobiusScale (t, x)) = mobiusScale (s * t, x) := by
      intro s t x
      refine Quotient.inductionOn x (fun ⟨u, v⟩ => ?_)
      change Quotient.mk mobiusSetoid (u, s * (t * v)) = Quotient.mk mobiusSetoid (u, (s * t) * v)
      rw [mul_assoc]
    have hHomeo : Set.range (fun x => mobiusScale (0, x)) ≃ₜ CircleBase :=
      { toFun := fun y => mobiusProj y.1
        invFun := fun b =>
          ⟨mobiusZero b, ⟨mobiusZero b, by
            refine Quotient.inductionOn b (fun t => ?_)
            change Quotient.mk mobiusSetoid (t, 0 * 0) = Quotient.mk mobiusSetoid (t, 0)
            rw [zero_mul]⟩⟩
        left_inv := fun ⟨y, x, hx⟩ => by
          apply Subtype.ext
          subst hx
          refine Quotient.inductionOn x (fun ⟨t, v⟩ => ?_)
          change Quotient.mk mobiusSetoid (t, 0) = Quotient.mk mobiusSetoid (t, 0 * v)
          rw [zero_mul]
        right_inv := fun b => hProj_Zero b
        continuous_toFun := hProj_cont.comp continuous_subtype_val
        continuous_invFun := hZero_cont.subtype_mk _ }
    refine ⟨hCyl_conn, hMob_conn, hProj_cont, hZero_cont, hProj_Zero,
      hScale_cont, hScale_one, hScale_mul, ⟨hHomeo⟩, ?_, ?_⟩
    · exact ⟨fun b => (b, (1 : ℝ)), continuous_id.prodMk continuous_const,
        fun _ => rfl, fun _ => one_ne_zero⟩
    · exact mobius_section_vanishes

end OMA.P_mo_369828

theorem OMA.solution : type_of% @OMA.S_mo_369828.main :=
  OMA.P_mo_369828.main_proof
