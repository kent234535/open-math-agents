import OMAStatements.S_mo_439942

open Filter
open scoped Topology InnerProductSpace
open Finset
open Classical (choose choose_spec)

private lemma quad_eq_norm_sq {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (kx : X → H) (s : Finset X) (c : X → ℝ) :
    ∑ x ∈ s, ∑ y ∈ s, c x * c y * inner ℝ (kx x) (kx y) =
      ‖∑ x ∈ s, c x • kx x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine sum_congr rfl fun x _ => ?_
  rw [inner_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [inner_smul_left, inner_smul_right]
  simp [mul_assoc]

private lemma exists_preimage_of_adjoint_bound {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (T : H₁ →L[ℝ] H₂) (g : H₂) (D : ℝ) (hD : 0 ≤ D)
    (hbd : ∀ h : H₂, |inner ℝ g h| ≤ D * ‖T.adjoint h‖) :
    ∃ f : H₁, T f = g ∧ ‖f‖ ≤ D := by
  let S₀ : Submodule ℝ H₁ := LinearMap.range T.adjoint.toLinearMap
  have hwd : ∀ {h₁ h₂ : H₂}, T.adjoint h₁ = T.adjoint h₂ → inner ℝ g h₁ = inner ℝ g h₂ := by
    intro h₁ h₂ heq
    have h0 : T.adjoint (h₁ - h₂) = 0 := by rw [map_sub, heq, sub_self]
    have hle := hbd (h₁ - h₂)
    rw [h0, norm_zero, mul_zero] at hle
    have : inner ℝ g (h₁ - h₂) = 0 := abs_nonpos_iff.mp hle
    rw [inner_sub_right] at this
    linarith
  let L₀_lin : S₀ →ₗ[ℝ] ℝ :=
    { toFun := fun y => inner ℝ g (choose y.2)
      map_add' := fun y₁ y₂ => by
        have h1 : T.adjoint (choose y₁.2) = y₁.1 := choose_spec y₁.2
        have h2 : T.adjoint (choose y₂.2) = y₂.1 := choose_spec y₂.2
        have h12 : T.adjoint (choose (y₁ + y₂).2) = (y₁ + y₂).1 :=
          choose_spec (y₁ + y₂).2
        have heq : T.adjoint (choose (y₁ + y₂).2) =
            T.adjoint (choose y₁.2 + choose y₂.2) := by
          rw [map_add, h1, h2, h12]; rfl
        rw [hwd heq, inner_add_right]
      map_smul' := fun a y => by
        have h1 : T.adjoint (choose y.2) = y.1 := choose_spec y.2
        have h2 : T.adjoint (choose (a • y).2) = (a • y).1 :=
          choose_spec (a • y).2
        have heq : T.adjoint (choose (a • y).2) =
            T.adjoint (a • choose y.2) := by
          rw [map_smul, h1, h2]; rfl
        rw [hwd heq, inner_smul_right, RingHom.id_apply, smul_eq_mul] }
  let L₀ : StrongDual ℝ S₀ := L₀_lin.mkContinuous D fun y => by
    have hspec : T.adjoint (choose y.2) = y.1 := choose_spec y.2
    rw [Real.norm_eq_abs]
    have := hbd (choose y.2)
    simpa [L₀_lin, hspec] using this
  have hL₀_norm : ‖L₀‖ ≤ D := LinearMap.mkContinuous_norm_le L₀_lin hD _
  obtain ⟨L, hL_ext, hL_norm⟩ := exists_extension_norm_eq S₀ L₀
  let f : H₁ := (InnerProductSpace.toDual ℝ H₁).symm L
  refine ⟨f, ?_, ?_⟩
  · apply ext_inner_right ℝ
    intro h
    rw [← ContinuousLinearMap.adjoint_inner_right]
    have hfL : inner ℝ f (T.adjoint h) = L (T.adjoint h) := by
      change (InnerProductSpace.toDual ℝ H₁ f) (T.adjoint h) = L (T.adjoint h)
      simp [f]
    rw [hfL]
    let y : S₀ := ⟨T.adjoint h, ⟨h, rfl⟩⟩
    have hLy : L y.1 = L₀ y := hL_ext y
    have hspec : T.adjoint (choose y.2) = T.adjoint h := choose_spec y.2
    rw [hLy]
    exact hwd hspec
  · have hfn : ‖f‖ = ‖L‖ := (InnerProductSpace.toDual ℝ H₁).symm.norm_map L
    rw [hfn, hL_norm]
    exact hL₀_norm

private lemma dense_span_kx {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (eval : H →ₗ[ℝ] (X → ℝ)) (hinj : Function.Injective eval)
    (kx : X → H) (hrep : ∀ (x : X) (g : H), inner ℝ g (kx x) = eval g x) :
    (Submodule.span ℝ (Set.range kx)).topologicalClosure = ⊤ := by
  rw [← Submodule.orthogonal_eq_bot_iff]
  rw [Submodule.eq_bot_iff]
  intro g hg
  have hev : eval g = 0 := by
    ext x
    rw [← hrep x g]
    have hx : kx x ∈ (Submodule.span ℝ (Set.range kx)).topologicalClosure :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨x, rfl⟩)
    rw [real_inner_comm]
    exact hg (kx x) hx
  exact hinj (hev.trans (map_zero eval).symm)

private lemma norm_le_of_span_bound {X H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (eval₂ : H₂ →ₗ[ℝ] (X → ℝ)) (hinj₂ : Function.Injective eval₂)
    (kx₂ : X → H₂) (hrep₂ : ∀ (x : X) (g : H₂), inner ℝ g (kx₂ x) = eval₂ g x)
    (A : H₂ →L[ℝ] H₂) (B : H₂ →L[ℝ] H₁) (C : ℝ)
    (hfin : ∀ (s : Finset X) (c : X → ℝ),
      ‖A (∑ x ∈ s, c x • kx₂ x)‖ ≤ C * ‖B (∑ x ∈ s, c x • kx₂ x)‖) :
    ∀ g : H₂, ‖A g‖ ≤ C * ‖B g‖ := by
  let S : Set H₂ := {g : H₂ | ‖A g‖ ≤ C * ‖B g‖}
  have hS_closed : IsClosed S :=
    isClosed_le (continuous_norm.comp A.continuous)
      (continuous_const.mul (continuous_norm.comp B.continuous))
  have hspan_sub : (Submodule.span ℝ (Set.range kx₂) : Set H₂) ⊆ S := by
    intro g hg
    change g ∈ Submodule.span ℝ (Set.range kx₂) at hg
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hg
    obtain ⟨c, hc⟩ := hg
    have hsum : ∑ x ∈ c.support, c x • kx₂ x = g := hc
    rw [← hsum]
    exact hfin c.support c
  have hcl : ((Submodule.span ℝ (Set.range kx₂)).topologicalClosure : Set H₂) ⊆ S :=
    closure_minimal hspan_sub hS_closed
  have htop := dense_span_kx eval₂ hinj₂ kx₂ hrep₂
  intro g
  apply hcl
  rw [htop]
  trivial

theorem OMA.solution : type_of% @OMA.S_mo_439942.main := by
  intro X H₁ H₂ _ _ _ _ _ _ eval₁ hinj₁ kx₁ hrep₁ eval₂ hinj₂ kx₂ hrep₂ hsub
  dsimp only
  -- Step 1: Construct bounded linear inclusion ιC via Closed Graph Theorem
  let ι_lin : H₁ →ₗ[ℝ] H₂ :=
    { toFun := fun f => choose (hsub f)
      map_add' := fun f₁ f₂ => by
        apply hinj₂
        have h12 := choose_spec (hsub (f₁ + f₂))
        have h1 := choose_spec (hsub f₁)
        have h2 := choose_spec (hsub f₂)
        rw [h12, map_add, map_add, h1, h2]
      map_smul' := fun a f => by
        apply hinj₂
        have haf := choose_spec (hsub (a • f))
        have hf := choose_spec (hsub f)
        rw [haf, RingHom.id_apply, map_smul, map_smul, hf] }
  have hι_eval : ∀ f : H₁, eval₂ (ι_lin f) = eval₁ f := fun f => choose_spec (hsub f)
  have hι_cont : Continuous ι_lin := by
    refine ι_lin.continuous_of_seq_closed_graph fun u x y hu hTu => ?_
    apply hinj₂
    ext z
    rw [hι_eval x, ← hrep₂ z y, ← hrep₁ z x]
    have h1 : Tendsto (fun n => inner ℝ (ι_lin (u n)) (kx₂ z)) atTop (𝓝 (inner ℝ y (kx₂ z))) :=
      (Continuous.inner continuous_id continuous_const).continuousAt.tendsto.comp hTu
    have h2 : Tendsto (fun n => inner ℝ (u n) (kx₁ z)) atTop (𝓝 (inner ℝ x (kx₁ z))) :=
      (Continuous.inner continuous_id continuous_const).continuousAt.tendsto.comp hu
    have heq : (fun n => inner ℝ (ι_lin (u n)) (kx₂ z)) = (fun n => inner ℝ (u n) (kx₁ z)) := by
      ext n
      rw [hrep₂ z (ι_lin (u n)), hι_eval (u n), hrep₁ z (u n)]
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  let ιC : H₁ →L[ℝ] H₂ := ⟨ι_lin, hι_cont⟩
  have hιC_eval : ∀ f : H₁, eval₂ (ιC f) = eval₁ f := hι_eval
  have hιC_inj : Function.Injective ιC := fun f₁ f₂ h =>
    hinj₁ (by rw [← hιC_eval f₁, ← hιC_eval f₂, h])
  have hadj_kx : ∀ x : X, ιC.adjoint (kx₂ x) = kx₁ x := fun x => by
    apply ext_inner_left ℝ
    intro f
    rw [ContinuousLinearMap.adjoint_inner_right, hrep₂ x (ιC f), hιC_eval f, hrep₁ x f]
  have hadj_sum : ∀ (s : Finset X) (c : X → ℝ),
      ιC.adjoint (∑ x ∈ s, c x • kx₂ x) = ∑ x ∈ s, c x • kx₁ x := fun s c => by
    simp [map_sum, map_smul, hadj_kx]
  have hk₁_eq : ∀ x y : X, eval₁ (kx₁ x) y = inner ℝ (kx₁ x) (kx₁ y) := fun x y =>
    (hrep₁ y (kx₁ x)).symm
  have hk₂_eq : ∀ x y : X, eval₂ (kx₂ x) y = inner ℝ (kx₂ x) (kx₂ y) := fun x y =>
    (hrep₂ y (kx₂ x)).symm
  have fromPSD (C : ℝ) (hC : 0 ≤ C)
      (hpsd : OMA.S_mo_439942.IsKernelPSD (fun x y => C ^ 2 * eval₁ (kx₁ x) y - eval₂ (kx₂ x) y)) :
      Set.range eval₂ = Set.range eval₁ ∧ ∀ f : H₁, ‖f‖ ≤ C * ‖ιC f‖ := by
    have hfin : ∀ (s : Finset X) (c : X → ℝ),
        ‖ContinuousLinearMap.id ℝ H₂ (∑ x ∈ s, c x • kx₂ x)‖ ≤
          C * ‖ιC.adjoint (∑ x ∈ s, c x • kx₂ x)‖ := fun s c => by
      have h0 := hpsd s c
      have hsplit : ∑ x ∈ s, ∑ y ∈ s, c x * c y * (C ^ 2 * eval₁ (kx₁ x) y - eval₂ (kx₂ x) y) =
          C ^ 2 * (∑ x ∈ s, ∑ y ∈ s, c x * c y * inner ℝ (kx₁ x) (kx₁ y)) -
          (∑ x ∈ s, ∑ y ∈ s, c x * c y * inner ℝ (kx₂ x) (kx₂ y)) := by
        simp_rw [hk₁_eq, hk₂_eq, mul_sub, sum_sub_distrib, mul_sum]
        congr 1
        refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
      rw [hsplit, quad_eq_norm_sq kx₁, quad_eq_norm_sq kx₂, ← hadj_sum] at h0
      have hsq : ‖∑ x ∈ s, c x • kx₂ x‖ ^ 2 ≤ (C * ‖ιC.adjoint (∑ x ∈ s, c x • kx₂ x)‖) ^ 2 := by
        nlinarith
      exact le_of_sq_le_sq hsq (mul_nonneg hC (norm_nonneg _))
    have hall : ∀ g : H₂, ‖g‖ ≤ C * ‖ιC.adjoint g‖ :=
      norm_le_of_span_bound eval₂ hinj₂ kx₂ hrep₂ (ContinuousLinearMap.id ℝ H₂) ιC.adjoint C hfin
    have hpre : ∀ g : H₂, ∃ f : H₁, ιC f = g ∧ ‖f‖ ≤ C * ‖g‖ := fun g =>
      exists_preimage_of_adjoint_bound ιC g (C * ‖g‖) (mul_nonneg hC (norm_nonneg g)) fun h => by
        calc |inner ℝ g h| ≤ ‖g‖ * ‖h‖ := abs_real_inner_le_norm g h
          _ ≤ ‖g‖ * (C * ‖ιC.adjoint h‖) := mul_le_mul_of_nonneg_left (hall h) (norm_nonneg g)
          _ = C * ‖g‖ * ‖ιC.adjoint h‖ := by ring
    refine ⟨?_, fun f => ?_⟩
    · ext φ
      constructor
      · rintro ⟨g, rfl⟩
        obtain ⟨f, hfg, _⟩ := hpre g
        exact ⟨f, by rw [← hιC_eval f, hfg]⟩
      · rintro ⟨f, rfl⟩
        exact ⟨ιC f, hιC_eval f⟩
    · obtain ⟨f', hf'eq, hf'bd⟩ := hpre (ιC f)
      have hf' : f' = f := hιC_inj hf'eq
      rwa [hf'] at hf'bd
  refine ⟨ιC, hιC_eval, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 2: IsKernelPSD (‖ιC‖^2 * k₂ - k₁)
    intro s c
    have hsplit : ∑ x ∈ s, ∑ y ∈ s, c x * c y * (‖ιC‖ ^ 2 * eval₂ (kx₂ x) y - eval₁ (kx₁ x) y) =
        ‖ιC‖ ^ 2 * (∑ x ∈ s, ∑ y ∈ s, c x * c y * inner ℝ (kx₂ x) (kx₂ y)) -
        (∑ x ∈ s, ∑ y ∈ s, c x * c y * inner ℝ (kx₁ x) (kx₁ y)) := by
      simp_rw [hk₁_eq, hk₂_eq, mul_sub, sum_sub_distrib, mul_sum]
      congr 1
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    rw [hsplit, quad_eq_norm_sq kx₂, quad_eq_norm_sq kx₁, ← hadj_sum]
    have hnorm : ‖ιC.adjoint (∑ x ∈ s, c x • kx₂ x)‖ ≤ ‖ιC‖ * ‖∑ x ∈ s, c x • kx₂ x‖ := by
      calc ‖ιC.adjoint (∑ x ∈ s, c x • kx₂ x)‖
          ≤ ‖ιC.adjoint‖ * ‖∑ x ∈ s, c x • kx₂ x‖ := ιC.adjoint.le_opNorm _
        _ = ‖ιC‖ * ‖∑ x ∈ s, c x • kx₂ x‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
    have hsq : ‖ιC.adjoint (∑ x ∈ s, c x • kx₂ x)‖ ^ 2 ≤ (‖ιC‖ * ‖∑ x ∈ s, c x • kx₂ x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    nlinarith
  · -- Part 3: (∃ C > 0, ∀ f, ‖f‖ ≤ C * ‖ιC f‖) ↔ IsClosed (Set.range ιC)
    constructor
    · rintro ⟨C, hC, hbd⟩
      have hanti : AntilipschitzWith ⟨C, hC.le⟩ ιC :=
        AntilipschitzWith.of_le_mul_dist fun f₁ f₂ => by
          rw [dist_eq_norm, dist_eq_norm, ← map_sub]
          exact hbd (f₁ - f₂)
      exact (hanti.isComplete_range ιC.uniformContinuous).isClosed
    · intro hcl
      let R : Submodule ℝ H₂ := LinearMap.range ιC.toLinearMap
      have hR_closed : IsClosed (R : Set H₂) := hcl
      have : CompleteSpace R := hR_closed.completeSpace_coe
      let ιR : H₁ →L[ℝ] R := ιC.codRestrict R fun f => ⟨f, rfl⟩
      have hker : LinearMap.ker ιR.toLinearMap = ⊥ :=
        LinearMap.ker_eq_bot.mpr fun f₁ f₂ h => hιC_inj (congrArg Subtype.val h)
      have hrange : LinearMap.range ιR.toLinearMap = ⊤ :=
        LinearMap.range_eq_top.mpr fun ⟨_, f, hf⟩ => ⟨f, Subtype.ext hf⟩
      let e : H₁ ≃L[ℝ] R := ContinuousLinearEquiv.ofBijective ιR hker hrange
      refine ⟨‖e.symm.toContinuousLinearMap‖ + 1, by positivity, fun f => ?_⟩
      have h1 : ‖f‖ = ‖e.symm (e f)‖ := by simp
      have h2 : ‖e.symm (e f)‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖e f‖ :=
        e.symm.toContinuousLinearMap.le_opNorm (e f)
      have h3 : ‖e f‖ = ‖ιC f‖ := rfl
      rw [h1, ← h3]
      nlinarith [norm_nonneg (e f)]
  · -- Part 4: C ≥ 0, PSD(C^2 k₁ - k₂) → range eval₂ = range eval₁ ∧ ∀ f, ‖f‖ ≤ C * ‖ιC f‖
    exact fromPSD
  · -- Part 5: range eval₁ = range eval₂ → ∀ C ≥ 0, (∀ f, ‖f‖ ≤ C * ‖ιC f‖) ↔ PSD(C^2 k₁ - k₂)
    intro hreq C hC
    constructor
    · intro hbd s c
      have hsurj : Function.Surjective ιC := fun g => by
        have hg : eval₂ g ∈ Set.range eval₁ := by rw [hreq]; exact ⟨g, rfl⟩
        obtain ⟨f, hf⟩ := hg
        exact ⟨f, hinj₂ (by rw [hιC_eval f, hf])⟩
      let g : H₂ := ∑ x ∈ s, c x • kx₂ x
      obtain ⟨f, hfg⟩ := hsurj g
      have hgn : ‖g‖ ≤ C * ‖ιC.adjoint g‖ := by
        by_cases hg0 : ‖g‖ = 0
        · rw [hg0]; exact mul_nonneg hC (norm_nonneg _)
        · have hpos : 0 < ‖g‖ := lt_of_le_of_ne (norm_nonneg g) (Ne.symm hg0)
          have h1 : ‖g‖ ^ 2 = inner ℝ (ιC f) g := by rw [hfg, real_inner_self_eq_norm_sq]
          have h2 : inner ℝ (ιC f) g = inner ℝ f (ιC.adjoint g) :=
            (ContinuousLinearMap.adjoint_inner_right ιC f g).symm
          have h3 : inner ℝ f (ιC.adjoint g) ≤ ‖f‖ * ‖ιC.adjoint g‖ := real_inner_le_norm f _
          have h4 : ‖f‖ * ‖ιC.adjoint g‖ ≤ (C * ‖g‖) * ‖ιC.adjoint g‖ := by
            rw [← hfg]
            exact mul_le_mul_of_nonneg_right (hbd f) (norm_nonneg _)
          nlinarith
      have hsplit : ∑ x ∈ s, ∑ y ∈ s, c x * c y * (C ^ 2 * eval₁ (kx₁ x) y - eval₂ (kx₂ x) y) =
          C ^ 2 * (∑ x ∈ s, ∑ y ∈ s, c x * c y * inner ℝ (kx₁ x) (kx₁ y)) -
          (∑ x ∈ s, ∑ y ∈ s, c x * c y * inner ℝ (kx₂ x) (kx₂ y)) := by
        simp_rw [hk₁_eq, hk₂_eq, mul_sub, sum_sub_distrib, mul_sum]
        congr 1
        refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
      rw [hsplit, quad_eq_norm_sq kx₁, quad_eq_norm_sq kx₂, ← hadj_sum]
      have hsq : ‖g‖ ^ 2 ≤ (C * ‖ιC.adjoint g‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg g) hgn 2
      nlinarith
    · exact fun hpsd => (fromPSD C hC hpsd).2
  · -- Part 6: Closed range → existence of orthogonal projection P & characterization
    intro hcl
    let K : Submodule ℝ H₂ := LinearMap.range ιC.toLinearMap
    have hK_closed : IsClosed (K : Set H₂) := hcl
    have : CompleteSpace K := hK_closed.completeSpace_coe
    refine ⟨?_, ?_⟩
    · refine ⟨K.starProjection, fun g => Submodule.starProjection_apply_mem K g, fun g f => ?_⟩
      have horth := K.orthogonalProjectionOnto_orthogonal g
      have hmem : g - K.starProjection g ∈ Kᗮ := by
        have hval : (Kᗮ.orthogonalProjectionOnto g : H₂) = g - K.starProjection g :=
          congrArg Subtype.val horth
        rw [← hval]
        exact (Kᗮ.orthogonalProjectionOnto g).2
      rw [real_inner_comm]
      exact hmem (ιC f) ⟨f, rfl⟩
    · intro P hP_mem hP_orth C hC
      have hP_adj : ∀ g : H₂, ιC.adjoint (P g) = ιC.adjoint g := fun g => by
        apply ext_inner_left ℝ
        intro f
        rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
        have h0 : inner ℝ (g - P g) (ιC f) = 0 := hP_orth g f
        rw [inner_sub_left, real_inner_comm (ιC f) g, real_inner_comm (ιC f) (P g)] at h0
        linarith
      have hP_quad : ∀ (s : Finset X) (c : X → ℝ),
          ∑ x ∈ s, ∑ y ∈ s, c x * c y * inner ℝ (P (kx₂ x)) (P (kx₂ y)) =
            ‖P (∑ x ∈ s, c x • kx₂ x)‖ ^ 2 := fun s c => by
        rw [quad_eq_norm_sq (fun x => P (kx₂ x)) s c]
        congr 1
        simp [map_sum, map_smul]
      constructor
      · intro hbd s c
        let g : H₂ := ∑ x ∈ s, c x • kx₂ x
        obtain ⟨f, hfg⟩ := hP_mem g
        have hPgn : ‖P g‖ ≤ C * ‖ιC.adjoint g‖ := by
          by_cases h0 : ‖P g‖ = 0
          · rw [h0]; exact mul_nonneg hC (norm_nonneg _)
          · have hpos : 0 < ‖P g‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
            have h1 : ‖P g‖ ^ 2 = inner ℝ (ιC f) (P g) := by
              rw [hfg, real_inner_self_eq_norm_sq]
            have h2 : inner ℝ (ιC f) (P g) = inner ℝ f (ιC.adjoint g) := by
              rw [← ContinuousLinearMap.adjoint_inner_right, hP_adj g]
            have h3 : inner ℝ f (ιC.adjoint g) ≤ ‖f‖ * ‖ιC.adjoint g‖ := real_inner_le_norm f _
            have h4 : ‖f‖ * ‖ιC.adjoint g‖ ≤ (C * ‖P g‖) * ‖ιC.adjoint g‖ := by
              rw [← hfg]
              exact mul_le_mul_of_nonneg_right (hbd f) (norm_nonneg _)
            nlinarith
        have hsplit : ∑ x ∈ s, ∑ y ∈ s, c x * c y *
              (C ^ 2 * eval₁ (kx₁ x) y - inner ℝ (P (kx₂ x)) (P (kx₂ y))) =
            C ^ 2 * (∑ x ∈ s, ∑ y ∈ s, c x * c y * inner ℝ (kx₁ x) (kx₁ y)) -
            (∑ x ∈ s, ∑ y ∈ s, c x * c y * inner ℝ (P (kx₂ x)) (P (kx₂ y))) := by
          simp_rw [hk₁_eq, mul_sub, sum_sub_distrib, mul_sum]
          congr 1
          refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
        rw [hsplit, quad_eq_norm_sq kx₁, hP_quad, ← hadj_sum]
        have hsq : ‖P g‖ ^ 2 ≤ (C * ‖ιC.adjoint g‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hPgn 2
        nlinarith
      · intro hpsd f
        have hfin : ∀ (s : Finset X) (c : X → ℝ),
            ‖P (∑ x ∈ s, c x • kx₂ x)‖ ≤ C * ‖ιC.adjoint (∑ x ∈ s, c x • kx₂ x)‖ := fun s c => by
          have h0 := hpsd s c
          have hsplit : ∑ x ∈ s, ∑ y ∈ s, c x * c y *
                (C ^ 2 * eval₁ (kx₁ x) y - inner ℝ (P (kx₂ x)) (P (kx₂ y))) =
              C ^ 2 * (∑ x ∈ s, ∑ y ∈ s, c x * c y * inner ℝ (kx₁ x) (kx₁ y)) -
              (∑ x ∈ s, ∑ y ∈ s, c x * c y * inner ℝ (P (kx₂ x)) (P (kx₂ y))) := by
            simp_rw [hk₁_eq, mul_sub, sum_sub_distrib, mul_sum]
            congr 1
            refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
          rw [hsplit, quad_eq_norm_sq kx₁, hP_quad, ← hadj_sum] at h0
          have hsq : ‖P (∑ x ∈ s, c x • kx₂ x)‖ ^ 2 ≤
              (C * ‖ιC.adjoint (∑ x ∈ s, c x • kx₂ x)‖) ^ 2 := by nlinarith
          exact le_of_sq_le_sq hsq (mul_nonneg hC (norm_nonneg _))
        have hall : ∀ g : H₂, ‖P g‖ ≤ C * ‖ιC.adjoint g‖ :=
          norm_le_of_span_bound eval₂ hinj₂ kx₂ hrep₂ P ιC.adjoint C hfin
        obtain ⟨f', hf'eq, hf'bd⟩ := exists_preimage_of_adjoint_bound ιC (ιC f) (C * ‖ιC f‖)
          (mul_nonneg hC (norm_nonneg _)) fun h => by
            have hinner_eq : inner ℝ (ιC f) h = inner ℝ (ιC f) (P h) := by
              have h0 : inner ℝ (h - P h) (ιC f) = 0 := hP_orth h f
              rw [inner_sub_left, real_inner_comm (ιC f) h, real_inner_comm (ιC f) (P h)] at h0
              linarith
            rw [hinner_eq]
            calc |inner ℝ (ιC f) (P h)| ≤ ‖ιC f‖ * ‖P h‖ := abs_real_inner_le_norm _ _
              _ ≤ ‖ιC f‖ * (C * ‖ιC.adjoint h‖) := mul_le_mul_of_nonneg_left (hall h) (norm_nonneg _)
              _ = C * ‖ιC f‖ * ‖ιC.adjoint h‖ := by ring
        have hf' : f' = f := hιC_inj hf'eq
        rwa [hf'] at hf'bd
