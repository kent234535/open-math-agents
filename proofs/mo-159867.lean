import OMAStatements.S_mo_159867

open OMA.S_mo_159867

namespace OMA.P_mo_159867

section Part1_MappingClassGroup

private lemma isotopic_refl {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) :
    Isotopic f f :=
  ⟨fun _ => f,
   f.continuous.comp continuous_snd,
   f.symm.continuous.comp continuous_snd,
   rfl, rfl⟩

private lemma isotopic_symm {X : Type*} [TopologicalSpace X] {f g : X ≃ₜ X}
    (h : Isotopic f g) : Isotopic g f := by
  rcases h with ⟨H, hF, hI, h0, h1⟩
  refine ⟨fun t => H (unitInterval.symm t), ?_, ?_, ?_, ?_⟩
  · exact hF.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)
  · exact hI.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)
  · simp [h1]
  · simp [h0]

private lemma isotopic_trans {X : Type*} [TopologicalSpace X] {f g h : X ≃ₜ X}
    (h1 : Isotopic f g) (h2 : Isotopic g h) : Isotopic f h := by
  rcases h1 with ⟨H1, hF1, hI1, h10, h11⟩
  rcases h2 with ⟨H2, hF2, hI2, h20, h21⟩
  refine ⟨fun t => (H1 t).trans (g.symm.trans (H2 t)), ?_, ?_, ?_, ?_⟩
  · have hstep : Continuous (fun p : unitInterval × X => g.symm (H1 p.1 p.2)) :=
      g.symm.continuous.comp hF1
    exact hF2.comp (continuous_fst.prodMk hstep)
  · have hstep : Continuous (fun p : unitInterval × X => g ((H2 p.1).symm p.2)) :=
      g.continuous.comp hI2
    exact hI1.comp (continuous_fst.prodMk hstep)
  · ext x
    simp [h10, h20]
  · ext x
    simp [h11, h21]

private lemma isotopic_inv {X : Type*} [TopologicalSpace X] {f g : X ≃ₜ X}
    (h : Isotopic f g) : Isotopic f.symm g.symm := by
  rcases h with ⟨H, hF, hI, h0, h1⟩
  refine ⟨fun t => (H t).symm, hI, hF, ?_, ?_⟩
  · simp [h0]
  · simp [h1]

private lemma isotopic_comp {X : Type*} [TopologicalSpace X] {f₁ f₂ g₁ g₂ : X ≃ₜ X}
    (hf : Isotopic f₁ f₂) (hg : Isotopic g₁ g₂) :
    Isotopic (f₁.trans g₁) (f₂.trans g₂) := by
  rcases hf with ⟨Hf, hFf, hIf, hf0, hf1⟩
  rcases hg with ⟨Hg, hFg, hIg, hg0, hg1⟩
  refine ⟨fun t => (Hf t).trans (Hg t), ?_, ?_, ?_, ?_⟩
  · exact hFg.comp (continuous_fst.prodMk hFf)
  · exact hIf.comp (continuous_fst.prodMk hIg)
  · simp [hf0, hg0]
  · simp [hf1, hg1]

private lemma isotopic_iff_refl_symm_trans {X : Type*} [TopologicalSpace X] (f g : X ≃ₜ X) :
    Isotopic f g ↔ Isotopic (Homeomorph.refl X) (f.symm.trans g) := by
  constructor
  · intro h
    have hcomp := isotopic_comp (isotopic_refl f.symm) h
    have hl : f.symm.trans f = Homeomorph.refl X := by
      ext x
      simp
    rwa [hl] at hcomp
  · intro h
    have hcomp := isotopic_comp (isotopic_refl f) h
    have hl : f.trans (Homeomorph.refl X) = f := by
      ext x
      simp
    have hr : f.trans (f.symm.trans g) = g := by
      ext x
      simp
    rwa [hl, hr] at hcomp

private lemma toHomeomorph_injective {G : Type*} [TopologicalSpace G] [Group G]
    {φ ψ : G ≃ₜ* G} (h : φ.toHomeomorph = ψ.toHomeomorph) : φ = ψ := by
  ext x
  exact congrArg (fun e : G ≃ₜ G => e x) h

private lemma part1_mcg :
    (∀ (X : Type) [TopologicalSpace X] (f g h : X ≃ₜ X),
        Isotopic f f ∧
        (Isotopic f g → Isotopic g f) ∧
        (Isotopic f g → Isotopic g h → Isotopic f h) ∧
        (Isotopic f g → Isotopic f.symm g.symm) ∧
        (Isotopic f g ↔ Isotopic (Homeomorph.refl X) (f.symm.trans g))) ∧
    (∀ (X : Type) [TopologicalSpace X] (f₁ f₂ g₁ g₂ : X ≃ₜ X),
        Isotopic f₁ f₂ → Isotopic g₁ g₂ → Isotopic (f₁.trans g₁) (f₂.trans g₂)) ∧
    (∀ (G : Type) [TopologicalSpace G] [Group G] [IsTopologicalGroup G] (φ ψ : G ≃ₜ* G),
        (φ.toHomeomorph = ψ.toHomeomorph → φ = ψ) ∧
        (Isotopic φ.toHomeomorph ψ.toHomeomorph ↔
          Isotopic (Homeomorph.refl G) (φ.symm.trans ψ).toHomeomorph)) := by
  refine ⟨fun X _ f g h => ⟨isotopic_refl f, isotopic_symm, isotopic_trans, isotopic_inv,
      isotopic_iff_refl_symm_trans f g⟩,
    fun X _ _ _ _ _ hf hg => isotopic_comp hf hg,
    fun G _ _ _ φ ψ => ⟨toHomeomorph_injective, ?_⟩⟩
  have hcomp : φ.toHomeomorph.symm.trans ψ.toHomeomorph = (φ.symm.trans ψ).toHomeomorph := by
    ext x
    rfl
  rw [← hcomp]
  exact isotopic_iff_refl_symm_trans φ.toHomeomorph ψ.toHomeomorph

end Part1_MappingClassGroup

section Part2_SemidirectAndBasepoint

private lemma semidirect_factor {G : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    (f : G ≃ₜ G) :
    ∃! g : G, ∃ h : G ≃ₜ G, h 1 = 1 ∧ f = h.trans (Homeomorph.mulLeft g) := by
  refine ⟨f 1, ⟨f.trans (Homeomorph.mulLeft (f 1)⁻¹), ?_, ?_⟩, ?_⟩
  · simp
  · ext x
    simp
  · rintro g ⟨h, h1, rfl⟩
    simp [h1]

private lemma isotopic_iff_relOne {G : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    {f g : G ≃ₜ G} (hf1 : f 1 = 1) (hg1 : g 1 = 1) :
    Isotopic f g ↔ IsotopicRelOne f g := by
  constructor
  · rintro ⟨H, hF, hI, h0, h1⟩
    refine ⟨fun t => (H t).trans (Homeomorph.mulLeft (H t 1)⁻¹), ?_, ?_, ?_, ?_, ?_⟩
    · have hbase : Continuous (fun p : unitInterval × G => (H p.1 1)⁻¹) :=
        (hF.comp (continuous_fst.prodMk continuous_const)).inv
      exact hbase.mul hF
    · have heq :
          (fun p : unitInterval × G =>
            ((H p.1).trans (Homeomorph.mulLeft (H p.1 1)⁻¹)).symm p.2) =
          (fun p : unitInterval × G => (H p.1).symm (H p.1 1 * p.2)) := by
        funext p
        simp [Homeomorph.mulLeft]
      rw [heq]
      have hbase : Continuous (fun p : unitInterval × G => H p.1 1) :=
        hF.comp (continuous_fst.prodMk continuous_const)
      have harg : Continuous (fun p : unitInterval × G => H p.1 1 * p.2) :=
        hbase.mul continuous_snd
      exact hI.comp (continuous_fst.prodMk harg)
    · intro t
      simp
    · ext x
      simp [h0, hf1]
    · ext x
      simp [h1, hg1]
  · rintro ⟨H, hF, hI, _, h0, h1⟩
    exact ⟨H, hF, hI, h0, h1⟩

private lemma mulLeft_isotopic_refl {G : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [PathConnectedSpace G] (g : G) :
    Isotopic (Homeomorph.refl G) (Homeomorph.mulLeft g) := by
  let γ : Path (1 : G) g := PathConnectedSpace.somePath 1 g
  refine ⟨fun t => Homeomorph.mulLeft (γ t), ?_, ?_, ?_, ?_⟩
  · exact (γ.continuous.comp continuous_fst).mul continuous_snd
  · exact (γ.continuous.comp continuous_fst).inv.mul continuous_snd
  · ext x
    simp [γ]
  · ext x
    simp [γ]

private lemma part2_semidirect :
    (∀ (G : Type) [TopologicalSpace G] [Group G] [IsTopologicalGroup G] (f : G ≃ₜ G),
        ∃! g : G, ∃ h : G ≃ₜ G, h 1 = 1 ∧ f = h.trans (Homeomorph.mulLeft g)) ∧
    (∀ (G : Type) [TopologicalSpace G] [Group G] [IsTopologicalGroup G] (f g : G ≃ₜ G),
        f 1 = 1 → g 1 = 1 → (Isotopic f g ↔ IsotopicRelOne f g)) ∧
    (∀ (G : Type) [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [PathConnectedSpace G]
        (g : G) (f : G ≃ₜ G),
        Isotopic (Homeomorph.refl G) (Homeomorph.mulLeft g) ∧
        ∃ h : G ≃ₜ G, h 1 = 1 ∧ Isotopic f h) := by
  refine ⟨fun G _ _ _ f => semidirect_factor f,
    fun G _ _ _ f g hf hg => isotopic_iff_relOne hf hg,
    fun G _ _ _ _ g f => ⟨mulLeft_isotopic_refl g, ?_⟩⟩
  refine ⟨f.trans (Homeomorph.mulLeft (f 1)⁻¹), by simp, ?_⟩
  have hml : Isotopic (Homeomorph.refl G) (Homeomorph.mulLeft (f 1)⁻¹) :=
    mulLeft_isotopic_refl (f 1)⁻¹
  have hcomp := isotopic_comp (isotopic_refl f) hml
  have hl : f.trans (Homeomorph.refl G) = f := by
    ext x
    simp
  rwa [hl] at hcomp

end Part2_SemidirectAndBasepoint

section Part3_InnerAndAutIsotopy

private lemma autIsotopic_to_relOne {G : Type*} [TopologicalSpace G] [Group G]
    {φ ψ : G ≃ₜ* G} (h : AutIsotopic φ ψ) :
    IsotopicRelOne φ.toHomeomorph ψ.toHomeomorph := by
  rcases h with ⟨H, hF, hI, h0, h1⟩
  refine ⟨fun t => (H t).toHomeomorph, hF, hI, fun t => map_one (H t), ?_, ?_⟩
  · dsimp only
    rw [h0]
  · dsimp only
    rw [h1]

private lemma innerAut_autIsotopic_refl {G : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] {g : G} (hpath : Nonempty (Path (1 : G) g)) :
    AutIsotopic (ContinuousMulEquiv.refl G) (innerAut g) := by
  rcases hpath with ⟨γ⟩
  refine ⟨fun t => innerAut (γ t), ?_, ?_, ?_, ?_⟩
  · have hγ : Continuous (fun p : unitInterval × G => γ p.1) := γ.continuous.comp continuous_fst
    exact (hγ.mul continuous_snd).mul hγ.inv
  · have hγ : Continuous (fun p : unitInterval × G => γ p.1) := γ.continuous.comp continuous_fst
    exact (hγ.inv.mul continuous_snd).mul hγ
  · ext x
    simp [innerAut]
  · ext x
    simp [innerAut]

private lemma part3_inner :
    (∀ (G : Type) [TopologicalSpace G] [Group G] [IsTopologicalGroup G] (φ ψ : G ≃ₜ* G),
        AutIsotopic φ ψ → IsotopicRelOne φ.toHomeomorph ψ.toHomeomorph) ∧
    (∀ (G : Type) [TopologicalSpace G] [Group G] [IsTopologicalGroup G] (g : G) (φ : G ≃ₜ* G),
        Nonempty (Path (1 : G) g) →
        AutIsotopic (ContinuousMulEquiv.refl G) (innerAut g) ∧
        Isotopic φ.toHomeomorph (φ.trans (innerAut g)).toHomeomorph) ∧
    (∀ (G : Type) [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [PathConnectedSpace G]
        (g : G),
        Isotopic (Homeomorph.refl G) (innerAut g).toHomeomorph) := by
  refine ⟨fun G _ _ _ φ ψ h => autIsotopic_to_relOne h, ?_, ?_⟩
  · intro G _ _ _ g φ hpath
    have haut := innerAut_autIsotopic_refl hpath
    refine ⟨haut, ?_⟩
    have hrel := autIsotopic_to_relOne haut
    have hiso : Isotopic (Homeomorph.refl G) (innerAut g).toHomeomorph :=
      (isotopic_iff_relOne rfl (map_one (innerAut g))).mpr hrel
    have hcomp := isotopic_comp (isotopic_refl φ.toHomeomorph) hiso
    have hl : φ.toHomeomorph.trans (Homeomorph.refl G) = φ.toHomeomorph := by
      ext x
      simp
    have hr : φ.toHomeomorph.trans (innerAut g).toHomeomorph = (φ.trans (innerAut g)).toHomeomorph := by
      ext x
      rfl
    rwa [hl, hr] at hcomp
  · intro G _ _ _ _ g
    have haut := innerAut_autIsotopic_refl ⟨PathConnectedSpace.somePath 1 g⟩
    have hrel := autIsotopic_to_relOne haut
    exact (isotopic_iff_relOne rfl (map_one (innerAut g))).mpr hrel

end Part3_InnerAndAutIsotopy

section Part4_Pi1Obstruction

private noncomputable def leftHalf (s : unitInterval) : unitInterval :=
  ⟨min 1 (2 * (s : ℝ)),
   le_min zero_le_one (mul_nonneg (by norm_num) s.2.1),
   min_le_left _ _⟩

private noncomputable def rightHalf (s : unitInterval) : unitInterval :=
  ⟨max 0 (2 * (s : ℝ) - 1),
   le_max_left _ _,
   max_le zero_le_one (by linarith [s.2.2])⟩

private lemma continuous_leftHalf : Continuous leftHalf := by
  apply Continuous.subtype_mk
  exact continuous_const.min (continuous_const.mul continuous_subtype_val)

private lemma continuous_rightHalf : Continuous rightHalf := by
  apply Continuous.subtype_mk
  exact continuous_const.max ((continuous_const.mul continuous_subtype_val).sub continuous_const)

private lemma leftHalf_zero : leftHalf 0 = 0 := by
  apply Subtype.ext
  change min (1 : ℝ) (2 * 0) = 0
  norm_num

private lemma leftHalf_one : leftHalf 1 = 1 := by
  apply Subtype.ext
  change min (1 : ℝ) (2 * 1) = 1
  norm_num

private lemma rightHalf_zero : rightHalf 0 = 0 := by
  apply Subtype.ext
  change max (0 : ℝ) (2 * 0 - 1) = 0
  norm_num

private lemma rightHalf_one : rightHalf 1 = 1 := by
  apply Subtype.ext
  change max (0 : ℝ) (2 * 1 - 1) = 1
  norm_num

private noncomputable def lerpI (t u v : unitInterval) : unitInterval :=
  ⟨(1 - (t : ℝ)) * (u : ℝ) + (t : ℝ) * (v : ℝ),
   add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) u.2.1) (mul_nonneg t.2.1 v.2.1),
   by nlinarith [t.2.1, t.2.2, u.2.2, v.2.2]⟩

private lemma continuous_lerpI {X : Type*} [TopologicalSpace X] {t u v : X → unitInterval}
    (ht : Continuous t) (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun x => lerpI (t x) (u x) (v x)) := by
  apply Continuous.subtype_mk
  have htv : Continuous (fun x => (t x : ℝ)) := continuous_subtype_val.comp ht
  have huv : Continuous (fun x => (u x : ℝ)) := continuous_subtype_val.comp hu
  have hvv : Continuous (fun x => (v x : ℝ)) := continuous_subtype_val.comp hv
  exact ((continuous_const.sub htv).mul huv).add (htv.mul hvv)

private lemma lerpI_zero (u v : unitInterval) : lerpI 0 u v = u := by
  apply Subtype.ext
  change (1 - (0 : ℝ)) * (u : ℝ) + (0 : ℝ) * (v : ℝ) = (u : ℝ)
  ring

private lemma lerpI_one (u v : unitInterval) : lerpI 1 u v = v := by
  apply Subtype.ext
  change (1 - (1 : ℝ)) * (u : ℝ) + (1 : ℝ) * (v : ℝ) = (v : ℝ)
  ring

private lemma lerpI_same (t u : unitInterval) : lerpI t u u = u := by
  apply Subtype.ext
  change (1 - (t : ℝ)) * (u : ℝ) + (t : ℝ) * (u : ℝ) = (u : ℝ)
  ring

private lemma mul_left_right_eq_trans {G : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] (α β : Path (1 : G) 1) (s : unitInterval) :
    α (leftHalf s) * β (rightHalf s) = (α.trans β) s := by
  rw [Path.trans_apply]
  split_ifs with hs
  · have hL : leftHalf s = ⟨2 * (s : ℝ), by linarith [s.2.1], by linarith⟩ := by
      apply Subtype.ext
      change min (1 : ℝ) (2 * (s : ℝ)) = 2 * (s : ℝ)
      exact min_eq_right (by linarith)
    have hR : rightHalf s = 0 := by
      apply Subtype.ext
      change max (0 : ℝ) (2 * (s : ℝ) - 1) = 0
      exact max_eq_left (by linarith)
    rw [hL, hR, β.source, mul_one]
  · have hL : leftHalf s = 1 := by
      apply Subtype.ext
      change min (1 : ℝ) (2 * (s : ℝ)) = 1
      exact min_eq_left (by linarith)
    have hR : rightHalf s = ⟨2 * (s : ℝ) - 1, by linarith, by linarith [s.2.2]⟩ := by
      apply Subtype.ext
      change max (0 : ℝ) (2 * (s : ℝ) - 1) = 2 * (s : ℝ) - 1
      exact max_eq_right (by linarith)
    rw [hL, hR, α.target, one_mul]

private lemma mul_right_left_eq_trans {G : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] (α β : Path (1 : G) 1) (s : unitInterval) :
    α (rightHalf s) * β (leftHalf s) = (β.trans α) s := by
  rw [Path.trans_apply]
  split_ifs with hs
  · have hL : leftHalf s = ⟨2 * (s : ℝ), by linarith [s.2.1], by linarith⟩ := by
      apply Subtype.ext
      change min (1 : ℝ) (2 * (s : ℝ)) = 2 * (s : ℝ)
      exact min_eq_right (by linarith)
    have hR : rightHalf s = 0 := by
      apply Subtype.ext
      change max (0 : ℝ) (2 * (s : ℝ) - 1) = 0
      exact max_eq_left (by linarith)
    rw [hL, hR, α.source, one_mul]
  · have hL : leftHalf s = 1 := by
      apply Subtype.ext
      change min (1 : ℝ) (2 * (s : ℝ)) = 1
      exact min_eq_left (by linarith)
    have hR : rightHalf s = ⟨2 * (s : ℝ) - 1, by linarith, by linarith [s.2.2]⟩ := by
      apply Subtype.ext
      change max (0 : ℝ) (2 * (s : ℝ) - 1) = 2 * (s : ℝ) - 1
      exact max_eq_right (by linarith)
    rw [hL, hR, β.target, mul_one]

private lemma eckmann_hilton_mul_trans {G : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] (α β : Path (1 : G) 1) :
    PathHomotopic (loopMul α β) (α.trans β) := by
  refine ⟨fun p => α (lerpI p.1 p.2 (leftHalf p.2)) * β (lerpI p.1 p.2 (rightHalf p.2)),
    ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := continuous_lerpI continuous_fst continuous_snd (continuous_leftHalf.comp continuous_snd)
    have h2 := continuous_lerpI continuous_fst continuous_snd (continuous_rightHalf.comp continuous_snd)
    exact (α.continuous.comp h1).mul (β.continuous.comp h2)
  · intro s
    simp [lerpI_zero, loopMul]
  · intro s
    simp [lerpI_one, mul_left_right_eq_trans]
  · intro t
    simp [leftHalf_zero, rightHalf_zero, lerpI_same]
  · intro t
    simp [leftHalf_one, rightHalf_one, lerpI_same]

private lemma eckmann_hilton_comm {G : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] (α β : Path (1 : G) 1) :
    PathHomotopic (α.trans β) (β.trans α) := by
  refine ⟨fun p => α (lerpI p.1 (leftHalf p.2) (rightHalf p.2)) *
                   β (lerpI p.1 (rightHalf p.2) (leftHalf p.2)),
    ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := continuous_lerpI continuous_fst (continuous_leftHalf.comp continuous_snd)
      (continuous_rightHalf.comp continuous_snd)
    have h2 := continuous_lerpI continuous_fst (continuous_rightHalf.comp continuous_snd)
      (continuous_leftHalf.comp continuous_snd)
    exact (α.continuous.comp h1).mul (β.continuous.comp h2)
  · intro s
    simp [lerpI_zero, mul_left_right_eq_trans]
  · intro s
    simp [lerpI_one, mul_right_left_eq_trans]
  · intro t
    simp [leftHalf_zero, rightHalf_zero, lerpI_same]
  · intro t
    simp [leftHalf_one, rightHalf_one, lerpI_same]

private lemma isotopic_aut_same_pi1 {G : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] {φ ψ : G ≃ₜ* G} (α : Path (1 : G) 1)
    (h : Isotopic φ.toHomeomorph ψ.toHomeomorph) :
    PathHomotopic (mapLoop φ α) (mapLoop ψ α) := by
  have hrel : IsotopicRelOne φ.toHomeomorph ψ.toHomeomorph :=
    (isotopic_iff_relOne (map_one φ) (map_one ψ)).mp h
  rcases hrel with ⟨H, hF, _, h1t, h0, h1⟩
  refine ⟨fun p => H p.1 (α p.2), ?_, ?_, ?_, ?_, ?_⟩
  · exact hF.comp (continuous_fst.prodMk (α.continuous.comp continuous_snd))
  · intro s
    simp [h0, mapLoop]
    rfl
  · intro s
    simp [h1, mapLoop]
    rfl
  · intro t
    simp [h1t t]
  · intro t
    simp [h1t t]

private lemma part4_pi1 :
    (∀ (G : Type) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
        (α β : Path (1 : G) 1),
        PathHomotopic (loopMul α β) (α.trans β) ∧
        PathHomotopic (α.trans β) (β.trans α)) ∧
    (∀ (G : Type) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
        (φ ψ : G ≃ₜ* G) (α : Path (1 : G) 1),
        Isotopic φ.toHomeomorph ψ.toHomeomorph →
        PathHomotopic (mapLoop φ α) (mapLoop ψ α)) :=
  ⟨fun _ _ _ _ α β => ⟨eckmann_hilton_mul_trans α β, eckmann_hilton_comm α β⟩,
   fun _ _ _ _ _ _ α h => isotopic_aut_same_pi1 α h⟩

end Part4_Pi1Obstruction

section Part5_EuclideanSharpness

private lemma convex_pos {c : ℝ} (hc : 0 < c) (t : unitInterval) :
    0 < (1 - (t : ℝ)) + (t : ℝ) * c := by
  rcases eq_or_lt_of_le t.2.1 with ht | ht
  · rw [← ht]
    linarith
  · have htc : 0 < (t : ℝ) * c := mul_pos ht hc
    linarith [t.2.2]

private lemma scaleAddAut_isotopic_refl (n : ℕ) (c : ℝ) (hc : 0 < c) :
    Isotopic (Homeomorph.refl (Fin n → ℝ)) (scaleAddAut n c (ne_of_gt hc)).toHomeomorph := by
  let coeff : unitInterval → ℝ := fun t => (1 - (t : ℝ)) + (t : ℝ) * c
  have hcoeff_pos : ∀ t : unitInterval, 0 < coeff t := convex_pos hc
  have hcoeff_ne : ∀ t : unitInterval, coeff t ≠ 0 := fun t => ne_of_gt (hcoeff_pos t)
  have hcoeff_cont : Continuous coeff :=
    (continuous_const.sub continuous_subtype_val).add (continuous_subtype_val.mul continuous_const)
  refine ⟨fun t => (scaleAddAut n (coeff t) (hcoeff_ne t)).toHomeomorph, ?_, ?_, ?_, ?_⟩
  · exact continuous_pi fun i =>
      (hcoeff_cont.comp continuous_fst).mul ((continuous_apply i).comp continuous_snd)
  · exact continuous_pi fun i =>
      ((hcoeff_cont.inv₀ hcoeff_ne).comp continuous_fst).mul
        ((continuous_apply i).comp continuous_snd)
  · ext x i
    change coeff 0 * x i = x i
    simp [coeff]
  · ext x i
    change coeff 1 * x i = c * x i
    simp [coeff]

private lemma scaleAddAut_ne_refl {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 0 < c) (hc1 : c ≠ 1) :
    scaleAddAut n c (ne_of_gt hc) ≠ ContinuousAddEquiv.refl (Fin n → ℝ) := by
  intro heq
  have hval := congrArg (fun e : (Fin n → ℝ) ≃ₜ+ (Fin n → ℝ) => e (fun _ => (1 : ℝ)) ⟨0, hn⟩) heq
  change c * 1 = 1 at hval
  rw [mul_one] at hval
  exact hc1 hval

private lemma scaleRealAut_isotopic_iff (c : ℝ) (hc : c ≠ 0) :
    Isotopic (Homeomorph.refl ℝ) (scaleRealAut c hc).toHomeomorph ↔ 0 < c := by
  constructor
  · rintro ⟨H, hF, _, h0, h1⟩
    let d : unitInterval → ℝ := fun t => H t 1 - H t 0
    have hd_cont : Continuous d :=
      (hF.comp (continuous_id.prodMk continuous_const)).sub
        (hF.comp (continuous_id.prodMk continuous_const))
    have hd_ne : ∀ t : unitInterval, d t ≠ 0 := by
      intro t ht
      have heq : H t 1 = H t 0 := sub_eq_zero.mp ht
      have h10 : (1 : ℝ) = 0 := (H t).injective heq
      norm_num at h10
    have hd0 : d 0 = 1 := by
      simp [d, h0]
    have hd1 : d 1 = c := by
      simp [d, h1, scaleRealAut]
    have hpre : IsPreconnected (Set.univ : Set unitInterval) :=
      isPreconnected_univ
    have himg : IsPreconnected (d '' Set.univ) :=
      hpre.image d hd_cont.continuousOn
    have hsub : d '' Set.univ ⊆ {y : ℝ | 0 < y} ∪ {y : ℝ | y < 0} := by
      rintro y ⟨t, _, rfl⟩
      rcases lt_or_gt_of_ne (hd_ne t) with hlt | hgt
      · exact Or.inr hlt
      · exact Or.inl hgt
    have hdisj : Disjoint {y : ℝ | 0 < y} {y : ℝ | y < 0} :=
      Set.disjoint_left.mpr fun y hy1 hy2 =>
        lt_asymm (show (0 : ℝ) < y from hy1) (show y < (0 : ℝ) from hy2)
    have hne : (d '' Set.univ ∩ {y : ℝ | 0 < y}).Nonempty :=
      ⟨1, ⟨0, Set.mem_univ _, hd0⟩, show (0 : ℝ) < 1 from zero_lt_one⟩
    have hpos : d '' Set.univ ⊆ {y : ℝ | 0 < y} :=
      himg.subset_left_of_subset_union
        (isOpen_lt continuous_const continuous_id)
        (isOpen_lt continuous_id continuous_const)
        hdisj hsub hne
    exact hpos ⟨1, Set.mem_univ _, hd1⟩
  · intro hcpos
    let coeff : unitInterval → ℝ := fun t => (1 - (t : ℝ)) + (t : ℝ) * c
    have hcoeff_pos : ∀ t : unitInterval, 0 < coeff t := convex_pos hcpos
    have hcoeff_ne : ∀ t : unitInterval, coeff t ≠ 0 := fun t => ne_of_gt (hcoeff_pos t)
    have hcoeff_cont : Continuous coeff :=
      (continuous_const.sub continuous_subtype_val).add (continuous_subtype_val.mul continuous_const)
    refine ⟨fun t => (scaleRealAut (coeff t) (hcoeff_ne t)).toHomeomorph, ?_, ?_, ?_, ?_⟩
    · exact (hcoeff_cont.comp continuous_fst).mul continuous_snd
    · exact ((hcoeff_cont.inv₀ hcoeff_ne).comp continuous_fst).mul continuous_snd
    · ext x
      change coeff 0 * x = x
      simp [coeff]
    · ext x
      change coeff 1 * x = c * x
      simp [coeff]

private lemma part5_sharpness :
    (∀ (n : ℕ), 1 ≤ n → ∀ (c : ℝ) (hc : 0 < c), c ≠ 1 →
        scaleAddAut n c (ne_of_gt hc) ≠ ContinuousAddEquiv.refl (Fin n → ℝ) ∧
        Isotopic (Homeomorph.refl (Fin n → ℝ)) (scaleAddAut n c (ne_of_gt hc)).toHomeomorph) ∧
    (∀ (c : ℝ) (hc : c ≠ 0),
        Isotopic (Homeomorph.refl ℝ) (scaleRealAut c hc).toHomeomorph ↔ 0 < c) :=
  ⟨fun n hn c hc hc1 => ⟨scaleAddAut_ne_refl hn hc hc1, scaleAddAut_isotopic_refl n c hc⟩,
   scaleRealAut_isotopic_iff⟩

end Part5_EuclideanSharpness

end OMA.P_mo_159867

theorem OMA.solution : type_of% @OMA.S_mo_159867.main :=
  ⟨OMA.P_mo_159867.part1_mcg,
   OMA.P_mo_159867.part2_semidirect,
   OMA.P_mo_159867.part3_inner,
   OMA.P_mo_159867.part4_pi1,
   OMA.P_mo_159867.part5_sharpness⟩
