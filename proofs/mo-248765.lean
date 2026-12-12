import OMAStatements.S_mo_248765

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory MeasureTheory
open scoped ExternalProduct ENNReal MeasureTheory

namespace OMA.ConvolutionProof

open OMA.S_mo_248765

local instance : MonoidalCategory (Discrete ℝ) := Discrete.addMonoidal ℝ

private def dayUnit (F G : ℝ → Type) :
    graded F ⊠ graded G ⟶ tensor (Discrete ℝ) ⋙ graded (dayFamily F G) where
  app j := TypeCat.ofHom fun p => ⟨j.1.as, j.2.as, p, rfl⟩
  naturality := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ m
    have ha : a = a' := Discrete.ext (Discrete.eq_of_hom m.1)
    have hb : b = b' := Discrete.ext (Discrete.eq_of_hom m.2)
    subst a'
    subst b'
    have hm : m = 𝟙 (a, b) := Subsingleton.elim _ _
    simp [hm]

private def indexAt (x : Discrete ℝ) (a b : ℝ) (h : a + b = x.as) :
    CostructuredArrow (tensor (Discrete ℝ)) x :=
  CostructuredArrow.mk (Y := (Discrete.mk a, Discrete.mk b)) (Discrete.eqToHom h)

private theorem legAt (F G : ℝ → Type) (x : Discrete ℝ)
    (j : CostructuredArrow (tensor (Discrete ℝ)) x)
    (p : F j.left.1.as × G j.left.2.as) :
    ((Functor.LeftExtension.mk _ (dayUnit F G)).coconeAt x).ι.app j p =
      ⟨j.left.1.as, j.left.2.as, p, Discrete.eq_of_hom j.hom⟩ := by
  obtain ⟨⟨⟨a⟩, ⟨b⟩⟩, ⟨⟨⟩⟩, u⟩ := j
  obtain ⟨x⟩ := x
  have h := Discrete.eq_of_hom u
  change a + b = x at h
  subst x
  have hu : u = 𝟙 _ := Subsingleton.elim _ _
  change ((dayUnit F G).app (Discrete.mk a, Discrete.mk b) ≫
    (graded (dayFamily F G)).map u) p = _
  rw [hu, CategoryTheory.Functor.map_id]
  rfl

private def descend (F G : ℝ → Type) (x : Discrete ℝ)
    (s : Cocone (CostructuredArrow.proj (tensor (Discrete ℝ)) x ⋙ (graded F ⊠ graded G)))
    (z : dayFamily F G x.as) : s.pt :=
  s.ι.app (indexAt x z.1 z.2.1 z.2.2.2) z.2.2.1

private noncomputable abbrev verifiedDay (F G : ℝ → Type) :
    DayConvolution (graded F) (graded G) where
  convolution := graded (dayFamily F G)
  unit := dayUnit F G
  isPointwiseLeftKanExtensionUnit := by
    intro x
    refine
      { desc := fun s => TypeCat.ofHom (descend F G x s)
        fac := ?_
        uniq := ?_ }
    · intro s j
      apply ConcreteCategory.hom_ext
      intro p
      change descend F G x s
        (((Functor.LeftExtension.mk _ (dayUnit F G)).coconeAt x).ι.app j p) = s.ι.app j p
      refine (congrArg (descend F G x s) (legAt F G x j p)).trans ?_
      obtain ⟨⟨⟨a⟩, ⟨b⟩⟩, ⟨⟨⟩⟩, u⟩ := j
      let z := (indexAt x a b (Discrete.eq_of_hom u)).hom
      have hu : z = u := Subsingleton.elim _ _
      exact congrArg (fun v => s.ι.app (CostructuredArrow.mk v) p) hu
    · intro s m hm
      apply ConcreteCategory.hom_ext
      rintro ⟨a, b, p, h⟩
      have hleg := ConcreteCategory.congr_hom (hm (indexAt x a b h)) p
      change m (((Functor.LeftExtension.mk _ (dayUnit F G)).coconeAt x).ι.app
          (indexAt x a b h) p) = s.ι.app (indexAt x a b h) p at hleg
      change m ⟨a, b, p, h⟩ = s.ι.app (indexAt x a b h) p
      exact (congrArg (fun z : dayFamily F G x.as => m z)
        (legAt F G x (indexAt x a b h) p)).symm.trans hleg

private theorem measurableInput {x : ℝ} : Measurable (@inputGrades x) :=
  comap_measurable _

private theorem measurableChart (x : ℝ) : Measurable (chart x) := by
  exact measurable_comap_iff.mpr (show Measurable (fun y : ℝ => (x - y, y)) by fun_prop)

private def chartEquiv (x : ℝ) : ℝ ≃ᵐ Fiber x where
  toFun := chart x
  invFun := fun z => (inputGrades z).2
  left_inv := fun _ => rfl
  right_inv := by
    rintro ⟨a, b, ⟨⟨⟨⟩, ⟨⟩⟩, h⟩⟩
    have ha : x - b = a := sub_eq_of_eq_add h.symm
    change (⟨x - b, b, ((), ()), sub_add_cancel x b⟩ : Fiber x) = ⟨a, b, ((), ()), h⟩
    subst a
    rfl
  measurable_toFun := measurableChart x
  measurable_invFun := measurable_snd.comp measurableInput

private theorem measurablePack : Measurable pack := by
  exact measurable_comap_iff.mpr (show Measurable (id : ℝ × ℝ → ℝ × ℝ) by fun_prop)

private theorem measurableOutput : Measurable (fun z : Total => z.1) := by
  have h : (fun z : Total => z.1) = (fun p : ℝ × ℝ => p.1 + p.2) ∘ unpack := by
    funext z
    exact z.2.2.2.2.symm
  rw [h]
  exact (show Measurable (fun p : ℝ × ℝ => p.1 + p.2) by fun_prop).comp (comap_measurable unpack)

private theorem fiberReal (f g : ℝ → ℝ) (x : ℝ) :
    (Integrable (weight f g (x := x)) (fiberMeasure x) ↔
      ConvolutionExistsAt f g x (ContinuousLinearMap.mul ℝ ℝ) volume) ∧
    (Integrable (weight f g (x := x)) (fiberMeasure x) →
      (∫ z, weight f g z ∂fiberMeasure x) = ∫ y, f (x - y) * g y) := by
  constructor
  · rw [convolutionExistsAt_iff_integrable_swap]
    exact integrable_map_equiv (chartEquiv x) (weight f g)
  · intro _
    exact integral_map_equiv (chartEquiv x) (weight f g)

private theorem fiberAe (f g : ℝ → ℝ) (hf : Integrable f) (hg : Integrable g) :
    ∀ᵐ x ∂(volume : Measure ℝ), Integrable (weight f g (x := x)) (fiberMeasure x) := by
  filter_upwards [hf.ae_convolution_exists (ContinuousLinearMap.mul ℝ ℝ) hg] with x hx
  exact (fiberReal f g x).1.mpr hx

private theorem positiveFiber (f g : ℝ → ℝ≥0∞) (x : ℝ) :
    (∫⁻ z, positiveWeight f g z ∂fiberMeasure x) = lconvolution g f volume x := by
  rw [fiberMeasure, show chart x = (chartEquiv x : ℝ → Fiber x) by rfl,
    lintegral_map_equiv]
  change (∫⁻ y, f (x - y) * g y) = ∫⁻ y, g y * f (-y + x)
  simp [sub_eq_add_neg, add_comm, mul_comm]

private theorem densityOfOutput (f g : ℝ → ℝ≥0∞)
    (hf : AEMeasurable f volume) (hg : AEMeasurable g volume) :
    Measure.map (fun z : Total => z.1)
        (dayMeasure (volume.withDensity f) (volume.withDensity g)) =
      volume.withDensity (fun x => ∫⁻ z, positiveWeight f g z ∂fiberMeasure x) := by
  rw [dayMeasure, Measure.map_map measurableOutput measurablePack]
  change (Measure.conv (volume.withDensity f) (volume.withDensity g)) = _
  have hDensity : Measure.conv (volume.withDensity f) (volume.withDensity g) =
      volume.withDensity (lconvolution f g volume) := by
    exact conv_withDensity_eq_mlconvolution₀ hf hg
  rw [hDensity, lconvolution_comm]
  congr 1
  funext x
  exact (positiveFiber f g x).symm

end OMA.ConvolutionProof

open OMA.ConvolutionProof in
theorem OMA.solution : type_of% @OMA.S_mo_248765.main := by
  exact ⟨fun F G => ⟨⟨verifiedDay F G, rfl⟩⟩, fiberReal, fiberAe, densityOfOutput⟩
