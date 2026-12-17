import OMAStatements.S_mo_273960

namespace OMA.S_mo_273960

/-! ### Part 1: Abelianization and Perfectness (K_1 = H_1(GL)) -/

private def commSubgroup (G : Type) [Group G] : Subgroup G where
  carrier := { g | InCommSubgroup g }
  mul_mem' := InCommSubgroup.mul
  one_mem' := InCommSubgroup.one
  inv_mem' := InCommSubgroup.inv

private lemma commSubgroup_normal (G : Type) [Group G] : (commSubgroup G).Normal where
  conj_mem n hn g := by
    have hcomm : InCommSubgroup (g * n * g⁻¹ * n⁻¹) := InCommSubgroup.comm g n
    have hmul : InCommSubgroup ((g * n * g⁻¹ * n⁻¹) * n) := InCommSubgroup.mul hcomm hn
    have heq : (g * n * g⁻¹ * n⁻¹) * n = g * n * g⁻¹ := by
      rw [mul_assoc (g * n * g⁻¹), inv_mul_cancel, mul_one]
    rwa [heq] at hmul

private lemma perfect_iff_hom_ab_trivial (G : Type) [Group G] :
    IsPerfect G ↔
      ∀ (A : Type) [AddCommGroup A] (f : G → A),
        (∀ x y : G, f (x * y) = f x + f y) → ∀ g : G, f g = 0 := by
  constructor
  · intro hperf A _ f hf g
    have hf1 : f 1 = 0 := by
      have h1 : f 1 = f 1 + f 1 := by simpa only [mul_one] using hf 1 1
      have h2 := congrArg (· - f 1) h1
      simpa only [sub_self, add_sub_cancel_right] using h2.symm
    have hfinv : ∀ x : G, f x⁻¹ = -f x := by
      intro x
      have h1 : f x + f x⁻¹ = 0 := by rw [← hf x x⁻¹, mul_inv_cancel, hf1]
      exact eq_neg_of_add_eq_zero_right h1
    have hmem : InCommSubgroup g := hperf g
    induction hmem with
    | one => exact hf1
    | comm x y =>
      rw [hf, hf, hf, hfinv x, hfinv y]
      rw [add_assoc (f x) (f y), add_comm (f y) (-f x), ← add_assoc, add_neg_cancel,
        zero_add, add_neg_cancel]
    | mul _ _ ih1 ih2 => rw [hf, ih1, ih2, add_zero]
    | inv _ ih => rw [hfinv, ih, neg_zero]
  · intro htriv g
    have : (commSubgroup G).Normal := commSubgroup_normal G
    let : CommGroup (G ⧸ commSubgroup G) :=
      { (inferInstance : Group (G ⧸ commSubgroup G)) with
        mul_comm := fun a b => by
          refine QuotientGroup.induction_on a (fun x => ?_)
          refine QuotientGroup.induction_on b (fun y => ?_)
          change (QuotientGroup.mk (x * y) : G ⧸ commSubgroup G) = QuotientGroup.mk (y * x)
          rw [QuotientGroup.eq]
          change InCommSubgroup ((x * y)⁻¹ * (y * x))
          have h1 : (x * y)⁻¹ * (y * x) = y⁻¹ * x⁻¹ * y * x := by
            rw [mul_inv_rev, ← mul_assoc]
          rw [h1]
          have h2 := InCommSubgroup.comm y⁻¹ x⁻¹
          simpa only [inv_inv] using h2 }
    let f : G → Additive (G ⧸ commSubgroup G) := fun x => Additive.ofMul (QuotientGroup.mk x)
    have hf : ∀ x y : G, f (x * y) = f x + f y := fun x y => by
      change Additive.ofMul (QuotientGroup.mk (x * y)) =
        Additive.ofMul ((QuotientGroup.mk x : G ⧸ commSubgroup G) * QuotientGroup.mk y)
      rfl
    have hg0 : f g = 0 := htriv (Additive (G ⧸ commSubgroup G)) f hf g
    have hq : (QuotientGroup.mk g : G ⧸ commSubgroup G) = 1 := hg0
    exact (QuotientGroup.eq_one_iff g).mp hq

/-! ### Part 2: Central Extensions and Schur Multiplier Transgression -/

private lemma ext_ι_zero {A S E : Type} [AddCommGroup A] [Group S] [Group E]
    (ext : CentralExtension A S E) : ext.ι 0 = 1 := by
  have h : ext.ι 0 * ext.ι 0 = ext.ι 0 * 1 := by
    rw [← ext.ι_add 0 0, add_zero, mul_one]
  exact mul_left_cancel h

private lemma ext_π_ι {A S E : Type} [AddCommGroup A] [Group S] [Group E]
    (ext : CentralExtension A S E) (a : A) : ext.π (ext.ι a) = 1 :=
  (ext.exact (ext.ι a)).mpr ⟨a, rfl⟩

private lemma cocycle_one_left {G B : Type} [Group G] [AddCommGroup B]
    (c : cocycle2Subgroup G B) (x : G) : c.val 1 x = c.val 1 1 := by
  have h := c.property 1 1 x
  simp only [one_mul, sub_self, zero_add] at h
  exact sub_eq_zero.mp h

private def pullbackCocycle {A S E B : Type} [AddCommGroup A] [Group S] [Group E] [AddCommGroup B]
    (ext : CentralExtension A S E) (c : cocycle2Subgroup E B) : cocycle2Subgroup S B :=
  ⟨fun x y => c.val (ext.π x) (ext.π y), fun x y z => by
    simpa only [map_mul] using c.property (ext.π x) (ext.π y) (ext.π z)⟩

private noncomputable def trivializePullback {A S E B : Type} [AddCommGroup A] [Group S] [Group E]
    [AddCommGroup B] (hS : IsSuperperfect S) (ext : CentralExtension A S E)
    (c : cocycle2Subgroup E B) :
    { β : S → B // ∀ x y : S, c.val (ext.π x) (ext.π y) = β x + β y - β (x * y) } :=
  ⟨Classical.choose (hS.2 B (pullbackCocycle ext c)),
    Classical.choose_spec (hS.2 B (pullbackCocycle ext c))⟩

private lemma trivialize_at_one {A S E B : Type} [AddCommGroup A] [Group S] [Group E]
    [AddCommGroup B] (ext : CentralExtension A S E) (c : cocycle2Subgroup E B)
    (β : S → B) (hβ : ∀ x y : S, c.val (ext.π x) (ext.π y) = β x + β y - β (x * y)) :
    β 1 = c.val 1 1 := by
  have h := hβ 1 1
  simp only [map_one, mul_one, add_sub_cancel_right] at h
  exact h.symm

private lemma trivialize_unique {A S E B : Type} [AddCommGroup A] [Group S] [Group E]
    [AddCommGroup B] (hS : IsSuperperfect S) (ext : CentralExtension A S E)
    (c : cocycle2Subgroup E B) (β₁ β₂ : S → B)
    (hβ₁ : ∀ x y : S, c.val (ext.π x) (ext.π y) = β₁ x + β₁ y - β₁ (x * y))
    (hβ₂ : ∀ x y : S, c.val (ext.π x) (ext.π y) = β₂ x + β₂ y - β₂ (x * y)) :
    ∀ x : S, β₁ x = β₂ x := by
  have hf : ∀ x y : S, (β₁ (x * y) - β₂ (x * y)) = (β₁ x - β₂ x) + (β₁ y - β₂ y) := by
    intro x y
    have h1 := hβ₁ x y
    have h2 := hβ₂ x y
    have h3 : β₁ x + β₁ y - β₁ (x * y) = β₂ x + β₂ y - β₂ (x * y) := h1.symm.trans h2
    have h4 : β₁ x + β₁ y + β₂ (x * y) = β₂ x + β₂ y + β₁ (x * y) := by
      have := congrArg (· + β₁ (x * y) + β₂ (x * y)) h3
      simp only [sub_add_cancel] at this
      rw [add_right_comm (β₂ x + β₂ y - β₂ (x * y)) (β₁ (x * y)) (β₂ (x * y)), sub_add_cancel] at this
      exact this
    have h5 : (β₁ x + β₁ y) - (β₂ x + β₂ y) = β₁ (x * y) - β₂ (x * y) :=
      sub_eq_sub_iff_add_eq_add.mpr (h4.trans (add_comm _ _))
    rw [← h5, add_sub_add_comm]
  intro x
  have hx0 : β₁ x - β₂ x = 0 :=
    (perfect_iff_hom_ab_trivial S).mp hS.1 B (fun y => β₁ y - β₂ y) hf x
  exact sub_eq_zero.mp hx0

private noncomputable def transgressHom {A S E B : Type} [AddCommGroup A] [Group S] [Group E]
    [AddCommGroup B] (hS : IsSuperperfect S) (ext : CentralExtension A S E) :
    cocycle2Subgroup E B →+ (A →+ B) where
  toFun c :=
    let β := (trivializePullback hS ext c).val
    let hβ := (trivializePullback hS ext c).property
    { toFun := fun a => β (ext.ι a) - c.val 1 1
      map_zero' := by
        rw [ext_ι_zero ext, trivialize_at_one ext c β hβ, sub_self]
      map_add' := fun a b => by
        have h := hβ (ext.ι a) (ext.ι b)
        rw [ext_π_ι ext a, ext_π_ι ext b, ← ext.ι_add a b] at h
        have h0 : β (ext.ι a) + β (ext.ι b) = c.val 1 1 + β (ext.ι (a + b)) :=
          eq_add_of_sub_eq h.symm
        have h1 : β (ext.ι (a + b)) = β (ext.ι a) + β (ext.ι b) - c.val 1 1 :=
          eq_sub_of_add_eq' h0.symm
        rw [h1, sub_sub, add_sub_add_comm] }
  map_zero' := by
    ext a
    change (trivializePullback hS ext 0).val (ext.ι a) - (0 : B) = 0
    have h0 : ∀ x : S, (trivializePullback hS ext (0 : cocycle2Subgroup E B)).val x = 0 :=
      trivialize_unique hS ext (0 : cocycle2Subgroup E B) _ (fun _ => 0)
        (trivializePullback hS ext (0 : cocycle2Subgroup E B)).property
        (fun _ _ => by simp)
    rw [h0 (ext.ι a), sub_zero]
  map_add' c₁ c₂ := by
    ext a
    let β₁ := (trivializePullback hS ext c₁).val
    let β₂ := (trivializePullback hS ext c₂).val
    have hβ12 : ∀ x y : S, (c₁ + c₂).val (ext.π x) (ext.π y) =
        (β₁ x + β₂ x) + (β₁ y + β₂ y) - (β₁ (x * y) + β₂ (x * y)) := by
      intro x y
      change c₁.val (ext.π x) (ext.π y) + c₂.val (ext.π x) (ext.π y) = _
      rw [(trivializePullback hS ext c₁).property x y, (trivializePullback hS ext c₂).property x y,
        ← add_sub_add_comm, add_add_add_comm]
    have heq := trivialize_unique hS ext (c₁ + c₂) (trivializePullback hS ext (c₁ + c₂)).val
      (fun x => β₁ x + β₂ x) (trivializePullback hS ext (c₁ + c₂)).property hβ12 (ext.ι a)
    change (trivializePullback hS ext (c₁ + c₂)).val (ext.ι a) - (c₁.val 1 1 + c₂.val 1 1) =
      (β₁ (ext.ι a) - c₁.val 1 1) + (β₂ (ext.ι a) - c₂.val 1 1)
    rw [heq, add_sub_add_comm]

private noncomputable def normalizedSection {A S E : Type} [AddCommGroup A] [Group S] [Group E]
    (ext : CentralExtension A S E) :
    { t : E → S // (∀ e : E, ext.π (t e) = e) ∧ t 1 = 1 } := by
  classical
  refine ⟨fun e => if e = 1 then 1 else Classical.choose (ext.π_surj e), fun e => ?_, by simp⟩
  by_cases he : e = 1
  · subst he; simp
  · simp only [he, ↓reduceIte]
    exact Classical.choose_spec (ext.π_surj e)

private noncomputable def factorSet {A S E : Type} [AddCommGroup A] [Group S] [Group E]
    (ext : CentralExtension A S E) (t : E → S) (ht : ∀ e : E, ext.π (t e) = e) :
    cocycle2Subgroup E A := by
  have hex : ∀ e₁ e₂ : E, ∃ a : A, ext.ι a = t e₁ * t e₂ * (t (e₁ * e₂))⁻¹ := by
    intro e₁ e₂
    rw [← ext.exact]
    simp only [map_mul, map_inv, ht, mul_inv_cancel]
  refine ⟨fun e₁ e₂ => Classical.choose (hex e₁ e₂), fun x y z => ?_⟩
  set f : E → E → A := fun e₁ e₂ => Classical.choose (hex e₁ e₂)
  have hf : ∀ e₁ e₂ : E, ext.ι (f e₁ e₂) = t e₁ * t e₂ * (t (e₁ * e₂))⁻¹ :=
    fun e₁ e₂ => Classical.choose_spec (hex e₁ e₂)
  have hmul : ∀ e₁ e₂ : E, t e₁ * t e₂ = ext.ι (f e₁ e₂) * t (e₁ * e₂) := by
    intro e₁ e₂
    rw [hf e₁ e₂, mul_assoc, inv_mul_cancel, mul_one]
  have hassoc1 : (t x * t y) * t z = ext.ι (f x y + f (x * y) z) * t (x * y * z) := by
    rw [hmul x y, mul_assoc, hmul (x * y) z, ← mul_assoc, ← ext.ι_add]
  have hassoc2 : t x * (t y * t z) = ext.ι (f y z + f x (y * z)) * t (x * (y * z)) := by
    rw [hmul y z, ← mul_assoc, ← ext.central (f y z) (t x), mul_assoc, hmul x (y * z),
      ← mul_assoc, ← ext.ι_add]
  have heq : ext.ι (f x y + f (x * y) z) = ext.ι (f y z + f x (y * z)) := by
    apply mul_right_cancel (b := t (x * y * z))
    rw [← hassoc1, mul_assoc, hassoc2, mul_assoc x y z]
  have hfeq : f x y + f (x * y) z = f y z + f x (y * z) := ext.ι_inj heq
  have hsub : (f y z + f x (y * z)) - (f (x * y) z + f x y) = 0 := by
    rw [add_comm (f (x * y) z) (f x y), hfeq, sub_self]
  rw [← hsub, add_sub_add_comm, add_sub_assoc]

private lemma transgress_ker_eq_coboundary {A S E B : Type} [AddCommGroup A] [Group S] [Group E]
    [AddCommGroup B] (hS : IsSuperperfect S) (ext : CentralExtension A S E) :
    (transgressHom hS ext).ker = coboundary2Subgroup E B := by
  ext c
  constructor
  · intro hc
    let β := (trivializePullback hS ext c).val
    let hβ := (trivializePullback hS ext c).property
    have hβA : ∀ a : A, β (ext.ι a) = c.val 1 1 := by
      intro a
      have ha : β (ext.ι a) - c.val 1 1 = 0 := congrArg (fun φ : A →+ B => φ a) hc
      exact sub_eq_zero.mp ha
    have hβinv : ∀ (a : A) (x : S), β (ext.ι a * x) = β x := by
      intro a x
      have h1 : c.val 1 1 = β (ext.ι a) + β x - β (ext.ι a * x) := by
        have h := hβ (ext.ι a) x
        rwa [ext_π_ι ext a, cocycle_one_left c (ext.π x)] at h
      rw [hβA a] at h1
      have h2 := eq_add_of_sub_eq h1.symm
      have h3 := congrArg (· - c.val 1 1) h2
      simpa only [add_sub_cancel_left] using h3.symm
    obtain ⟨t, ht, _⟩ := normalizedSection ext
    refine ⟨fun e => β (t e), fun e₁ e₂ => ?_⟩
    have hfib : ∀ x : S, β x = β (t (ext.π x)) := by
      intro x
      have hker : ext.π (x * (t (ext.π x))⁻¹) = 1 := by
        simp only [map_mul, map_inv, ht, mul_inv_cancel]
      rcases (ext.exact _).mp hker with ⟨a, ha⟩
      have hx : x = ext.ι a * t (ext.π x) := by
        rw [ha, mul_assoc, inv_mul_cancel, mul_one]
      calc β x = β (ext.ι a * t (ext.π x)) := congrArg β hx
        _ = β (t (ext.π x)) := hβinv a _
    have h1 : c.val e₁ e₂ = β (t e₁) + β (t e₂) - β (t e₁ * t e₂) := by
      have h := hβ (t e₁) (t e₂)
      rwa [ht e₁, ht e₂] at h
    rw [h1, hfib (t e₁ * t e₂), map_mul, ht e₁, ht e₂]
  · rintro ⟨γ, hγ⟩
    change transgressHom hS ext c = 0
    have hβγ : ∀ x y : S, c.val (ext.π x) (ext.π y) =
        γ (ext.π x) + γ (ext.π y) - γ (ext.π (x * y)) := by
      intro x y
      rw [map_mul, hγ (ext.π x) (ext.π y)]
    ext a
    change (trivializePullback hS ext c).val (ext.ι a) - c.val 1 1 = 0
    have heq := trivialize_unique hS ext c (trivializePullback hS ext c).val
      (fun x => γ (ext.π x)) (trivializePullback hS ext c).property hβγ (ext.ι a)
    have hc1 : c.val 1 1 = γ 1 := by
      have h := hγ 1 1
      simp only [mul_one, add_sub_cancel_right] at h
      exact h
    rw [heq, ext_π_ι ext a, hc1, sub_self]

private lemma transgress_surjective {A S E B : Type} [AddCommGroup A] [Group S] [Group E]
    [AddCommGroup B] (hS : IsSuperperfect S) (ext : CentralExtension A S E) :
    Function.Surjective (transgressHom (B := B) hS ext) := by
  obtain ⟨t, ht, ht1⟩ := normalizedSection ext
  set f := factorSet ext t ht
  have hmul : ∀ e₁ e₂ : E, t e₁ * t e₂ = ext.ι (f.val e₁ e₂) * t (e₁ * e₂) := by
    intro e₁ e₂
    have hex : ∀ x y : E, ∃ a : A, ext.ι a = t x * t y * (t (x * y))⁻¹ := fun x y => by
      rw [← ext.exact]; simp only [map_mul, map_inv, ht, mul_inv_cancel]
    have hf : ext.ι (f.val e₁ e₂) = t e₁ * t e₂ * (t (e₁ * e₂))⁻¹ :=
      Classical.choose_spec (hex e₁ e₂)
    rw [hf, mul_assoc, inv_mul_cancel, mul_one]
  have hf11 : f.val 1 1 = 0 := by
    apply ext.ι_inj
    have h := hmul 1 1
    rw [mul_one, ht1, mul_one, mul_one] at h
    rw [ext_ι_zero ext]
    exact h.symm
  have hα_ex : ∀ x : S, ∃ a : A, ext.ι a = x * (t (ext.π x))⁻¹ := by
    intro x
    rw [← ext.exact]
    simp only [map_mul, map_inv, ht, mul_inv_cancel]
  set α : S → A := fun x => Classical.choose (hα_ex x)
  have hα : ∀ x : S, x = ext.ι (α x) * t (ext.π x) := by
    intro x
    have h := Classical.choose_spec (hα_ex x)
    rw [h, mul_assoc, inv_mul_cancel, mul_one]
  have hα_ι : ∀ a : A, α (ext.ι a) = a := by
    intro a
    apply ext.ι_inj
    have h := hα (ext.ι a)
    rw [ext_π_ι ext a, ht1, mul_one] at h
    exact h.symm
  have hα_mul : ∀ x y : S, α (x * y) = α x + α y + f.val (ext.π x) (ext.π y) := by
    intro x y
    apply ext.ι_inj
    apply mul_right_cancel (b := t (ext.π (x * y)))
    rw [← hα (x * y)]
    calc x * y = (ext.ι (α x) * t (ext.π x)) * (ext.ι (α y) * t (ext.π y)) := by
            rw [← hα x, ← hα y]
      _ = ext.ι (α x) * (ext.ι (α y) * (t (ext.π x) * t (ext.π y))) := by
            rw [mul_assoc, ← mul_assoc (t (ext.π x)), ← ext.central (α y) (t (ext.π x)),
              mul_assoc]
      _ = ext.ι (α x + α y) * (ext.ι (f.val (ext.π x) (ext.π y)) * t (ext.π (x * y))) := by
            rw [← mul_assoc, ← ext.ι_add, hmul (ext.π x) (ext.π y), map_mul]
      _ = ext.ι (α x + α y + f.val (ext.π x) (ext.π y)) * t (ext.π (x * y)) := by
            rw [← mul_assoc, ← ext.ι_add]
  intro χ
  let c : cocycle2Subgroup E B :=
    ⟨fun e₁ e₂ => -(χ (f.val e₁ e₂)), fun x y z => by
      have h := f.property x y z
      have hχ := congrArg χ h
      simp only [map_sub, map_add, map_zero] at hχ
      calc -χ (f.val y z) - -χ (f.val (x * y) z) + -χ (f.val x (y * z)) - -χ (f.val x y)
          = -(χ (f.val y z) - χ (f.val (x * y) z)) + -(χ (f.val x (y * z)) - χ (f.val x y)) := by
              simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc]
        _ = -(χ (f.val y z) - χ (f.val (x * y) z) + (χ (f.val x (y * z)) - χ (f.val x y))) :=
              (neg_add _ _).symm
        _ = -(χ (f.val y z) - χ (f.val (x * y) z) + χ (f.val x (y * z)) - χ (f.val x y)) := by
              rw [add_sub_assoc]
        _ = 0 := by rw [hχ, neg_zero]⟩
  refine ⟨c, ?_⟩
  have hβχ : ∀ x y : S, c.val (ext.π x) (ext.π y) = χ (α x) + χ (α y) - χ (α (x * y)) := by
    intro x y
    change -(χ (f.val (ext.π x) (ext.π y))) = χ (α x) + χ (α y) - χ (α (x * y))
    rw [hα_mul x y, map_add, map_add, sub_add_eq_sub_sub, sub_self, zero_sub]
  ext a
  change (trivializePullback hS ext c).val (ext.ι a) - c.val 1 1 = χ a
  have heq := trivialize_unique hS ext c (trivializePullback hS ext c).val
    (fun x => χ (α x)) (trivializePullback hS ext c).property hβχ (ext.ι a)
  have hc11 : c.val 1 1 = 0 := by
    change -(χ (f.val 1 1)) = 0
    rw [hf11, map_zero, neg_zero]
  rw [heq, hα_ι a, hc11, sub_zero]

private noncomputable def schurTransgressionEquiv {A S E B : Type} [AddCommGroup A] [Group S]
    [Group E] [AddCommGroup B] (hS : IsSuperperfect S) (ext : CentralExtension A S E) :
    H2 E B ≃+ (A →+ B) := by
  let φ : H2 E B →+ (A →+ B) :=
    QuotientAddGroup.lift (coboundary2Subgroup E B) (transgressHom hS ext) (by
      intro c hc
      have hker : c ∈ (transgressHom hS ext).ker := by
        rw [transgress_ker_eq_coboundary hS ext]; exact hc
      exact hker)
  refine AddEquiv.ofBijective φ ⟨?_, ?_⟩
  · intro q₁ q₂ hq
    refine QuotientAddGroup.induction_on q₁ (fun c₁ => ?_) hq
    refine QuotientAddGroup.induction_on q₂ (fun c₂ => ?_)
    intro h
    have hsub : transgressHom hS ext (c₁ - c₂) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr h
    have hmem : c₁ - c₂ ∈ coboundary2Subgroup E B := by
      rw [← transgress_ker_eq_coboundary hS ext]
      exact hsub
    refine QuotientAddGroup.eq.mpr ?_
    have heq : -c₁ + c₂ = -(c₁ - c₂) := by rw [neg_sub, sub_eq_add_neg, add_comm]
    rw [heq]
    exact (coboundary2Subgroup E B).neg_mem hmem
  · intro χ
    rcases transgress_surjective hS ext χ with ⟨c, rfl⟩
    exact ⟨QuotientAddGroup.mk c, rfl⟩

/-! ### Part 3: Superperfect Rigidity and the n = 4 Central-Extension Obstruction -/

private lemma exists_unique_section {A SE S : Type} [AddCommGroup A] [Group SE] [Group S]
    (hS : IsSuperperfect S) (ext : CentralExtension A SE S) :
    ∃! s : S →* SE, ∀ x : S, ext.π (s x) = x := by
  obtain ⟨t, ht, _⟩ := normalizedSection ext
  set f := factorSet ext t ht
  have hmul : ∀ x y : S, t x * t y = ext.ι (f.val x y) * t (x * y) := by
    intro x y
    have hex : ∀ u v : S, ∃ a : A, ext.ι a = t u * t v * (t (u * v))⁻¹ := fun u v => by
      rw [← ext.exact]; simp only [map_mul, map_inv, ht, mul_inv_cancel]
    have hf : ext.ι (f.val x y) = t x * t y * (t (x * y))⁻¹ :=
      Classical.choose_spec (hex x y)
    rw [hf, mul_assoc, inv_mul_cancel, mul_one]
  rcases hS.2 A f with ⟨β, hβ⟩
  let s : S →* SE :=
    { toFun := fun x => ext.ι (-β x) * t x
      map_one' := by
        have h1 : ext.π (ext.ι (-β 1) * t 1) = 1 := by
          rw [map_mul, ext_π_ι ext, ht 1, one_mul]
        have hmul1 : (ext.ι (-β 1) * t 1) * (ext.ι (-β 1) * t 1) = ext.ι (-β 1) * t 1 := by
          calc (ext.ι (-β 1) * t 1) * (ext.ι (-β 1) * t 1)
              = ext.ι (-β 1) * (ext.ι (-β 1) * (t 1 * t 1)) := by
                  rw [mul_assoc, ← mul_assoc (t 1), ← ext.central (-β 1) (t 1), mul_assoc]
            _ = ext.ι (-β 1 + -β 1 + f.val 1 1) * t (1 * 1) := by
                  rw [← mul_assoc, ← ext.ι_add, hmul 1 1, ← mul_assoc, ← ext.ι_add]
            _ = ext.ι (-β 1) * t 1 := by
                  rw [hβ 1 1, mul_one]
                  have heq : -β 1 + -β 1 + (β 1 + β 1 - β 1) = -β 1 := by
                    rw [add_sub_cancel_right, add_assoc, neg_add_cancel, add_zero]
                  rw [heq]
        have h1' : (ext.ι (-β 1) * t 1) * (ext.ι (-β 1) * t 1) = (ext.ι (-β 1) * t 1) * 1 := by
          rw [mul_one]; exact hmul1
        exact mul_left_cancel h1'
      map_mul' := fun x y => by
        calc ext.ι (-β (x * y)) * t (x * y)
            = ext.ι (-β x + -β y + f.val x y) * t (x * y) := by
                have heq : -β x + -β y + f.val x y = -β (x * y) := by
                  rw [hβ x y, sub_eq_add_neg, ← add_assoc, ← add_assoc,
                    add_assoc (-β x) (-β y) (β x), add_comm (-β y) (β x), ← add_assoc,
                    neg_add_cancel, zero_add, neg_add_cancel, zero_add]
                rw [heq]
          _ = ext.ι (-β x) * (ext.ι (-β y) * (ext.ι (f.val x y) * t (x * y))) := by
                rw [ext.ι_add, ext.ι_add, mul_assoc, mul_assoc]
          _ = ext.ι (-β x) * (ext.ι (-β y) * (t x * t y)) := by rw [← hmul x y]
          _ = (ext.ι (-β x) * t x) * (ext.ι (-β y) * t y) := by
                rw [mul_assoc, ← mul_assoc (t x), ← ext.central (-β y) (t x), mul_assoc] }
  have hs_sec : ∀ x : S, ext.π (s x) = x := fun x => by
    change ext.π (ext.ι (-β x) * t x) = x
    rw [map_mul, ext_π_ι ext, ht x, one_mul]
  refine ⟨s, hs_sec, ?_⟩
  intro s' hs'
  have hδ_ex : ∀ x : S, ∃ a : A, ext.ι a = s' x * (s x)⁻¹ := by
    intro x
    rw [← ext.exact]
    simp only [map_mul, map_inv, hs' x, hs_sec x, mul_inv_cancel]
  set δ : S → A := fun x => Classical.choose (hδ_ex x)
  have hδ : ∀ x : S, ext.ι (δ x) = s' x * (s x)⁻¹ := fun x => Classical.choose_spec (hδ_ex x)
  have hδ_mul : ∀ x y : S, δ (x * y) = δ x + δ y := by
    intro x y
    apply ext.ι_inj
    have hs'_eq : ∀ u : S, s' u = ext.ι (δ u) * s u := by
      intro u; rw [hδ u, mul_assoc, inv_mul_cancel, mul_one]
    apply mul_right_cancel (b := s (x * y))
    rw [← hs'_eq (x * y), map_mul, hs'_eq x, hs'_eq y, map_mul]
    rw [ext.ι_add, mul_assoc, mul_assoc, ← mul_assoc (s x), ← ext.central (δ y) (s x), mul_assoc]
  ext x
  have h0 : δ x = 0 := (perfect_iff_hom_ab_trivial S).mp hS.1 A δ hδ_mul x
  have h1 : s' x * (s x)⁻¹ = 1 := by rw [← hδ x, h0, ext_ι_zero ext]
  exact eq_of_mul_inv_eq_one h1

private noncomputable def splitCentralExtensionEquiv {A SE S : Type} [AddCommGroup A]
    [Group SE] [Group S] (ext : CentralExtension A SE S)
    (s : S →* SE) (hs : ∀ x : S, ext.π (s x) = x) :
    SE ≃* (Multiplicative A × S) := by
  have hα_ex : ∀ e : SE, ∃ a : A, ext.ι a = e * (s (ext.π e))⁻¹ := by
    intro e
    rw [← ext.exact]
    simp only [map_mul, map_inv, hs, mul_inv_cancel]
  set α : SE → A := fun e => Classical.choose (hα_ex e)
  have hα : ∀ e : SE, e = ext.ι (α e) * s (ext.π e) := by
    intro e
    have h := Classical.choose_spec (hα_ex e)
    rw [h, mul_assoc, inv_mul_cancel, mul_one]
  have hα_mul : ∀ e₁ e₂ : SE, α (e₁ * e₂) = α e₁ + α e₂ := by
    intro e₁ e₂
    apply ext.ι_inj
    apply mul_right_cancel (b := s (ext.π (e₁ * e₂)))
    rw [← hα (e₁ * e₂)]
    calc e₁ * e₂ = (ext.ι (α e₁) * s (ext.π e₁)) * (ext.ι (α e₂) * s (ext.π e₂)) := by
            rw [← hα e₁, ← hα e₂]
      _ = ext.ι (α e₁ + α e₂) * s (ext.π (e₁ * e₂)) := by
            rw [ext.ι_add, map_mul, map_mul, mul_assoc, mul_assoc,
              ← mul_assoc (s (ext.π e₁)), ← ext.central (α e₂) (s (ext.π e₁)), mul_assoc]
  exact
    { toFun := fun e => (Multiplicative.ofAdd (α e), ext.π e)
      invFun := fun p => ext.ι (Multiplicative.toAdd p.1) * s p.2
      left_inv := fun e => (hα e).symm
      right_inv := fun p => by
        apply Prod.ext
        · change Multiplicative.ofAdd (α (ext.ι (Multiplicative.toAdd p.1) * s p.2)) = p.1
          have h : α (ext.ι (Multiplicative.toAdd p.1) * s p.2) = Multiplicative.toAdd p.1 := by
            apply ext.ι_inj
            apply mul_right_cancel (b := s (ext.π (ext.ι (Multiplicative.toAdd p.1) * s p.2)))
            rw [← hα, map_mul, ext_π_ι ext, hs p.2, one_mul]
          rw [h]; rfl
        · change ext.π (ext.ι (Multiplicative.toAdd p.1) * s p.2) = p.2
          rw [map_mul, ext_π_ι ext, hs p.2, one_mul]
      map_mul' := fun e₁ e₂ => by
        apply Prod.ext
        · change Multiplicative.ofAdd (α (e₁ * e₂)) =
            Multiplicative.ofAdd (α e₁) * Multiplicative.ofAdd (α e₂)
          rw [hα_mul e₁ e₂]; rfl
        · exact map_mul ext.π e₁ e₂ }

private def homologySplitEquiv {A SE S : Type} [AddCommGroup A] [Group SE] [Group S]
    (ext : CentralExtension A SE S) (s : S →* SE) (hs : ∀ x : S, ext.π (s x) = x)
    (F : GroupHomologyFunctor) :
    letI : AddCommGroup (F.obj SE) := F.instAddCommGroup SE
    letI : AddCommGroup (F.obj S) := F.instAddCommGroup S
    F.obj SE ≃+ (F.obj S × (F.map ext.π).ker) := by
  letI : AddCommGroup (F.obj SE) := F.instAddCommGroup SE
  letI : AddCommGroup (F.obj S) := F.instAddCommGroup S
  have hpj : ∀ v : F.obj S, F.map ext.π (F.map s v) = v := by
    intro v
    rw [← F.map_comp s ext.π v]
    have hcomp : ext.π.comp s = MonoidHom.id S := by ext x; exact hs x
    rw [hcomp, F.map_id S v]
  exact
    { toFun := fun w => (F.map ext.π w, ⟨w - F.map s (F.map ext.π w), by
        change F.map ext.π (w - F.map s (F.map ext.π w)) = 0
        rw [map_sub, hpj, sub_self]⟩)
      invFun := fun p => F.map s p.1 + p.2.val
      left_inv := fun w => by
        dsimp only
        rw [add_sub_cancel]
      right_inv := fun p => by
        apply Prod.ext
        · change F.map ext.π (F.map s p.1 + p.2.val) = p.1
          rw [map_add, hpj, p.2.property, add_zero]
        · apply Subtype.ext
          change (F.map s p.1 + p.2.val) - F.map s (F.map ext.π (F.map s p.1 + p.2.val)) = p.2.val
          rw [map_add, hpj, p.2.property, add_zero, add_sub_cancel_left]
      map_add' := fun w₁ w₂ => by
        apply Prod.ext
        · exact map_add (F.map ext.π) w₁ w₂
        · apply Subtype.ext
          change (w₁ + w₂) - F.map s (F.map ext.π (w₁ + w₂)) =
            (w₁ - F.map s (F.map ext.π w₁)) + (w₂ - F.map s (F.map ext.π w₂))
          rw [map_add, map_add, add_sub_add_comm] }

private lemma superperfect_central_extension_rigidity {A SE S : Type} [AddCommGroup A]
    [Group SE] [Group S] (hS : IsSuperperfect S) (ext : CentralExtension A SE S) :
    (∃! s : S →* SE, ∀ x : S, ext.π (s x) = x) ∧
    Nonempty (SE ≃* (Multiplicative A × S)) ∧
    ((∃ a : A, a ≠ 0) → ¬ IsPerfect SE) ∧
    (∀ F : GroupHomologyFunctor,
      letI : AddCommGroup (F.obj SE) := F.instAddCommGroup SE
      letI : AddCommGroup (F.obj S) := F.instAddCommGroup S
      Nonempty (F.obj SE ≃+ (F.obj S × (F.map ext.π).ker)) ∧
      ((∃ v : F.obj S, v ≠ 0) → ∃ w : F.obj SE, w ≠ 0)) := by
  rcases exists_unique_section hS ext with ⟨s, hs, huniq⟩
  let eSplit := splitCentralExtensionEquiv ext s hs
  refine ⟨⟨s, hs, huniq⟩, ⟨eSplit⟩, ?_, ?_⟩
  · rintro ⟨a, ha⟩ hperf
    let f : SE → A := fun e => Multiplicative.toAdd (eSplit e).1
    have hf : ∀ x y : SE, f (x * y) = f x + f y := by
      intro x y
      change Multiplicative.toAdd (eSplit (x * y)).1 =
        Multiplicative.toAdd (eSplit x).1 + Multiplicative.toAdd (eSplit y).1
      rw [map_mul]
      rfl
    have h0 : f (ext.ι a) = 0 := (perfect_iff_hom_ab_trivial SE).mp hperf A f hf (ext.ι a)
    have hfa : f (ext.ι a) = a := by
      have h1 : eSplit (ext.ι a) = (Multiplicative.ofAdd a, 1) := by
        apply eSplit.symm.injective
        rw [MulEquiv.symm_apply_apply]
        change ext.ι a = ext.ι a * s 1
        rw [map_one, mul_one]
      change Multiplicative.toAdd (eSplit (ext.ι a)).1 = a
      rw [h1]; rfl
    exact ha (hfa.symm.trans h0)
  · intro F
    let : AddCommGroup (F.obj SE) := F.instAddCommGroup SE
    let : AddCommGroup (F.obj S) := F.instAddCommGroup S
    refine ⟨⟨homologySplitEquiv ext s hs F⟩, ?_⟩
    rintro ⟨v, hv⟩
    refine ⟨F.map s v, ?_⟩
    intro h0
    have hpj : F.map ext.π (F.map s v) = v := by
      rw [← F.map_comp s ext.π v]
      have hcomp : ext.π.comp s = MonoidHom.id S := by ext x; exact hs x
      rw [hcomp, F.map_id S v]
    rw [h0, map_zero] at hpj
    exact hv hpj.symm

end OMA.S_mo_273960

theorem OMA.solution : type_of% @OMA.S_mo_273960.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _
    exact OMA.S_mo_273960.perfect_iff_hom_ab_trivial G
  · intro A S E B _ _ _ _ hS ext
    exact ⟨OMA.S_mo_273960.schurTransgressionEquiv hS ext⟩
  · intro A SE S _ _ _ hS ext
    exact OMA.S_mo_273960.superperfect_central_extension_rigidity hS ext
  · exact ⟨by decide, by decide⟩
