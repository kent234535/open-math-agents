import OMAStatements.S_mo_107876

/-!
# Disproof of the σ-compactness claim for distal locally compact flows (`mo-107876`)

We exhibit a counterexample: `G = Circle` equipped with the discrete topology
acting faithfully and isometrically (hence distally) by complex multiplication on
`X = Metric.sphere (0 : ℂ) 1`. Since `Circle` is uncountable and compact subsets
of a discrete space are finite, `G` is not σ-compact.
-/

namespace OMA.P_mo_107876

open TopologicalSpace

private structure DiscCircle where
  val : Circle

private noncomputable instance : Group DiscCircle where
  mul a b := ⟨a.val * b.val⟩
  mul_assoc a b c := congrArg DiscCircle.mk (mul_assoc a.val b.val c.val)
  one := ⟨1⟩
  one_mul a := congrArg DiscCircle.mk (one_mul a.val)
  mul_one a := congrArg DiscCircle.mk (mul_one a.val)
  inv a := ⟨a.val⁻¹⟩
  inv_mul_cancel a := congrArg DiscCircle.mk (inv_mul_cancel a.val)

private instance instTopDiscCircle : TopologicalSpace DiscCircle := ⊥

private lemma disc_discrete : DiscreteTopology DiscCircle := ⟨rfl⟩

private lemma disc_top_group : @IsTopologicalGroup DiscCircle instTopDiscCircle _ :=
  have := disc_discrete
  { continuous_mul := continuous_of_discreteTopology
    continuous_inv := continuous_of_discreteTopology }

private lemma disc_locally_compact : @LocallyCompactSpace DiscCircle instTopDiscCircle :=
  have := disc_discrete
  inferInstance

private noncomputable abbrev UnitSphereC : Type := Metric.sphere (0 : ℂ) 1

private lemma sphere_compact : CompactSpace UnitSphereC :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : ℂ) 1)

private noncomputable instance instMulActionDisc : MulAction DiscCircle UnitSphereC where
  smul g x := ⟨(g.val : ℂ) * (x : ℂ), by simp [Circle.norm_coe]⟩
  one_smul x := Subtype.ext (by
    change ((1 : Circle) : ℂ) * (x : ℂ) = (x : ℂ)
    simp)
  mul_smul g h x := Subtype.ext (by
    change ((g.val * h.val : Circle) : ℂ) * (x : ℂ) = (g.val : ℂ) * ((h.val : ℂ) * (x : ℂ))
    simp [Circle.coe_mul, mul_assoc])

private lemma disc_cont_smul :
    @ContinuousSMul DiscCircle UnitSphereC instMulActionDisc.toSMul instTopDiscCircle _ := by
  have := disc_discrete
  refine ⟨continuous_prod_of_discrete_left.mpr fun g => ?_⟩
  refine Continuous.subtype_mk ?_ _
  exact (continuous_const : Continuous fun _ : UnitSphereC => (g.val : ℂ)).mul
    continuous_subtype_val

private lemma disc_faithful : FaithfulSMul DiscCircle UnitSphereC :=
  ⟨fun {g₁ g₂} h => by
    have h1 := congrArg (fun z : UnitSphereC => (z : ℂ)) (h ⟨(1 : ℂ), by simp⟩)
    change (g₁.val : ℂ) * (1 : ℂ) = (g₂.val : ℂ) * (1 : ℂ) at h1
    rw [mul_one, mul_one] at h1
    cases g₁; cases g₂
    congr 1
    exact Subtype.ext h1⟩

private lemma disc_distal :
    ∀ x y : UnitSphereC, x ≠ y →
      ∃ ε : ℝ, 0 < ε ∧ ∀ g : DiscCircle, ε ≤ dist (g • x) (g • y) := by
  intro x y hxy
  refine ⟨dist x y, dist_pos.mpr hxy, fun g => le_of_eq ?_⟩
  rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
  change ‖(x : ℂ) - (y : ℂ)‖ = ‖(g.val : ℂ) * (x : ℂ) - (g.val : ℂ) * (y : ℂ)‖
  rw [← mul_sub, norm_mul, Circle.norm_coe, one_mul]

private lemma not_sigma_compact_disc :
    ¬ @SigmaCompactSpace DiscCircle instTopDiscCircle := by
  intro hσ
  have := disc_discrete
  rcases hσ.exists_compact_covering with ⟨K, hKc, hKu⟩
  have hfin : ∀ n, (K n).Finite := fun n => (hKc n).finite_of_discrete
  have hcount_univ : (Set.univ : Set DiscCircle).Countable := by
    rw [← hKu]
    exact Set.countable_iUnion fun n => (hfin n).countable
  have hcount_disc : Countable DiscCircle := Set.countable_univ_iff.mp hcount_univ
  let f : Set.Ioo (0 : ℝ) 1 → DiscCircle := fun t => ⟨Circle.exp t.1⟩
  have hf_inj : Function.Injective f := by
    intro t₁ t₂ ht
    have hval : Complex.exp (t₁.1 * Complex.I) = Complex.exp (t₂.1 * Complex.I) := by
      have h1 := congrArg (fun z : DiscCircle => (z.val : ℂ)) ht
      simpa [f, Circle.coe_exp] using h1
    rw [Complex.exp_eq_exp_iff_exists_int] at hval
    rcases hval with ⟨k, hk⟩
    have hk' : (t₁.1 : ℂ) * Complex.I =
        ((t₂.1 + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      calc
        (t₁.1 : ℂ) * Complex.I = t₂.1 * Complex.I + k * (2 * Real.pi * Complex.I) := hk
        _ = ((t₂.1 + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
          push_cast
          ring
    have him := congrArg Complex.im hk'
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero] at him
    have hk0 : k = 0 := by
      rcases t₁.2 with ⟨ht1_0, ht1_1⟩
      rcases t₂.2 with ⟨ht2_0, ht2_1⟩
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      by_contra hkne
      rcases Int.lt_or_gt_of_ne hkne with hneg | hpos
      · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
        nlinarith
      · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hpos
        nlinarith
    rw [hk0] at him
    simp only [Int.cast_zero, zero_mul, add_zero] at him
    exact Subtype.ext him
  have hcount_Ioo : Countable (Set.Ioo (0 : ℝ) 1) := hf_inj.countable
  have hcard : Cardinal.mk (Set.Ioo (0 : ℝ) 1) ≤ Cardinal.aleph0 :=
    Cardinal.le_aleph0_iff_set_countable.mpr (Set.countable_coe_iff.mp hcount_Ioo)
  rw [Cardinal.mk_Ioo_real zero_lt_one] at hcard
  exact (not_le_of_gt Cardinal.aleph0_lt_continuum) hcard

end OMA.P_mo_107876

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_107876.main) := by
  intro h
  exact OMA.P_mo_107876.not_sigma_compact_disc
    (h OMA.P_mo_107876.DiscCircle OMA.P_mo_107876.UnitSphereC inferInstance
      OMA.P_mo_107876.instTopDiscCircle inferInstance
      OMA.P_mo_107876.instMulActionDisc
      OMA.P_mo_107876.disc_top_group
      OMA.P_mo_107876.disc_locally_compact
      ⟨⟨1, by simp⟩⟩ OMA.P_mo_107876.sphere_compact
      OMA.P_mo_107876.disc_cont_smul
      OMA.P_mo_107876.disc_faithful
      OMA.P_mo_107876.disc_distal)
