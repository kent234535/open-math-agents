import OMAStatements.S_mo_130823

open OMA.S_mo_130823
open scoped BigOperators

namespace OMA.PavingProof

variable {r : ℕ}

private abbrev Slope (r : ℕ) := Space r →ₗ[ℝ] ℝ

private def Supports (B : Form r) (a : Slope r) (b : ℝ) : Prop :=
  ∀ z : Lattice r, a (latticePoint z) + b ≤ height B (latticePoint z)

private def contacts (B : Form r) (a : Slope r) (b : ℝ) : Set (Space r) :=
  latticePoint '' {z | a (latticePoint z) + b = height B (latticePoint z)}

@[simp] private lemma point_zero : latticePoint (0 : Lattice r) = 0 := by
  ext i
  simp [latticePoint]

@[simp] private lemma point_add (x y : Lattice r) :
    latticePoint (x + y) = latticePoint x + latticePoint y := by
  ext i
  simp [latticePoint]

@[simp] private lemma point_neg (x : Lattice r) :
    latticePoint (-x) = -latticePoint x := by
  ext i
  simp [latticePoint]

@[simp] private lemma height_zero (B : Form r) : height B 0 = 0 := by
  simp [height]

@[simp] private lemma height_neg (B : Form r) (x : Space r) :
    height B (-x) = height B x := by
  simp [height]

private lemma height_nonneg {B : Form r} (hB : PositiveSymmetric B) (x : Space r) :
    0 ≤ height B x := by
  by_cases hx : x = 0
  · simp [hx]
  · exact (hB.2 x hx).le

private lemma affine_sum {I : Type} [Fintype I] (a : Slope r) (b : ℝ)
    (w : I → ℝ) (x : I → Space r) (hw : ∑ i, w i = 1) :
    a (∑ i, w i • x i) + b = ∑ i, w i * (a (x i) + b) := by
  simp only [map_sum, map_smul, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    ← Finset.sum_mul, hw, one_mul]

private lemma lift_support {B : Form r} {a : Slope r} {b : ℝ} :
    (∀ p ∈ liftedHull B, a p.1 + b ≤ p.2) ↔ Supports B a b := by
  constructor
  · intro h z
    exact h _ (subset_convexHull ℝ _ ⟨z, rfl⟩)
  · intro h p hp
    obtain ⟨I, _, w, v, hw₀, hw₁, hv, rfl⟩ :=
      mem_convexHull_iff_exists_fintype.mp hp
    change a ((∑ i, w i • v i).1) + b ≤ (∑ i, w i • v i).2
    rw [Prod.fst_sum, Prod.snd_sum]
    change a (∑ i, w i • (v i).1) + b ≤ ∑ i, w i * (v i).2
    rw [affine_sum a b w _ hw₁]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw₀ i)
    obtain ⟨z, hz⟩ := hv i
    rw [← hz]
    exact h z

private lemma contact_hull {B : Form r} {a : Slope r} {b : ℝ}
    (h : Supports B a b) :
    Prod.fst '' {p ∈ liftedHull B | a p.1 + b = p.2} =
      convexHull ℝ (contacts B a b) := by
  classical
  ext x
  constructor
  · rintro ⟨p, ⟨hp, he⟩, rfl⟩
    obtain ⟨I, _, w, v, hw₀, hw₁, hv, rfl⟩ :=
      mem_convexHull_iff_exists_fintype.mp hp
    have hnonneg (i : I) : 0 ≤ w i * ((v i).2 - (a (v i).1 + b)) := by
      obtain ⟨z, hz⟩ := hv i
      rw [← hz]
      exact mul_nonneg (hw₀ i) (sub_nonneg.mpr (h z))
    change a ((∑ i, w i • v i).1) + b = (∑ i, w i • v i).2 at he
    rw [Prod.fst_sum, Prod.snd_sum] at he
    change a (∑ i, w i • (v i).1) + b = ∑ i, w i * (v i).2 at he
    rw [affine_sum a b w _ hw₁] at he
    have hzero : ∑ i, w i * ((v i).2 - (a (v i).1 + b)) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, he, sub_self]
    have hcontact (i : I) (hi : 0 < w i) : (v i).1 ∈ contacts B a b := by
      have hz₀ := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnonneg j)).mp
        hzero i (Finset.mem_univ i)
      have hi' : a (v i).1 + b = (v i).2 :=
        (sub_eq_zero.mp ((mul_eq_zero.mp hz₀).resolve_left hi.ne')).symm
      obtain ⟨z, hz⟩ := hv i
      rw [← hz] at hi' ⊢
      exact ⟨z, hi', rfl⟩
    let active : Finset I := Finset.univ.filter fun i => 0 < w i
    have ha₁ : ∑ i ∈ active, w i = 1 := by
      rw [Finset.sum_filter]
      convert hw₁ using 1
      exact Finset.sum_congr rfl fun i _ => by
        by_cases hi : 0 < w i
        · simp [hi]
        · simp [le_antisymm (le_of_not_gt hi) (hw₀ i)]
    have ha₂ : ∑ i ∈ active, w i • (v i).1 = (∑ i, w i • v i).1 := by
      rw [Prod.fst_sum, Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ => by
        by_cases hi : 0 < w i
        · simp [hi]
        · simp [le_antisymm (le_of_not_gt hi) (hw₀ i)]
    rw [← ha₂, ← Finset.centerMass_eq_of_sum_1 _ _ ha₁]
    exact active.centerMass_mem_convexHull (fun i _ => hw₀ i) (by rw [ha₁]; norm_num)
      (fun i hi => hcontact i (Finset.mem_filter.mp hi).2)
  · intro hx
    obtain ⟨I, _, w, v, hw₀, hw₁, hv, hsum⟩ :=
      mem_convexHull_iff_exists_fintype.mp hx
    let p : I → Space r × ℝ := fun i => (v i, a (v i) + b)
    have hp (i : I) : p i ∈ Set.range (fun z : Lattice r =>
        (latticePoint z, height B (latticePoint z))) := by
      obtain ⟨z, hz, hzi⟩ := hv i
      refine ⟨z, Prod.ext hzi ?_⟩
      change height B (latticePoint z) = a (v i) + b
      rw [← hzi]
      exact hz.symm
    refine ⟨∑ i, w i • p i, ⟨mem_convexHull_of_exists_fintype w p hw₀ hw₁ hp rfl, ?_⟩, ?_⟩
    · rw [Prod.fst_sum, Prod.snd_sum]
      exact affine_sum a b w v hw₁
    · rw [Prod.fst_sum]
      exact hsum

private lemma lower_iff {B : Form r} {P : Set (Space r)} :
    P ∈ lowerCells B ↔ P.Nonempty ∧ ∃ (a : Slope r) (b : ℝ),
      Supports B a b ∧ P = convexHull ℝ (contacts B a b) := by
  change (P.Nonempty ∧ ∃ (a : Slope r) (b : ℝ),
    (∀ p ∈ liftedHull B, a p.1 + b ≤ p.2) ∧
    P = Prod.fst '' {p ∈ liftedHull B | a p.1 + b = p.2}) ↔ _
  constructor
  · rintro ⟨hP, a, b, ha, hp⟩
    exact ⟨hP, a, b, lift_support.mp ha, hp.trans (contact_hull (lift_support.mp ha))⟩
  · rintro ⟨hP, a, b, ha, hp⟩
    exact ⟨hP, a, b, lift_support.mpr ha, hp.trans (contact_hull ha).symm⟩

private lemma lower_contains_lattice {B : Form r} {P : Set (Space r)}
    (hP : P ∈ lowerCells B) : ∃ z : Lattice r, latticePoint z ∈ P := by
  obtain ⟨hn, a, b, _, rfl⟩ := lower_iff.mp hP
  have hc := (convexHull_nonempty_iff.mp hn)
  obtain ⟨_, z, _, rfl⟩ := hc
  exact ⟨z, subset_convexHull ℝ _ ⟨z, ‹_›, rfl⟩⟩

private lemma mem_box_iff {R : ℕ} {z : Lattice r} :
    z ∈ latticeBox r R ↔ ‖latticePoint z‖ ≤ (R : ℝ) := by
  rw [pi_norm_le_iff_of_nonneg (Nat.cast_nonneg R)]
  simp only [latticeBox, Fintype.mem_piFinset, Finset.mem_Icc, latticePoint, Real.norm_eq_abs, abs_le]
  norm_cast

private lemma basis_expansion (x : Space r) : ∑ i, x i • unitVector i = x := by
  ext j
  simp [unitVector, Pi.single_apply, Finset.sum_apply, Pi.smul_apply]

private lemma bounded_slope {B : Form r} {a : Slope r}
    {R : ℕ} (hR : 1 ≤ R)
    (ha : ∀ z ∈ latticeBox r R, a (latticePoint z) ≤ height B (latticePoint z))
    (x : Space r) :
    a x ≤ (∑ i : Fin r, height B (unitVector i)) * ‖x‖ := by
  have hunit (i : Fin r) : |a (unitVector i)| ≤ height B (unitVector i) := by
    let z : Lattice r := Pi.single i 1
    have hz : latticePoint z = unitVector i := by
      ext j
      simp [z, latticePoint, unitVector, Pi.single_apply]
    have hzbox : z ∈ latticeBox r R := by
      simp only [latticeBox, Fintype.mem_piFinset, Finset.mem_Icc]
      intro j
      have hRi : (1 : ℤ) ≤ R := by exact_mod_cast hR
      simp only [z, Pi.single_apply]
      split <;> omega
    have hnbox : -z ∈ latticeBox r R := by
      rw [mem_box_iff, point_neg, norm_neg, ← mem_box_iff]
      exact hzbox
    have hp := ha z hzbox
    have hn := ha (-z) hnbox
    rw [hz] at hp
    rw [point_neg, hz, height_neg, map_neg] at hn
    exact abs_le.mpr ⟨by linarith, hp⟩
  calc
    a x = ∑ i, x i * a (unitVector i) := by
      conv_lhs => rw [← basis_expansion x]
      simp only [map_sum, map_smul, smul_eq_mul]
    _ ≤ ∑ i, height B (unitVector i) * ‖x‖ := by
      refine Finset.sum_le_sum fun i _ => ?_
      calc
        x i * a (unitVector i) ≤ |x i * a (unitVector i)| := le_abs_self _
        _ = |x i| * |a (unitVector i)| := abs_mul _ _
        _ ≤ ‖x‖ * height B (unitVector i) :=
          mul_le_mul (norm_le_pi_norm x i) (hunit i) (abs_nonneg _) (norm_nonneg _)
        _ = height B (unitVector i) * ‖x‖ := mul_comm _ _
    _ = _ := (Finset.sum_mul ..).symm

private lemma strict_outside {B : Form r}
    {m : ℝ} (hm : 0 < m) (hq : ∀ x, m * ‖x‖ ^ 2 ≤ height B x)
    {R : ℕ} (hR : 1 ≤ R) (hC : (∑ i : Fin r, height B (unitVector i)) ≤ m * R)
    {a : Slope r}
    (ha : ∀ z ∈ latticeBox r R, a (latticePoint z) ≤ height B (latticePoint z))
    {z : Lattice r} (hz : z ∉ latticeBox r R) :
    a (latticePoint z) < height B (latticePoint z) := by
  have hlt := lt_of_not_ge (fun h => hz (mem_box_iff.mpr h))
  have hnorm : 0 < ‖latticePoint z‖ := (Nat.cast_nonneg R).trans_lt hlt
  calc
    a (latticePoint z) ≤ (∑ i : Fin r, height B (unitVector i)) * ‖latticePoint z‖ :=
      bounded_slope hR ha _
    _ ≤ (m * R) * ‖latticePoint z‖ := mul_le_mul_of_nonneg_right hC hnorm.le
    _ < (m * ‖latticePoint z‖) * ‖latticePoint z‖ :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hlt hm) hnorm
    _ = m * ‖latticePoint z‖ ^ 2 := by ring
    _ ≤ _ := hq _

private lemma anchored_lower {B : Form r} (hB : PositiveSymmetric B) {P : Set (Space r)} :
    P ∈ anchored (lowerCells B) ↔
      ∃ a : Slope r, Supports B a 0 ∧ P = convexHull ℝ (contacts B a 0) := by
  constructor
  · rintro ⟨⟨_, a, b, hl, hp⟩, h0⟩
    rw [hp] at h0
    obtain ⟨p, ⟨hph, he⟩, hp0⟩ := h0
    have hb₀ : b ≤ 0 := by
      simpa using lift_support.mp hl (0 : Lattice r)
    have hb₁ : 0 ≤ b := by
      have h : Supports B 0 0 := fun z => by simpa using height_nonneg hB (latticePoint z)
      have h' := lift_support.mpr h p hph
      simp [hp0] at he
      simpa [← he] using h'
    have hb : b = 0 := le_antisymm hb₀ hb₁
    subst b
    exact ⟨a, lift_support.mp hl, hp.trans (contact_hull (lift_support.mp hl))⟩
  · rintro ⟨a, ha, rfl⟩
    have h0 : (0 : Space r) ∈ convexHull ℝ (contacts B a 0) := by
      refine subset_convexHull ℝ _ ⟨0, ?_, point_zero⟩
      simp
    exact ⟨lower_iff.mpr ⟨⟨0, h0⟩, a, 0, ha, rfl⟩, h0⟩

private lemma box_exact {B : Form r} (hB : PositiveSymmetric B)
    {m : ℝ} (hm : 0 < m) (hq : ∀ x, m * ‖x‖ ^ 2 ≤ height B x)
    {R : ℕ} (hR : 1 ≤ R) (hC : (∑ i : Fin r, height B (unitVector i)) ≤ m * R) :
    anchored (lowerCells B) = boxCells B R := by
  ext P
  rw [anchored_lower hB]
  change (∃ a : Slope r, Supports B a 0 ∧ P = convexHull ℝ (contacts B a 0)) ↔
    ∃ a : Slope r, (∀ z ∈ latticeBox r R, a (latticePoint z) ≤ height B (latticePoint z)) ∧
    P = convexHull ℝ (latticePoint ''
      {z | z ∈ latticeBox r R ∧ a (latticePoint z) = height B (latticePoint z)})
  have contact_eq (a : Slope r)
      (ha : ∀ z ∈ latticeBox r R, a (latticePoint z) ≤ height B (latticePoint z)) :
      contacts B a 0 = latticePoint ''
        {z | z ∈ latticeBox r R ∧ a (latticePoint z) = height B (latticePoint z)} := by
    unfold contacts
    congr 1
    ext z
    simp only [Set.mem_ofPred_eq, add_zero]
    exact ⟨fun he => ⟨Classical.byContradiction fun hz =>
        (strict_outside hm hq hR hC ha hz).ne he, he⟩, And.right⟩
  constructor
  · rintro ⟨a, ha, hp⟩
    have ha' (z) (_ : z ∈ latticeBox r R) := by simpa using ha z
    exact ⟨a, ha', hp.trans (congrArg _ (contact_eq a ha'))⟩
  · rintro ⟨a, ha, hp⟩
    refine ⟨a, fun z => ?_, hp.trans (congrArg _ (contact_eq a ha).symm)⟩
    rw [add_zero]
    by_cases hz : z ∈ latticeBox r R
    · exact ha z hz
    · exact (strict_outside hm hq hR hC ha hz).le


private def translate (z : Lattice r) (P : Set (Space r)) : Set (Space r) :=
  (fun x => x + latticePoint z) '' P

private lemma translate_hull (z : Lattice r) (S : Set (Space r)) :
    translate z (convexHull ℝ S) = convexHull ℝ (translate z S) := by
  have h : (fun x : Space r => latticePoint z + x) '' convexHull ℝ S =
      convexHull ℝ ((fun x : Space r => latticePoint z + x) '' S) :=
    (AffineEquiv.constVAdd ℝ (Space r) (latticePoint z)).toAffineMap.image_convexHull S
  simpa only [translate, add_comm (latticePoint z)] using h

private lemma translate_inverse (z : Lattice r) (P : Set (Space r)) :
    translate z (translate (-z) P) = P := by
  unfold translate
  rw [Set.image_image]
  simp

private lemma lower_translate {B : Form r} (hB : PositiveSymmetric B)
    (z : Lattice r) {P : Set (Space r)} (hP : P ∈ lowerCells B) :
    translate z P ∈ lowerCells B := by
  obtain ⟨hn, a, b, h, rfl⟩ := lower_iff.mp hP
  let t := latticePoint z
  let a' : Slope r := a + 2 • B t
  let b' : ℝ := b - a t - height B t
  have hshift (x : Space r) :
      height B (x + t) - (a' (x + t) + b') = height B x - (a x + b) := by
    simp only [height, a', b', map_add, LinearMap.add_apply, LinearMap.smul_apply, nsmul_eq_mul]
    rw [hB.1 x t]
    ring
  have hpoint (u : Lattice r) : latticePoint (u - z) + t = latticePoint u := by
    rw [← point_add, sub_add_cancel]
  have ha' : Supports B a' b' := by
    intro u
    apply sub_nonneg.mp
    rw [← hpoint u, hshift]
    exact sub_nonneg.mpr (h (u - z))
  have hc : translate z (contacts B a b) = contacts B a' b' := by
    ext x
    constructor
    · rintro ⟨y, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨u + z, ?_, point_add u z⟩
      change a (latticePoint u) + b = height B (latticePoint u) at hu
      change a' (latticePoint (u + z)) + b' = height B (latticePoint (u + z))
      apply (sub_eq_zero.mp ?_).symm
      rw [point_add, hshift, hu, sub_self]
    · rintro ⟨u, hu, rfl⟩
      refine ⟨latticePoint (u - z), ⟨u - z, ?_, rfl⟩, hpoint u⟩
      change a' (latticePoint u) + b' = height B (latticePoint u) at hu
      change a (latticePoint (u - z)) + b = height B (latticePoint (u - z))
      apply (sub_eq_zero.mp ?_).symm
      rw [← hshift, hpoint, hu, sub_self]
  refine lower_iff.mpr ⟨hn.image _, a', b', ha', ?_⟩
  rw [translate_hull, hc]

private lemma lower_translation_iff {B : Form r} (hB : PositiveSymmetric B)
    (z : Lattice r) (P : Set (Space r)) :
    translate z P ∈ lowerCells B ↔ P ∈ lowerCells B := by
  refine ⟨fun h => ?_, lower_translate hB z⟩
  have hinv := translate_inverse (-z) P
  rw [neg_neg] at hinv
  have hh := lower_translate hB (-z) h
  rwa [hinv] at hh

private lemma height_bound {B : Form r} (hB : PositiveSymmetric B) :
    ∃ m : ℝ, 0 < m ∧ ∀ x, m * ‖x‖ ^ 2 ≤ height B x := by
  let C : Space r →ₗ[ℝ] (Space r →L[ℝ] ℝ) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp B
  have h_cont : Continuous (height B) :=
    C.continuous_of_finiteDimensional.clm_apply continuous_id
  have hpos (x : Space r) (hx : x ∈ Metric.sphere (0 : Space r) 1) :
      0 < height B x := by
    apply hB.2 x
    intro hz
    subst x
    simp at hx
  obtain ⟨m, hm, hm'⟩ := (isCompact_sphere (0 : Space r) 1).exists_forall_le'
    h_cont.continuousOn hpos
  refine ⟨m, hm, fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let u := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
  have hxu : ‖x‖ • u = x := by
    simp [u, smul_smul, mul_inv_cancel₀ hn.ne']
  have hscale : height B (‖x‖ • u) = ‖x‖ ^ 2 * height B u := by
    simp [height, LinearMap.smul_apply, smul_eq_mul, pow_two, mul_assoc]
  have hmu := hm' u (by simpa [Metric.mem_sphere, dist_zero_right] using hu)
  calc
    m * ‖x‖ ^ 2 ≤ ‖x‖ ^ 2 * height B u := by
      rw [mul_comm m]
      exact mul_le_mul_of_nonneg_left hmu (sq_nonneg _)
    _ = height B x := by rw [← hscale, hxu]

private lemma coordinate_bound {B : Form r} (hB : PositiveSymmetric B)
    {m : ℝ} (hm : 0 < m) :
    (∀ (i : Fin r) (x : Space r), m * (x i) ^ 2 ≤ height B x) ↔
    (∀ x, m * ‖x‖ ^ 2 ≤ height B x) := by
  constructor
  · intro h x
    let d := Real.sqrt (height B x / m)
    have hd : 0 ≤ d := Real.sqrt_nonneg _
    have hd2 : d ^ 2 = height B x / m :=
      Real.sq_sqrt (div_nonneg (height_nonneg hB x) hm.le)
    have hcoord (i : Fin r) : ‖x i‖ ≤ d := by
      rw [Real.norm_eq_abs]
      apply (sq_le_sq₀ (abs_nonneg _) hd).mp
      rw [sq_abs, hd2, le_div_iff₀ hm, mul_comm]
      exact h i x
    have hn := (pi_norm_le_iff_of_nonneg hd).mpr hcoord
    have hn2 := (sq_le_sq₀ (norm_nonneg _) hd).mpr hn
    rwa [hd2, le_div_iff₀ hm, mul_comm] at hn2
  · intro h i x
    have hval : |x i| ≤ ‖x‖ := norm_le_pi_norm x i
    have hsq := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr hval
    rw [sq_abs] at hsq
    exact (mul_le_mul_of_nonneg_left hsq hm.le).trans (h x)

private lemma via_anchor {B : Form r} (hB : PositiveSymmetric B)
    {paving : Set (Set (Space r))}
    (hint : ∀ P ∈ paving, ∃ V : Finset (Lattice r),
      P = convexHull ℝ (latticePoint '' (V : Set (Lattice r))))
    (hper : ∀ (z : Lattice r) (P : Set (Space r)), translate z P ∈ paving ↔ P ∈ paving)
    (hA : anchored paving = anchored (lowerCells B)) :
    paving \ {∅} = lowerCells B := by
  ext P
  have hmem (z : Lattice r) (hz : latticePoint z ∈ P) : P ∈ paving ↔ P ∈ lowerCells B := by
    have h0 : (0 : Space r) ∈ translate (-z) P := by
      exact ⟨latticePoint z, hz, by simp⟩
    calc
      P ∈ paving ↔ translate (-z) P ∈ paving := (hper _ _).symm
      _ ↔ translate (-z) P ∈ anchored paving := ⟨fun h => ⟨h, h0⟩, And.left⟩
      _ ↔ translate (-z) P ∈ anchored (lowerCells B) := by rw [hA]
      _ ↔ translate (-z) P ∈ lowerCells B := ⟨And.left, fun h => ⟨h, h0⟩⟩
      _ ↔ P ∈ lowerCells B := lower_translation_iff hB _ _
  constructor
  · rintro ⟨hp, hne⟩
    obtain ⟨V, hV⟩ := hint P hp
    have hn : P.Nonempty := Set.nonempty_iff_ne_empty.mpr hne
    rw [hV, convexHull_nonempty_iff] at hn
    obtain ⟨_, z, hz, rfl⟩ := hn
    exact (hmem z (by rw [hV]; exact subset_convexHull ℝ _ ⟨z, hz, rfl⟩)).mp hp
  · intro hp
    obtain ⟨z, hz⟩ := lower_contains_lattice hp
    exact ⟨(hmem z hz).mpr hp, Set.nonempty_iff_ne_empty.mp ⟨_, hz⟩⟩

end OMA.PavingProof

open OMA.PavingProof

theorem OMA.solution : type_of% @OMA.S_mo_130823.main := by
  intro r paving hint hper
  constructor
  · rintro ⟨B, hB, hreg⟩
    obtain ⟨m, hm, hq⟩ := height_bound hB
    obtain ⟨N, hN⟩ := exists_nat_ge ((∑ i : Fin r, height B (unitVector i)) / m)
    have hR : 1 ≤ N + 1 := by omega
    have hC : (∑ i : Fin r, height B (unitVector i)) ≤ m * ((N + 1 : ℕ) : ℝ) := by
      calc
        _ ≤ (N : ℝ) * m := (div_le_iff₀ hm).mp hN
        _ ≤ _ := by push_cast; nlinarith
    refine ⟨B, m, N + 1, hB, hm, (coordinate_bound hB hm).mpr hq, hR, hC, ?_⟩
    rw [← box_exact hB hm hq hR hC, ← hreg]
    ext P
    constructor
    · rintro ⟨hp, h0⟩
      exact ⟨⟨hp, Set.nonempty_iff_ne_empty.mp ⟨0, h0⟩⟩, h0⟩
    · rintro ⟨⟨hp, _⟩, h0⟩
      exact ⟨hp, h0⟩
  · rintro ⟨B, m, R, hB, hm, hc, hR, hC, hA⟩
    have hq := (coordinate_bound hB hm).mp hc
    exact ⟨B, hB, via_anchor hB hint hper (hA.trans (box_exact hB hm hq hR hC).symm)⟩
