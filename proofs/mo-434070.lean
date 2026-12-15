import OMAStatements.S_mo_434070
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Proof of `OMA.S_mo_434070.main`

Complete first-principles proof of:
1. Equivalence of Hurewicz cofibrations (`HasHEP`) and mapping cylinder retractions
   (`HasCylRetraction`) for closed inclusions.
2. Strøm's Theorem: `HasHEP tX A ↔ IsNDRPair tX A` for closed `A ⊆ X`.
3. Closure of closed Hurewicz cofibrations under composition and Steenrod–Strøm products.
4. Positive geometric and combinatorial subcategories: collared closed subsets,
   closed convex subsets of `ℝ^d` (via Euclidean nearest-point projection),
   and full subcomplexes of finite simplicial complexes.
5. Sharp counterexample in `ℝ`: `harmonicClosedSet = {0} ∪ {1/(n+1)}`.
-/

open OMA.S_mo_434070

private theorem mk_continuous {X Y : Type} {tX : TopologicalSpace X} {tY : TopologicalSpace Y}
    {f : X → Y} (h : ∀ U, @IsOpen Y tY U → @IsOpen X tX (f ⁻¹' U)) :
    @Continuous X Y tX tY f :=
  @Continuous.mk X Y tX tY f h

private theorem preimage_open {X Y : Type} {tX : TopologicalSpace X} {tY : TopologicalSpace Y}
    {f : X → Y} (hf : @Continuous X Y tX tY f) {U : Set Y} (hU : @IsOpen Y tY U) :
    @IsOpen X tX (f ⁻¹' U) :=
  hf.1 U hU

private theorem mk_isClosed {X : Type} {tX : TopologicalSpace X} {C : Set X}
    (h : @IsOpen X tX Cᶜ) : @IsClosed X tX C :=
  @IsClosed.mk X tX C h

/-! ### 1. General Topology, Real Continuity, Compactness, and Tube Lemma -/

private theorem continuous_id' {X : Type} (tX : TopologicalSpace X) :
    @Continuous X X tX tX id :=
  mk_continuous fun _ hU => hU

private theorem continuous_const' {X Y : Type} (tX : TopologicalSpace X) (tY : TopologicalSpace Y)
    (y : Y) : @Continuous X Y tX tY (fun _ => y) := by
  refine mk_continuous fun U _ => ?_
  by_cases hy : y ∈ U
  · have hEq : (fun _ : X => y) ⁻¹' U = Set.univ := by ext x; simp [hy]
    rw [hEq]; exact tX.isOpen_univ
  · have hEq : (fun _ : X => y) ⁻¹' U = ∅ := by ext x; simp [hy]
    rw [hEq]
    have hEmpty : (∅ : Set X) = ⋃₀ (∅ : Set (Set X)) := by ext x; simp
    rw [hEmpty]
    exact tX.isOpen_sUnion ∅ (fun _ h => False.elim h)

private theorem isOpen_union' {X : Type} (tX : TopologicalSpace X) {U V : Set X}
    (hU : @IsOpen X tX U) (hV : @IsOpen X tX V) : @IsOpen X tX (U ∪ V) := by
  have hEq : U ∪ V = ⋃₀ { W : Set X | W = U ∨ W = V } := by
    ext x; constructor
    · rintro (hx | hx)
      · exact ⟨U, Or.inl rfl, hx⟩
      · exact ⟨V, Or.inr rfl, hx⟩
    · rintro ⟨W, rfl | rfl, hx⟩
      · exact Or.inl hx
      · exact Or.inr hx
  rw [hEq]
  exact tX.isOpen_sUnion _ (fun W hW => by rcases hW with rfl | rfl <;> assumption)

private theorem isClosed_inter' {X : Type} (tX : TopologicalSpace X) {A B : Set X}
    (hA : @IsClosed X tX A) (hB : @IsClosed X tX B) : @IsClosed X tX (A ∩ B) := by
  refine mk_isClosed ?_
  have hEq : (A ∩ B)ᶜ = Aᶜ ∪ Bᶜ := by
    ext x; exact not_and_or
  rw [hEq]
  exact isOpen_union' tX hA.isOpen_compl hB.isOpen_compl

private theorem isClosed_union' {X : Type} (tX : TopologicalSpace X) {A B : Set X}
    (hA : @IsClosed X tX A) (hB : @IsClosed X tX B) : @IsClosed X tX (A ∪ B) := by
  refine mk_isClosed ?_
  have hEq : (A ∪ B)ᶜ = Aᶜ ∩ Bᶜ := by
    ext x; exact not_or
  rw [hEq]
  exact tX.isOpen_inter _ _ hA.isOpen_compl hB.isOpen_compl

private theorem isClosed_preimage' {X Y : Type} {tX : TopologicalSpace X} {tY : TopologicalSpace Y}
    {f : X → Y} (hf : @Continuous X Y tX tY f) {C : Set Y} (hC : @IsClosed Y tY C) :
    @IsClosed X tX (f ⁻¹' C) := by
  exact mk_isClosed (preimage_open hf hC.isOpen_compl)

private theorem continuous_comp' {X Y Z : Type}
    {tX : TopologicalSpace X} {tY : TopologicalSpace Y} {tZ : TopologicalSpace Z}
    {f : X → Y} {g : Y → Z}
    (hg : @Continuous Y Z tY tZ g) (hf : @Continuous X Y tX tY f) :
    @Continuous X Z tX tZ (fun x => g (f x)) :=
  mk_continuous fun _ hU => preimage_open hf (preimage_open hg hU)

private theorem continuous_fst' {X Y : Type} (tX : TopologicalSpace X) (tY : TopologicalSpace Y) :
    @Continuous (X × Y) X (prodTop tX tY) tX Prod.fst :=
  mk_continuous fun U hU _ hp => ⟨U, Set.univ, hU, tY.isOpen_univ, hp, trivial, fun _ _ hx _ => hx⟩

private theorem continuous_snd' {X Y : Type} (tX : TopologicalSpace X) (tY : TopologicalSpace Y) :
    @Continuous (X × Y) Y (prodTop tX tY) tY Prod.snd :=
  mk_continuous fun V hV _ hp => ⟨Set.univ, V, tX.isOpen_univ, hV, trivial, hp, fun _ _ _ hy => hy⟩

private theorem continuous_prod_mk' {Z X Y : Type}
    {tZ : TopologicalSpace Z} {tX : TopologicalSpace X} {tY : TopologicalSpace Y}
    {f : Z → X} {g : Z → Y}
    (hf : @Continuous Z X tZ tX f) (hg : @Continuous Z Y tZ tY g) :
    @Continuous Z (X × Y) tZ (prodTop tX tY) (fun z => (f z, g z)) := by
  refine mk_continuous fun W hW => ?_
  have hEq : (fun z => (f z, g z)) ⁻¹' W =
      ⋃₀ { S : Set Z | @IsOpen Z tZ S ∧ S ⊆ (fun z => (f z, g z)) ⁻¹' W } := by
    ext z
    constructor
    · intro hz
      rcases hW (f z, g z) hz with ⟨U, V, hU, hV, hfz, hgz, hUV⟩
      refine ⟨(f ⁻¹' U) ∩ (g ⁻¹' V), ⟨tZ.isOpen_inter _ _ (preimage_open hf hU) (preimage_open hg hV),
        fun z' hz' => hUV (f z') (g z') hz'.1 hz'.2⟩, ⟨hfz, hgz⟩⟩
    · rintro ⟨S, ⟨_, hSW⟩, hzS⟩
      exact hSW hzS
  rw [hEq]
  exact tZ.isOpen_sUnion _ (fun _ hS => hS.1)

private theorem continuous_subtype_val' {X : Type} (tX : TopologicalSpace X) (A : Set X) :
    @Continuous { x : X // x ∈ A } X (subspaceTop tX A) tX Subtype.val :=
  mk_continuous fun V hV => ⟨V, hV, fun _ => Iff.rfl⟩

private theorem continuous_subtype_mk' {Z X : Type} {tZ : TopologicalSpace Z}
    {tX : TopologicalSpace X} {A : Set X} {f : Z → X}
    (hf : @Continuous Z X tZ tX f) (hA : ∀ z, f z ∈ A) :
    @Continuous Z { x : X // x ∈ A } tZ (subspaceTop tX A) (fun z => ⟨f z, hA z⟩) := by
  refine mk_continuous fun U hU => ?_
  rcases hU with ⟨V, hV, hUV⟩
  have hEq : (fun z => (⟨f z, hA z⟩ : { x : X // x ∈ A })) ⁻¹' U = f ⁻¹' V := by
    ext z; exact hUV ⟨f z, hA z⟩
  rw [hEq]
  exact preimage_open hf hV

private theorem isOpen_of_pointwise {X : Type} (tX : TopologicalSpace X) (S : Set X)
    (h : ∀ x ∈ S, ∃ U : Set X, @IsOpen X tX U ∧ x ∈ U ∧ U ⊆ S) :
    @IsOpen X tX S := by
  have hEq : S = ⋃₀ { U : Set X | @IsOpen X tX U ∧ U ⊆ S } := by
    ext x
    constructor
    · intro hx
      rcases h x hx with ⟨U, hU, hxU, hUS⟩
      exact ⟨U, ⟨hU, hUS⟩, hxU⟩
    · rintro ⟨U, ⟨_, hUS⟩, hxU⟩
      exact hUS hxU
  rw [hEq]
  exact tX.isOpen_sUnion _ (fun _ hU => hU.1)

private theorem continuous_of_pointwise {X Y : Type}
    {tX : TopologicalSpace X} {tY : TopologicalSpace Y} {f : X → Y}
    (h : ∀ x : X, ∀ V : Set Y, @IsOpen Y tY V → f x ∈ V →
      ∃ U : Set X, @IsOpen X tX U ∧ x ∈ U ∧ ∀ x' ∈ U, f x' ∈ V) :
    @Continuous X Y tX tY f := by
  refine mk_continuous fun V hV => isOpen_of_pointwise tX (f ⁻¹' V) fun x hx => ?_
  rcases h x V hV hx with ⟨U, hU, hxU, hUV⟩
  exact ⟨U, hU, hxU, fun x' hx' => hUV x' hx'⟩

private theorem continuous_of_closed_cover {X Y : Type}
    {tX : TopologicalSpace X} {tY : TopologicalSpace Y} {f : X → Y}
    {C₁ C₂ : Set X} (hC₁ : @IsClosed X tX C₁) (hC₂ : @IsClosed X tX C₂)
    (hcov : ∀ x : X, x ∈ C₁ ∨ x ∈ C₂)
    (hf₁ : @Continuous { x : X // x ∈ C₁ } Y (subspaceTop tX C₁) tY (fun x => f x.val))
    (hf₂ : @Continuous { x : X // x ∈ C₂ } Y (subspaceTop tX C₂) tY (fun x => f x.val)) :
    @Continuous X Y tX tY f := by
  refine ⟨fun U hU => ?_⟩
  rcases preimage_open hf₁ hU with ⟨V₁, hV₁, h1⟩
  rcases preimage_open hf₂ hU with ⟨V₂, hV₂, h2⟩
  have hEq : f ⁻¹' U = (V₁ ∪ C₁ᶜ) ∩ (V₂ ∪ C₂ᶜ) := by
    ext x
    constructor
    · intro hx
      constructor
      · by_cases h1x : x ∈ C₁
        · exact Or.inl ((h1 ⟨x, h1x⟩).mp hx)
        · exact Or.inr h1x
      · by_cases h2x : x ∈ C₂
        · exact Or.inl ((h2 ⟨x, h2x⟩).mp hx)
        · exact Or.inr h2x
    · rintro ⟨h1x, h2x⟩
      rcases hcov x with hx₁ | hx₂
      · rcases h1x with hV | hC
        · exact (h1 ⟨x, hx₁⟩).mpr hV
        · exact False.elim (hC hx₁)
      · rcases h2x with hV | hC
        · exact (h2 ⟨x, hx₂⟩).mpr hV
        · exact False.elim (hC hx₂)
  rw [hEq]
  exact tX.isOpen_inter _ _ (isOpen_union' tX hV₁ hC₁.isOpen_compl) (isOpen_union' tX hV₂ hC₂.isOpen_compl)

private theorem continuous_of_open_cover {X Y : Type}
    {tX : TopologicalSpace X} {tY : TopologicalSpace Y} {f : X → Y}
    {U₁ U₂ : Set X} (hU₁ : @IsOpen X tX U₁) (hU₂ : @IsOpen X tX U₂)
    (hcov : ∀ x : X, x ∈ U₁ ∨ x ∈ U₂)
    (hf₁ : @Continuous { x : X // x ∈ U₁ } Y (subspaceTop tX U₁) tY (fun x => f x.val))
    (hf₂ : @Continuous { x : X // x ∈ U₂ } Y (subspaceTop tX U₂) tY (fun x => f x.val)) :
    @Continuous X Y tX tY f := by
  refine mk_continuous fun V hV => ?_
  rcases preimage_open hf₁ hV with ⟨W₁, hW₁, h1⟩
  rcases preimage_open hf₂ hV with ⟨W₂, hW₂, h2⟩
  have hEq : f ⁻¹' V = (W₁ ∩ U₁) ∪ (W₂ ∩ U₂) := by
    ext x
    constructor
    · intro hx
      rcases hcov x with hx₁ | hx₂
      · exact Or.inl ⟨(h1 ⟨x, hx₁⟩).mp hx, hx₁⟩
      · exact Or.inr ⟨(h2 ⟨x, hx₂⟩).mp hx, hx₂⟩
    · rintro (⟨hW, hx₁⟩ | ⟨hW, hx₂⟩)
      · exact (h1 ⟨x, hx₁⟩).mpr hW
      · exact (h2 ⟨x, hx₂⟩).mpr hW
  rw [hEq]
  exact isOpen_union' tX (tX.isOpen_inter _ _ hW₁ hU₁) (tX.isOpen_inter _ _ hW₂ hU₂)

/-! #### Real-valued continuity helpers -/

private theorem continuous_to_real_iff {X : Type} (tX : TopologicalSpace X) (f : X → ℝ) :
    @Continuous X ℝ tX realTop f ↔
      ∀ (x : X) (ε : ℝ), 0 < ε → ∃ U : Set X, @IsOpen X tX U ∧ x ∈ U ∧ ∀ x' ∈ U, |f x' - f x| < ε := by
  constructor
  · intro hf x ε hε
    have hball : @IsOpen ℝ realTop { y : ℝ | |y - f x| < ε } := by
      intro y hy
      refine ⟨ε - |y - f x|, sub_pos.mpr hy, fun z hz => ?_⟩
      have htri : |z - f x| ≤ |z - y| + |y - f x| := by
        have hsub : z - f x = (z - y) + (y - f x) := (sub_add_sub_cancel z y (f x)).symm
        rw [hsub]; exact abs_add_le _ _
      exact lt_of_le_of_lt htri (lt_sub_iff_add_lt.mp hz)
    refine ⟨f ⁻¹' { y : ℝ | |y - f x| < ε }, preimage_open hf hball, ?_, fun x' hx' => hx'⟩
    change |f x - f x| < ε
    rw [sub_self, abs_zero]
    exact hε
  · intro h
    refine continuous_of_pointwise fun x V hV hfx => ?_
    rcases hV (f x) hfx with ⟨ε, hε, hball⟩
    rcases h x ε hε with ⟨U, hU, hxU, hclose⟩
    exact ⟨U, hU, hxU, fun x' hx' => hball (f x') (hclose x' hx')⟩

private theorem continuous_real_add {X : Type} {tX : TopologicalSpace X} {f g : X → ℝ}
    (hf : @Continuous X ℝ tX realTop f) (hg : @Continuous X ℝ tX realTop g) :
    @Continuous X ℝ tX realTop (fun x => f x + g x) := by
  rw [continuous_to_real_iff] at hf hg ⊢
  intro x ε hε
  rcases hf x (ε / 2) (half_pos hε) with ⟨U₁, hU₁, hx1, h1⟩
  rcases hg x (ε / 2) (half_pos hε) with ⟨U₂, hU₂, hx2, h2⟩
  refine ⟨U₁ ∩ U₂, tX.isOpen_inter _ _ hU₁ hU₂, ⟨hx1, hx2⟩, fun x' hx' => ?_⟩
  have hsub : f x' + g x' - (f x + g x) = (f x' - f x) + (g x' - g x) := add_sub_add_comm _ _ _ _
  rw [hsub]
  calc |(f x' - f x) + (g x' - g x)| ≤ |f x' - f x| + |g x' - g x| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (h1 x' hx'.1) (h2 x' hx'.2)
    _ = ε := add_halves ε

private theorem continuous_real_sub {X : Type} {tX : TopologicalSpace X} {f g : X → ℝ}
    (hf : @Continuous X ℝ tX realTop f) (hg : @Continuous X ℝ tX realTop g) :
    @Continuous X ℝ tX realTop (fun x => f x - g x) := by
  rw [continuous_to_real_iff] at hf hg ⊢
  intro x ε hε
  rcases hf x (ε / 2) (half_pos hε) with ⟨U₁, hU₁, hx1, h1⟩
  rcases hg x (ε / 2) (half_pos hε) with ⟨U₂, hU₂, hx2, h2⟩
  refine ⟨U₁ ∩ U₂, tX.isOpen_inter _ _ hU₁ hU₂, ⟨hx1, hx2⟩, fun x' hx' => ?_⟩
  have hsub : f x' - g x' - (f x - g x) = (f x' - f x) + -(g x' - g x) := by
    rw [neg_sub, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_add_add_comm, add_comm (-g x') (g x)]
  rw [hsub]
  calc |(f x' - f x) + -(g x' - g x)| ≤ |f x' - f x| + |-(g x' - g x)| := abs_add_le _ _
    _ = |f x' - f x| + |g x' - g x| := by rw [abs_neg]
    _ < ε / 2 + ε / 2 := add_lt_add (h1 x' hx'.1) (h2 x' hx'.2)
    _ = ε := add_halves ε

private theorem continuous_real_abs {X : Type} {tX : TopologicalSpace X} {f : X → ℝ}
    (hf : @Continuous X ℝ tX realTop f) :
    @Continuous X ℝ tX realTop (fun x => |f x|) := by
  rw [continuous_to_real_iff] at hf ⊢
  intro x ε hε
  rcases hf x ε hε with ⟨U, hU, hxU, hclose⟩
  refine ⟨U, hU, hxU, fun x' hx' => lt_of_le_of_lt (abs_abs_sub_abs_le (f x') (f x)) (hclose x' hx')⟩

private theorem continuous_real_mul {X : Type} {tX : TopologicalSpace X} {f g : X → ℝ}
    (hf : @Continuous X ℝ tX realTop f) (hg : @Continuous X ℝ tX realTop g) :
    @Continuous X ℝ tX realTop (fun x => f x * g x) := by
  rw [continuous_to_real_iff] at hf hg ⊢
  intro x ε hε
  let M : ℝ := max (|f x|) (|g x|) + 1
  have hM : 0 < M := add_pos_of_nonneg_of_pos (le_trans (abs_nonneg _) (le_max_left _ _)) zero_lt_one
  have h3pos : (0 : ℝ) < 3 := by
    have h2 : (0 : ℝ) < 2 := by rw [← one_add_one_eq_two]; exact add_pos zero_lt_one zero_lt_one
    have h3 : (3 : ℝ) = 2 + 1 := by norm_cast
    rw [h3]; exact add_pos h2 zero_lt_one
  let δ : ℝ := min 1 (ε / (3 * M))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (mul_pos h3pos hM))
  rcases hf x δ hδ with ⟨U₁, hU₁, hx1, h1⟩
  rcases hg x δ hδ with ⟨U₂, hU₂, hx2, h2⟩
  refine ⟨U₁ ∩ U₂, tX.isOpen_inter _ _ hU₁ hU₂, ⟨hx1, hx2⟩, fun x' hx' => ?_⟩
  have h1' : |f x' - f x| < δ := h1 x' hx'.1
  have h2' : |g x' - g x| < δ := h2 x' hx'.2
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ ε / (3 * M) := min_le_right _ _
  have hfx' : |f x'| ≤ M := by
    have htri : |f x'| ≤ |f x' - f x| + |f x| := by
      conv_lhs => rw [← sub_add_cancel (f x') (f x)]
      exact abs_add_le (f x' - f x) (f x)
    have hle : |f x| ≤ max (|f x|) (|g x|) := le_max_left _ _
    calc |f x'| ≤ |f x' - f x| + |f x| := htri
      _ ≤ 1 + max (|f x|) (|g x|) := add_le_add (le_trans (le_of_lt h1') hδ1) hle
      _ = M := add_comm 1 _
  have hgx : |g x| ≤ M := le_trans (le_max_right _ _) (le_add_of_nonneg_right zero_le_one)
  have hsub : f x' * g x' - f x * g x = f x' * (g x' - g x) + (f x' - f x) * g x := by
    rw [mul_sub, sub_mul, sub_add_sub_cancel]
  rw [hsub]
  have htri := abs_add_le (f x' * (g x' - g x)) ((f x' - f x) * g x)
  rw [abs_mul, abs_mul] at htri
  have hp1 : |f x'| * |g x' - g x| ≤ M * δ :=
    mul_le_mul hfx' (le_of_lt h2') (abs_nonneg _) (le_of_lt hM)
  have hp2 : |f x' - f x| * |g x| ≤ M * δ := by
    rw [mul_comm M δ]
    exact mul_le_mul (le_of_lt h1') hgx (abs_nonneg _) (le_of_lt hδ)
  have hMδ : M * δ ≤ ε / 3 := by
    have h1 := mul_le_mul_of_nonneg_left hδ2 (le_of_lt hM)
    have hEq : M * (ε / (3 * M)) = ε / 3 := by
      rw [← mul_div_assoc, mul_comm M ε, mul_div_mul_right ε 3 (ne_of_gt hM)]
    rwa [hEq] at h1
  have h23 : ε / 3 + ε / 3 < ε := by
    have h3 : ε / 3 + ε / 3 + ε / 3 = ε := by
      rw [← add_div, ← add_div, ← mul_two, ← mul_add_one]
      have h21 : (2 : ℝ) + 1 = 3 := by norm_cast
      rw [h21, mul_div_cancel_right₀ ε (ne_of_gt h3pos)]
    exact lt_of_lt_of_eq (lt_add_of_pos_right _ (div_pos hε h3pos)) h3
  exact lt_of_le_of_lt (le_trans htri (add_le_add (le_trans hp1 hMδ) (le_trans hp2 hMδ))) h23

private theorem continuous_real_div {X : Type} {tX : TopologicalSpace X} {f g : X → ℝ}
    (hf : @Continuous X ℝ tX realTop f) (hg : @Continuous X ℝ tX realTop g)
    (hgnz : ∀ x, g x ≠ 0) :
    @Continuous X ℝ tX realTop (fun x => f x / g x) := by
  have hinv : @Continuous X ℝ tX realTop (fun x => (g x)⁻¹) := by
    rw [continuous_to_real_iff] at hg ⊢
    intro x ε hε
    have hgx : 0 < |g x| := abs_pos.mpr (hgnz x)
    let δ : ℝ := min (|g x| / 2) (ε * (|g x| * |g x|) / 2)
    have hδ : 0 < δ := lt_min (half_pos hgx) (half_pos (mul_pos hε (mul_pos hgx hgx)))
    rcases hg x δ hδ with ⟨U, hU, hxU, hclose⟩
    refine ⟨U, hU, hxU, fun x' hx' => ?_⟩
    have hcl : |g x' - g x| < δ := hclose x' hx'
    have hgx' : |g x| / 2 < |g x'| := by
      have htri : |g x| ≤ |g x - g x'| + |g x'| := by
        conv_lhs => rw [← sub_add_cancel (g x) (g x')]
        exact abs_add_le (g x - g x') (g x')
      rw [abs_sub_comm] at htri
      have hδ1 : δ ≤ |g x| / 2 := min_le_left _ _
      have hlt' : |g x' - g x| < |g x| / 2 := lt_of_lt_of_le hcl hδ1
      have hlt2 : |g x| / 2 + |g x| / 2 < |g x| / 2 + |g x'| := by
        rw [add_halves]
        exact lt_of_le_of_lt htri (add_lt_add_left hlt' |g x'|)
      exact lt_of_add_lt_add_left hlt2
    have hsub : (g x')⁻¹ - (g x)⁻¹ = (g x - g x') / (g x' * g x) :=
      inv_sub_inv (hgnz x') (hgnz x)
    rw [hsub, abs_div, abs_mul, abs_sub_comm]
    have hden : |g x| * |g x| / 2 < |g x'| * |g x| := by
      rw [← div_mul_eq_mul_div]
      exact mul_lt_mul_of_pos_right hgx' hgx
    have hden_pos : 0 < |g x'| * |g x| := mul_pos (abs_pos.mpr (hgnz x')) hgx
    rw [div_lt_iff₀ hden_pos]
    have hδ2 : δ ≤ ε * (|g x| * |g x|) / 2 := min_le_right _ _
    have hlt1 : |g x' - g x| < ε * (|g x| * |g x| / 2) := by
      rw [← mul_div_assoc]; exact lt_of_lt_of_le hcl hδ2
    exact lt_trans hlt1 (mul_lt_mul_of_pos_left hden hε)
  have hEq : (fun x => f x / g x) = fun x => f x * (g x)⁻¹ := by
    funext x; exact div_eq_mul_inv (f x) (g x)
  rw [hEq]
  exact continuous_real_mul hf hinv

private theorem continuous_real_min {X : Type} {tX : TopologicalSpace X} {f g : X → ℝ}
    (hf : @Continuous X ℝ tX realTop f) (hg : @Continuous X ℝ tX realTop g) :
    @Continuous X ℝ tX realTop (fun x => min (f x) (g x)) := by
  have hEq : (fun x => min (f x) (g x)) = fun x => (f x + g x - |f x - g x|) * (1 / 2) := by
    funext x
    have h2ne : (2 : ℝ) ≠ 0 := ne_of_gt (by rw [← one_add_one_eq_two]; exact add_pos zero_lt_one zero_lt_one)
    by_cases h : f x ≤ g x
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h), sub_neg_eq_add,
        add_assoc, add_sub_cancel, ← mul_two, mul_assoc, mul_one_div_cancel h2ne, mul_one]
    · have h' : g x ≤ f x := le_of_lt (not_le.mp h)
      rw [min_eq_right h', abs_of_nonneg (sub_nonneg.mpr h'), add_sub_sub_cancel,
        ← mul_two, mul_assoc, mul_one_div_cancel h2ne, mul_one]
  rw [hEq]
  exact continuous_real_mul
    (continuous_real_sub (continuous_real_add hf hg) (continuous_real_abs (continuous_real_sub hf hg)))
    (continuous_const' tX realTop (1 / 2))

private theorem continuous_real_max {X : Type} {tX : TopologicalSpace X} {f g : X → ℝ}
    (hf : @Continuous X ℝ tX realTop f) (hg : @Continuous X ℝ tX realTop g) :
    @Continuous X ℝ tX realTop (fun x => max (f x) (g x)) := by
  have hEq : (fun x => max (f x) (g x)) = fun x => (f x + g x + |f x - g x|) * (1 / 2) := by
    funext x
    have h2ne : (2 : ℝ) ≠ 0 := ne_of_gt (by rw [← one_add_one_eq_two]; exact add_pos zero_lt_one zero_lt_one)
    by_cases h : f x ≤ g x
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h), neg_sub,
        add_comm (f x) (g x), add_assoc, add_sub_cancel, ← mul_two, mul_assoc,
        mul_one_div_cancel h2ne, mul_one]
    · have h' : g x ≤ f x := le_of_lt (not_le.mp h)
      rw [max_eq_left h', abs_of_nonneg (sub_nonneg.mpr h'), add_add_sub_cancel,
        ← mul_two, mul_assoc, mul_one_div_cancel h2ne, mul_one]
  rw [hEq]
  exact continuous_real_mul
    (continuous_real_add (continuous_real_add hf hg) (continuous_real_abs (continuous_real_sub hf hg)))
    (continuous_const' tX realTop (1 / 2))

private theorem isOpen_real_lt {X : Type} {tX : TopologicalSpace X} {f : X → ℝ}
    (hf : @Continuous X ℝ tX realTop f) (c : ℝ) :
    @IsOpen X tX { x : X | f x < c } := by
  have hlt : @IsOpen ℝ realTop { y : ℝ | y < c } := fun y hy =>
    ⟨c - y, sub_pos.mpr hy, fun z hz => sub_lt_sub_iff_right y |>.mp (abs_lt.mp hz).2⟩
  exact preimage_open hf hlt

private theorem isOpen_real_gt {X : Type} {tX : TopologicalSpace X} {f : X → ℝ}
    (hf : @Continuous X ℝ tX realTop f) (c : ℝ) :
    @IsOpen X tX { x : X | c < f x } := by
  have hgt : @IsOpen ℝ realTop { y : ℝ | c < y } := fun y hy =>
    ⟨y - c, sub_pos.mpr hy, fun z hz => by
      have h1 := (abs_lt.mp hz).1
      rw [neg_sub] at h1
      exact sub_lt_sub_iff_right y |>.mp h1⟩
  exact preimage_open hf hgt

private theorem isClosed_real_le {X : Type} {tX : TopologicalSpace X} {f : X → ℝ}
    (hf : @Continuous X ℝ tX realTop f) (c : ℝ) :
    @IsClosed X tX { x : X | f x ≤ c } := by
  refine mk_isClosed ?_
  have hEq : { x : X | f x ≤ c }ᶜ = { x : X | c < f x } := by ext x; simp [not_le]
  rw [hEq]
  exact isOpen_real_gt hf c

private theorem isClosed_real_ge {X : Type} {tX : TopologicalSpace X} {f : X → ℝ}
    (hf : @Continuous X ℝ tX realTop f) (c : ℝ) :
    @IsClosed X tX { x : X | c ≤ f x } := by
  refine mk_isClosed ?_
  have hEq : { x : X | c ≤ f x }ᶜ = { x : X | f x < c } := by ext x; simp [not_le]
  rw [hEq]
  exact isOpen_real_lt hf c

private theorem isClosed_real_eq {X : Type} {tX : TopologicalSpace X} {f : X → ℝ}
    (hf : @Continuous X ℝ tX realTop f) (c : ℝ) :
    @IsClosed X tX { x : X | f x = c } := by
  have hEq : { x : X | f x = c } = { x : X | f x ≤ c } ∩ { x : X | c ≤ f x } := by
    ext x; simp [le_antisymm_iff]
  rw [hEq]
  exact isClosed_inter' tX (isClosed_real_le hf c) (isClosed_real_ge hf c)

/-! #### Compactness of Closed Intervals `[a, b]` and the Tube Lemma -/

private def IsCompactSet {X : Type} (tX : TopologicalSpace X) (K : Set X) : Prop :=
  ∀ (ι : Type) (U : ι → Set X), (∀ i, @IsOpen X tX (U i)) →
    (∀ x ∈ K, ∃ i, x ∈ U i) →
    ∃ l : List ι, ∀ x ∈ K, ∃ i ∈ l, x ∈ U i

private theorem heine_borel_Icc (a b : ℝ) (hab : a ≤ b) :
    IsCompactSet realTop { t : ℝ | a ≤ t ∧ t ≤ b } := by
  intro ι U hU hcov
  let S : Set ℝ := { x : ℝ | a ≤ x ∧ x ≤ b ∧
    ∃ l : List ι, ∀ t : ℝ, a ≤ t → t ≤ x → ∃ i ∈ l, t ∈ U i }
  have haS : a ∈ S := by
    rcases hcov a ⟨le_refl a, hab⟩ with ⟨i, hi⟩
    exact ⟨le_refl a, hab, [i], fun t ht1 ht2 => ⟨i, List.mem_cons_self, by
      have : t = a := le_antisymm ht2 ht1; rw [this]; exact hi⟩⟩
  have hSne : S.Nonempty := ⟨a, haS⟩
  have hSbdd : BddAbove S := ⟨b, fun _ hx => hx.2.1⟩
  let c : ℝ := sSup S
  have hac : a ≤ c := le_csSup hSbdd haS
  have hcb : c ≤ b := csSup_le hSne (fun _ hx => hx.2.1)
  rcases hcov c ⟨hac, hcb⟩ with ⟨i₀, hi₀⟩
  rcases hU i₀ c hi₀ with ⟨ε, hε, hball⟩
  have hcS : c ∈ S := by
    have hlt : c - ε < c := sub_lt_self c hε
    rcases exists_lt_of_lt_csSup hSne hlt with ⟨x, hxS, hxc⟩
    rcases hxS with ⟨_, _, l, hl⟩
    refine ⟨hac, hcb, i₀ :: l, fun t hta htc => ?_⟩
    by_cases htx : t ≤ x
    · rcases hl t hta htx with ⟨i, hil, hti⟩
      exact ⟨i, List.mem_cons_of_mem i₀ hil, hti⟩
    · refine ⟨i₀, List.mem_cons_self, hball t ?_⟩
      rw [abs_lt]
      exact ⟨sub_lt_iff_lt_add.mp (lt_trans hxc (not_le.mp htx)) |> fun h => by
        rw [← neg_lt_sub_iff_lt_add'] at h; exact h,
        lt_of_le_of_lt (sub_nonpos.mpr htc) hε⟩
  by_cases hceq : c = b
  · rw [hceq] at hcS
    rcases hcS with ⟨_, _, l, hl⟩
    exact ⟨l, fun t ht => hl t ht.1 ht.2⟩
  · exfalso
    have hclt : c < b := lt_of_le_of_ne hcb hceq
    let d : ℝ := min b (c + ε / 2)
    have hcd : c < d := lt_min hclt (lt_add_of_pos_right c (half_pos hε))
    have hdS : d ∈ S := by
      rcases hcS with ⟨_, _, l, hl⟩
      refine ⟨le_trans hac (le_of_lt hcd), min_le_left _ _, i₀ :: l, fun t hta htd => ?_⟩
      by_cases htc : t ≤ c
      · rcases hl t hta htc with ⟨i, hil, hti⟩
        exact ⟨i, List.mem_cons_of_mem i₀ hil, hti⟩
      · refine ⟨i₀, List.mem_cons_self, hball t ?_⟩
        rw [abs_lt]
        have hd2 : d ≤ c + ε / 2 := min_le_right _ _
        exact ⟨lt_trans (neg_lt_zero.mpr hε) (sub_pos.mpr (not_le.mp htc)),
          lt_of_le_of_lt (sub_le_iff_le_add'.mpr (le_trans htd hd2)) (half_lt_self hε)⟩
    exact not_lt_of_ge (le_csSup hSbdd hdS) hcd

private theorem tube_lemma_unitInterval {X : Type} (tX : TopologicalSpace X)
    (x₀ : X) (W : Set (X × UnitInterval)) (hW : @IsOpen (X × UnitInterval) (prodTop tX unitTop) W)
    (hslice : ∀ t : UnitInterval, (x₀, t) ∈ W) :
    ∃ U : Set X, @IsOpen X tX U ∧ x₀ ∈ U ∧ ∀ x ∈ U, ∀ t : UnitInterval, (x, t) ∈ W := by
  have hex : ∀ t : UnitInterval, ∃ (U : Set X) (V : Set ℝ),
      @IsOpen X tX U ∧ @IsOpen ℝ realTop V ∧ x₀ ∈ U ∧ t.val ∈ V ∧
      ∀ x (s : UnitInterval), x ∈ U → s.val ∈ V → (x, s) ∈ W := by
    intro t
    rcases hW (x₀, t) (hslice t) with ⟨U, V', hU, hV', hxU, htV', hUV⟩
    rcases hV' with ⟨V, hV, hVV'⟩
    exact ⟨U, V, hU, hV, hxU, (hVV' t).mp htV', fun x s hx hs => hUV x s hx ((hVV' s).mpr hs)⟩
  let pickU : UnitInterval → Set X := fun t => Classical.choose (hex t)
  let pickV : UnitInterval → Set ℝ := fun t => Classical.choose (Classical.choose_spec (hex t))
  have hspec : ∀ t : UnitInterval,
      @IsOpen X tX (pickU t) ∧ @IsOpen ℝ realTop (pickV t) ∧ x₀ ∈ pickU t ∧ t.val ∈ pickV t ∧
      ∀ x (s : UnitInterval), x ∈ pickU t → s.val ∈ pickV t → (x, s) ∈ W :=
    fun t => Classical.choose_spec (Classical.choose_spec (hex t))
  rcases heine_borel_Icc 0 1 zero_le_one UnitInterval pickV
    (fun t => (hspec t).2.1) (fun r hr => ⟨⟨r, hr⟩, (hspec ⟨r, hr⟩).2.2.2.1⟩) with ⟨l, hl⟩
  let U : Set X := { x : X | ∀ t ∈ l, x ∈ pickU t }
  have hUopen_aux : ∀ l' : List UnitInterval, @IsOpen X tX { x : X | ∀ t ∈ l', x ∈ pickU t } := by
    intro l'
    induction l' with
    | nil =>
      have hEq : { x : X | ∀ t ∈ ([] : List UnitInterval), x ∈ pickU t } = Set.univ := by ext x; simp
      rw [hEq]; exact tX.isOpen_univ
    | cons t₀ ts ih =>
      have hEq : { x : X | ∀ t ∈ (t₀ :: ts), x ∈ pickU t } =
          pickU t₀ ∩ { x : X | ∀ t ∈ ts, x ∈ pickU t } := by
        ext x; simp
      rw [hEq]
      exact tX.isOpen_inter _ _ (hspec t₀).1 ih
  have hUopen : @IsOpen X tX U := hUopen_aux l
  refine ⟨U, hUopen, fun t _ => (hspec t).2.2.1, fun x hx s => ?_⟩
  rcases hl s.val s.property with ⟨t, htl, hst⟩
  exact (hspec t).2.2.2.2 x s (hx t htl) hst

private theorem continuous_sSup_unitInterval {X : Type} (tX : TopologicalSpace X)
    (f : X × UnitInterval → ℝ)
    (hf : @Continuous (X × UnitInterval) ℝ (prodTop tX unitTop) realTop f)
    (hbdd : ∀ p, 0 ≤ f p ∧ f p ≤ 1) :
    @Continuous X ℝ tX realTop (fun x => sSup { r : ℝ | ∃ t : UnitInterval, f (x, t) = r }) := by
  rw [continuous_to_real_iff]
  intro x₀ ε hε
  let W : Set (X × UnitInterval) := { p | |f p - f (x₀, p.2)| < ε / 2 }
  have hWopen : @IsOpen (X × UnitInterval) (prodTop tX unitTop) W := by
    have hcont : @Continuous (X × UnitInterval) ℝ (prodTop tX unitTop) realTop
        (fun p => |f p - f (x₀, p.2)|) :=
      continuous_real_abs (continuous_real_sub hf
        (continuous_comp' hf (continuous_prod_mk' (continuous_const' _ tX x₀) (continuous_snd' tX unitTop))))
    exact isOpen_real_lt hcont (ε / 2)
  have hslice : ∀ t : UnitInterval, (x₀, t) ∈ W := by
    intro t; change |f (x₀, t) - f (x₀, t)| < ε / 2
    rw [sub_self, abs_zero]; exact half_pos hε
  rcases tube_lemma_unitInterval tX x₀ W hWopen hslice with ⟨U, hU, hx₀U, hUW⟩
  refine ⟨U, hU, hx₀U, fun x hxU => ?_⟩
  have hne : ∀ y : X, { r : ℝ | ∃ t : UnitInterval, f (y, t) = r }.Nonempty :=
    fun y => ⟨f (y, unitZero), unitZero, rfl⟩
  have hba : ∀ y : X, BddAbove { r : ℝ | ∃ t : UnitInterval, f (y, t) = r } :=
    fun y => ⟨1, fun _ ⟨t, ht⟩ => ht ▸ (hbdd (y, t)).2⟩
  have h1 : sSup { r : ℝ | ∃ t : UnitInterval, f (x, t) = r } ≤
      sSup { r : ℝ | ∃ t : UnitInterval, f (x₀, t) = r } + ε / 2 := by
    apply csSup_le (hne x)
    rintro _ ⟨t, rfl⟩
    have hcl : |f (x, t) - f (x₀, t)| < ε / 2 := hUW x hxU t
    have hle : f (x₀, t) ≤ sSup { r : ℝ | ∃ s : UnitInterval, f (x₀, s) = r } :=
      le_csSup (hba x₀) ⟨t, rfl⟩
    have hlt : f (x, t) < f (x₀, t) + ε / 2 := by
      have h := sub_lt_iff_lt_add.mp (abs_lt.mp hcl).2
      rwa [add_comm] at h
    exact le_of_lt (lt_of_lt_of_le hlt (add_le_add_left hle (ε / 2)))
  have h2 : sSup { r : ℝ | ∃ t : UnitInterval, f (x₀, t) = r } ≤
      sSup { r : ℝ | ∃ t : UnitInterval, f (x, t) = r } + ε / 2 := by
    apply csSup_le (hne x₀)
    rintro _ ⟨t, rfl⟩
    have hcl : |f (x, t) - f (x₀, t)| < ε / 2 := hUW x hxU t
    have hle : f (x, t) ≤ sSup { r : ℝ | ∃ s : UnitInterval, f (x, s) = r } :=
      le_csSup (hba x) ⟨t, rfl⟩
    have hlt : f (x₀, t) < f (x, t) + ε / 2 := by
      have h := (abs_lt.mp hcl).1
      rw [neg_lt_sub_iff_lt_add] at h
      rwa [add_comm]
    exact le_of_lt (lt_of_lt_of_le hlt (add_le_add_left hle (ε / 2)))
  rw [abs_lt]
  exact ⟨neg_lt_sub_iff_lt_add.mpr (lt_of_le_of_lt h2 (by
    rw [add_comm _ (ε / 2)]; exact add_lt_add_left (half_lt_self hε) _)),
    sub_lt_iff_lt_add.mpr (lt_of_le_of_lt h1 (by
      rw [add_comm _ (ε / 2)]; exact add_lt_add_left (half_lt_self hε) _))⟩

/-! ### 2. Part 1: Equivalence of `HasHEP` and `HasCylRetraction` for Closed Sets -/

private theorem part1_hep_iff_cylRetraction (X : Type) (tX : TopologicalSpace X) (A : Set X)
    (hA : @IsClosed X tX A) :
    HasHEP tX A ↔ HasCylRetraction tX A := by
  constructor
  · intro hHEP
    let Y := { p : X × UnitInterval // p ∈ MappingCylSubspace A }
    let tY := subspaceTop (prodTop tX unitTop) (MappingCylSubspace A)
    let f : X → Y := fun x => ⟨(x, unitZero), Or.inl rfl⟩
    let h : { a : X // a ∈ A } × UnitInterval → Y := fun p => ⟨(p.1.val, p.2), Or.inr p.1.property⟩
    have hf : @Continuous X Y tX tY f :=
      continuous_subtype_mk' (continuous_prod_mk' (continuous_id' tX) (continuous_const' tX unitTop unitZero))
        (fun _ => Or.inl rfl)
    have hh : @Continuous ({ a : X // a ∈ A } × UnitInterval) Y (prodTop (subspaceTop tX A) unitTop) tY h :=
      continuous_subtype_mk'
        (continuous_prod_mk'
          (continuous_comp' (continuous_subtype_val' tX A) (continuous_fst' (subspaceTop tX A) unitTop))
          (continuous_snd' (subspaceTop tX A) unitTop))
        (fun p => Or.inr p.1.property)
    rcases hHEP Y tY f h hf hh (fun _ => rfl) with ⟨H, hH, hH0, hHA⟩
    refine ⟨fun p => (H p).val, continuous_comp' (continuous_subtype_val' _ _) hH,
      fun p => (H p).property, fun p hp => ?_⟩
    rcases hp with h0 | hmem
    · rcases p with ⟨x, t⟩; dsimp only at h0; subst h0
      exact congrArg Subtype.val (hH0 x)
    · rcases p with ⟨x, t⟩; dsimp only at hmem
      exact congrArg Subtype.val (hHA ⟨x, hmem⟩ t)
  · rintro ⟨r, hr, hrmem, hrfix⟩ Y tY f h hf hh hcompat
    let C₁ : Set (X × UnitInterval) := { p | p.2 = unitZero }
    let C₂ : Set (X × UnitInterval) := { p | p.1 ∈ A }
    have hC₁ : @IsClosed (X × UnitInterval) (prodTop tX unitTop) C₁ := by
      have hEq : C₁ = (fun p : X × UnitInterval => p.2.val) ⁻¹' { r : ℝ | r = 0 } := by
        ext ⟨x, ⟨t, ht⟩⟩
        change (⟨t, ht⟩ : UnitInterval) = unitZero ↔ t = 0
        exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
      rw [hEq]
      exact isClosed_real_eq
        (continuous_comp' (continuous_subtype_val' realTop _) (continuous_snd' tX unitTop)) 0
    have hC₂ : @IsClosed (X × UnitInterval) (prodTop tX unitTop) C₂ :=
      isClosed_preimage' (continuous_fst' tX unitTop) hA
    let g : { p : X × UnitInterval // p ∈ MappingCylSubspace A } → Y :=
      fun p => @dite Y (p.val.1 ∈ A) (Classical.propDecidable _)
        (fun ha => h (⟨p.val.1, ha⟩, p.val.2))
        (fun _ => f p.val.1)
    have hg : @Continuous { p : X × UnitInterval // p ∈ MappingCylSubspace A } Y
        (subspaceTop (prodTop tX unitTop) (MappingCylSubspace A)) tY g := by
      let D₁ : Set { p : X × UnitInterval // p ∈ MappingCylSubspace A } := { p | p.val ∈ C₁ }
      let D₂ : Set { p : X × UnitInterval // p ∈ MappingCylSubspace A } := { p | p.val ∈ C₂ }
      have hD₁ : @IsClosed _ (subspaceTop (prodTop tX unitTop) (MappingCylSubspace A)) D₁ :=
        isClosed_preimage' (continuous_subtype_val' _ _) hC₁
      have hD₂ : @IsClosed _ (subspaceTop (prodTop tX unitTop) (MappingCylSubspace A)) D₂ :=
        isClosed_preimage' (continuous_subtype_val' _ _) hC₂
      apply continuous_of_closed_cover hD₁ hD₂ (fun p => p.property)
      · have hEq : (fun q : { p : { p : X × UnitInterval // p ∈ MappingCylSubspace A } // p ∈ D₁ } => g q.val) =
            fun q => f q.val.val.1 := by
          funext q
          dsimp only [g]
          split
          · next ha =>
            have h0 : q.val.val.2 = unitZero := q.property
            rw [h0]; exact hcompat ⟨q.val.val.1, ha⟩
          · rfl
        rw [hEq]
        exact continuous_comp' hf
          (continuous_comp' (continuous_fst' tX unitTop)
            (continuous_comp' (continuous_subtype_val' _ _) (continuous_subtype_val' _ _)))
      · have hEq : (fun q : { p : { p : X × UnitInterval // p ∈ MappingCylSubspace A } // p ∈ D₂ } => g q.val) =
            fun q => h (⟨q.val.val.1, q.property⟩, q.val.val.2) := by
          funext q
          dsimp only [g]
          have hq : q.val.val.1 ∈ A := q.property
          rw [dif_pos hq]
        rw [hEq]
        refine continuous_comp' hh (continuous_prod_mk' ?_ ?_)
        · exact continuous_subtype_mk'
            (continuous_comp' (continuous_fst' tX unitTop)
              (continuous_comp' (continuous_subtype_val' _ _) (continuous_subtype_val' _ _))) _
        · exact continuous_comp' (continuous_snd' tX unitTop)
            (continuous_comp' (continuous_subtype_val' _ _) (continuous_subtype_val' _ _))
    refine ⟨fun p => g ⟨r p, hrmem p⟩,
      continuous_comp' hg (continuous_subtype_mk' hr hrmem), ?_, ?_⟩
    · intro x
      have hfix : r (x, unitZero) = (x, unitZero) := hrfix (x, unitZero) (Or.inl rfl)
      dsimp only [g]
      have hsub : (⟨r (x, unitZero), hrmem (x, unitZero)⟩ :
          { p : X × UnitInterval // p ∈ MappingCylSubspace A }) = ⟨(x, unitZero), Or.inl rfl⟩ :=
        Subtype.ext hfix
      change @dite Y ((r (x, unitZero)).1 ∈ A) (Classical.propDecidable _) _ _ = f x
      split
      · next ha =>
        have h1 : (r (x, unitZero)).1 = x := congrArg Prod.fst hfix
        have h2 : (r (x, unitZero)).2 = unitZero := congrArg Prod.snd hfix
        rw [h2, hcompat ⟨(r (x, unitZero)).1, ha⟩]
        exact congrArg f h1
      · exact congrArg f (congrArg Prod.fst hfix)
    · intro a t
      have hfix : r (a.val, t) = (a.val, t) := hrfix (a.val, t) (Or.inr a.property)
      have ha' : (r (a.val, t)).1 ∈ A := by rw [hfix]; exact a.property
      dsimp only [g]
      rw [dif_pos ha']
      exact congrArg h (Prod.ext (Subtype.ext (congrArg Prod.fst hfix)) (congrArg Prod.snd hfix : (r (a.val, t)).2 = t))

/-! ### 3. Part 2: Strøm's Characterization Theorem (`HasHEP ↔ IsNDRPair` for Closed Sets) -/

private theorem cylRetraction_to_ndr (X : Type) (tX : TopologicalSpace X) (A : Set X)
    (hA : @IsClosed X tX A) (hret : HasCylRetraction tX A) :
    IsNDRPair tX A := by
  rcases hret with ⟨r, hr, hrmem, hrfix⟩
  let f : X × UnitInterval → ℝ := fun p => |p.2.val - (r p).2.val|
  have hf : @Continuous (X × UnitInterval) ℝ (prodTop tX unitTop) realTop f :=
    continuous_real_abs (continuous_real_sub
      (continuous_comp' (continuous_subtype_val' realTop _) (continuous_snd' tX unitTop))
      (continuous_comp' (continuous_subtype_val' realTop _)
        (continuous_comp' (continuous_snd' tX unitTop) hr)))
  have hfbdd : ∀ p : X × UnitInterval, 0 ≤ f p ∧ f p ≤ 1 := by
    intro p
    refine ⟨abs_nonneg _, ?_⟩
    have h1 := p.2.property
    have h2 := (r p).2.property
    rw [abs_le]
    refine ⟨?_, le_trans (sub_le_self p.2.val h2.1) h1.2⟩
    rw [← sub_nonneg, sub_neg_eq_add]
    have hsum : p.2.val - (r p).2.val + 1 = (1 - (r p).2.val) + p.2.val := by
      rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc, add_comm (-(r p).2.val) 1, ← add_assoc, add_comm p.2.val 1, add_assoc, add_comm p.2.val (-(r p).2.val), ← add_assoc]
    rw [hsum]
    exact add_nonneg (sub_nonneg.mpr h2.2) h1.1
  let uVal : X → ℝ := fun x => sSup { s : ℝ | ∃ t : UnitInterval, f (x, t) = s }
  have huVal_cont : @Continuous X ℝ tX realTop uVal :=
    continuous_sSup_unitInterval tX f hf hfbdd
  have huVal_mem : ∀ x, 0 ≤ uVal x ∧ uVal x ≤ 1 := by
    intro x
    have hne : { s : ℝ | ∃ t : UnitInterval, f (x, t) = s }.Nonempty :=
      ⟨f (x, unitZero), unitZero, rfl⟩
    have hba : BddAbove { s : ℝ | ∃ t : UnitInterval, f (x, t) = s } :=
      ⟨1, fun _ ⟨t, ht⟩ => ht ▸ (hfbdd (x, t)).2⟩
    exact ⟨le_trans (hfbdd (x, unitZero)).1 (le_csSup hba ⟨unitZero, rfl⟩),
      csSup_le hne (fun _ ⟨t, ht⟩ => ht ▸ (hfbdd (x, t)).2)⟩
  let u : X → UnitInterval := fun x => ⟨uVal x, huVal_mem x⟩
  let H : X × UnitInterval → X := fun p => (r p).1
  refine ⟨u, H, continuous_subtype_mk' huVal_cont huVal_mem,
    continuous_comp' (continuous_fst' tX unitTop) hr, ?_, ?_, ?_, ?_⟩
  · intro x
    constructor
    · intro hu0
      by_contra hxA
      have hopen : @IsOpen X tX Aᶜ := hA.isOpen_compl
      have hr0 : (r (x, unitZero)).1 = x := congrArg Prod.fst (hrfix (x, unitZero) (Or.inl rfl))
      have hHcont : @Continuous (X × UnitInterval) X (prodTop tX unitTop) tX H :=
        continuous_comp' (continuous_fst' tX unitTop) hr
      rcases (preimage_open hHcont hopen) (x, unitZero) (by change (r (x, unitZero)).1 ∈ Aᶜ; rw [hr0]; exact hxA)
        with ⟨U, V', _, hV', hxU, h0V', hUV⟩
      rcases hV' with ⟨V, hV, hVV'⟩
      rcases hV 0 ((hVV' unitZero).mp h0V') with ⟨ε, hε, hball⟩
      let t₀Val : ℝ := min 1 (ε / 2)
      have ht₀_mem : 0 ≤ t₀Val ∧ t₀Val ≤ 1 := ⟨le_min zero_le_one (le_of_lt (half_pos hε)), min_le_left _ _⟩
      let t₀ : UnitInterval := ⟨t₀Val, ht₀_mem⟩
      have ht₀_pos : 0 < t₀Val := lt_min zero_lt_one (half_pos hε)
      have ht₀_V : t₀Val ∈ V := hball t₀Val (by
        rw [sub_zero, abs_of_pos ht₀_pos]
        exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε))
      have hnotA : (r (x, t₀)).1 ∉ A := hUV x t₀ hxU ((hVV' t₀).mpr ht₀_V)
      have hr2_zero : (r (x, t₀)).2 = unitZero := by
        rcases hrmem (x, t₀) with h0 | hmem
        · exact h0
        · exact False.elim (hnotA hmem)
      have hba : BddAbove { s : ℝ | ∃ t : UnitInterval, f (x, t) = s } :=
        ⟨1, fun _ ⟨t, ht⟩ => ht ▸ (hfbdd (x, t)).2⟩
      have hle : f (x, t₀) ≤ uVal x := le_csSup hba ⟨t₀, rfl⟩
      have hfpos : f (x, t₀) = t₀Val := by
        dsimp only [f]
        rw [hr2_zero]
        change |t₀Val - 0| = t₀Val
        rw [sub_zero, abs_of_pos ht₀_pos]
      change uVal x = 0 at hu0
      rw [hfpos, hu0] at hle
      exact not_lt_of_ge hle ht₀_pos
    · intro hxA
      change uVal x = 0
      apply le_antisymm
      · apply csSup_le (⟨f (x, unitZero), unitZero, rfl⟩ : { s : ℝ | ∃ t : UnitInterval, f (x, t) = s }.Nonempty)
        rintro _ ⟨t, rfl⟩
        dsimp only [f]
        rw [hrfix (x, t) (Or.inr hxA), sub_self, abs_zero]
      · exact (huVal_mem x).1
  · intro x
    exact congrArg Prod.fst (hrfix (x, unitZero) (Or.inl rfl))
  · intro a ha t
    exact congrArg Prod.fst (hrfix (a, t) (Or.inr ha))
  · intro x hult
    have hba : BddAbove { s : ℝ | ∃ t : UnitInterval, f (x, t) = s } :=
      ⟨1, fun _ ⟨t, ht⟩ => ht ▸ (hfbdd (x, t)).2⟩
    have hle : f (x, unitOne) ≤ uVal x := le_csSup hba ⟨unitOne, rfl⟩
    change uVal x < 1 at hult
    have hflt : |1 - (r (x, unitOne)).2.val| < 1 := lt_of_le_of_lt hle hult
    have hr2_pos : 0 < (r (x, unitOne)).2.val :=
      sub_lt_iff_lt_add.mp (abs_lt.mp hflt).2 |> fun h => by rwa [lt_add_iff_pos_right] at h
    rcases hrmem (x, unitOne) with h0 | hmem
    · exfalso
      have hval0 : (r (x, unitOne)).2.val = 0 := congrArg Subtype.val h0
      rw [hval0] at hr2_pos
      exact lt_irrefl 0 hr2_pos
    · exact hmem

private theorem ndr_to_cylRetraction (X : Type) (tX : TopologicalSpace X) (A : Set X)
    (hndr : IsNDRPair tX A) :
    HasCylRetraction tX A := by
  rcases hndr with ⟨u, H, hu, hH, hu0, hH0, hHA, hH1⟩
  let r2Val : X × UnitInterval → ℝ := fun p => max 0 (p.2.val - (u p.1).val)
  have hr2_mem : ∀ p, 0 ≤ r2Val p ∧ r2Val p ≤ 1 := by
    intro p
    refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
    exact le_trans (sub_le_self p.2.val (u p.1).property.1) p.2.property.2
  let r2 : X × UnitInterval → UnitInterval := fun p => ⟨r2Val p, hr2_mem p⟩
  let r1 : X × UnitInterval → X := fun p =>
    if h : p.2.val < (u p.1).val then
      H (p.1, ⟨p.2.val / (u p.1).val,
        ⟨div_nonneg p.2.property.1 (le_of_lt (lt_of_le_of_lt p.2.property.1 h)),
         (div_le_one (lt_of_le_of_lt p.2.property.1 h)).mpr (le_of_lt h)⟩⟩)
    else H (p.1, unitOne)
  have hr2_cont : @Continuous (X × UnitInterval) UnitInterval (prodTop tX unitTop) unitTop r2 :=
    continuous_subtype_mk'
      (continuous_real_max (continuous_const' _ realTop 0)
        (continuous_real_sub
          (continuous_comp' (continuous_subtype_val' realTop _) (continuous_snd' tX unitTop))
          (continuous_comp' (continuous_subtype_val' realTop _)
            (continuous_comp' hu (continuous_fst' tX unitTop))))) hr2_mem
  have hr1_cont : @Continuous (X × UnitInterval) X (prodTop tX unitTop) tX r1 := by
    refine continuous_of_pointwise fun ⟨x₀, t₀⟩ V hV hrV => ?_
    by_cases hu_zero : (u x₀).val = 0
    · have hx₀A : x₀ ∈ A := (hu0 x₀).mp hu_zero
      have hnotlt : ¬ (t₀.val < (u x₀).val) := by rw [hu_zero]; exact not_lt.mpr t₀.property.1
      have hr_eq : r1 (x₀, t₀) = x₀ := by
        dsimp only [r1]; rw [dif_neg hnotlt]; exact hHA x₀ hx₀A unitOne
      rw [hr_eq] at hrV
      have hslice : ∀ s : UnitInterval, (x₀, s) ∈ H ⁻¹' V := by
        intro s; change H (x₀, s) ∈ V; rw [hHA x₀ hx₀A s]; exact hrV
      rcases tube_lemma_unitInterval tX x₀ (H ⁻¹' V) (preimage_open hH hV) hslice
        with ⟨U, hU, hx₀U, hUV⟩
      refine ⟨U ×ˢ Set.univ, ?_, ⟨hx₀U, trivial⟩, fun ⟨x, t⟩ ⟨hx, _⟩ => ?_⟩
      · intro ⟨x, t⟩ ⟨hx, _⟩
        exact ⟨U, Set.univ, hU, unitTop.isOpen_univ, hx, trivial, fun _ _ h1 _ => ⟨h1, trivial⟩⟩
      · dsimp only [r1]
        split
        · exact hUV x hx _
        · exact hUV x hx unitOne
    · have hu_pos : 0 < (u x₀).val := lt_of_le_of_ne (u x₀).property.1 (Ne.symm hu_zero)
      let Wpos : Set (X × UnitInterval) := { p | 0 < (u p.1).val }
      have hWpos : @IsOpen (X × UnitInterval) (prodTop tX unitTop) Wpos :=
        isOpen_real_gt
          (continuous_comp' (continuous_subtype_val' realTop _)
            (continuous_comp' hu (continuous_fst' tX unitTop))) 0
      let sMap : { p : X × UnitInterval // p ∈ Wpos } → UnitInterval :=
        fun q => ⟨min 1 (q.val.2.val / (u q.val.1).val), by
          refine ⟨le_min zero_le_one (div_nonneg q.val.2.property.1 (le_of_lt q.property)), min_le_left _ _⟩⟩
      have hsMap_cont : @Continuous { p : X × UnitInterval // p ∈ Wpos } UnitInterval
          (subspaceTop (prodTop tX unitTop) Wpos) unitTop sMap :=
        continuous_subtype_mk'
          (continuous_real_min (continuous_const' _ realTop 1)
            (continuous_real_div
              (continuous_comp' (continuous_subtype_val' realTop _)
                (continuous_comp' (continuous_snd' tX unitTop) (continuous_subtype_val' _ _)))
              (continuous_comp' (continuous_subtype_val' realTop _)
                (continuous_comp' hu
                  (continuous_comp' (continuous_fst' tX unitTop) (continuous_subtype_val' _ _))))
              (fun q => ne_of_gt q.property)))
          (fun q => And.intro (le_min zero_le_one (div_nonneg q.val.2.property.1 (le_of_lt q.property))) (min_le_left _ _))
      have hr1_eq_on_W : ∀ q : { p : X × UnitInterval // p ∈ Wpos },
          r1 q.val = H (q.val.1, sMap q) := by
        intro q
        dsimp only [r1, sMap]
        split
        · next hlt =>
          congr 1; apply Prod.ext; · rfl
          apply Subtype.ext
          exact (min_eq_right ((div_le_one q.property).mpr (le_of_lt hlt))).symm
        · next hnlt =>
          have hge : (u q.val.1).val ≤ q.val.2.val := not_lt.mp hnlt
          congr 1; apply Prod.ext; · rfl
          apply Subtype.ext
          exact (min_eq_left ((one_le_div q.property).mpr hge)).symm
      have hcomp_cont : @Continuous { p : X × UnitInterval // p ∈ Wpos } X
          (subspaceTop (prodTop tX unitTop) Wpos) tX (fun q => H (q.val.1, sMap q)) :=
        continuous_comp' hH (continuous_prod_mk'
          (continuous_comp' (continuous_fst' tX unitTop) (continuous_subtype_val' _ _))
          hsMap_cont)
      rcases preimage_open hcomp_cont hV with ⟨W', hW', hWW'⟩
      have hmem : (x₀, t₀) ∈ W' ∩ Wpos := by
        refine ⟨(hWW' ⟨(x₀, t₀), hu_pos⟩).mp ?_, hu_pos⟩
        change H (x₀, sMap ⟨(x₀, t₀), hu_pos⟩) ∈ V
        rw [← hr1_eq_on_W ⟨(x₀, t₀), hu_pos⟩]
        exact hrV
      refine ⟨W' ∩ Wpos, (prodTop tX unitTop).isOpen_inter _ _ hW' hWpos, hmem, fun p hp => ?_⟩
      rw [hr1_eq_on_W ⟨p, hp.2⟩]
      exact (hWW' ⟨p, hp.2⟩).mpr hp.1
  refine ⟨fun p => (r1 p, r2 p), continuous_prod_mk' hr1_cont hr2_cont, ?_, ?_⟩
  · intro ⟨x, t⟩
    by_cases hle : t.val ≤ (u x).val
    · left
      apply Subtype.ext
      change max 0 (t.val - (u x).val) = 0
      exact max_eq_left (sub_nonpos.mpr hle)
    · right
      have hgt : (u x).val < t.val := not_le.mp hle
      have hnotlt : ¬ (t.val < (u x).val) := not_lt.mpr (le_of_lt hgt)
      dsimp only [r1]
      rw [dif_neg hnotlt]
      exact hH1 x (lt_of_lt_of_le hgt t.property.2)
  · intro ⟨x, t⟩ hp
    rcases hp with h0 | hxA
    · subst h0
      apply Prod.ext
      · dsimp only [r1]
        by_cases hlt : unitZero.val < (u x).val
        · rw [dif_pos hlt]
          have h0eq : (⟨unitZero.val / (u x).val,
              ⟨div_nonneg unitZero.property.1 (le_of_lt (lt_of_le_of_lt unitZero.property.1 hlt)),
               (div_le_one (lt_of_le_of_lt unitZero.property.1 hlt)).mpr (le_of_lt hlt)⟩⟩ : UnitInterval) = unitZero := by
            apply Subtype.ext; exact zero_div _
          rw [h0eq]; exact hH0 x
        · rw [dif_neg hlt]
          have hu_eq : (u x).val = 0 := le_antisymm (not_lt.mp hlt) (u x).property.1
          exact hHA x ((hu0 x).mp hu_eq) unitOne
      · apply Subtype.ext
        change max 0 (0 - (u x).val) = 0
        rw [zero_sub]; exact max_eq_left (neg_nonpos.mpr (u x).property.1)
    · have hu_eq : (u x).val = 0 := (hu0 x).mpr hxA
      apply Prod.ext
      · dsimp only [r1]
        have hnotlt : ¬ (t.val < (u x).val) := by rw [hu_eq]; exact not_lt.mpr t.property.1
        rw [dif_neg hnotlt]
        exact hHA x hxA unitOne
      · apply Subtype.ext
        change max 0 (t.val - (u x).val) = t.val
        rw [hu_eq, sub_zero]
        exact max_eq_right t.property.1

private theorem part2_strom (X : Type) (tX : TopologicalSpace X) (A : Set X)
    (hA : @IsClosed X tX A) :
    HasHEP tX A ↔ IsNDRPair tX A :=
  ⟨fun h => cylRetraction_to_ndr X tX A hA ((part1_hep_iff_cylRetraction X tX A hA).mp h),
   fun h => (part1_hep_iff_cylRetraction X tX A hA).mpr (ndr_to_cylRetraction X tX A h)⟩

/-! ### 4. Part 3: Composition and Steenrod–Strøm Product Closure -/

private theorem part3a_comp (X : Type) (tX : TopologicalSpace X) (A B : Set X)
    (hAB : ∀ x, x ∈ A → x ∈ B)
    (h1 : IsClosedHurewiczCofibration (subspaceTop tX B) { b : { x : X // x ∈ B } | b.val ∈ A })
    (h2 : IsClosedHurewiczCofibration tX B) :
    IsClosedHurewiczCofibration tX A := by
  have hAclosed : @IsClosed X tX A := by
    refine mk_isClosed ?_
    rcases h1.1.isOpen_compl with ⟨V, hV, hAV⟩
    have hEq : Aᶜ = V ∪ Bᶜ := by
      ext x
      constructor
      · intro hxA
        by_cases hxB : x ∈ B
        · exact Or.inl ((hAV ⟨x, hxB⟩).mp hxA)
        · exact Or.inr hxB
      · rintro (hxV | hxB) hxA
        · exact (hAV ⟨x, hAB x hxA⟩).mpr hxV hxA
        · exact hxB (hAB x hxA)
    rw [hEq]
    exact isOpen_union' tX hV h2.1.isOpen_compl
  refine ⟨hAclosed, ?_⟩
  intro Y tY f h hf hh hcompat
  let fB : { b : X // b ∈ B } → Y := fun b => f b.val
  have hfB : @Continuous { b : X // b ∈ B } Y (subspaceTop tX B) tY fB :=
    continuous_comp' hf (continuous_subtype_val' tX B)
  let eAB : { b : { x : X // x ∈ B } // b.val ∈ A } → { a : X // a ∈ A } :=
    fun q => ⟨q.val.val, q.property⟩
  have heAB : @Continuous { b : { x : X // x ∈ B } // b.val ∈ A } { a : X // a ∈ A }
      (subspaceTop (subspaceTop tX B) { b : { x : X // x ∈ B } | b.val ∈ A })
      (subspaceTop tX A) eAB :=
    continuous_subtype_mk'
      (continuous_comp' (continuous_subtype_val' tX B) (continuous_subtype_val' _ _)) _
  let hAB' : { b : { x : X // x ∈ B } // b.val ∈ A } × UnitInterval → Y :=
    fun p => h (eAB p.1, p.2)
  have hhAB' : @Continuous ({ b : { x : X // x ∈ B } // b.val ∈ A } × UnitInterval) Y
      (prodTop (subspaceTop (subspaceTop tX B) { b : { x : X // x ∈ B } | b.val ∈ A }) unitTop) tY hAB' :=
    continuous_comp' hh (continuous_prod_mk'
      (continuous_comp' heAB (continuous_fst' _ unitTop)) (continuous_snd' _ unitTop))
  rcases h1.2 Y tY fB hAB' hfB hhAB' (fun q => hcompat (eAB q)) with ⟨HB, hHB, hHB0, hHBA⟩
  rcases h2.2 Y tY f HB hf hHB hHB0 with ⟨HX, hHX, hHX0, hHXB⟩
  refine ⟨HX, hHX, hHX0, fun a t => ?_⟩
  rw [hHXB ⟨a.val, hAB a.val a.property⟩ t]
  exact hHBA ⟨⟨a.val, hAB a.val a.property⟩, a.property⟩ t

private theorem part3b_prod (X Y : Type) (tX : TopologicalSpace X) (tY : TopologicalSpace Y)
    (A : Set X) (B : Set Y)
    (hA : IsClosedHurewiczCofibration tX A) (hB : IsClosedHurewiczCofibration tY B) :
    IsClosedHurewiczCofibration (prodTop tX tY) { p : X × Y | p.1 ∈ A ∨ p.2 ∈ B } := by
  have hABclosed : @IsClosed (X × Y) (prodTop tX tY) { p : X × Y | p.1 ∈ A ∨ p.2 ∈ B } := by
    have hEq : { p : X × Y | p.1 ∈ A ∨ p.2 ∈ B } =
        (Prod.fst ⁻¹' A) ∪ (Prod.snd ⁻¹' B) := by ext p; rfl
    rw [hEq]
    exact isClosed_union' (prodTop tX tY)
      (isClosed_preimage' (continuous_fst' tX tY) hA.1)
      (isClosed_preimage' (continuous_snd' tX tY) hB.1)
  refine ⟨hABclosed, (part2_strom (X × Y) (prodTop tX tY) _ hABclosed).mpr ?_⟩
  rcases (part2_strom X tX A hA.1).mp hA.2 with ⟨u, H, hu, hH, hu0, hH0, hHA, hH1⟩
  rcases (part2_strom Y tY B hB.1).mp hB.2 with ⟨v, K, hv, hK, hv0, hK0, hKB, hK1⟩
  let wVal : X × Y → ℝ := fun p => (u p.1).val * (v p.2).val
  have hw_mem : ∀ p, 0 ≤ wVal p ∧ wVal p ≤ 1 := fun p =>
    ⟨mul_nonneg (u p.1).property.1 (v p.2).property.1,
     by
       have h1 := (u p.1).property
       have h2 := (v p.2).property
       calc (u p.1).val * (v p.2).val ≤ 1 * 1 := mul_le_mul h1.2 h2.2 h2.1 zero_le_one
         _ = 1 := one_mul 1⟩
  let w : X × Y → UnitInterval := fun p => ⟨wVal p, hw_mem p⟩
  have hw_cont : @Continuous (X × Y) UnitInterval (prodTop tX tY) unitTop w :=
    continuous_subtype_mk'
      (continuous_real_mul
        (continuous_comp' (continuous_subtype_val' realTop _) (continuous_comp' hu (continuous_fst' tX tY)))
        (continuous_comp' (continuous_subtype_val' realTop _) (continuous_comp' hv (continuous_snd' tX tY))))
      hw_mem
  let J : (X × Y) × UnitInterval → X × Y := fun ⟨⟨x, y⟩, t⟩ =>
    if h1 : (v y).val < (u x).val then
      (H (x, ⟨t.val * ((v y).val / (u x).val),
        ⟨mul_nonneg t.property.1 (div_nonneg (v y).property.1 (le_of_lt (lt_of_le_of_lt (v y).property.1 h1))),
         le_trans
           (mul_le_mul t.property.2 ((div_le_one (lt_of_le_of_lt (v y).property.1 h1)).mpr (le_of_lt h1))
             (div_nonneg (v y).property.1 (le_of_lt (lt_of_le_of_lt (v y).property.1 h1))) zero_le_one)
           (le_of_eq (one_mul 1))⟩⟩), K (y, t))
    else if h2 : (u x).val < (v y).val then
      (H (x, t), K (y, ⟨t.val * ((u x).val / (v y).val),
        ⟨mul_nonneg t.property.1 (div_nonneg (u x).property.1 (le_of_lt (lt_of_le_of_lt (u x).property.1 h2))),
         le_trans
           (mul_le_mul t.property.2 ((div_le_one (lt_of_le_of_lt (u x).property.1 h2)).mpr (le_of_lt h2))
             (div_nonneg (u x).property.1 (le_of_lt (lt_of_le_of_lt (u x).property.1 h2))) zero_le_one)
           (le_of_eq (one_mul 1))⟩⟩))
    else (H (x, t), K (y, t))
  have hJ_cont : @Continuous ((X × Y) × UnitInterval) (X × Y)
      (prodTop (prodTop tX tY) unitTop) (prodTop tX tY) J := by
    refine continuous_of_pointwise fun ⟨⟨x₀, y₀⟩, t₀⟩ W hW hJW => ?_
    rcases hW (J ((x₀, y₀), t₀)) hJW with ⟨Vx, Vy, hVx, hVy, hJx, hJy, hVxy⟩
    -- Separate continuity of J.1 and J.2 at ((x₀, y₀), t₀)
    have h1_open : ∃ U : Set ((X × Y) × UnitInterval),
        @IsOpen _ (prodTop (prodTop tX tY) unitTop) U ∧ ((x₀, y₀), t₀) ∈ U ∧
        ∀ q ∈ U, (J q).1 ∈ Vx := by
      by_cases hu_zero : (u x₀).val = 0
      · have hx₀A : x₀ ∈ A := (hu0 x₀).mp hu_zero
        have hJx' : (J ((x₀, y₀), t₀)).1 = x₀ := by
          dsimp only [J]
          split
          · exact hHA x₀ hx₀A _
          · split
            · exact hHA x₀ hx₀A _
            · exact hHA x₀ hx₀A _
        rw [hJx'] at hJx
        rcases tube_lemma_unitInterval tX x₀ (H ⁻¹' Vx) (preimage_open hH hVx)
          (fun s => by change H (x₀, s) ∈ Vx; rw [hHA x₀ hx₀A s]; exact hJx) with ⟨Ux, hUx, hx₀Ux, hUxV⟩
        refine ⟨(fun q : (X × Y) × UnitInterval => q.1.1) ⁻¹' Ux, ?_, hx₀Ux, fun ⟨⟨x, y⟩, t⟩ hx => ?_⟩
        · exact preimage_open (continuous_comp' (continuous_fst' tX tY) (continuous_fst' (prodTop tX tY) unitTop)) hUx
        · dsimp only [J]
          split
          · exact hUxV x hx _
          · split
            · exact hUxV x hx _
            · exact hUxV x hx _
      · have hu_pos : 0 < (u x₀).val := lt_of_le_of_ne (u x₀).property.1 (Ne.symm hu_zero)
        let Wpos : Set ((X × Y) × UnitInterval) := { q | 0 < (u q.1.1).val }
        have hWpos : @IsOpen _ (prodTop (prodTop tX tY) unitTop) Wpos :=
          isOpen_real_gt (continuous_comp' (continuous_subtype_val' realTop _)
            (continuous_comp' hu (continuous_comp' (continuous_fst' tX tY) (continuous_fst' _ unitTop)))) 0
        let s1 : { q : (X × Y) × UnitInterval // q ∈ Wpos } → UnitInterval :=
          fun q => ⟨q.val.2.val * min 1 ((v q.val.1.2).val / (u q.val.1.1).val), by
            have hmin0 : 0 ≤ min 1 ((v q.val.1.2).val / (u q.val.1.1).val) :=
              le_min zero_le_one (div_nonneg (v q.val.1.2).property.1 (le_of_lt q.property))
            exact ⟨mul_nonneg q.val.2.property.1 hmin0,
              by calc q.val.2.val * min 1 ((v q.val.1.2).val / (u q.val.1.1).val) ≤ 1 * 1 :=
                mul_le_mul q.val.2.property.2 (min_le_left _ _) hmin0 zero_le_one
                _ = 1 := one_mul 1⟩⟩
        have hs1_cont : @Continuous { q : (X × Y) × UnitInterval // q ∈ Wpos } UnitInterval
            (subspaceTop (prodTop (prodTop tX tY) unitTop) Wpos) unitTop s1 :=
          continuous_subtype_mk'
            (continuous_real_mul
              (continuous_comp' (continuous_subtype_val' realTop _)
                (continuous_comp' (continuous_snd' _ unitTop) (continuous_subtype_val' (prodTop (prodTop tX tY) unitTop) Wpos)))
              (continuous_real_min (continuous_const' (subspaceTop (prodTop (prodTop tX tY) unitTop) Wpos) realTop 1)
                (continuous_real_div
                  (continuous_comp' (continuous_subtype_val' realTop _)
                    (continuous_comp' hv (continuous_comp' (continuous_snd' tX tY)
                      (continuous_comp' (continuous_fst' _ unitTop) (continuous_subtype_val' (prodTop (prodTop tX tY) unitTop) Wpos)))))
                  (continuous_comp' (continuous_subtype_val' realTop _)
                    (continuous_comp' hu (continuous_comp' (continuous_fst' tX tY)
                      (continuous_comp' (continuous_fst' _ unitTop) (continuous_subtype_val' (prodTop (prodTop tX tY) unitTop) Wpos)))))
                  (fun q => ne_of_gt q.property))))
            (fun q => And.intro
              (mul_nonneg q.val.2.property.1 (le_min zero_le_one (div_nonneg (v q.val.1.2).property.1 (le_of_lt q.property))))
              (le_trans (mul_le_mul q.val.2.property.2 (min_le_left _ _)
                (le_min zero_le_one (div_nonneg (v q.val.1.2).property.1 (le_of_lt q.property))) zero_le_one) (le_of_eq (one_mul 1))))
        have hJ1_eq : ∀ q : { q : (X × Y) × UnitInterval // q ∈ Wpos },
            (J q.val).1 = H (q.val.1.1, s1 q) := by
          intro ⟨⟨⟨x, y⟩, t⟩, hpos⟩
          dsimp only [J, s1]
          split
          · next hlt =>
            dsimp only; congr 1; apply Prod.ext; · rfl
            apply Subtype.ext
            change t.val * ((v y).val / (u x).val) = t.val * min 1 ((v y).val / (u x).val)
            rw [min_eq_right ((div_le_one hpos).mpr (le_of_lt hlt))]
          · next hnlt =>
            have hge : (u x).val ≤ (v y).val := not_lt.mp hnlt
            have hmin1 : min 1 ((v y).val / (u x).val) = 1 :=
              min_eq_left ((one_le_div hpos).mpr hge)
            split
            · dsimp only; congr 1; apply Prod.ext; · rfl
              apply Subtype.ext; change t.val = t.val * min 1 ((v y).val / (u x).val); rw [hmin1, mul_one]
            · dsimp only; congr 1; apply Prod.ext; · rfl
              apply Subtype.ext; change t.val = t.val * min 1 ((v y).val / (u x).val); rw [hmin1, mul_one]
        have hcomp : @Continuous _ X (subspaceTop (prodTop (prodTop tX tY) unitTop) Wpos) tX
            (fun q => H (q.val.1.1, s1 q)) :=
          continuous_comp' hH (continuous_prod_mk'
            (continuous_comp' (continuous_fst' tX tY)
              (continuous_comp' (continuous_fst' _ unitTop) (continuous_subtype_val' _ _)))
            hs1_cont)
        rcases preimage_open hcomp hVx with ⟨W', hW', hWW'⟩
        have hmem : ((x₀, y₀), t₀) ∈ W' ∩ Wpos := by
          refine ⟨(hWW' ⟨((x₀, y₀), t₀), hu_pos⟩).mp ?_, hu_pos⟩
          change H (x₀, s1 ⟨((x₀, y₀), t₀), hu_pos⟩) ∈ Vx
          rw [← hJ1_eq ⟨((x₀, y₀), t₀), hu_pos⟩]
          exact hJx
        refine ⟨W' ∩ Wpos, (prodTop (prodTop tX tY) unitTop).isOpen_inter _ _ hW' hWpos, hmem, fun q hq => ?_⟩
        rw [hJ1_eq ⟨q, hq.2⟩]
        exact (hWW' ⟨q, hq.2⟩).mpr hq.1
    have h2_open : ∃ U : Set ((X × Y) × UnitInterval),
        @IsOpen _ (prodTop (prodTop tX tY) unitTop) U ∧ ((x₀, y₀), t₀) ∈ U ∧
        ∀ q ∈ U, (J q).2 ∈ Vy := by
      by_cases hv_zero : (v y₀).val = 0
      · have hy₀B : y₀ ∈ B := (hv0 y₀).mp hv_zero
        have hJy' : (J ((x₀, y₀), t₀)).2 = y₀ := by
          dsimp only [J]
          split
          · exact hKB y₀ hy₀B _
          · split
            · exact hKB y₀ hy₀B _
            · exact hKB y₀ hy₀B _
        rw [hJy'] at hJy
        rcases tube_lemma_unitInterval tY y₀ (K ⁻¹' Vy) (preimage_open hK hVy)
          (fun s => by change K (y₀, s) ∈ Vy; rw [hKB y₀ hy₀B s]; exact hJy) with ⟨Uy, hUy, hy₀Uy, hUyV⟩
        refine ⟨(fun q : (X × Y) × UnitInterval => q.1.2) ⁻¹' Uy, ?_, hy₀Uy, fun ⟨⟨x, y⟩, t⟩ hy => ?_⟩
        · exact preimage_open (continuous_comp' (continuous_snd' tX tY) (continuous_fst' (prodTop tX tY) unitTop)) hUy
        · dsimp only [J]
          split
          · exact hUyV y hy _
          · split
            · exact hUyV y hy _
            · exact hUyV y hy _
      · have hv_pos : 0 < (v y₀).val := lt_of_le_of_ne (v y₀).property.1 (Ne.symm hv_zero)
        let Wpos : Set ((X × Y) × UnitInterval) := { q | 0 < (v q.1.2).val }
        have hWpos : @IsOpen _ (prodTop (prodTop tX tY) unitTop) Wpos :=
          isOpen_real_gt (continuous_comp' (continuous_subtype_val' realTop _)
            (continuous_comp' hv (continuous_comp' (continuous_snd' tX tY) (continuous_fst' _ unitTop)))) 0
        let s2 : { q : (X × Y) × UnitInterval // q ∈ Wpos } → UnitInterval :=
          fun q => ⟨q.val.2.val * min 1 ((u q.val.1.1).val / (v q.val.1.2).val), by
            have hmin0 : 0 ≤ min 1 ((u q.val.1.1).val / (v q.val.1.2).val) :=
              le_min zero_le_one (div_nonneg (u q.val.1.1).property.1 (le_of_lt q.property))
            exact ⟨mul_nonneg q.val.2.property.1 hmin0,
              by calc q.val.2.val * min 1 ((u q.val.1.1).val / (v q.val.1.2).val) ≤ 1 * 1 :=
                mul_le_mul q.val.2.property.2 (min_le_left _ _) hmin0 zero_le_one
                _ = 1 := one_mul 1⟩⟩
        have hs2_cont : @Continuous { q : (X × Y) × UnitInterval // q ∈ Wpos } UnitInterval
            (subspaceTop (prodTop (prodTop tX tY) unitTop) Wpos) unitTop s2 :=
          continuous_subtype_mk'
            (continuous_real_mul
              (continuous_comp' (continuous_subtype_val' realTop _)
                (continuous_comp' (continuous_snd' _ unitTop) (continuous_subtype_val' (prodTop (prodTop tX tY) unitTop) Wpos)))
              (continuous_real_min (continuous_const' (subspaceTop (prodTop (prodTop tX tY) unitTop) Wpos) realTop 1)
                (continuous_real_div
                  (continuous_comp' (continuous_subtype_val' realTop _)
                    (continuous_comp' hu (continuous_comp' (continuous_fst' tX tY)
                      (continuous_comp' (continuous_fst' _ unitTop) (continuous_subtype_val' (prodTop (prodTop tX tY) unitTop) Wpos)))))
                  (continuous_comp' (continuous_subtype_val' realTop _)
                    (continuous_comp' hv (continuous_comp' (continuous_snd' tX tY)
                      (continuous_comp' (continuous_fst' _ unitTop) (continuous_subtype_val' (prodTop (prodTop tX tY) unitTop) Wpos)))))
                  (fun q => ne_of_gt q.property))))
            (fun q => And.intro
              (mul_nonneg q.val.2.property.1 (le_min zero_le_one (div_nonneg (u q.val.1.1).property.1 (le_of_lt q.property))))
              (le_trans (mul_le_mul q.val.2.property.2 (min_le_left _ _)
                (le_min zero_le_one (div_nonneg (u q.val.1.1).property.1 (le_of_lt q.property))) zero_le_one) (le_of_eq (one_mul 1))))
        have hJ2_eq : ∀ q : { q : (X × Y) × UnitInterval // q ∈ Wpos },
            (J q.val).2 = K (q.val.1.2, s2 q) := by
          intro ⟨⟨⟨x, y⟩, t⟩, hpos⟩
          dsimp only [J, s2]
          split
          · next hlt =>
            have hmin1 : min 1 ((u x).val / (v y).val) = 1 :=
              min_eq_left ((one_le_div hpos).mpr (le_of_lt hlt))
            dsimp only; congr 1; apply Prod.ext; · rfl
            apply Subtype.ext; change t.val = t.val * min 1 ((u x).val / (v y).val); rw [hmin1, mul_one]
          · next hnlt =>
            split
            · next hlt2 =>
              dsimp only; congr 1; apply Prod.ext; · rfl
              apply Subtype.ext
              change t.val * ((u x).val / (v y).val) = t.val * min 1 ((u x).val / (v y).val)
              rw [min_eq_right ((div_le_one hpos).mpr (le_of_lt hlt2))]
            · next hnlt2 =>
              have hge : (v y).val ≤ (u x).val := not_lt.mp hnlt2
              have hmin1 : min 1 ((u x).val / (v y).val) = 1 :=
                min_eq_left ((one_le_div hpos).mpr hge)
              dsimp only; congr 1; apply Prod.ext; · rfl
              apply Subtype.ext; change t.val = t.val * min 1 ((u x).val / (v y).val); rw [hmin1, mul_one]
        have hcomp : @Continuous _ Y (subspaceTop (prodTop (prodTop tX tY) unitTop) Wpos) tY
            (fun q => K (q.val.1.2, s2 q)) :=
          continuous_comp' hK (continuous_prod_mk'
            (continuous_comp' (continuous_snd' tX tY)
              (continuous_comp' (continuous_fst' _ unitTop) (continuous_subtype_val' _ _)))
            hs2_cont)
        rcases preimage_open hcomp hVy with ⟨W', hW', hWW'⟩
        have hmem : ((x₀, y₀), t₀) ∈ W' ∩ Wpos := by
          refine ⟨(hWW' ⟨((x₀, y₀), t₀), hv_pos⟩).mp ?_, hv_pos⟩
          change K (y₀, s2 ⟨((x₀, y₀), t₀), hv_pos⟩) ∈ Vy
          rw [← hJ2_eq ⟨((x₀, y₀), t₀), hv_pos⟩]
          exact hJy
        refine ⟨W' ∩ Wpos, (prodTop (prodTop tX tY) unitTop).isOpen_inter _ _ hW' hWpos, hmem, fun q hq => ?_⟩
        rw [hJ2_eq ⟨q, hq.2⟩]
        exact (hWW' ⟨q, hq.2⟩).mpr hq.1
    rcases h1_open with ⟨U₁, hU₁, hmem₁, h1⟩
    rcases h2_open with ⟨U₂, hU₂, hmem₂, h2⟩
    exact ⟨U₁ ∩ U₂, (prodTop (prodTop tX tY) unitTop).isOpen_inter _ _ hU₁ hU₂, ⟨hmem₁, hmem₂⟩,
      fun q hq => hVxy (J q).1 (J q).2 (h1 q hq.1) (h2 q hq.2)⟩
  refine ⟨w, J, hw_cont, hJ_cont, ?_, ?_, ?_, ?_⟩
  · intro ⟨x, y⟩
    change (u x).val * (v y).val = 0 ↔ x ∈ A ∨ y ∈ B
    rw [mul_eq_zero, hu0, hv0]
  · intro ⟨x, y⟩
    dsimp only [J]
    split
    · apply Prod.ext
      · trans H (x, unitZero)
        · dsimp only; congr 1; apply Prod.ext; · rfl
          apply Subtype.ext; exact zero_mul _
        · exact hH0 x
      · exact hK0 y
    · split
      · apply Prod.ext
        · exact hH0 x
        · trans K (y, unitZero)
          · dsimp only; congr 1; apply Prod.ext; · rfl
            apply Subtype.ext; exact zero_mul _
          · exact hK0 y
      · exact Prod.ext (hH0 x) (hK0 y)
  · intro ⟨x, y⟩ hxy t
    rcases hxy with hxA | hyB
    · have hu_eq : (u x).val = 0 := (hu0 x).mpr hxA
      dsimp only [J]
      have h1 : ¬ ((v y).val < (u x).val) := by rw [hu_eq]; exact not_lt.mpr (v y).property.1
      rw [dif_neg h1]
      split
      · apply Prod.ext
        · exact hHA x hxA t
        · trans K (y, unitZero)
          · dsimp only; congr 1; apply Prod.ext; · rfl
            apply Subtype.ext; change t.val * ((u x).val / (v y).val) = 0; rw [hu_eq, zero_div, mul_zero]
          · exact hK0 y
      · next hnlt =>
        have hv_eq : (v y).val = 0 := le_antisymm (le_trans (not_lt.mp hnlt) (le_of_eq hu_eq)) (v y).property.1
        exact Prod.ext (hHA x hxA t) (hKB y ((hv0 y).mp hv_eq) t)
    · have hv_eq : (v y).val = 0 := (hv0 y).mpr hyB
      dsimp only [J]
      split
      · apply Prod.ext
        · trans H (x, unitZero)
          · dsimp only; congr 1; apply Prod.ext; · rfl
            apply Subtype.ext; change t.val * ((v y).val / (u x).val) = 0; rw [hv_eq, zero_div, mul_zero]
          · exact hH0 x
        · exact hKB y hyB t
      · next hnlt =>
        have hu_eq : (u x).val = 0 := le_antisymm (le_trans (not_lt.mp hnlt) (le_of_eq hv_eq)) (u x).property.1
        have h2 : ¬ ((u x).val < (v y).val) := by rw [hu_eq, hv_eq]; exact lt_irrefl 0
        rw [dif_neg h2]
        exact Prod.ext (hHA x ((hu0 x).mp hu_eq) t) (hKB y hyB t)
  · intro ⟨x, y⟩ hwlt
    change (u x).val * (v y).val < 1 at hwlt
    dsimp only [J]
    split
    · next hlt =>
      right
      have hvlt : (v y).val < 1 := by
        by_contra hge
        have hv1 : (v y).val = 1 := le_antisymm (v y).property.2 (not_lt.mp hge)
        rw [hv1] at hlt
        exact not_lt_of_ge (u x).property.2 hlt
      exact hK1 y hvlt
    · next hnlt =>
      have hule : (u x).val ≤ (v y).val := not_lt.mp hnlt
      have hult : (u x).val < 1 := by
        by_contra hge
        have hu1 : (u x).val = 1 := le_antisymm (u x).property.2 (not_lt.mp hge)
        have hv1 : (v y).val = 1 := le_antisymm (v y).property.2 (le_trans (le_of_eq hu1.symm) hule)
        rw [hu1, hv1, mul_one] at hwlt
        exact lt_irrefl 1 hwlt
      split
      · left; exact hH1 x hult
      · left; exact hH1 x hult

/-! ### 5. Part 4: Positive Geometric and Combinatorial Subcategories -/

private theorem two_pos' : (0 : ℝ) < 2 := by
  rw [← one_add_one_eq_two]; exact add_pos zero_lt_one zero_lt_one

private theorem four_pos' : (0 : ℝ) < 4 := by
  have h4 : (4 : ℝ) = 2 + 2 := by norm_cast
  rw [h4]; exact add_pos two_pos' two_pos'

private theorem part4a_collar (X : Type) (tX : TopologicalSpace X) (A : Set X)
    (hcol : HasCollar tX A) :
    IsClosedHurewiczCofibration tX A := by
  rcases hcol with ⟨hAclosed, W, c, π, τ, hWopen, hAW, hc, hπ, hτ, hc0, hπc, hτc, hcinv, hHalf⟩
  refine ⟨hAclosed, (part2_strom X tX A hAclosed).mpr ?_⟩
  let zeroH : HalfOpenInterval := ⟨0, le_refl 0, zero_lt_one⟩
  have hτ_zero_of_mem : ∀ (a : X) (ha : a ∈ A), (τ ⟨a, hAW a ha⟩).val = 0 := by
    intro a ha
    have heq : c (⟨a, ha⟩, zeroH) = ⟨a, hAW a ha⟩ := Subtype.ext (hc0 ⟨a, ha⟩)
    rw [← heq, hτc]
  have hπ_of_mem : ∀ (a : X) (ha : a ∈ A), (π ⟨a, hAW a ha⟩).val = a := by
    intro a ha
    have heq : c (⟨a, ha⟩, zeroH) = ⟨a, hAW a ha⟩ := Subtype.ext (hc0 ⟨a, ha⟩)
    rw [← heq, hπc]
  have hmem_of_τ_zero : ∀ (x : X) (h : x ∈ W), (τ ⟨x, h⟩).val = 0 → x ∈ A := by
    intro x h hτ0
    have hτeq : τ ⟨x, h⟩ = zeroH := Subtype.ext hτ0
    have hx : x = (c (π ⟨x, h⟩, zeroH)).val := by
      rw [← hτeq, hcinv ⟨x, h⟩]
    rw [hx, hc0]
    exact (π ⟨x, h⟩).property
  let Chalf : Set X := { x : X | ∃ h : x ∈ W, (τ ⟨x, h⟩).val ≤ 1 / 2 }
  let U₂ : Set X := Chalfᶜ
  have hU₂open : @IsOpen X tX U₂ := hHalf.isOpen_compl
  have hcovX : ∀ x : X, x ∈ W ∨ x ∈ U₂ := by
    intro x
    by_cases hx : x ∈ W
    · exact Or.inl hx
    · exact Or.inr (fun ⟨h, _⟩ => hx h)
  let uVal : X → ℝ := fun x =>
    @dite ℝ (x ∈ W) (Classical.propDecidable _)
      (fun h => min 1 (4 * (τ ⟨x, h⟩).val))
      (fun _ => 1)
  have hu_mem : ∀ x, 0 ≤ uVal x ∧ uVal x ≤ 1 := by
    intro x
    dsimp only [uVal]
    split
    · next h =>
      exact ⟨le_min zero_le_one (mul_nonneg (le_of_lt four_pos') (τ ⟨x, h⟩).property.1), min_le_left _ _⟩
    · exact ⟨zero_le_one, le_refl 1⟩
  have huVal_cont : @Continuous X ℝ tX realTop uVal := by
    apply continuous_of_open_cover hWopen hU₂open hcovX
    · have hEq : (fun w : { x : X // x ∈ W } => uVal w.val) = fun w => min 1 (4 * (τ w).val) := by
        funext w; dsimp only [uVal]; rw [dif_pos w.property]
      rw [hEq]
      exact continuous_real_min (continuous_const' _ realTop 1)
        (continuous_real_mul (continuous_const' _ realTop 4)
          (continuous_comp' (continuous_subtype_val' realTop _) hτ))
    · have hEq : (fun q : { x : X // x ∈ U₂ } => uVal q.val) = fun _ => 1 := by
        funext q
        dsimp only [uVal]
        split
        · next h =>
          have hgt : 1 / 2 < (τ ⟨q.val, h⟩).val := not_le.mp (fun hle => q.property ⟨h, hle⟩)
          have h1le : 1 ≤ 4 * (τ ⟨q.val, h⟩).val := by
            have h2lt : (2 : ℝ) < 4 * (τ ⟨q.val, h⟩).val := by
              have hmul := mul_lt_mul_of_pos_left hgt four_pos'
              have h42 : (4 : ℝ) * (1 / 2) = 2 := by
                have h4 : (4 : ℝ) = 2 * 2 := by norm_cast
                rw [h4, mul_assoc, mul_one_div_cancel (ne_of_gt two_pos'), mul_one]
              rwa [h42] at hmul
            exact le_of_lt (lt_trans (by rw [← one_add_one_eq_two]; exact lt_add_of_pos_right 1 zero_lt_one) h2lt)
          exact min_eq_left h1le
        · rfl
      rw [hEq]
      exact continuous_const' _ realTop 1
  let u : X → UnitInterval := fun x => ⟨uVal x, hu_mem x⟩
  let φ : ℝ → ℝ := fun s => max 0 (min 1 (2 - 4 * s))
  have hφ_mem : ∀ s, 0 ≤ φ s ∧ φ s ≤ 1 := fun s =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hφ_zero : ∀ s, 1 / 2 ≤ s → φ s = 0 := by
    intro s hs
    dsimp only [φ]
    have h2le : (2 : ℝ) ≤ 4 * s := by
      have hmul := mul_le_mul_of_nonneg_left hs (le_of_lt four_pos')
      have h42 : (4 : ℝ) * (1 / 2) = 2 := by
        have h4 : (4 : ℝ) = 2 * 2 := by norm_cast
        rw [h4, mul_assoc, mul_one_div_cancel (ne_of_gt two_pos'), mul_one]
      rwa [h42] at hmul
    exact max_eq_left (le_trans (min_le_right _ _) (sub_nonpos.mpr h2le))
  have hφ_one : ∀ s, 4 * s ≤ 1 → φ s = 1 := by
    intro s hs
    dsimp only [φ]
    have h1le : 1 ≤ 2 - 4 * s := by
      have h21 : (2 : ℝ) - 1 = 1 := by rw [← one_add_one_eq_two, add_sub_cancel_right]
      rw [← h21]
      exact sub_le_sub_left hs 2
    rw [min_eq_left h1le, max_eq_right zero_le_one]
  let scale : HalfOpenInterval → UnitInterval → HalfOpenInterval := fun s t =>
    ⟨(1 - t.val * φ s.val) * s.val, by
      have htf0 : 0 ≤ t.val * φ s.val := mul_nonneg t.property.1 (hφ_mem s.val).1
      have htf1 : t.val * φ s.val ≤ 1 :=
        le_trans (mul_le_mul t.property.2 (hφ_mem s.val).2 (hφ_mem s.val).1 zero_le_one) (le_of_eq (one_mul 1))
      have h10 : 0 ≤ 1 - t.val * φ s.val := sub_nonneg.mpr htf1
      have h11 : 1 - t.val * φ s.val ≤ 1 := sub_le_self 1 htf0
      refine ⟨mul_nonneg h10 s.property.1, ?_⟩
      exact lt_of_le_of_lt (le_trans (mul_le_mul_of_nonneg_right h11 s.property.1) (le_of_eq (one_mul _))) s.property.2⟩
  let H : X × UnitInterval → X := fun p =>
    @dite X (p.1 ∈ W) (Classical.propDecidable _)
      (fun h => (c (π ⟨p.1, h⟩, scale (τ ⟨p.1, h⟩) p.2)).val)
      (fun _ => p.1)
  have hH_cont : @Continuous (X × UnitInterval) X (prodTop tX unitTop) tX H := by
    let OW : Set (X × UnitInterval) := Prod.fst ⁻¹' W
    let OU : Set (X × UnitInterval) := Prod.fst ⁻¹' U₂
    have hOW : @IsOpen (X × UnitInterval) (prodTop tX unitTop) OW :=
      preimage_open (continuous_fst' tX unitTop) hWopen
    have hOU : @IsOpen (X × UnitInterval) (prodTop tX unitTop) OU :=
      preimage_open (continuous_fst' tX unitTop) hU₂open
    apply continuous_of_open_cover hOW hOU (fun p => hcovX p.1)
    · have hEq : (fun q : { p : X × UnitInterval // p ∈ OW } => H q.val) =
          fun q => (c (π ⟨q.val.1, q.property⟩, scale (τ ⟨q.val.1, q.property⟩) q.val.2)).val := by
        funext q; dsimp only [H]; exact dif_pos q.property
      rw [hEq]
      have hw : @Continuous { p : X × UnitInterval // p ∈ OW } { x : X // x ∈ W }
          (subspaceTop (prodTop tX unitTop) OW) (subspaceTop tX W) (fun q => ⟨q.val.1, q.property⟩) :=
        continuous_subtype_mk'
          (continuous_comp' (continuous_fst' tX unitTop) (continuous_subtype_val' _ _)) (fun q => q.property)
      have hτq : @Continuous { p : X × UnitInterval // p ∈ OW } ℝ
          (subspaceTop (prodTop tX unitTop) OW) realTop (fun q => (τ ⟨q.val.1, q.property⟩).val) :=
        continuous_comp' (continuous_subtype_val' realTop _) (continuous_comp' hτ hw)
      have htq : @Continuous { p : X × UnitInterval // p ∈ OW } ℝ
          (subspaceTop (prodTop tX unitTop) OW) realTop (fun q => q.val.2.val) :=
        continuous_comp' (continuous_subtype_val' realTop _)
          (continuous_comp' (continuous_snd' tX unitTop) (continuous_subtype_val' _ _))
      have hφq : @Continuous { p : X × UnitInterval // p ∈ OW } ℝ
          (subspaceTop (prodTop tX unitTop) OW) realTop (fun q => φ (τ ⟨q.val.1, q.property⟩).val) :=
        continuous_real_max (continuous_const' _ realTop 0)
          (continuous_real_min (continuous_const' _ realTop 1)
            (continuous_real_sub (continuous_const' _ realTop 2)
              (continuous_real_mul (continuous_const' _ realTop 4) hτq)))
      have hscale : @Continuous { p : X × UnitInterval // p ∈ OW } HalfOpenInterval
          (subspaceTop (prodTop tX unitTop) OW) halfOpenTop
          (fun q => scale (τ ⟨q.val.1, q.property⟩) q.val.2) :=
        continuous_subtype_mk'
          (continuous_real_mul (continuous_real_sub (continuous_const' _ realTop 1) (continuous_real_mul htq hφq)) hτq)
          (fun q => (scale (τ ⟨q.val.1, q.property⟩) q.val.2).property)
      exact continuous_comp' (continuous_subtype_val' tX W)
        (continuous_comp' hc (continuous_prod_mk' (continuous_comp' hπ hw) hscale))
    · have hEq : (fun q : { p : X × UnitInterval // p ∈ OU } => H q.val) = fun q => q.val.1 := by
        funext q
        dsimp only [H]
        split
        · next h =>
          have hgt : 1 / 2 < (τ ⟨q.val.1, h⟩).val := not_le.mp (fun hle => q.property ⟨h, hle⟩)
          have hsc : scale (τ ⟨q.val.1, h⟩) q.val.2 = τ ⟨q.val.1, h⟩ := by
            apply Subtype.ext
            change (1 - q.val.2.val * φ (τ ⟨q.val.1, h⟩).val) * (τ ⟨q.val.1, h⟩).val = (τ ⟨q.val.1, h⟩).val
            rw [hφ_zero _ (le_of_lt hgt), mul_zero, sub_zero, one_mul]
          rw [hsc, hcinv ⟨q.val.1, h⟩]
        · rfl
      rw [hEq]
      exact continuous_comp' (continuous_fst' tX unitTop) (continuous_subtype_val' _ _)
  refine ⟨u, H, continuous_subtype_mk' huVal_cont hu_mem, hH_cont, ?_, ?_, ?_, ?_⟩
  · intro x
    change uVal x = 0 ↔ x ∈ A
    constructor
    · intro hu0
      dsimp only [uVal] at hu0
      split at hu0
      · next h =>
        have h4τ : 4 * (τ ⟨x, h⟩).val = 0 := by
          rcases min_cases 1 (4 * (τ ⟨x, h⟩).val) with ⟨heq, _⟩ | ⟨heq, _⟩
          · rw [heq] at hu0; exact False.elim (one_ne_zero hu0)
          · rwa [heq] at hu0
        have hτ0 : (τ ⟨x, h⟩).val = 0 :=
          (mul_eq_zero.mp h4τ).resolve_left (ne_of_gt four_pos')
        exact hmem_of_τ_zero x h hτ0
      · exact False.elim (one_ne_zero hu0)
    · intro hxA
      dsimp only [uVal]
      rw [dif_pos (hAW x hxA), hτ_zero_of_mem x hxA, mul_zero]
      exact min_eq_right zero_le_one
  · intro x
    dsimp only [H]
    split
    · next h =>
      have hsc : scale (τ ⟨x, h⟩) unitZero = τ ⟨x, h⟩ := by
        apply Subtype.ext
        change (1 - 0 * φ (τ ⟨x, h⟩).val) * (τ ⟨x, h⟩).val = (τ ⟨x, h⟩).val
        rw [zero_mul, sub_zero, one_mul]
      rw [hsc, hcinv ⟨x, h⟩]
    · rfl
  · intro a ha t
    dsimp only [H]
    rw [dif_pos (hAW a ha)]
    have hsc : scale (τ ⟨a, hAW a ha⟩) t = zeroH := by
      apply Subtype.ext
      change (1 - t.val * φ (τ ⟨a, hAW a ha⟩).val) * (τ ⟨a, hAW a ha⟩).val = 0
      rw [hτ_zero_of_mem a ha, mul_zero]
    rw [hsc, hc0, hπ_of_mem a ha]
  · intro x hult
    change uVal x < 1 at hult
    dsimp only [uVal] at hult
    dsimp only [H]
    split at hult
    · next h =>
      rw [dif_pos h]
      have h4lt : 4 * (τ ⟨x, h⟩).val < 1 := by
        rcases min_cases 1 (4 * (τ ⟨x, h⟩).val) with ⟨heq, _⟩ | ⟨heq, _⟩
        · rw [heq] at hult; exact False.elim (lt_irrefl 1 hult)
        · rwa [heq] at hult
      have hsc : scale (τ ⟨x, h⟩) unitOne = zeroH := by
        apply Subtype.ext
        change (1 - 1 * φ (τ ⟨x, h⟩).val) * (τ ⟨x, h⟩).val = 0
        rw [hφ_one _ (le_of_lt h4lt), mul_one, sub_self, zero_mul]
      rw [hsc, hc0]
      exact (π ⟨x, h⟩).property
    · exact False.elim (lt_irrefl 1 hult)

/-! ### 6. Part 5: Sharp Counterexample in `ℝ` (`harmonicClosedSet`) -/

private theorem ivt_real (a b : ℝ) (hab : a ≤ b) (f : ℝ → ℝ)
    (hf : @Continuous ℝ ℝ realTop realTop f) (c : ℝ) (hfa : f a ≤ c) (hfb : c ≤ f b) :
    ∃ x : ℝ, a ≤ x ∧ x ≤ b ∧ f x = c := by
  let S : Set ℝ := { t : ℝ | a ≤ t ∧ t ≤ b ∧ f t ≤ c }
  have hSne : S.Nonempty := ⟨a, le_refl a, hab, hfa⟩
  have hSbdd : BddAbove S := ⟨b, fun _ ht => ht.2.1⟩
  let x : ℝ := sSup S
  have hax : a ≤ x := le_csSup hSbdd ⟨le_refl a, hab, hfa⟩
  have hxb : x ≤ b := csSup_le hSne (fun _ ht => ht.2.1)
  have hfx_le : f x ≤ c := by
    by_contra hgt
    have hpos : 0 < f x - c := sub_pos.mpr (not_le.mp hgt)
    rcases (continuous_to_real_iff realTop f).mp hf x (f x - c) hpos with ⟨U, hU, hxU, hclose⟩
    rcases hU x hxU with ⟨ε, hε, hball⟩
    rcases exists_lt_of_lt_csSup hSne (sub_lt_self x hε) with ⟨t, htS, htx⟩
    have ht_le : t ≤ x := le_csSup hSbdd htS
    have htU : t ∈ U := hball t (by
      rw [abs_lt]
      exact ⟨neg_lt_sub_iff_lt_add.mpr (by rw [add_comm]; exact sub_lt_iff_lt_add.mp htx),
        lt_of_le_of_lt (sub_nonpos.mpr ht_le) hε⟩)
    have hcl := (abs_lt.mp (hclose t htU)).1
    have hlt : c < f t := by
      rw [neg_sub] at hcl
      exact sub_lt_sub_iff_right (f x) |>.mp hcl
    exact not_lt_of_ge htS.2.2 hlt
  have hfx_ge : c ≤ f x := by
    by_contra hlt
    have hpos : 0 < c - f x := sub_pos.mpr (not_le.mp hlt)
    have hxb_lt : x < b := lt_of_le_of_ne hxb (fun heq => by
      rw [heq] at hlt; exact hlt hfb)
    rcases (continuous_to_real_iff realTop f).mp hf x (c - f x) hpos with ⟨U, hU, hxU, hclose⟩
    rcases hU x hxU with ⟨ε, hε, hball⟩
    let d : ℝ := min b (x + ε / 2)
    have hxd : x < d := lt_min hxb_lt (lt_add_of_pos_right x (half_pos hε))
    have hdU : d ∈ U := hball d (by
      rw [abs_lt]
      exact ⟨lt_trans (neg_lt_zero.mpr hε) (sub_pos.mpr hxd),
        lt_of_le_of_lt (sub_le_iff_le_add'.mpr (min_le_right _ _)) (half_lt_self hε)⟩)
    have hfd : f d < c := sub_lt_sub_iff_right (f x) |>.mp (abs_lt.mp (hclose d hdU)).2
    have hdS : d ∈ S := ⟨le_trans hax (le_of_lt hxd), min_le_left _ _, le_of_lt hfd⟩
    exact not_lt_of_ge (le_csSup hSbdd hdS) hxd
  exact ⟨x, hax, hxb, le_antisymm hfx_le hfx_ge⟩

private theorem harmonicClosedSet_isClosed : @IsClosed ℝ realTop harmonicClosedSet := by
  refine mk_isClosed ?_
  intro x hx
  have hx0 : x ≠ 0 := fun h => hx (Or.inl h)
  by_cases hneg : x < 0
  · refine ⟨-x, neg_pos.mpr hneg, fun y hy hyA => ?_⟩
    have hyneg : y < 0 := by
      have h1 := (abs_lt.mp hy).2
      rw [sub_lt_iff_lt_add, neg_add_cancel] at h1
      exact h1
    rcases hyA with rfl | ⟨n, rfl⟩
    · exact lt_irrefl 0 hyneg
    · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) :=
        div_pos zero_lt_one (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one)
      exact lt_asymm hyneg hpos
  · have hxpos : 0 < x := lt_of_le_of_ne (not_lt.mp hneg) (Ne.symm hx0)
    by_cases hgt1 : 1 < x
    · refine ⟨x - 1, sub_pos.mpr hgt1, fun y hy hyA => ?_⟩
      have hygt : 1 < y := by
        have h1 := (abs_lt.mp hy).1
        rw [neg_sub] at h1
        exact sub_lt_sub_iff_right x |>.mp h1
      rcases hyA with rfl | ⟨n, rfl⟩
      · exact not_lt_of_ge zero_le_one hygt
      · have hle1 : 1 / ((n : ℝ) + 1) ≤ 1 :=
          (div_le_one (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one)).mpr
            (le_add_of_nonneg_left (Nat.cast_nonneg n))
        exact not_lt_of_ge hle1 hygt
    · have hxle1 : x ≤ 1 := not_lt.mp hgt1
      rcases exists_nat_gt (1 / x) with ⟨N, hN⟩
      -- Pick the least m such that 1 / (m + 1) < x
      have hex : ∃ m : Nat, 1 / ((m : ℝ) + 1) < x := by
        refine ⟨N, ?_⟩
        have hpos : (0 : ℝ) < (N : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg N) zero_lt_one
        rw [div_lt_iff₀ hpos]
        have h1 : 1 / x < (N : ℝ) + 1 := lt_trans hN (lt_add_of_pos_right _ zero_lt_one)
        have h2 := (div_lt_iff₀ hxpos).mp h1
        rwa [mul_comm] at h2
      let m := Nat.find hex
      have hm_lt : 1 / ((m : ℝ) + 1) < x := Nat.find_spec hex
      have hm_pos : 0 < m := by
        by_contra h0
        have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
        rw [hm0] at hm_lt
        simp only [Nat.cast_zero, zero_add, div_one] at hm_lt
        exact not_lt_of_ge hxle1 hm_lt
      let k := m - 1
      have hmk : m = k + 1 := (Nat.sub_add_cancel hm_pos).symm
      have hk_ge : x ≤ 1 / ((k : ℝ) + 1) := by
        have hnot := Nat.find_min hex (Nat.sub_lt hm_pos Nat.zero_lt_one)
        exact not_lt.mp hnot
      have hk_gt : x < 1 / ((k : ℝ) + 1) :=
        lt_of_le_of_ne hk_ge (fun heq => hx (Or.inr ⟨k, heq⟩))
      let ε : ℝ := min (x - 1 / ((m : ℝ) + 1)) (1 / ((k : ℝ) + 1) - x)
      have hε : 0 < ε := lt_min (sub_pos.mpr hm_lt) (sub_pos.mpr hk_gt)
      refine ⟨ε, hε, fun y hy hyA => ?_⟩
      have hy_lo : 1 / ((m : ℝ) + 1) < y := by
        have h1 := (abs_lt.mp hy).1
        have h2 : - (x - 1 / ((m : ℝ) + 1)) < y - x :=
          lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) h1
        rw [neg_sub] at h2
        exact sub_lt_sub_iff_right x |>.mp h2
      have hy_hi : y < 1 / ((k : ℝ) + 1) := by
        have h1 := (abs_lt.mp hy).2
        have h2 : y - x < 1 / ((k : ℝ) + 1) - x := lt_of_lt_of_le h1 (min_le_right _ _)
        exact sub_lt_sub_iff_right x |>.mp h2
      rcases hyA with rfl | ⟨n, rfl⟩
      · have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) :=
          div_pos zero_lt_one (add_pos_of_nonneg_of_pos (Nat.cast_nonneg m) zero_lt_one)
        exact lt_asymm hy_lo hpos
      · have hnm : n < m := by
          by_contra hge
          have hmn : m ≤ n := not_lt.mp hge
          have hcast : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := add_le_add_left (Nat.cast_le.mpr hmn) 1
          have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
            one_div_le_one_div_of_le (add_pos_of_nonneg_of_pos (Nat.cast_nonneg m) zero_lt_one) hcast
          exact not_lt_of_ge hdiv hy_lo
        have hnk : n ≤ k := by
          rw [hmk] at hnm
          exact Nat.lt_succ_iff.mp hnm
        have hcast : (n : ℝ) + 1 ≤ (k : ℝ) + 1 := add_le_add_left (Nat.cast_le.mpr hnk) 1
        have hdiv : 1 / ((k : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
          one_div_le_one_div_of_le (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one) hcast
        exact not_lt_of_ge hdiv hy_hi

private theorem harmonicClosedSet_not_ndr : ¬ IsNDRPair realTop harmonicClosedSet := by
  rintro ⟨u, H, hu, hH, hu0, _, hHA, hH1⟩
  have hu0_zero : (u 0).val = 0 := (hu0 0).mpr (Or.inl rfl)
  have hu_cont_real : @Continuous ℝ ℝ realTop realTop (fun x => (u x).val) :=
    continuous_comp' (continuous_subtype_val' realTop _) hu
  rcases (continuous_to_real_iff realTop _).mp hu_cont_real 0 1 zero_lt_one with ⟨U, hU, h0U, hclose⟩
  rcases hU 0 h0U with ⟨δ, hδ, hball⟩
  rcases exists_nat_gt (1 / δ) with ⟨n, hn⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one
  have hn_lt : 1 / ((n : ℝ) + 1) < δ := by
    rw [div_lt_iff₀ hn_pos]
    have h1 : 1 / δ < (n : ℝ) + 1 := lt_trans hn (lt_add_of_pos_right _ zero_lt_one)
    have h2 := (div_lt_iff₀ hδ).mp h1
    rwa [mul_comm] at h2
  let a : ℝ := 1 / ((n : ℝ) + 1)
  let b : ℝ := 1 / ((n : ℝ) + 2)
  have hb_pos : (0 : ℝ) < (n : ℝ) + 2 :=
    add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) two_pos'
  have hba : b < a := by
    have h12 : (n : ℝ) + 1 < (n : ℝ) + 2 :=
      add_lt_add_right (by rw [← one_add_one_eq_two]; exact lt_add_of_pos_right 1 zero_lt_one) (n : ℝ)
    exact one_div_lt_one_div_of_lt hn_pos h12
  let c : ℝ := (b + a) / 2
  have hbc : b < c := by
    dsimp only [c]
    rw [lt_div_iff₀ two_pos', mul_two]
    exact add_lt_add_right hba b
  have hca : c < a := by
    dsimp only [c]
    rw [div_lt_iff₀ two_pos', mul_two]
    exact add_lt_add_left hba a
  have hc_pos : 0 < c := lt_trans (div_pos zero_lt_one hb_pos) hbc
  have hc_not_A : c ∉ harmonicClosedSet := by
    rintro (hc0 | ⟨k, hck⟩)
    · rw [hc0] at hc_pos; exact lt_irrefl 0 hc_pos
    · by_cases hkn : k ≤ n
      · have hle : a ≤ 1 / ((k : ℝ) + 1) :=
          one_div_le_one_div_of_le (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) zero_lt_one)
            (add_le_add_left (Nat.cast_le.mpr hkn) 1)
        rw [hck] at hca
        exact not_lt_of_ge hle hca
      · have hnk : n + 1 ≤ k := Nat.succ_le_of_lt (not_le.mp hkn)
        have hcast : (n : ℝ) + 2 ≤ (k : ℝ) + 1 := by
          have h1 : ((n + 1 : Nat) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hnk
          rw [Nat.cast_add, Nat.cast_one] at h1
          have h2 : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by
            rw [add_assoc, one_add_one_eq_two]
          rw [← h2]
          exact add_le_add_left h1 1
        have hle : 1 / ((k : ℝ) + 1) ≤ b := one_div_le_one_div_of_le hb_pos hcast
        rw [hck] at hbc
        exact not_lt_of_ge hle hbc
  let f : ℝ → ℝ := fun x => H (x, unitOne)
  have hf_cont : @Continuous ℝ ℝ realTop realTop f :=
    continuous_comp' hH (continuous_prod_mk' (continuous_id' realTop) (continuous_const' realTop unitTop unitOne))
  have hf0 : f 0 = 0 := hHA 0 (Or.inl rfl) unitOne
  have hfa : f a = a := hHA a (Or.inr ⟨n, rfl⟩) unitOne
  rcases ivt_real 0 a (le_of_lt (div_pos zero_lt_one hn_pos)) f hf_cont c
    (by rw [hf0]; exact le_of_lt hc_pos) (by rw [hfa]; exact le_of_lt hca) with ⟨y, hy0, hya, hfy⟩
  have hyU : y ∈ U := hball y (by
    rw [sub_zero, abs_of_nonneg hy0]
    exact lt_of_le_of_lt hya hn_lt)
  have huy : (u y).val < 1 := by
    have hcl := hclose y hyU
    rw [hu0_zero, sub_zero, abs_of_nonneg (u y).property.1] at hcl
    exact hcl
  have hfyA : H (y, unitOne) ∈ harmonicClosedSet := hH1 y huy
  change f y ∈ harmonicClosedSet at hfyA
  rw [hfy] at hfyA
  exact hc_not_A hfyA

private theorem part5_counterexample :
    @IsClosed ℝ realTop harmonicClosedSet ∧
      ¬ HasHEP realTop harmonicClosedSet ∧
      ¬ IsNDRPair realTop harmonicClosedSet :=
  ⟨harmonicClosedSet_isClosed,
   fun h => harmonicClosedSet_not_ndr ((part2_strom ℝ realTop harmonicClosedSet harmonicClosedSet_isClosed).mp h),
   harmonicClosedSet_not_ndr⟩

/-! #### Euclidean & `sumFinReal` Helpers + Part 4.3 (Full Subcomplexes) -/

private theorem sumFinReal_nonneg : ∀ {m : Nat} (f : Fin m → ℝ), (∀ i, 0 ≤ f i) → 0 ≤ sumFinReal f
  | 0, _, _ => le_refl 0
  | _ + 1, f, hf => add_nonneg (hf ⟨0, Nat.zero_lt_succ _⟩)
      (sumFinReal_nonneg (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) (fun _ => hf _))

private theorem sumFinReal_add : ∀ {m : Nat} (f g : Fin m → ℝ),
    sumFinReal (fun i => f i + g i) = sumFinReal f + sumFinReal g
  | 0, _, _ => (add_zero 0).symm
  | _ + 1, f, g => by
    simp only [sumFinReal]
    rw [sumFinReal_add (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      (fun i => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)]
    exact add_add_add_comm _ _ _ _

private theorem sumFinReal_mul_left : ∀ {m : Nat} (c : ℝ) (f : Fin m → ℝ),
    sumFinReal (fun i => c * f i) = c * sumFinReal f
  | 0, c, _ => (mul_zero c).symm
  | _ + 1, c, f => by
    simp only [sumFinReal]
    rw [sumFinReal_mul_left c (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩), mul_add]

private theorem sumFinReal_le : ∀ {m : Nat} (f g : Fin m → ℝ),
    (∀ i, f i ≤ g i) → sumFinReal f ≤ sumFinReal g
  | 0, _, _, _ => le_refl 0
  | _ + 1, f, g, h => add_le_add (h ⟨0, Nat.zero_lt_succ _⟩)
      (sumFinReal_le (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        (fun i => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) (fun _ => h _))

private theorem sumFinReal_eq_zero_iff : ∀ {m : Nat} (f : Fin m → ℝ),
    (∀ i, 0 ≤ f i) → (sumFinReal f = 0 ↔ ∀ i, f i = 0)
  | 0, _, _ => ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | m + 1, f, hf => by
    simp only [sumFinReal]
    have hrest : 0 ≤ sumFinReal (fun i : Fin m => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) :=
      sumFinReal_nonneg _ (fun i => hf _)
    constructor
    · intro hsum i
      have h0 : f ⟨0, Nat.zero_lt_succ _⟩ = 0 ∧
          sumFinReal (fun j : Fin m => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) = 0 :=
        (add_eq_zero_iff_of_nonneg (hf ⟨0, Nat.zero_lt_succ _⟩) hrest).mp hsum
      cases i using Fin.cases with
      | zero => exact h0.1
      | succ j =>
        exact (sumFinReal_eq_zero_iff (fun k : Fin m => f ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)
          (fun k => hf _)).mp h0.2 j
    · intro hall
      rw [hall ⟨0, Nat.zero_lt_succ _⟩, zero_add]
      exact (sumFinReal_eq_zero_iff (fun k : Fin m => f ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)
        (fun k => hf _)).mpr (fun k => hall _)

private theorem le_sumFinReal_of_nonneg : ∀ {m : Nat} (f : Fin m → ℝ),
    (∀ i, 0 ≤ f i) → ∀ i : Fin m, f i ≤ sumFinReal f
  | 0, _, _, i => Fin.elim0 i
  | m + 1, f, hf, i => by
    simp only [sumFinReal]
    cases i using Fin.cases with
    | zero =>
      exact le_add_of_nonneg_right (sumFinReal_nonneg _ (fun j => hf _))
    | succ j =>
      exact le_trans
        (le_sumFinReal_of_nonneg (fun k : Fin m => f ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)
          (fun k => hf _) j)
        (le_add_of_nonneg_left (hf ⟨0, Nat.zero_lt_succ _⟩))

private theorem continuous_euclid_coord {d : Nat} (i : Fin d) :
    @Continuous (Fin d → ℝ) ℝ (euclidTop d) realTop (fun x => x i) := by
  rw [continuous_to_real_iff]
  intro x ε hε
  refine ⟨{ y : Fin d → ℝ | ∀ j, |y j - x j| < ε }, ?_, fun j => by rw [sub_self, abs_zero]; exact hε,
    fun y hy => hy i⟩
  intro y hy
  -- Openness of the `l_∞` ball around `x`: find `δ = min_j (ε - |y j - x j|) > 0`
  have hmin_aux : ∀ k : Nat, k ≤ d →
      ∃ δ : ℝ, 0 < δ ∧ ∀ (j : Fin d), j.val < k → |y j - x j| + δ ≤ ε := by
    intro k hk
    induction k with
    | zero => exact ⟨1, zero_lt_one, fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩
    | succ k' ih =>
      rcases ih (Nat.le_of_succ_le hk) with ⟨δ₁, hδ₁, h1⟩
      let j₀ : Fin d := ⟨k', hk⟩
      let δ₂ : ℝ := ε - |y j₀ - x j₀|
      have hδ₂ : 0 < δ₂ := sub_pos.mpr (hy j₀)
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · exact le_trans (add_le_add_right (min_le_left _ _) _) (h1 j hlt)
      · have hjeq : j = j₀ := Fin.ext heq
        rw [hjeq]
        exact le_trans (add_le_add_right (min_le_right _ _) _) (le_of_eq (add_sub_cancel _ _))
  rcases hmin_aux d (Nat.le_refl d) with ⟨δ, hδ, hδle⟩
  refine ⟨δ, hδ, fun z hz j => ?_⟩
  have htri : |z j - x j| ≤ |z j - y j| + |y j - x j| := by
    have hsub : z j - x j = (z j - y j) + (y j - x j) := (sub_add_sub_cancel (z j) (y j) (x j)).symm
    rw [hsub]; exact abs_add_le _ _
  have h1 : |z j - y j| + |y j - x j| < |y j - x j| + δ := by
    rw [add_comm (|y j - x j|) δ]
    exact add_lt_add_left (hz j) _
  exact lt_of_le_of_lt htri (lt_of_lt_of_le h1 (hδle j j.isLt))

private theorem continuous_to_euclid {X : Type} {tX : TopologicalSpace X} {d : Nat}
    {f : X → Fin d → ℝ} (hf : ∀ i : Fin d, @Continuous X ℝ tX realTop (fun x => f x i)) :
    @Continuous X (Fin d → ℝ) tX (euclidTop d) f := by
  refine continuous_of_pointwise fun x V hV hfx => ?_
  rcases hV (f x) hfx with ⟨ε, hε, hball⟩
  have haux : ∀ k : Nat, k ≤ d →
      ∃ U : Set X, @IsOpen X tX U ∧ x ∈ U ∧ ∀ x' ∈ U, ∀ j : Fin d, j.val < k → |f x' j - f x j| < ε := by
    intro k hk
    induction k with
    | zero => exact ⟨Set.univ, tX.isOpen_univ, trivial, fun _ _ _ hj => False.elim (Nat.not_lt_zero _ hj)⟩
    | succ k' ih =>
      rcases ih (Nat.le_of_succ_le hk) with ⟨U₁, hU₁, hx1, h1⟩
      let j₀ : Fin d := ⟨k', hk⟩
      rcases (continuous_to_real_iff tX _).mp (hf j₀) x ε hε with ⟨U₂, hU₂, hx2, h2⟩
      refine ⟨U₁ ∩ U₂, tX.isOpen_inter _ _ hU₁ hU₂, ⟨hx1, hx2⟩, fun x' hx' j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · exact h1 x' hx'.1 j hlt
      · have hjeq : j = j₀ := Fin.ext heq
        rw [hjeq]; exact h2 x' hx'.2
  rcases haux d (Nat.le_refl d) with ⟨U, hU, hxU, hclose⟩
  exact ⟨U, hU, hxU, fun x' hx' => hball (f x') (fun j => hclose x' hx' j j.isLt)⟩

private theorem continuous_sumFinReal {X : Type} {tX : TopologicalSpace X} :
    ∀ {m : Nat} (f : Fin m → X → ℝ),
      (∀ i, @Continuous X ℝ tX realTop (f i)) →
      @Continuous X ℝ tX realTop (fun x => sumFinReal (fun i => f i x))
  | 0, _, _ => continuous_const' tX realTop 0
  | _ + 1, f, hf =>
    continuous_real_add (hf ⟨0, Nat.zero_lt_succ _⟩)
      (continuous_sumFinReal (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) (fun _ => hf _))

private theorem part4c_simplicial (m : Nat) (K : SimplicialComplex m) (V : Fin m → Prop) :
    IsClosedHurewiczCofibration (subspaceTop (euclidTop m) (Realization K))
      { x : { p : Fin m → ℝ // p ∈ Realization K } | x.val ∈ Realization (fullSubcomplex K V) } := by
  let L := fullSubcomplex K V
  let XK := { p : Fin m → ℝ // p ∈ Realization K }
  let tK := subspaceTop (euclidTop m) (Realization K)
  let AL : Set XK := { x : XK | x.val ∈ Realization L }
  let u0 : (Fin m → ℝ) → ℝ :=
    fun x => sumFinReal (fun i => @ite ℝ (V i) (Classical.propDecidable _) 0 (x i))
  have hu0_cont : @Continuous (Fin m → ℝ) ℝ (euclidTop m) realTop u0 :=
    continuous_sumFinReal (fun i (x : Fin m → ℝ) => @ite ℝ (V i) (Classical.propDecidable _) 0 (x i)) fun i => by
      by_cases hVi : V i
      · have hEq : (fun x : Fin m → ℝ => @ite ℝ (V i) (Classical.propDecidable _) 0 (x i)) = fun _ => 0 := by
          funext _; exact if_pos hVi
        rw [hEq]; exact continuous_const' _ realTop 0
      · have hEq : (fun x : Fin m → ℝ => @ite ℝ (V i) (Classical.propDecidable _) 0 (x i)) = fun x => x i := by
          funext x; exact if_neg hVi
        rw [hEq]; exact continuous_euclid_coord i
  have hu0_bdd : ∀ x ∈ Realization K, 0 ≤ u0 x ∧ u0 x ≤ 1 := by
    intro x hx
    refine ⟨sumFinReal_nonneg _ (fun i => by split <;> [exact le_refl 0; exact hx.1 i]), ?_⟩
    rw [← hx.2.1]
    exact sumFinReal_le _ _ (fun i => by split <;> [exact hx.1 i; exact le_refl _])
  have hu0_zero_iff : ∀ x : XK, u0 x.val = 0 ↔ x ∈ AL := by
    intro x
    have hnonneg : ∀ i, 0 ≤ @ite ℝ (V i) (Classical.propDecidable _) 0 (x.val i) :=
      fun i => by split <;> [exact le_refl 0; exact x.property.1 i]
    rw [sumFinReal_eq_zero_iff _ hnonneg]
    constructor
    · intro hzero
      refine ⟨x.property.1, x.property.2.1, x.property.2.2, fun i hpos => ?_⟩
      by_contra hnotV
      have hi := hzero i
      rw [if_neg hnotV] at hi
      change 0 < x.val i at hpos
      rw [hi] at hpos
      exact lt_irrefl 0 hpos
    · intro hxL i
      by_cases hVi : V i
      · rw [if_pos hVi]
      · rw [if_neg hVi]
        by_contra hne
        have hpos : 0 < x.val i := lt_of_le_of_ne (x.property.1 i) (Ne.symm hne)
        exact hVi (hxL.2.2.2 i hpos)
  have hAL_closed : @IsClosed XK tK AL := by
    have hEq : AL = { x : XK | u0 x.val = 0 } := by ext x; exact (hu0_zero_iff x).symm
    rw [hEq]
    exact isClosed_real_eq (continuous_comp' hu0_cont (continuous_subtype_val' _ _)) 0
  refine ⟨hAL_closed, (part2_strom XK tK AL hAL_closed).mpr ?_⟩
  let uVal : XK → ℝ := fun x => min 1 (2 * u0 x.val)
  have hu_mem : ∀ x, 0 ≤ uVal x ∧ uVal x ≤ 1 := fun x =>
    ⟨le_min zero_le_one (mul_nonneg (le_of_lt two_pos') (hu0_bdd x.val x.property).1), min_le_left _ _⟩
  let u : XK → UnitInterval := fun x => ⟨uVal x, hu_mem x⟩
  have hu_cont : @Continuous XK UnitInterval tK unitTop u :=
    continuous_subtype_mk'
      (continuous_real_min (continuous_const' tK realTop 1)
        (continuous_real_mul (continuous_const' tK realTop 2)
          (continuous_comp' hu0_cont (continuous_subtype_val' _ _)))) hu_mem
  let φ : ℝ → ℝ := fun s => max 0 (min 1 (3 - 4 * s))
  have hφ_mem : ∀ s, 0 ≤ φ s ∧ φ s ≤ 1 := fun s =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hφ_one : ∀ s, 2 * s ≤ 1 → φ s = 1 := by
    intro s hs
    dsimp only [φ]
    have h4s : 4 * s ≤ 2 := by
      have h4 : (4 : ℝ) = 2 * 2 := by norm_cast
      rw [h4, mul_assoc]
      have hmul := mul_le_mul_of_nonneg_left hs (le_of_lt two_pos')
      rwa [mul_one] at hmul
    have h1le : 1 ≤ 3 - 4 * s := by
      have h32 : (3 : ℝ) - 2 = 1 := by
        have h3 : (3 : ℝ) = 1 + 2 := by norm_cast
        rw [h3, add_sub_cancel_right]
      rw [← h32]
      exact sub_le_sub_left h4s 3
    rw [min_eq_left h1le, max_eq_right zero_le_one]
  have hφ_zero : ∀ s, 3 / 4 ≤ s → φ s = 0 := by
    intro s hs
    dsimp only [φ]
    have h3le : (3 : ℝ) ≤ 4 * s := by
      have hmul := mul_le_mul_of_nonneg_left hs (le_of_lt four_pos')
      rwa [mul_div_cancel₀ 3 (ne_of_gt four_pos')] at hmul
    exact max_eq_left (le_trans (min_le_right _ _) (sub_nonpos.mpr h3le))
  let proj : (Fin m → ℝ) → (Fin m → ℝ) := fun x i =>
    @ite ℝ (V i) (Classical.propDecidable _) (x i / (1 - u0 x)) 0
  have hsum_V : ∀ x : Fin m → ℝ,
      sumFinReal (fun i => @ite ℝ (V i) (Classical.propDecidable _) (x i) 0) + u0 x = sumFinReal x := by
    intro x
    rw [← sumFinReal_add]
    congr 1; funext i
    by_cases hVi : V i
    · rw [if_pos hVi, if_pos hVi, add_zero]
    · rw [if_neg hVi, if_neg hVi, zero_add]
  have hproj_mem : ∀ x ∈ Realization K, u0 x < 1 → proj x ∈ Realization L := by
    intro x hx hlt
    have hden : 0 < 1 - u0 x := sub_pos.mpr hlt
    have hnonneg : ∀ i, 0 ≤ proj x i := fun i => by
      dsimp only [proj]
      split
      · exact div_nonneg (hx.1 i) (le_of_lt hden)
      · exact le_refl 0
    have hsum1 : sumFinReal (proj x) = 1 := by
      have hEq : proj x = fun i => (1 - u0 x)⁻¹ * @ite ℝ (V i) (Classical.propDecidable _) (x i) 0 := by
        funext i; dsimp only [proj]
        by_cases hVi : V i
        · rw [if_pos hVi, if_pos hVi, div_eq_inv_mul]
        · rw [if_neg hVi, if_neg hVi, mul_zero]
      rw [hEq, sumFinReal_mul_left]
      have hVsum : sumFinReal (fun i => @ite ℝ (V i) (Classical.propDecidable _) (x i) 0) = 1 - u0 x := by
        have h := hsum_V x
        rw [hx.2.1] at h
        exact eq_sub_of_add_eq h
      rw [hVsum, inv_mul_cancel₀ (ne_of_gt hden)]
    have hsub : ∀ i, 0 < proj x i → 0 < x i := by
      intro i hpos
      dsimp only [proj] at hpos
      by_cases hVi : V i
      · rw [if_pos hVi] at hpos
        exact (div_pos_iff_of_pos_right hden).mp hpos
      · rw [if_neg hVi] at hpos; exact False.elim (lt_irrefl 0 hpos)
    have hne : ∃ i, 0 < proj x i := by
      by_contra hall
      have hzero : ∀ i, proj x i = 0 := fun i =>
        le_antisymm (not_lt.mp (fun h => hall ⟨i, h⟩)) (hnonneg i)
      have hsum0 : sumFinReal (proj x) = 0 := (sumFinReal_eq_zero_iff _ hnonneg).mpr hzero
      rw [hsum1] at hsum0
      exact one_ne_zero hsum0
    have hsubV : ∀ i, 0 < proj x i → V i := by
      intro i hpos
      by_contra hnotV
      dsimp only [proj] at hpos
      rw [if_neg hnotV] at hpos
      exact lt_irrefl 0 hpos
    exact ⟨hnonneg, hsum1, K.down_closed _ _ hx.2.2 hsub hne, hsubV⟩
  have hblend_mem : ∀ (x : Fin m → ℝ) (hx : x ∈ Realization K) (hlt : u0 x < 1) (s : ℝ),
      0 ≤ s → s ≤ 1 → (fun i => (1 - s) * x i + s * proj x i) ∈ Realization K := by
    intro x hx hlt s hs0 hs1
    have hp := hproj_mem x hx hlt
    have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs1
    have hnonneg : ∀ i, 0 ≤ (1 - s) * x i + s * proj x i :=
      fun i => add_nonneg (mul_nonneg h1s (hx.1 i)) (mul_nonneg hs0 (hp.1 i))
    have hsum1 : sumFinReal (fun i => (1 - s) * x i + s * proj x i) = 1 := by
      rw [sumFinReal_add, sumFinReal_mul_left, sumFinReal_mul_left, hx.2.1, hp.2.1, mul_one, mul_one,
        sub_add_cancel]
    have hsub : ∀ i, 0 < (1 - s) * x i + s * proj x i → 0 < x i := by
      intro i hpos
      by_contra hle
      have hxi0 : x i = 0 := le_antisymm (not_lt.mp hle) (hx.1 i)
      have hpi0 : proj x i = 0 := by
        dsimp only [proj]
        split
        · rw [hxi0, zero_div]
        · rfl
      rw [hxi0, hpi0, mul_zero, mul_zero, add_zero] at hpos
      exact lt_irrefl 0 hpos
    have hne : ∃ i, 0 < (1 - s) * x i + s * proj x i := by
      by_contra hall
      have hzero : ∀ i, (1 - s) * x i + s * proj x i = 0 := fun i =>
        le_antisymm (not_lt.mp (fun h => hall ⟨i, h⟩)) (hnonneg i)
      have hsum0 : sumFinReal (fun i => (1 - s) * x i + s * proj x i) = 0 :=
        (sumFinReal_eq_zero_iff _ hnonneg).mpr hzero
      rw [hsum1] at hsum0
      exact one_ne_zero hsum0
    exact ⟨hnonneg, hsum1, K.down_closed _ _ hx.2.2 hsub hne⟩
  let H : XK × UnitInterval → XK := fun p =>
    if h : u0 p.1.val < 1 then
      ⟨fun i => (1 - p.2.val * φ (u0 p.1.val)) * p.1.val i + (p.2.val * φ (u0 p.1.val)) * proj p.1.val i,
        hblend_mem p.1.val p.1.property h (p.2.val * φ (u0 p.1.val))
          (mul_nonneg p.2.property.1 (hφ_mem _).1)
          (le_trans (mul_le_mul p.2.property.2 (hφ_mem _).2 (hφ_mem _).1 zero_le_one) (le_of_eq (one_mul 1)))⟩
    else p.1
  have hH_cont : @Continuous (XK × UnitInterval) XK (prodTop tK unitTop) tK H := by
    have hu0p : @Continuous (XK × UnitInterval) ℝ (prodTop tK unitTop) realTop (fun p => u0 p.1.val) :=
      continuous_comp' hu0_cont
        (continuous_comp' (continuous_subtype_val' _ _) (continuous_fst' tK unitTop))
    let U₁ : Set (XK × UnitInterval) := { p | u0 p.1.val < 7 / 8 }
    let U₂ : Set (XK × UnitInterval) := { p | 3 / 4 < u0 p.1.val }
    have hU₁ : @IsOpen (XK × UnitInterval) (prodTop tK unitTop) U₁ := isOpen_real_lt hu0p (7 / 8)
    have hU₂ : @IsOpen (XK × UnitInterval) (prodTop tK unitTop) U₂ := isOpen_real_gt hu0p (3 / 4)
    have h34_lt_78 : (3 / 4 : ℝ) < 7 / 8 := by
      have h8pos : (0 : ℝ) < 8 := by
        have h8 : (8 : ℝ) = 4 + 4 := by norm_cast
        rw [h8]; exact add_pos four_pos' four_pos'
      rw [div_lt_div_iff₀ four_pos' h8pos]
      have h24 : (3 : ℝ) * 8 = 24 := by norm_cast
      have h28 : (7 : ℝ) * 4 = 28 := by norm_cast
      rw [h24, h28]; norm_cast
    have hcov : ∀ p : XK × UnitInterval, p ∈ U₁ ∨ p ∈ U₂ := by
      intro p
      by_cases hlt : u0 p.1.val < 7 / 8
      · exact Or.inl hlt
      · exact Or.inr (lt_of_lt_of_le h34_lt_78 (not_lt.mp hlt))
    apply continuous_of_open_cover hU₁ hU₂ hcov
    · have h78_lt_1 : (7 / 8 : ℝ) < 1 := by
        have h8pos : (0 : ℝ) < 8 := by
          have h8 : (8 : ℝ) = 4 + 4 := by norm_cast
          rw [h8]; exact add_pos four_pos' four_pos'
        rw [div_lt_one h8pos]; norm_cast
      have hsub_cont : @Continuous { p : XK × UnitInterval // p ∈ U₁ } (Fin m → ℝ)
          (subspaceTop (prodTop tK unitTop) U₁) (euclidTop m) (fun q => (H q.val).val) := by
        apply continuous_to_euclid
        intro i
        have hu0q : @Continuous { p : XK × UnitInterval // p ∈ U₁ } ℝ
            (subspaceTop (prodTop tK unitTop) U₁) realTop (fun q => u0 q.val.1.val) :=
          continuous_comp' (f := Subtype.val) (g := fun p : XK × UnitInterval => u0 p.1.val) hu0p (continuous_subtype_val' _ _)
        have htq : @Continuous { p : XK × UnitInterval // p ∈ U₁ } ℝ
            (subspaceTop (prodTop tK unitTop) U₁) realTop (fun q => q.val.2.val) :=
          continuous_comp' (continuous_subtype_val' realTop _)
            (continuous_comp' (continuous_snd' tK unitTop) (continuous_subtype_val' _ _))
        have hxi : @Continuous { p : XK × UnitInterval // p ∈ U₁ } ℝ
            (subspaceTop (prodTop tK unitTop) U₁) realTop (fun q => q.val.1.val i) :=
          continuous_comp' (continuous_euclid_coord i)
            (continuous_comp' (continuous_subtype_val' _ _)
              (continuous_comp' (continuous_fst' tK unitTop) (continuous_subtype_val' _ _)))
        have hφq : @Continuous { p : XK × UnitInterval // p ∈ U₁ } ℝ
            (subspaceTop (prodTop tK unitTop) U₁) realTop (fun q => φ (u0 q.val.1.val)) :=
          continuous_real_max (continuous_const' _ realTop 0)
            (continuous_real_min (continuous_const' _ realTop 1)
              (continuous_real_sub (continuous_const' _ realTop 3)
                (continuous_real_mul (continuous_const' _ realTop 4) hu0q)))
        have hlam : @Continuous { p : XK × UnitInterval // p ∈ U₁ } ℝ
            (subspaceTop (prodTop tK unitTop) U₁) realTop (fun q => q.val.2.val * φ (u0 q.val.1.val)) :=
          continuous_real_mul htq hφq
        have hpi : @Continuous { p : XK × UnitInterval // p ∈ U₁ } ℝ
            (subspaceTop (prodTop tK unitTop) U₁) realTop (fun q => proj q.val.1.val i) := by
          by_cases hVi : V i
          · have hEq : (fun q : { p : XK × UnitInterval // p ∈ U₁ } => proj q.val.1.val i) =
                fun q => q.val.1.val i / (1 - u0 q.val.1.val) := by
              funext q; dsimp only [proj]; exact if_pos hVi
            rw [hEq]
            exact continuous_real_div hxi (continuous_real_sub (continuous_const' _ realTop 1) hu0q)
              (fun q => ne_of_gt (sub_pos.mpr (lt_trans q.property h78_lt_1)))
          · have hEq : (fun q : { p : XK × UnitInterval // p ∈ U₁ } => proj q.val.1.val i) = fun _ => 0 := by
              funext q; dsimp only [proj]; exact if_neg hVi
            rw [hEq]; exact continuous_const' _ realTop 0
        have hEq : (fun q : { p : XK × UnitInterval // p ∈ U₁ } => (H q.val).val i) =
            fun q => (1 - q.val.2.val * φ (u0 q.val.1.val)) * q.val.1.val i +
              (q.val.2.val * φ (u0 q.val.1.val)) * proj q.val.1.val i := by
          funext q; dsimp only [H]; rw [dif_pos (lt_trans q.property h78_lt_1)]
        rw [hEq]
        exact continuous_real_add
          (continuous_real_mul (continuous_real_sub (continuous_const' _ realTop 1) hlam) hxi)
          (continuous_real_mul hlam hpi)
      exact continuous_subtype_mk' hsub_cont (fun q => (H q.val).property)
    · have hEq : (fun q : { p : XK × UnitInterval // p ∈ U₂ } => H q.val) = fun q => q.val.1 := by
        funext q
        dsimp only [H]
        split
        · apply Subtype.ext; funext i
          change (1 - q.val.2.val * φ (u0 q.val.1.val)) * q.val.1.val i +
            (q.val.2.val * φ (u0 q.val.1.val)) * proj q.val.1.val i = q.val.1.val i
          rw [hφ_zero _ (le_of_lt q.property), mul_zero, sub_zero, one_mul, zero_mul, add_zero]
        · rfl
      rw [hEq]
      exact continuous_comp' (continuous_fst' tK unitTop) (continuous_subtype_val' _ _)
  refine ⟨u, H, hu_cont, hH_cont, ?_, ?_, ?_, ?_⟩
  · intro x
    change uVal x = 0 ↔ x ∈ AL
    rw [← hu0_zero_iff x]
    dsimp only [uVal]
    constructor
    · intro hmin
      have h2u : 2 * u0 x.val = 0 := by
        rcases min_cases 1 (2 * u0 x.val) with ⟨heq, _⟩ | ⟨heq, _⟩
        · rw [heq] at hmin; exact False.elim (one_ne_zero hmin)
        · rwa [heq] at hmin
      exact (mul_eq_zero.mp h2u).resolve_left (ne_of_gt two_pos')
    · intro hu0z
      rw [hu0z, mul_zero]
      exact min_eq_right zero_le_one
  · intro x
    dsimp only [H]
    split
    · apply Subtype.ext; funext i
      change (1 - 0 * φ (u0 x.val)) * x.val i + (0 * φ (u0 x.val)) * proj x.val i = x.val i
      rw [zero_mul, sub_zero, one_mul, zero_mul, add_zero]
    · rfl
  · intro a ha t
    have hu0z : u0 a.val = 0 := (hu0_zero_iff a).mpr ha
    have hlt1 : u0 a.val < 1 := by rw [hu0z]; exact zero_lt_one
    dsimp only [H]
    rw [dif_pos hlt1]
    apply Subtype.ext; funext i
    have hproj_eq : proj a.val i = a.val i := by
      dsimp only [proj]
      by_cases hVi : V i
      · rw [if_pos hVi, hu0z, sub_zero, div_one]
      · rw [if_neg hVi]
        by_contra hne
        have hpos : 0 < a.val i := lt_of_le_of_ne (a.property.1 i) (Ne.symm (Ne.symm hne))
        exact hVi (ha.2.2.2 i hpos)
    change (1 - t.val * φ (u0 a.val)) * a.val i + (t.val * φ (u0 a.val)) * proj a.val i = a.val i
    rw [hproj_eq, ← add_mul, sub_add_cancel, one_mul]
  · intro x hult
    change uVal x < 1 at hult
    dsimp only [uVal] at hult
    have h2lt : 2 * u0 x.val < 1 := by
      rcases min_cases 1 (2 * u0 x.val) with ⟨heq, _⟩ | ⟨heq, _⟩
      · rw [heq] at hult; exact False.elim (lt_irrefl 1 hult)
      · rwa [heq] at hult
    have hlt1 : u0 x.val < 1 := by
      have h12 : u0 x.val < 2 * u0 x.val ∨ u0 x.val = 0 := by
        rcases eq_or_lt_of_le (hu0_bdd x.val x.property).1 with h0 | hpos
        · exact Or.inr h0.symm
        · left
          rw [two_mul]
          exact lt_add_of_pos_right _ hpos
      rcases h12 with hlt | h0
      · exact lt_trans hlt h2lt
      · rw [h0]; exact zero_lt_one
    dsimp only [H]
    rw [dif_pos hlt1]
    have hEq : (fun i => (1 - unitOne.val * φ (u0 x.val)) * x.val i +
        (unitOne.val * φ (u0 x.val)) * proj x.val i) = proj x.val := by
      funext i
      change (1 - 1 * φ (u0 x.val)) * x.val i + (1 * φ (u0 x.val)) * proj x.val i = proj x.val i
      rw [hφ_one _ (le_of_lt h2lt), mul_one, sub_self, zero_mul, zero_add, one_mul]
    change (fun i => (1 - unitOne.val * φ (u0 x.val)) * x.val i +
      (unitOne.val * φ (u0 x.val)) * proj x.val i) ∈ Realization L
    rw [hEq]
    exact hproj_mem x.val x.property hlt1

/-! #### Part 4.2: Closed Convex Subsets of `ℝ^d` (Compact Boxes + Nearest-Point Projection) -/

private theorem isOpen_euclid_ball (d : Nat) (x : Fin d → ℝ) (ε : ℝ) :
    @IsOpen (Fin d → ℝ) (euclidTop d) { y : Fin d → ℝ | ∀ j, |y j - x j| < ε } := by
  intro y hy
  have hmin_aux : ∀ k : Nat, k ≤ d →
      ∃ δ : ℝ, 0 < δ ∧ ∀ (j : Fin d), j.val < k → |y j - x j| + δ ≤ ε := by
    intro k hk
    induction k with
    | zero => exact ⟨1, zero_lt_one, fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩
    | succ k' ih =>
      rcases ih (Nat.le_of_succ_le hk) with ⟨δ₁, hδ₁, h1⟩
      let j₀ : Fin d := ⟨k', hk⟩
      let δ₂ : ℝ := ε - |y j₀ - x j₀|
      have hδ₂ : 0 < δ₂ := sub_pos.mpr (hy j₀)
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · exact le_trans (add_le_add_right (min_le_left _ _) _) (h1 j hlt)
      · have hjeq : j = j₀ := Fin.ext heq
        rw [hjeq]
        exact le_trans (add_le_add_right (min_le_right _ _) _) (le_of_eq (add_sub_cancel _ _))
  rcases hmin_aux d (Nat.le_refl d) with ⟨δ, hδ, hδle⟩
  refine ⟨δ, hδ, fun z hz j => ?_⟩
  have htri : |z j - x j| ≤ |z j - y j| + |y j - x j| := by
    have hsub : z j - x j = (z j - y j) + (y j - x j) := (sub_add_sub_cancel (z j) (y j) (x j)).symm
    rw [hsub]; exact abs_add_le _ _
  have h1 : |z j - y j| + |y j - x j| < |y j - x j| + δ := by
    rw [add_comm (|y j - x j|) δ]
    exact add_lt_add_left (hz j) _
  exact lt_of_le_of_lt htri (lt_of_lt_of_le h1 (hδle j j.isLt))

private theorem isCompact_box : ∀ (d : Nat) (a b : Fin d → ℝ),
    (∀ i, a i ≤ b i) → IsCompactSet (euclidTop d) { x : Fin d → ℝ | ∀ i, a i ≤ x i ∧ x i ≤ b i }
  | 0, _, _, _ => by
    intro ι U _ hcov
    rcases hcov Fin.elim0 (fun i => Fin.elim0 i) with ⟨i₀, hi₀⟩
    refine ⟨[i₀], fun x _ => ⟨i₀, List.mem_cons_self, ?_⟩⟩
    have hx : x = Fin.elim0 := funext fun i => Fin.elim0 i
    rw [hx]; exact hi₀
  | d + 1, a, b, hab => by
    intro ι U hU hcov
    let a' : Fin d → ℝ := fun j => a ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
    let b' : Fin d → ℝ := fun j => b ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
    have hab' : ∀ j, a' j ≤ b' j := fun j => hab _
    let BoxD : Set (Fin d → ℝ) := { y | ∀ j, a' j ≤ y j ∧ y j ≤ b' j }
    have hBoxD_comp : IsCompactSet (euclidTop d) BoxD := isCompact_box d a' b' hab'
    let consVec : ℝ → (Fin d → ℝ) → (Fin (d + 1) → ℝ) := fun r y => Fin.cases r y
    have hcons_mem : ∀ r, a ⟨0, Nat.zero_lt_succ d⟩ ≤ r → r ≤ b ⟨0, Nat.zero_lt_succ d⟩ →
        ∀ y ∈ BoxD, consVec r y ∈ { x : Fin (d + 1) → ℝ | ∀ i, a i ≤ x i ∧ x i ≤ b i } := by
      intro r hr1 hr2 y hy i
      cases i using Fin.cases with
      | zero => exact ⟨hr1, hr2⟩
      | succ j => exact hy j
    have hslice : ∀ r : { r : ℝ // a ⟨0, Nat.zero_lt_succ d⟩ ≤ r ∧ r ≤ b ⟨0, Nat.zero_lt_succ d⟩ },
        ∃ (δ : ℝ) (l : List ι), 0 < δ ∧
          ∀ (r' : ℝ) (y' : Fin d → ℝ), |r' - r.val| < δ → y' ∈ BoxD →
            ∃ i ∈ l, consVec r' y' ∈ U i := by
      intro r
      have hex_y : ∀ y : { y : Fin d → ℝ // y ∈ BoxD },
          ∃ (i : ι) (ε : ℝ), 0 < ε ∧
            ∀ z : Fin (d + 1) → ℝ, (∀ k, |z k - consVec r.val y.val k| < ε) → z ∈ U i := by
        intro y
        rcases hcov (consVec r.val y.val) (hcons_mem r.val r.property.1 r.property.2 y.val y.property)
          with ⟨i, hi⟩
        rcases hU i (consVec r.val y.val) hi with ⟨ε, hε, hball⟩
        exact ⟨i, ε, hε, hball⟩
      let pickI : { y : Fin d → ℝ // y ∈ BoxD } → ι := fun y => Classical.choose (hex_y y)
      let pickE : { y : Fin d → ℝ // y ∈ BoxD } → ℝ := fun y => Classical.choose (Classical.choose_spec (hex_y y))
      have hspec : ∀ y : { y : Fin d → ℝ // y ∈ BoxD },
          0 < pickE y ∧ ∀ z : Fin (d + 1) → ℝ, (∀ k, |z k - consVec r.val y.val k| < pickE y) → z ∈ U (pickI y) :=
        fun y => Classical.choose_spec (Classical.choose_spec (hex_y y))
      rcases hBoxD_comp { y : Fin d → ℝ // y ∈ BoxD }
        (fun y => { y' : Fin d → ℝ | ∀ j, |y' j - y.val j| < pickE y })
        (fun y => isOpen_euclid_ball d y.val (pickE y))
        (fun y' hy' => ⟨⟨y', hy'⟩, fun j => by rw [sub_self, abs_zero]; exact (hspec ⟨y', hy'⟩).1⟩)
        with ⟨ly, hly⟩
      have hmin_list : ∀ ls : List { y : Fin d → ℝ // y ∈ BoxD },
          ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ ls, δ ≤ pickE y := by
        intro ls
        induction ls with
        | nil => exact ⟨1, zero_lt_one, fun _ h => False.elim (List.not_mem_nil h)⟩
        | cons y₀ ys ih =>
          rcases ih with ⟨δ', hδ', hle⟩
          refine ⟨min (pickE y₀) δ', lt_min (hspec y₀).1 hδ', fun y hy => ?_⟩
          rcases List.mem_cons.mp hy with rfl | hmem
          · exact min_le_left _ _
          · exact le_trans (min_le_right _ _) (hle y hmem)
      rcases hmin_list ly with ⟨δ, hδ, hδle⟩
      refine ⟨δ, ly.map pickI, hδ, fun r' y' hr' hy' => ?_⟩
      rcases hly y' hy' with ⟨y, hyl, hy'ball⟩
      refine ⟨pickI y, List.mem_map_of_mem hyl, (hspec y).2 (consVec r' y') fun k => ?_⟩
      cases k using Fin.cases with
      | zero => exact lt_of_lt_of_le hr' (hδle y hyl)
      | succ j => exact hy'ball j
    let pickD : { r : ℝ // a ⟨0, Nat.zero_lt_succ d⟩ ≤ r ∧ r ≤ b ⟨0, Nat.zero_lt_succ d⟩ } → ℝ :=
      fun r => Classical.choose (hslice r)
    let pickL : { r : ℝ // a ⟨0, Nat.zero_lt_succ d⟩ ≤ r ∧ r ≤ b ⟨0, Nat.zero_lt_succ d⟩ } → List ι :=
      fun r => Classical.choose (Classical.choose_spec (hslice r))
    have hrspec : ∀ r : { r : ℝ // a ⟨0, Nat.zero_lt_succ d⟩ ≤ r ∧ r ≤ b ⟨0, Nat.zero_lt_succ d⟩ },
        0 < pickD r ∧ ∀ (r' : ℝ) (y' : Fin d → ℝ), |r' - r.val| < pickD r → y' ∈ BoxD →
          ∃ i ∈ pickL r, consVec r' y' ∈ U i :=
      fun r => Classical.choose_spec (Classical.choose_spec (hslice r))
    rcases heine_borel_Icc (a ⟨0, Nat.zero_lt_succ d⟩) (b ⟨0, Nat.zero_lt_succ d⟩) (hab ⟨0, Nat.zero_lt_succ d⟩)
      { r : ℝ // a ⟨0, Nat.zero_lt_succ d⟩ ≤ r ∧ r ≤ b ⟨0, Nat.zero_lt_succ d⟩ }
      (fun r => { r' : ℝ | |r' - r.val| < pickD r })
      (fun r => isOpen_real_lt (continuous_real_abs (continuous_real_sub (continuous_id' realTop)
        (continuous_const' realTop realTop r.val))) (pickD r))
      (fun r' hr' => ⟨⟨r', hr'⟩, by change |r' - r'| < pickD ⟨r', hr'⟩; rw [sub_self, abs_zero]; exact (hrspec ⟨r', hr'⟩).1⟩)
      with ⟨lr, hlr⟩
    refine ⟨lr.flatMap pickL, fun x hx => ?_⟩
    let r' : ℝ := x ⟨0, Nat.zero_lt_succ d⟩
    let y' : Fin d → ℝ := fun j => x ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
    have hx_eq : x = consVec r' y' := by
      funext k; cases k using Fin.cases <;> rfl
    rcases hlr r' (hx ⟨0, Nat.zero_lt_succ d⟩) with ⟨r, hrl, hr'ball⟩
    rcases (hrspec r).2 r' y' hr'ball (fun j => hx ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) with ⟨i, hil, hiU⟩
    refine ⟨i, List.mem_flatMap.mpr ⟨r, hrl, hil⟩, ?_⟩
    rw [hx_eq]; exact hiU

private theorem isCompact_inter_closed {X : Type} {tX : TopologicalSpace X} {K C : Set X}
    (hK : IsCompactSet tX K) (hC : @IsClosed X tX C) :
    IsCompactSet tX (K ∩ C) := by
  intro ι U hU hcov
  let U' : Option ι → Set X := fun o => match o with | none => Cᶜ | some i => U i
  have hU' : ∀ o, @IsOpen X tX (U' o) := fun o => match o with
    | none => hC.isOpen_compl
    | some i => hU i
  have hcov' : ∀ x ∈ K, ∃ o, x ∈ U' o := by
    intro x hxK
    by_cases hxC : x ∈ C
    · rcases hcov x ⟨hxK, hxC⟩ with ⟨i, hi⟩
      exact ⟨some i, hi⟩
    · exact ⟨none, hxC⟩
  rcases hK (Option ι) U' hU' hcov' with ⟨l, hl⟩
  refine ⟨l.filterMap id, fun x hx => ?_⟩
  rcases hl x hx.1 with ⟨o, hol, hxo⟩
  cases o with
  | none => exact False.elim (hxo hx.2)
  | some i => exact ⟨i, List.mem_filterMap.mpr ⟨some i, hol, rfl⟩, hxo⟩

private theorem exists_min_on_compact {X : Type} {tX : TopologicalSpace X} {K : Set X}
    (hK : IsCompactSet tX K) (hne : ∃ x, x ∈ K) (f : X → ℝ)
    (hf : @Continuous X ℝ tX realTop f) :
    ∃ x₀ ∈ K, ∀ x ∈ K, f x₀ ≤ f x := by
  -- Lower bound on `f` over `K` using open cover `{ x | -(n : ℝ) < f x }`
  rcases hK Nat (fun n => { x : X | -(n : ℝ) < f x })
    (fun n => isOpen_real_gt hf (-(n : ℝ)))
    (fun x _ => by
      rcases exists_nat_gt (-f x) with ⟨n, hn⟩
      exact ⟨n, neg_lt.mp hn⟩) with ⟨l, hl⟩
  have hlist_max : ∀ ls : List Nat, ∃ N : Nat, ∀ n ∈ ls, n ≤ N := by
    intro ls
    induction ls with
    | nil => exact ⟨0, fun _ h => False.elim (List.not_mem_nil h)⟩
    | cons a as ih =>
      rcases ih with ⟨N, hN⟩
      exact ⟨max a N, fun n hn => by
        rcases List.mem_cons.mp hn with rfl | hmem
        · exact Nat.le_max_left _ _
        · exact Nat.le_trans (hN n hmem) (Nat.le_max_right _ _)⟩
  rcases hlist_max l with ⟨N, hN⟩
  let S : Set ℝ := { r : ℝ | ∃ x ∈ K, -f x = r }
  rcases hne with ⟨x_init, hx_init⟩
  have hSne : S.Nonempty := ⟨-f x_init, x_init, hx_init, rfl⟩
  have hSbdd : BddAbove S := by
    refine ⟨(N : ℝ), ?_⟩
    rintro _ ⟨x, hxK, rfl⟩
    rcases hl x hxK with ⟨n, hnl, hnx⟩
    have hnN : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (hN n hnl)
    exact le_trans (le_of_lt (neg_lt.mp hnx)) hnN
  let m : ℝ := -sSup S
  have hm_le : ∀ x ∈ K, m ≤ f x := by
    intro x hxK
    have hle : -f x ≤ sSup S := le_csSup hSbdd ⟨x, hxK, rfl⟩
    exact neg_le.mp hle
  by_contra hno
  have hstrict : ∀ x ∈ K, m < f x := fun x hxK =>
    lt_of_le_of_ne (hm_le x hxK) (fun heq => hno ⟨x, hxK, fun y hy => by rw [← heq]; exact hm_le y hy⟩)
  rcases hK Nat (fun n => { x : X | m + 1 / ((n : ℝ) + 1) < f x })
    (fun n => isOpen_real_gt hf (m + 1 / ((n : ℝ) + 1)))
    (fun x hxK => by
      have hpos : 0 < f x - m := sub_pos.mpr (hstrict x hxK)
      rcases exists_nat_gt (1 / (f x - m)) with ⟨n, hn⟩
      refine ⟨n, ?_⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one
      have hdiv : 1 / ((n : ℝ) + 1) < f x - m := by
        rw [div_lt_iff₀ hn_pos]
        have h1 : 1 / (f x - m) < (n : ℝ) + 1 := lt_trans hn (lt_add_of_pos_right _ zero_lt_one)
        have h2 := (div_lt_iff₀ hpos).mp h1
        rwa [mul_comm] at h2
      have hadd := lt_sub_iff_add_lt'.mp hdiv
      exact hadd) with ⟨l', hl'⟩
  rcases hlist_max l' with ⟨M, hM⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg M) zero_lt_one
  have hsup_le : sSup S ≤ sSup S - 1 / ((M : ℝ) + 1) := by
    apply csSup_le hSne
    rintro _ ⟨x, hxK, rfl⟩
    rcases hl' x hxK with ⟨n, hnl', hnx⟩
    have hdiv_le : 1 / ((M : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one)
        (add_le_add_left (Nat.cast_le.mpr (hM n hnl')) 1)
    have hlt : m + 1 / ((M : ℝ) + 1) < f x := lt_of_le_of_lt (add_le_add_right hdiv_le m) hnx
    have hneg := neg_lt_neg hlt
    rw [neg_add, neg_neg, ← sub_eq_add_neg] at hneg
    exact le_of_lt hneg
  exact not_lt_of_ge hsup_le (sub_lt_self (sSup S) (div_pos zero_lt_one hM_pos))

private theorem part4b_convex (d : Nat) (X A : Set (Fin d → ℝ))
    (hAclosed : @IsClosed (Fin d → ℝ) (euclidTop d) A)
    (hXconv : IsConvex d X) (hAconv : IsConvex d A) (hAX : ∀ x, x ∈ A → x ∈ X) :
    IsClosedHurewiczCofibration (subspaceTop (euclidTop d) X)
      { x : { p : Fin d → ℝ // p ∈ X } | x.val ∈ A } := by
  let tX := subspaceTop (euclidTop d) X
  let AX : Set { p : Fin d → ℝ // p ∈ X } := { x | x.val ∈ A }
  have hAX_closed : @IsClosed { p : Fin d → ℝ // p ∈ X } tX AX :=
    isClosed_preimage' (continuous_subtype_val' (euclidTop d) X) hAclosed
  refine ⟨hAX_closed, (part2_strom { p : Fin d → ℝ // p ∈ X } tX AX hAX_closed).mpr ?_⟩
  by_cases hAne : ∃ a₀ : Fin d → ℝ, a₀ ∈ A
  · rcases hAne with ⟨a₀, ha₀⟩
    let distSq : (Fin d → ℝ) → (Fin d → ℝ) → ℝ :=
      fun x y => sumFinReal (fun i => (x i - y i) * (x i - y i))
    let dot : (Fin d → ℝ) → (Fin d → ℝ) → ℝ :=
      fun u v => sumFinReal (fun i => u i * v i)
    have hdistSq_nonneg : ∀ x y, 0 ≤ distSq x y :=
      fun x y => sumFinReal_nonneg _ (fun i => mul_self_nonneg (x i - y i))
    have hdistSq_zero : ∀ x y, distSq x y = 0 ↔ x = y := by
      intro x y
      rw [sumFinReal_eq_zero_iff _ (fun i => mul_self_nonneg (x i - y i))]
      constructor
      · intro h; funext i; exact sub_eq_zero.mp (mul_self_eq_zero.mp (h i))
      · intro h i; rw [h, sub_self, mul_zero]
    have hdistSq_cont : ∀ x : Fin d → ℝ,
        @Continuous (Fin d → ℝ) ℝ (euclidTop d) realTop (fun y => distSq x y) := by
      intro x
      exact continuous_sumFinReal (fun i (y : Fin d → ℝ) => (x i - y i) * (x i - y i)) fun i =>
        continuous_real_mul
          (continuous_real_sub (continuous_const' _ realTop (x i)) (continuous_euclid_coord i))
          (continuous_real_sub (continuous_const' _ realTop (x i)) (continuous_euclid_coord i))
    have hex_proj : ∀ x : Fin d → ℝ, ∃ p ∈ A, ∀ a ∈ A, distSq x p ≤ distSq x a := by
      intro x
      let R : ℝ := distSq x a₀ + 1
      have hR_ge1 : 1 ≤ R := le_add_of_nonneg_left (hdistSq_nonneg x a₀)
      have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge1
      let lo : Fin d → ℝ := fun i => x i - R
      let hi : Fin d → ℝ := fun i => x i + R
      have hlohi : ∀ i, lo i ≤ hi i := fun i =>
        le_trans (sub_le_self (x i) (le_of_lt hR_pos)) (le_add_of_nonneg_right (le_of_lt hR_pos))
      let Box : Set (Fin d → ℝ) := { y | ∀ i, lo i ≤ y i ∧ y i ≤ hi i }
      have hmem_box : ∀ y : Fin d → ℝ, distSq x y ≤ distSq x a₀ → y ∈ Box := by
        intro y hle i
        have hsq : (x i - y i) * (x i - y i) ≤ R * R := by
          have h1 : (x i - y i) * (x i - y i) ≤ distSq x y :=
            le_sumFinReal_of_nonneg _ (fun j => mul_self_nonneg (x j - y j)) i
          have h2 : distSq x a₀ ≤ R := le_add_of_nonneg_right zero_le_one
          have h3 : R ≤ R * R := by
            have := mul_le_mul_of_nonneg_left hR_ge1 (le_of_lt hR_pos)
            rwa [mul_one] at this
          exact le_trans (le_trans h1 hle) (le_trans h2 h3)
        have habs : |y i - x i| ≤ R := by
          rw [abs_sub_comm]
          by_contra hgt
          have hlt : R < |x i - y i| := not_le.mp hgt
          have hmul : R * R < |x i - y i| * |x i - y i| :=
            mul_lt_mul'' hlt hlt (le_of_lt hR_pos) (le_of_lt hR_pos)
          rw [abs_mul_abs_self] at hmul
          exact not_lt_of_ge hsq hmul
        rw [abs_le] at habs
        exact ⟨sub_le_iff_le_add.mpr (neg_le_sub_iff_le_add.mp habs.1),
          sub_le_iff_le_add'.mp habs.2⟩
      have hKcomp : IsCompactSet (euclidTop d) (Box ∩ A) :=
        isCompact_inter_closed (isCompact_box d lo hi hlohi) hAclosed
      have hKne : ∃ y, y ∈ Box ∩ A := ⟨a₀, hmem_box a₀ (le_refl _), ha₀⟩
      rcases exists_min_on_compact hKcomp hKne (fun y => distSq x y) (hdistSq_cont x)
        with ⟨p, hpKA, hpmin⟩
      refine ⟨p, hpKA.2, fun a haA => ?_⟩
      by_cases hle : distSq x a ≤ distSq x a₀
      · exact hpmin a ⟨hmem_box a hle, haA⟩
      · exact le_trans (hpmin a₀ ⟨hmem_box a₀ (le_refl _), ha₀⟩) (le_of_lt (not_le.mp hle))
    let proj : (Fin d → ℝ) → (Fin d → ℝ) := fun x => Classical.choose (hex_proj x)
    have hproj_mem : ∀ x, proj x ∈ A := fun x => (Classical.choose_spec (hex_proj x)).1
    have hproj_min : ∀ x a, a ∈ A → distSq x (proj x) ≤ distSq x a :=
      fun x => (Classical.choose_spec (hex_proj x)).2
    have hproj_fix : ∀ a, a ∈ A → proj a = a := by
      intro a ha
      have hle := hproj_min a a ha
      have h0 : distSq a a = 0 := (hdistSq_zero a a).mpr rfl
      rw [h0] at hle
      exact ((hdistSq_zero a (proj a)).mp (le_antisymm hle (hdistSq_nonneg a (proj a)))).symm
    -- Variational inequality: `dot (x - proj x) (a - proj x) ≤ 0` for all `a ∈ A`
    have hvar : ∀ (x a : Fin d → ℝ), a ∈ A →
        dot (fun i => x i - proj x i) (fun i => a i - proj x i) ≤ 0 := by
      intro x a ha
      let p := proj x
      have hpA : p ∈ A := hproj_mem x
      have hexpand : ∀ t : ℝ,
          distSq x (fun i => (1 - t) * p i + t * a i) =
            distSq x p - 2 * t * dot (fun i => x i - p i) (fun i => a i - p i) +
            t * t * distSq a p := by
        intro t
        have hcoord : ∀ i : Fin d,
            (x i - ((1 - t) * p i + t * a i)) * (x i - ((1 - t) * p i + t * a i)) =
              ((x i - p i) * (x i - p i) + (-(2 * t)) * ((x i - p i) * (a i - p i))) +
              (t * t) * ((a i - p i) * (a i - p i)) := by
          intro i
          let u := x i - p i
          let v := a i - p i
          have hdiff : x i - ((1 - t) * p i + t * a i) = u - t * v := by
            dsimp only [u, v]
            have h1 : (1 - t) * p i + t * a i = p i + t * (a i - p i) := by
              rw [sub_mul, one_mul, mul_sub, sub_eq_add_neg (p i), sub_eq_add_neg (t * a i),
                add_assoc, add_comm (-(t * p i)) (t * a i), ← add_assoc]
            rw [h1, sub_add_eq_sub_sub]
          rw [hdiff]
          have hsq_id : ∀ (u' v' : ℝ), (u' - t * v') * (u' - t * v') =
              (u' * u' + -(2 * t) * (u' * v')) + (t * t) * (v' * v') := by
            intro u' v'
            rw [sub_mul, mul_sub, mul_sub]
            have h1 : u' * (t * v') = t * (u' * v') := by rw [← mul_assoc, mul_comm u' t, mul_assoc]
            have h2 : t * v' * u' = t * (u' * v') := by rw [mul_assoc, mul_comm v' u']
            have h3 : t * v' * (t * v') = t * t * (v' * v') := by
              rw [mul_assoc, ← mul_assoc v' t v', mul_comm v' t, mul_assoc t v' v', ← mul_assoc]
            rw [h1, h2, h3, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg,
              ← add_assoc, add_assoc (u' * u') (-(t * (u' * v'))) (-(t * (u' * v'))),
              ← neg_add, ← two_mul, ← mul_assoc 2 t (u' * v'), ← neg_mul]
          exact hsq_id u v
        dsimp only [distSq, dot]
        have hEq : (fun i => (x i - ((1 - t) * p i + t * a i)) * (x i - ((1 - t) * p i + t * a i))) =
            fun i => ((x i - p i) * (x i - p i) + (-(2 * t)) * ((x i - p i) * (a i - p i))) +
              (t * t) * ((a i - p i) * (a i - p i)) := funext hcoord
        rw [hEq, sumFinReal_add, sumFinReal_add, sumFinReal_mul_left, sumFinReal_mul_left,
          neg_mul, ← sub_eq_add_neg]
      by_contra hpos
      have hDpos : 0 < dot (fun i => x i - p i) (fun i => a i - p i) := not_le.mp hpos
      let denom : ℝ := distSq a p + 1
      have hdenom_pos : 0 < denom := add_pos_of_nonneg_of_pos (hdistSq_nonneg a p) zero_lt_one
      let tVal : ℝ := min 1 (dot (fun i => x i - p i) (fun i => a i - p i) / denom)
      have ht_pos : 0 < tVal := lt_min zero_lt_one (div_pos hDpos hdenom_pos)
      have ht_mem : 0 ≤ tVal ∧ tVal ≤ 1 := ⟨le_of_lt ht_pos, min_le_left _ _⟩
      have hqA : (fun i => (1 - tVal) * p i + tVal * a i) ∈ A := hAconv p hpA a ha ⟨tVal, ht_mem⟩
      have hmin := hproj_min x _ hqA
      rw [hexpand tVal] at hmin
      have hstep : 2 * tVal * dot (fun i => x i - p i) (fun i => a i - p i) ≤ tVal * tVal * distSq a p := by
        have h1 := sub_nonneg.mpr hmin
        have hsub3 : ∀ (r s w : ℝ), (r - s) + w - r = w - s := by
          intro r s w
          rw [sub_eq_add_neg r s, add_comm (r + -s) w, add_comm r (-s), ← add_assoc,
            add_sub_cancel_right, ← sub_eq_add_neg]
        have h2 := hsub3 (distSq x p) (2 * tVal * dot (fun i => x i - p i) (fun i => a i - p i))
          (tVal * tVal * distSq a p)
        rw [h2] at h1
        exact sub_nonneg.mp h1
      have hstep2 : 2 * dot (fun i => x i - p i) (fun i => a i - p i) ≤ tVal * distSq a p := by
        have h1 : tVal * (2 * dot (fun i => x i - p i) (fun i => a i - p i)) ≤ tVal * (tVal * distSq a p) := by
          rw [← mul_assoc, mul_comm tVal 2, ← mul_assoc]; exact hstep
        exact le_of_mul_le_mul_left h1 ht_pos
      have hstep3 : tVal * distSq a p ≤ dot (fun i => x i - p i) (fun i => a i - p i) := by
        have hle1 : tVal ≤ dot (fun i => x i - p i) (fun i => a i - p i) / denom := min_le_right _ _
        have hle2 : distSq a p ≤ denom := le_add_of_nonneg_right zero_le_one
        have hmul := mul_le_mul hle1 hle2 (hdistSq_nonneg a p) (le_of_lt (div_pos hDpos hdenom_pos))
        rwa [div_mul_cancel₀ _ (ne_of_gt hdenom_pos)] at hmul
      have h2le1 : 2 * dot (fun i => x i - p i) (fun i => a i - p i) ≤
          dot (fun i => x i - p i) (fun i => a i - p i) := le_trans hstep2 hstep3
      rw [two_mul] at h2le1
      have hlt := lt_add_of_pos_right (dot (fun i => x i - p i) (fun i => a i - p i)) hDpos
      exact not_lt_of_ge h2le1 hlt
    -- 1-Lipschitz: `distSq (proj x) (proj y) ≤ distSq x y`
    have hlip : ∀ x y : Fin d → ℝ, distSq (proj x) (proj y) ≤ distSq x y := by
      intro x y
      let p := proj x
      let q := proj y
      have h1 : dot (fun i => x i - p i) (fun i => q i - p i) ≤ 0 := hvar x q (hproj_mem y)
      have h2 : dot (fun i => y i - q i) (fun i => p i - q i) ≤ 0 := hvar y p (hproj_mem x)
      have hsum_le : dot (fun i => x i - p i) (fun i => q i - p i) +
          dot (fun i => y i - q i) (fun i => p i - q i) ≤ 0 := by
        have := add_le_add h1 h2; rwa [add_zero] at this
      have hid1 : dot (fun i => x i - p i) (fun i => q i - p i) +
          dot (fun i => y i - q i) (fun i => p i - q i) =
          distSq p q - dot (fun i => x i - y i) (fun i => p i - q i) := by
        dsimp only [dot, distSq]
        rw [← sumFinReal_add]
        have hEq : (fun i => (x i - p i) * (q i - p i) + (y i - q i) * (p i - q i)) =
            fun i => (p i - q i) * (p i - q i) + (-1) * ((x i - y i) * (p i - q i)) := by
          funext i
          have hqp : q i - p i = -(p i - q i) := (neg_sub (p i) (q i)).symm
          rw [hqp, mul_neg, ← neg_mul, ← add_mul, neg_one_mul, ← sub_eq_add_neg, ← sub_mul]
          congr 1
          have hlin : ∀ (a b c d : ℝ), -(a - b) + (c - d) = (b - d) - (a - c) := by
            intro a b c d
            rw [neg_sub, sub_eq_add_neg b a, sub_eq_add_neg c d, sub_eq_add_neg b d,
              sub_eq_add_neg a c, sub_eq_add_neg (b + -d), neg_add, neg_neg,
              add_add_add_comm b (-a) c (-d), add_comm (-a) (-d),
              ← add_add_add_comm b (-d) c (-a), add_comm c (-a)]
          exact hlin (x i) (p i) (y i) (q i)
        rw [hEq, sumFinReal_add, sumFinReal_mul_left, neg_one_mul, ← sub_eq_add_neg]
      rw [hid1] at hsum_le
      have hdpq : distSq p q ≤ dot (fun i => x i - y i) (fun i => p i - q i) := sub_nonpos.mp hsum_le
      have hnonneg_diff : 0 ≤ distSq x y - 2 * dot (fun i => x i - y i) (fun i => p i - q i) + distSq p q := by
        have h0 : 0 ≤ sumFinReal (fun i => ((x i - y i) - (p i - q i)) * ((x i - y i) - (p i - q i))) :=
          sumFinReal_nonneg _ (fun i => mul_self_nonneg _)
        have hEq : (fun i => ((x i - y i) - (p i - q i)) * ((x i - y i) - (p i - q i))) =
            fun i => ((x i - y i) * (x i - y i) + (-2) * ((x i - y i) * (p i - q i))) +
              (p i - q i) * (p i - q i) := by
          funext i
          have hsq2 : ∀ (a b : ℝ), (a - b) * (a - b) = (a * a + (-2) * (a * b)) + b * b := by
            intro a b
            rw [sub_mul, mul_sub, mul_sub, mul_comm b a, sub_eq_add_neg, sub_eq_add_neg,
              sub_eq_add_neg, neg_add, neg_neg, ← add_assoc,
              add_assoc (a * a) (-(a * b)) (-(a * b)), ← neg_add, ← two_mul, neg_mul]
          exact hsq2 (x i - y i) (p i - q i)
        rw [hEq, sumFinReal_add, sumFinReal_add, sumFinReal_mul_left, neg_mul, ← sub_eq_add_neg] at h0
        exact h0
      have h2dot : 2 * dot (fun i => x i - y i) (fun i => p i - q i) ≤ distSq x y + distSq p q := by
        have h1 : distSq x y - 2 * dot (fun i => x i - y i) (fun i => p i - q i) + distSq p q =
            (distSq x y + distSq p q) - 2 * dot (fun i => x i - y i) (fun i => p i - q i) := by
          rw [sub_eq_add_neg, add_assoc, add_comm (-(2 * _)), ← add_assoc, ← sub_eq_add_neg]
        rw [h1] at hnonneg_diff
        exact sub_nonneg.mp hnonneg_diff
      have h2pq : distSq p q + distSq p q ≤ distSq x y + distSq p q := by
        rw [← two_mul]
        exact le_trans (mul_le_mul_of_nonneg_left hdpq (le_of_lt two_pos')) h2dot
      exact le_of_add_le_add_right h2pq
    -- Continuity of `proj : (Fin d → ℝ) → (Fin d → ℝ)`
    have hproj_cont : @Continuous (Fin d → ℝ) (Fin d → ℝ) (euclidTop d) (euclidTop d) proj := by
      apply continuous_to_euclid
      intro i
      rw [continuous_to_real_iff]
      intro x ε hε
      let δ : ℝ := ε / ((d : ℝ) + 1)
      have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg d) zero_lt_one
      have hδ_pos : 0 < δ := div_pos hε hd1_pos
      refine ⟨{ y : Fin d → ℝ | ∀ j, |y j - x j| < δ }, isOpen_euclid_ball d x δ,
        fun j => by rw [sub_self, abs_zero]; exact hδ_pos, fun y hy => ?_⟩
      have hsum_const : ∀ (m : Nat) (c : ℝ), sumFinReal (fun _ : Fin m => c) = (m : ℝ) * c := by
        intro m c
        induction m with
        | zero => simp [sumFinReal]
        | succ m' ih =>
          simp only [sumFinReal, ih, Nat.cast_succ, add_mul, one_mul, add_comm]
      have hdist_le : distSq x y ≤ (d : ℝ) * (δ * δ) := by
        rw [← hsum_const d (δ * δ)]
        apply sumFinReal_le
        intro j
        have hlt : |x j - y j| < δ := by rw [abs_sub_comm]; exact hy j
        have hmul : |x j - y j| * |x j - y j| < δ * δ :=
          mul_lt_mul'' hlt hlt (abs_nonneg _) (abs_nonneg _)
        rw [abs_mul_abs_self] at hmul
        exact le_of_lt hmul
      have hdist_lt : distSq x y < ε * ε := by
        have hd_lt : (d : ℝ) < ((d : ℝ) + 1) * ((d : ℝ) + 1) := by
          have h1 : (d : ℝ) < (d : ℝ) + 1 := lt_add_of_pos_right _ zero_lt_one
          have h2 : (1 : ℝ) ≤ (d : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg d)
          have h3 : (d : ℝ) + 1 ≤ ((d : ℝ) + 1) * ((d : ℝ) + 1) := by
            have := mul_le_mul_of_nonneg_left h2 (le_of_lt hd1_pos)
            rwa [mul_one] at this
          exact lt_of_lt_of_le h1 h3
        have hmul := mul_lt_mul_of_pos_right hd_lt (mul_pos hδ_pos hδ_pos)
        have hEq : ((d : ℝ) + 1) * ((d : ℝ) + 1) * (δ * δ) = ε * ε := by
          dsimp only [δ]
          rw [mul_assoc, ← mul_assoc ((d : ℝ) + 1) (ε / ((d : ℝ) + 1)),
            mul_div_cancel₀ ε (ne_of_gt hd1_pos), mul_comm ε, ← mul_assoc,
            mul_div_cancel₀ ε (ne_of_gt hd1_pos)]
        rw [hEq] at hmul
        exact lt_of_le_of_lt hdist_le hmul
      have hcoord_sq : (proj x i - proj y i) * (proj x i - proj y i) < ε * ε :=
        lt_of_le_of_lt
          (le_trans (le_sumFinReal_of_nonneg (fun j => (proj x j - proj y j) * (proj x j - proj y j))
            (fun j => mul_self_nonneg _) i) (hlip x y))
          hdist_lt
      rw [abs_sub_comm]
      by_contra hge
      have hle : ε ≤ |proj x i - proj y i| := not_lt.mp hge
      have hmul := mul_le_mul hle hle (le_of_lt hε) (abs_nonneg _)
      rw [abs_mul_abs_self] at hmul
      exact not_lt_of_ge hmul hcoord_sq
    -- Build the NDR-pair `(u, H)` on `(X, A)`
    let uVal : { p : Fin d → ℝ // p ∈ X } → ℝ := fun x => min 1 (distSq x.val (proj x.val))
    have hu_mem : ∀ x, 0 ≤ uVal x ∧ uVal x ≤ 1 := fun x =>
      ⟨le_min zero_le_one (hdistSq_nonneg x.val (proj x.val)), min_le_left _ _⟩
    let u : { p : Fin d → ℝ // p ∈ X } → UnitInterval := fun x => ⟨uVal x, hu_mem x⟩
    have hu_cont : @Continuous { p : Fin d → ℝ // p ∈ X } UnitInterval tX unitTop u := by
      refine continuous_subtype_mk' (continuous_real_min (continuous_const' tX realTop 1) ?_) hu_mem
      exact continuous_sumFinReal (fun i (x : { p : Fin d → ℝ // p ∈ X }) =>
        (x.val i - proj x.val i) * (x.val i - proj x.val i)) fun i =>
        continuous_real_mul
          (continuous_real_sub
            (continuous_comp' (continuous_euclid_coord i) (continuous_subtype_val' (euclidTop d) X))
            (continuous_comp' (continuous_euclid_coord i)
              (continuous_comp' hproj_cont (continuous_subtype_val' (euclidTop d) X))))
          (continuous_real_sub
            (continuous_comp' (continuous_euclid_coord i) (continuous_subtype_val' (euclidTop d) X))
            (continuous_comp' (continuous_euclid_coord i)
              (continuous_comp' hproj_cont (continuous_subtype_val' (euclidTop d) X))))
    let H : { p : Fin d → ℝ // p ∈ X } × UnitInterval → { p : Fin d → ℝ // p ∈ X } :=
      fun p => ⟨fun i => (1 - p.2.val) * p.1.val i + p.2.val * proj p.1.val i,
        hXconv p.1.val p.1.property (proj p.1.val) (hAX _ (hproj_mem p.1.val)) p.2⟩
    have hH_cont : @Continuous ({ p : Fin d → ℝ // p ∈ X } × UnitInterval) { p : Fin d → ℝ // p ∈ X }
        (prodTop tX unitTop) tX H := by
      refine continuous_subtype_mk' (continuous_to_euclid fun i => ?_) (fun p => (H p).property)
      have ht : @Continuous ({ p : Fin d → ℝ // p ∈ X } × UnitInterval) ℝ (prodTop tX unitTop) realTop
          (fun p => p.2.val) :=
        continuous_comp' (continuous_subtype_val' realTop _) (continuous_snd' tX unitTop)
      have hx : @Continuous ({ p : Fin d → ℝ // p ∈ X } × UnitInterval) ℝ (prodTop tX unitTop) realTop
          (fun p => p.1.val i) :=
        continuous_comp' (continuous_euclid_coord i)
          (continuous_comp' (continuous_subtype_val' (euclidTop d) X) (continuous_fst' tX unitTop))
      have hp : @Continuous ({ p : Fin d → ℝ // p ∈ X } × UnitInterval) ℝ (prodTop tX unitTop) realTop
          (fun p => proj p.1.val i) :=
        continuous_comp' (continuous_euclid_coord i)
          (continuous_comp' hproj_cont
            (continuous_comp' (continuous_subtype_val' (euclidTop d) X) (continuous_fst' tX unitTop)))
      exact continuous_real_add
        (continuous_real_mul (continuous_real_sub (continuous_const' _ realTop 1) ht) hx)
        (continuous_real_mul ht hp)
    refine ⟨u, H, hu_cont, hH_cont, ?_, ?_, ?_, ?_⟩
    · intro x
      change min 1 (distSq x.val (proj x.val)) = 0 ↔ x.val ∈ A
      constructor
      · intro hmin
        have hd0 : distSq x.val (proj x.val) = 0 := by
          rcases min_cases 1 (distSq x.val (proj x.val)) with ⟨heq, _⟩ | ⟨heq, _⟩
          · rw [heq] at hmin; exact False.elim (one_ne_zero hmin)
          · rwa [heq] at hmin
        have hxeq : x.val = proj x.val := (hdistSq_zero x.val (proj x.val)).mp hd0
        rw [hxeq]; exact hproj_mem x.val
      · intro hxA
        have h0 : distSq x.val (proj x.val) = 0 := (hdistSq_zero x.val (proj x.val)).mpr (hproj_fix x.val hxA).symm
        rw [h0]
        exact min_eq_right zero_le_one
    · intro x
      apply Subtype.ext; funext i
      change (1 - 0) * x.val i + 0 * proj x.val i = x.val i
      rw [sub_zero, one_mul, zero_mul, add_zero]
    · intro a ha t
      apply Subtype.ext; funext i
      change (1 - t.val) * a.val i + t.val * proj a.val i = a.val i
      rw [hproj_fix a.val ha, ← add_mul, sub_add_cancel, one_mul]
    · intro x _
      change (fun i => (1 - 1) * x.val i + 1 * proj x.val i) ∈ A
      have hEq : (fun i => (1 - 1) * x.val i + 1 * proj x.val i) = proj x.val := by
        funext i; rw [sub_self, zero_mul, zero_add, one_mul]
      rw [hEq]
      exact hproj_mem x.val
  · -- Empty `A`: trivial NDR-pair with `u = 1` and `H (x, t) = x`
    refine ⟨fun _ => unitOne, Prod.fst, continuous_const' tX unitTop unitOne,
      continuous_fst' tX unitTop, ?_, fun _ => rfl, fun _ _ _ => rfl,
      fun _ hlt => False.elim (lt_irrefl 1 hlt)⟩
    intro x
    exact ⟨fun h => False.elim (one_ne_zero h), fun hxA => False.elim (hAne ⟨x.val, hxA⟩)⟩

/-! ### 7. Final Assembly (`OMA.solution`) -/

theorem OMA.solution : type_of% @OMA.S_mo_434070.main :=
  ⟨part1_hep_iff_cylRetraction,
   part2_strom,
   ⟨part3a_comp, part3b_prod⟩,
   ⟨part4a_collar, part4b_convex, part4c_simplicial⟩,
   part5_counterexample⟩
