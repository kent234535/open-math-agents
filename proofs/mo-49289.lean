import OMAStatements.S_mo_49289
import Mathlib

/-!
# Proof of mo-49289: compactness cannot be dropped for mapping into Hurewicz cofibrations

We take `A = Unit`, `X = I` (the unit interval) with `i` the inclusion of the point `0`, and
`Y` an uncountable discrete space (the reals with the discrete topology).

* `i` has the homotopy extension property: an explicit shear homotopy works.
* All spaces involved are compactly generated Hausdorff: `Unit`, `I`, `C(Y, Unit)` and
  `C(Y, I)` are compact Hausdorff (the last one because, `Y` being discrete, it is a continuous
  image of the Tychonoff cube `Y → I`), and `Y` is discrete.
* If `postcomp i : C(Y, Unit) → C(Y, I)` had the homotopy extension property, applying it to the
  mapping cylinder subspace `C(Y, I) × {0} ∪ {c0} × I` of `C(Y, I) × I` yields countably many
  open sets whose intersection is exactly the constant map `c0`. But every open neighbourhood of
  `c0` contains all maps vanishing on some finite set, so a map that is `1` at a point outside a
  countable set and `0` elsewhere lies in all of them, a contradiction.
-/

namespace OMA.P_mo_49289

open OMA.S_mo_49289 Set Filter
open scoped unitInterval Topology

/-- The reals with the discrete topology: an uncountable discrete space. -/
def DY : Type := ℝ

instance : TopologicalSpace DY := ⊥

instance : DiscreteTopology DY := ⟨rfl⟩

lemma DY_exists_not_mem (S : Set DY) (hS : S.Countable) : ∃ y, y ∉ S := by
  by_contra h
  push Not at h
  have hS' : S = Set.univ := Set.eq_univ_of_forall h
  rw [hS'] at hS
  exact Cardinal.not_countable_real hS

lemma cg_of_compact (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    CompactlyGenerated X := by
  intro s hs
  have := hs X (ContinuousMap.id X)
  simpa using this

lemma cg_DY : CompactlyGenerated DY := fun s _ => isClosed_discrete s

lemma cg_CU : CompactlyGenerated C(DY, Unit) := by
  intro s _
  have hsub : ∀ a b : C(DY, Unit), a = b := fun a b => ContinuousMap.ext fun _ => Subsingleton.elim _ _
  rcases s.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · rw [h]; exact isClosed_empty
  · have : s = Set.univ := Set.eq_univ_of_forall fun y => hsub x y ▸ hx
    rw [this]; exact isClosed_univ

/-- Every function out of a discrete space is continuous. -/
def phi (f : DY → I) : C(DY, I) := ⟨f, continuous_of_discreteTopology⟩

lemma phi_continuous : Continuous phi := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_prod_of_discrete_right.mpr fun y => continuous_apply y

instance : CompactSpace C(DY, I) := by
  have hsurj : Function.Surjective phi := fun g => ⟨g, ContinuousMap.ext fun _ => rfl⟩
  refine ⟨?_⟩
  have := isCompact_univ.image phi_continuous
  rwa [Set.image_univ_of_surjective hsurj] at this

lemma cg_CI : CompactlyGenerated C(DY, I) := cg_of_compact C(DY, I)

/-- The inclusion of the point `0` into the unit interval. -/
def incl : C(Unit, I) := ContinuousMap.const Unit 0

lemma projIcc_zero : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = (0 : I) := by
  ext; simp [Set.projIcc]

lemma hurewicz_incl : Hurewicz incl := by
  intro Z _ f h hfh
  let pr : ℝ → I := Set.projIcc 0 1 zero_le_one
  have hpr : Continuous pr := continuous_projIcc
  have hf0 : h ((), 0) = f 0 := hfh ()
  refine ⟨⟨fun p => if (p.2 : ℝ) ≤ (p.1 : ℝ) then f (pr ((p.1 : ℝ) - p.2))
      else h ((), pr ((p.2 : ℝ) - p.1)), ?_⟩, ?_, ?_⟩
  · have c1 : Continuous (fun p : I × I => (p.1 : ℝ) - p.2) :=
      (continuous_subtype_val.comp continuous_fst).sub (continuous_subtype_val.comp continuous_snd)
    have c2 : Continuous (fun p : I × I => (p.2 : ℝ) - p.1) :=
      (continuous_subtype_val.comp continuous_snd).sub (continuous_subtype_val.comp continuous_fst)
    apply Continuous.if_le
    · exact f.continuous.comp (hpr.comp c1)
    · exact h.continuous.comp (continuous_const.prodMk (hpr.comp c2))
    · fun_prop
    · fun_prop
    · intro p hp
      have e1 : (p.1 : ℝ) - p.2 = 0 := by linarith
      have e2 : (p.2 : ℝ) - p.1 = 0 := by linarith
      simp only [e1, e2, pr, projIcc_zero, hf0]
  · intro x
    have hx : ((0 : I) : ℝ) ≤ (x : ℝ) := x.2.1
    simp only [ContinuousMap.coe_mk, hx, if_true]
    congr 1
    simp [pr, Set.projIcc_val]
  · intro a t
    simp only [ContinuousMap.coe_mk]
    have hi : ((incl a : I) : ℝ) = 0 := rfl
    by_cases ht : (t : ℝ) ≤ 0
    · have ht0 : t = 0 := Subtype.ext (le_antisymm ht t.2.1)
      subst ht0
      cases a
      have e0 : ((0 : I) : ℝ) = 0 := rfl
      have : pr 0 = 0 := projIcc_zero
      simp only [e0, hi, sub_self, le_refl, ↓reduceIte, this, hf0]
    · rw [hi, if_neg ht, sub_zero]
      congr 1
      refine Prod.ext (Subsingleton.elim _ _) ?_
      simp [pr, Set.projIcc_val]

lemma exists_finset_of_open (O : Set C(DY, I)) (hO : IsOpen O)
    (h0 : ContinuousMap.const DY (0 : I) ∈ O) :
    ∃ F : Finset DY, ∀ g : C(DY, I), (∀ y ∈ F, g y = 0) → g ∈ O := by
  have hpre : IsOpen (phi ⁻¹' O) := hO.preimage phi_continuous
  have hmem : (0 : DY → I) ∈ phi ⁻¹' O := h0
  obtain ⟨F, u, hu, hsub⟩ := isOpen_pi_iff.mp hpre 0 hmem
  refine ⟨F, fun g hg => ?_⟩
  have hgm : (⇑g : DY → I) ∈ phi ⁻¹' O := hsub fun y hy => by
    rw [hg y hy]
    exact (hu y hy).2
  exact hgm

theorem main_proof : type_of% @OMA.S_mo_49289.main := by
  classical
  intro hall
  have hj := hall Unit I DY incl (cg_of_compact Unit) (cg_of_compact I) cg_DY cg_CU cg_CI
    hurewicz_incl
  let c0 : C(DY, I) := ContinuousMap.const DY 0
  let a0 : C(DY, Unit) := ContinuousMap.const DY ()
  have hpost : ∀ a : C(DY, Unit), postcomp incl a = c0 := fun a => ContinuousMap.ext fun _ => rfl
  let M := {p : C(DY, I) × I // p.2 = 0 ∨ p.1 = c0}
  let f : C(C(DY, I), M) :=
    ⟨fun g => ⟨(g, 0), Or.inl rfl⟩, (continuous_id.prodMk continuous_const).subtype_mk _⟩
  let h : C(C(DY, Unit) × I, M) :=
    ⟨fun p => ⟨(c0, p.2), Or.inr rfl⟩, (continuous_const.prodMk continuous_snd).subtype_mk _⟩
  have hcond : ∀ a, h (a, 0) = f (postcomp incl a) := by
    intro a
    apply Subtype.ext
    simp only [h, f, ContinuousMap.coe_mk, hpost a]
  obtain ⟨H, hH0, hHA⟩ := hj M f h hcond
  let tn : ℕ → I := fun n => ⟨1 / ((n : ℝ) + 1), by
    constructor
    · positivity
    · rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]⟩
  let O : ℕ → Set C(DY, I) := fun n => {g | (0 : ℝ) < (((H (g, tn n)).1.2 : I) : ℝ)}
  have hO_open : ∀ n, IsOpen (O n) := by
    intro n
    have hc : Continuous (fun g : C(DY, I) => (((H (g, tn n)).1.2 : I) : ℝ)) :=
      continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp
        (H.continuous.comp (continuous_id.prodMk continuous_const))))
    exact isOpen_lt continuous_const hc
  have hc0 : ∀ n, c0 ∈ O n := by
    intro n
    have e := hHA a0 (tn n)
    rw [hpost a0] at e
    show (0 : ℝ) < (((H (c0, tn n)).1.2 : I) : ℝ)
    rw [e]
    show (0 : ℝ) < 1 / ((n : ℝ) + 1)
    positivity
  have key : ∀ g : C(DY, I), (∀ n, g ∈ O n) → g = c0 := by
    intro g hg
    have hfst : ∀ n, (H (g, tn n)).1.1 = c0 := by
      intro n
      rcases (H (g, tn n)).2 with h0 | h1
      · exfalso
        have := hg n
        simp only [O, Set.mem_ofPred_eq] at this
        rw [h0] at this
        simp at this
      · exact h1
    have htn : Tendsto tn atTop (𝓝 0) := by
      rw [tendsto_subtype_rng]
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim : Tendsto (fun n => (H (g, tn n)).1.1) atTop (𝓝 (H (g, 0)).1.1) :=
      ((continuous_fst.comp continuous_subtype_val).tendsto _).comp
        ((H.continuous.tendsto _).comp (tendsto_const_nhds.prodMk_nhds htn))
    rw [hH0 g] at hlim
    have hconst : (fun n => (H (g, tn n)).1.1) = fun _ => c0 := funext hfst
    rw [hconst] at hlim
    exact (tendsto_nhds_unique tendsto_const_nhds hlim).symm
  choose F hF using fun n => exists_finset_of_open (O n) (hO_open n) (hc0 n)
  let S : Set DY := ⋃ n, ((F n : Finset DY) : Set DY)
  have hS : S.Countable := Set.countable_iUnion fun n => (F n).countable_toSet
  obtain ⟨y, hy⟩ := DY_exists_not_mem S hS
  let g : C(DY, I) := ⟨fun z => if z = y then 1 else 0, continuous_of_discreteTopology⟩
  have hgO : ∀ n, g ∈ O n := fun n => hF n g fun z hz => by
    have hzy : z ≠ y := fun hzy => hy (Set.mem_iUnion.mpr ⟨n, hzy ▸ hz⟩)
    simp [g, hzy]
  have hg := key g hgO
  have h1 : g y = c0 y := by rw [hg]
  have h2 := congrArg Subtype.val h1
  simp [g, c0] at h2

end OMA.P_mo_49289

theorem OMA.solution : type_of% @OMA.S_mo_49289.main := OMA.P_mo_49289.main_proof
