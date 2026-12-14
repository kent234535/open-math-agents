import OMAStatements.S_mo_313253

/-!
# Proof of MathOverflow 313253

We prove all eleven structural results for maps having the right lifting property against
cofibrations of compact Hausdorff spaces:
1. Acyclic Serre fibration property (`∂I^n ↪ I^n` via explicit radial retraction).
2. Compact Hurewicz fibration property (`K ↪ K × I` via piecewise-linear retraction).
3. Surjectivity, fiberwise homotopy uniqueness on compact domains (`K × Bool ↪ K × I`),
   and existence of global sections over compact Hausdorff bases.
4. Strict separation from Hurewicz fibrations via the kelleyfication `k(Z) → Z` of the
   uncountable cocountable cone `Z`.
5. Path-connectedness of fibrant spaces (`R → Unit`) and non-fibrancy of `Bool`.
6. Closure under composition, pullbacks, and retracts.
-/

namespace OMA.P_mo_313253

section BasicHelpers

private lemma continuous_of_isClosed_union {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {C₁ C₂ : Set X} {g : X → Y} (hC₁ : IsClosed C₁) (hC₂ : IsClosed C₂)
    (hcov : C₁ ∪ C₂ = Set.univ) (hg₁ : ContinuousOn g C₁) (hg₂ : ContinuousOn g C₂) :
    Continuous g := by
  rw [continuous_iff_isClosed]
  intro F hF
  have h1 : IsClosed (g ⁻¹' F ∩ C₁) := by
    have hpre : IsClosed ((C₁.domRestrict g) ⁻¹' F) :=
      hF.preimage (continuousOn_iff_continuous_domRestrict.mp hg₁)
    have himg : Subtype.val '' ((C₁.domRestrict g) ⁻¹' F) = g ⁻¹' F ∩ C₁ := by
      ext x
      simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff,
        Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨hx, hgx⟩ => ⟨hgx, hx⟩, fun ⟨hgx, hx⟩ => ⟨hx, hgx⟩⟩
    rw [← himg]
    exact hC₁.isClosedEmbedding_subtypeVal.isClosedMap _ hpre
  have h2 : IsClosed (g ⁻¹' F ∩ C₂) := by
    have hpre : IsClosed ((C₂.domRestrict g) ⁻¹' F) :=
      hF.preimage (continuousOn_iff_continuous_domRestrict.mp hg₂)
    have himg : Subtype.val '' ((C₂.domRestrict g) ⁻¹' F) = g ⁻¹' F ∩ C₂ := by
      ext x
      simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff,
        Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨hx, hgx⟩ => ⟨hgx, hx⟩, fun ⟨hgx, hx⟩ => ⟨hx, hgx⟩⟩
    rw [← himg]
    exact hC₂.isClosedEmbedding_subtypeVal.isClosedMap _ hpre
  have heq : g ⁻¹' F = (g ⁻¹' F ∩ C₁) ∪ (g ⁻¹' F ∩ C₂) := by
    rw [← Set.inter_union_distrib_left, hcov, Set.inter_univ]
  rw [heq]
  exact h1.union h2

private lemma continuous_finset_sup'_real {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => s.sup' hs (fun i => f i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | insert a s ha ih =>
    by_cases hs' : s.Nonempty
    · have heq : (fun x => (insert a s).sup' hs (fun i => f i x)) =
          (fun x => max (f a x) (s.sup' hs' (fun i => f i x))) := by
        ext x
        exact Finset.sup'_insert hs' (fun i => f i x)
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).max
        (ih hs' (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
    · rw [Finset.not_nonempty_iff_eq_empty] at hs'
      subst hs'
      have heq : (fun x => (insert a ∅ : Finset ι).sup' hs (fun i => f i x)) = f a := by
        ext x
        simp
      rw [heq]
      exact hf a (Finset.mem_singleton_self a)

private lemma empty_isCofibration (X : Type) [TopologicalSpace X] :
    OMA.S_mo_313253.IsCofibration (Empty.elim : Empty → X) := by
  refine ⟨continuous_of_discreteTopology, fun Y _ f _ hf _ _ => ?_⟩
  refine ⟨fun p => f p.1, hf.comp continuous_fst, fun _ => rfl, fun a => Empty.elim a⟩

private def subL (q : unitInterval × unitInterval) : unitInterval :=
  ⟨max 0 ((q.2 : ℝ) - (q.1 : ℝ)),
    le_max_left _ _,
    max_le (by norm_num) (by
      have h1 : (0 : ℝ) ≤ (q.1 : ℝ) := q.1.2.1
      have h2 : (q.2 : ℝ) ≤ 1 := q.2.2.2
      linarith)⟩

private def subR (q : unitInterval × unitInterval) : unitInterval :=
  ⟨max 0 ((q.1 : ℝ) - (q.2 : ℝ)),
    le_max_left _ _,
    max_le (by norm_num) (by
      have h1 : (q.1 : ℝ) ≤ 1 := q.1.2.2
      have h2 : (0 : ℝ) ≤ (q.2 : ℝ) := q.2.2.1
      linarith)⟩

private lemma continuous_subL : Continuous subL :=
  Continuous.subtype_mk (continuous_const.max
    ((continuous_subtype_val.comp continuous_snd).sub (continuous_subtype_val.comp continuous_fst))) _

private lemma continuous_subR : Continuous subR :=
  Continuous.subtype_mk (continuous_const.max
    ((continuous_subtype_val.comp continuous_fst).sub (continuous_subtype_val.comp continuous_snd))) _

private lemma prod_zero_isCofibration (K : Type) [TopologicalSpace K] :
    OMA.S_mo_313253.IsCofibration (fun k : K => (k, (0 : unitInterval))) := by
  refine ⟨continuous_id.prodMk continuous_const, fun Y _ f H hf hH hcompat => ?_⟩
  let g₁ : (K × unitInterval) × unitInterval → Y :=
    fun p => H (p.1.1, subL (p.1.2, p.2))
  let g₂ : (K × unitInterval) × unitInterval → Y :=
    fun p => f (p.1.1, subR (p.1.2, p.2))
  have hg₁ : Continuous g₁ :=
    hH.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_subL.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
  have hg₂ : Continuous g₂ :=
    hf.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_subR.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
  let H' : (K × unitInterval) × unitInterval → Y :=
    fun p => if p.1.2 ≤ p.2 then g₁ p else g₂ p
  have hcont : Continuous H' := by
    refine continuous_of_isClosed_union
      (C₁ := {p : (K × unitInterval) × unitInterval | p.1.2 ≤ p.2})
      (C₂ := {p : (K × unitInterval) × unitInterval | p.2 ≤ p.1.2})
      (isClosed_le (continuous_snd.comp continuous_fst) continuous_snd)
      (isClosed_le continuous_snd (continuous_snd.comp continuous_fst))
      (by ext p; simp [le_total]) ?_ ?_
    · refine hg₁.continuousOn.congr (fun p hp => ?_)
      have hp' : p.1.2 ≤ p.2 := hp
      simp [H', hp']
    · refine hg₂.continuousOn.congr (fun p hp => ?_)
      by_cases hle : p.1.2 ≤ p.2
      · have heq : p.1.2 = p.2 := le_antisymm hle hp
        have hL : subL (p.1.2, p.2) = 0 := by ext; simp [subL, heq]
        have hR : subR (p.1.2, p.2) = 0 := by ext; simp [subR, heq]
        simp [H', hle, g₁, g₂, hL, hR, hcompat]
      · simp [H', hle]
  refine ⟨H', hcont, fun ⟨k, s⟩ => ?_, fun k t => ?_⟩
  · by_cases hle : s ≤ (0 : unitInterval)
    · have hs0 : s = 0 := le_antisymm hle s.2.1
      subst hs0
      have hL : subL (0, 0) = 0 := by ext; simp [subL]
      simp [H', g₁, hL, hcompat]
    · have hR : subR (s, 0) = s := by
        ext
        simp [subR, max_eq_right s.2.1]
      simp [H', hle, g₂, hR]
  · have hle : (0 : unitInterval) ≤ t := t.2.1
    have hL : subL (0, t) = t := by
      ext
      simp [subL, max_eq_right t.2.1]
    simp [H', hle, g₁, hL]

end BasicHelpers

section CubeBoundaryCofibration

private lemma cubeBoundary_isClosed (n : ℕ) :
    IsClosed (OMA.S_mo_313253.cubeBoundary n) := by
  have heq : OMA.S_mo_313253.cubeBoundary n =
      ⋃ j : Fin n, ({x : Fin n → unitInterval | x j = 0} ∪
        {x : Fin n → unitInterval | x j = 1}) := by
    ext x
    simp [OMA.S_mo_313253.cubeBoundary]
  rw [heq]
  refine isClosed_iUnion_of_finite (fun j => ?_)
  exact (isClosed_eq (continuous_apply j) continuous_const).union
    (isClosed_eq (continuous_apply j) continuous_const)

private lemma cubeBoundary_compact (n : ℕ) :
    CompactSpace (OMA.S_mo_313253.cubeBoundary n) :=
  isCompact_iff_compactSpace.mp (cubeBoundary_isClosed n).isCompact

private lemma cubeBoundary_isCofibration (n : ℕ) :
    OMA.S_mo_313253.IsCofibration
      (Subtype.val : OMA.S_mo_313253.cubeBoundary n → (Fin n → unitInterval)) := by
  cases n with
  | zero =>
    refine ⟨continuous_subtype_val, fun Y _ f _ hf _ _ => ?_⟩
    refine ⟨fun p => f p.1, hf.comp continuous_fst, fun _ => rfl, fun a _ => ?_⟩
    rcases a.2 with ⟨j, _⟩
    exact Fin.elim0 j
  | succ m =>
    refine ⟨continuous_subtype_val, fun Y _ f H hf hH hcompat => ?_⟩
    let d : (Fin (m + 1) → unitInterval) → ℝ :=
      fun x => Finset.univ.sup' Finset.univ_nonempty (fun j => |2 * (x j : ℝ) - 1|)
    have hd_cont : Continuous d :=
      continuous_finset_sup'_real Finset.univ Finset.univ_nonempty
        (fun j (x : Fin (m + 1) → unitInterval) => |2 * (x j : ℝ) - 1|)
        (fun j _ => ((continuous_const.mul (continuous_subtype_val.comp (continuous_apply j))).sub
          continuous_const).abs)
    have hd_le_one : ∀ x, d x ≤ 1 := fun x => by
      refine Finset.sup'_le _ _ (fun j _ => ?_)
      rw [abs_le]
      have h0 : (0 : ℝ) ≤ (x j : ℝ) := (x j).2.1
      have h1 : (x j : ℝ) ≤ 1 := (x j).2.2
      constructor <;> linarith
    have hd_ge_abs : ∀ x j, |2 * (x j : ℝ) - 1| ≤ d x := fun x j =>
      Finset.le_sup' (f := fun i => |2 * (x i : ℝ) - 1|) (Finset.mem_univ j)
    have hd_nonneg : ∀ x, 0 ≤ d x := fun x =>
      (abs_nonneg _).trans (hd_ge_abs x ⟨0, Nat.succ_pos m⟩)
    let M : (Fin (m + 1) → unitInterval) × unitInterval → ℝ :=
      fun p => max (d p.1) (1 - (p.2 : ℝ) / 2)
    have hM_cont : Continuous M :=
      (hd_cont.comp continuous_fst).max
        (continuous_const.sub ((continuous_subtype_val.comp continuous_snd).div_const 2))
    have hM_ge_half : ∀ p, (1 / 2 : ℝ) ≤ M p := fun p => by
      have ht : (p.2 : ℝ) ≤ 1 := p.2.2.2
      exact le_trans (by linarith) (le_max_right _ _)
    have hM_pos : ∀ p, 0 < M p := fun p => lt_of_lt_of_le (by norm_num) (hM_ge_half p)
    have hM_le_one : ∀ p, M p ≤ 1 := fun p => by
      have ht : (0 : ℝ) ≤ (p.2 : ℝ) := p.2.2.1
      exact max_le (hd_le_one p.1) (by linarith)
    let rx : (Fin (m + 1) → unitInterval) × unitInterval → (Fin (m + 1) → unitInterval) :=
      fun p j => ⟨1 / 2 + ((p.1 j : ℝ) - 1 / 2) / M p, by
        have hpos := hM_pos p
        have habs : |2 * (p.1 j : ℝ) - 1| ≤ M p :=
          (hd_ge_abs p.1 j).trans (le_max_left _ _)
        have hle := abs_le.mp habs
        have hdiv_le : ((p.1 j : ℝ) - 1 / 2) / M p ≤ 1 / 2 := by
          rw [div_le_iff₀ hpos]; linarith
        have hdiv_ge : -(1 / 2 : ℝ) ≤ ((p.1 j : ℝ) - 1 / 2) / M p := by
          rw [le_div_iff₀ hpos]; linarith
        constructor <;> linarith⟩
    have hrx_cont : Continuous rx := by
      refine continuous_pi (fun j => Continuous.subtype_mk ?_ _)
      exact continuous_const.add
        (((continuous_subtype_val.comp ((continuous_apply j).comp continuous_fst)).sub
          continuous_const).div hM_cont (fun p => (hM_pos p).ne'))
    let rt : (Fin (m + 1) → unitInterval) × unitInterval → unitInterval :=
      fun p => ⟨2 - (2 - (p.2 : ℝ)) / M p, by
        have hpos := hM_pos p
        have h1 : 1 - (p.2 : ℝ) / 2 ≤ M p := le_max_right _ _
        have h2 : M p ≤ 1 := hM_le_one p
        have ht0 : (0 : ℝ) ≤ (p.2 : ℝ) := p.2.2.1
        have hdiv_le : (2 - (p.2 : ℝ)) / M p ≤ 2 := by
          rw [div_le_iff₀ hpos]; linarith
        have ht1 : (p.2 : ℝ) ≤ 1 := p.2.2.2
        have hdiv_ge : 2 - (p.2 : ℝ) ≤ (2 - (p.2 : ℝ)) / M p := by
          rw [le_div_iff₀ hpos]
          nlinarith
        constructor <;> linarith⟩
    have hrt_cont : Continuous rt :=
      Continuous.subtype_mk
        (continuous_const.sub
          ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).div
            hM_cont (fun p => (hM_pos p).ne'))) _
    have hrx_mem : ∀ p, 1 - (p.2 : ℝ) / 2 ≤ d p.1 →
        rx p ∈ OMA.S_mo_313253.cubeBoundary (m + 1) := by
      intro p hle
      have hMd : M p = d p.1 := max_eq_left hle
      obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun i => |2 * (p.1 i : ℝ) - 1|)
      have hpos : 0 < d p.1 := hMd ▸ hM_pos p
      refine ⟨j, ?_⟩
      have hj' : |2 * (p.1 j : ℝ) - 1| = d p.1 := hj.symm
      rcases le_or_gt 0 (2 * (p.1 j : ℝ) - 1) with hnn | hneg
      · right
        rw [abs_of_nonneg hnn] at hj'
        ext
        simp only [rx, hMd, Set.Icc.coe_one]
        have hnum : (p.1 j : ℝ) - 1 / 2 = d p.1 / 2 := by linarith
        rw [hnum, div_right_comm, div_self hpos.ne']
        norm_num
      · left
        rw [abs_of_neg hneg] at hj'
        ext
        simp only [rx, hMd, Set.Icc.coe_zero]
        have hnum : (p.1 j : ℝ) - 1 / 2 = -(d p.1 / 2) := by linarith
        rw [hnum, neg_div, div_right_comm, div_self hpos.ne']
        norm_num
    have hrt_zero : ∀ p, d p.1 ≤ 1 - (p.2 : ℝ) / 2 → rt p = 0 := by
      intro p hle
      have hMt : M p = 1 - (p.2 : ℝ) / 2 := max_eq_right hle
      have hpos : 0 < 1 - (p.2 : ℝ) / 2 := hMt ▸ hM_pos p
      ext
      simp only [rt, hMt, Set.Icc.coe_zero]
      have hnum : 2 - (p.2 : ℝ) = 2 * (1 - (p.2 : ℝ) / 2) := by ring
      rw [hnum, mul_div_cancel_right₀ _ hpos.ne']
      ring
    let C₁ : Set ((Fin (m + 1) → unitInterval) × unitInterval) :=
      {p | 1 - (p.2 : ℝ) / 2 ≤ d p.1}
    let C₂ : Set ((Fin (m + 1) → unitInterval) × unitInterval) :=
      {p | d p.1 ≤ 1 - (p.2 : ℝ) / 2}
    classical
    let H' : (Fin (m + 1) → unitInterval) × unitInterval → Y :=
      fun p => if h : 1 - (p.2 : ℝ) / 2 ≤ d p.1 then H (⟨rx p, hrx_mem p h⟩, rt p) else f (rx p)
    have hcont : Continuous H' := by
      refine continuous_of_isClosed_union (C₁ := C₁) (C₂ := C₂)
        (isClosed_le (continuous_const.sub ((continuous_subtype_val.comp continuous_snd).div_const 2))
          (hd_cont.comp continuous_fst))
        (isClosed_le (hd_cont.comp continuous_fst)
          (continuous_const.sub ((continuous_subtype_val.comp continuous_snd).div_const 2)))
        (by ext p; simp only [Set.mem_union, Set.mem_univ, iff_true, C₁, C₂, Set.mem_ofPred_eq]; exact le_total _ _) ?_ ?_
      · rw [continuousOn_iff_continuous_domRestrict]
        have hmap : Continuous (fun q : C₁ => (⟨rx q.1, hrx_mem q.1 q.2⟩ :
            OMA.S_mo_313253.cubeBoundary (m + 1))) :=
          Continuous.subtype_mk (hrx_cont.comp continuous_subtype_val) _
        have hcomp := hH.comp (hmap.prodMk (hrt_cont.comp continuous_subtype_val))
        refine hcomp.congr (fun q => ?_)
        have hq : 1 - (q.1.2 : ℝ) / 2 ≤ d q.1.1 := q.2
        simp only [Set.domRestrict_apply, Function.comp_apply, H']
        rw [dif_pos hq]
      · refine (hf.comp hrx_cont).continuousOn.congr (fun p hp => ?_)
        by_cases h1 : 1 - (p.2 : ℝ) / 2 ≤ d p.1
        · dsimp only [H']
          rw [dif_pos h1, hrt_zero p hp, hcompat]
          rfl
        · dsimp only [H']
          rw [dif_neg h1]
          rfl
    have hM_at_zero : ∀ x, M (x, 0) = 1 := fun x => by
      have := hd_le_one x
      simp [M, max_eq_right this]
    have hrx_at_zero : ∀ x, rx (x, 0) = x := fun x => by
      ext j
      simp [rx, hM_at_zero x]
    have hrt_at_zero : ∀ x, rt (x, 0) = 0 := fun x => by
      ext
      simp [rt, hM_at_zero x]
    have hd_at_bdy : ∀ a : OMA.S_mo_313253.cubeBoundary (m + 1), d a.1 = 1 := fun a => by
      apply le_antisymm (hd_le_one a.1)
      rcases a.2 with ⟨j, hj | hj⟩
      · calc (1 : ℝ) = |2 * (a.1 j : ℝ) - 1| := by simp [hj]
          _ ≤ d a.1 := hd_ge_abs a.1 j
      · calc (1 : ℝ) = |2 * (a.1 j : ℝ) - 1| := by simp [hj]; norm_num
          _ ≤ d a.1 := hd_ge_abs a.1 j
    have hM_at_bdy : ∀ (a : OMA.S_mo_313253.cubeBoundary (m + 1)) (t : unitInterval),
        M (a.1, t) = 1 := fun a t => by
      have ht : (0 : ℝ) ≤ (t : ℝ) := t.2.1
      simp only [M, hd_at_bdy a]
      exact max_eq_left (by linarith)
    have hrx_at_bdy : ∀ (a : OMA.S_mo_313253.cubeBoundary (m + 1)) (t : unitInterval),
        rx (a.1, t) = a.1 := fun a t => by
      ext j
      simp [rx, hM_at_bdy a t]
    have hrt_at_bdy : ∀ (a : OMA.S_mo_313253.cubeBoundary (m + 1)) (t : unitInterval),
        rt (a.1, t) = t := fun a t => by
      ext
      simp [rt, hM_at_bdy a t]
    refine ⟨H', hcont, fun x => ?_, fun a t => ?_⟩
    · by_cases h1 : 1 - ((0 : unitInterval) : ℝ) / 2 ≤ d x
      · simp only [H', h1, dif_pos, hrt_at_zero x, hcompat, hrx_at_zero x]
      · dsimp only [H']; rw [dif_neg h1, hrx_at_zero x]
    · have h1 : 1 - (t : ℝ) / 2 ≤ d a.1 := by
        rw [hd_at_bdy a]
        have ht : (0 : ℝ) ≤ (t : ℝ) := t.2.1
        linarith
      simp only [H', h1, dif_pos]
      congr 1
      refine Prod.ext ?_ (hrt_at_bdy a t)
      exact Subtype.ext (hrx_at_bdy a t)

private lemma prod_bool_isCofibration (K : Type) [TopologicalSpace K] :
    OMA.S_mo_313253.IsCofibration
      (fun p : K × Bool => (p.1, if p.2 then (1 : unitInterval) else 0)) := by
  refine ⟨continuous_fst.prodMk ((continuous_of_discreteTopology (f := fun b : Bool => if b then (1 : unitInterval) else 0)).comp continuous_snd),
    fun Y _ f H hf hH hcompat => ?_⟩
  let M : unitInterval × unitInterval → ℝ :=
    fun q => max |2 * (q.1 : ℝ) - 1| (1 - (q.2 : ℝ) / 2)
  have hM_cont : Continuous M :=
    (((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub
      continuous_const).abs).max
      (continuous_const.sub ((continuous_subtype_val.comp continuous_snd).div_const 2))
  have hM_ge_half : ∀ q, (1 / 2 : ℝ) ≤ M q := fun q => by
    have ht : (q.2 : ℝ) ≤ 1 := q.2.2.2
    exact le_trans (by linarith) (le_max_right _ _)
  have hM_pos : ∀ q, 0 < M q := fun q => lt_of_lt_of_le (by norm_num) (hM_ge_half q)
  have hM_le_one : ∀ q, M q ≤ 1 := fun q => by
    have hs0 : (0 : ℝ) ≤ (q.1 : ℝ) := q.1.2.1
    have hs1 : (q.1 : ℝ) ≤ 1 := q.1.2.2
    have ht0 : (0 : ℝ) ≤ (q.2 : ℝ) := q.2.2.1
    refine max_le ?_ (by linarith)
    rw [abs_le]
    constructor <;> linarith
  let rs : unitInterval × unitInterval → unitInterval :=
    fun q => ⟨1 / 2 + ((q.1 : ℝ) - 1 / 2) / M q, by
      have hpos := hM_pos q
      have habs : |2 * (q.1 : ℝ) - 1| ≤ M q := le_max_left _ _
      have hle := abs_le.mp habs
      have hdiv_le : ((q.1 : ℝ) - 1 / 2) / M q ≤ 1 / 2 := by
        rw [div_le_iff₀ hpos]; linarith
      have hdiv_ge : -(1 / 2 : ℝ) ≤ ((q.1 : ℝ) - 1 / 2) / M q := by
        rw [le_div_iff₀ hpos]; linarith
      constructor <;> linarith⟩
  have hrs_cont : Continuous rs :=
    Continuous.subtype_mk
      (continuous_const.add
        (((continuous_subtype_val.comp continuous_fst).sub continuous_const).div
          hM_cont (fun q => (hM_pos q).ne'))) _
  let rt : unitInterval × unitInterval → unitInterval :=
    fun q => ⟨2 - (2 - (q.2 : ℝ)) / M q, by
      have hpos := hM_pos q
      have h1 : 1 - (q.2 : ℝ) / 2 ≤ M q := le_max_right _ _
      have h2 : M q ≤ 1 := hM_le_one q
      have ht0 : (0 : ℝ) ≤ (q.2 : ℝ) := q.2.2.1
      have ht1 : (q.2 : ℝ) ≤ 1 := q.2.2.2
      have hdiv_le : (2 - (q.2 : ℝ)) / M q ≤ 2 := by
        rw [div_le_iff₀ hpos]; linarith
      have hdiv_ge : 2 - (q.2 : ℝ) ≤ (2 - (q.2 : ℝ)) / M q := by
        rw [le_div_iff₀ hpos]; nlinarith
      constructor <;> linarith⟩
  have hrt_cont : Continuous rt :=
    Continuous.subtype_mk
      (continuous_const.sub
        ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).div
          hM_cont (fun q => (hM_pos q).ne'))) _
  have hrs_zero : ∀ q, 1 - (q.2 : ℝ) / 2 ≤ 1 - 2 * (q.1 : ℝ) → rs q = 0 := by
    intro q hle
    have hpos_rhs : 0 < 1 - 2 * (q.1 : ℝ) := lt_of_lt_of_le (by
      have ht : (q.2 : ℝ) ≤ 1 := q.2.2.2; linarith) hle
    have habs : |2 * (q.1 : ℝ) - 1| = 1 - 2 * (q.1 : ℝ) := by
      rw [abs_of_neg (by linarith)]; ring
    have hMq : M q = 1 - 2 * (q.1 : ℝ) := by
      simp only [M, habs]
      exact max_eq_left hle
    ext
    simp only [rs, hMq, Set.Icc.coe_zero]
    have hnum : (q.1 : ℝ) - 1 / 2 = -((1 - 2 * (q.1 : ℝ)) / 2) := by ring
    rw [hnum, neg_div, div_right_comm, div_self hpos_rhs.ne']
    norm_num
  have hrs_one : ∀ q, 1 - (q.2 : ℝ) / 2 ≤ 2 * (q.1 : ℝ) - 1 → rs q = 1 := by
    intro q hle
    have hpos_rhs : 0 < 2 * (q.1 : ℝ) - 1 := lt_of_lt_of_le (by
      have ht : (q.2 : ℝ) ≤ 1 := q.2.2.2; linarith) hle
    have habs : |2 * (q.1 : ℝ) - 1| = 2 * (q.1 : ℝ) - 1 := abs_of_pos hpos_rhs
    have hMq : M q = 2 * (q.1 : ℝ) - 1 := by
      simp only [M, habs]
      exact max_eq_left hle
    ext
    simp only [rs, hMq, Set.Icc.coe_one]
    have hnum : (q.1 : ℝ) - 1 / 2 = (2 * (q.1 : ℝ) - 1) / 2 := by ring
    rw [hnum, div_right_comm, div_self hpos_rhs.ne']
    norm_num
  have hrt_zero : ∀ q, |2 * (q.1 : ℝ) - 1| ≤ 1 - (q.2 : ℝ) / 2 → rt q = 0 := by
    intro q hle
    have hMq : M q = 1 - (q.2 : ℝ) / 2 := max_eq_right hle
    have hpos : 0 < 1 - (q.2 : ℝ) / 2 := hMq ▸ hM_pos q
    ext
    simp only [rt, hMq, Set.Icc.coe_zero]
    have hnum : 2 - (q.2 : ℝ) = 2 * (1 - (q.2 : ℝ) / 2) := by ring
    rw [hnum, mul_div_cancel_right₀ _ hpos.ne']
    ring
  let gL : (K × unitInterval) × unitInterval → Y :=
    fun p => H ((p.1.1, false), rt (p.1.2, p.2))
  let gR : (K × unitInterval) × unitInterval → Y :=
    fun p => H ((p.1.1, true), rt (p.1.2, p.2))
  let gM : (K × unitInterval) × unitInterval → Y :=
    fun p => f (p.1.1, rs (p.1.2, p.2))
  have hgL : Continuous gL :=
    hH.comp (((continuous_fst.comp continuous_fst).prodMk continuous_const).prodMk
      (hrt_cont.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
  have hgR : Continuous gR :=
    hH.comp (((continuous_fst.comp continuous_fst).prodMk continuous_const).prodMk
      (hrt_cont.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
  have hgM : Continuous gM :=
    hf.comp ((continuous_fst.comp continuous_fst).prodMk
      (hrs_cont.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
  let CL : Set ((K × unitInterval) × unitInterval) :=
    {p | 1 - (p.2 : ℝ) / 2 ≤ 1 - 2 * (p.1.2 : ℝ)}
  let CR : Set ((K × unitInterval) × unitInterval) :=
    {p | 1 - (p.2 : ℝ) / 2 ≤ 2 * (p.1.2 : ℝ) - 1}
  let CM : Set ((K × unitInterval) × unitInterval) :=
    {p | |2 * (p.1.2 : ℝ) - 1| ≤ 1 - (p.2 : ℝ) / 2}
  let H' : (K × unitInterval) × unitInterval → Y :=
    fun p =>
      if 1 - (p.2 : ℝ) / 2 ≤ 1 - 2 * (p.1.2 : ℝ) then gL p
      else if 1 - (p.2 : ℝ) / 2 ≤ 2 * (p.1.2 : ℝ) - 1 then gR p
      else gM p
  have hCL : IsClosed CL :=
    isClosed_le (continuous_const.sub ((continuous_subtype_val.comp continuous_snd).div_const 2))
      (continuous_const.sub (continuous_const.mul (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))))
  have hCR : IsClosed CR :=
    isClosed_le (continuous_const.sub ((continuous_subtype_val.comp continuous_snd).div_const 2))
      ((continuous_const.mul (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).sub continuous_const)
  have hCM : IsClosed CM :=
    isClosed_le (((continuous_const.mul (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).sub
      continuous_const).abs)
      (continuous_const.sub ((continuous_subtype_val.comp continuous_snd).div_const 2))
  have hcont_LR : ContinuousOn H' (CL ∪ CR) := by
    have hdisj : Disjoint CL CR := by
      rw [Set.disjoint_left]
      intro p hL hR
      have ht : (p.2 : ℝ) ≤ 1 := p.2.2.2
      simp only [CL, CR, Set.mem_ofPred_eq] at hL hR
      linarith
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_of_isClosed_union
      (C₁ := Subtype.val ⁻¹' CL) (C₂ := Subtype.val ⁻¹' CR)
      (hCL.preimage continuous_subtype_val) (hCR.preimage continuous_subtype_val)
      (by ext q; simp only [Set.mem_union, Set.mem_preimage, Set.mem_univ, iff_true]; exact q.2) ?_ ?_
    · refine (hgL.comp continuous_subtype_val).continuousOn.congr (fun q hq => ?_)
      have hL : 1 - (q.1.2 : ℝ) / 2 ≤ 1 - 2 * (q.1.1.2 : ℝ) := hq
      simp only [Set.domRestrict_apply, Function.comp_apply, H']
      rw [if_pos hL]
    · refine (hgR.comp continuous_subtype_val).continuousOn.congr (fun q hq => ?_)
      have hR : 1 - (q.1.2 : ℝ) / 2 ≤ 2 * (q.1.1.2 : ℝ) - 1 := hq
      have hnotL : ¬ (1 - (q.1.2 : ℝ) / 2 ≤ 1 - 2 * (q.1.1.2 : ℝ)) := fun hL =>
        Set.disjoint_left.mp hdisj hL hR
      simp only [Set.domRestrict_apply, Function.comp_apply, H']
      rw [if_neg hnotL, if_pos hR]
  have hcont : Continuous H' := by
    refine continuous_of_isClosed_union (C₁ := CL ∪ CR) (C₂ := CM)
      (hCL.union hCR) hCM ?_ hcont_LR ?_
    · ext p
      simp only [Set.mem_union, Set.mem_univ, iff_true, CL, CR, CM, Set.mem_ofPred_eq]
      rcases le_or_gt (|2 * (p.1.2 : ℝ) - 1|) (1 - (p.2 : ℝ) / 2) with h | h
      · exact Or.inr h
      · left
        rcases le_or_gt 0 (2 * (p.1.2 : ℝ) - 1) with hnn | hneg
        · rw [abs_of_nonneg hnn] at h; exact Or.inr h.le
        · rw [abs_of_neg hneg] at h; exact Or.inl (by linarith)
    · refine hgM.continuousOn.congr (fun p hp => ?_)
      have hrt0 : rt (p.1.2, p.2) = 0 := hrt_zero (p.1.2, p.2) hp
      by_cases hL : 1 - (p.2 : ℝ) / 2 ≤ 1 - 2 * (p.1.2 : ℝ)
      · simp only [H', hL, if_pos, gL, gM, hrt0, hrs_zero (p.1.2, p.2) hL]
        simpa using hcompat (p.1.1, false)
      · by_cases hR : 1 - (p.2 : ℝ) / 2 ≤ 2 * (p.1.2 : ℝ) - 1
        · dsimp only [H']; rw [if_neg hL, if_pos hR]; simp only [gR, gM, hrt0, hrs_one (p.1.2, p.2) hR]
          simpa using hcompat (p.1.1, true)
        · dsimp only [H']; rw [if_neg hL, if_neg hR]
  have hM0 : ∀ s : unitInterval, M (s, 0) = 1 := fun s => by
    have hs0 : (0 : ℝ) ≤ (s : ℝ) := s.2.1
    have hs1 : (s : ℝ) ≤ 1 := s.2.2
    simp only [M, Set.Icc.coe_zero, zero_div, sub_zero]
    refine max_eq_right ?_
    rw [abs_le]
    constructor <;> linarith
  have hrs0 : ∀ s : unitInterval, rs (s, 0) = s := fun s => by
    ext; simp [rs, hM0 s]
  have hrt0_all : ∀ s : unitInterval, rt (s, 0) = 0 := fun s => by
    ext; simp [rt, hM0 s]
  refine ⟨H', hcont, fun ⟨k, s⟩ => ?_, fun p t => ?_⟩
  · by_cases hL : 1 - ((0 : unitInterval) : ℝ) / 2 ≤ 1 - 2 * (s : ℝ)
    · have hs0 : s = 0 := by
        ext; have := s.2.1; simp only [Set.Icc.coe_zero] at hL ⊢; linarith
      dsimp only [H']
      rw [if_pos hL]
      simp only [gL, hs0, hrt0_all 0]
      simpa using hcompat (k, false)
    · by_cases hR : 1 - ((0 : unitInterval) : ℝ) / 2 ≤ 2 * (s : ℝ) - 1
      · have hs1 : s = 1 := by
          ext; have := s.2.2; simp only [Set.Icc.coe_zero, Set.Icc.coe_one] at hR ⊢; linarith
        dsimp only [H']
        rw [if_neg hL, if_pos hR]
        simp only [gR, hs1, hrt0_all 1]
        simpa using hcompat (k, true)
      · dsimp only [H']
        rw [if_neg hL, if_neg hR]
        simp only [gM, hrs0 s]
  · rcases p with ⟨k, b⟩
    cases b with
    | false =>
      have hL : 1 - (t : ℝ) / 2 ≤ 1 - 2 * ((0 : unitInterval) : ℝ) := by
        have ht : (0 : ℝ) ≤ (t : ℝ) := t.2.1
        simp only [Set.Icc.coe_zero]; linarith
      have hM_f : M (0, t) = 1 := by
        have ht : (0 : ℝ) ≤ (t : ℝ) := t.2.1
        simp only [M, Set.Icc.coe_zero, mul_zero, zero_sub, abs_neg, abs_one]
        exact max_eq_left (by linarith)
      have hrt_f : rt (0, t) = t := by ext; simp [rt, hM_f]
      dsimp only [H']
      simp only [Bool.false_eq_true, ite_false]
      rw [if_pos hL]
      simp only [gL, hrt_f]
    | true =>
      have hR : 1 - (t : ℝ) / 2 ≤ 2 * ((1 : unitInterval) : ℝ) - 1 := by
        have ht : (0 : ℝ) ≤ (t : ℝ) := t.2.1
        simp only [Set.Icc.coe_one]; linarith
      have hnotL : ¬ (1 - (t : ℝ) / 2 ≤ 1 - 2 * ((1 : unitInterval) : ℝ)) := by
        have ht : (t : ℝ) ≤ 1 := t.2.2
        simp only [Set.Icc.coe_one]; linarith
      have hM_t : M (1, t) = 1 := by
        have ht : (0 : ℝ) ≤ (t : ℝ) := t.2.1
        simp only [M, Set.Icc.coe_one]
        rw [show |(2 : ℝ) * 1 - 1| = 1 by norm_num]
        exact max_eq_left (by linarith)
      have hrt_t : rt (1, t) = t := by ext; simp [rt, hM_t]
      dsimp only [H']
      simp only [ite_true]
      rw [if_neg hnotL, if_pos hR]
      simp only [gR, hrt_t]

end CubeBoundaryCofibration

section NonHurewiczCounterexample

private abbrev CantorS := ℕ → Bool

private lemma not_countable_cantorS : ¬ (Set.univ : Set CantorS).Countable := by
  intro hc
  rw [Set.countable_iff_exists_surjective ⟨fun _ => false, Set.mem_univ _⟩] at hc
  rcases hc with ⟨e, he⟩
  let diag : CantorS := fun n => !(e n).1 n
  obtain ⟨k, hk⟩ := he ⟨diag, Set.mem_univ _⟩
  have hkk : (e k).1 k = diag k := congrFun (congrArg Subtype.val hk) k
  simp only [diag] at hkk
  cases h : (e k).1 k <;> simp [h] at hkk

private lemma not_countable_head_false :
    ¬ ({s : CantorS | s 0 = false}).Countable := by
  intro hc
  let tail : CantorS → CantorS := fun s n => s (n + 1)
  have himg : tail '' {s : CantorS | s 0 = false} = Set.univ := by
    ext s
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    refine ⟨fun n => match n with | 0 => false | k + 1 => s k, rfl, ?_⟩
    ext k
    rfl
  have huniv : (Set.univ : Set CantorS).Countable := by
    rw [← himg]
    exact hc.image tail
  exact not_countable_cantorS huniv

private abbrev cocountableTop : TopologicalSpace CantorS where
  IsOpen U := U = ∅ ∨ Uᶜ.Countable
  isOpen_univ := Or.inr (by simp)
  isOpen_inter U V hU hV := by
    rcases hU with rfl | hUc
    · left; simp
    · rcases hV with rfl | hVc
      · left; simp
      · right; rw [Set.compl_inter]; exact hUc.union hVc
  isOpen_sUnion T hT := by
    by_cases hempty : ∀ U ∈ T, U = ∅
    · left
      ext x
      simp only [Set.mem_sUnion, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro U hU hx
      rw [hempty U hU] at hx
      exact hx
    · push Not at hempty
      rcases hempty with ⟨U, hUT, hUne⟩
      rcases hT U hUT with hU0 | hUc
      · exact (hUne.ne_empty hU0).elim
      · right
        exact hUc.mono (Set.compl_subset_compl.mpr (Set.subset_sUnion_of_mem hUT))

private lemma cocountable_isCompact_finite (C : Set CantorS)
    (hC : @IsCompact CantorS cocountableTop C) : C.Finite := by
  let _ : TopologicalSpace CantorS := cocountableTop
  by_contra hinf
  have hinf' : C.Infinite := hinf
  let emb := Set.Infinite.natEmbedding C hinf'
  let f : ℕ → CantorS := fun n => (emb n).1
  have hf_inj : Function.Injective f := fun a b h => emb.injective (Subtype.ext h)
  have hf_mem : ∀ n, f n ∈ C := fun n => (emb n).2
  let U : ℕ → Set CantorS := fun n => (Set.range f)ᶜ ∪ {x | ∃ k ≤ n, x = f k}
  have hU_open : ∀ n, IsOpen (U n) := fun n => by
    right
    refine (Set.countable_range f).mono ?_
    intro x hx
    simp only [Set.mem_compl_iff, U, Set.mem_union, not_or] at hx
    exact not_not.mp hx.1
  have hcov : C ⊆ ⋃ n, U n := by
    intro x _
    by_cases hx : x ∈ Set.range f
    · rcases hx with ⟨n, rfl⟩
      exact Set.mem_iUnion.mpr ⟨n, Or.inr ⟨n, le_rfl, rfl⟩⟩
    · exact Set.mem_iUnion.mpr ⟨0, Or.inl hx⟩
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover U hU_open hcov
  let N : ℕ := t.sup id + 1
  have hmem := ht (hf_mem N)
  simp only [Set.mem_iUnion, exists_prop] at hmem
  rcases hmem with ⟨n, hnt, hfn⟩
  rcases hfn with hnotrange | ⟨k, hkn, heq⟩
  · exact hnotrange ⟨N, rfl⟩
  · have hNk : N = k := hf_inj heq
    have hn_le : n ≤ t.sup id := Finset.le_sup (f := id) hnt
    omega

private abbrev PosI := {t : unitInterval // (0 : ℝ) < (t : ℝ)}

private abbrev ConeZ := Option (CantorS × PosI)

private abbrev coneTop : TopologicalSpace ConeZ where
  IsOpen U :=
    (∀ s t, some (s, t) ∈ U →
      ∃ (O : Set CantorS) (ε : ℝ), (O = ∅ ∨ Oᶜ.Countable) ∧ 0 < ε ∧ s ∈ O ∧
        ∀ s' ∈ O, ∀ t' : PosI, |(t'.1 : ℝ) - (t.1 : ℝ)| < ε → some (s', t') ∈ U) ∧
    (none ∈ U →
      ∃ ε : ℝ, 0 < ε ∧ ∀ s : CantorS, ∀ t' : PosI, (t'.1 : ℝ) < ε → some (s, t') ∈ U)
  isOpen_univ :=
    ⟨fun _ _ _ => ⟨Set.univ, 1, Or.inr (by simp), zero_lt_one, trivial, fun _ _ _ _ => trivial⟩,
     fun _ => ⟨1, zero_lt_one, fun _ _ _ => trivial⟩⟩
  isOpen_inter U V hU hV := by
    refine ⟨fun s t ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
    · rcases hU.1 s t h1 with ⟨O₁, ε₁, hO₁, hε₁, hs₁, hsub₁⟩
      rcases hV.1 s t h2 with ⟨O₂, ε₂, hO₂, hε₂, hs₂, hsub₂⟩
      refine ⟨O₁ ∩ O₂, min ε₁ ε₂, ?_, lt_min hε₁ hε₂, ⟨hs₁, hs₂⟩, fun s' ⟨hs'₁, hs'₂⟩ t' ht' => ?_⟩
      · rcases hO₁ with rfl | hO₁c
        · left; simp
        · rcases hO₂ with rfl | hO₂c
          · left; simp
          · right; rw [Set.compl_inter]; exact hO₁c.union hO₂c
      · exact ⟨hsub₁ s' hs'₁ t' (lt_of_lt_of_le ht' (min_le_left _ _)),
               hsub₂ s' hs'₂ t' (lt_of_lt_of_le ht' (min_le_right _ _))⟩
    · rcases hU.2 h1 with ⟨ε₁, hε₁, hsub₁⟩
      rcases hV.2 h2 with ⟨ε₂, hε₂, hsub₂⟩
      refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun s t' ht' => ?_⟩
      exact ⟨hsub₁ s t' (lt_of_lt_of_le ht' (min_le_left _ _)),
             hsub₂ s t' (lt_of_lt_of_le ht' (min_le_right _ _))⟩
  isOpen_sUnion T hT := by
    refine ⟨fun s t ⟨U, hUT, hU⟩ => ?_, fun ⟨U, hUT, hU⟩ => ?_⟩
    · rcases (hT U hUT).1 s t hU with ⟨O, ε, hO, hε, hs, hsub⟩
      exact ⟨O, ε, hO, hε, hs, fun s' hs' t' ht' => ⟨U, hUT, hsub s' hs' t' ht'⟩⟩
    · rcases (hT U hUT).2 hU with ⟨ε, hε, hsub⟩
      exact ⟨ε, hε, fun s t' ht' => ⟨U, hUT, hsub s t' ht'⟩⟩

private abbrev kTop : TopologicalSpace ConeZ where
  IsOpen U :=
    ∀ (K : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K] (g : K → ConeZ),
      @Continuous K ConeZ _ coneTop g → IsOpen (g ⁻¹' U)
  isOpen_univ := fun _ _ _ _ _ _ => isOpen_univ
  isOpen_inter U V hU hV := fun K _ _ _ g hg => (hU K g hg).inter (hV K g hg)
  isOpen_sUnion T hT := fun K _ _ _ g hg => by
    rw [Set.preimage_sUnion]
    exact isOpen_biUnion (fun U hU => hT U hU K g hg)

private noncomputable def coneContract : ConeZ × unitInterval → ConeZ
  | (none, _) => none
  | (some (s, t), u) =>
    if hu : (0 : ℝ) < (u : ℝ) then
      some (s, ⟨⟨(t.1 : ℝ) * (u : ℝ),
        mul_nonneg t.1.2.1 u.2.1,
        mul_le_one₀ t.1.2.2 u.2.1 u.2.2⟩, mul_pos t.2 hu⟩)
    else none

private lemma continuous_coneContract :
    @Continuous (ConeZ × unitInterval) ConeZ
      (@instTopologicalSpaceProd ConeZ unitInterval coneTop _) coneTop coneContract := by
  let _ : TopologicalSpace ConeZ := coneTop
  rw [continuous_def]
  intro U hU
  rw [isOpen_prod_iff]
  intro z u hz
  cases z with
  | none =>
    simp only [Set.mem_preimage, coneContract] at hz
    rcases hU.2 hz with ⟨ε, hε, hsub⟩
    let V : Set ConeZ := {none} ∪ {z | ∃ s t, z = some (s, t) ∧ (t.1 : ℝ) < ε}
    have hV_open : IsOpen V := by
      refine ⟨fun s t hst => ?_, fun _ => ⟨ε, hε, fun s t' ht' => Or.inr ⟨s, t', rfl, ht'⟩⟩⟩
      rcases hst with h | ⟨s', t', heq, htlt⟩
      · cases h
      · cases heq
        refine ⟨Set.univ, ε - (t.1 : ℝ), Or.inr (by simp), by linarith, trivial,
          fun s'' _ t'' ht'' => ?_⟩
        right
        refine ⟨s'', t'', rfl, ?_⟩
        have := (abs_lt.mp ht'').2
        linarith
    refine ⟨V, Set.univ, hV_open, isOpen_univ, Or.inl rfl, trivial, ?_⟩
    rintro ⟨z', u'⟩ ⟨hz', _⟩
    cases z' with
    | none => exact hz
    | some p =>
      rcases p with ⟨s, t⟩
      rcases hz' with h | ⟨s', t', heq, htlt⟩
      · cases h
      · cases heq
        simp only [Set.mem_preimage, coneContract]
        by_cases hu' : (0 : ℝ) < (u' : ℝ)
        · simp only [hu', dif_pos]
          refine hsub s _ ?_
          have hu1 : (u' : ℝ) ≤ 1 := u'.2.2
          have ht0 : (0 : ℝ) ≤ (t.1 : ℝ) := t.1.2.1
          nlinarith
        · simp only [hu', dite_false]
          exact hz
  | some p =>
    rcases p with ⟨s, t⟩
    by_cases hu : (0 : ℝ) < (u : ℝ)
    · simp only [Set.mem_preimage, coneContract, hu, dif_pos] at hz
      rcases hU.1 s _ hz with ⟨O, ε, hO, hε, hs, hsub⟩
      let δ : ℝ := min ((u : ℝ) / 2) (ε / 3)
      have hδ : 0 < δ := lt_min (half_pos hu) (by linarith)
      let V : Set ConeZ := {z | ∃ s' t', z = some (s', t') ∧ s' ∈ O ∧ |(t'.1 : ℝ) - (t.1 : ℝ)| < δ}
      have hV_open : IsOpen V := by
        refine ⟨fun s' t' hst' => ?_, fun h => by rcases h with ⟨_, _, h, _⟩; cases h⟩
        rcases hst' with ⟨s'', t'', heq, hs'', ht''⟩
        cases heq
        refine ⟨O, δ - |(t'.1 : ℝ) - (t.1 : ℝ)|, hO, by linarith, hs'', fun s''' hs''' t''' ht''' => ?_⟩
        refine ⟨s''', t''', rfl, hs''', ?_⟩
        have htri : |(t'''.1 : ℝ) - (t.1 : ℝ)| ≤ |(t'''.1 : ℝ) - (t'.1 : ℝ)| + |(t'.1 : ℝ) - (t.1 : ℝ)| := by
          have := abs_add_le ((t'''.1 : ℝ) - (t'.1 : ℝ)) ((t'.1 : ℝ) - (t.1 : ℝ))
          simpa using this
        linarith
      let W : Set unitInterval := {u' | |(u' : ℝ) - (u : ℝ)| < δ}
      have hW_open : IsOpen W :=
        isOpen_lt ((continuous_subtype_val.sub continuous_const).abs) continuous_const
      refine ⟨V, W, hV_open, hW_open, ⟨s, t, rfl, hs, by simpa using hδ⟩, by simp [W, hδ], ?_⟩
      rintro ⟨z', u'⟩ ⟨hz', hu'⟩
      rcases hz' with ⟨s', t', rfl, hs', ht'⟩
      have hu'_pos : (0 : ℝ) < (u' : ℝ) := by
        have h1 : |(u' : ℝ) - (u : ℝ)| < (u : ℝ) / 2 := lt_of_lt_of_le hu' (min_le_left _ _)
        have h2 := (abs_lt.mp h1).1
        linarith
      simp only [Set.mem_preimage, coneContract, hu'_pos, dif_pos]
      refine hsub s' hs' _ ?_
      have hdiff : (t'.1 : ℝ) * (u' : ℝ) - (t.1 : ℝ) * (u : ℝ) =
          ((t'.1 : ℝ) - (t.1 : ℝ)) * (u' : ℝ) + (t.1 : ℝ) * ((u' : ℝ) - (u : ℝ)) := by ring
      change |(t'.1 : ℝ) * (u' : ℝ) - (t.1 : ℝ) * (u : ℝ)| < ε
      rw [hdiff]
      have hδ3 : δ ≤ ε / 3 := min_le_right _ _
      have ht'3 : |(t'.1 : ℝ) - (t.1 : ℝ)| < ε / 3 := lt_of_lt_of_le ht' hδ3
      have hu'3 : |(u' : ℝ) - (u : ℝ)| < ε / 3 := lt_of_lt_of_le hu' hδ3
      have h1 : |((t'.1 : ℝ) - (t.1 : ℝ)) * (u' : ℝ)| ≤ |(t'.1 : ℝ) - (t.1 : ℝ)| := by
        rw [abs_mul, abs_of_nonneg u'.2.1]
        exact mul_le_of_le_one_right (abs_nonneg _) u'.2.2
      have h2 : |(t.1 : ℝ) * ((u' : ℝ) - (u : ℝ))| ≤ |(u' : ℝ) - (u : ℝ)| := by
        rw [abs_mul, abs_of_nonneg t.1.2.1]
        exact mul_le_of_le_one_left (abs_nonneg _) t.1.2.2
      have htri := abs_add_le (((t'.1 : ℝ) - (t.1 : ℝ)) * (u' : ℝ)) ((t.1 : ℝ) * ((u' : ℝ) - (u : ℝ)))
      linarith
    · simp only [Set.mem_preimage, coneContract, hu] at hz
      rcases hU.2 hz with ⟨ε, hε, hsub⟩
      have hu0 : (u : ℝ) = 0 := le_antisymm (not_lt.mp hu) u.2.1
      let W : Set unitInterval := {u' | (u' : ℝ) < ε}
      have hW_open : IsOpen W := isOpen_lt continuous_subtype_val continuous_const
      refine ⟨Set.univ, W, isOpen_univ, hW_open, trivial, by simp [W, hu0, hε], ?_⟩
      rintro ⟨z', u'⟩ ⟨_, hu'⟩
      cases z' with
      | none => exact hz
      | some p' =>
        rcases p' with ⟨s', t'⟩
        simp only [Set.mem_preimage, coneContract]
        by_cases hu'_pos : (0 : ℝ) < (u' : ℝ)
        · simp only [hu'_pos, dif_pos]
          refine hsub s' _ ?_
          have ht1 : (t'.1 : ℝ) ≤ 1 := t'.1.2.2
          have hu'0 : (0 : ℝ) ≤ (u' : ℝ) := u'.2.1
          have hu'lt : (u' : ℝ) < ε := hu'
          nlinarith
        · simp only [hu'_pos, dite_false]
          exact hz

private lemma cone_separation_witness :
    ∃ (E B : Type) (_ : TopologicalSpace E) (_ : TopologicalSpace B) (p : E → B),
      Continuous p ∧ Function.Bijective p ∧
      OMA.S_mo_313253.HasRLPCompactCofib p ∧ ¬ OMA.S_mo_313253.IsHurewiczFibration p := by
  refine ⟨ConeZ, ConeZ, kTop, coneTop, id, ?_, Function.bijective_id, ?_, ?_⟩
  · -- Continuous id : (ConeZ, kTop) → (ConeZ, coneTop)
    rw [@continuous_def ConeZ ConeZ kTop coneTop]
    intro U hU K _ _ _ g hg
    exact @IsOpen.preimage K ConeZ _ coneTop g hg U hU
  · -- HasRLPCompactCofib id
    intro A X _ _ _ _ _ _ i _ f g _ hg hcomm
    refine ⟨g, ?_, fun a => (hcomm a).symm, fun _ => rfl⟩
    rw [@continuous_def X ConeZ _ kTop]
    intro U hU
    exact hU X g hg
  · -- ¬ IsHurewiczFibration id
    intro hfib
    have hrlp := @hfib ConeZ coneTop
    have hf_cont : @Continuous ConeZ ConeZ coneTop kTop (fun _ => none) :=
      @continuous_const ConeZ ConeZ coneTop kTop none
    obtain ⟨H', hH'_cont, _, hH'_proj⟩ :=
      hrlp (fun _ => none) coneContract hf_cont continuous_coneContract (fun z => by
        cases z <;> simp [coneContract])
    have hid_cont : @Continuous ConeZ ConeZ coneTop kTop id := by
      have h1 : @Continuous ConeZ (ConeZ × unitInterval) coneTop
          (@instTopologicalSpaceProd ConeZ unitInterval coneTop _) (fun z => (z, (1 : unitInterval))) := by
        let _ : TopologicalSpace ConeZ := coneTop
        exact continuous_id.prodMk continuous_const
      have hcomp : @Continuous ConeZ ConeZ coneTop kTop (fun z => H' (z, (1 : unitInterval))) := by
        rw [@continuous_def ConeZ ConeZ coneTop kTop]
        intro U hU
        exact @IsOpen.preimage ConeZ (ConeZ × unitInterval) coneTop
          (@instTopologicalSpaceProd ConeZ unitInterval coneTop _) (fun z => (z, (1 : unitInterval))) h1
          (H' ⁻¹' U) (@IsOpen.preimage (ConeZ × unitInterval) ConeZ
            (@instTopologicalSpaceProd ConeZ unitInterval coneTop _) kTop H' hH'_cont U hU)
      refine @Continuous.congr ConeZ ConeZ coneTop kTop _ id hcomp (fun z => ?_)
      have hp := hH'_proj (z, 1)
      cases z with
      | none => simpa [coneContract] using hp
      | some p =>
        rcases p with ⟨s, t⟩
        have h1pos : (0 : ℝ) < ((1 : unitInterval) : ℝ) := by norm_num
        simp only [id, coneContract, h1pos, dif_pos] at hp
        rw [hp]
        congr 1
        refine Prod.ext rfl ?_
        ext
        simp
    -- Exhibit W open in kTop but not in coneTop
    let W : Set ConeZ := {z | ∃ s t, z = some (s, t) ∧ s 0 = false ∧ (1 / 2 : ℝ) < (t.1 : ℝ)}
    have hW_kopen : kTop.IsOpen W := by
      intro K _ _ _ g hg
      let K' : Set K := {k | ∃ s t, g k = some (s, t) ∧ (1 / 2 : ℝ) ≤ (t.1 : ℝ)}
      have hK'_closed : IsClosed K' := by
        rw [← isOpen_compl_iff]
        let U₀ : Set ConeZ := {none} ∪ {z | ∃ s t, z = some (s, t) ∧ (t.1 : ℝ) < 1 / 2}
        have hU₀_open : coneTop.IsOpen U₀ := by
          refine ⟨fun s t hst => ?_, fun _ => ⟨1 / 2, by norm_num, fun s t' ht' => Or.inr ⟨s, t', rfl, ht'⟩⟩⟩
          rcases hst with h | ⟨s', t', heq, htlt⟩
          · cases h
          · cases heq
            refine ⟨Set.univ, 1 / 2 - (t.1 : ℝ), Or.inr (by simp), by linarith, trivial,
              fun s'' _ t'' ht'' => Or.inr ⟨s'', t'', rfl, by have := (abs_lt.mp ht'').2; linarith⟩⟩
        have heq : K'ᶜ = g ⁻¹' U₀ := by
          ext k
          simp only [Set.mem_compl_iff, K', Set.mem_ofPred_eq, Set.mem_preimage, U₀, Set.mem_union,
            Set.mem_singleton_iff]
          cases hgk : g k with
          | none => simp
          | some p =>
            rcases p with ⟨s, t⟩
            constructor
            · intro h
              right
              refine ⟨s, t, rfl, ?_⟩
              by_contra hge
              exact h ⟨s, t, rfl, not_lt.mp hge⟩
            · rintro (h | ⟨s', t', heq, hlt⟩)
              · cases h
              · cases heq
                rintro ⟨s'', t'', heq2, hge⟩
                cases heq2
                linarith
        rw [heq]
        exact @IsOpen.preimage K ConeZ _ coneTop g hg U₀ hU₀_open
      have hK'_comp : IsCompact K' := hK'_closed.isCompact
      classical
      let π : K' → CantorS := fun k =>
        match g k.1 with
        | some (s, _) => s
        | none => fun _ => false
      have hπ_cont : @Continuous K' CantorS _ cocountableTop π := by
        rw [@continuous_def K' CantorS _ cocountableTop]
        intro O hO
        let UO : Set ConeZ := {z | ∃ s t, z = some (s, t) ∧ s ∈ O}
        have hUO_open : coneTop.IsOpen UO := by
          refine ⟨fun s t hst => ?_, fun h => by rcases h with ⟨_, _, h, _⟩; cases h⟩
          rcases hst with ⟨s', t', heq, hs'⟩
          cases heq
          exact ⟨O, 1, hO, zero_lt_one, hs', fun s'' hs'' t'' _ => ⟨s'', t'', rfl, hs''⟩⟩
        have hpre : π ⁻¹' O = Subtype.val ⁻¹' (g ⁻¹' UO) := by
          ext ⟨k, hk⟩
          rcases hk with ⟨s, t, hgk, _⟩
          simp only [Set.mem_preimage, π, hgk, UO, Set.mem_ofPred_eq]
          constructor
          · intro hs; exact ⟨s, t, rfl, hs⟩
          · rintro ⟨s', t', heq, hs'⟩; cases heq; exact hs'
        rw [hpre]
        exact (@IsOpen.preimage K ConeZ _ coneTop g hg UO hUO_open).preimage continuous_subtype_val
      have hF_comp : @IsCompact CantorS cocountableTop (π '' Set.univ) := by
        have : CompactSpace K' := isCompact_iff_compactSpace.mp hK'_comp
        exact @IsCompact.image K' CantorS _ cocountableTop Set.univ π isCompact_univ hπ_cont
      have hF_fin : (π '' Set.univ).Finite := cocountable_isCompact_finite _ hF_comp
      let F' : Set CantorS := {s ∈ π '' Set.univ | s 0 = true}
      have hF'_cnt : F'.Countable := (hF_fin.subset (fun _ hs => hs.1)).countable
      let W' : Set ConeZ := {z | ∃ s t, z = some (s, t) ∧ s ∉ F' ∧ (1 / 2 : ℝ) < (t.1 : ℝ)}
      have hW'_open : coneTop.IsOpen W' := by
        refine ⟨fun s t hst => ?_, fun h => by rcases h with ⟨_, _, h, _⟩; cases h⟩
        rcases hst with ⟨s', t', heq, hs', ht'⟩
        cases heq
        refine ⟨F'ᶜ, (t.1 : ℝ) - 1 / 2, Or.inr (by simpa using hF'_cnt), by linarith, hs',
          fun s'' hs'' t'' ht'' => ⟨s'', t'', rfl, hs'', by have := (abs_lt.mp ht'').1; linarith⟩⟩
      have hpre_eq : g ⁻¹' W = g ⁻¹' W' := by
        ext k
        simp only [Set.mem_preimage, W, W', Set.mem_ofPred_eq]
        constructor
        · rintro ⟨s, t, hgk, hs0, ht⟩
          refine ⟨s, t, hgk, fun hsF => ?_, ht⟩
          have : s 0 = true := hsF.2
          rw [hs0] at this
          exact Bool.noConfusion this
        · rintro ⟨s, t, hgk, hnotF, ht⟩
          refine ⟨s, t, hgk, ?_, ht⟩
          have hk' : k ∈ K' := ⟨s, t, hgk, ht.le⟩
          have hs_in : s ∈ π '' Set.univ := ⟨⟨k, hk'⟩, trivial, by simp [π, hgk]⟩
          cases h0 : s 0 with
          | false => rfl
          | true => exact (hnotF ⟨hs_in, h0⟩).elim
      rw [hpre_eq]
      exact @IsOpen.preimage K ConeZ _ coneTop g hg W' hW'_open
    have hW_copen : coneTop.IsOpen W :=
      @IsOpen.preimage ConeZ ConeZ coneTop kTop id hid_cont W hW_kopen
    let s₀ : CantorS := fun _ => false
    let t₀ : PosI := ⟨1, by norm_num⟩
    have hmem₀ : some (s₀, t₀) ∈ W := ⟨s₀, t₀, rfl, rfl, by norm_num [t₀]⟩
    rcases hW_copen.1 s₀ t₀ hmem₀ with ⟨O, ε, hO, hε, hs₀, hsub⟩
    rcases hO with rfl | hOc
    · exact hs₀
    · have hsub_compl : {s : CantorS | s 0 = true} ⊆ Oᶜ := by
        intro s hs hOmem
        have hw := hsub s hOmem t₀ (by simpa using hε)
        rcases hw with ⟨s', t', heq, hs'0, _⟩
        cases heq
        rw [hs] at hs'0
        exact Bool.noConfusion hs'0
      have hcnt_true : ({s : CantorS | s 0 = true}).Countable := hOc.mono hsub_compl
      have hbij : (fun s : CantorS => fun n => !(s n)) '' {s : CantorS | s 0 = true} =
          {s : CantorS | s 0 = false} := by
        ext s
        constructor
        · rintro ⟨s', hs', rfl⟩
          simp only [Set.mem_ofPred_eq] at hs' ⊢
          simp [hs']
        · intro hs
          simp only [Set.mem_ofPred_eq] at hs
          refine ⟨fun n => !(s n), ?_, ?_⟩
          · simp only [Set.mem_ofPred_eq, hs, Bool.not_false]
          ext n
          simp
      have hcnt_false : ({s : CantorS | s 0 = false}).Countable := by
        rw [← hbij]
        exact hcnt_true.image _
      exact not_countable_head_false hcnt_false

end NonHurewiczCounterexample

end OMA.P_mo_313253

open OMA.P_mo_313253 OMA.S_mo_313253 in
theorem OMA.solution : type_of% @OMA.S_mo_313253.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Acyclic Serre fibration
    intro E B _ _ p hp n
    have : CompactSpace (cubeBoundary n) := cubeBoundary_compact n
    exact hp (cubeBoundary n) (Fin n → unitInterval) Subtype.val (cubeBoundary_isCofibration n)
  · -- 2. Compact Hurewicz fibration
    intro E B _ _ p hp K _ _ _
    exact hp K (K × unitInterval) (fun k => (k, (0 : unitInterval))) (prod_zero_isCofibration K)
  · -- 3. Surjectivity
    intro E B _ _ p hp b
    obtain ⟨h, _, _, hproj⟩ := hp Empty Unit Empty.elim (empty_isCofibration Unit)
      Empty.elim (fun _ => b) continuous_of_discreteTopology continuous_const (fun a => Empty.elim a)
    exact ⟨h (), hproj ()⟩
  · -- 4. Fiberwise homotopy uniqueness on compact domains
    intro E B K _ _ _ _ _ p f₀ f₁ hp_cont hp hf₀ hf₁ hsame
    let f : K × Bool → E := fun q => if q.2 then f₁ q.1 else f₀ q.1
    have hf : Continuous f := by
      refine continuous_of_isClosed_union
        (C₁ := {q : K × Bool | q.2 = true}) (C₂ := {q : K × Bool | q.2 = false})
        (isClosed_eq continuous_snd continuous_const)
        (isClosed_eq continuous_snd continuous_const)
        (by ext ⟨_, b⟩; cases b <;> simp) ?_ ?_
      · exact (hf₁.comp continuous_fst).continuousOn.congr (fun q hq => by change q.2 = true at hq; simp [f, hq])
      · exact (hf₀.comp continuous_fst).continuousOn.congr (fun q hq => by change q.2 = false at hq; simp [f, hq])
    let g : K × unitInterval → B := fun q => p (f₀ q.1)
    have hg : Continuous g := (hp_cont.comp hf₀).comp continuous_fst
    obtain ⟨H, hH, hH_bdy, hH_proj⟩ :=
      hp (K × Bool) (K × unitInterval) (fun q => (q.1, if q.2 then 1 else 0))
        (prod_bool_isCofibration K) f g hf hg (fun ⟨k, b⟩ => by cases b <;> simp [f, g, hsame])
    refine ⟨H, hH, fun k => by simpa [f] using hH_bdy (k, false),
      fun k => by simpa [f] using hH_bdy (k, true), fun k t => hH_proj (k, t)⟩
  · -- 5. Global section over compact Hausdorff base
    intro E B _ _ _ _ p hp
    obtain ⟨s, hs, _, hproj⟩ := hp Empty B Empty.elim (empty_isCofibration B)
      Empty.elim id continuous_of_discreteTopology continuous_id (fun a => Empty.elim a)
    exact ⟨s, hs, hproj⟩
  · -- 6. Strict separation from Hurewicz fibrations
    exact cone_separation_witness
  · -- 7. Fibrant space is path-connected
    intro R _ hR
    obtain ⟨h0, _, _, _⟩ := hR Empty Unit Empty.elim (empty_isCofibration Unit)
      Empty.elim id continuous_of_discreteTopology continuous_id (fun a => Empty.elim a)
    refine ⟨⟨h0 ()⟩, fun x y => ?_⟩
    let f : Unit × Bool → R := fun q => if q.2 then y else x
    obtain ⟨H, hH, hH_bdy, _⟩ :=
      hR (Unit × Bool) (Unit × unitInterval) (fun q => (q.1, if q.2 then 1 else 0))
        (prod_bool_isCofibration Unit) f (fun _ => ())
        continuous_of_discreteTopology continuous_const (fun _ => rfl)
    exact ⟨⟨⟨fun t => H ((), t), hH.comp (continuous_const.prodMk continuous_id)⟩,
      by simpa [f] using hH_bdy ((), false), by simpa [f] using hH_bdy ((), true)⟩⟩
  · -- 8. Bool is not fibrant
    intro hB
    have hpc : PathConnectedSpace Bool := by
      refine ⟨⟨false⟩, fun x y => ?_⟩
      let f : Unit × Bool → Bool := fun q => if q.2 then y else x
      obtain ⟨H, hH, hH_bdy, _⟩ :=
        hB (Unit × Bool) (Unit × unitInterval) (fun q => (q.1, if q.2 then 1 else 0))
          (prod_bool_isCofibration Unit) f (fun _ => ())
          continuous_of_discreteTopology continuous_const (fun _ => rfl)
      exact ⟨⟨⟨fun t => H ((), t), hH.comp (continuous_const.prodMk continuous_id)⟩,
        by simpa [f] using hH_bdy ((), false), by simpa [f] using hH_bdy ((), true)⟩⟩
    obtain ⟨γ⟩ := hpc.joined false true
    have hclopen : IsClopen (γ ⁻¹' {false}) := (isClopen_discrete {false}).preimage γ.continuous
    have hne : (γ ⁻¹' {false}).Nonempty := ⟨0, γ.source⟩
    have huniv : γ ⁻¹' {false} = Set.univ := hclopen.eq_univ hne
    have h1 : (1 : unitInterval) ∈ γ ⁻¹' {false} := by rw [huniv]; trivial
    have hfalse : γ 1 = false := h1
    rw [γ.target] at hfalse
    exact Bool.noConfusion hfalse
  · -- 9. Closure under composition
    intro E₁ E₂ B _ _ _ p₁ p₂ hp₁_cont hp₁ hp₂ A X _ _ _ _ _ _ i hi f g hf hg hcomm
    obtain ⟨h₂, hh₂, hh₂_i, hh₂_p⟩ := hp₂ A X i hi (p₁ ∘ f) g (hp₁_cont.comp hf) hg hcomm
    obtain ⟨h₁, hh₁, hh₁_i, hh₁_p⟩ := hp₁ A X i hi f h₂ hf hh₂ (fun a => (hh₂_i a).symm)
    exact ⟨h₁, hh₁, hh₁_i, fun x => by rw [Function.comp_apply, hh₁_p x, hh₂_p x]⟩
  · -- 10. Closure under pullback
    intro E B B' _ _ _ p u hu hp A X _ _ _ _ _ _ i hi f g hf hg hcomm
    obtain ⟨hE, hhE, hhE_i, hhE_p⟩ := hp A X i hi (fun a => (f a).1.2) (u ∘ g)
      (continuous_snd.comp (continuous_subtype_val.comp hf)) (hu.comp hg)
      (fun a => by rw [← (f a).2]; exact congrArg u (hcomm a))
    refine ⟨fun x => ⟨(g x, hE x), (hhE_p x).symm⟩,
      Continuous.subtype_mk (hg.prodMk hhE) _, fun a => ?_, fun _ => rfl⟩
    ext
    · exact (hcomm a).symm
    · exact hhE_i a
  · -- 11. Closure under retracts
    intro E₁ B₁ E₂ B₂ _ _ _ _ p₁ p₂ sE rE sB rB hsE hrE hsB hre hrb hsq₁ hsq₂ hp₂
      A X _ _ _ _ _ _ i hi f g hf hg hcomm
    obtain ⟨h₂, hh₂, hh₂_i, hh₂_p⟩ := hp₂ A X i hi (sE ∘ f) (sB ∘ g)
      (hsE.comp hf) (hsB.comp hg) (fun a => by simp [hsq₁, hcomm a])
    refine ⟨rE ∘ h₂, hrE.comp hh₂, fun a => by simp [hh₂_i a, hre], fun x => ?_⟩
    simp [hsq₂, hh₂_p x, hrb]
