import OMAStatements.S_mo_498222

open OMA.S_mo_498222

namespace OMA.P_mo_498222

private def Compat (P : ForcingPoset) (p q : P.Carrier) : Prop :=
  ∃ r : P.Carrier, P.le r p ∧ P.le r q

private theorem filter_compat {P : ForcingPoset} {G : P.Carrier → Prop}
    (hF : IsFilter P G) {p q : P.Carrier} (hp : G p) (hq : G q) :
    Compat P p q := by
  rcases hF.2.2 p q hp hq with ⟨r, _, hrp, hrq⟩
  exact ⟨r, hrp, hrq⟩

private theorem slice_dense (iter : TwoStepIteration) (D : iter.R.Carrier → Prop)
    (G : iter.P.Carrier → Prop)
    (hD_dense : IsDense iter.R D)
    (hG : IsGeneric iter.P G) :
    IsDense (quotientPoset iter G) (sliceSet iter G D) := by
  intro r₀
  let E : iter.P.Carrier → Prop := fun p =>
    (∃ d : iter.R.Carrier, D d ∧ iter.R.le d r₀.val ∧ iter.P.le p (iter.π d)) ∨
    ¬ Compat iter.P p (iter.π r₀.val)
  have hE_dense : IsDense iter.P E := by
    intro p₀
    by_cases hc : Compat iter.P p₀ (iter.π r₀.val)
    · rcases hc with ⟨q, hqp₀, hqr₀⟩
      let r₁ := iter.restrict q r₀.val hqr₀
      rcases hD_dense r₁ with ⟨d, hdD, hdr₁⟩
      have hdr₀ : iter.R.le d r₀.val :=
        iter.R.le_trans hdr₁ (iter.restrict_le q r₀.val hqr₀)
      have hpid_q : iter.P.le (iter.π d) q := by
        have h1 := iter.π_mono hdr₁
        rw [iter.π_restrict q r₀.val hqr₀] at h1
        exact h1
      exact ⟨iter.π d, Or.inl ⟨d, hdD, hdr₀, iter.P.le_refl _⟩, iter.P.le_trans hpid_q hqp₀⟩
    · exact ⟨p₀, Or.inr hc, iter.P.le_refl p₀⟩
  rcases hG.2 E hE_dense with ⟨p, hpG, hpE⟩
  rcases hpE with ⟨d, hdD, hdr₀, hppid⟩ | hnc
  · have hGpid : G (iter.π d) := hG.1.2.1 p (iter.π d) hpG hppid
    exact ⟨⟨d, hGpid⟩, hdD, hdr₀⟩
  · exact False.elim (hnc (filter_compat hG.1 hpG r₀.property))

private theorem build_desc_chain (P : ForcingPoset) (W : WellOrder)
    (hP : IsHereditarilyClosed P W)
    (p₀ : P.Carrier) (target : W.Idx → P.Carrier)
    (hcompat : ∀ p : P.Carrier, P.le p p₀ → ∀ i : W.Idx, Compat P p (target i)) :
    ∃ g : W.Idx → P.Carrier,
      (∀ i : W.Idx, P.le (g i) p₀) ∧
      (∀ i : W.Idx, P.le (g i) (target i)) ∧
      (∀ i j : W.Idx, W.lt i j → P.le (g j) (g i)) := by
  let step : ∀ i : W.Idx, (∀ j : W.Idx, W.lt j i → P.Carrier) → P.Carrier :=
    fun i rec =>
      let hasLB : Prop := ∃ u : P.Carrier, P.le u p₀ ∧ ∀ j (h : W.lt j i), P.le u (rec j h)
      @dite P.Carrier hasLB (Classical.propDecidable hasLB)
        (fun h =>
          let u := Classical.choose h
          let hu := Classical.choose_spec h
          Classical.choose (hcompat u hu.1 i))
        (fun _ => p₀)
  let g : W.Idx → P.Carrier := W.wf.fix step
  have hmain : ∀ i : W.Idx,
      P.le (g i) p₀ ∧ P.le (g i) (target i) ∧ ∀ j : W.Idx, W.lt j i → P.le (g i) (g j) := by
    intro i
    refine W.wf.induction (C := fun i =>
      P.le (g i) p₀ ∧ P.le (g i) (target i) ∧ ∀ j : W.Idx, W.lt j i → P.le (g i) (g j)) i ?_
    intro x ih
    have h_hasLB : ∃ u : P.Carrier, P.le u p₀ ∧ ∀ j (h : W.lt j x), P.le u (g j) := by
      by_cases hne : ∃ j : W.Idx, W.lt j x
      · rcases hne with ⟨j₀, hj₀⟩
        let f : (initSeg W x).Idx → P.Carrier := fun a => g a.val
        have hf : IsDescChain P (fun _ => True) (initSeg W x) f := by
          refine ⟨fun _ => trivial, ?_⟩
          intro a b hab
          exact (ih b.val b.property).2.2 a.val hab
        rcases hP.2 x f hf with ⟨u, _, hu_le⟩
        have hup₀ : P.le u p₀ :=
          P.le_trans (hu_le ⟨j₀, hj₀⟩) (ih j₀ hj₀).1
        exact ⟨u, hup₀, fun j hj => hu_le ⟨j, hj⟩⟩
      · exact ⟨p₀, P.le_refl p₀, fun j hj => False.elim (hne ⟨j, hj⟩)⟩
    have hg_eq : g x = step x (fun j _ => g j) := WellFounded.fix_eq W.wf step x
    rw [hg_eq]
    dsimp only [step]
    rw [dif_pos h_hasLB]
    let u := Classical.choose h_hasLB
    have hu : P.le u p₀ ∧ ∀ j (h : W.lt j x), P.le u (g j) := Classical.choose_spec h_hasLB
    have hq : P.le (Classical.choose (hcompat u hu.1 x)) u ∧
        P.le (Classical.choose (hcompat u hu.1 x)) (target x) :=
      Classical.choose_spec (hcompat u hu.1 x)
    refine ⟨P.le_trans hq.1 hu.1, hq.2, ?_⟩
    intro j hj
    exact P.le_trans hq.1 (hu.2 j hj)
  exact ⟨g, fun i => (hmain i).1, fun i => (hmain i).2.1, fun i j hij => (hmain j).2.2 i hij⟩

private theorem generic_closed (P : ForcingPoset) (G : P.Carrier → Prop) (W : WellOrder)
    (hG : IsGeneric P G) (hP : IsHereditarilyClosed P W) :
    IsClosedFor P G W := by
  intro f hf
  let E : P.Carrier → Prop := fun p =>
    (∀ i : W.Idx, P.le p (f i)) ∨ (∃ i : W.Idx, ¬ Compat P p (f i))
  have hE_dense : IsDense P E := by
    intro p₀
    by_cases hbad : ∃ p : P.Carrier, P.le p p₀ ∧ ∃ i : W.Idx, ¬ Compat P p (f i)
    · rcases hbad with ⟨p, hpp₀, hi⟩
      exact ⟨p, Or.inr hi, hpp₀⟩
    · have hcompat : ∀ p : P.Carrier, P.le p p₀ → ∀ i : W.Idx, Compat P p (f i) :=
        fun p hpp₀ i => Classical.byContradiction fun hnc => hbad ⟨p, hpp₀, i, hnc⟩
      by_cases hne : Nonempty W.Idx
      · rcases hne with ⟨i₀⟩
        rcases build_desc_chain P W hP p₀ f hcompat with ⟨g, hg_p₀, hg_f, hg_desc⟩
        rcases hP.1 g ⟨fun _ => trivial, hg_desc⟩ with ⟨b, _, hb_le⟩
        have hbp₀ : P.le b p₀ := P.le_trans (hb_le i₀) (hg_p₀ i₀)
        have hbf : ∀ i : W.Idx, P.le b (f i) := fun i => P.le_trans (hb_le i) (hg_f i)
        exact ⟨b, Or.inl hbf, hbp₀⟩
      · exact ⟨p₀, Or.inl (fun i => False.elim (hne ⟨i⟩)), P.le_refl p₀⟩
  rcases hG.2 E hE_dense with ⟨p, hpG, hpE⟩
  rcases hpE with hpf | ⟨i, hnc⟩
  · exact ⟨p, hpG, hpf⟩
  · exact False.elim (hnc (filter_compat hG.1 hpG (hf.1 i)))

private theorem slice_closed (iter : TwoStepIteration) (D : iter.R.Carrier → Prop)
    (G : iter.P.Carrier → Prop) (W : WellOrder)
    (hD_dense : IsDense iter.R D)
    (hG : IsGeneric iter.P G)
    (hP : IsHereditarilyClosed iter.P W)
    (hD_closed : IsClosedFor iter.R D W)
    (hD_open : IsPOpen iter D) :
    IsClosedFor (quotientPoset iter G) (sliceSet iter G D) W := by
  intro d hd
  let E : iter.P.Carrier → Prop := fun p =>
    (∃ b : iter.R.Carrier, D b ∧ (∀ i : W.Idx, iter.R.le b (d i).val) ∧ iter.P.le p (iter.π b)) ∨
    (∃ i : W.Idx, ¬ Compat iter.P p (iter.π (d i).val))
  have hE_dense : IsDense iter.P E := by
    intro p₀
    by_cases hbad :
        ∃ p : iter.P.Carrier, iter.P.le p p₀ ∧ ∃ i : W.Idx, ¬ Compat iter.P p (iter.π (d i).val)
    · rcases hbad with ⟨p, hpp₀, hi⟩
      exact ⟨p, Or.inr hi, hpp₀⟩
    · have hcompat :
          ∀ p : iter.P.Carrier, iter.P.le p p₀ → ∀ i : W.Idx, Compat iter.P p (iter.π (d i).val) :=
        fun p hpp₀ i => Classical.byContradiction fun hnc => hbad ⟨p, hpp₀, i, hnc⟩
      by_cases hne : Nonempty W.Idx
      · rcases hne with ⟨i₀⟩
        rcases build_desc_chain iter.P W hP p₀ (fun i => iter.π (d i).val) hcompat with
          ⟨g, hg_p₀, hg_pi, hg_desc⟩
        let e : W.Idx → iter.R.Carrier := fun i => iter.restrict (g i) (d i).val (hg_pi i)
        have he_chain : IsDescChain iter.R D W e := by
          refine ⟨?_, ?_⟩
          · intro i
            exact hD_open (d i).val (g i) (hg_pi i) (hd.1 i)
          · intro i j hij
            exact iter.restrict_mono (hg_pi j) (hg_pi i) (hg_desc i j hij) (hd.2 i j hij)
        rcases hD_closed e he_chain with ⟨b, hbD, hb_le⟩
        have hb_d : ∀ i : W.Idx, iter.R.le b (d i).val := fun i =>
          iter.R.le_trans (hb_le i) (iter.restrict_le (g i) (d i).val (hg_pi i))
        have hpib_g : iter.P.le (iter.π b) (g i₀) := by
          have h1 := iter.π_mono (hb_le i₀)
          rw [iter.π_restrict (g i₀) (d i₀).val (hg_pi i₀)] at h1
          exact h1
        have hpib_p₀ : iter.P.le (iter.π b) p₀ := iter.P.le_trans hpib_g (hg_p₀ i₀)
        exact ⟨iter.π b, Or.inl ⟨b, hbD, hb_d, iter.P.le_refl _⟩, hpib_p₀⟩
      · rcases iter.π_surj_below p₀ with ⟨r₀, hr₀⟩
        rcases hD_dense r₀ with ⟨b, hbD, hbr₀⟩
        have hpib_p₀ : iter.P.le (iter.π b) p₀ := iter.P.le_trans (iter.π_mono hbr₀) hr₀
        exact ⟨iter.π b, Or.inl ⟨b, hbD, fun i => False.elim (hne ⟨i⟩), iter.P.le_refl _⟩, hpib_p₀⟩
  rcases hG.2 E hE_dense with ⟨p, hpG, hpE⟩
  rcases hpE with ⟨b, hbD, hb_d, hppib⟩ | ⟨i, hnc⟩
  · have hGpib : G (iter.π b) := hG.1.2.1 p (iter.π b) hpG hppib
    exact ⟨⟨b, hGpib⟩, hbD, hb_d⟩
  · exact False.elim (hnc (filter_compat hG.1 hpG (d i).property))

end OMA.P_mo_498222

theorem OMA.solution : type_of% @OMA.S_mo_498222.main := by
  intro iter D G W hD_dense hG
  refine ⟨OMA.P_mo_498222.slice_dense iter D G hD_dense hG, ?_, ?_⟩
  · intro hP
    exact OMA.P_mo_498222.generic_closed iter.P G W hG hP
  · intro hP hD_closed hD_open
    exact OMA.P_mo_498222.slice_closed iter D G W hD_dense hG hP hD_closed hD_open
