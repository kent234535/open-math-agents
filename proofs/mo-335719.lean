import OMAStatements.S_mo_335719

open OMA.S_mo_335719

namespace OMA.P_mo_335719

private lemma isSimple_iso {H : FiniteLengthHeart} {S S' : H.Obj}
    (hIso : H.Iso S S') (hS : IsSimple H S) : IsSimple H S' := by
  refine ⟨fun hZ => hS.1 (H.isZero_iso (H.iso_symm hIso) hZ), ?_⟩
  intro A C hSES
  exact hS.2 A C (H.ses_iso (H.iso_refl A) (H.iso_symm hIso) (H.iso_refl C) hSES)

private lemma compSeries_iso {H : FiniteLengthHeart} {M M' : H.Obj} {l : List H.Obj}
    (hIso : H.Iso M M') (hComp : CompSeries H M l) : CompSeries H M' l := by
  cases hComp with
  | nil hZ => exact CompSeries.nil (H.isZero_iso hIso hZ)
  | cons hS hSES hA =>
      exact CompSeries.cons hS (H.ses_iso (H.iso_refl _) hIso (H.iso_refl _) hSES) hA

private lemma isSimple_of_compSeries {H : FiniteLengthHeart} {M S : H.Obj} {l : List H.Obj}
    (hComp : CompSeries H M l) (hMem : List.Mem S l) : IsSimple H S := by
  induction hComp with
  | nil _ => cases hMem
  | cons hS _ _ ih =>
      cases hMem with
      | head => exact hS
      | tail _ hTail => exact ih hTail

private lemma isSimple_of_isIrredSubquotient {H : FiniteLengthHeart} {M S : H.Obj}
    (h : IsIrredSubquotient H M S) : IsSimple H S := by
  rcases h with ⟨l, hComp, S', hMem, hIso⟩
  exact isSimple_iso hIso (isSimple_of_compSeries hComp hMem)

private lemma isSimple_of_isPervSubquot {D : PerverseDerived} {K : D.DObj} {S : D.heart.Obj}
    (h : IsPervSubquot D K S) : IsSimple D.heart S := by
  rcases h with ⟨_, hSub⟩
  exact isSimple_of_isIrredSubquotient hSub

private lemma jStar_isSimple {DX DU : PerverseDerived} (R : OpenRestriction DX DU)
    {S : DX.heart.Obj} (hS : IsSimple DX.heart S) (hNotSupp : ¬ R.SupportedOnComplement S) :
    IsSimple DU.heart (R.jStar S) := by
  refine ⟨fun hZ => hNotSupp ((R.zero_iff_supp S).mp hZ), ?_⟩
  intro A' C' hSES'
  rcases R.lift_ses S A' C' hSES' with ⟨A, C, hSES, hIsoA, hIsoC⟩
  rcases hS.2 A C hSES with hZA | hZC
  · left
    exact DU.heart.isZero_iso hIsoA ((R.zero_iff_supp A).mpr (R.supp_of_zero A hZA))
  · right
    exact DU.heart.isZero_iso hIsoC ((R.zero_iff_supp C).mpr (R.supp_of_zero C hZC))

private lemma jStar_compSeries {DX DU : PerverseDerived} (R : OpenRestriction DX DU)
    {M : DX.heart.Obj} {l : List DX.heart.Obj} (hComp : CompSeries DX.heart M l) :
    ∃ l' : List DU.heart.Obj,
      CompSeries DU.heart (R.jStar M) l' ∧
      ∀ T : DU.heart.Obj,
        HasFactor DU.heart l' T ↔
        ∃ S, List.Mem S l ∧ ¬ R.SupportedOnComplement S ∧ DU.heart.Iso (R.jStar S) T := by
  induction hComp with
  | nil hZ =>
      refine ⟨[], CompSeries.nil ((R.zero_iff_supp _).mpr (R.supp_of_zero _ hZ)), ?_⟩
      intro T
      constructor
      · rintro ⟨T', hMem, _⟩; cases hMem
      · rintro ⟨S, hMem, _⟩; cases hMem
  | @cons A M S l hS hSES hA ih =>
      rcases ih with ⟨l', hComp', hFac⟩
      have hSES' : DU.heart.SES (R.jStar A) (R.jStar M) (R.jStar S) := R.exact hSES
      rcases Classical.em (R.SupportedOnComplement S) with hSupp | hNotSupp
      · have hZ : DU.heart.IsZero (R.jStar S) := (R.zero_iff_supp S).mpr hSupp
        have hIsoAM : DU.heart.Iso (R.jStar A) (R.jStar M) := DU.heart.ses_zero_right hSES' hZ
        refine ⟨l', compSeries_iso hIsoAM hComp', ?_⟩
        intro T
        rw [hFac T]
        constructor
        · rintro ⟨S', hMem, hNS, hIso⟩
          exact ⟨S', List.Mem.tail S hMem, hNS, hIso⟩
        · rintro ⟨S', hMem, hNS, hIso⟩
          cases hMem with
          | head => exact absurd hSupp hNS
          | tail _ hTail => exact ⟨S', hTail, hNS, hIso⟩
      · have hSimple' : IsSimple DU.heart (R.jStar S) := jStar_isSimple R hS hNotSupp
        refine ⟨R.jStar S :: l', CompSeries.cons hSimple' hSES' hComp', ?_⟩
        intro T
        constructor
        · rintro ⟨T', hMem, hIso⟩
          cases hMem with
          | head => exact ⟨S, List.Mem.head l, hNotSupp, hIso⟩
          | tail _ hTail =>
              rcases (hFac T).mp ⟨T', hTail, hIso⟩ with ⟨S', hMemS', hNS, hIso'⟩
              exact ⟨S', List.Mem.tail S hMemS', hNS, hIso'⟩
        · rintro ⟨S', hMem, hNS, hIso⟩
          cases hMem with
          | head => exact ⟨R.jStar S, List.Mem.head l', hIso⟩
          | tail _ hTail =>
              rcases (hFac T).mpr ⟨S', hTail, hNS, hIso⟩ with ⟨T', hMemT', hIso'⟩
              exact ⟨T', List.Mem.tail (R.jStar S) hMemT', hIso'⟩

private lemma F_isSimple {DE DEdual : PerverseDerived} (FT : FourierTransform DE DEdual)
    {S : DE.heart.Obj} (hS : IsSimple DE.heart S) : IsSimple DEdual.heart (FT.F S) := by
  refine ⟨?_, ?_⟩
  · intro hZ
    exact hS.1 (DE.heart.isZero_iso (FT.Finv_F S) (FT.Finv_zero _ hZ))
  · intro A' C' hSES'
    have hSES1 : DE.heart.SES (FT.Finv A') (FT.Finv (FT.F S)) (FT.Finv C') :=
      FT.Finv_exact hSES'
    have hSES2 : DE.heart.SES (FT.Finv A') S (FT.Finv C') :=
      DE.heart.ses_iso (DE.heart.iso_refl _) (FT.Finv_F S) (DE.heart.iso_refl _) hSES1
    rcases hS.2 (FT.Finv A') (FT.Finv C') hSES2 with hZA | hZC
    · left
      exact DEdual.heart.isZero_iso (FT.F_Finv A') (FT.F_zero _ hZA)
    · right
      exact DEdual.heart.isZero_iso (FT.F_Finv C') (FT.F_zero _ hZC)

private lemma F_compSeries {DE DEdual : PerverseDerived} (FT : FourierTransform DE DEdual)
    {M : DE.heart.Obj} {l : List DE.heart.Obj} (hComp : CompSeries DE.heart M l) :
    ∃ l' : List DEdual.heart.Obj,
      CompSeries DEdual.heart (FT.F M) l' ∧
      ∀ T : DEdual.heart.Obj,
        HasFactor DEdual.heart l' T ↔
        ∃ S, List.Mem S l ∧ DEdual.heart.Iso (FT.F S) T := by
  induction hComp with
  | nil hZ =>
      refine ⟨[], CompSeries.nil (FT.F_zero _ hZ), ?_⟩
      intro T
      constructor
      · rintro ⟨T', hMem, _⟩; cases hMem
      · rintro ⟨S, hMem, _⟩; cases hMem
  | @cons A M S l hS hSES hA ih =>
      rcases ih with ⟨l', hComp', hFac⟩
      have hSimple' : IsSimple DEdual.heart (FT.F S) := F_isSimple FT hS
      refine ⟨FT.F S :: l', CompSeries.cons hSimple' (FT.F_exact hSES) hComp', ?_⟩
      intro T
      constructor
      · rintro ⟨T', hMem, hIso⟩
        cases hMem with
        | head => exact ⟨S, List.Mem.head l, hIso⟩
        | tail _ hTail =>
            rcases (hFac T).mp ⟨T', hTail, hIso⟩ with ⟨S', hMemS', hIso'⟩
            exact ⟨S', List.Mem.tail S hMemS', hIso'⟩
      · rintro ⟨S', hMem, hIso⟩
        cases hMem with
        | head => exact ⟨FT.F S, List.Mem.head l', hIso⟩
        | tail _ hTail =>
            rcases (hFac T).mpr ⟨S', hTail, hIso⟩ with ⟨T', hMemT', hIso'⟩
            exact ⟨T', List.Mem.tail (FT.F S) hMemT', hIso'⟩

end OMA.P_mo_335719

theorem OMA.solution : type_of% @OMA.S_mo_335719.main := by
  constructor
  · intro DX DU R K
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro S _
      exact R.zero_iff_supp S
    · intro S hSub hNotSupp
      rcases hSub with ⟨k, l, hComp, S', hMem, hIso⟩
      rcases OMA.P_mo_335719.jStar_compSeries R hComp with ⟨l', hComp', hFac⟩
      have hCompU : CompSeries DU.heart (DU.pH k (R.jStarD K)) l' :=
        OMA.P_mo_335719.compSeries_iso (R.t_exact k K) hComp'
      have hNotSupp' : ¬ R.SupportedOnComplement S' := by
        intro hSupp'
        have hZ' : DU.heart.IsZero (R.jStar S') := (R.zero_iff_supp S').mpr hSupp'
        have hZ : DU.heart.IsZero (R.jStar S) := DU.heart.isZero_iso (R.map_iso hIso) hZ'
        exact hNotSupp ((R.zero_iff_supp S).mp hZ)
      have hHas : HasFactor DU.heart l' (R.jStar S) :=
        (hFac (R.jStar S)).mpr ⟨S', hMem, hNotSupp', R.map_iso hIso⟩
      exact ⟨k, l', hCompU, hHas⟩
    · intro T hSubT
      rcases hSubT with ⟨k, lU, hCompU, hHasT⟩
      rcases DX.finiteLength.1 (DX.pH k K) with ⟨lX, hCompX⟩
      rcases OMA.P_mo_335719.jStar_compSeries R hCompX with ⟨l', hComp', hFac⟩
      have hCompU' : CompSeries DU.heart (DU.pH k (R.jStarD K)) l' :=
        OMA.P_mo_335719.compSeries_iso (R.t_exact k K) hComp'
      have hHas' : HasFactor DU.heart l' T :=
        (DU.finiteLength.2 (DU.pH k (R.jStarD K)) lU l' hCompU hCompU' T).mp hHasT
      rcases (hFac T).mp hHas' with ⟨S, hMemS, hNotSuppS, hIsoT⟩
      exact ⟨S, ⟨k, lX, hCompX, S, hMemS, DX.heart.iso_refl S⟩, hNotSuppS, hIsoT⟩
    · intro S₁ S₂ hSub₁ hSub₂ hNS₁ hNS₂
      constructor
      · intro hIsoU
        exact R.ic_unique S₁ S₂
          (OMA.P_mo_335719.isSimple_of_isPervSubquot hSub₁)
          (OMA.P_mo_335719.isSimple_of_isPervSubquot hSub₂)
          hNS₁ hNS₂ hIsoU
      · intro hIsoX
        exact R.map_iso hIsoX
  · intro DE DEdual FT K
    refine ⟨?_, ?_, ?_⟩
    · intro S hSub
      rcases hSub with ⟨k, l, hComp, S', hMem, hIso⟩
      rcases OMA.P_mo_335719.F_compSeries FT hComp with ⟨l', hComp', hFac⟩
      have hCompF : CompSeries DEdual.heart (DEdual.pH k (FT.F_D K)) l' :=
        OMA.P_mo_335719.compSeries_iso (FT.t_exact k K) hComp'
      have hHas : HasFactor DEdual.heart l' (FT.F S) :=
        (hFac (FT.F S)).mpr ⟨S', hMem, FT.F_iso hIso⟩
      exact ⟨k, l', hCompF, hHas⟩
    · intro T hSubT
      rcases hSubT with ⟨k, lF, hCompF, hHasT⟩
      rcases DE.finiteLength.1 (DE.pH k K) with ⟨lE, hCompE⟩
      rcases OMA.P_mo_335719.F_compSeries FT hCompE with ⟨l', hComp', hFac⟩
      have hCompF' : CompSeries DEdual.heart (DEdual.pH k (FT.F_D K)) l' :=
        OMA.P_mo_335719.compSeries_iso (FT.t_exact k K) hComp'
      have hHas' : HasFactor DEdual.heart l' T :=
        (DEdual.finiteLength.2 (DEdual.pH k (FT.F_D K)) lF l' hCompF hCompF' T).mp hHasT
      rcases (hFac T).mp hHas' with ⟨S, hMemS, hIsoT⟩
      exact ⟨S, ⟨k, lE, hCompE, S, hMemS, DE.heart.iso_refl S⟩, hIsoT⟩
    · intro S₁ S₂ _ _
      constructor
      · intro hIsoF
        have h1 : DE.heart.Iso (FT.Finv (FT.F S₁)) (FT.Finv (FT.F S₂)) := FT.Finv_iso hIsoF
        exact DE.heart.iso_trans (DE.heart.iso_symm (FT.Finv_F S₁))
          (DE.heart.iso_trans h1 (FT.Finv_F S₂))
      · intro hIsoE
        exact FT.F_iso hIsoE
