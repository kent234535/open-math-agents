import OMAStatements.S_mo_421860

/-!
# Proof of MO 421860 — When Is the Category of Connective Objects a Topos?

We prove all three parts of `OMA.S_mo_421860.main`:
1. **Topos Collapse Characterization**: For any pointed category `C` with shift
   autoequivalence `S` and $t$-structure `T`, the connective subcategory
   $\mathcal{C}_{\ge 0}$ is pointed, and each of `HasUniversalInitial`,
   `HasStrictInitial`, and `IsCartesianClosed` holds for $\mathcal{C}_{\ge 0}$
   if and only if $\mathcal{C}_{\ge 0}$ is trivial.
2. **Prestable Structure & Sequential Colimits**: Suspension `S` restricts to a
   fully faithful endofunctor on $\mathcal{C}_{\ge 0}$; $\mathcal{C}_{\ge 0}$ is
   closed under sequential colimits in `C`; and if `T` is compatible with
   sequential colimits, then $\tau_{\le -1}$-truncation preserves sequential colimits.
3. **Concrete Nontrivial Grothendieck Prestable Witness**: We construct the
   category `GrVectF2` of $\mathbb{Z}$-graded $\mathbb{F}_2$-vector spaces
   (modeling $D(\mathbb{F}_2)$) with its canonical Postnikov $t$-structure, prove
   that its connective subcategory is nontrivial (hence not a topos), construct
   all sequential colimits explicitly via quotients, prove compatibility with
   sequential colimits, and prove that sequential colimits in the connective
   subcategory preserve pullbacks.
-/

namespace OMA.S_mo_421860

-- ============================================================================
-- Section 1: Basic Categorical Helpers & Topos Collapse for Pointed Categories
-- ============================================================================

private def isoSymm {C : Cat} {X Y : C.Obj} (e : Iso C X Y) : Iso C Y X where
  hom := e.inv
  inv := e.hom
  inv_hom := e.hom_inv
  hom_inv := e.inv_hom

private def isoTrans {C : Cat} {X Y Z : C.Obj}
    (e₁ : Iso C X Y) (e₂ : Iso C Y Z) : Iso C X Z where
  hom := C.comp e₂.hom e₁.hom
  inv := C.comp e₁.inv e₂.inv
  inv_hom := by
    rw [C.comp_assoc, ← C.comp_assoc e₂.inv, e₂.inv_hom, C.id_comp, e₁.inv_hom]
  hom_inv := by
    rw [C.comp_assoc, ← C.comp_assoc e₁.hom, e₁.hom_inv, C.id_comp, e₂.hom_inv]

private theorem isInitial_of_iso {C : Cat} {I J : C.Obj}
    (hI : IsInitial C I) (e : Iso C I J) : IsInitial C J := by
  intro X
  obtain ⟨f, hf⟩ := hI X
  refine ⟨C.comp f e.inv, ?_⟩
  intro g
  have h1 : C.comp g e.hom = f := hf (C.comp g e.hom)
  calc
    g = C.comp g (C.id J) := (C.comp_id g).symm
    _ = C.comp g (C.comp e.hom e.inv) := by rw [e.hom_inv]
    _ = C.comp (C.comp g e.hom) e.inv := (C.comp_assoc g e.hom e.inv).symm
    _ = C.comp f e.inv := by rw [h1]

private theorem isTerminal_of_iso {C : Cat} {T S : C.Obj}
    (hT : IsTerminal C T) (e : Iso C T S) : IsTerminal C S := by
  intro X
  obtain ⟨f, hf⟩ := hT X
  refine ⟨C.comp e.hom f, ?_⟩
  intro g
  have h1 : C.comp e.inv g = f := hf (C.comp e.inv g)
  calc
    g = C.comp (C.id S) g := (C.id_comp g).symm
    _ = C.comp (C.comp e.hom e.inv) g := by rw [e.hom_inv]
    _ = C.comp e.hom (C.comp e.inv g) := C.comp_assoc e.hom e.inv g
    _ = C.comp e.hom f := by rw [h1]

private theorem isIso_of_initial_both {C : Cat} {I J : C.Obj}
    (hI : IsInitial C I) (hJ : IsInitial C J) (f : C.Hom I J) : IsIso f := by
  obtain ⟨g, _⟩ := hJ I
  refine ⟨g, ?_, ?_⟩
  · obtain ⟨u, hu⟩ := hI I
    rw [hu (C.comp g f), hu (C.id I)]
  · obtain ⟨u, hu⟩ := hJ J
    rw [hu (C.comp f g), hu (C.id J)]

private theorem hasStrictInitial_of_hasUniversalInitial {C : Cat}
    (hU : HasUniversalInitial C) : HasStrictInitial C := by
  obtain ⟨I, hI, hPB⟩ := hU
  refine ⟨I, hI, ?_⟩
  intro X f
  have pb : IsPullback (C.id X) f f (C.id I) := by
    refine ⟨?_, ?_⟩
    · rw [C.comp_id, C.id_comp]
    · intro W u v huv
      refine ⟨u, C.id_comp u, ?_, ?_⟩
      · rw [C.id_comp] at huv
        exact huv
      · intro h' h1 _
        rw [C.id_comp] at h1
        exact h1
  have hX : IsInitial C X := hPB X I X f (C.id I) (C.id X) f pb
  exact isIso_of_initial_both hX hI f

private theorem isTrivialCat_of_pointed_strictInitial {C : Cat}
    (hP : IsPointed C) (hS : HasStrictInitial C) : IsTrivialCat C := by
  obtain ⟨Z, hZ_init, hZ_term⟩ := hP
  obtain ⟨I, hI, hStrict⟩ := hS
  have all_init : ∀ X : C.Obj, IsInitial C X := by
    intro X
    obtain ⟨tX, _⟩ := hZ_term X
    obtain ⟨fZI, _⟩ := hZ_init I
    let f : C.Hom X I := C.comp fZI tX
    obtain ⟨g, hgf, hfg⟩ := hStrict X f
    exact isInitial_of_iso hI ⟨g, f, hfg, hgf⟩
  refine ⟨⟨Z, trivial⟩, ?_⟩
  intro X Y
  obtain ⟨f, hf⟩ := all_init X Y
  exact ⟨f, isIso_of_initial_both (all_init X) (all_init Y) f, hf⟩

private theorem isTrivialCat_of_pointed_cartesianClosed {C : Cat}
    (hP : IsPointed C) (hCC : IsCartesianClosed C) : IsTrivialCat C := by
  obtain ⟨Z, hZ_init, hZ_term⟩ := hP
  obtain ⟨hProd, hExp⟩ := hCC
  have hStrict : HasStrictInitial C := by
    refine ⟨Z, hZ_init, ?_⟩
    intro X f
    obtain ⟨P, π₁, π₂, hP_prod⟩ := hProd Z X
    have hP_init : IsInitial C P := by
      intro Y
      obtain ⟨E, EX, e₁, e₂, ev, hEX_prod, hExp_univ⟩ := hExp X Y
      obtain ⟨g₀, hg₀_uniq⟩ := hZ_init E
      obtain ⟨pair₀, hp₁, hp₂, _⟩ :=
        hEX_prod P (C.comp g₀ π₁) π₂
      refine ⟨C.comp ev pair₀, ?_⟩
      intro h
      obtain ⟨g, hg_eval, _⟩ := hExp_univ Z P π₁ π₂ h hP_prod
      have hg_eq : g = g₀ := hg₀_uniq g
      subst hg_eq
      exact (hg_eval pair₀ hp₁ hp₂).symm
    obtain ⟨fromZ, _⟩ := hZ_init X
    obtain ⟨δ, hδ₁, hδ₂, _⟩ := hP_prod X f (C.id X)
    have hπ₂_eq : π₂ = C.comp fromZ π₁ := by
      obtain ⟨u, hu⟩ := hP_init X
      rw [hu π₂, hu (C.comp fromZ π₁)]
    refine ⟨fromZ, ?_, ?_⟩
    · calc
        C.comp fromZ f = C.comp fromZ (C.comp π₁ δ) := by rw [hδ₁]
        _ = C.comp (C.comp fromZ π₁) δ := (C.comp_assoc fromZ π₁ δ).symm
        _ = C.comp π₂ δ := by rw [← hπ₂_eq]
        _ = C.id X := hδ₂
    · obtain ⟨u, hu⟩ := hZ_init Z
      rw [hu (C.comp f fromZ), hu (C.id Z)]
  exact isTrivialCat_of_pointed_strictInitial ⟨Z, hZ_init, hZ_term⟩ hStrict

private theorem trivial_implies_topos_axioms {C : Cat} (hT : IsTrivialCat C) :
    HasUniversalInitial C ∧ HasStrictInitial C ∧ IsCartesianClosed C := by
  obtain ⟨⟨Z, _⟩, hU⟩ := hT
  have hInit : ∀ X : C.Obj, IsInitial C X := by
    intro X Y
    obtain ⟨f, _, hf⟩ := hU X Y
    exact ⟨f, hf⟩
  have hStrict : HasStrictInitial C := by
    refine ⟨Z, hInit Z, ?_⟩
    intro X f
    obtain ⟨f', hf'_iso, hf'_uniq⟩ := hU X Z
    rw [hf'_uniq f]
    exact hf'_iso
  have hUniv : HasUniversalInitial C := by
    refine ⟨Z, hInit Z, ?_⟩
    intro X Y P _ _ _ _ _
    exact hInit P
  have hProd : ∀ X Y : C.Obj,
      ∃ (P : C.Obj) (π₁ : C.Hom P X) (π₂ : C.Hom P Y), IsBinaryProduct π₁ π₂ := by
    intro X Y
    obtain ⟨π₁, _, _⟩ := hU Z X
    obtain ⟨π₂, _, _⟩ := hU Z Y
    refine ⟨Z, π₁, π₂, ?_⟩
    intro W u v
    obtain ⟨h, _, hh_uniq⟩ := hU W Z
    refine ⟨h, ?_, ?_, fun h' _ _ => hh_uniq h'⟩
    · obtain ⟨a, _, ha⟩ := hU W X
      rw [ha (C.comp π₁ h), ha u]
    · obtain ⟨a, _, ha⟩ := hU W Y
      rw [ha (C.comp π₂ h), ha v]
  have hCC : IsCartesianClosed C := by
    refine ⟨hProd, ?_⟩
    intro X Y
    obtain ⟨π₁, _, _⟩ := hU Z Z
    obtain ⟨π₂, _, _⟩ := hU Z X
    obtain ⟨ev, _, _⟩ := hU Z Y
    have hZ_prod : IsBinaryProduct π₁ π₂ := by
      intro W u v
      obtain ⟨h, _, hh_uniq⟩ := hU W Z
      refine ⟨h, ?_, ?_, fun h' _ _ => hh_uniq h'⟩
      · obtain ⟨a, _, ha⟩ := hU W Z
        rw [ha (C.comp π₁ h), ha u]
      · obtain ⟨a, _, ha⟩ := hU W X
        rw [ha (C.comp π₂ h), ha v]
    refine ⟨Z, Z, π₁, π₂, ev, hZ_prod, ?_⟩
    intro A AX q₁ q₂ f _
    obtain ⟨g, _, hg_uniq⟩ := hU A Z
    refine ⟨g, ?_, fun g' _ => hg_uniq g'⟩
    intro pair _ _
    obtain ⟨a, _, ha⟩ := hU AX Y
    rw [ha (C.comp ev pair), ha f]
  exact ⟨hUniv, hStrict, hCC⟩

private theorem connective_isPointed {C : PointedCat} {S : AutoEquiv C.toCat}
    (T : TStructure C S) : IsPointed (ConnectiveCat T) := by
  refine ⟨⟨C.zero, T.zero_conn⟩, ?_, ?_⟩
  · intro X
    exact ⟨C.fromZero X.1, fun g => C.fromZero_uniq g⟩
  · intro X
    exact ⟨C.toZero X.1, fun g => C.toZero_uniq g⟩

private theorem part1_topos_collapse (C : PointedCat) (S : AutoEquiv C.toCat)
    (T : TStructure C S) :
    IsPointed (ConnectiveCat T) ∧
    (HasUniversalInitial (ConnectiveCat T) ↔ IsTrivialCat (ConnectiveCat T)) ∧
    (HasStrictInitial (ConnectiveCat T) ↔ IsTrivialCat (ConnectiveCat T)) ∧
    (IsCartesianClosed (ConnectiveCat T) ↔ IsTrivialCat (ConnectiveCat T)) := by
  have hP := connective_isPointed T
  refine ⟨hP, ?_, ?_, ?_⟩
  · exact ⟨fun h => isTrivialCat_of_pointed_strictInitial hP
      (hasStrictInitial_of_hasUniversalInitial h),
      fun h => (trivial_implies_topos_axioms h).1⟩
  · exact ⟨fun h => isTrivialCat_of_pointed_strictInitial hP h,
      fun h => (trivial_implies_topos_axioms h).2.1⟩
  · exact ⟨fun h => isTrivialCat_of_pointed_cartesianClosed hP h,
      fun h => (trivial_implies_topos_axioms h).2.2⟩

-- ============================================================================
-- Section 2: Prestable Structure & Sequential Colimit Compatibility
-- ============================================================================

private theorem autoEquiv_mapF_faithful {C : Cat} (S : AutoEquiv C)
    {X Y : C.Obj} (f g : C.Hom X Y) (h : S.mapF f = S.mapF g) : f = g := by
  have h1 : C.comp (S.unit Y).hom f = C.comp (S.unit Y).hom g := by
    rw [S.unit_nat f, S.unit_nat g, h]
  calc
    f = C.comp (C.id Y) f := (C.id_comp f).symm
    _ = C.comp (C.comp (S.unit Y).inv (S.unit Y).hom) f := by rw [(S.unit Y).inv_hom]
    _ = C.comp (S.unit Y).inv (C.comp (S.unit Y).hom f) := C.comp_assoc _ _ _
    _ = C.comp (S.unit Y).inv (C.comp (S.unit Y).hom g) := by rw [h1]
    _ = C.comp (C.comp (S.unit Y).inv (S.unit Y).hom) g := (C.comp_assoc _ _ _).symm
    _ = C.comp (C.id Y) g := by rw [(S.unit Y).inv_hom]
    _ = g := C.id_comp g

private theorem autoEquiv_mapG_faithful {C : Cat} (S : AutoEquiv C)
    {X Y : C.Obj} (f g : C.Hom X Y) (h : S.mapG f = S.mapG g) : f = g := by
  have h1 : C.comp f (S.counit X).hom = C.comp g (S.counit X).hom := by
    rw [S.counit_nat f, S.counit_nat g, h]
  calc
    f = C.comp f (C.id X) := (C.comp_id f).symm
    _ = C.comp f (C.comp (S.counit X).hom (S.counit X).inv) := by rw [(S.counit X).hom_inv]
    _ = C.comp (C.comp f (S.counit X).hom) (S.counit X).inv := (C.comp_assoc _ _ _).symm
    _ = C.comp (C.comp g (S.counit X).hom) (S.counit X).inv := by rw [h1]
    _ = C.comp g (C.comp (S.counit X).hom (S.counit X).inv) := C.comp_assoc _ _ _
    _ = C.comp g (C.id X) := by rw [(S.counit X).hom_inv]
    _ = g := C.comp_id g

private theorem autoEquiv_mapF_full {C : Cat} (S : AutoEquiv C)
    {X Y : C.Obj} (h : C.Hom (S.F X) (S.F Y)) :
    ∃ f : C.Hom X Y, S.mapF f = h := by
  let f : C.Hom X Y := C.comp (S.unit Y).inv (C.comp (S.mapG h) (S.unit X).hom)
  refine ⟨f, ?_⟩
  apply autoEquiv_mapG_faithful S
  have h1 : C.comp (S.mapG (S.mapF f)) (S.unit X).hom =
      C.comp (S.mapG h) (S.unit X).hom := by
    rw [← S.unit_nat f]
    dsimp only [f]
    rw [← C.comp_assoc, (S.unit Y).hom_inv, C.id_comp]
  calc
    S.mapG (S.mapF f) = C.comp (S.mapG (S.mapF f)) (C.id (S.G (S.F X))) :=
      (C.comp_id _).symm
    _ = C.comp (S.mapG (S.mapF f)) (C.comp (S.unit X).hom (S.unit X).inv) := by
      rw [(S.unit X).hom_inv]
    _ = C.comp (C.comp (S.mapG (S.mapF f)) (S.unit X).hom) (S.unit X).inv :=
      (C.comp_assoc _ _ _).symm
    _ = C.comp (C.comp (S.mapG h) (S.unit X).hom) (S.unit X).inv := by rw [h1]
    _ = C.comp (S.mapG h) (C.comp (S.unit X).hom (S.unit X).inv) := C.comp_assoc _ _ _
    _ = C.comp (S.mapG h) (C.id (S.G (S.F X))) := by rw [(S.unit X).hom_inv]
    _ = S.mapG h := C.comp_id _

private theorem zeroMor_comp_right (C : PointedCat) {X Y Z : C.Obj}
    (g : C.Hom Y Z) : C.comp g (C.zeroMor X Y) = C.zeroMor X Z := by
  dsimp only [PointedCat.zeroMor]
  rw [← C.comp_assoc, C.fromZero_uniq (C.comp g (C.fromZero Y))]

private theorem zeroMor_comp_left (C : PointedCat) {X Y Z : C.Obj}
    (f : C.Hom X Y) : C.comp (C.zeroMor Y Z) f = C.zeroMor X Z := by
  dsimp only [PointedCat.zeroMor]
  rw [C.comp_assoc, C.toZero_uniq (C.comp (C.toZero Y) f)]

private theorem conn_closed_under_seqColimit {C : PointedCat} {S : AutoEquiv C.toCat}
    (T : TStructure C S) (D : SeqDiag C.toCat) (L : C.Obj) (c : SeqCocone D L)
    (hD : ∀ n : Nat, T.isConn (D.obj n)) (hc : IsSeqColimit c) : T.isConn L := by
  obtain ⟨A, B, i, p, hA, hB, _, _, hTrunc, hZeroIso⟩ := T.trunc_decomp L
  have hp_zero : p = C.zeroMor L (S.G B) := by
    let d : SeqCocone D (S.G B) :=
      { leg := fun n => C.zeroMor (D.obj n) (S.G B)
        comm := fun n => zeroMor_comp_left C (D.step n) }
    obtain ⟨u, _, hu_uniq⟩ := hc (S.G B) d
    have hp_u : p = u := hu_uniq p (fun n => T.orthog (D.obj n) B (hD n) hB (C.comp p (c.leg n)))
    have hz_u : C.zeroMor L (S.G B) = u :=
      hu_uniq (C.zeroMor L (S.G B)) (fun n => zeroMor_comp_left C (c.leg n))
    rw [hp_u, hz_u]
  have hid_zero : C.id (S.G B) = C.zeroMor (S.G B) (S.G B) := by
    obtain ⟨h, _, hh_uniq⟩ := hTrunc B hB p
    have h1 : C.id (S.G B) = h := hh_uniq (C.id (S.G B)) (C.id_comp p)
    have h2 : C.zeroMor (S.G B) (S.G B) = h := by
      apply hh_uniq
      rw [hp_zero, zeroMor_comp_right]
    rw [h1, h2]
  have hIsoZ : Iso C.toCat C.zero (S.G B) :=
    { hom := C.fromZero (S.G B)
      inv := C.toZero (S.G B)
      inv_hom := by
        rw [C.toZero_uniq (C.comp (C.toZero (S.G B)) (C.fromZero (S.G B))),
            C.toZero_uniq (C.id C.zero)]
      hom_inv := by
        change C.zeroMor (S.G B) (S.G B) = C.id (S.G B)
        exact hid_zero.symm }
  have hZeroSB : IsZero C.toCat (S.G B) :=
    ⟨isInitial_of_iso (fun X => ⟨C.fromZero X, fun g => C.fromZero_uniq g⟩) hIsoZ,
     isTerminal_of_iso (fun X => ⟨C.toZero X, fun g => C.toZero_uniq g⟩) hIsoZ⟩
  obtain ⟨j, hji, hij⟩ := hZeroIso hZeroSB
  exact T.conn_iso ⟨i, j, hji, hij⟩ hA

private def autoEquiv_mapSeqDiag {C : Cat} (S : AutoEquiv C) (D : SeqDiag C) :
    SeqDiag C where
  obj := fun n => S.F (D.obj n)
  step := fun n => S.mapF (D.step n)

private def autoEquiv_mapSeqCocone {C : Cat} (S : AutoEquiv C)
    {D : SeqDiag C} {L : C.Obj} (c : SeqCocone D L) :
    SeqCocone (autoEquiv_mapSeqDiag S D) (S.F L) where
  leg := fun n => S.mapF (c.leg n)
  comm := fun n => by
    dsimp only [autoEquiv_mapSeqDiag]
    rw [← S.mapF_comp, c.comm n]

private theorem autoEquiv_preserves_seqColimit {C : Cat} (S : AutoEquiv C)
    {D : SeqDiag C} {L : C.Obj} {c : SeqCocone D L}
    (hc : IsSeqColimit c) : IsSeqColimit (autoEquiv_mapSeqCocone S c) := by
  intro M d
  have hex : ∀ n : Nat, ∃ e : C.Hom (D.obj n) (S.G M),
      S.mapF e = C.comp (S.counit M).inv (d.leg n) :=
    fun n => autoEquiv_mapF_full S (C.comp (S.counit M).inv (d.leg n))
  let e : ∀ n : Nat, C.Hom (D.obj n) (S.G M) := fun n => Classical.choose (hex n)
  have he : ∀ n : Nat, S.mapF (e n) = C.comp (S.counit M).inv (d.leg n) :=
    fun n => Classical.choose_spec (hex n)
  let d' : SeqCocone D (S.G M) :=
    { leg := e
      comm := fun n => by
        apply autoEquiv_mapF_faithful S
        rw [S.mapF_comp, he (n + 1), he n]
        have hcomm : C.comp (d.leg (n + 1)) ((autoEquiv_mapSeqDiag S D).step n) = d.leg n :=
          d.comm n
        exact (C.comp_assoc (S.counit M).inv (d.leg (n + 1)) (S.mapF (D.step n))).trans
          (congrArg (C.comp (S.counit M).inv) hcomm) }
  obtain ⟨u₀, hu₀_leg, hu₀_uniq⟩ := hc (S.G M) d'
  let u : C.Hom (S.F L) M := C.comp (S.counit M).hom (S.mapF u₀)
  refine ⟨u, ?_, ?_⟩
  · intro n
    dsimp only [u, autoEquiv_mapSeqCocone]
    change C.comp (C.comp (S.counit M).hom (S.mapF u₀)) (S.mapF (c.leg n)) = d.leg n
    rw [C.comp_assoc, ← S.mapF_comp, hu₀_leg n]
    dsimp only [d']
    rw [he n]
    exact (C.comp_assoc (S.counit M).hom (S.counit M).inv (d.leg n)).symm.trans
      (by rw [(S.counit M).hom_inv, C.id_comp])
  · intro u' hu'
    obtain ⟨v₀, hv₀⟩ := autoEquiv_mapF_full S (C.comp (S.counit M).inv u')
    have hv₀_eq : v₀ = u₀ := by
      apply hu₀_uniq
      intro n
      apply autoEquiv_mapF_faithful S
      have hleg : C.comp u' (S.mapF (c.leg n)) = d.leg n := hu' n
      rw [S.mapF_comp, hv₀, C.comp_assoc, hleg]
      exact (he n).symm
    subst hv₀_eq
    calc
      u' = C.comp (C.id M) u' := (C.id_comp u').symm
      _ = C.comp (C.comp (S.counit M).hom (S.counit M).inv) u' := by
        rw [(S.counit M).hom_inv]
      _ = C.comp (S.counit M).hom (C.comp (S.counit M).inv u') := C.comp_assoc _ _ _
      _ = u := by rw [← hv₀]

private def autoEquiv_mapIso {C : Cat} (S : AutoEquiv C) {X Y : C.Obj}
    (e : Iso C X Y) : Iso C (S.F X) (S.F Y) where
  hom := S.mapF e.hom
  inv := S.mapF e.inv
  inv_hom := by rw [← S.mapF_comp, e.inv_hom, S.mapF_id]
  hom_inv := by rw [← S.mapF_comp, e.hom_inv, S.mapF_id]

private theorem truncM1_preserves_seqColimit {C : PointedCat} {S : AutoEquiv C.toCat}
    (T : TStructure C S) (hCompat : SeqColimitCompatible T)
    (D DT : SeqDiag C.toCat) (p : SeqNat D DT)
    (L LT : C.Obj) (c : SeqCocone D L) (cT : SeqCocone DT LT)
    (pL : C.Hom L LT)
    (hT : ∀ n : Nat, IsTruncM1 T (D.obj n) (DT.obj n) (p.comp n))
    (hc : IsSeqColimit c) (hcT : IsSeqColimit cT)
    (hpL : ∀ n : Nat, C.comp pL (c.leg n) = C.comp (cT.leg n) (p.comp n)) :
    IsTruncM1 T L LT pL := by
  refine ⟨?_, ?_⟩
  · have hF_trunc : ∀ n : Nat, T.isTrunc (S.F (DT.obj n)) := by
      intro n
      obtain ⟨⟨B, hB, ⟨e⟩⟩, _⟩ := hT n
      have e1 : Iso C.toCat (S.F (DT.obj n)) (S.F (S.G B)) := autoEquiv_mapIso S e
      have e2 : Iso C.toCat B (S.F (DT.obj n)) :=
        isoSymm (isoTrans e1 (S.counit B))
      exact T.trunc_iso e2 hB
    have hFLT : T.isTrunc (S.F LT) :=
      hCompat (autoEquiv_mapSeqDiag S DT) (S.F LT) (autoEquiv_mapSeqCocone S cT)
        hF_trunc (autoEquiv_preserves_seqColimit S hcT)
    exact ⟨S.F LT, hFLT, ⟨S.unit LT⟩⟩
  · intro Z hZ f
    have hex : ∀ n : Nat, ∃ h : C.Hom (DT.obj n) (S.G Z),
        C.comp h (p.comp n) = C.comp f (c.leg n) ∧
        ∀ h' : C.Hom (DT.obj n) (S.G Z),
          C.comp h' (p.comp n) = C.comp f (c.leg n) → h' = h :=
      fun n => (hT n).2 Z hZ (C.comp f (c.leg n))
    let h : ∀ n : Nat, C.Hom (DT.obj n) (S.G Z) := fun n => Classical.choose (hex n)
    have hh_eq : ∀ n : Nat, C.comp (h n) (p.comp n) = C.comp f (c.leg n) :=
      fun n => (Classical.choose_spec (hex n)).1
    have hh_uniq : ∀ n : Nat, ∀ h' : C.Hom (DT.obj n) (S.G Z),
        C.comp h' (p.comp n) = C.comp f (c.leg n) → h' = h n :=
      fun n => (Classical.choose_spec (hex n)).2
    let dT : SeqCocone DT (S.G Z) :=
      { leg := h
        comm := fun n => by
          apply hh_uniq n
          rw [C.comp_assoc, p.nat n, ← C.comp_assoc, hh_eq (n + 1),
              C.comp_assoc, c.comm n] }
    obtain ⟨u, hu_leg, hu_uniq⟩ := hcT (S.G Z) dT
    refine ⟨u, ?_, ?_⟩
    · let dL : SeqCocone D (S.G Z) :=
        { leg := fun n => C.comp f (c.leg n)
          comm := fun n => by rw [C.comp_assoc, c.comm n] }
      obtain ⟨w, _, hw_uniq⟩ := hc (S.G Z) dL
      have h1 : C.comp u pL = w := by
        apply hw_uniq
        intro n
        rw [C.comp_assoc, hpL n, ← C.comp_assoc, hu_leg n]
        exact hh_eq n
      have h2 : f = w := hw_uniq f (fun _ => rfl)
      rw [h1, h2]
    · intro u' hu'
      apply hu_uniq
      intro n
      apply hh_uniq n
      rw [C.comp_assoc, ← hpL n, ← C.comp_assoc, hu']

private theorem part2_prestable_and_seqColimits (C : PointedCat) (S : AutoEquiv C.toCat)
    (T : TStructure C S) :
    (∀ (X Y : (ConnectiveCat T).Obj),
      (∀ f g : C.Hom X.1 Y.1, S.mapF f = S.mapF g → f = g) ∧
      (∀ h : C.Hom (S.F X.1) (S.F Y.1), ∃ f : C.Hom X.1 Y.1, S.mapF f = h)) ∧
    (∀ (D : SeqDiag C.toCat) (L : C.Obj) (c : SeqCocone D L),
      (∀ n : Nat, T.isConn (D.obj n)) → IsSeqColimit c → T.isConn L) ∧
    (SeqColimitCompatible T →
      ∀ (D DT : SeqDiag C.toCat) (p : SeqNat D DT)
        (L LT : C.Obj) (c : SeqCocone D L) (cT : SeqCocone DT LT)
        (pL : C.Hom L LT),
        (∀ n : Nat, IsTruncM1 T (D.obj n) (DT.obj n) (p.comp n)) →
        IsSeqColimit c → IsSeqColimit cT →
        (∀ n : Nat, C.comp pL (c.leg n) = C.comp (cT.leg n) (p.comp n)) →
        IsTruncM1 T L LT pL) :=
  ⟨fun _ _ => ⟨autoEquiv_mapF_faithful S, autoEquiv_mapF_full S⟩,
   fun D L c hD hc => conn_closed_under_seqColimit T D L c hD hc,
   fun hC D DT p L LT c cT pL hT hc hcT hpL =>
     truncM1_preserves_seqColimit T hC D DT p L LT c cT pL hT hc hcT hpL⟩

-- ============================================================================
-- Section 3: Concrete Nontrivial Grothendieck Prestable Witness (GrVectF2)
-- ============================================================================

/-- An $\mathbb{F}_2$-vector space (abelian group of exponent 2). -/
private structure F2Vect where
  carrier : Type 0
  zero : carrier
  add : carrier → carrier → carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  add_self : ∀ x, add x x = zero
  add_comm : ∀ x y, add x y = add y x

/-- An $\mathbb{F}_2$-linear map. -/
private structure F2Hom (V W : F2Vect) where
  toFun : V.carrier → W.carrier
  map_zero : toFun V.zero = W.zero
  map_add : ∀ x y, toFun (V.add x y) = W.add (toFun x) (toFun y)

private theorem f2Hom_ext {V W : F2Vect} {f g : F2Hom V W}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f
  cases g
  congr
  funext x
  exact h x

private def f2Id (V : F2Vect) : F2Hom V V where
  toFun := fun x => x
  map_zero := rfl
  map_add := fun _ _ => rfl

private def f2Comp {U V W : F2Vect} (g : F2Hom V W) (f : F2Hom U V) : F2Hom U W where
  toFun := fun x => g.toFun (f.toFun x)
  map_zero := by rw [f.map_zero, g.map_zero]
  map_add := fun x y => by rw [f.map_add, g.map_add]

private def f2ZeroHom (V W : F2Vect) : F2Hom V W where
  toFun := fun _ => W.zero
  map_zero := rfl
  map_add := fun _ _ => (W.zero_add W.zero).symm

private def f2Cast {V W : F2Vect} (h : V = W) : F2Hom V W where
  toFun := fun x => h ▸ x
  map_zero := by subst h; rfl
  map_add := fun x y => by subst h; rfl

private theorem f2Cast_comp {U V W : F2Vect} (h₁ : U = V) (h₂ : V = W) :
    f2Comp (f2Cast h₂) (f2Cast h₁) = f2Cast (h₁.trans h₂) := by
  subst h₁
  subst h₂
  rfl

private theorem f2Cast_refl {V : F2Vect} (h : V = V) : f2Cast h = f2Id V :=
  rfl

private theorem f2Cast_nat {V W : Int → F2Vect} (f : ∀ n, F2Hom (V n) (W n))
    {a b : Int} (hab : a = b) :
    f2Comp (f2Cast (congrArg W hab)) (f a) = f2Comp (f b) (f2Cast (congrArg V hab)) := by
  subst hab
  rfl

private theorem f2Hom_comp_cast_inv {U V W : F2Vect} (h : U = V)
    (f : F2Hom U W) (g : F2Hom V W)
    (heq : f2Comp g (f2Cast h) = f) : g = f2Comp f (f2Cast h.symm) := by
  subst h
  apply f2Hom_ext
  intro x
  exact congrArg (fun q => q.toFun x) heq

private theorem f2Vect_eq_zero_of_eq {V : F2Vect} {W : F2Vect} (h : V = W)
    (hW : ∀ y : W.carrier, y = W.zero) (x : V.carrier) : x = V.zero := by
  subst h
  exact hW x

private def F2Zero : F2Vect where
  carrier := PUnit
  zero := PUnit.unit
  add := fun _ _ => PUnit.unit
  add_assoc := fun _ _ _ => rfl
  zero_add := fun _ => rfl
  add_zero := fun _ => rfl
  add_self := fun _ => rfl
  add_comm := fun _ _ => rfl

private theorem f2Zero_all_zero (x : F2Zero.carrier) : x = F2Zero.zero := by
  cases x
  rfl

private def F2Bool : F2Vect where
  carrier := Bool
  zero := false
  add := xor
  add_assoc := by intro x y z; cases x <;> cases y <;> cases z <;> rfl
  zero_add := by intro x; cases x <;> rfl
  add_zero := by intro x; cases x <;> rfl
  add_self := by intro x; cases x <;> rfl
  add_comm := by intro x y; cases x <;> cases y <;> rfl

/-- The pointed category of $\mathbb{Z}$-graded $\mathbb{F}_2$-vector spaces
    (modeling the derived category $D(\mathbb{F}_2)$). -/
private def GrVectF2 : PointedCat where
  Obj := Int → F2Vect
  Hom := fun V W => ∀ n : Int, F2Hom (V n) (W n)
  id := fun V n => f2Id (V n)
  comp := fun g f n => f2Comp (g n) (f n)
  id_comp := fun f => by funext n; apply f2Hom_ext; intro x; rfl
  comp_id := fun f => by funext n; apply f2Hom_ext; intro x; rfl
  comp_assoc := fun h g f => by funext n; apply f2Hom_ext; intro x; rfl
  zero := fun _ => F2Zero
  toZero := fun V n => f2ZeroHom (V n) F2Zero
  fromZero := fun V n => f2ZeroHom F2Zero (V n)
  toZero_uniq := fun f => by funext n; apply f2Hom_ext; intro x; rfl
  fromZero_uniq := fun f => by
    funext n
    apply f2Hom_ext
    intro x
    cases x
    exact (f n).map_zero

private def GrShift : AutoEquiv GrVectF2.toCat where
  F := fun V n => V (n - 1)
  mapF := fun f n => f (n - 1)
  mapF_id := fun V => by funext n; rfl
  mapF_comp := fun g f => by funext n; rfl
  G := fun V n => V (n + 1)
  mapG := fun f n => f (n + 1)
  mapG_id := fun V => by funext n; rfl
  mapG_comp := fun g f => by funext n; rfl
  unit := fun V =>
    { hom := fun n => f2Cast (congrArg V (Int.add_sub_cancel n 1).symm)
      inv := fun n => f2Cast (congrArg V (Int.add_sub_cancel n 1))
      inv_hom := by
        funext n
        exact (f2Cast_comp _ _).trans (f2Cast_refl _)
      hom_inv := by
        funext n
        exact (f2Cast_comp _ _).trans (f2Cast_refl _) }
  unit_nat := fun {X Y} f => by
    funext n
    exact f2Cast_nat f (Int.add_sub_cancel n 1).symm
  counit := fun V =>
    { hom := fun n => f2Cast (congrArg V (Int.sub_add_cancel n 1))
      inv := fun n => f2Cast (congrArg V (Int.sub_add_cancel n 1).symm)
      inv_hom := by
        funext n
        exact (f2Cast_comp _ _).trans (f2Cast_refl _)
      hom_inv := by
        funext n
        exact (f2Cast_comp _ _).trans (f2Cast_refl _) }
  counit_nat := fun {X Y} f => by
    funext n
    exact (f2Cast_nat f (Int.sub_add_cancel n 1)).symm

private def GrTStruct : TStructure GrVectF2 GrShift where
  isConn := fun V => ∀ n : Int, n < 0 → ∀ x : (V n).carrier, x = (V n).zero
  isTrunc := fun V => ∀ n : Int, 0 < n → ∀ x : (V n).carrier, x = (V n).zero
  zero_conn := fun _ _ x => f2Zero_all_zero x
  zero_trunc := fun _ _ x => f2Zero_all_zero x
  conn_iso := fun {X Y} e hX n hn y => by
    have h1 : (e.inv n).toFun y = (X n).zero := hX n hn ((e.inv n).toFun y)
    have h2 : (e.hom n).toFun ((e.inv n).toFun y) = y :=
      congrArg (fun (f : GrVectF2.Hom Y Y) => (f n).toFun y) e.hom_inv
    rw [← h2, h1, (e.hom n).map_zero]
  trunc_iso := fun {X Y} e hX n hn y => by
    have h1 : (e.inv n).toFun y = (X n).zero := hX n hn ((e.inv n).toFun y)
    have h2 : (e.hom n).toFun ((e.inv n).toFun y) = y :=
      congrArg (fun (f : GrVectF2.Hom Y Y) => (f n).toFun y) e.hom_inv
    rw [← h2, h1, (e.hom n).map_zero]
  susp_conn := fun X hX n hn x => hX (n - 1) (by omega) x
  loop_trunc := fun Y hY n hn x => hY (n + 1) (by omega) x
  orthog := fun X Y hX hY f => by
    funext n
    apply f2Hom_ext
    intro x
    dsimp only [PointedCat.zeroMor, GrVectF2, f2Comp, f2ZeroHom]
    by_cases hn : n < 0
    · rw [hX n hn x, (f n).map_zero]
    · exact hY (n + 1) (by omega) ((f n).toFun x)
  trunc_decomp := fun V => by
    let A : GrVectF2.Obj := fun n => if 0 ≤ n then V n else F2Zero
    let B : GrVectF2.Obj := fun n => if n ≤ 0 then V (n - 1) else F2Zero
    have hA_pos : ∀ n : Int, 0 ≤ n → A n = V n := fun n h => if_pos h
    have hA_neg : ∀ n : Int, ¬ (0 ≤ n) → A n = F2Zero := fun n h => if_neg h
    have hGB_pos : ∀ n : Int, n < 0 → GrShift.G B n = V n := fun n h => by
      dsimp only [GrShift, B]
      rw [if_pos (by omega : n + 1 ≤ 0), Int.add_sub_cancel]
    have hGB_neg : ∀ n : Int, ¬ (n < 0) → GrShift.G B n = F2Zero := fun n h => by
      dsimp only [GrShift, B]
      rw [if_neg (by omega : ¬ (n + 1 ≤ 0))]
    let i : GrVectF2.Hom A V := fun n =>
      if h : 0 ≤ n then f2Cast (hA_pos n h) else f2ZeroHom (A n) (V n)
    let p : GrVectF2.Hom V (GrShift.G B) := fun n =>
      if h : n < 0 then f2Cast (hGB_pos n h).symm else f2ZeroHom (V n) (GrShift.G B n)
    refine ⟨A, B, i, p, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n hn x
      exact f2Vect_eq_zero_of_eq (hA_neg n (by omega)) f2Zero_all_zero x
    · intro n hn x
      have hB_neg : B n = F2Zero := if_neg (by omega : ¬ (n ≤ 0))
      exact f2Vect_eq_zero_of_eq hB_neg f2Zero_all_zero x
    · funext n
      apply f2Hom_ext
      intro x
      dsimp only [GrVectF2, PointedCat.zeroMor, f2Comp, f2ZeroHom, i, p]
      by_cases h : 0 ≤ n
      · rw [dif_pos h, dif_neg (by omega : ¬ (n < 0))]
      · rw [dif_neg h, dif_pos (by omega : n < 0)]
        exact (f2Cast (hGB_pos n (by omega)).symm).map_zero
    · intro W hW f
      let g : GrVectF2.Hom W A := fun n =>
        if h : 0 ≤ n then f2Comp (f2Cast (hA_pos n h).symm) (f n)
        else f2ZeroHom (W n) (A n)
      refine ⟨g, ?_, ?_⟩
      · funext n
        dsimp only [GrVectF2, i, g]
        by_cases h : 0 ≤ n
        · rw [dif_pos h, dif_pos h]
          apply f2Hom_ext
          intro x
          change (f2Comp (f2Comp (f2Cast (hA_pos n h)) (f2Cast (hA_pos n h).symm)) (f n)).toFun x =
            (f n).toFun x
          rw [f2Cast_comp, f2Cast_refl]
          rfl
        · rw [dif_neg h, dif_neg h]
          apply f2Hom_ext
          intro x
          dsimp only [f2Comp, f2ZeroHom]
          rw [hW n (by omega) x, (f n).map_zero]
      · intro g' hg'
        funext n
        by_cases h : 0 ≤ n
        · have hn := congrFun hg' n
          dsimp only [GrVectF2, i, g] at hn ⊢
          rw [dif_pos h] at hn ⊢
          have h1 : f2Comp (f2Cast (hA_pos n h).symm) (f2Comp (f2Cast (hA_pos n h)) (g' n)) =
              f2Comp (f2Cast (hA_pos n h).symm) (f n) := congrArg (f2Comp _) hn
          apply f2Hom_ext
          intro x
          have hx := congrArg (fun (q : F2Hom (W n) (A n)) => q.toFun x) h1
          have h2 : f2Comp (f2Cast (hA_pos n h).symm) (f2Cast (hA_pos n h)) = f2Id (A n) :=
            (f2Cast_comp _ _).trans (f2Cast_refl _)
          have h3 : (f2Comp (f2Cast (hA_pos n h).symm) (f2Comp (f2Cast (hA_pos n h)) (g' n))).toFun x =
              (g' n).toFun x := by
            change (f2Comp (f2Comp (f2Cast (hA_pos n h).symm) (f2Cast (hA_pos n h))) (g' n)).toFun x = _
            rw [h2]
            rfl
          exact h3.symm.trans hx
        · apply f2Hom_ext
          intro x
          rw [f2Vect_eq_zero_of_eq (hA_neg n h) f2Zero_all_zero ((g' n).toFun x),
              f2Vect_eq_zero_of_eq (hA_neg n h) f2Zero_all_zero ((g n).toFun x)]
    · intro Z hZ f
      let hmap : GrVectF2.Hom (GrShift.G B) (GrShift.G Z) := fun n =>
        if h : n < 0 then f2Comp (f n) (f2Cast (hGB_pos n h))
        else f2ZeroHom (GrShift.G B n) (GrShift.G Z n)
      refine ⟨hmap, ?_, ?_⟩
      · funext n
        dsimp only [GrVectF2, p, hmap]
        by_cases h : n < 0
        · rw [dif_pos h, dif_pos h]
          apply f2Hom_ext
          intro x
          change (f n).toFun ((f2Comp (f2Cast (hGB_pos n h)) (f2Cast (hGB_pos n h).symm)).toFun x) =
            (f n).toFun x
          rw [f2Cast_comp, f2Cast_refl]
          rfl
        · rw [dif_neg h, dif_neg h]
          apply f2Hom_ext
          intro x
          dsimp only [f2Comp, f2ZeroHom]
          exact (hZ (n + 1) (by omega) ((f n).toFun x)).symm
      · intro h' hh'
        funext n
        by_cases h : n < 0
        · have hn := congrFun hh' n
          dsimp only [GrVectF2, p, hmap] at hn ⊢
          rw [dif_pos h] at hn ⊢
          exact f2Hom_comp_cast_inv (hGB_pos n h).symm (f n) (h' n) hn
        · apply f2Hom_ext
          intro x
          rw [f2Vect_eq_zero_of_eq (hGB_neg n h) f2Zero_all_zero x,
              (h' n).map_zero, (hmap n).map_zero]
    · intro hZero
      obtain ⟨_, hTerm⟩ := hZero
      have hneg : ∀ n : Int, n < 0 → ∀ x : (V n).carrier, x = (V n).zero := by
        intro n hn x
        obtain ⟨u, hu⟩ := hTerm (GrShift.G B)
        have hid_eq : GrVectF2.id (GrShift.G B) =
            GrVectF2.zeroMor (GrShift.G B) (GrShift.G B) := by
          rw [hu (GrVectF2.id (GrShift.G B)),
              hu (GrVectF2.zeroMor (GrShift.G B) (GrShift.G B))]
        have hcomp := congrFun hid_eq n
        have hzero_GB : ∀ y : (GrShift.G B n).carrier, y = (GrShift.G B n).zero := fun y =>
          congrArg (fun (q : F2Hom (GrShift.G B n) (GrShift.G B n)) => q.toFun y) hcomp
        exact f2Vect_eq_zero_of_eq (hGB_pos n hn).symm hzero_GB x
      let j : GrVectF2.Hom V A := fun n =>
        if h : 0 ≤ n then f2Cast (hA_pos n h).symm else f2ZeroHom (V n) (A n)
      refine ⟨j, ?_, ?_⟩
      · funext n
        dsimp only [GrVectF2, i, j]
        by_cases h : 0 ≤ n
        · rw [dif_pos h, dif_pos h]
          exact (f2Cast_comp _ _).trans (f2Cast_refl _)
        · rw [dif_neg h, dif_neg h]
          apply f2Hom_ext
          intro x
          exact (f2Vect_eq_zero_of_eq (hA_neg n h) f2Zero_all_zero x).symm
      · funext n
        dsimp only [GrVectF2, i, j]
        by_cases h : 0 ≤ n
        · rw [dif_pos h, dif_pos h]
          exact (f2Cast_comp _ _).trans (f2Cast_refl _)
        · rw [dif_neg h, dif_neg h]
          apply f2Hom_ext
          intro x
          exact (hneg n (by omega) x).symm

/-- Sphere object concentrated in degree `d` with fiber $\mathbb{F}_2$. -/
private def grSphere (d : Int) : GrVectF2.Obj :=
  fun n => if n = d then F2Bool else F2Zero

private theorem grSphere_isConn (d : Int) (hd : 0 ≤ d) :
    GrTStruct.isConn (grSphere d) := by
  intro n hn x
  have hne : grSphere d n = F2Zero := if_neg (by omega : n ≠ d)
  exact f2Vect_eq_zero_of_eq hne f2Zero_all_zero x

private theorem grVect_connective_not_trivial :
    ¬ IsTrivialCat (ConnectiveCat GrTStruct) := by
  intro hT
  let S0 : (ConnectiveCat GrTStruct).Obj := ⟨grSphere 0, grSphere_isConn 0 (by omega)⟩
  obtain ⟨_, hU⟩ := hT
  obtain ⟨f, _, hf_uniq⟩ := hU S0 S0
  have hid_eq_zero : GrVectF2.id S0.1 = GrVectF2.zeroMor S0.1 S0.1 := by
    rw [hf_uniq (GrVectF2.id S0.1), hf_uniq (GrVectF2.zeroMor S0.1 S0.1)]
  have h0 := congrArg (fun (u : GrVectF2.Hom S0.1 S0.1) => (u 0).toFun true) hid_eq_zero
  dsimp only [S0, grSphere, GrVectF2, PointedCat.zeroMor, f2Id, f2Comp, f2ZeroHom, F2Bool] at h0
  exact Bool.noConfusion h0

-- ============================================================================
-- Section 4: Sequential Colimits & Left-Exactness in GrVectF2
-- ============================================================================

private def transStep (D : SeqDiag GrVectF2.toCat) (n : Int) :
    ∀ (k d : Nat), F2Hom (D.obj k n) (D.obj (k + d) n)
  | k, 0 => f2Id (D.obj k n)
  | k, d + 1 => f2Comp (D.step (k + d) n) (transStep D n k d)

private def shiftTo (D : SeqDiag GrVectF2.toCat) (n : Int) (k m : Nat) (h : k ≤ m) :
    F2Hom (D.obj k n) (D.obj m n) :=
  f2Comp (f2Cast (congrArg (fun j => D.obj j n) (Nat.add_sub_of_le h)))
    (transStep D n k (m - k))

private theorem shiftTo_eq_zero_diff (D : SeqDiag GrVectF2.toCat) (n : Int)
    (k d : Nat) (hd : d = 0) (hm : k + d = k) (x : (D.obj k n).carrier) :
    (f2Comp (f2Cast (congrArg (fun j => D.obj j n) hm)) (transStep D n k d)).toFun x = x := by
  subst hd
  rfl

private theorem shiftTo_refl (D : SeqDiag GrVectF2.toCat) (n : Int) (k : Nat)
    (x : (D.obj k n).carrier) :
    (shiftTo D n k k (Nat.le_refl k)).toFun x = x :=
  shiftTo_eq_zero_diff D n k (k - k) (Nat.sub_self k) (Nat.add_sub_of_le (Nat.le_refl k)) x

private theorem shiftTo_succ_aux (D : SeqDiag GrVectF2.toCat) (n : Int)
    (k m d₁ d₂ : Nat) (hd : d₂ = d₁ + 1) (hm₁ : k + d₁ = m) (hm₂ : k + d₂ = m + 1)
    (x : (D.obj k n).carrier) :
    (f2Comp (f2Cast (congrArg (fun j => D.obj j n) hm₂)) (transStep D n k d₂)).toFun x =
      (D.step m n).toFun
        ((f2Comp (f2Cast (congrArg (fun j => D.obj j n) hm₁)) (transStep D n k d₁)).toFun x) := by
  subst hd
  subst hm₁
  rfl

private theorem shiftTo_succ (D : SeqDiag GrVectF2.toCat) (n : Int)
    {k m : Nat} (h : k ≤ m) (x : (D.obj k n).carrier) :
    (shiftTo D n k (m + 1) (Nat.le_succ_of_le h)).toFun x =
      (D.step m n).toFun ((shiftTo D n k m h).toFun x) :=
  shiftTo_succ_aux D n k m (m - k) (m + 1 - k) (Nat.succ_sub h)
    (Nat.add_sub_of_le h) (Nat.add_sub_of_le (Nat.le_succ_of_le h)) x

private theorem shiftTo_trans (D : SeqDiag GrVectF2.toCat) (n : Int)
    {k l m : Nat} (h1 : k ≤ l) (h2 : l ≤ m) (x : (D.obj k n).carrier) :
    (shiftTo D n l m h2).toFun ((shiftTo D n k l h1).toFun x) =
      (shiftTo D n k m (Nat.le_trans h1 h2)).toFun x := by
  induction m with
  | zero =>
    have hl : l = 0 := Nat.eq_zero_of_le_zero h2
    subst hl
    have hk : k = 0 := Nat.eq_zero_of_le_zero h1
    subst hk
    rw [shiftTo_refl, shiftTo_refl]
  | succ m ih =>
    by_cases hlm : l ≤ m
    · rw [shiftTo_succ D n hlm, shiftTo_succ D n (Nat.le_trans h1 hlm), ih hlm]
    · have hEq : l = m + 1 := by omega
      subst hEq
      rw [shiftTo_refl]

private theorem shiftTo_step_self (D : SeqDiag GrVectF2.toCat) (n : Int)
    (k : Nat) (x : (D.obj k n).carrier) :
    (shiftTo D n k (k + 1) (Nat.le_succ k)).toFun x = (D.step k n).toFun x := by
  rw [shiftTo_succ D n (Nat.le_refl k), shiftTo_refl]

private theorem shiftTo_cocone (D : SeqDiag GrVectF2.toCat) {L : GrVectF2.Obj}
    (c : SeqCocone D L) (n : Int) {k m : Nat} (h : k ≤ m) (x : (D.obj k n).carrier) :
    (c.leg m n).toFun ((shiftTo D n k m h).toFun x) = (c.leg k n).toFun x := by
  induction m with
  | zero =>
    have hk : k = 0 := Nat.eq_zero_of_le_zero h
    subst hk
    rw [shiftTo_refl]
  | succ m ih =>
    by_cases hkm : k ≤ m
    · rw [shiftTo_succ D n hkm]
      have hc := congrArg (fun (f : GrVectF2.Hom (D.obj m) L) =>
        (f n).toFun ((shiftTo D n k m hkm).toFun x)) (c.comm m)
      exact hc.trans (ih hkm)
    · have hEq : k = m + 1 := by omega
      subst hEq
      rw [shiftTo_refl]

private theorem shiftTo_nat {D₁ D₂ : SeqDiag GrVectF2.toCat} (η : SeqNat D₁ D₂)
    (n : Int) {k m : Nat} (h : k ≤ m) (x : (D₁.obj k n).carrier) :
    (shiftTo D₂ n k m h).toFun ((η.comp k n).toFun x) =
      (η.comp m n).toFun ((shiftTo D₁ n k m h).toFun x) := by
  induction m with
  | zero =>
    have hk : k = 0 := Nat.eq_zero_of_le_zero h
    subst hk
    rw [shiftTo_refl, shiftTo_refl]
  | succ m ih =>
    by_cases hkm : k ≤ m
    · rw [shiftTo_succ D₂ n hkm, shiftTo_succ D₁ n hkm, ih hkm]
      exact congrArg (fun (f : GrVectF2.Hom (D₁.obj m) (D₂.obj (m + 1))) =>
        (f n).toFun ((shiftTo D₁ n k m hkm).toFun x)) (η.nat m)
    · have hEq : k = m + 1 := by omega
      subst hEq
      rw [shiftTo_refl, shiftTo_refl]

private def ColimRel (D : SeqDiag GrVectF2.toCat) (n : Int)
    (a b : Σ k : Nat, (D.obj k n).carrier) : Prop :=
  ∃ m : Nat, ∃ ha : a.1 ≤ m, ∃ hb : b.1 ≤ m,
    (shiftTo D n a.1 m ha).toFun a.2 = (shiftTo D n b.1 m hb).toFun b.2

private def colimSetoid (D : SeqDiag GrVectF2.toCat) (n : Int) :
    Setoid (Σ k : Nat, (D.obj k n).carrier) where
  r := ColimRel D n
  iseqv :=
    { refl := fun a => ⟨a.1, Nat.le_refl a.1, Nat.le_refl a.1, rfl⟩
      symm := fun ⟨m, ha, hb, h⟩ => ⟨m, hb, ha, h.symm⟩
      trans := fun {a b c} ⟨m₁, ha₁, hb₁, h₁⟩ ⟨m₂, hb₂, hc₂, h₂⟩ => by
        let m := max m₁ m₂
        have hm₁ : m₁ ≤ m := Nat.le_max_left m₁ m₂
        have hm₂ : m₂ ≤ m := Nat.le_max_right m₁ m₂
        refine ⟨m, Nat.le_trans ha₁ hm₁, Nat.le_trans hc₂ hm₂, ?_⟩
        rw [← shiftTo_trans D n ha₁ hm₁, h₁, shiftTo_trans D n hb₁ hm₁,
            ← shiftTo_trans D n hb₂ hm₂, h₂, shiftTo_trans D n hc₂ hm₂] }

private def colimAdd (D : SeqDiag GrVectF2.toCat) (n : Int) :
    Quotient (colimSetoid D n) → Quotient (colimSetoid D n) → Quotient (colimSetoid D n) :=
  Quotient.lift₂
    (fun a b =>
      let m := max a.1 b.1
      Quotient.mk (colimSetoid D n)
        ⟨m, (D.obj m n).add
          ((shiftTo D n a.1 m (Nat.le_max_left _ _)).toFun a.2)
          ((shiftTo D n b.1 m (Nat.le_max_right _ _)).toFun b.2)⟩)
    (fun a₁ b₁ a₂ b₂ ⟨m₁, ha₁, ha₂, hA⟩ ⟨m₂, hb₁, hb₂, hB⟩ => by
      apply Quotient.sound
      let M := max (max a₁.1 b₁.1) (max (max a₂.1 b₂.1) (max m₁ m₂))
      have h1 : max a₁.1 b₁.1 ≤ M := Nat.le_max_left _ _
      have h2 : max a₂.1 b₂.1 ≤ M :=
        Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
      have hm₁ : m₁ ≤ M :=
        Nat.le_trans (Nat.le_max_left _ _)
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
      have hm₂ : m₂ ≤ M :=
        Nat.le_trans (Nat.le_max_right _ _)
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
      refine ⟨M, h1, h2, ?_⟩
      rw [(shiftTo D n _ M h1).map_add, (shiftTo D n _ M h2).map_add,
          shiftTo_trans, shiftTo_trans, shiftTo_trans, shiftTo_trans]
      have hA' : (shiftTo D n a₁.1 M (Nat.le_trans (Nat.le_max_left _ _) h1)).toFun a₁.2 =
          (shiftTo D n a₂.1 M (Nat.le_trans (Nat.le_max_left _ _) h2)).toFun a₂.2 := by
        rw [← shiftTo_trans D n ha₁ hm₁, hA, shiftTo_trans D n ha₂ hm₁]
      have hB' : (shiftTo D n b₁.1 M (Nat.le_trans (Nat.le_max_right _ _) h1)).toFun b₁.2 =
          (shiftTo D n b₂.1 M (Nat.le_trans (Nat.le_max_right _ _) h2)).toFun b₂.2 := by
        rw [← shiftTo_trans D n hb₁ hm₂, hB, shiftTo_trans D n hb₂ hm₂]
      rw [hA', hB'])

private def colimF2Vect (D : SeqDiag GrVectF2.toCat) (n : Int) : F2Vect where
  carrier := Quotient (colimSetoid D n)
  zero := Quotient.mk (colimSetoid D n) ⟨0, (D.obj 0 n).zero⟩
  add := colimAdd D n
  add_assoc := fun x y z =>
    Quotient.inductionOn₃ x y z fun a b c => by
      apply Quotient.sound
      dsimp only [ColimRel]
      let M := max (max a.1 b.1) c.1
      have hL : max (max a.1 b.1) c.1 ≤ M := Nat.le_refl M
      have hR : max a.1 (max b.1 c.1) ≤ M := by omega
      refine ⟨M, hL, hR, ?_⟩
      rw [(shiftTo D n _ M hL).map_add, (shiftTo D n _ M hR).map_add,
          shiftTo_trans, shiftTo_trans, shiftTo_trans, shiftTo_trans,
          (shiftTo D n (max a.1 b.1) M _).map_add,
          (shiftTo D n (max b.1 c.1) M _).map_add,
          shiftTo_trans, shiftTo_trans, shiftTo_trans, shiftTo_trans]
      exact (D.obj M n).add_assoc _ _ _
  zero_add := fun x =>
    Quotient.inductionOn x fun a => by
      apply Quotient.sound
      dsimp only [ColimRel]
      refine ⟨max 0 a.1, Nat.le_refl _, Nat.le_max_right 0 a.1, ?_⟩
      rw [shiftTo_refl, (shiftTo D n 0 (max 0 a.1) _).map_zero, (D.obj _ n).zero_add]
  add_zero := fun x =>
    Quotient.inductionOn x fun a => by
      apply Quotient.sound
      dsimp only [ColimRel]
      refine ⟨max a.1 0, Nat.le_refl _, Nat.le_max_left a.1 0, ?_⟩
      rw [shiftTo_refl, (shiftTo D n 0 (max a.1 0) _).map_zero, (D.obj _ n).add_zero]
  add_self := fun x =>
    Quotient.inductionOn x fun a => by
      apply Quotient.sound
      refine ⟨max a.1 a.1, Nat.le_refl _, Nat.zero_le _, ?_⟩
      rw [shiftTo_refl, (shiftTo D n 0 (max a.1 a.1) _).map_zero, (D.obj _ n).add_self]
  add_comm := fun x y =>
    Quotient.inductionOn₂ x y fun a b => by
      apply Quotient.sound
      let M := max a.1 b.1
      refine ⟨M, Nat.le_refl M, (by show max b.1 a.1 ≤ M; omega), ?_⟩
      rw [shiftTo_refl, (shiftTo D n (max b.1 a.1) M _).map_add,
          shiftTo_trans, shiftTo_trans, (D.obj M n).add_comm]

private def colimObj (D : SeqDiag GrVectF2.toCat) : GrVectF2.Obj :=
  fun n => colimF2Vect D n

private def colimCocone (D : SeqDiag GrVectF2.toCat) : SeqCocone D (colimObj D) where
  leg := fun k n =>
    { toFun := fun x => Quotient.mk (colimSetoid D n) ⟨k, x⟩
      map_zero := by
        apply Quotient.sound
        refine ⟨k, Nat.le_refl k, Nat.zero_le k, ?_⟩
        rw [shiftTo_refl, (shiftTo D n 0 k _).map_zero]
      map_add := fun x y => by
        apply Quotient.sound
        change ColimRel D n ⟨k, (D.obj k n).add x y⟩
          ⟨max k k, (D.obj (max k k) n).add
            ((shiftTo D n k (max k k) (Nat.le_max_left k k)).toFun x)
            ((shiftTo D n k (max k k) (Nat.le_max_right k k)).toFun y)⟩
        refine ⟨k, Nat.le_refl k, (by show max k k ≤ k; omega), ?_⟩
        rw [shiftTo_refl, (shiftTo D n (max k k) k _).map_add,
            shiftTo_trans, shiftTo_trans, shiftTo_refl, shiftTo_refl] }
  comm := fun k => by
    funext n
    apply f2Hom_ext
    intro x
    apply Quotient.sound
    refine ⟨k + 1, Nat.le_refl (k + 1), Nat.le_succ k, ?_⟩
    rw [shiftTo_refl, shiftTo_step_self]

private theorem colimCocone_isSeqColimit (D : SeqDiag GrVectF2.toCat) :
    IsSeqColimit (colimCocone D) := by
  intro M d
  let u : GrVectF2.Hom (colimObj D) M := fun n =>
    { toFun := Quotient.lift (fun a => (d.leg a.1 n).toFun a.2)
        (fun a b ⟨m, ha, hb, h⟩ => by
          rw [← shiftTo_cocone D d n ha a.2, h, shiftTo_cocone D d n hb b.2])
      map_zero := (d.leg 0 n).map_zero
      map_add := fun x y =>
        Quotient.inductionOn₂ x y fun a b => by
          change (d.leg (max a.1 b.1) n).toFun _ =
            (M n).add ((d.leg a.1 n).toFun a.2) ((d.leg b.1 n).toFun b.2)
          rw [(d.leg (max a.1 b.1) n).map_add,
              shiftTo_cocone D d n (Nat.le_max_left _ _) a.2,
              shiftTo_cocone D d n (Nat.le_max_right _ _) b.2] }
  refine ⟨u, ?_, ?_⟩
  · intro k
    funext n
    apply f2Hom_ext
    intro x
    rfl
  · intro u' hu'
    funext n
    apply f2Hom_ext
    intro q
    refine Quotient.inductionOn q fun a => ?_
    exact congrArg (fun (f : GrVectF2.Hom (D.obj a.1) M) => (f n).toFun a.2) (hu' a.1)

private theorem grVect_hasSeqColimits : HasSeqColimits GrVectF2.toCat :=
  fun D => ⟨colimObj D, colimCocone D, colimCocone_isSeqColimit D⟩

private theorem seqColimit_iso {C : Cat} {D : SeqDiag C} {L₁ L₂ : C.Obj}
    {c₁ : SeqCocone D L₁} {c₂ : SeqCocone D L₂}
    (h₁ : IsSeqColimit c₁) (h₂ : IsSeqColimit c₂) :
    ∃ e : Iso C L₁ L₂, ∀ n : Nat, C.comp e.hom (c₁.leg n) = c₂.leg n := by
  obtain ⟨f, hf, _⟩ := h₁ L₂ c₂
  obtain ⟨g, hg, _⟩ := h₂ L₁ c₁
  obtain ⟨_, _, h1_uniq⟩ := h₁ L₁ c₁
  obtain ⟨_, _, h2_uniq⟩ := h₂ L₂ c₂
  have hgf : C.comp g f = C.id L₁ := by
    have a := h1_uniq (C.comp g f) (fun n => by rw [C.comp_assoc, hf n, hg n])
    have b := h1_uniq (C.id L₁) (fun n => C.id_comp _)
    rw [a, b]
  have hfg : C.comp f g = C.id L₂ := by
    have a := h2_uniq (C.comp f g) (fun n => by rw [C.comp_assoc, hg n, hf n])
    have b := h2_uniq (C.id L₂) (fun n => C.id_comp _)
    rw [a, b]
  exact ⟨⟨f, g, hgf, hfg⟩, hf⟩

private theorem grVect_seqColimitCompatible : SeqColimitCompatible GrTStruct := by
  intro D L c hD hc
  have hCol : GrTStruct.isTrunc (colimObj D) := by
    intro n hn q
    refine Quotient.inductionOn q fun a => ?_
    apply Quotient.sound
    refine ⟨a.1, Nat.le_refl a.1, Nat.zero_le a.1, ?_⟩
    rw [shiftTo_refl, (shiftTo D n 0 a.1 _).map_zero]
    exact hD a.1 n hn a.2
  obtain ⟨e, _⟩ := seqColimit_iso (colimCocone_isSeqColimit D) hc
  exact GrTStruct.trunc_iso e hCol

/-- Linear map `F2Bool → V` sending `true` to `v`. -/
private def boolToF2 (V : F2Vect) (v : V.carrier) : F2Hom F2Bool V where
  toFun := fun (b : Bool) => if b then v else V.zero
  map_zero := rfl
  map_add := fun (x y : Bool) => by
    cases x <;> cases y
    · exact (V.zero_add V.zero).symm
    · exact (V.zero_add v).symm
    · exact (V.add_zero v).symm
    · exact (V.add_self v).symm

private theorem grSphere_eq_bool (d : Int) : grSphere d d = F2Bool :=
  if_pos rfl

/-- Linear map `grSphere d → V` picking out element `v ∈ V d`. -/
private def evalFromSphere (d : Int) (V : GrVectF2.Obj) (v : (V d).carrier) :
    GrVectF2.Hom (grSphere d) V :=
  fun n =>
    if h : n = d then
      f2Comp (f2Cast (congrArg V h.symm))
        (f2Comp (boolToF2 (V d) v) (f2Cast (if_pos h : grSphere d n = F2Bool)))
    else
      f2ZeroHom (grSphere d n) (V n)

private def sphereGen (d : Int) : (grSphere d d).carrier :=
  (f2Cast (grSphere_eq_bool d).symm).toFun true

private theorem evalFromSphere_gen (d : Int) (V : GrVectF2.Obj) (v : (V d).carrier) :
    (evalFromSphere d V v d).toFun (sphereGen d) = v := by
  dsimp only [evalFromSphere, sphereGen]
  rw [dif_pos rfl]
  change (boolToF2 (V d) v).toFun
    ((f2Comp (f2Cast (grSphere_eq_bool d)) (f2Cast (grSphere_eq_bool d).symm)).toFun true) = v
  rw [f2Cast_comp, f2Cast_refl]
  rfl

private theorem comp_evalFromSphere {V W : GrVectF2.Obj} (f : GrVectF2.Hom V W)
    (d : Int) (v : (V d).carrier) :
    GrVectF2.comp f (evalFromSphere d V v) = evalFromSphere d W ((f d).toFun v) := by
  funext n
  dsimp only [GrVectF2, evalFromSphere]
  by_cases h : n = d
  · subst h
    rw [dif_pos rfl, dif_pos rfl]
    apply f2Hom_ext
    intro x
    have hb : f2Comp (f n) (boolToF2 (V n) v) = boolToF2 (W n) ((f n).toFun v) := by
      apply f2Hom_ext
      intro (b : Bool)
      cases b
      · exact (f n).map_zero
      · rfl
    exact congrArg (fun q => q.toFun ((f2Cast (if_pos rfl : grSphere n n = F2Bool)).toFun x)) hb
  · rw [dif_neg h, dif_neg h]
    apply f2Hom_ext
    intro x
    exact (f n).map_zero

private theorem pullback_elem_iff {P X Y Z : (ConnectiveCat GrTStruct).Obj}
    {p₁ : GrVectF2.Hom P.1 X.1} {p₂ : GrVectF2.Hom P.1 Y.1}
    {f : GrVectF2.Hom X.1 Z.1} {g : GrVectF2.Hom Y.1 Z.1}
    (hpb : IsPullback (C := ConnectiveCat GrTStruct) p₁ p₂ f g)
    (n : Int) (hn : 0 ≤ n) (x : (X.1 n).carrier) (y : (Y.1 n).carrier)
    (hxy : (f n).toFun x = (g n).toFun y) :
    ∃ z : (P.1 n).carrier,
      (p₁ n).toFun z = x ∧ (p₂ n).toFun z = y ∧
      ∀ z' : (P.1 n).carrier, (p₁ n).toFun z' = x → (p₂ n).toFun z' = y → z' = z := by
  let Sn : (ConnectiveCat GrTStruct).Obj := ⟨grSphere n, grSphere_isConn n hn⟩
  let u : GrVectF2.Hom Sn.1 X.1 := evalFromSphere n X.1 x
  let v : GrVectF2.Hom Sn.1 Y.1 := evalFromSphere n Y.1 y
  have huv : (ConnectiveCat GrTStruct).comp f u = (ConnectiveCat GrTStruct).comp g v := by
    change GrVectF2.comp f (evalFromSphere n X.1 x) = GrVectF2.comp g (evalFromSphere n Y.1 y)
    rw [comp_evalFromSphere, comp_evalFromSphere, hxy]
  obtain ⟨h, hp1h, hp2h, hh_uniq⟩ := hpb.2 Sn u v huv
  refine ⟨(h n).toFun (sphereGen n), ?_, ?_, ?_⟩
  · have := congrArg (fun (w : GrVectF2.Hom Sn.1 X.1) => (w n).toFun (sphereGen n)) hp1h
    exact this.trans (evalFromSphere_gen n X.1 x)
  · have := congrArg (fun (w : GrVectF2.Hom Sn.1 Y.1) => (w n).toFun (sphereGen n)) hp2h
    exact this.trans (evalFromSphere_gen n Y.1 y)
  · intro z' hz1 hz2
    let h' : GrVectF2.Hom Sn.1 P.1 := evalFromSphere n P.1 z'
    have hh'1 : (ConnectiveCat GrTStruct).comp p₁ h' = u := by
      change GrVectF2.comp p₁ (evalFromSphere n P.1 z') = evalFromSphere n X.1 x
      rw [comp_evalFromSphere, hz1]
    have hh'2 : (ConnectiveCat GrTStruct).comp p₂ h' = v := by
      change GrVectF2.comp p₂ (evalFromSphere n P.1 z') = evalFromSphere n Y.1 y
      rw [comp_evalFromSphere, hz2]
    have heq := hh_uniq h' hh'1 hh'2
    have := congrArg (fun (w : GrVectF2.Hom Sn.1 P.1) => (w n).toFun (sphereGen n)) heq
    exact (evalFromSphere_gen n P.1 z').symm.trans this

private theorem isPullback_of_elem {P X Y Z : (ConnectiveCat GrTStruct).Obj}
    {p₁ : GrVectF2.Hom P.1 X.1} {p₂ : GrVectF2.Hom P.1 Y.1}
    {f : GrVectF2.Hom X.1 Z.1} {g : GrVectF2.Hom Y.1 Z.1}
    (hcomm : GrVectF2.comp f p₁ = GrVectF2.comp g p₂)
    (helem : ∀ (n : Int), 0 ≤ n → ∀ (x : (X.1 n).carrier) (y : (Y.1 n).carrier),
      (f n).toFun x = (g n).toFun y →
      ∃ z : (P.1 n).carrier,
        (p₁ n).toFun z = x ∧ (p₂ n).toFun z = y ∧
        ∀ z' : (P.1 n).carrier, (p₁ n).toFun z' = x → (p₂ n).toFun z' = y → z' = z) :
    IsPullback (C := ConnectiveCat GrTStruct) p₁ p₂ f g := by
  refine ⟨hcomm, ?_⟩
  intro W u v huv
  let h : GrVectF2.Hom W.1 P.1 := fun n =>
    if hn : 0 ≤ n then
      { toFun := fun w =>
          Classical.choose (helem n hn ((u n).toFun w) ((v n).toFun w)
            (congrArg (fun (q : GrVectF2.Hom W.1 Z.1) => (q n).toFun w) huv))
        map_zero := by
          have hspec := Classical.choose_spec (helem n hn ((u n).toFun (W.1 n).zero)
            ((v n).toFun (W.1 n).zero)
            (congrArg (fun (q : GrVectF2.Hom W.1 Z.1) => (q n).toFun (W.1 n).zero) huv))
          exact (hspec.2.2 (P.1 n).zero
            (by rw [(p₁ n).map_zero, (u n).map_zero])
            (by rw [(p₂ n).map_zero, (v n).map_zero])).symm
        map_add := fun w₁ w₂ => by
          have hspec12 := Classical.choose_spec (helem n hn
            ((u n).toFun ((W.1 n).add w₁ w₂)) ((v n).toFun ((W.1 n).add w₁ w₂))
            (congrArg (fun (q : GrVectF2.Hom W.1 Z.1) => (q n).toFun ((W.1 n).add w₁ w₂)) huv))
          have hspec1 := Classical.choose_spec (helem n hn
            ((u n).toFun w₁) ((v n).toFun w₁)
            (congrArg (fun (q : GrVectF2.Hom W.1 Z.1) => (q n).toFun w₁) huv))
          have hspec2 := Classical.choose_spec (helem n hn
            ((u n).toFun w₂) ((v n).toFun w₂)
            (congrArg (fun (q : GrVectF2.Hom W.1 Z.1) => (q n).toFun w₂) huv))
          exact (hspec12.2.2 ((P.1 n).add _ _)
            (by rw [(p₁ n).map_add, hspec1.1, hspec2.1, (u n).map_add])
            (by rw [(p₂ n).map_add, hspec1.2.1, hspec2.2.1, (v n).map_add])).symm }
    else
      f2ZeroHom (W.1 n) (P.1 n)
  refine ⟨h, ?_, ?_, ?_⟩
  · funext n
    apply f2Hom_ext
    intro w
    change (p₁ n).toFun ((h n).toFun w) = (u n).toFun w
    dsimp only [h]
    by_cases hn : 0 ≤ n
    · rw [dif_pos hn]
      exact (Classical.choose_spec (helem n hn ((u n).toFun w) ((v n).toFun w)
        (congrArg (fun (q : GrVectF2.Hom W.1 Z.1) => (q n).toFun w) huv))).1
    · rw [dif_neg hn]
      dsimp only [f2ZeroHom]
      rw [(p₁ n).map_zero, X.2 n (by omega) ((u n).toFun w)]
  · funext n
    apply f2Hom_ext
    intro w
    change (p₂ n).toFun ((h n).toFun w) = (v n).toFun w
    dsimp only [h]
    by_cases hn : 0 ≤ n
    · rw [dif_pos hn]
      exact (Classical.choose_spec (helem n hn ((u n).toFun w) ((v n).toFun w)
        (congrArg (fun (q : GrVectF2.Hom W.1 Z.1) => (q n).toFun w) huv))).2.1
    · rw [dif_neg hn]
      dsimp only [f2ZeroHom]
      rw [(p₂ n).map_zero, Y.2 n (by omega) ((v n).toFun w)]
  · intro h' hh1 hh2
    funext n
    apply f2Hom_ext
    intro w
    by_cases hn : 0 ≤ n
    · dsimp only [h]
      rw [dif_pos hn]
      have hspec := Classical.choose_spec (helem n hn ((u n).toFun w) ((v n).toFun w)
        (congrArg (fun (q : GrVectF2.Hom W.1 Z.1) => (q n).toFun w) huv))
      exact hspec.2.2 ((h' n).toFun w)
        (congrArg (fun (q : GrVectF2.Hom W.1 X.1) => (q n).toFun w) hh1)
        (congrArg (fun (q : GrVectF2.Hom W.1 Y.1) => (q n).toFun w) hh2)
    · rw [P.2 n (by omega) ((h' n).toFun w), P.2 n (by omega) ((h n).toFun w)]

private theorem isPullback_of_iso_square {C : Cat}
    {P X Y Z P' X' Y' Z' : C.Obj}
    {p₁ : C.Hom P X} {p₂ : C.Hom P Y} {f : C.Hom X Z} {g : C.Hom Y Z}
    {p₁' : C.Hom P' X'} {p₂' : C.Hom P' Y'} {f' : C.Hom X' Z'} {g' : C.Hom Y' Z'}
    (eP : Iso C P P') (eX : Iso C X X') (eY : Iso C Y Y') (eZ : Iso C Z Z')
    (hp₁ : C.comp p₁' eP.hom = C.comp eX.hom p₁)
    (hp₂ : C.comp p₂' eP.hom = C.comp eY.hom p₂)
    (hf : C.comp f' eX.hom = C.comp eZ.hom f)
    (hg : C.comp g' eY.hom = C.comp eZ.hom g)
    (hpb : IsPullback p₁ p₂ f g) : IsPullback p₁' p₂' f' g' := by
  have hp₁' : C.comp eX.inv p₁' = C.comp p₁ eP.inv := by
    calc
      C.comp eX.inv p₁' = C.comp (C.comp eX.inv p₁') (C.id P') := (C.comp_id _).symm
      _ = C.comp (C.comp eX.inv p₁') (C.comp eP.hom eP.inv) := by rw [eP.hom_inv]
      _ = C.comp eX.inv (C.comp (C.comp p₁' eP.hom) eP.inv) := by
        rw [C.comp_assoc, C.comp_assoc]
      _ = C.comp eX.inv (C.comp (C.comp eX.hom p₁) eP.inv) := by rw [hp₁]
      _ = C.comp (C.comp eX.inv eX.hom) (C.comp p₁ eP.inv) := by
        rw [C.comp_assoc, C.comp_assoc, ← C.comp_assoc eX.inv]
      _ = C.comp p₁ eP.inv := by rw [eX.inv_hom, C.id_comp]
  have hp₂' : C.comp eY.inv p₂' = C.comp p₂ eP.inv := by
    calc
      C.comp eY.inv p₂' = C.comp (C.comp eY.inv p₂') (C.id P') := (C.comp_id _).symm
      _ = C.comp (C.comp eY.inv p₂') (C.comp eP.hom eP.inv) := by rw [eP.hom_inv]
      _ = C.comp eY.inv (C.comp (C.comp p₂' eP.hom) eP.inv) := by
        rw [C.comp_assoc, C.comp_assoc]
      _ = C.comp eY.inv (C.comp (C.comp eY.hom p₂) eP.inv) := by rw [hp₂]
      _ = C.comp (C.comp eY.inv eY.hom) (C.comp p₂ eP.inv) := by
        rw [C.comp_assoc, C.comp_assoc, ← C.comp_assoc eY.inv]
      _ = C.comp p₂ eP.inv := by rw [eY.inv_hom, C.id_comp]
  have hf' : C.comp eZ.inv f' = C.comp f eX.inv := by
    calc
      C.comp eZ.inv f' = C.comp (C.comp eZ.inv f') (C.id X') := (C.comp_id _).symm
      _ = C.comp (C.comp eZ.inv f') (C.comp eX.hom eX.inv) := by rw [eX.hom_inv]
      _ = C.comp eZ.inv (C.comp (C.comp f' eX.hom) eX.inv) := by
        rw [C.comp_assoc, C.comp_assoc]
      _ = C.comp eZ.inv (C.comp (C.comp eZ.hom f) eX.inv) := by rw [hf]
      _ = C.comp (C.comp eZ.inv eZ.hom) (C.comp f eX.inv) := by
        rw [C.comp_assoc, C.comp_assoc, ← C.comp_assoc eZ.inv]
      _ = C.comp f eX.inv := by rw [eZ.inv_hom, C.id_comp]
  have hg' : C.comp eZ.inv g' = C.comp g eY.inv := by
    calc
      C.comp eZ.inv g' = C.comp (C.comp eZ.inv g') (C.id Y') := (C.comp_id _).symm
      _ = C.comp (C.comp eZ.inv g') (C.comp eY.hom eY.inv) := by rw [eY.hom_inv]
      _ = C.comp eZ.inv (C.comp (C.comp g' eY.hom) eY.inv) := by
        rw [C.comp_assoc, C.comp_assoc]
      _ = C.comp eZ.inv (C.comp (C.comp eZ.hom g) eY.inv) := by rw [hg]
      _ = C.comp (C.comp eZ.inv eZ.hom) (C.comp g eY.inv) := by
        rw [C.comp_assoc, C.comp_assoc, ← C.comp_assoc eZ.inv]
      _ = C.comp g eY.inv := by rw [eZ.inv_hom, C.id_comp]
  refine ⟨?_, ?_⟩
  · have hstep : C.comp (C.comp f' p₁') eP.hom = C.comp (C.comp g' p₂') eP.hom := by
      rw [C.comp_assoc, hp₁, ← C.comp_assoc, hf, C.comp_assoc, hpb.1,
          ← C.comp_assoc, ← hg, C.comp_assoc, ← hp₂, ← C.comp_assoc]
    calc
      C.comp f' p₁' = C.comp (C.comp f' p₁') (C.id P') := (C.comp_id _).symm
      _ = C.comp (C.comp f' p₁') (C.comp eP.hom eP.inv) := by rw [eP.hom_inv]
      _ = C.comp (C.comp (C.comp f' p₁') eP.hom) eP.inv := (C.comp_assoc _ _ _).symm
      _ = C.comp (C.comp (C.comp g' p₂') eP.hom) eP.inv := by rw [hstep]
      _ = C.comp (C.comp g' p₂') (C.comp eP.hom eP.inv) := C.comp_assoc _ _ _
      _ = C.comp (C.comp g' p₂') (C.id P') := by rw [eP.hom_inv]
      _ = C.comp g' p₂' := C.comp_id _
  · intro W u v huv
    have huv₀ : C.comp f (C.comp eX.inv u) = C.comp g (C.comp eY.inv v) := by
      rw [← C.comp_assoc, ← hf', C.comp_assoc, huv, ← C.comp_assoc, hg', C.comp_assoc]
    obtain ⟨h, hh1, hh2, hh_uniq⟩ := hpb.2 W (C.comp eX.inv u) (C.comp eY.inv v) huv₀
    refine ⟨C.comp eP.hom h, ?_, ?_, ?_⟩
    · rw [← C.comp_assoc, hp₁, C.comp_assoc, hh1, ← C.comp_assoc, eX.hom_inv, C.id_comp]
    · rw [← C.comp_assoc, hp₂, C.comp_assoc, hh2, ← C.comp_assoc, eY.hom_inv, C.id_comp]
    · intro k hk1 hk2
      have hk_eq : C.comp eP.inv k = h := by
        apply hh_uniq
        · rw [← C.comp_assoc, ← hp₁', C.comp_assoc, hk1]
        · rw [← C.comp_assoc, ← hp₂', C.comp_assoc, hk2]
      calc
        k = C.comp (C.id P') k := (C.id_comp k).symm
        _ = C.comp (C.comp eP.hom eP.inv) k := by rw [eP.hom_inv]
        _ = C.comp eP.hom (C.comp eP.inv k) := C.comp_assoc _ _ _
        _ = C.comp eP.hom h := by rw [hk_eq]

private def forgetSeqDiag (D : SeqDiag (ConnectiveCat GrTStruct)) :
    SeqDiag GrVectF2.toCat where
  obj := fun k => (D.obj k).1
  step := fun k => D.step k

private def forgetSeqNat {D₁ D₂ : SeqDiag (ConnectiveCat GrTStruct)}
    (η : SeqNat D₁ D₂) : SeqNat (forgetSeqDiag D₁) (forgetSeqDiag D₂) where
  comp := fun k => η.comp k
  nat := fun k => η.nat k

private def colimConnObj (D : SeqDiag (ConnectiveCat GrTStruct)) :
    (ConnectiveCat GrTStruct).Obj :=
  ⟨colimObj (forgetSeqDiag D),
   conn_closed_under_seqColimit GrTStruct (forgetSeqDiag D)
     (colimObj (forgetSeqDiag D)) (colimCocone (forgetSeqDiag D))
     (fun k => (D.obj k).2) (colimCocone_isSeqColimit (forgetSeqDiag D))⟩

private def colimConnCocone (D : SeqDiag (ConnectiveCat GrTStruct)) :
    SeqCocone D (colimConnObj D) where
  leg := fun k => (colimCocone (forgetSeqDiag D)).leg k
  comm := fun k => (colimCocone (forgetSeqDiag D)).comm k

private theorem colimConnCocone_isSeqColimit (D : SeqDiag (ConnectiveCat GrTStruct)) :
    IsSeqColimit (colimConnCocone D) :=
  fun M d =>
    colimCocone_isSeqColimit (forgetSeqDiag D) M.1
      { leg := fun k => d.leg k, comm := fun k => d.comm k }

private def colimMap {D₁ D₂ : SeqDiag (ConnectiveCat GrTStruct)} (η : SeqNat D₁ D₂) :
    (ConnectiveCat GrTStruct).Hom (colimConnObj D₁) (colimConnObj D₂) :=
  fun n =>
    { toFun := Quotient.lift
        (fun a => Quotient.mk (colimSetoid (forgetSeqDiag D₂) n)
          ⟨a.1, (η.comp a.1 n).toFun a.2⟩)
        (fun a b ⟨m, ha, hb, h⟩ => by
          apply Quotient.sound
          refine ⟨m, ha, hb, ?_⟩
          have h1 := shiftTo_nat (forgetSeqNat η) n ha a.2
          have h2 := shiftTo_nat (forgetSeqNat η) n hb b.2
          dsimp only [forgetSeqNat] at h1 h2
          rw [h1, h2, h])
      map_zero := by
        apply Quotient.sound
        refine ⟨0, Nat.le_refl 0, Nat.le_refl 0, ?_⟩
        rw [shiftTo_refl, shiftTo_refl]
        exact (η.comp 0 n).map_zero
      map_add := fun x y =>
        Quotient.inductionOn₂ x y fun a b => by
          apply Quotient.sound
          let m := max a.1 b.1
          refine ⟨m, Nat.le_refl m, Nat.le_refl m, ?_⟩
          rw [shiftTo_refl, shiftTo_refl]
          have h1 := shiftTo_nat (forgetSeqNat η) n (Nat.le_max_left a.1 b.1) a.2
          have h2 := shiftTo_nat (forgetSeqNat η) n (Nat.le_max_right a.1 b.1) b.2
          dsimp only [forgetSeqNat] at h1 h2
          rw [h1, h2]
          exact (η.comp m n).map_add _ _ }

private theorem grVect_seqColimitsPreservePullbacks :
    SeqColimitsPreservePullbacks (ConnectiveCat GrTStruct) := by
  intro DP DX DY DZ p₁ p₂ f g hpb LP LX LY LZ cP cX cY cZ
    hcP hcX hcY hcZ p₁L p₂L fL gL hp₁L hp₂L hfL hgL
  let p₁C := colimMap p₁
  let p₂C := colimMap p₂
  let fC := colimMap f
  let gC := colimMap g
  have hcommC : GrVectF2.comp fC p₁C = GrVectF2.comp gC p₂C := by
    funext n
    apply f2Hom_ext
    intro q
    refine Quotient.inductionOn q fun a => ?_
    change Quotient.mk (colimSetoid (forgetSeqDiag DZ) n)
        ⟨a.1, ((GrVectF2.comp (f.comp a.1) (p₁.comp a.1)) n).toFun a.2⟩ =
      Quotient.mk (colimSetoid (forgetSeqDiag DZ) n)
        ⟨a.1, ((GrVectF2.comp (g.comp a.1) (p₂.comp a.1)) n).toFun a.2⟩
    have hcomm_a : GrVectF2.comp (f.comp a.1) (p₁.comp a.1) =
        GrVectF2.comp (g.comp a.1) (p₂.comp a.1) := (hpb a.1).1
    rw [hcomm_a]
  have hpbC : IsPullback (C := ConnectiveCat GrTStruct) p₁C p₂C fC gC := by
    apply isPullback_of_elem hcommC
    intro n hn qx qy hxy
    refine Quotient.inductionOn₂ qx qy (fun a b hxy => ?_) hxy
    have hrel : ColimRel (forgetSeqDiag DZ) n
        ⟨a.1, (f.comp a.1 n).toFun a.2⟩ ⟨b.1, (g.comp b.1 n).toFun b.2⟩ :=
      Quotient.exact hxy
    obtain ⟨m, ha, hb, hm⟩ := hrel
    dsimp only at ha hb hm
    have hfn := shiftTo_nat (forgetSeqNat f) n ha a.2
    have hgn := shiftTo_nat (forgetSeqNat g) n hb b.2
    dsimp only [forgetSeqNat] at hfn hgn
    rw [hfn, hgn] at hm
    obtain ⟨z, hz1, hz2, _⟩ :=
      pullback_elem_iff (hpb m) n hn
        ((shiftTo (forgetSeqDiag DX) n a.1 m ha).toFun a.2)
        ((shiftTo (forgetSeqDiag DY) n b.1 m hb).toFun b.2) hm
    refine ⟨Quotient.mk (colimSetoid (forgetSeqDiag DP) n) ⟨m, z⟩, ?_, ?_, ?_⟩
    · apply Quotient.sound
      dsimp only [ColimRel]
      refine ⟨m, Nat.le_refl m, ha, ?_⟩
      rw [shiftTo_refl, hz1]
    · apply Quotient.sound
      dsimp only [ColimRel]
      refine ⟨m, Nat.le_refl m, hb, ?_⟩
      rw [shiftTo_refl, hz2]
    · intro qz' hqz1 hqz2
      refine Quotient.inductionOn qz' (fun c hc1 hc2 => ?_) hqz1 hqz2
      have hrel1 : ColimRel (forgetSeqDiag DX) n
          ⟨c.1, (p₁.comp c.1 n).toFun c.2⟩ a := Quotient.exact hc1
      have hrel2 : ColimRel (forgetSeqDiag DY) n
          ⟨c.1, (p₂.comp c.1 n).toFun c.2⟩ b := Quotient.exact hc2
      obtain ⟨m₁, hc₁, ha₁, h1⟩ := hrel1
      obtain ⟨m₂, hc₂, hb₂, h2⟩ := hrel2
      dsimp only at hc₁ ha₁ h1 hc₂ hb₂ h2
      let M := max m (max m₁ m₂)
      have hmM : m ≤ M := Nat.le_max_left _ _
      have hm₁M : m₁ ≤ M := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
      have hm₂M : m₂ ≤ M := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
      have hcM : c.1 ≤ M := Nat.le_trans hc₁ hm₁M
      apply Quotient.sound
      refine ⟨M, hcM, hmM, ?_⟩
      have hp1c := shiftTo_nat (forgetSeqNat p₁) n hcM c.2
      have hp1z := shiftTo_nat (forgetSeqNat p₁) n hmM z
      have hp2c := shiftTo_nat (forgetSeqNat p₂) n hcM c.2
      have hp2z := shiftTo_nat (forgetSeqNat p₂) n hmM z
      dsimp only [forgetSeqNat] at hp1c hp1z hp2c hp2z
      have h1M : (p₁.comp M n).toFun ((shiftTo (forgetSeqDiag DP) n c.1 M hcM).toFun c.2) =
          (p₁.comp M n).toFun ((shiftTo (forgetSeqDiag DP) n m M hmM).toFun z) := by
        rw [← hp1c, ← hp1z, hz1,
            shiftTo_trans, ← shiftTo_trans (forgetSeqDiag DX) n hc₁ hm₁M, h1,
            shiftTo_trans]
      have h2M : (p₂.comp M n).toFun ((shiftTo (forgetSeqDiag DP) n c.1 M hcM).toFun c.2) =
          (p₂.comp M n).toFun ((shiftTo (forgetSeqDiag DP) n m M hmM).toFun z) := by
        rw [← hp2c, ← hp2z, hz2,
            shiftTo_trans, ← shiftTo_trans (forgetSeqDiag DY) n hc₂ hm₂M, h2,
            shiftTo_trans]
      have hfgM : (f.comp M n).toFun
            ((p₁.comp M n).toFun ((shiftTo (forgetSeqDiag DP) n m M hmM).toFun z)) =
          (g.comp M n).toFun
            ((p₂.comp M n).toFun ((shiftTo (forgetSeqDiag DP) n m M hmM).toFun z)) :=
        congrArg (fun (q : GrVectF2.Hom (DP.obj M).1 (DZ.obj M).1) =>
          (q n).toFun ((shiftTo (forgetSeqDiag DP) n m M hmM).toFun z)) (hpb M).1
      obtain ⟨w, _, _, hw_uniq⟩ := pullback_elem_iff (hpb M) n hn _ _ hfgM
      have hw1 := hw_uniq _ h1M h2M
      have hw2 := hw_uniq _ rfl rfl
      rw [hw1, hw2]
  obtain ⟨eP, heP⟩ := seqColimit_iso (colimConnCocone_isSeqColimit DP) hcP
  obtain ⟨eX, heX⟩ := seqColimit_iso (colimConnCocone_isSeqColimit DX) hcX
  obtain ⟨eY, heY⟩ := seqColimit_iso (colimConnCocone_isSeqColimit DY) hcY
  obtain ⟨eZ, heZ⟩ := seqColimit_iso (colimConnCocone_isSeqColimit DZ) hcZ
  have hsq : ∀ {D₁ D₂ : SeqDiag (ConnectiveCat GrTStruct)}
      {L₁ L₂ : (ConnectiveCat GrTStruct).Obj}
      {c₁ : SeqCocone D₁ L₁} {c₂ : SeqCocone D₂ L₂}
      (η : SeqNat D₁ D₂)
      (e₁ : Iso (ConnectiveCat GrTStruct) (colimConnObj D₁) L₁)
      (e₂ : Iso (ConnectiveCat GrTStruct) (colimConnObj D₂) L₂)
      (he₁ : ∀ k, (ConnectiveCat GrTStruct).comp e₁.hom ((colimConnCocone D₁).leg k) = c₁.leg k)
      (he₂ : ∀ k, (ConnectiveCat GrTStruct).comp e₂.hom ((colimConnCocone D₂).leg k) = c₂.leg k)
      (u : (ConnectiveCat GrTStruct).Hom L₁ L₂)
      (hu : ∀ k, (ConnectiveCat GrTStruct).comp u (c₁.leg k) =
        (ConnectiveCat GrTStruct).comp (c₂.leg k) (η.comp k)),
      (ConnectiveCat GrTStruct).comp u e₁.hom =
        (ConnectiveCat GrTStruct).comp e₂.hom (colimMap η) := by
    intro D₁ D₂ L₁ L₂ c₁ c₂ η e₁ e₂ he₁ he₂ u hu
    let C := ConnectiveCat GrTStruct
    let d : SeqCocone D₁ L₂ :=
      { leg := fun k => C.comp (c₂.leg k) (η.comp k)
        comm := fun k => by
          rw [C.comp_assoc, ← η.nat k, ← C.comp_assoc, c₂.comm k] }
    obtain ⟨w, _, hw_uniq⟩ := colimConnCocone_isSeqColimit D₁ L₂ d
    have h1 : C.comp u e₁.hom = w := by
      apply hw_uniq
      intro k
      rw [C.comp_assoc, he₁ k, hu k]
    have h2 : C.comp e₂.hom (colimMap η) = w := by
      apply hw_uniq
      intro k
      rw [C.comp_assoc]
      have hcm : C.comp (colimMap η) ((colimConnCocone D₁).leg k) =
          C.comp ((colimConnCocone D₂).leg k) (η.comp k) := by
        funext n; apply f2Hom_ext; intro x; rfl
      rw [hcm, ← C.comp_assoc, he₂ k]
    rw [h1, h2]
  exact isPullback_of_iso_square eP eX eY eZ
    (hsq p₁ eP eX heP heX p₁L hp₁L)
    (hsq p₂ eP eY heP heY p₂L hp₂L)
    (hsq f eX eZ heX heZ fL hfL)
    (hsq g eY eZ heY heZ gL hgL)
    hpbC

private theorem part3_witness :
    ∃ (C : PointedCat) (S : AutoEquiv C.toCat) (T : TStructure C S),
      ¬ IsTrivialCat (ConnectiveCat T) ∧
      ¬ HasUniversalInitial (ConnectiveCat T) ∧
      ¬ HasStrictInitial (ConnectiveCat T) ∧
      ¬ IsCartesianClosed (ConnectiveCat T) ∧
      HasSeqColimits C.toCat ∧
      SeqColimitCompatible T ∧
      SeqColimitsPreservePullbacks (ConnectiveCat T) := by
  have hNT := grVect_connective_not_trivial
  have h1 := part1_topos_collapse GrVectF2 GrShift GrTStruct
  exact ⟨GrVectF2, GrShift, GrTStruct, hNT,
    fun h => hNT (h1.2.1.mp h),
    fun h => hNT (h1.2.2.1.mp h),
    fun h => hNT (h1.2.2.2.mp h),
    grVect_hasSeqColimits,
    grVect_seqColimitCompatible,
    grVect_seqColimitsPreservePullbacks⟩

end OMA.S_mo_421860

theorem OMA.solution : type_of% @OMA.S_mo_421860.main :=
  ⟨OMA.S_mo_421860.part1_topos_collapse,
   OMA.S_mo_421860.part2_prestable_and_seqColimits,
   OMA.S_mo_421860.part3_witness⟩
