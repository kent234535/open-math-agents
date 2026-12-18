import OMAStatements.S_mo_304621

/-!
# Proof of MathOverflow 304621: Which Kind of Functors Preserve the Bar-Construction?

We prove all four parts of `OMA.S_mo_304621.main` constructively (zero `Classical.choice`):
1. Functoriality (identity and composition laws) of the canonical comparison map `α_F`.
2. Exact equivalence between simplicial colimits and reflexive coequalizers of `(d₀, d₁, s₀)`,
   yielding the necessary and sufficient characterization of `IsIso (barComparison F ...)`.
3. Three sufficient criteria: left adjoints, split simplicial objects (Beck's extra degeneracies),
   and conservative reflection.
4. Concrete separation witnesses: `X ↦ X × X` on `Set` (preserves all bar constructions but not
   binary coproducts) and `(-)^{ℤ/2} : ℤ/2-Set → Set` (fails to preserve a concrete bar construction).
-/

namespace OMA.P_mo_304621

open OMA.S_mo_304621

/-! ### Section 1: Basic isomorphism and cocone uniqueness lemmas -/

private theorem iso_to_isIso {C : Cat} {X Y : C.Obj} (e : Iso C X Y) : IsIso e.hom :=
  ⟨e.inv, e.inv_hom, e.hom_inv⟩

private theorem isIso_comp {C : Cat} {X Y Z : C.Obj} {g : C.Hom Y Z} {f : C.Hom X Y}
    (hg : IsIso g) (hf : IsIso f) : IsIso (C.comp g f) := by
  rcases hg with ⟨g', hg1, hg2⟩
  rcases hf with ⟨f', hf1, hf2⟩
  refine ⟨C.comp f' g', ?_, ?_⟩
  · rw [C.comp_assoc, ← C.comp_assoc g', hg1, C.id_comp, hf1]
  · rw [C.comp_assoc, ← C.comp_assoc f, hf2, C.id_comp, hg2]

private theorem isIso_of_comp_right {C : Cat} {X Y Z : C.Obj} {g : C.Hom Y Z} {f : C.Hom X Y}
    (hcomp : IsIso (C.comp g f)) (hf : IsIso f) : IsIso g := by
  rcases hcomp with ⟨h, hh1, hh2⟩
  rcases hf with ⟨f', hf1, hf2⟩
  refine ⟨C.comp f h, ?_, ?_⟩
  · have hEq : C.comp (C.comp f (C.comp h (C.comp g f))) f' = C.comp (C.comp f h) g := by
      simp only [C.comp_assoc]
      rw [hf2, C.comp_id]
    rw [← hEq, hh1, C.comp_id, hf2]
  · rw [← C.comp_assoc, hh2]

private theorem simpCocone_app_succ {C : Cat} {X : SimpObj C} (K : SimpCocone X) (n : Nat) :
    K.app (n + 1) = C.comp (K.app n) (X.face n 0) :=
  (K.comm_face n 0).symm

private theorem simpColimit_uniq_zero {C : Cat} {X : SimpObj C} (col : SimpColimit X)
    {Z : C.Obj} (m₁ m₂ : C.Hom col.cocone.pt Z)
    (h0 : C.comp m₁ (col.cocone.app 0) = C.comp m₂ (col.cocone.app 0)) : m₁ = m₂ := by
  have hall : ∀ n : Nat, C.comp m₁ (col.cocone.app n) = C.comp m₂ (col.cocone.app n) := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih =>
      rw [simpCocone_app_succ col.cocone n, ← C.comp_assoc, ih, C.comp_assoc]
  let K : SimpCocone X :=
    { pt := Z
      app := fun n => C.comp m₂ (col.cocone.app n)
      comm_face := fun n i => by rw [C.comp_assoc, col.cocone.comm_face]
      comm_degen := fun n i => by rw [C.comp_assoc, col.cocone.comm_degen] }
  have h1 : m₁ = col.desc K := col.uniq K m₁ hall
  have h2 : m₂ = col.desc K := col.uniq K m₂ (fun _ => rfl)
  exact h1.trans h2.symm

/-! ### Section 2: Equivalence between simplicial colimits and reflexive coequalizers -/

private def coconeAppFromZero {C : Cat} (X : SimpObj C) {Z : C.Obj} (f : C.Hom (X.obj 0) Z) :
    ∀ n : Nat, C.Hom (X.obj n) Z
  | 0 => f
  | n + 1 => C.comp (coconeAppFromZero X f n) (X.face n 0)

private def simpCoconeFromCoeq {C : Cat} (X : SimpObj C) {Z : C.Obj} (f : C.Hom (X.obj 0) Z)
    (hf : C.comp f (X.face 0 0) = C.comp f (X.face 0 ⟨1, by omega⟩)) : SimpCocone X where
  pt := Z
  app := coconeAppFromZero X f
  comm_face n i := by
    induction n with
    | zero =>
      rcases i with ⟨k, hk⟩
      cases k with
      | zero =>
        have h0 : (⟨0, hk⟩ : Fin 2) = 0 := Fin.ext (Nat.zero_mod 2).symm
        rw [h0]
        rfl
      | succ k =>
        cases k with
        | zero => exact hf.symm
        | succ k => exact absurd hk (by omega)
    | succ n ih =>
      rcases i with ⟨k, hk⟩
      cases k with
      | zero =>
        have h0 : (⟨0, hk⟩ : Fin (n + 3)) = 0 := Fin.ext (Nat.zero_mod (n + 3)).symm
        rw [h0]
        rfl
      | succ k =>
        have hEq : (⟨k + 1, hk⟩ : Fin (n + 3)) = (⟨k, by omega⟩ : Fin (n + 2)).succ := rfl
        rw [hEq]
        change C.comp (C.comp (coconeAppFromZero X f n) (X.face n 0))
            (X.face (n + 1) (⟨k, by omega⟩ : Fin (n + 2)).succ) =
          C.comp (C.comp (coconeAppFromZero X f n) (X.face n 0)) (X.face (n + 1) 0)
        rw [C.comp_assoc, X.face_zero_face_succ n ⟨k, by omega⟩, ← C.comp_assoc,
          ih ⟨k, by omega⟩]
        rfl
  comm_degen n i := by
    induction n with
    | zero =>
      rcases i with ⟨k, hk⟩
      cases k with
      | zero =>
        have h0 : (⟨0, hk⟩ : Fin 1) = 0 := Fin.ext (Nat.zero_mod 1).symm
        rw [h0]
        change C.comp (C.comp f (X.face 0 0)) (X.degen 0 0) = f
        rw [C.comp_assoc, X.face_zero_degen_zero 0, C.comp_id]
      | succ k => exact absurd hk (by omega)
    | succ n ih =>
      rcases i with ⟨k, hk⟩
      cases k with
      | zero =>
        have h0 : (⟨0, hk⟩ : Fin (n + 2)) = 0 := Fin.ext (Nat.zero_mod (n + 2)).symm
        rw [h0]
        change C.comp (C.comp (coconeAppFromZero X f (n + 1)) (X.face (n + 1) 0))
            (X.degen (n + 1) 0) = coconeAppFromZero X f (n + 1)
        rw [C.comp_assoc, X.face_zero_degen_zero (n + 1), C.comp_id]
      | succ k =>
        have hEq : (⟨k + 1, hk⟩ : Fin (n + 2)) = (⟨k, by omega⟩ : Fin (n + 1)).succ := rfl
        rw [hEq]
        change C.comp (C.comp (coconeAppFromZero X f (n + 1)) (X.face (n + 1) 0))
            (X.degen (n + 1) (⟨k, by omega⟩ : Fin (n + 1)).succ) =
          C.comp (coconeAppFromZero X f n) (X.face n 0)
        rw [C.comp_assoc, X.face_zero_degen_succ n ⟨k, by omega⟩, ← C.comp_assoc,
          ih ⟨k, by omega⟩]

private abbrev simpColimitToReflCoeq {C : Cat} {X : SimpObj C} (col : SimpColimit X) :
    ReflCoequalizer (X.face 0 0) (X.face 0 ⟨1, by omega⟩) (X.degen 0 0) where
  pt := col.cocone.pt
  π := col.cocone.app 0
  cond := (col.cocone.comm_face 0 0).trans (col.cocone.comm_face 0 ⟨1, by omega⟩).symm
  desc f hf := col.desc (simpCoconeFromCoeq X f hf)
  fac f hf := col.fac (simpCoconeFromCoeq X f hf) 0
  uniq f hf m hm := by
    apply simpColimit_uniq_zero col
    exact hm.trans (col.fac (simpCoconeFromCoeq X f hf) 0).symm

private def reflCoeqToSimpColimit {C : Cat} {X : SimpObj C}
    (rc : ReflCoequalizer (X.face 0 0) (X.face 0 ⟨1, by omega⟩) (X.degen 0 0)) :
    SimpColimit X where
  cocone := simpCoconeFromCoeq X rc.π rc.cond
  desc K :=
    rc.desc (K.app 0) ((K.comm_face 0 0).trans (K.comm_face 0 ⟨1, by omega⟩).symm)
  fac K n := by
    induction n with
    | zero => exact rc.fac (K.app 0) _
    | succ n ih =>
      change C.comp (rc.desc (K.app 0) _) (coconeAppFromZero X rc.π n) = K.app n at ih
      change C.comp (rc.desc (K.app 0) _)
          (C.comp (coconeAppFromZero X rc.π n) (X.face n 0)) = K.app (n + 1)
      rw [← C.comp_assoc, ih, K.comm_face n 0]
  uniq K m hm := rc.uniq (K.app 0) _ m (hm 0)

private theorem reflCoeq_to_isReflCoeq {C : Cat} {X₀ X₁ : C.Obj}
    {d₀ d₁ : C.Hom X₁ X₀} {s₀ : C.Hom X₀ X₁} (rc : ReflCoequalizer d₀ d₁ s₀) :
    IsReflCoequalizer d₀ d₁ s₀ rc.pt rc.π :=
  ⟨rc.cond, fun f hf => ⟨rc.desc f hf, rc.fac f hf, fun m hm => rc.uniq f hf m hm⟩⟩

private theorem isReflCoeq_of_iso_pt {C : Cat} {X₀ X₁ Q₁ Q₂ : C.Obj}
    {d₀ d₁ : C.Hom X₁ X₀} {s₀ : C.Hom X₀ X₁}
    {π₁ : C.Hom X₀ Q₁} {π₂ : C.Hom X₀ Q₂}
    (rc₁ : ReflCoequalizer d₀ d₁ s₀) (hpt : rc₁.pt = Q₁) (hπ : hpt ▸ rc₁.π = π₁)
    (u : C.Hom Q₁ Q₂) (hu : C.comp u π₁ = π₂) (hIso : IsIso u) :
    IsReflCoequalizer d₀ d₁ s₀ Q₂ π₂ := by
  subst hpt
  subst hπ
  rcases hIso with ⟨v, hvu, huv⟩
  refine ⟨?_, ?_⟩
  · rw [← hu, C.comp_assoc, C.comp_assoc, rc₁.cond]
  · intro Z f hf
    refine ⟨C.comp (rc₁.desc f hf) v, ?_, ?_⟩
    · dsimp only
      rw [← hu, C.comp_assoc, ← C.comp_assoc v, hvu, C.id_comp, rc₁.fac]
    · intro m hm
      have h1 : C.comp m u = rc₁.desc f hf := by
        apply rc₁.uniq f hf
        rw [C.comp_assoc, hu, hm]
      rw [← h1, C.comp_assoc, huv, C.comp_id]

private theorem isIso_of_isReflCoeq {C : Cat} {X₀ X₁ Q : C.Obj}
    {d₀ d₁ : C.Hom X₁ X₀} {s₀ : C.Hom X₀ X₁}
    (rc : ReflCoequalizer d₀ d₁ s₀) {π : C.Hom X₀ Q}
    (hrc : IsReflCoequalizer d₀ d₁ s₀ Q π) (u : C.Hom rc.pt Q)
    (hu : C.comp u rc.π = π) : IsIso u := by
  rcases hrc.2 rc.π rc.cond with ⟨v, hv, _⟩
  refine ⟨v, ?_, ?_⟩
  · have h1 : C.comp (C.comp v u) rc.π = rc.π := by
      rw [C.comp_assoc, hu, hv]
    have h2 : C.comp (C.id rc.pt) rc.π = rc.π := C.id_comp _
    exact (rc.uniq rc.π rc.cond (C.comp v u) h1).trans (rc.uniq rc.π rc.cond (C.id rc.pt) h2).symm
  · rcases hrc.2 π hrc.1 with ⟨_, _, hm_uniq⟩
    have h1 : C.comp (C.comp u v) π = π := by
      rw [C.comp_assoc, hv, hu]
    have h2 : C.comp (C.id Q) π = π := C.id_comp _
    exact (hm_uniq (C.comp u v) h1).trans (hm_uniq (C.id Q) h2).symm

private theorem isReflCoeq_iff_barComparison_isIso {C D : MonCat} (F : MonFunctor C D)
    {A : MonoidObj C} (M : RightMod A) (N : LeftMod A)
    (colC : SimpColimit (barSimp M N))
    (colD : SimpColimit (barSimp (mapRightMod F M) (mapLeftMod F N))) :
    IsIso (barComparison F M N colC colD) ↔
      IsReflCoequalizer
        ((barSimp (mapRightMod F M) (mapLeftMod F N)).face 0 0)
        ((barSimp (mapRightMod F M) (mapLeftMod F N)).face 0 ⟨1, by omega⟩)
        ((barSimp (mapRightMod F M) (mapLeftMod F N)).degen 0 0)
        (F.obj colC.cocone.pt)
        (D.comp (F.map (colC.cocone.app 0)) (barObjIso F M N 0).hom) := by
  have hfac : D.comp (barComparison F M N colC colD) (simpColimitToReflCoeq colD).π =
      D.comp (F.map (colC.cocone.app 0)) (barObjIso F M N 0).hom :=
    colD.fac (barImageCocone F M N colC.cocone) 0
  constructor
  · intro hIso
    exact isReflCoeq_of_iso_pt (simpColimitToReflCoeq colD) rfl rfl
      (barComparison F M N colC colD) hfac hIso
  · intro hrc
    exact isIso_of_isReflCoeq (simpColimitToReflCoeq colD) hrc
      (barComparison F M N colC colD) hfac

private theorem isReflCoeq_transfer_iso {C : Cat} {X₀ X₁ X₀' X₁' Q : C.Obj}
    {d₀ d₁ : C.Hom X₁ X₀} {s₀ : C.Hom X₀ X₁}
    {d₀' d₁' : C.Hom X₁' X₀'} {s₀' : C.Hom X₀' X₁'}
    (e₀ : Iso C X₀' X₀) (e₁ : Iso C X₁' X₁)
    (hd₀ : C.comp e₀.hom d₀' = C.comp d₀ e₁.hom)
    (hd₁ : C.comp e₀.hom d₁' = C.comp d₁ e₁.hom)
    {π : C.Hom X₀ Q} (hrc : IsReflCoequalizer d₀ d₁ s₀ Q π) :
    IsReflCoequalizer d₀' d₁' s₀' Q (C.comp π e₀.hom) := by
  refine ⟨?_, ?_⟩
  · rw [C.comp_assoc, hd₀, ← C.comp_assoc, hrc.1, C.comp_assoc, ← hd₁, ← C.comp_assoc]
  · intro Z f hf
    have hf' : C.comp (C.comp f e₀.inv) d₀ = C.comp (C.comp f e₀.inv) d₁ := by
      have hInv0 : C.comp e₀.inv d₀ = C.comp d₀' e₁.inv := by
        have h1 := congrArg (fun u => C.comp e₀.inv (C.comp u e₁.inv)) hd₀
        simp only [← C.comp_assoc, e₀.inv_hom, C.id_comp] at h1
        simp only [C.comp_assoc, e₁.hom_inv, C.comp_id] at h1
        exact h1.symm
      have hInv1 : C.comp e₀.inv d₁ = C.comp d₁' e₁.inv := by
        have h1 := congrArg (fun u => C.comp e₀.inv (C.comp u e₁.inv)) hd₁
        simp only [← C.comp_assoc, e₀.inv_hom, C.id_comp] at h1
        simp only [C.comp_assoc, e₁.hom_inv, C.comp_id] at h1
        exact h1.symm
      rw [C.comp_assoc, hInv0, ← C.comp_assoc, hf, C.comp_assoc, ← hInv1, ← C.comp_assoc]
    rcases hrc.2 (C.comp f e₀.inv) hf' with ⟨m, hm, huniq⟩
    refine ⟨m, ?_, ?_⟩
    · dsimp only
      rw [← C.comp_assoc, hm, C.comp_assoc, e₀.inv_hom, C.comp_id]
    · intro m' hm'
      apply huniq m'
      rw [← hm', C.comp_assoc, C.comp_assoc, e₀.hom_inv, C.comp_id]

private theorem barObjIso_comm_face00 {C D : MonCat} (F : MonFunctor C D) {A : MonoidObj C}
    (M : RightMod A) (N : LeftMod A) :
    D.comp (barObjIso F M N 0).hom ((barSimp (mapRightMod F M) (mapLeftMod F N)).face 0 0) =
      D.comp (F.map ((barSimp M N).face 0 0)) (barObjIso F M N 1).hom := by
  have h0 : (0 : Fin 2) = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext (Nat.zero_mod 2)
  rw [h0]
  change D.comp (D.comp (F.mapTensor M.carrier N.carrier).hom (D.tensorHom (D.id _) (D.id _)))
      (D.comp (D.tensorHom (D.comp (F.map M.act) (F.mapTensor M.carrier A.carrier).hom) (D.id _))
        (D.assoc _ _ _).inv) =
    D.comp (F.map (C.comp (C.tensorHom M.act (C.id N.carrier)) (C.assoc M.carrier A.carrier N.carrier).inv))
      (D.comp (F.mapTensor M.carrier (C.tensorObj A.carrier N.carrier)).hom
        (D.tensorHom (D.id _) (D.comp (F.mapTensor A.carrier N.carrier).hom (D.tensorHom (D.id _) (D.id _)))))
  rw [D.tensor_id, D.comp_id, D.tensor_id, D.comp_id]
  have hAssocInv :
      D.comp (F.map (C.assoc M.carrier A.carrier N.carrier).inv)
        (D.comp (F.mapTensor M.carrier (C.tensorObj A.carrier N.carrier)).hom
          (D.tensorHom (D.id _) (F.mapTensor A.carrier N.carrier).hom)) =
      D.comp (F.mapTensor (C.tensorObj M.carrier A.carrier) N.carrier).hom
        (D.comp (D.tensorHom (F.mapTensor M.carrier A.carrier).hom (D.id _))
          (D.assoc (F.obj M.carrier) (F.obj A.carrier) (F.obj N.carrier)).inv) := by
    have ha := F.mapAssoc M.carrier A.carrier N.carrier
    have h1 := congrArg (fun u => D.comp (F.map (C.assoc _ _ _).inv) (D.comp u (D.assoc _ _ _).inv)) ha
    rw [← D.comp_assoc, ← D.comp_assoc (F.map (C.assoc _ _ _).inv), ← F.map_comp,
      (C.assoc _ _ _).inv_hom, F.map_id, D.id_comp] at h1
    simp only [D.comp_assoc] at h1
    rw [(D.assoc _ _ _).hom_inv, D.comp_id] at h1
    exact h1.symm
  rw [F.map_comp, D.comp_assoc, hAssocInv, ← D.comp_assoc (F.map (C.tensorHom M.act _)),
    F.mapTensor_natural, F.map_id]
  simp only [D.comp_assoc]
  congr 1
  rw [← D.comp_assoc (D.tensorHom (F.map M.act) _), ← D.tensor_comp, D.id_comp]

private theorem barObjIso_comm_face01 {C D : MonCat} (F : MonFunctor C D) {A : MonoidObj C}
    (M : RightMod A) (N : LeftMod A) :
    D.comp (barObjIso F M N 0).hom
        ((barSimp (mapRightMod F M) (mapLeftMod F N)).face 0 ⟨1, by omega⟩) =
      D.comp (F.map ((barSimp M N).face 0 ⟨1, by omega⟩)) (barObjIso F M N 1).hom := by
  change D.comp (D.comp (F.mapTensor M.carrier N.carrier).hom (D.tensorHom (D.id _) (D.id _)))
      (D.tensorHom (D.id _) (D.comp (F.map N.act) (F.mapTensor A.carrier N.carrier).hom)) =
    D.comp (F.map (C.tensorHom (C.id M.carrier) N.act))
      (D.comp (F.mapTensor M.carrier (C.tensorObj A.carrier N.carrier)).hom
        (D.tensorHom (D.id _) (D.comp (F.mapTensor A.carrier N.carrier).hom (D.tensorHom (D.id _) (D.id _)))))
  rw [D.tensor_id, D.comp_id, D.tensor_id, D.comp_id, ← D.comp_assoc, F.mapTensor_natural,
    F.map_id, D.comp_assoc, ← D.tensor_comp, D.id_comp]

/-! ### Section 3: Part 1 — Functoriality (identity and composition laws) of `α_F` -/

private theorem barComparison_id_isIso (C : MonCat) (A : MonoidObj C)
    (M : RightMod A) (N : LeftMod A)
    (col : SimpColimit (barSimp M N))
    (colId : SimpColimit (barSimp (mapRightMod (MonFunctor.id C) M)
      (mapLeftMod (MonFunctor.id C) N))) :
    IsIso (barComparison (MonFunctor.id C) M N col colId) := by
  rw [isReflCoeq_iff_barComparison_isIso]
  have h0 : (barObjIso (MonFunctor.id C) M N 0).hom = C.id (C.tensorObj M.carrier N.carrier) := by
    change C.comp (C.id _) (C.tensorHom (C.id _) (C.id _)) = C.id _
    rw [C.tensor_id, C.id_comp]
  have hd0 : (barSimp (mapRightMod (MonFunctor.id C) M) (mapLeftMod (MonFunctor.id C) N)).face 0 0 =
      (barSimp M N).face 0 0 := by
    have h0' : (0 : Fin 2) = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext (Nat.zero_mod 2)
    rw [h0']
    change C.comp (C.tensorHom (C.comp M.act (C.id _)) (C.id _)) (C.assoc _ _ _).inv =
      C.comp (C.tensorHom M.act (C.id _)) (C.assoc _ _ _).inv
    rw [C.comp_id]
  have hd1 : (barSimp (mapRightMod (MonFunctor.id C) M) (mapLeftMod (MonFunctor.id C) N)).face 0 ⟨1, by omega⟩ =
      (barSimp M N).face 0 ⟨1, by omega⟩ := by
    change C.tensorHom (C.id _) (C.comp N.act (C.id _)) = C.tensorHom (C.id _) N.act
    rw [C.comp_id]
  have hrc : IsReflCoequalizer
      ((barSimp M N).face 0 0) ((barSimp M N).face 0 ⟨1, by omega⟩) ((barSimp M N).degen 0 0)
      col.cocone.pt (col.cocone.app 0) :=
    reflCoeq_to_isReflCoeq (simpColimitToReflCoeq col)
  have hπ : C.comp ((MonFunctor.id C).map (col.cocone.app 0)) (barObjIso (MonFunctor.id C) M N 0).hom =
      col.cocone.app 0 := by
    rw [h0]
    exact C.comp_id _
  rw [hd0, hd1, hπ]
  exact hrc

private theorem barComparison_comp_law (C D E : MonCat) (F : MonFunctor C D) (G : MonFunctor D E)
    (A : MonoidObj C) (M : RightMod A) (N : LeftMod A)
    (colC : SimpColimit (barSimp M N))
    (colD : SimpColimit (barSimp (mapRightMod F M) (mapLeftMod F N)))
    (colE : SimpColimit (barSimp (mapRightMod (MonFunctor.comp G F) M)
      (mapLeftMod (MonFunctor.comp G F) N)))
    (colE' : SimpColimit (barSimp (mapRightMod G (mapRightMod F M))
      (mapLeftMod G (mapLeftMod F N)))) :
    ∃ iso : Iso E.toCat colE.cocone.pt colE'.cocone.pt,
      barComparison (MonFunctor.comp G F) M N colC colE =
        E.comp (G.map (barComparison F M N colC colD))
          (E.comp (barComparison G (mapRightMod F M) (mapLeftMod F N) colD colE') iso.hom) := by
  have hd0 : (barSimp (mapRightMod (MonFunctor.comp G F) M) (mapLeftMod (MonFunctor.comp G F) N)).face 0 0 =
      (barSimp (mapRightMod G (mapRightMod F M)) (mapLeftMod G (mapLeftMod F N))).face 0 0 := by
    have h0' : (0 : Fin 2) = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext (Nat.zero_mod 2)
    rw [h0']
    change E.comp (E.tensorHom (E.comp (G.map (F.map M.act))
        (E.comp (G.map (F.mapTensor M.carrier A.carrier).hom) (G.mapTensor _ _).hom)) (E.id _))
        (E.assoc _ _ _).inv =
      E.comp (E.tensorHom (E.comp (G.map (D.comp (F.map M.act) (F.mapTensor M.carrier A.carrier).hom))
        (G.mapTensor _ _).hom) (E.id _)) (E.assoc _ _ _).inv
    rw [G.map_comp, E.comp_assoc]
  have hd1 : (barSimp (mapRightMod (MonFunctor.comp G F) M) (mapLeftMod (MonFunctor.comp G F) N)).face 0 ⟨1, by omega⟩ =
      (barSimp (mapRightMod G (mapRightMod F M)) (mapLeftMod G (mapLeftMod F N))).face 0 ⟨1, by omega⟩ := by
    change E.tensorHom (E.id _) (E.comp (G.map (F.map N.act))
        (E.comp (G.map (F.mapTensor A.carrier N.carrier).hom) (G.mapTensor _ _).hom)) =
      E.tensorHom (E.id _) (E.comp (G.map (D.comp (F.map N.act) (F.mapTensor A.carrier N.carrier).hom))
        (G.mapTensor _ _).hom)
    rw [G.map_comp, E.comp_assoc]
  have hCondE' : E.comp (colE'.cocone.app 0)
      ((barSimp (mapRightMod (MonFunctor.comp G F) M) (mapLeftMod (MonFunctor.comp G F) N)).face 0 0) =
      E.comp (colE'.cocone.app 0)
      ((barSimp (mapRightMod (MonFunctor.comp G F) M) (mapLeftMod (MonFunctor.comp G F) N)).face 0 ⟨1, by omega⟩) := by
    rw [hd0, hd1]
    exact (simpColimitToReflCoeq colE').cond
  have hCondE : E.comp (colE.cocone.app 0)
      ((barSimp (mapRightMod G (mapRightMod F M)) (mapLeftMod G (mapLeftMod F N))).face 0 0) =
      E.comp (colE.cocone.app 0)
      ((barSimp (mapRightMod G (mapRightMod F M)) (mapLeftMod G (mapLeftMod F N))).face 0 ⟨1, by omega⟩) := by
    rw [← hd0, ← hd1]
    exact (simpColimitToReflCoeq colE).cond
  let u : E.Hom colE.cocone.pt colE'.cocone.pt :=
    (simpColimitToReflCoeq colE).desc (colE'.cocone.app 0) hCondE'
  let v : E.Hom colE'.cocone.pt colE.cocone.pt :=
    (simpColimitToReflCoeq colE').desc (colE.cocone.app 0) hCondE
  have hu : E.comp u (colE.cocone.app 0) = colE'.cocone.app 0 :=
    (simpColimitToReflCoeq colE).fac (colE'.cocone.app 0) hCondE'
  have hv : E.comp v (colE'.cocone.app 0) = colE.cocone.app 0 :=
    (simpColimitToReflCoeq colE').fac (colE.cocone.app 0) hCondE
  have hvu : E.comp v u = E.id colE.cocone.pt := by
    apply simpColimit_uniq_zero colE
    have h1 : E.comp (E.comp v u) (colE.cocone.app 0) = E.comp v (E.comp u (colE.cocone.app 0)) :=
      E.comp_assoc v u (colE.cocone.app 0)
    exact h1.trans ((congrArg (E.comp v) hu).trans (hv.trans (E.id_comp _).symm))
  have huv : E.comp u v = E.id colE'.cocone.pt := by
    apply simpColimit_uniq_zero colE'
    have h1 : E.comp (E.comp u v) (colE'.cocone.app 0) = E.comp u (E.comp v (colE'.cocone.app 0)) :=
      E.comp_assoc u v (colE'.cocone.app 0)
    exact h1.trans ((congrArg (E.comp u) hv).trans (hu.trans (E.id_comp _).symm))
  refine ⟨⟨u, v, hvu, huv⟩, ?_⟩
  apply simpColimit_uniq_zero colE
  have hLHS : E.comp (barComparison (MonFunctor.comp G F) M N colC colE) (colE.cocone.app 0) =
      E.comp (G.map (F.map (colC.cocone.app 0))) (barObjIso (MonFunctor.comp G F) M N 0).hom :=
    colE.fac (barImageCocone (MonFunctor.comp G F) M N colC.cocone) 0
  have hE'fac : E.comp (barComparison G (mapRightMod F M) (mapLeftMod F N) colD colE')
      (colE'.cocone.app 0) =
      E.comp (G.map (colD.cocone.app 0))
        (barObjIso G (mapRightMod F M) (mapLeftMod F N) 0).hom :=
    colE'.fac (barImageCocone G (mapRightMod F M) (mapLeftMod F N) colD.cocone) 0
  have hDfac : D.comp (barComparison F M N colC colD) (colD.cocone.app 0) =
      D.comp (F.map (colC.cocone.app 0)) (barObjIso F M N 0).hom :=
    colD.fac (barImageCocone F M N colC.cocone) 0
  have hRHS : E.comp (E.comp (G.map (barComparison F M N colC colD))
        (E.comp (barComparison G (mapRightMod F M) (mapLeftMod F N) colD colE') u))
        (colE.cocone.app 0) =
      E.comp (G.map (F.map (colC.cocone.app 0)))
        (E.comp (G.map (barObjIso F M N 0).hom)
          (barObjIso G (mapRightMod F M) (mapLeftMod F N) 0).hom) := by
    have s1 : E.comp (E.comp (G.map (barComparison F M N colC colD))
          (E.comp (barComparison G (mapRightMod F M) (mapLeftMod F N) colD colE') u))
          (colE.cocone.app 0) =
        E.comp (G.map (barComparison F M N colC colD))
          (E.comp (barComparison G (mapRightMod F M) (mapLeftMod F N) colD colE')
            (E.comp u (colE.cocone.app 0))) := by
      simp only [E.comp_assoc]
    have s2 : E.comp (G.map (barComparison F M N colC colD))
          (E.comp (barComparison G (mapRightMod F M) (mapLeftMod F N) colD colE')
            (colE'.cocone.app 0)) =
        E.comp (G.map (barComparison F M N colC colD))
          (E.comp (G.map (colD.cocone.app 0))
            (barObjIso G (mapRightMod F M) (mapLeftMod F N) 0).hom) :=
      congrArg (E.comp (G.map (barComparison F M N colC colD))) hE'fac
    have s3 : E.comp (G.map (barComparison F M N colC colD))
          (E.comp (G.map (colD.cocone.app 0))
            (barObjIso G (mapRightMod F M) (mapLeftMod F N) 0).hom) =
        E.comp (G.map (F.map (colC.cocone.app 0)))
          (E.comp (G.map (barObjIso F M N 0).hom)
            (barObjIso G (mapRightMod F M) (mapLeftMod F N) 0).hom) := by
      rw [← E.comp_assoc, ← G.map_comp, hDfac, G.map_comp, E.comp_assoc]
    exact s1.trans ((congrArg (fun x => E.comp (G.map (barComparison F M N colC colD))
      (E.comp (barComparison G (mapRightMod F M) (mapLeftMod F N) colD colE') x)) hu).trans
      (s2.trans s3))
  have hIso0 : (barObjIso (MonFunctor.comp G F) M N 0).hom =
      E.comp (G.map (barObjIso F M N 0).hom)
        (barObjIso G (mapRightMod F M) (mapLeftMod F N) 0).hom := by
    change E.comp (E.comp (G.map (F.mapTensor M.carrier N.carrier).hom) (G.mapTensor _ _).hom)
        (E.tensorHom (E.id _) (E.id _)) =
      E.comp (G.map (D.comp (F.mapTensor M.carrier N.carrier).hom (D.tensorHom (D.id _) (D.id _))))
        (E.comp (G.mapTensor _ _).hom (E.tensorHom (E.id _) (E.id _)))
    rw [E.tensor_id, E.comp_id, D.tensor_id, D.comp_id, E.comp_id]
  exact hLHS.trans ((congrArg (E.comp (G.map (F.map (colC.cocone.app 0)))) hIso0).trans hRHS.symm)

/-! ### Section 4: Part 3 — Three sufficient criteria -/

private theorem leftAdjoint_preserves_reflCoeq {C D : Cat} (F : CatFunctor C D) (R : CatFunctor D C)
    (adj : Adjunction F R) {X₀ X₁ : C.Obj} {d₀ d₁ : C.Hom X₁ X₀} {s₀ : C.Hom X₀ X₁}
    (rc : ReflCoequalizer d₀ d₁ s₀) :
    IsReflCoequalizer (F.map d₀) (F.map d₁) (F.map s₀) (F.obj rc.pt) (F.map rc.π) := by
  refine ⟨by rw [← F.map_comp, rc.cond, F.map_comp], ?_⟩
  intro Z f hf
  have hRight : C.comp (adj.toRight f) d₀ = C.comp (adj.toRight f) d₁ := by
    rw [← adj.natural_left, ← adj.natural_left, hf]
  refine ⟨adj.toLeft (rc.desc (adj.toRight f) hRight), ?_, ?_⟩
  · have h1 : adj.toRight (D.comp (adj.toLeft (rc.desc (adj.toRight f) hRight)) (F.map rc.π)) =
        adj.toRight f := by
      rw [adj.natural_left, adj.right_inv, rc.fac]
    have h2 := congrArg adj.toLeft h1
    rw [adj.left_inv, adj.left_inv] at h2
    exact h2
  · intro m hm
    have h1 : adj.toRight m = rc.desc (adj.toRight f) hRight := by
      apply rc.uniq (adj.toRight f) hRight
      rw [← adj.natural_left, hm]
    have h2 := congrArg adj.toLeft h1
    rw [adj.left_inv] at h2
    exact h2

private theorem leftAdjoint_preserves_bar (C D : MonCat) (F : MonFunctor C D)
    (R : CatFunctor D.toCat C.toCat) (hAdj : Nonempty (Adjunction F.toCatFunctor R))
    (A : MonoidObj C) (M : RightMod A) (N : LeftMod A)
    (colC : SimpColimit (barSimp M N))
    (colD : SimpColimit (barSimp (mapRightMod F M) (mapLeftMod F N))) :
    IsIso (barComparison F M N colC colD) := by
  rcases hAdj with ⟨adj⟩
  rw [isReflCoeq_iff_barComparison_isIso]
  have hF := leftAdjoint_preserves_reflCoeq F.toCatFunctor R adj (simpColimitToReflCoeq colC)
  exact isReflCoeq_transfer_iso (barObjIso F M N 0) (barObjIso F M N 1)
    (barObjIso_comm_face00 F M N) (barObjIso_comm_face01 F M N) hF

private abbrev splitSimp_to_reflCoeq {C : Cat} {X : SimpObj C} (sp : SplitSimpObj X) :
    ReflCoequalizer (X.face 0 0) (X.face 0 ⟨1, by omega⟩) (X.degen 0 0) where
  pt := sp.augObj
  π := sp.aug
  cond := sp.aug_coeq
  desc f _ := C.comp f sp.splitAug
  fac f hf := by
    rw [C.comp_assoc, ← sp.face1_split0, ← C.comp_assoc, ← hf, C.comp_assoc,
      sp.face0_split0, C.comp_id]
  uniq f _ m hm := by
    rw [← hm, C.comp_assoc, sp.aug_splitAug, C.comp_id]

private def mapSplitSimpObj {C D : Cat} (F : CatFunctor C D) {X : SimpObj C}
    (sp : SplitSimpObj X) : SplitSimpObj (mapSimpObj F X) where
  augObj := F.obj sp.augObj
  aug := F.map sp.aug
  aug_coeq := by
    change D.comp (F.map sp.aug) (F.map (X.face 0 0)) =
      D.comp (F.map sp.aug) (F.map (X.face 0 ⟨1, by omega⟩))
    rw [← F.map_comp, sp.aug_coeq, F.map_comp]
  splitAug := F.map sp.splitAug
  aug_splitAug := by
    change D.comp (F.map sp.aug) (F.map sp.splitAug) = D.id (F.obj sp.augObj)
    rw [← F.map_comp, sp.aug_splitAug, F.map_id]
  split0 := F.map sp.split0
  face0_split0 := by
    change D.comp (F.map (X.face 0 0)) (F.map sp.split0) = D.id (F.obj (X.obj 0))
    rw [← F.map_comp, sp.face0_split0, F.map_id]
  face1_split0 := by
    change D.comp (F.map (X.face 0 ⟨1, by omega⟩)) (F.map sp.split0) =
      D.comp (F.map sp.splitAug) (F.map sp.aug)
    rw [← F.map_comp, sp.face1_split0, F.map_comp]

private theorem splitSimp_preserved_by_all_functors (C D : Cat) (F : CatFunctor C D)
    (X : SimpObj C) (hsp : Nonempty (SplitSimpObj X)) :
    Nonempty (SimpColimit X) ∧ Nonempty (SimpColimit (mapSimpObj F X)) := by
  rcases hsp with ⟨sp⟩
  exact ⟨⟨reflCoeqToSimpColimit (splitSimp_to_reflCoeq sp)⟩,
    ⟨reflCoeqToSimpColimit (splitSimp_to_reflCoeq (mapSplitSimpObj F sp))⟩⟩

private theorem splitBar_preserved_by_all_monFunctors (C D : MonCat) (F : MonFunctor C D)
    (A : MonoidObj C) (M : RightMod A) (N : LeftMod A)
    (colC : SimpColimit (barSimp M N))
    (colD : SimpColimit (barSimp (mapRightMod F M) (mapLeftMod F N)))
    (hsp : Nonempty (SplitSimpObj (barSimp M N))) :
    IsIso (barComparison F M N colC colD) := by
  rcases hsp with ⟨sp⟩
  rw [isReflCoeq_iff_barComparison_isIso]
  let rcSplit := splitSimp_to_reflCoeq sp
  let rcC := simpColimitToReflCoeq colC
  let u : C.Hom sp.augObj colC.cocone.pt := rcSplit.desc rcC.π rcC.cond
  let v : C.Hom colC.cocone.pt sp.augObj := rcC.desc rcSplit.π rcSplit.cond
  have hu : C.comp u sp.aug = colC.cocone.app 0 := rcSplit.fac rcC.π rcC.cond
  have hv : C.comp v (colC.cocone.app 0) = sp.aug := rcC.fac rcSplit.π rcSplit.cond
  have hvu : C.comp v u = C.id sp.augObj := by
    have h1 : C.comp (C.comp v u) sp.aug = sp.aug := by rw [C.comp_assoc, hu, hv]
    exact (rcSplit.uniq sp.aug sp.aug_coeq (C.comp v u) h1).trans
      (rcSplit.uniq sp.aug sp.aug_coeq (C.id _) (C.id_comp _)).symm
  have huv : C.comp u v = C.id colC.cocone.pt := by
    have h1 : C.comp (C.comp u v) (colC.cocone.app 0) = colC.cocone.app 0 := by
      rw [C.comp_assoc, hv, hu]
    exact (rcC.uniq rcC.π rcC.cond (C.comp u v) h1).trans
      (rcC.uniq rcC.π rcC.cond (C.id _) (C.id_comp _)).symm
  have hFuIso : IsIso (F.map u) :=
    ⟨F.map v, by rw [← F.map_comp, hvu, F.map_id], by rw [← F.map_comp, huv, F.map_id]⟩
  have hFuπ : D.comp (F.map u) (F.map sp.aug) = F.map (colC.cocone.app 0) := by
    rw [← F.map_comp, hu]
  let rcFSplit : ReflCoequalizer (F.map ((barSimp M N).face 0 0))
      (F.map ((barSimp M N).face 0 ⟨1, by omega⟩))
      (F.map ((barSimp M N).degen 0 0)) :=
    splitSimp_to_reflCoeq (mapSplitSimpObj F.toCatFunctor sp)
  have hFrc : IsReflCoequalizer (F.map ((barSimp M N).face 0 0))
      (F.map ((barSimp M N).face 0 ⟨1, by omega⟩))
      (F.map ((barSimp M N).degen 0 0)) (F.obj colC.cocone.pt) (F.map (colC.cocone.app 0)) :=
    isReflCoeq_of_iso_pt rcFSplit rfl rfl (F.map u) hFuπ hFuIso
  exact isReflCoeq_transfer_iso (barObjIso F M N 0) (barObjIso F M N 1)
    (barObjIso_comm_face00 F M N) (barObjIso_comm_face01 F M N) hFrc

private theorem conservative_reflects_bar (C D E : MonCat) (F : MonFunctor C D) (G : MonFunctor D E)
    (hCons : IsConservative G.toCatFunctor)
    (A : MonoidObj C) (M : RightMod A) (N : LeftMod A)
    (colC : SimpColimit (barSimp M N))
    (colD : SimpColimit (barSimp (mapRightMod F M) (mapLeftMod F N)))
    (colE : SimpColimit (barSimp (mapRightMod (MonFunctor.comp G F) M)
      (mapLeftMod (MonFunctor.comp G F) N)))
    (colE' : SimpColimit (barSimp (mapRightMod G (mapRightMod F M))
      (mapLeftMod G (mapLeftMod F N))))
    (hGF : IsIso (barComparison (MonFunctor.comp G F) M N colC colE))
    (hG : IsIso (barComparison G (mapRightMod F M) (mapLeftMod F N) colD colE')) :
    IsIso (barComparison F M N colC colD) := by
  rcases barComparison_comp_law C D E F G A M N colC colD colE colE' with ⟨iso, hLaw⟩
  rw [hLaw] at hGF
  have hRight : IsIso (E.comp (barComparison G (mapRightMod F M) (mapLeftMod F N) colD colE')
      iso.hom) :=
    isIso_comp hG (iso_to_isIso iso)
  have hGMap : IsIso (G.map (barComparison F M N colC colD)) :=
    isIso_of_comp_right hGF hRight
  exact hCons (barComparison F M N colC colD) hGMap

/-! ### Section 5: Part 4a — `X ↦ X × X` on `Set` preserves all bar constructions but not binary coproducts -/

private def setMonCat : MonCat where
  Obj := Type
  Hom X Y := X → Y
  id _ := fun x => x
  comp g f := fun x => g (f x)
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl
  tensorObj X Y := X × Y
  tensorHom f g := fun p => (f p.1, g p.2)
  tensor_id _ _ := rfl
  tensor_comp _ _ _ _ := rfl
  unit := PUnit
  assoc _ _ _ :=
    { hom := fun p => (p.1.1, (p.1.2, p.2))
      inv := fun p => ((p.1, p.2.1), p.2.2)
      inv_hom := rfl
      hom_inv := rfl }
  assoc_natural _ _ _ := rfl
  leftUnitor _ :=
    { hom := fun p => p.2
      inv := fun x => (PUnit.unit, x)
      inv_hom := rfl
      hom_inv := rfl }
  leftUnitor_natural _ := rfl
  rightUnitor _ :=
    { hom := fun p => p.1
      inv := fun x => (x, PUnit.unit)
      inv_hom := rfl
      hom_inv := rfl }
  rightUnitor_natural _ := rfl
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

private def squareMonFunctor : MonFunctor setMonCat setMonCat where
  obj X := X × X
  map f := fun p => (f p.1, f p.2)
  map_id _ := rfl
  map_comp _ _ := rfl
  mapUnit :=
    { hom := fun _ => (PUnit.unit, PUnit.unit)
      inv := fun _ => PUnit.unit
      inv_hom := rfl
      hom_inv := rfl }
  mapTensor _ _ :=
    { hom := fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))
      inv := fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))
      inv_hom := rfl
      hom_inv := rfl }
  mapTensor_natural _ _ := rfl
  mapAssoc _ _ _ := rfl
  mapLeftUnitor _ := rfl
  mapRightUnitor _ := rfl

private theorem square_preserves_reflCoeq {X₀ X₁ : Type}
    (d₀ d₁ : X₁ → X₀) (s₀ : X₀ → X₁)
    (hs₀ : ∀ x : X₀, d₀ (s₀ x) = x) (hs₁ : ∀ x : X₀, d₁ (s₀ x) = x)
    (rc : @ReflCoequalizer setMonCat.toCat X₀ X₁ d₀ d₁ s₀) :
    @IsReflCoequalizer setMonCat.toCat (X₀ × X₀) (X₁ × X₁)
      (fun p => (d₀ p.1, d₀ p.2)) (fun p => (d₁ p.1, d₁ p.2)) (fun p => (s₀ p.1, s₀ p.2))
      (rc.pt × rc.pt) (fun p => (rc.π p.1, rc.π p.2)) := by
  have hCondPt : ∀ x : X₁, rc.π (d₀ x) = rc.π (d₁ x) := fun x => congrFun rc.cond x
  refine ⟨funext fun p => Prod.ext (hCondPt p.1) (hCondPt p.2), ?_⟩
  intro Z f hf
  have hfPt : ∀ x y : X₁, f (d₀ x, d₀ y) = f (d₁ x, d₁ y) := fun x y => congrFun hf (x, y)
  have hRight : ∀ a : X₀,
      setMonCat.comp (fun b => f (a, b)) d₀ = setMonCat.comp (fun b => f (a, b)) d₁ := by
    intro a
    funext y
    change f (a, d₀ y) = f (a, d₁ y)
    have h1 : f (a, d₀ y) = f (d₀ (s₀ a), d₀ y) := by rw [hs₀ a]
    have h2 : f (d₁ (s₀ a), d₁ y) = f (a, d₁ y) := by rw [hs₁ a]
    exact h1.trans ((hfPt (s₀ a) y).trans h2)
  let Φ : X₀ → (rc.pt → Z) := fun a => rc.desc (fun b => f (a, b)) (hRight a)
  have hΦfac : ∀ (a b : X₀), Φ a (rc.π b) = f (a, b) :=
    fun a b => congrFun (rc.fac (fun b => f (a, b)) (hRight a)) b
  have hΦ : setMonCat.comp Φ d₀ = setMonCat.comp Φ d₁ := by
    funext x
    change Φ (d₀ x) = Φ (d₁ x)
    have h1 : setMonCat.comp (Φ (d₀ x)) rc.π = (fun b => f (d₁ x, b)) := by
      funext b
      change Φ (d₀ x) (rc.π b) = f (d₁ x, b)
      rw [hΦfac]
      have h2 : f (d₀ x, b) = f (d₀ x, d₀ (s₀ b)) := by rw [hs₀ b]
      have h3 : f (d₁ x, d₁ (s₀ b)) = f (d₁ x, b) := by rw [hs₁ b]
      exact h2.trans ((hfPt x (s₀ b)).trans h3)
    exact rc.uniq (fun b => f (d₁ x, b)) (hRight (d₁ x)) (Φ (d₀ x)) h1
  let m : rc.pt × rc.pt → Z := fun p => rc.desc Φ hΦ p.1 p.2
  refine ⟨m, ?_, ?_⟩
  · funext p
    change rc.desc Φ hΦ (rc.π p.1) (rc.π p.2) = f p
    have h1 : rc.desc Φ hΦ (rc.π p.1) = Φ p.1 := congrFun (rc.fac Φ hΦ) p.1
    rw [h1, hΦfac]
  · intro m' hm'
    have hCur : (fun q₁ q₂ => m' (q₁, q₂)) = rc.desc Φ hΦ := by
      apply rc.uniq Φ hΦ
      funext a
      change (fun q₂ => m' (rc.π a, q₂)) = Φ a
      apply rc.uniq (fun b => f (a, b)) (hRight a)
      funext b
      exact congrFun hm' (a, b)
    funext p
    change m' p = rc.desc Φ hΦ p.1 p.2
    rw [← hCur]

private theorem square_preserves_all_bars (A : MonoidObj setMonCat)
    (M : RightMod A) (N : LeftMod A)
    (colC : SimpColimit (barSimp M N))
    (colD : SimpColimit (barSimp (mapRightMod squareMonFunctor M)
      (mapLeftMod squareMonFunctor N))) :
    IsIso (barComparison squareMonFunctor M N colC colD) := by
  rw [isReflCoeq_iff_barComparison_isIso]
  have hs0 : ∀ x, ((barSimp M N).face 0 0) (((barSimp M N).degen 0 0) x) = x :=
    fun x => congrFun ((barSimp M N).face_zero_degen_zero 0) x
  have hs1 : ∀ x, ((barSimp M N).face 0 ⟨1, by omega⟩) (((barSimp M N).degen 0 0) x) = x :=
    fun x => congrFun ((barSimp M N).face_one_degen_zero 0) x
  have hSq : IsReflCoequalizer
      (squareMonFunctor.map ((barSimp M N).face 0 0))
      (squareMonFunctor.map ((barSimp M N).face 0 ⟨1, by omega⟩))
      (squareMonFunctor.map ((barSimp M N).degen 0 0))
      (squareMonFunctor.obj colC.cocone.pt)
      (squareMonFunctor.map (colC.cocone.app 0)) :=
    square_preserves_reflCoeq
      ((barSimp M N).face 0 0) ((barSimp M N).face 0 ⟨1, by omega⟩) ((barSimp M N).degen 0 0)
      hs0 hs1 (simpColimitToReflCoeq colC)
  exact isReflCoeq_transfer_iso (barObjIso squareMonFunctor M N 0)
    (barObjIso squareMonFunctor M N 1)
    (barObjIso_comm_face00 squareMonFunctor M N)
    (barObjIso_comm_face01 squareMonFunctor M N) hSq

private def setBinaryCoproduct (X Y : Type) : BinaryCoproduct setMonCat.toCat X Y where
  pt := Sum X Y
  inl := Sum.inl
  inr := Sum.inr
  desc f g := fun s => Sum.casesOn s f g
  fac_inl _ _ := rfl
  fac_inr _ _ := rfl
  uniq _ _ m h1 h2 := by
    funext s
    cases s with
    | inl x => exact congrFun h1 x
    | inr y => exact congrFun h2 y

private theorem square_not_preserves_binaryCoproducts :
    ¬ PreservesBinaryCoproducts squareMonFunctor.toCatFunctor := by
  intro hPres
  have hIso := hPres PUnit PUnit (setBinaryCoproduct PUnit PUnit)
    (setBinaryCoproduct (PUnit × PUnit) (PUnit × PUnit))
  rcases hIso with ⟨g, _, hfg⟩
  let u := (setBinaryCoproduct (PUnit × PUnit) (PUnit × PUnit)).desc
    (squareMonFunctor.map (setBinaryCoproduct PUnit PUnit).inl)
    (squareMonFunctor.map (setBinaryCoproduct PUnit PUnit).inr)
  have hu : ∀ s : Sum (PUnit × PUnit) (PUnit × PUnit),
      (u s).1 = (u s).2 := by
    intro s
    cases s with
    | inl _ => rfl
    | inr _ => rfl
  have hHit : u (g (Sum.inl PUnit.unit, Sum.inr PUnit.unit)) =
      (Sum.inl PUnit.unit, Sum.inr PUnit.unit) :=
    congrFun hfg (Sum.inl PUnit.unit, Sum.inr PUnit.unit)
  have hEq := hu (g (Sum.inl PUnit.unit, Sum.inr PUnit.unit))
  rw [hHit] at hEq
  cases hEq

/-! ### Section 6: Part 4b — `(-)^{ℤ/2} : ℤ/2-Set → Set` fails to preserve a concrete bar construction -/

private structure Z2Obj where
  carrier : Type
  inv : carrier → carrier
  inv_inv : ∀ x : carrier, inv (inv x) = x

private structure Z2Hom (X Y : Z2Obj) where
  fn : X.carrier → Y.carrier
  equivar : ∀ x : X.carrier, fn (X.inv x) = Y.inv (fn x)

private theorem Z2Hom.ext {X Y : Z2Obj} {f g : Z2Hom X Y} (h : ∀ x, f.fn x = g.fn x) : f = g := by
  cases f
  cases g
  have hfn : _ = _ := funext h
  cases hfn
  rfl

private def z2SetMonCat : MonCat where
  Obj := Z2Obj
  Hom := Z2Hom
  id X := ⟨fun x => x, fun _ => rfl⟩
  comp g f := ⟨fun x => g.fn (f.fn x), fun x => by rw [f.equivar, g.equivar]⟩
  id_comp _ := Z2Hom.ext (fun _ => rfl)
  comp_id _ := Z2Hom.ext (fun _ => rfl)
  comp_assoc _ _ _ := Z2Hom.ext (fun _ => rfl)
  tensorObj X Y :=
    ⟨X.carrier × Y.carrier, fun p => (X.inv p.1, Y.inv p.2),
      fun p => Prod.ext (X.inv_inv p.1) (Y.inv_inv p.2)⟩
  tensorHom f g :=
    ⟨fun p => (f.fn p.1, g.fn p.2), fun p => Prod.ext (f.equivar p.1) (g.equivar p.2)⟩
  tensor_id _ _ := Z2Hom.ext (fun _ => rfl)
  tensor_comp _ _ _ _ := Z2Hom.ext (fun _ => rfl)
  unit := ⟨PUnit, fun _ => PUnit.unit, fun _ => rfl⟩
  assoc _ _ _ :=
    { hom := ⟨fun p => (p.1.1, (p.1.2, p.2)), fun _ => rfl⟩
      inv := ⟨fun p => ((p.1, p.2.1), p.2.2), fun _ => rfl⟩
      inv_hom := Z2Hom.ext (fun _ => rfl)
      hom_inv := Z2Hom.ext (fun _ => rfl) }
  assoc_natural _ _ _ := Z2Hom.ext (fun _ => rfl)
  leftUnitor _ :=
    { hom := ⟨fun p => p.2, fun _ => rfl⟩
      inv := ⟨fun x => (PUnit.unit, x), fun _ => rfl⟩
      inv_hom := Z2Hom.ext (fun _ => rfl)
      hom_inv := Z2Hom.ext (fun _ => rfl) }
  leftUnitor_natural _ := Z2Hom.ext (fun _ => rfl)
  rightUnitor _ :=
    { hom := ⟨fun p => p.1, fun _ => rfl⟩
      inv := ⟨fun x => (x, PUnit.unit), fun _ => rfl⟩
      inv_hom := Z2Hom.ext (fun _ => rfl)
      hom_inv := Z2Hom.ext (fun _ => rfl) }
  rightUnitor_natural _ := Z2Hom.ext (fun _ => rfl)
  pentagon _ _ _ _ := Z2Hom.ext (fun _ => rfl)
  triangle _ _ := Z2Hom.ext (fun _ => rfl)

private def fixedPointMonFunctor : MonFunctor z2SetMonCat setMonCat where
  obj X := { x : X.carrier // X.inv x = x }
  map f := fun x => ⟨f.fn x.val, by rw [← f.equivar, x.property]⟩
  map_id _ := rfl
  map_comp _ _ := rfl
  mapUnit :=
    { hom := fun _ => ⟨PUnit.unit, rfl⟩
      inv := fun _ => PUnit.unit
      inv_hom := rfl
      hom_inv := funext fun x => Subtype.ext rfl }
  mapTensor _ _ :=
    { hom := fun p => ⟨(p.1.val, p.2.val), Prod.ext p.1.property p.2.property⟩
      inv := fun p => (⟨p.val.1, congrArg Prod.fst p.property⟩,
        ⟨p.val.2, congrArg Prod.snd p.property⟩)
      inv_hom := rfl
      hom_inv := funext fun p => Subtype.ext rfl }
  mapTensor_natural _ _ := rfl
  mapAssoc _ _ _ := rfl
  mapLeftUnitor _ := rfl
  mapRightUnitor _ := rfl

private def z2BoolMonoid : MonoidObj z2SetMonCat where
  carrier := ⟨Bool, fun b => b, fun _ => rfl⟩
  mul := ⟨fun p => xor p.1 p.2, fun _ => rfl⟩
  one := ⟨fun _ => false, fun _ => rfl⟩
  mul_assoc := Z2Hom.ext fun p => by
    rcases p with ⟨⟨a, b⟩, c⟩
    cases a <;> cases b <;> cases c <;> rfl
  one_mul := Z2Hom.ext fun p => by
    rcases p with ⟨u, b⟩
    cases b <;> rfl
  mul_one := Z2Hom.ext fun p => by
    rcases p with ⟨b, u⟩
    cases b <;> rfl

private def z2FlipRightMod : RightMod z2BoolMonoid where
  carrier := ⟨Bool, Bool.not, fun b => by cases b <;> rfl⟩
  act := ⟨fun p => xor p.1 p.2, fun p => by
    rcases p with ⟨a, b⟩
    cases a <;> cases b <;> rfl⟩
  act_assoc := Z2Hom.ext fun p => by
    rcases p with ⟨⟨a, b⟩, c⟩
    cases a <;> cases b <;> cases c <;> rfl
  act_one := Z2Hom.ext fun p => by
    rcases p with ⟨b, u⟩
    cases b <;> rfl

private def z2TrivLeftMod : LeftMod z2BoolMonoid where
  carrier := ⟨PUnit, fun _ => PUnit.unit, fun _ => rfl⟩
  act := ⟨fun _ => PUnit.unit, fun _ => rfl⟩
  act_assoc := Z2Hom.ext fun _ => rfl
  one_act := Z2Hom.ext fun _ => rfl

private def z2BarColimit : SimpColimit (barSimp z2FlipRightMod z2TrivLeftMod) :=
  reflCoeqToSimpColimit
    { pt := ⟨PUnit, fun _ => PUnit.unit, fun _ => rfl⟩
      π := ⟨fun _ => PUnit.unit, fun _ => rfl⟩
      cond := Z2Hom.ext fun _ => rfl
      desc := fun {Z} f hf =>
        have hEq : f.fn (true, PUnit.unit) = f.fn (false, PUnit.unit) := by
          have h0 : (0 : Fin 2) = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext (Nat.zero_mod 2)
          have h1 := congrArg (fun g : Z2Hom _ Z => g.fn (false, (true, PUnit.unit))) hf
          rw [h0] at h1
          exact h1
        ⟨fun _ => f.fn (false, PUnit.unit), fun _ => by
          have hInv := f.equivar (false, PUnit.unit)
          change f.fn (true, PUnit.unit) = Z.inv (f.fn (false, PUnit.unit)) at hInv
          rw [← hInv, hEq]⟩
      fac := fun {Z} f hf => by
        have hEq : f.fn (true, PUnit.unit) = f.fn (false, PUnit.unit) := by
          have h0 : (0 : Fin 2) = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext (Nat.zero_mod 2)
          have h1 := congrArg (fun g : Z2Hom _ Z => g.fn (false, (true, PUnit.unit))) hf
          rw [h0] at h1
          exact h1
        apply Z2Hom.ext
        intro p
        rcases p with ⟨b, u⟩
        cases u
        cases b
        · rfl
        · exact hEq.symm
      uniq := fun {Z} f _ m hm => by
        apply Z2Hom.ext
        intro u
        cases u
        have h1 := congrArg (fun g : Z2Hom _ Z => g.fn (false, PUnit.unit)) hm
        exact h1 }

private def emptySetBarColimit :
    SimpColimit (barSimp (mapRightMod fixedPointMonFunctor z2FlipRightMod)
      (mapLeftMod fixedPointMonFunctor z2TrivLeftMod)) :=
  reflCoeqToSimpColimit
    { pt := Empty
      π := fun p => by
        rcases p.1 with ⟨b, hb⟩
        cases b <;> cases hb
      cond := funext fun p => by
        rcases p.1 with ⟨b, hb⟩
        cases b <;> cases hb
      desc := fun _ _ => Empty.elim
      fac := fun _ _ => funext fun p => by
        rcases p.1 with ⟨b, hb⟩
        cases b <;> cases hb
      uniq := fun _ _ m _ => funext fun e => Empty.elim e }

private theorem fixedPoint_counterexample :
    ∃ (C D : MonCat) (F : MonFunctor C D)
      (A : MonoidObj C) (M : RightMod A) (N : LeftMod A)
      (colC : SimpColimit (barSimp M N))
      (colD : SimpColimit (barSimp (mapRightMod F M) (mapLeftMod F N))),
      ¬ IsIso (barComparison F M N colC colD) := by
  refine ⟨z2SetMonCat, setMonCat, fixedPointMonFunctor,
    z2BoolMonoid, z2FlipRightMod, z2TrivLeftMod, z2BarColimit, emptySetBarColimit, ?_⟩
  rintro ⟨g, _, _⟩
  exact Empty.elim (g ⟨PUnit.unit, rfl⟩)

/-! ### Section 7: Assembly of the main theorem -/

private theorem main_proof :
    (∀ (C : MonCat) (A : MonoidObj C) (M : RightMod A) (N : LeftMod A)
        (col : SimpColimit (barSimp M N))
        (colId : SimpColimit (barSimp (mapRightMod (MonFunctor.id C) M)
          (mapLeftMod (MonFunctor.id C) N))),
      IsIso (barComparison (MonFunctor.id C) M N col colId)) ∧
    (∀ (C D E : MonCat) (F : MonFunctor C D) (G : MonFunctor D E)
        (A : MonoidObj C) (M : RightMod A) (N : LeftMod A)
        (colC : SimpColimit (barSimp M N))
        (colD : SimpColimit (barSimp (mapRightMod F M) (mapLeftMod F N)))
        (colE : SimpColimit (barSimp (mapRightMod (MonFunctor.comp G F) M)
          (mapLeftMod (MonFunctor.comp G F) N)))
        (colE' : SimpColimit (barSimp (mapRightMod G (mapRightMod F M))
          (mapLeftMod G (mapLeftMod F N)))),
      ∃ iso : Iso E.toCat colE.cocone.pt colE'.cocone.pt,
        barComparison (MonFunctor.comp G F) M N colC colE =
          E.comp (G.map (barComparison F M N colC colD))
            (E.comp (barComparison G (mapRightMod F M) (mapLeftMod F N) colD colE') iso.hom)) ∧
    (∀ (C : Cat) (X : SimpObj C),
      (Nonempty (SimpColimit X) ↔
        Nonempty (ReflCoequalizer (X.face 0 0) (X.face 0 ⟨1, by omega⟩) (X.degen 0 0)))) ∧
    (∀ (C D : MonCat) (F : MonFunctor C D) (A : MonoidObj C) (M : RightMod A) (N : LeftMod A)
        (colC : SimpColimit (barSimp M N))
        (colD : SimpColimit (barSimp (mapRightMod F M) (mapLeftMod F N))),
      IsIso (barComparison F M N colC colD) ↔
        IsReflCoequalizer
          ((barSimp (mapRightMod F M) (mapLeftMod F N)).face 0 0)
          ((barSimp (mapRightMod F M) (mapLeftMod F N)).face 0 ⟨1, by omega⟩)
          ((barSimp (mapRightMod F M) (mapLeftMod F N)).degen 0 0)
          (F.obj colC.cocone.pt)
          (D.comp (F.map (colC.cocone.app 0)) (barObjIso F M N 0).hom)) ∧
    (∀ (C D : MonCat) (F : MonFunctor C D) (R : CatFunctor D.toCat C.toCat),
      Nonempty (Adjunction F.toCatFunctor R) →
      ∀ (A : MonoidObj C) (M : RightMod A) (N : LeftMod A)
        (colC : SimpColimit (barSimp M N))
        (colD : SimpColimit (barSimp (mapRightMod F M) (mapLeftMod F N))),
      IsIso (barComparison F M N colC colD)) ∧
    (∀ (C D : Cat) (F : CatFunctor C D) (X : SimpObj C),
      Nonempty (SplitSimpObj X) →
      Nonempty (SimpColimit X) ∧ Nonempty (SimpColimit (mapSimpObj F X))) ∧
    (∀ (C D : MonCat) (F : MonFunctor C D) (A : MonoidObj C) (M : RightMod A) (N : LeftMod A)
        (colC : SimpColimit (barSimp M N))
        (colD : SimpColimit (barSimp (mapRightMod F M) (mapLeftMod F N))),
      Nonempty (SplitSimpObj (barSimp M N)) →
      IsIso (barComparison F M N colC colD)) ∧
    (∀ (C D E : MonCat) (F : MonFunctor C D) (G : MonFunctor D E),
      IsConservative G.toCatFunctor →
      ∀ (A : MonoidObj C) (M : RightMod A) (N : LeftMod A)
        (colC : SimpColimit (barSimp M N))
        (colD : SimpColimit (barSimp (mapRightMod F M) (mapLeftMod F N)))
        (colE : SimpColimit (barSimp (mapRightMod (MonFunctor.comp G F) M)
          (mapLeftMod (MonFunctor.comp G F) N)))
        (colE' : SimpColimit (barSimp (mapRightMod G (mapRightMod F M))
          (mapLeftMod G (mapLeftMod F N)))),
      IsIso (barComparison (MonFunctor.comp G F) M N colC colE) →
      IsIso (barComparison G (mapRightMod F M) (mapLeftMod F N) colD colE') →
      IsIso (barComparison F M N colC colD)) ∧
    (∃ (C D : MonCat) (F : MonFunctor C D),
      (∀ (A : MonoidObj C) (M : RightMod A) (N : LeftMod A)
          (colC : SimpColimit (barSimp M N))
          (colD : SimpColimit (barSimp (mapRightMod F M) (mapLeftMod F N))),
        IsIso (barComparison F M N colC colD)) ∧
      ¬ PreservesBinaryCoproducts F.toCatFunctor) ∧
    (∃ (C D : MonCat) (F : MonFunctor C D)
        (A : MonoidObj C) (M : RightMod A) (N : LeftMod A)
        (colC : SimpColimit (barSimp M N))
        (colD : SimpColimit (barSimp (mapRightMod F M) (mapLeftMod F N))),
      ¬ IsIso (barComparison F M N colC colD)) :=
  ⟨barComparison_id_isIso,
   barComparison_comp_law,
   fun _ _ => ⟨fun ⟨col⟩ => ⟨simpColimitToReflCoeq col⟩,
     fun ⟨rc⟩ => ⟨reflCoeqToSimpColimit rc⟩⟩,
   fun _ _ F _ M N colC colD => isReflCoeq_iff_barComparison_isIso F M N colC colD,
   leftAdjoint_preserves_bar,
   splitSimp_preserved_by_all_functors,
   splitBar_preserved_by_all_monFunctors,
   conservative_reflects_bar,
   ⟨setMonCat, setMonCat, squareMonFunctor, square_preserves_all_bars,
     square_not_preserves_binaryCoproducts⟩,
   fixedPoint_counterexample⟩

end OMA.P_mo_304621

theorem OMA.solution : type_of% @OMA.S_mo_304621.main :=
  OMA.P_mo_304621.main_proof
