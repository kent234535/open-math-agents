import OMAStatements.S_mo_165691

namespace OMA.P_mo_165691

open OMA.S_mo_165691

private lemma prepend_single {ι M : Type*} [AddCommGroup M] (i : ι) (w : List ι) (m : M) :
    prepend i (Finsupp.single w m) = Finsupp.single (i :: w) m :=
  Finsupp.embDomain_single ⟨List.cons i, List.cons_injective⟩ w m

private lemma differential_zero {ι M : Type*} [AddCommGroup M] (act : ι → M →+ M) :
    ∀ w : List ι, differential act w 0 = 0
  | [] => rfl
  | i :: w => by
    simp only [differential, map_zero, Finsupp.single_zero, differential_zero act w, sub_self]

private lemma differential_add {ι M : Type*} [AddCommGroup M] (act : ι → M →+ M) :
    ∀ (w : List ι) (m₁ m₂ : M),
      differential act w (m₁ + m₂) = differential act w m₁ + differential act w m₂
  | [], _, _ => by simp [differential]
  | i :: w, m₁, m₂ => by
    simp only [differential, map_add, Finsupp.single_add, differential_add act w m₁ m₂]
    abel

private noncomputable def differentialAddHom {ι M : Type*} [AddCommGroup M]
    (act : ι → M →+ M) (w : List ι) : M →+ (List ι →₀ M) where
  toFun := differential act w
  map_zero' := differential_zero act w
  map_add' := differential_add act w

private noncomputable def prependList {ι M : Type*} [AddCommGroup M] :
    List ι → (List ι →₀ M) →+ (List ι →₀ M)
  | [] => AddMonoidHom.id _
  | a :: p => (prepend a).comp (prependList p)

private lemma prependList_append {ι M : Type*} [AddCommGroup M] :
    ∀ (p q : List ι) (z : List ι →₀ M),
      prependList (p ++ q) z = prependList p (prependList q z)
  | [], _, _ => rfl
  | a :: p, q, z => by
    simp only [List.cons_append, prependList, AddMonoidHom.comp_apply, prependList_append p q z]

private lemma lodayFace_zero {k ι M : Type*} [Field k] [AddCommGroup M] [Module k M]
    (act : ι → M →+ M) (j : ι) (s : List ι) :
    ∀ (p : List ι) (m : M),
      lodayFace (fun _ _ => (0 : ι →₀ k)) act j s p m =
        prependList p (Finsupp.single s (act j m))
  | [], _ => rfl
  | a :: p, m => by
    simp only [lodayFace, prependList, AddMonoidHom.comp_apply, lodayFace_zero act j s p m,
      Finsupp.sum_zero_index, add_zero]

private lemma lodayBoundary_zero {k ι M : Type*} [Field k] [AddCommGroup M] [Module k M]
    (act : ι → M →+ M) :
    ∀ (w p : List ι) (m : M),
      lodayBoundary (fun _ _ => (0 : ι →₀ k)) act p w m =
        prependList p (differential act w m)
  | [], p, _ => by
    simp only [lodayBoundary, differential, map_zero]
  | j :: s, p, m => by
    simp only [lodayBoundary, differential, lodayFace_zero, lodayBoundary_zero act s (p ++ [j]) m,
      prependList_append, map_sub]
    rfl

private lemma mapRange_prepend {ι M : Type*} [AddCommGroup M] (f : M →+ M) (i : ι)
    (z : List ι →₀ M) :
    Finsupp.mapRange.addMonoidHom f (prepend i z) =
      prepend i (Finsupp.mapRange.addMonoidHom f z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z₁ z₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | single w m =>
    simp only [prepend_single, Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single]

private lemma mapRange_differential {ι M : Type*} [AddCommGroup M] (act : ι → M →+ M)
    (hcomm : ∀ i j m, act i (act j m) = act j (act i m)) (i : ι) :
    ∀ (w : List ι) (m : M),
      Finsupp.mapRange.addMonoidHom (act i) (differential act w m) =
        differential act w (act i m)
  | [], _ => by simp [differential]
  | j :: w, m => by
    simp only [differential, map_sub, Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single]
    rw [← Finsupp.mapRange.addMonoidHom_apply, mapRange_prepend,
      mapRange_differential act hcomm i w m, hcomm i j m]

end OMA.P_mo_165691

theorem OMA.solution : type_of% @OMA.S_mo_165691.main := by
  intro k ι M _ _ _ action comm
  dsimp only
  let act : ι → M →+ M := fun i => (action i).toAddMonoidHom
  let D : (List ι →₀ M) →+ (List ι →₀ M) :=
    Finsupp.liftAddHom (OMA.P_mo_165691.differentialAddHom act)
  have hD_single : ∀ w m, D (Finsupp.single w m) = OMA.S_mo_165691.differential act w m := by
    intro w m
    exact Finsupp.liftAddHom_apply_single (OMA.P_mo_165691.differentialAddHom act) w m
  have hD_loday : ∀ w m,
      D (Finsupp.single w m) =
        OMA.S_mo_165691.lodayBoundary (fun _ _ => (0 : ι →₀ k)) act [] w m := by
    intro w m
    rw [hD_single, OMA.P_mo_165691.lodayBoundary_zero]
    rfl
  have hD_homotopy : ∀ i z,
      D (OMA.S_mo_165691.prepend i z) + OMA.S_mo_165691.prepend i (D z) =
        Finsupp.mapRange (act i) (map_zero _) z := by
    intro i z
    change D (OMA.S_mo_165691.prepend i z) + OMA.S_mo_165691.prepend i (D z) =
      Finsupp.mapRange.addMonoidHom (act i) z
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add z₁ z₂ ih₁ ih₂ =>
      simp only [map_add]
      rw [← ih₁, ← ih₂]
      abel
    | single w m =>
      rw [OMA.P_mo_165691.prepend_single, hD_single, hD_single, OMA.S_mo_165691.differential,
        sub_add_cancel]
      simp
  have hD_sq_single : ∀ (w : List ι) (m : M), D (D (Finsupp.single w m)) = 0 := by
    intro w
    induction w with
    | nil =>
      intro m
      rw [hD_single, OMA.S_mo_165691.differential, map_zero]
    | cons i w ih =>
      intro m
      rw [hD_single, OMA.S_mo_165691.differential, map_sub]
      have h1 := hD_homotopy i (D (Finsupp.single w m))
      rw [ih m, map_zero, add_zero, hD_single] at h1
      rw [h1]
      change D (Finsupp.single w (act i m)) -
        Finsupp.mapRange.addMonoidHom (act i) (OMA.S_mo_165691.differential act w m) = 0
      rw [hD_single, OMA.P_mo_165691.mapRange_differential act comm i w m, sub_self]
  have hD_sq : ∀ z, D (D z) = 0 := by
    intro z
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add z₁ z₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | single w m => exact hD_sq_single w m
  exact ⟨D, hD_single, hD_loday, hD_sq, hD_homotopy⟩
