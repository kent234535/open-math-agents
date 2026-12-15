import OMAStatements.S_mo_380605

/-!
# Proof of MathOverflow 380605: Trivial Morphism Between Local Cohomology Groups

Complete proof of all three parts of the main theorem:
1. Kempf's support argument (`c_v = c_w + 1`, `C(v) ⊄ X(w)`): disjointness of `C(v)` and `X(w)`,
   factorization of the Grothendieck–Cousin differential through the boundary `(X(w) \ C(w)) ∩ U_{p+2}`
   via excision and naturality of `δ`, and vanishing via disjoint-union projection orthogonality.
2. Equal codimension (`c_w = c_v`, `v ≠ w`): intersection containment `X(w) ∩ X(v) ⊆ Z_{c_w + 1}`,
   vanishing of morphisms factoring through `H^{c_w}_{X(w) ∩ X(v)}(X)` under codimension vanishing,
   and vanishing of the restriction-projection composite on `U_{c_w + 1}`.
3. Explicit 3-point stratified space and skyscraper local cohomology model showing non-vanishing
   at degree `i = 1 > 0 = c_w = c_v`.
-/

namespace OMA.P_mo_380605

open OMA.S_mo_380605

private theorem stratum_mono {X : Type} {T : ClosedSpace X} (S : CellStratification X T)
    {p q : Nat} (h : p ≤ q) : Sub X (stratum S q) (stratum S p) :=
  fun _ ⟨u, hu, hcl⟩ => ⟨u, Nat.le_trans h hu, hcl⟩

private theorem cell_disj_stratum {X : Type} {T : ClosedSpace X} (S : CellStratification X T)
    (w : S.Idx) : Disj (S.cell w) (stratum S (S.codim w + 1)) :=
  fun x ⟨hcw, ⟨u, hu, hcl⟩⟩ => S.cell_disj_higher w u hu x ⟨hcw, hcl⟩

private theorem cl_inter_openCompl {X : Type} {T : ClosedSpace X} (S : CellStratification X T)
    (w : S.Idx) : Inter (S.cl w) (openCompl S (S.codim w + 1)) = S.cell w := by
  funext x
  apply propext
  constructor
  · intro ⟨hcl, hnot⟩
    exact Classical.byContradiction fun hnc =>
      hnot (S.boundary_codim w x hcl hnc)
  · intro hc
    exact ⟨S.cell_sub_cl w x hc, fun hs => cell_disj_stratum S w x ⟨hc, hs⟩⟩

private theorem cell_closedIn_openCompl {X : Type} {T : ClosedSpace X} (S : CellStratification X T)
    (w : S.Idx) : IsClosedIn T (S.cell w) (openCompl S (S.codim w + 1)) :=
  ⟨fun x hx hs => cell_disj_stratum S w x ⟨hx, hs⟩,
   S.cl w, S.cl_closed w, fun x => by
     have h := congrFun (cl_inter_openCompl S w) x
     exact (iff_of_eq h).symm⟩

private theorem openCompl_isOpen {X : Type} {T : ClosedSpace X} (S : CellStratification X T)
    (p : Nat) : IsOpen T (openCompl S p) := by
  have heq : (fun x => ¬ openCompl S p x) = stratum S p := by
    funext x
    exact propext Classical.not_not
  rw [IsOpen, heq]
  exact S.stratum_closed p

private theorem diff_openCompl_eq {X : Type} {T : ClosedSpace X} (S : CellStratification X T)
    (p : Nat) :
    Diff (openCompl S (p + 2)) (Diff (stratum S (p + 1)) (stratum S (p + 2))) =
      openCompl S (p + 1) := by
  funext x
  apply propext
  constructor
  · intro ⟨h2, hnd⟩ h1
    exact hnd ⟨h1, h2⟩
  · intro h1
    have h2 : openCompl S (p + 2) x := fun hs =>
      h1 (stratum_mono S (Nat.le_succ (p + 1)) x hs)
    exact ⟨h2, fun ⟨hs1, _⟩ => h1 hs1⟩

private theorem diff_stratum_eq {X : Type} {T : ClosedSpace X} (S : CellStratification X T)
    (p : Nat) :
    Diff (Diff (stratum S p) (stratum S (p + 2)))
      (Diff (stratum S (p + 1)) (stratum S (p + 2))) =
      Diff (stratum S p) (stratum S (p + 1)) := by
  funext x
  apply propext
  constructor
  · intro ⟨⟨h0, h2⟩, hnd⟩
    exact ⟨h0, fun h1 => hnd ⟨h1, h2⟩⟩
  · intro ⟨h0, h1⟩
    have h2 : ¬ stratum S (p + 2) x := fun hs =>
      h1 (stratum_mono S (Nat.le_succ (p + 1)) x hs)
    exact ⟨⟨h0, h2⟩, fun ⟨hs1, _⟩ => h1 hs1⟩

private theorem union_rest_cell {X : Type} {T : ClosedSpace X} (S : CellStratification X T)
    (v : S.Idx) (p : Nat) (hv : S.codim v = p + 1) :
    Union (Diff (Diff (stratum S (p + 1)) (stratum S (p + 2))) (S.cell v)) (S.cell v) =
      Diff (stratum S (p + 1)) (stratum S (p + 2)) := by
  funext x
  apply propext
  constructor
  · intro h
    cases h with
    | inl h1 => exact h1.1
    | inr hcv =>
      refine ⟨⟨v, Nat.le_of_eq hv.symm, S.cell_sub_cl v x hcv⟩, fun hs => ?_⟩
      have hs' : stratum S (S.codim v + 1) x := by
        rw [hv]
        exact hs
      exact cell_disj_stratum S v x ⟨hcv, hs'⟩
  · intro h
    cases Classical.em (S.cell v x) with
    | inl hcv => exact Or.inr hcv
    | inr hncv => exact Or.inl ⟨h, hncv⟩

private theorem rest_closedIn {X : Type} {T : ClosedSpace X} (S : CellStratification X T)
    (v : S.Idx) (p : Nat) (hv : S.codim v = p + 1) :
    IsClosedIn T
      (Diff (Diff (stratum S (p + 1)) (stratum S (p + 2))) (S.cell v))
      (openCompl S (p + 2)) := by
  refine ⟨fun _ h => h.1.2,
    fun x => ∃ u : S.Idx, p + 1 ≤ S.codim u ∧ u ≠ v ∧ S.cl u x,
    S.stratum_without_closed (p + 1) v, fun x => ?_⟩
  constructor
  · intro ⟨⟨⟨u, hu, hclu⟩, hn2⟩, hncv⟩
    refine ⟨⟨u, hu, ?_, hclu⟩, hn2⟩
    intro huv
    subst huv
    have hb := S.boundary_codim u x hclu hncv
    rw [hv] at hb
    exact hn2 hb
  · intro ⟨⟨u, hu, hne, hclu⟩, hn2⟩
    refine ⟨⟨⟨u, hu, hclu⟩, hn2⟩, fun hcv => ?_⟩
    cases Nat.eq_or_lt_of_le hu with
    | inl heq =>
      have hcu : S.cell u x := Classical.byContradiction fun hncu => by
        have hb := S.boundary_codim u x hclu hncu
        rw [← heq] at hb
        exact hn2 hb
      exact S.cell_disj (hv.trans heq) (fun h => hne h.symm) x ⟨hcv, hcu⟩
    | inr hlt =>
      exact hn2 ⟨u, hlt, hclu⟩

/-- Abstract cast-free core of Kempf's Lemma 12.6 support vanishing argument. -/
private theorem kempf_vanish_core {X : Type} {T : ClosedSpace X} (L : LocalCohomology X T)
    (p : Nat) {U Up1 Cw Sp Y₁ Z₁ Y₂ Z₂ Rest Cv : X → Prop}
    (hY₁ : IsClosedIn T Y₁ U) (hZ₁ : IsClosedIn T Z₁ U) (h₁ : Sub X Y₁ Z₁)
    (hY₂ : IsClosedIn T Y₂ U) (hZ₂ : IsClosedIn T Z₂ U) (h₂ : Sub X Y₂ Z₂)
    (hY : Sub X Y₁ Y₂) (hZ : Sub X Z₁ Z₂)
    (hRest : IsClosedIn T Rest U) (hCv : IsClosedIn T Cv U) (hDisj : Disj Rest Cv)
    (hY₁Rest : Sub X Y₁ Rest)
    (hEq : Union Rest Cv = Y₂)
    (hOpenEq : Diff U Y₂ = Up1)
    (hDiffEq : Diff Z₂ Y₂ = Sp)
    (hD1Eq : Diff Z₁ Y₁ = Cw)
    (hCw : IsClosedIn T Cw Up1) (hSp : IsClosedIn T Sp Up1) (hSub1 : Sub X Cw Sp)
    (hD₁₀ : IsClosedIn T (Diff Z₁ Y₁) (Diff U Y₁))
    (hOpen₁ : IsOpen T (Diff U Y₁)) (hOpen₂ : IsOpen T (Diff U Y₂))
    (hU : Sub X (Diff U Y₂) (Diff U Y₁))
    (hSubV : Sub X (Diff Z₁ Y₁) (Diff U Y₂))
    (hInter : Inter (Diff Z₁ Y₁) (Diff U Y₂) = Diff Z₁ Y₁)
    (x : (L.H p Cw Up1).Carrier) :
    (L.prRight (p + 1) hRest hCv hDisj).toFun
      (hEq.symm ▸ (L.delta p hY₂ hZ₂ h₂).toFun
        (hDiffEq.symm ▸ hOpenEq.symm ▸
          (L.push p hCw hSp hSub1).toFun x)) =
      (L.H (p + 1) Cv U).zero := by
  subst hEq hOpenEq hDiffEq hD1Eq
  let x' : (L.H p (Diff Z₁ Y₁) (Diff U Y₁)).Carrier :=
    (L.excInv p hOpen₁ hOpen₂ hU hD₁₀ hSubV).toFun (hInter.symm ▸ x)
  have hres : hInter ▸ (L.res p hOpen₁ hOpen₂ hU hD₁₀).toFun x' = x := by
    have h1 := L.res_excInv p hOpen₁ hOpen₂ hU hD₁₀ hSubV (hInter.symm ▸ x)
    have h2 : hInter ▸ (L.res p hOpen₁ hOpen₂ hU hD₁₀).toFun x' =
        hInter ▸ (hInter.symm ▸ x) := congrArg (fun t => hInter ▸ t) h1
    have hcancel : ∀ {A B : X → Prop} (h : A = B)
        (y : (L.H p B (Diff U (Union Rest Cv))).Carrier), h ▸ (h.symm ▸ y) = y := by
      rintro _ _ rfl _
      rfl
    exact h2.trans (hcancel hInter x)
  have hnat := L.delta_nat p hY₁ hZ₁ h₁ hY₂ hZ₂ h₂ hY hZ hD₁₀ hCw hSp hSub1 hOpen₁ hOpen₂ hU hInter x'
  rw [hres] at hnat
  rw [← hnat]
  have hcomp := L.push_comp (p + 1) hY₁ hRest hY₂ hY₁Rest (fun _ ht => Or.inl ht)
    ((L.delta p hY₁ hZ₁ h₁).toFun x')
  rw [← hcomp]
  exact L.prRight_pushLeft (p + 1) hRest hCv hDisj hY₂ _

private theorem part1_proof (X : Type) (T : ClosedSpace X) (S : CellStratification X T)
    (L : LocalCohomology X T) (v w : S.Idx)
    (hv : S.codim v = S.codim w + 1) (hnot : ¬ Sub X (S.cell v) (S.cl w)) :
    Disj (S.cell v) (S.cl w) ∧
    ∃ (hCw : IsClosedIn T (S.cell w) (openCompl S (S.codim w + 1)))
      (hSp : IsClosedIn T (Diff (stratum S (S.codim w)) (stratum S (S.codim w + 1)))
        (openCompl S (S.codim w + 1)))
      (hY2 : IsClosedIn T (Diff (stratum S (S.codim w + 1)) (stratum S (S.codim w + 2)))
        (openCompl S (S.codim w + 2)))
      (hZ2 : IsClosedIn T (Diff (stratum S (S.codim w)) (stratum S (S.codim w + 2)))
        (openCompl S (S.codim w + 2)))
      (hRest : IsClosedIn T
        (Diff (Diff (stratum S (S.codim w + 1)) (stratum S (S.codim w + 2))) (S.cell v))
        (openCompl S (S.codim w + 2)))
      (hCv : IsClosedIn T (S.cell v) (openCompl S (S.codim w + 2)))
      (hDisj : Disj (Diff (Diff (stratum S (S.codim w + 1)) (stratum S (S.codim w + 2)))
        (S.cell v)) (S.cell v))
      (hEq : Union (Diff (Diff (stratum S (S.codim w + 1)) (stratum S (S.codim w + 2)))
        (S.cell v)) (S.cell v) =
        Diff (stratum S (S.codim w + 1)) (stratum S (S.codim w + 2)))
      (hSub1 : Sub X (S.cell w) (Diff (stratum S (S.codim w)) (stratum S (S.codim w + 1))))
      (hSub2 : Sub X (Diff (stratum S (S.codim w + 1)) (stratum S (S.codim w + 2)))
        (Diff (stratum S (S.codim w)) (stratum S (S.codim w + 2))))
      (hOpenEq : Diff (openCompl S (S.codim w + 2))
        (Diff (stratum S (S.codim w + 1)) (stratum S (S.codim w + 2))) =
        openCompl S (S.codim w + 1))
      (hDiffEq : Diff (Diff (stratum S (S.codim w)) (stratum S (S.codim w + 2)))
        (Diff (stratum S (S.codim w + 1)) (stratum S (S.codim w + 2))) =
        Diff (stratum S (S.codim w)) (stratum S (S.codim w + 1))),
      ∀ x : (L.H (S.codim w) (S.cell w) (openCompl S (S.codim w + 1))).Carrier,
        (L.prRight (S.codim w + 1) hRest hCv hDisj).toFun
          (hEq.symm ▸ (L.delta (S.codim w) hY2 hZ2 hSub2).toFun
            (hDiffEq.symm ▸ hOpenEq.symm ▸
              (L.push (S.codim w) hCw hSp hSub1).toFun x)) =
          (L.H (S.codim w + 1) (S.cell v) (openCompl S (S.codim w + 2))).zero := by
  have hDisj_vw : Disj (S.cell v) (S.cl w) :=
    fun x hx => hnot (S.cl_cell_dichotomy v w ⟨x, hx⟩)
  refine ⟨hDisj_vw, ?_⟩
  let p := S.codim w
  let U := openCompl S (p + 2)
  let Z₁ := Inter (S.cl w) U
  let Y₁ := Diff Z₁ (S.cell w)
  let Y₂ := Diff (stratum S (p + 1)) (stratum S (p + 2))
  let Z₂ := Diff (stratum S p) (stratum S (p + 2))
  let Rest := Diff Y₂ (S.cell v)
  have hCw : IsClosedIn T (S.cell w) (openCompl S (p + 1)) := cell_closedIn_openCompl S w
  have hSp : IsClosedIn T (Diff (stratum S p) (stratum S (p + 1))) (openCompl S (p + 1)) :=
    ⟨fun _ h => h.2, stratum S p, S.stratum_closed p, fun _ => Iff.rfl⟩
  have hY2 : IsClosedIn T Y₂ U :=
    ⟨fun _ h => h.2, stratum S (p + 1), S.stratum_closed (p + 1), fun _ => Iff.rfl⟩
  have hZ2 : IsClosedIn T Z₂ U :=
    ⟨fun _ h => h.2, stratum S p, S.stratum_closed p, fun _ => Iff.rfl⟩
  have hRest : IsClosedIn T Rest U := rest_closedIn S v p hv
  have hCv : IsClosedIn T (S.cell v) U := by
    have h := cell_closedIn_openCompl S v
    rw [hv] at h
    exact h
  have hDisj : Disj Rest (S.cell v) := fun _ ⟨h1, h2⟩ => h1.2 h2
  have hEq : Union Rest (S.cell v) = Y₂ := union_rest_cell S v p hv
  have hSub1 : Sub X (S.cell w) (Diff (stratum S p) (stratum S (p + 1))) :=
    fun x hc => ⟨⟨w, Nat.le_refl _, S.cell_sub_cl w x hc⟩, fun hs => cell_disj_stratum S w x ⟨hc, hs⟩⟩
  have hSub2 : Sub X Y₂ Z₂ :=
    fun x ⟨h1, h2⟩ => ⟨stratum_mono S (Nat.le_succ p) x h1, h2⟩
  have hOpenEq : Diff U Y₂ = openCompl S (p + 1) := diff_openCompl_eq S p
  have hDiffEq : Diff Z₂ Y₂ = Diff (stratum S p) (stratum S (p + 1)) := diff_stratum_eq S p
  refine ⟨hCw, hSp, hY2, hZ2, hRest, hCv, hDisj, hEq, hSub1, hSub2, hOpenEq, hDiffEq, fun x => ?_⟩
  have hY₁_eq : ∀ t : X, Y₁ t ↔ (Inter (S.cl w) (stratum S (p + 1)) t ∧ U t) := fun t => by
    constructor
    · intro ⟨⟨hcl, hU⟩, hnc⟩
      exact ⟨⟨hcl, S.boundary_codim w t hcl hnc⟩, hU⟩
    · intro ⟨⟨hcl, hs⟩, hU⟩
      exact ⟨⟨hcl, hU⟩, fun hc => cell_disj_stratum S w t ⟨hc, hs⟩⟩
  have hY₁ : IsClosedIn T Y₁ U :=
    ⟨fun _ h => h.1.2, Inter (S.cl w) (stratum S (p + 1)),
      T.closed_inter (S.cl_closed w) (S.stratum_closed (p + 1)), hY₁_eq⟩
  have hZ₁ : IsClosedIn T Z₁ U :=
    ⟨fun _ h => h.2, S.cl w, S.cl_closed w, fun _ => Iff.rfl⟩
  have h₁ : Sub X Y₁ Z₁ := fun _ h => h.1
  have hY : Sub X Y₁ Y₂ := fun t ht => ⟨((hY₁_eq t).mp ht).1.2, ht.1.2⟩
  have hZ : Sub X Z₁ Z₂ := fun t ⟨hcl, hU⟩ => ⟨⟨w, Nat.le_refl _, hcl⟩, hU⟩
  have hY₁Rest : Sub X Y₁ Rest := fun t ht => ⟨hY t ht, fun hcv => hDisj_vw t ⟨hcv, ht.1.1⟩⟩
  have hD1Eq : Diff Z₁ Y₁ = S.cell w := by
    funext t
    apply propext
    constructor
    · intro ⟨⟨hcl, hU⟩, hny⟩
      exact Classical.byContradiction fun hnc => hny ⟨⟨hcl, hU⟩, hnc⟩
    · intro hc
      have hU : U t := fun hs =>
        cell_disj_stratum S w t ⟨hc, stratum_mono S (Nat.le_succ (p + 1)) t hs⟩
      exact ⟨⟨S.cell_sub_cl w t hc, hU⟩, fun hy => hy.2 hc⟩
  have hD₁₀ : IsClosedIn T (Diff Z₁ Y₁) (Diff U Y₁) := by
    refine ⟨fun t ht => ⟨ht.1.2, ht.2⟩, S.cl w, S.cl_closed w, fun t => ?_⟩
    constructor
    · intro ⟨⟨hcl, hU⟩, hny⟩
      exact ⟨hcl, hU, hny⟩
    · intro ⟨hcl, hU, hny⟩
      exact ⟨⟨hcl, hU⟩, hny⟩
  have hOpen₁ : IsOpen T (Diff U Y₁) := by
    have heq : (fun t => ¬ Diff U Y₁ t) =
        Union (stratum S (p + 2)) (Inter (S.cl w) (stratum S (p + 1))) := by
      funext t
      apply propext
      constructor
      · intro hnd
        cases Classical.em (stratum S (p + 2) t) with
        | inl hs2 => exact Or.inl hs2
        | inr hns2 =>
          refine Or.inr ?_
          have hy1 : Y₁ t := Classical.byContradiction fun hny => hnd ⟨hns2, hny⟩
          exact ((hY₁_eq t).mp hy1).1
      · intro h ⟨hU, hny⟩
        cases h with
        | inl hs2 => exact hU hs2
        | inr hi => exact hny ((hY₁_eq t).mpr ⟨hi, hU⟩)
    rw [IsOpen, heq]
    exact T.closed_union (S.stratum_closed (p + 2))
      (T.closed_inter (S.cl_closed w) (S.stratum_closed (p + 1)))
  have hOpen₂ : IsOpen T (Diff U Y₂) := by
    rw [hOpenEq]
    exact openCompl_isOpen S (p + 1)
  have hU_sub : Sub X (Diff U Y₂) (Diff U Y₁) := fun t ⟨hU, hny2⟩ => ⟨hU, fun hy1 => hny2 (hY t hy1)⟩
  have hSubV : Sub X (Diff Z₁ Y₁) (Diff U Y₂) := by
    rw [hD1Eq, hOpenEq]
    exact hCw.1
  have hInter : Inter (Diff Z₁ Y₁) (Diff U Y₂) = Diff Z₁ Y₁ := by
    funext t
    exact propext ⟨fun h => h.1, fun h => ⟨h, hSubV t h⟩⟩
  exact kempf_vanish_core L p hY₁ hZ₁ h₁ hY2 hZ2 hSub2 hY hZ hRest hCv hDisj hY₁Rest
    hEq hOpenEq hDiffEq hD1Eq hCw hSp hSub1 hD₁₀ hOpen₁ hOpen₂ hU_sub hSubV hInter x

private theorem part2_proof (X : Type) (T : ClosedSpace X) (S : CellStratification X T)
    (L : LocalCohomology X T) (v w : S.Idx) (hv : S.codim v = S.codim w) (hne : v ≠ w) :
    Sub X (Inter (S.cl w) (S.cl v)) (stratum S (S.codim w + 1)) ∧
    ((∀ (Y : X → Prop), T.IsClosed Y → Sub X Y (stratum S (S.codim w + 1)) →
        ∀ y : (L.H (S.codim w) Y (fun _ => True)).Carrier,
          y = (L.H (S.codim w) Y (fun _ => True)).zero) →
      (∀ (f : AbHom (L.H (S.codim w) (S.cl w) (fun _ => True))
            (L.H (S.codim w) (Inter (S.cl w) (S.cl v)) (fun _ => True)))
         (g : AbHom (L.H (S.codim w) (Inter (S.cl w) (S.cl v)) (fun _ => True))
            (L.H (S.codim w) (S.cl v) (fun _ => True)))
         (x : (L.H (S.codim w) (S.cl w) (fun _ => True)).Carrier),
        g.toFun (f.toFun x) = (L.H (S.codim w) (S.cl v) (fun _ => True)).zero)) ∧
    ∃ (hCw : IsClosedIn T (S.cell w) (openCompl S (S.codim w + 1)))
      (hCv : IsClosedIn T (S.cell v) (openCompl S (S.codim w + 1)))
      (hDisj : Disj (S.cell w) (S.cell v))
      (hU : IsClosedIn T (Union (S.cell w) (S.cell v)) (openCompl S (S.codim w + 1)))
      (hOpenX : IsOpen T (fun _ => True))
      (hOpenU : IsOpen T (openCompl S (S.codim w + 1)))
      (hClw : IsClosedIn T (S.cl w) (fun _ => True))
      (hInter : Inter (S.cl w) (openCompl S (S.codim w + 1)) = S.cell w),
      ∀ x : (L.H (S.codim w) (S.cl w) (fun _ => True)).Carrier,
        (L.prRight (S.codim w) hCw hCv hDisj).toFun
          ((L.push (S.codim w) hCw hU (fun _ hx => Or.inl hx)).toFun
            (hInter ▸ (L.res (S.codim w) hOpenX hOpenU (fun _ _ => trivial) hClw).toFun x)) =
          (L.H (S.codim w) (S.cell v) (openCompl S (S.codim w + 1))).zero := by
  have hSubInter : Sub X (Inter (S.cl w) (S.cl v)) (stratum S (S.codim w + 1)) := by
    intro x ⟨hclw, hclv⟩
    exact Classical.byContradiction fun hns => by
      have hcw : S.cell w x := Classical.byContradiction fun hnc =>
        hns (S.boundary_codim w x hclw hnc)
      have hcv : S.cell v x := Classical.byContradiction fun hnc => by
        have hb := S.boundary_codim v x hclv hnc
        rw [hv] at hb
        exact hns hb
      exact S.cell_disj hv hne x ⟨hcv, hcw⟩
  refine ⟨hSubInter, ?_, ?_⟩
  · intro hvan f g x
    have hclI : T.IsClosed (Inter (S.cl w) (S.cl v)) :=
      T.closed_inter (S.cl_closed w) (S.cl_closed v)
    have hfx : f.toFun x = (L.H (S.codim w) (Inter (S.cl w) (S.cl v)) (fun _ => True)).zero :=
      hvan (Inter (S.cl w) (S.cl v)) hclI hSubInter (f.toFun x)
    rw [hfx, g.map_zero]
  · have hCw : IsClosedIn T (S.cell w) (openCompl S (S.codim w + 1)) := cell_closedIn_openCompl S w
    have hCv : IsClosedIn T (S.cell v) (openCompl S (S.codim w + 1)) := by
      have h := cell_closedIn_openCompl S v
      rw [hv] at h
      exact h
    have hDisj : Disj (S.cell w) (S.cell v) :=
      fun x ⟨hw, hv'⟩ => S.cell_disj hv hne x ⟨hv', hw⟩
    have hU : IsClosedIn T (Union (S.cell w) (S.cell v)) (openCompl S (S.codim w + 1)) := by
      refine ⟨fun x hx => hx.elim (hCw.1 x) (hCv.1 x),
        Union (S.cl w) (S.cl v), T.closed_union (S.cl_closed w) (S.cl_closed v), fun x => ?_⟩
      constructor
      · intro h
        cases h with
        | inl hw => exact ⟨Or.inl (S.cell_sub_cl w x hw), hCw.1 x hw⟩
        | inr hv' => exact ⟨Or.inr (S.cell_sub_cl v x hv'), hCv.1 x hv'⟩
      · intro ⟨hu, hopen⟩
        cases hu with
        | inl hclw =>
          have heq := congrFun (cl_inter_openCompl S w) x
          exact Or.inl ((iff_of_eq heq).mp ⟨hclw, hopen⟩)
        | inr hclv =>
          have heq := congrFun (cl_inter_openCompl S v) x
          rw [hv] at heq
          exact Or.inr ((iff_of_eq heq).mp ⟨hclv, hopen⟩)
    have hOpenX : IsOpen T (fun _ => True) := by
      have heq : (fun _ : X => ¬ True) = (fun _ : X => False) := by
        funext _
        exact propext ⟨fun h => h trivial, False.elim⟩
      rw [IsOpen, heq]
      exact T.closed_empty
    have hOpenU : IsOpen T (openCompl S (S.codim w + 1)) := openCompl_isOpen S (S.codim w + 1)
    have hClw : IsClosedIn T (S.cl w) (fun _ => True) :=
      ⟨fun _ _ => trivial, S.cl w, S.cl_closed w, fun _ => ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩⟩
    have hInter : Inter (S.cl w) (openCompl S (S.codim w + 1)) = S.cell w := cl_inter_openCompl S w
    refine ⟨hCw, hCv, hDisj, hU, hOpenX, hOpenU, hClw, hInter, fun x => ?_⟩
    exact L.prRight_pushLeft (S.codim w) hCw hCv hDisj hU _

/-- Three-point stratified space modeling two codimension-0 cells meeting at a codimension-1 point. -/
private inductive ThreePt : Type
  | a
  | b
  | c
  deriving DecidableEq

private def closed3 : ClosedSpace ThreePt where
  IsClosed := fun A => (A ThreePt.a ∨ A ThreePt.b) → A ThreePt.c
  closed_empty := fun h => h.elim id id
  closed_union := fun hA hB h =>
    match h with
    | Or.inl (Or.inl ha) => Or.inl (hA (Or.inl ha))
    | Or.inl (Or.inr hb) => Or.inr (hB (Or.inl hb))
    | Or.inr (Or.inl ha) => Or.inl (hA (Or.inr ha))
    | Or.inr (Or.inr hb) => Or.inr (hB (Or.inr hb))
  closed_inter := fun hA hB h =>
    match h with
    | Or.inl ⟨haA, haB⟩ => ⟨hA (Or.inl haA), hB (Or.inl haB)⟩
    | Or.inr ⟨hbA, hbB⟩ => ⟨hA (Or.inr hbA), hB (Or.inr hbB)⟩

private def strat3 : CellStratification ThreePt closed3 where
  Idx := ThreePt
  codim := fun
    | ThreePt.a => 0
    | ThreePt.b => 0
    | ThreePt.c => 1
  cell := fun w x => x = w
  cl := fun
    | ThreePt.a => fun x => x = ThreePt.a ∨ x = ThreePt.c
    | ThreePt.b => fun x => x = ThreePt.b ∨ x = ThreePt.c
    | ThreePt.c => fun x => x = ThreePt.c
  cl_closed := fun w h => by
    cases w <;> simp at h ⊢
  cell_sub_cl := fun w x hx => by
    cases w <;> subst hx <;> simp
  boundary_codim := fun w x hcl hnc => by
    cases w
    · rcases hcl with rfl | rfl
      · exact (hnc rfl).elim
      · exact ⟨ThreePt.c, Nat.le_refl 1, rfl⟩
    · rcases hcl with rfl | rfl
      · exact (hnc rfl).elim
      · exact ⟨ThreePt.c, Nat.le_refl 1, rfl⟩
    · exact (hnc hcl).elim
  cell_disj_higher := fun w u hu x ⟨hxw, hclu⟩ => by
    cases w <;> cases u <;> simp at hu hxw hclu
    · subst hxw; simp at hclu
    · subst hxw; simp at hclu
  cell_disj := fun {v w} _ hne x ⟨hxv, hxw⟩ => hne (hxv.symm.trans hxw)
  cl_cell_dichotomy := fun v w ⟨x, hxv, hcl⟩ y hyv => by
    subst hxv; subst hyv; exact hcl
  stratum_closed := fun p h => by
    rcases h with ⟨u, hu, hclu⟩ | ⟨u, hu, hclu⟩
    · cases u <;> simp at hclu ⊢
      exact ⟨ThreePt.a, hu, Or.inr rfl⟩
    · cases u <;> simp at hclu ⊢
      exact ⟨ThreePt.b, hu, Or.inr rfl⟩
  stratum_without_closed := fun p v h => by
    rcases h with ⟨u, hu, hne, hclu⟩ | ⟨u, hu, hne, hclu⟩
    · cases u <;> simp at hclu ⊢
      exact ⟨ThreePt.a, hu, hne, Or.inr rfl⟩
    · cases u <;> simp at hclu ⊢
      exact ⟨ThreePt.b, hu, hne, Or.inr rfl⟩

/-- Skyscraper local cohomology model concentrated at degree 1 and the closed point `ThreePt.c`. -/
private def skyGroup (i : Nat) (Z : ThreePt → Prop) : AbGroup where
  Carrier := { n : Int // (i = 1 ∧ Z ThreePt.c) ∨ n = 0 }
  zero := ⟨0, Or.inr rfl⟩

private noncomputable def cohom3 : LocalCohomology ThreePt closed3 where
  H := fun i Z _ => skyGroup i Z
  push := fun _ {_ _ _} _ _ hsub => {
    toFun := fun ⟨n, hn⟩ => ⟨n, hn.imp (fun ⟨h1, hz⟩ => ⟨h1, hsub ThreePt.c hz⟩) id⟩
    map_zero := rfl
  }
  push_comp := fun _ {_ _ _ _} _ _ _ _ _ _ => rfl
  res := fun _ {_ _ V} _ _ _ _ => {
    toFun := fun ⟨n, hn⟩ =>
      @dite _ (V ThreePt.c) (Classical.propDecidable _)
        (fun hV => ⟨n, hn.imp (fun ⟨h1, hz⟩ => ⟨h1, hz, hV⟩) id⟩)
        (fun _ => ⟨0, Or.inr rfl⟩)
    map_zero := by
      classical
      by_cases hV : V ThreePt.c <;> simp [skyGroup, hV]
  }
  excInv := fun _ {_ _ _} _ _ _ _ _ => {
    toFun := fun ⟨n, hn⟩ => ⟨n, hn.imp (fun ⟨h1, hz, _⟩ => ⟨h1, hz⟩) id⟩
    map_zero := rfl
  }
  res_excInv := fun _ {_ _ V} _ _ _ _ _ ⟨n, hn⟩ => by
    classical
    by_cases hV : V ThreePt.c
    · simp only [hV, ↓reduceDIte]
      rfl
    · simp only [hV, ↓reduceDIte]
      cases hn with
      | inl h => exact (hV h.2.2).elim
      | inr h0 => subst h0; rfl
  prRight := fun _ {_ Z₂ _} _ _ _ => {
    toFun := fun ⟨n, hn⟩ =>
      @dite _ (Z₂ ThreePt.c) (Classical.propDecidable _)
        (fun hZ₂ => ⟨n, hn.imp (fun ⟨h1, _⟩ => ⟨h1, hZ₂⟩) id⟩)
        (fun _ => ⟨0, Or.inr rfl⟩)
    map_zero := by
      classical
      by_cases hZ₂ : Z₂ ThreePt.c <;> simp [skyGroup, hZ₂]
  }
  prRight_pushLeft := fun _ {_ Z₂ _} _ _ hd _ ⟨n, hn⟩ => by
    classical
    by_cases hZ₂ : Z₂ ThreePt.c
    · simp only [hZ₂, ↓reduceDIte, skyGroup]
      cases hn with
      | inl h => exact (hd ThreePt.c ⟨h.2, hZ₂⟩).elim
      | inr h0 => subst h0; rfl
    · simp [hZ₂, skyGroup]
  delta := fun _ {_ _ _} _ _ _ => {
    toFun := fun _ => ⟨0, Or.inr rfl⟩
    map_zero := rfl
  }
  delta_nat := fun _ {_ _ _ _ _} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl

private theorem part3_proof :
    ∃ (X : Type) (T : ClosedSpace X) (S : CellStratification X T) (L : LocalCohomology X T)
      (v w : S.Idx),
      S.codim v = 0 ∧ S.codim w = 0 ∧ v ≠ w ∧
      (∀ (Y : X → Prop), T.IsClosed Y → Sub X Y (stratum S 1) →
        ∀ y : (L.H 0 Y (fun _ => True)).Carrier,
          y = (L.H 0 Y (fun _ => True)).zero) ∧
      ∃ (φ : AbHom (L.H 1 (S.cl w) (fun _ => True)) (L.H 1 (S.cl v) (fun _ => True)))
        (hI : IsClosedIn T (Inter (S.cl w) (S.cl v)) (fun _ => True))
        (hW : IsClosedIn T (S.cl w) (fun _ => True))
        (hV : IsClosedIn T (S.cl v) (fun _ => True)),
        (∀ y : (L.H 1 (Inter (S.cl w) (S.cl v)) (fun _ => True)).Carrier,
          φ.toFun ((L.push 1 hI hW (fun _ h => h.1)).toFun y) =
            (L.push 1 hI hV (fun _ h => h.2)).toFun y) ∧
        ∃ x : (L.H 1 (S.cl w) (fun _ => True)).Carrier,
          φ.toFun x ≠ (L.H 1 (S.cl v) (fun _ => True)).zero := by
  refine ⟨ThreePt, closed3, strat3, cohom3, ThreePt.b, ThreePt.a,
    rfl, rfl, fun h => ThreePt.noConfusion h, ?_, ?_⟩
  · intro Y _ _ ⟨n, hn⟩
    cases hn with
    | inl h => exact Nat.noConfusion h.1
    | inr h0 => subst h0; rfl
  · let φ : AbHom (cohom3.H 1 (strat3.cl ThreePt.a) (fun _ => True))
        (cohom3.H 1 (strat3.cl ThreePt.b) (fun _ => True)) := {
      toFun := fun ⟨n, _⟩ => ⟨n, Or.inl ⟨rfl, Or.inr rfl⟩⟩
      map_zero := rfl
    }
    have hI : IsClosedIn closed3 (Inter (strat3.cl ThreePt.a) (strat3.cl ThreePt.b))
        (fun _ => True) :=
      ⟨fun _ _ => trivial, Inter (strat3.cl ThreePt.a) (strat3.cl ThreePt.b),
        closed3.closed_inter (strat3.cl_closed ThreePt.a) (strat3.cl_closed ThreePt.b),
        fun _ => ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩⟩
    have hW : IsClosedIn closed3 (strat3.cl ThreePt.a) (fun _ => True) :=
      ⟨fun _ _ => trivial, strat3.cl ThreePt.a, strat3.cl_closed ThreePt.a,
        fun _ => ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩⟩
    have hV : IsClosedIn closed3 (strat3.cl ThreePt.b) (fun _ => True) :=
      ⟨fun _ _ => trivial, strat3.cl ThreePt.b, strat3.cl_closed ThreePt.b,
        fun _ => ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩⟩
    refine ⟨φ, hI, hW, hV, fun ⟨_, _⟩ => rfl, ⟨1, Or.inl ⟨rfl, Or.inr rfl⟩⟩, fun h => ?_⟩
    have h1 : (1 : Int) = 0 := congrArg Subtype.val h
    exact absurd h1 (by decide)

end OMA.P_mo_380605

theorem OMA.solution : type_of% @OMA.S_mo_380605.main :=
  ⟨OMA.P_mo_380605.part1_proof, OMA.P_mo_380605.part2_proof, OMA.P_mo_380605.part3_proof⟩
