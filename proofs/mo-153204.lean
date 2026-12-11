import OMAStatements.S_mo_153204

namespace OMA.P_mo_153204

open OMA.S_mo_153204

/-! ## Helpers for `Hom` Casting and `TreeEquiv` -/

private def homCast {C : SingleSortedGlobular} {A B A' B' : C.Ob}
    (hA : A = A') (hB : B = B') (f : Hom C A B) : Hom C A' B' where
  val := f.val
  isArr := f.isArr
  dom_eq := f.dom_eq.trans hA
  cod_eq := f.cod_eq.trans hB

private theorem hom_eq_of_val {C : SingleSortedGlobular} {A B : C.Ob}
    {f g : Hom C A B} (h : f.val = g.val) : f = g := by
  cases f with
  | mk fv hfv hfd hfc =>
    cases g with
    | mk gv hgv hgd hgc =>
      dsimp only at h
      subst h
      rfl

private theorem comp_homCast_val {C : SingleSortedCat} {A B D A' B' D' : C.Ob}
    (hA : A = A') (hB : B = B') (hD : D = D')
    (g : Hom C.toSingleSortedGlobular B D) (f : Hom C.toSingleSortedGlobular A B) :
    (C.comp (homCast hB hD g) (homCast hA hB f)).val = (C.comp g f).val := by
  subst hA; subst hB; subst hD
  rfl

private theorem comp_id_cast_val {C : SingleSortedCat} {A B D : C.Ob}
    (hAB : A = B) (hBD : B = D)
    (g : Hom C.toSingleSortedGlobular B D) (f : Hom C.toSingleSortedGlobular A B)
    (hg : g.val = (C.id B).val) (hf : f.val = (C.id A).val)
    (hid : (C.comp (C.id A) (C.id A)).val = (C.id A).val) :
    (C.comp g f).val = (C.id A).val := by
  subst hAB; subst hBD
  rw [hom_eq_of_val hg, hom_eq_of_val hf]
  exact hid

/-! ## Part 1: Cumulative `isNCell`, Coinductive Unfolding, Symmetry, Reflexivity -/

private theorem part1_isNCell_cumulative (C : SingleSortedGlobular) :
    ∀ (n k : Nat) (x : C.Ob), k ≤ n → isNCell C n x → isNCell C k x
  | _, 0, _, _, _ => trivial
  | 0, k + 1, _, hle, _ => False.elim (Nat.not_succ_le_zero k hle)
  | n + 1, k + 1, x, hle, ⟨hx, hdom, hcod⟩ =>
    ⟨hx, part1_isNCell_cumulative C n k (C.dom x hx) (Nat.le_of_succ_le_succ hle) hdom,
      part1_isNCell_cumulative C n k (C.cod x hx) (Nat.le_of_succ_le_succ hle) hcod⟩

private def treeEquivLeft {C : SingleSortedCat} {A B : C.Ob} (T : TreeEquiv C A B) :
    TreeEquiv C (C.comp (homCast T.root1 T.root0 (T.f1 [])) (homCast T.root0 T.root1 (T.f0 []))).val
      (C.id A).val where
  X := fun u => T.X (false :: u)
  root0 := (T.child00 []).trans (comp_homCast_val T.root0 T.root1 T.root0 (T.f1 []) (T.f0 [])).symm
  root1 := (T.child01 []).trans (congrArg (fun x => (C.id x).val) T.root0)
  f0 := fun u => T.f0 (false :: u)
  f1 := fun u => T.f1 (false :: u)
  child00 := fun u => T.child00 (false :: u)
  child01 := fun u => T.child01 (false :: u)
  child10 := fun u => T.child10 (false :: u)
  child11 := fun u => T.child11 (false :: u)

private def treeEquivRight {C : SingleSortedCat} {A B : C.Ob} (T : TreeEquiv C A B) :
    TreeEquiv C (C.comp (homCast T.root0 T.root1 (T.f0 [])) (homCast T.root1 T.root0 (T.f1 []))).val
      (C.id B).val where
  X := fun u => T.X (true :: u)
  root0 := (T.child10 []).trans (comp_homCast_val T.root1 T.root0 T.root1 (T.f0 []) (T.f1 [])).symm
  root1 := (T.child11 []).trans (congrArg (fun x => (C.id x).val) T.root1)
  f0 := fun u => T.f0 (true :: u)
  f1 := fun u => T.f1 (true :: u)
  child00 := fun u => T.child00 (true :: u)
  child01 := fun u => T.child01 (true :: u)
  child10 := fun u => T.child10 (true :: u)
  child11 := fun u => T.child11 (true :: u)

private def treeEquivMergeX {C : SingleSortedCat} {A B : C.Ob}
    (XL XR : List Bool → C.Ob) : List Bool → C.Ob
  | [] => A
  | [false] => A
  | [true] => B
  | false :: b :: u => XL (b :: u)
  | true :: b :: u => XR (b :: u)

private theorem treeEquivMergeX_false_append {C : SingleSortedCat} {A B : C.Ob}
    (XL XR : List Bool → C.Ob) (u : List Bool) (b : Bool) (v : List Bool) :
    treeEquivMergeX (C := C) (A := A) (B := B) XL XR ((false :: u) ++ b :: v) =
      XL (u ++ b :: v) := by
  cases u with
  | nil => rfl
  | cons _ _ => rfl

private theorem treeEquivMergeX_true_append {C : SingleSortedCat} {A B : C.Ob}
    (XL XR : List Bool → C.Ob) (u : List Bool) (b : Bool) (v : List Bool) :
    treeEquivMergeX (C := C) (A := A) (B := B) XL XR ((true :: u) ++ b :: v) =
      XR (u ++ b :: v) := by
  cases u with
  | nil => rfl
  | cons _ _ => rfl

private def treeEquivBuild {C : SingleSortedCat} {A B : C.Ob}
    (f : Hom C.toSingleSortedGlobular A B) (g : Hom C.toSingleSortedGlobular B A)
    (TL : TreeEquiv C (C.comp g f).val (C.id A).val)
    (TR : TreeEquiv C (C.comp f g).val (C.id B).val) :
    TreeEquiv C A B where
  X := treeEquivMergeX (C := C) (A := A) (B := B) TL.X TR.X
  root0 := rfl
  root1 := rfl
  f0 := fun t => match t with
    | [] => f
    | false :: u =>
      homCast (treeEquivMergeX_false_append TL.X TR.X u false []).symm
        (treeEquivMergeX_false_append TL.X TR.X u true []).symm (TL.f0 u)
    | true :: u =>
      homCast (treeEquivMergeX_true_append TL.X TR.X u false []).symm
        (treeEquivMergeX_true_append TL.X TR.X u true []).symm (TR.f0 u)
  f1 := fun t => match t with
    | [] => g
    | false :: u =>
      homCast (treeEquivMergeX_false_append TL.X TR.X u true []).symm
        (treeEquivMergeX_false_append TL.X TR.X u false []).symm (TL.f1 u)
    | true :: u =>
      homCast (treeEquivMergeX_true_append TL.X TR.X u true []).symm
        (treeEquivMergeX_true_append TL.X TR.X u false []).symm (TR.f1 u)
  child00 := fun t => match t with
    | [] => TL.root0
    | false :: u =>
      (treeEquivMergeX_false_append TL.X TR.X u false [false]).trans
        ((TL.child00 u).trans
          (comp_homCast_val
            (treeEquivMergeX_false_append TL.X TR.X u false []).symm
            (treeEquivMergeX_false_append TL.X TR.X u true []).symm
            (treeEquivMergeX_false_append TL.X TR.X u false []).symm
            (TL.f1 u) (TL.f0 u)).symm)
    | true :: u =>
      (treeEquivMergeX_true_append TL.X TR.X u false [false]).trans
        ((TR.child00 u).trans
          (comp_homCast_val
            (treeEquivMergeX_true_append TL.X TR.X u false []).symm
            (treeEquivMergeX_true_append TL.X TR.X u true []).symm
            (treeEquivMergeX_true_append TL.X TR.X u false []).symm
            (TR.f1 u) (TR.f0 u)).symm)
  child01 := fun t => match t with
    | [] => TL.root1
    | false :: u => by
      rw [treeEquivMergeX_false_append, TL.child01 u, treeEquivMergeX_false_append]
    | true :: u => by
      rw [treeEquivMergeX_true_append, TR.child01 u, treeEquivMergeX_true_append]
  child10 := fun t => match t with
    | [] => TR.root0
    | false :: u =>
      (treeEquivMergeX_false_append TL.X TR.X u true [false]).trans
        ((TL.child10 u).trans
          (comp_homCast_val
            (treeEquivMergeX_false_append TL.X TR.X u true []).symm
            (treeEquivMergeX_false_append TL.X TR.X u false []).symm
            (treeEquivMergeX_false_append TL.X TR.X u true []).symm
            (TL.f0 u) (TL.f1 u)).symm)
    | true :: u =>
      (treeEquivMergeX_true_append TL.X TR.X u true [false]).trans
        ((TR.child10 u).trans
          (comp_homCast_val
            (treeEquivMergeX_true_append TL.X TR.X u true []).symm
            (treeEquivMergeX_true_append TL.X TR.X u false []).symm
            (treeEquivMergeX_true_append TL.X TR.X u true []).symm
            (TR.f0 u) (TR.f1 u)).symm)
  child11 := fun t => match t with
    | [] => TR.root1
    | false :: u => by
      rw [treeEquivMergeX_false_append, TL.child11 u, treeEquivMergeX_false_append]
    | true :: u => by
      rw [treeEquivMergeX_true_append, TR.child11 u, treeEquivMergeX_true_append]

private theorem part1_treeEquiv_unfold (C : SingleSortedCat) (A B : C.Ob) :
    Nonempty (TreeEquiv C A B) ↔
      ∃ (f : Hom C.toSingleSortedGlobular A B) (g : Hom C.toSingleSortedGlobular B A),
        Nonempty (TreeEquiv C (C.comp g f).val (C.id A).val) ∧
        Nonempty (TreeEquiv C (C.comp f g).val (C.id B).val) := by
  constructor
  · rintro ⟨T⟩
    exact ⟨homCast T.root0 T.root1 (T.f0 []), homCast T.root1 T.root0 (T.f1 []),
      ⟨treeEquivLeft T⟩, ⟨treeEquivRight T⟩⟩
  · rintro ⟨f, g, ⟨TL⟩, ⟨TR⟩⟩
    exact ⟨treeEquivBuild f g TL TR⟩

private def treeEquivSymm {C : SingleSortedCat} {A B : C.Ob} (T : TreeEquiv C A B) :
    TreeEquiv C B A where
  X := fun t => match t with
    | [] => B
    | b :: u => T.X ((!b) :: u)
  root0 := T.root1
  root1 := T.root0
  f0 := fun t => match t with
    | [] => T.f1 []
    | b :: u => T.f0 ((!b) :: u)
  f1 := fun t => match t with
    | [] => T.f0 []
    | b :: u => T.f1 ((!b) :: u)
  child00 := fun t => match t with
    | [] => T.child10 []
    | b :: u => T.child00 ((!b) :: u)
  child01 := fun t => match t with
    | [] => T.child11 []
    | b :: u => T.child01 ((!b) :: u)
  child10 := fun t => match t with
    | [] => T.child00 []
    | b :: u => T.child10 ((!b) :: u)
  child11 := fun t => match t with
    | [] => T.child01 []
    | b :: u => T.child11 ((!b) :: u)

private def iterId (C : SingleSortedCat) (A : C.Ob) : Nat → C.Ob
  | 0 => A
  | n + 1 => (C.id (iterId C A n)).val

private def treeEquivRefl (C : SingleSortedCat)
    (hidem : ∀ x : C.Ob, (C.comp (C.id x) (C.id x)).val = (C.id x).val)
    (A : C.Ob) : TreeEquiv C A A where
  X := fun t => iterId C A (t.length - 1)
  root0 := rfl
  root1 := rfl
  f0 := fun t =>
    homCast (congrArg (iterId C A) (by simp : t.length = (t ++ [false]).length - 1))
      (congrArg (iterId C A) (by simp : t.length = (t ++ [true]).length - 1))
      (C.id (iterId C A t.length))
  f1 := fun t =>
    homCast (congrArg (iterId C A) (by simp : t.length = (t ++ [true]).length - 1))
      (congrArg (iterId C A) (by simp : t.length = (t ++ [false]).length - 1))
      (C.id (iterId C A t.length))
  child00 := fun t => by
    have h00 : (t ++ [false, false]).length - 1 = t.length + 1 := by simp
    rw [h00]
    dsimp only [iterId]
    exact (hidem (iterId C A t.length)).symm.trans
      (comp_homCast_val
        (congrArg (iterId C A) (by simp : t.length = (t ++ [false]).length - 1))
        (congrArg (iterId C A) (by simp : t.length = (t ++ [true]).length - 1))
        (congrArg (iterId C A) (by simp : t.length = (t ++ [false]).length - 1))
        (C.id (iterId C A t.length)) (C.id (iterId C A t.length))).symm
  child01 := fun t => by
    have h01 : (t ++ [false, true]).length - 1 = t.length + 1 := by simp
    have h0 : (t ++ [false]).length - 1 = t.length := by simp
    rw [h01, h0]
    rfl
  child10 := fun t => by
    have h10 : (t ++ [true, false]).length - 1 = t.length + 1 := by simp
    rw [h10]
    dsimp only [iterId]
    exact (hidem (iterId C A t.length)).symm.trans
      (comp_homCast_val
        (congrArg (iterId C A) (by simp : t.length = (t ++ [true]).length - 1))
        (congrArg (iterId C A) (by simp : t.length = (t ++ [false]).length - 1))
        (congrArg (iterId C A) (by simp : t.length = (t ++ [true]).length - 1))
        (C.id (iterId C A t.length)) (C.id (iterId C A t.length))).symm
  child11 := fun t => by
    have h11 : (t ++ [true, true]).length - 1 = t.length + 1 := by simp
    have h1 : (t ++ [true]).length - 1 = t.length := by simp
    rw [h11, h1]
    rfl

/-! ## Part 2: Faithful Embedding of Graded Strict $\omega$-Categories -/

private theorem ofGradedCat_comp_val (G : GradedStrictOmega) {n : Nat}
    {A B D : (ofGradedGlob G).Ob}
    (cg cf : G.Cell (n + 1))
    (g : Hom (ofGradedGlob G) B D) (f : Hom (ofGradedGlob G) A B)
    (hg : g.val = ⟨n + 1, cg⟩) (hf : f.val = ⟨n + 1, cf⟩)
    (hs : G.src cg = G.tgt cf) :
    ((ofGradedCat G).comp g f).val = ⟨n + 1, G.vcomp cg cf hs⟩ := by
  cases A with
  | mk nA cA =>
    cases B with
    | mk nB cB =>
      cases D with
      | mk nD cD =>
        cases g with
        | mk gv hgv hgd hgc =>
          cases f with
          | mk fv hfv hfd hfc =>
            dsimp only at hg hf
            subst hg; subst hf
            dsimp only [ofGradedCat, ofGradedGlob] at hgd hgc hfd hfc ⊢
            have h1 : n = nB := congrArg Sigma.fst hgd
            subst h1
            rfl

private theorem ofGradedCat_comp_id_left (G : GradedStrictOmega)
    {A B : (ofGradedGlob G).Ob} (f : Hom (ofGradedGlob G) A B) :
    ((ofGradedCat G).comp ((ofGradedCat G).id B) f).val = f.val := by
  cases B with
  | mk nB cB =>
    cases f with
    | mk fv hfv hfd hfc =>
      cases fv with
      | mk nf cf =>
        cases nf with
        | zero => exact False.elim (Nat.not_lt_zero 0 hfv)
        | succ mf =>
          dsimp only [ofGradedGlob] at hfc
          have hm : mf = nB := congrArg Sigma.fst hfc
          subst hm
          have hc : G.tgt cf = cB := eq_of_heq (Sigma.mk.inj hfc).2
          subst hc
          have hval := ofGradedCat_comp_val G (G.idCell (G.tgt cf)) cf
            ((ofGradedCat G).id ⟨mf, G.tgt cf⟩) ⟨⟨mf + 1, cf⟩, hfv, hfd, hfc⟩ rfl rfl (G.src_id (G.tgt cf))
          rw [hval, G.vcomp_id_left]

private theorem ofGradedCat_comp_id_right (G : GradedStrictOmega)
    {A B : (ofGradedGlob G).Ob} (f : Hom (ofGradedGlob G) A B) :
    ((ofGradedCat G).comp f ((ofGradedCat G).id A)).val = f.val := by
  cases A with
  | mk nA cA =>
    cases f with
    | mk fv hfv hfd hfc =>
      cases fv with
      | mk nf cf =>
        cases nf with
        | zero => exact False.elim (Nat.not_lt_zero 0 hfv)
        | succ mf =>
          dsimp only [ofGradedGlob] at hfd
          have hm : mf = nA := congrArg Sigma.fst hfd
          subst hm
          have hc : G.src cf = cA := eq_of_heq (Sigma.mk.inj hfd).2
          subst hc
          have hval := ofGradedCat_comp_val G cf (G.idCell (G.src cf))
            ⟨⟨mf + 1, cf⟩, hfv, hfd, hfc⟩ ((ofGradedCat G).id ⟨mf, G.src cf⟩) rfl rfl (G.tgt_id (G.src cf)).symm
          rw [hval, G.vcomp_id_right]

private theorem ofGradedCat_comp_assoc (G : GradedStrictOmega)
    {A B D E : (ofGradedGlob G).Ob}
    (h : Hom (ofGradedGlob G) D E) (g : Hom (ofGradedGlob G) B D) (f : Hom (ofGradedGlob G) A B) :
    ((ofGradedCat G).comp ((ofGradedCat G).comp h g) f).val =
      ((ofGradedCat G).comp h ((ofGradedCat G).comp g f)).val := by
  cases B with
  | mk nB cB =>
    cases D with
    | mk nD cD =>
      cases h with
      | mk hv hhv hhd hhc =>
        cases hv with
        | mk nh ch =>
          cases nh with
          | zero => exact False.elim (Nat.not_lt_zero 0 hhv)
          | succ mh =>
            cases g with
            | mk gv hgv hgd hgc =>
              cases gv with
              | mk ng cg =>
                cases ng with
                | zero => exact False.elim (Nat.not_lt_zero 0 hgv)
                | succ mg =>
                  cases f with
                  | mk fv hfv hfd hfc =>
                    cases fv with
                    | mk nf cf =>
                      cases nf with
                      | zero => exact False.elim (Nat.not_lt_zero 0 hfv)
                      | succ mf =>
                        dsimp only [ofGradedGlob] at hhd hgd hgc hfc
                        have h1 : mh = nD := congrArg Sigma.fst hhd
                        have h2 : mg = nD := congrArg Sigma.fst hgc
                        have h3 : mg = nB := congrArg Sigma.fst hgd
                        have h4 : mf = nB := congrArg Sigma.fst hfc
                        subst h1; subst h2; subst h3; subst h4
                        have hhg : G.src ch = G.tgt cg :=
                          (eq_of_heq (Sigma.mk.inj hhd).2).trans (eq_of_heq (Sigma.mk.inj hgc).2).symm
                        have hgf : G.src cg = G.tgt cf :=
                          (eq_of_heq (Sigma.mk.inj hgd).2).trans (eq_of_heq (Sigma.mk.inj hfc).2).symm
                        let hH : Hom (ofGradedGlob G) ⟨mf, cD⟩ E := ⟨⟨mf + 1, ch⟩, hhv, hhd, hhc⟩
                        let gH : Hom (ofGradedGlob G) ⟨mf, cB⟩ ⟨mf, cD⟩ := ⟨⟨mf + 1, cg⟩, hgv, hgd, hgc⟩
                        let fH : Hom (ofGradedGlob G) A ⟨mf, cB⟩ := ⟨⟨mf + 1, cf⟩, hfv, hfd, hfc⟩
                        have hhgVal : ((ofGradedCat G).comp hH gH).val = ⟨mf + 1, G.vcomp ch cg hhg⟩ :=
                          ofGradedCat_comp_val G ch cg hH gH rfl rfl hhg
                        have hgfVal : ((ofGradedCat G).comp gH fH).val = ⟨mf + 1, G.vcomp cg cf hgf⟩ :=
                          ofGradedCat_comp_val G cg cf gH fH rfl rfl hgf
                        have hL := ofGradedCat_comp_val G (G.vcomp ch cg hhg) cf
                          ((ofGradedCat G).comp hH gH) fH hhgVal rfl (by rw [G.src_vcomp]; exact hgf)
                        have hR := ofGradedCat_comp_val G ch (G.vcomp cg cf hgf)
                          hH ((ofGradedCat G).comp gH fH) rfl hgfVal (by rw [G.tgt_vcomp]; exact hhg)
                        rw [hL, hR, G.vcomp_assoc ch cg cf hhg hgf]

private def ofGradedHcomp (G : GradedStrictOmega)
    {A B D : (ofGradedGlob G).Ob}
    {g1 g2 : Hom (ofGradedGlob G) B D} {f1 f2 : Hom (ofGradedGlob G) A B}
    (β : Hom (ofGradedGlob G) g1.val g2.val) (α : Hom (ofGradedGlob G) f1.val f2.val) :
    Hom (ofGradedGlob G) ((ofGradedCat G).comp g1 f1).val ((ofGradedCat G).comp g2 f2).val := by
  cases B with
  | mk nB cB =>
    cases g1 with
    | mk g1v hg1v hg1d hg1c =>
      cases g1v with
      | mk ng1 cg1 =>
        cases ng1 with
        | zero => exact False.elim (Nat.not_lt_zero 0 hg1v)
        | succ mg1 =>
          cases g2 with
          | mk g2v hg2v hg2d hg2c =>
            cases g2v with
            | mk ng2 cg2 =>
              cases ng2 with
              | zero => exact False.elim (Nat.not_lt_zero 0 hg2v)
              | succ mg2 =>
                cases f1 with
                | mk f1v hf1v hf1d hf1c =>
                  cases f1v with
                  | mk nf1 cf1 =>
                    cases nf1 with
                    | zero => exact False.elim (Nat.not_lt_zero 0 hf1v)
                    | succ mf1 =>
                      cases f2 with
                      | mk f2v hf2v hf2d hf2c =>
                        cases f2v with
                        | mk nf2 cf2 =>
                          cases nf2 with
                          | zero => exact False.elim (Nat.not_lt_zero 0 hf2v)
                          | succ mf2 =>
                            cases β with
                            | mk βv hβv hβd hβc =>
                              cases βv with
                              | mk nβ cβ =>
                                cases nβ with
                                | zero => exact False.elim (Nat.not_lt_zero 0 hβv)
                                | succ mβ =>
                                  cases mβ with
                                  | zero =>
                                    dsimp only [ofGradedGlob] at hβd
                                    exact False.elim (by cases congrArg Sigma.fst hβd)
                                  | succ kβ =>
                                    cases α with
                                    | mk αv hαv hαd hαc =>
                                      cases αv with
                                      | mk nα cα =>
                                        cases nα with
                                        | zero => exact False.elim (Nat.not_lt_zero 0 hαv)
                                        | succ mα =>
                                          cases mα with
                                          | zero =>
                                            dsimp only [ofGradedGlob] at hαd
                                            exact False.elim (by cases congrArg Sigma.fst hαd)
                                          | succ kα =>
                                            dsimp only [ofGradedGlob] at hg1d hg2d hf1c hf2c hβd hβc hαd hαc
                                            have h1 : mg1 = nB := congrArg Sigma.fst hg1d
                                            have h2 : mg2 = nB := congrArg Sigma.fst hg2d
                                            have h3 : mf1 = nB := congrArg Sigma.fst hf1c
                                            have h4 : mf2 = nB := congrArg Sigma.fst hf2c
                                            have h5 : kβ = mg1 := Nat.succ.inj (congrArg Sigma.fst hβd)
                                            have h6 : kα = mf1 := Nat.succ.inj (congrArg Sigma.fst hαd)
                                            subst h1; subst h2; subst h3; subst h4; subst h5; subst h6
                                            have hβsrc : G.src cβ = cg1 := eq_of_heq (Sigma.mk.inj hβd).2
                                            have hβtgt : G.tgt cβ = cg2 := eq_of_heq (Sigma.mk.inj hβc).2
                                            have hαsrc : G.src cα = cf1 := eq_of_heq (Sigma.mk.inj hαd).2
                                            have hαtgt : G.tgt cα = cf2 := eq_of_heq (Sigma.mk.inj hαc).2
                                            have h11 : G.src cg1 = G.tgt cf1 :=
                                              (eq_of_heq (Sigma.mk.inj hg1d).2).trans (eq_of_heq (Sigma.mk.inj hf1c).2).symm
                                            have h22 : G.src cg2 = G.tgt cf2 :=
                                              (eq_of_heq (Sigma.mk.inj hg2d).2).trans (eq_of_heq (Sigma.mk.inj hf2c).2).symm
                                            have hcompat : G.src (G.src cβ) = G.tgt (G.src cα) := by
                                              rw [hβsrc, hαsrc]; exact h11
                                            refine {
                                              val := ⟨kα + 2, G.hcomp cβ cα hcompat⟩
                                              isArr := Nat.zero_lt_succ (kα + 1)
                                              dom_eq := ?_
                                              cod_eq := ?_
                                            }
                                            · have hv := ofGradedCat_comp_val G cg1 cf1
                                                ⟨⟨kα + 1, cg1⟩, hg1v, hg1d, hg1c⟩
                                                ⟨⟨kα + 1, cf1⟩, hf1v, hf1d, hf1c⟩ rfl rfl h11
                                              rw [hv]
                                              dsimp only [ofGradedGlob]
                                              rw [G.src_hcomp]
                                              congr 1
                                              subst hβsrc; subst hαsrc; rfl
                                            · have hv := ofGradedCat_comp_val G cg2 cf2
                                                ⟨⟨kα + 1, cg2⟩, hg2v, hg2d, hg2c⟩
                                                ⟨⟨kα + 1, cf2⟩, hf2v, hf2d, hf2c⟩ rfl rfl h22
                                              rw [hv]
                                              dsimp only [ofGradedGlob]
                                              rw [G.tgt_hcomp]
                                              congr 1
                                              subst hβtgt; subst hαtgt; rfl

private theorem ofGradedHcomp_id (G : GradedStrictOmega)
    {A B D : (ofGradedGlob G).Ob}
    (g : Hom (ofGradedGlob G) B D) (f : Hom (ofGradedGlob G) A B) :
    (ofGradedHcomp G ((ofGradedCat G).id g.val) ((ofGradedCat G).id f.val)).val =
      ((ofGradedCat G).id ((ofGradedCat G).comp g f).val).val := by
  cases B with
  | mk nB cB =>
    cases g with
    | mk gv hgv hgd hgc =>
      cases gv with
      | mk ng cg =>
        cases ng with
        | zero => exact False.elim (Nat.not_lt_zero 0 hgv)
        | succ mg =>
          cases f with
          | mk fv hfv hfd hfc =>
            cases fv with
            | mk nf cf =>
              cases nf with
              | zero => exact False.elim (Nat.not_lt_zero 0 hfv)
              | succ mf =>
                dsimp only [ofGradedGlob] at hgd hfc
                have h1 : mg = nB := congrArg Sigma.fst hgd
                have h2 : mf = nB := congrArg Sigma.fst hfc
                subst h1; subst h2
                have hs : G.src cg = G.tgt cf :=
                  (eq_of_heq (Sigma.mk.inj hgd).2).trans (eq_of_heq (Sigma.mk.inj hfc).2).symm
                have hv := ofGradedCat_comp_val G cg cf
                  ⟨⟨mf + 1, cg⟩, hgv, hgd, hgc⟩ ⟨⟨mf + 1, cf⟩, hfv, hfd, hfc⟩ rfl rfl hs
                have hrhs : ((ofGradedCat G).id
                    ((ofGradedCat G).comp ⟨⟨mf + 1, cg⟩, hgv, hgd, hgc⟩ ⟨⟨mf + 1, cf⟩, hfv, hfd, hfc⟩).val).val =
                    ⟨mf + 2, G.idCell (G.vcomp cg cf hs)⟩ :=
                  congrArg (fun x => ((ofGradedCat G).id x).val) hv
                have hlhs : (ofGradedHcomp G ((ofGradedCat G).id (Hom.val ⟨⟨mf + 1, cg⟩, hgv, hgd, hgc⟩))
                    ((ofGradedCat G).id (Hom.val ⟨⟨mf + 1, cf⟩, hfv, hfd, hfc⟩))).val =
                    ⟨mf + 2, G.idCell (G.vcomp cg cf hs)⟩ := by
                  dsimp only [ofGradedHcomp, ofGradedCat]
                  rw [G.hcomp_id cg cf hs]
                exact hlhs.trans hrhs.symm

private theorem ofGradedHcomp_val_eq (G : GradedStrictOmega)
    {A B D : (ofGradedGlob G).Ob}
    {g1 g2 g1' g2' : Hom (ofGradedGlob G) B D} {f1 f2 f1' f2' : Hom (ofGradedGlob G) A B}
    (β : Hom (ofGradedGlob G) g1.val g2.val) (α : Hom (ofGradedGlob G) f1.val f2.val)
    (β' : Hom (ofGradedGlob G) g1'.val g2'.val) (α' : Hom (ofGradedGlob G) f1'.val f2'.val)
    (hg1 : g1 = g1') (hg2 : g2 = g2') (hf1 : f1 = f1') (hf2 : f2 = f2')
    (hβ : β.val = β'.val) (hα : α.val = α'.val) :
    (ofGradedHcomp G β α).val = (ofGradedHcomp G β' α').val := by
  subst hg1; subst hg2; subst hf1; subst hf2
  have hβ' : β = β' := hom_eq_of_val hβ
  have hα' : α = α' := hom_eq_of_val hα
  subst hβ'; subst hα'
  rfl

private def ofGradedAssoc (G : GradedStrictOmega) {A B D E : (ofGradedGlob G).Ob}
    (h : Hom (ofGradedGlob G) D E) (g : Hom (ofGradedGlob G) B D) (f : Hom (ofGradedGlob G) A B) :
    Hom (ofGradedGlob G) ((ofGradedCat G).comp ((ofGradedCat G).comp h g) f).val
      ((ofGradedCat G).comp h ((ofGradedCat G).comp g f)).val :=
  homCast rfl (ofGradedCat_comp_assoc G h g f)
    ((ofGradedCat G).id ((ofGradedCat G).comp ((ofGradedCat G).comp h g) f).val)

private def ofGradedLeftUnit (G : GradedStrictOmega) {A B : (ofGradedGlob G).Ob}
    (f : Hom (ofGradedGlob G) A B) :
    Hom (ofGradedGlob G) ((ofGradedCat G).comp ((ofGradedCat G).id B) f).val f.val :=
  homCast rfl (ofGradedCat_comp_id_left G f)
    ((ofGradedCat G).id ((ofGradedCat G).comp ((ofGradedCat G).id B) f).val)

private def ofGradedRightUnit (G : GradedStrictOmega) {A B : (ofGradedGlob G).Ob}
    (f : Hom (ofGradedGlob G) A B) :
    Hom (ofGradedGlob G) ((ofGradedCat G).comp f ((ofGradedCat G).id A)).val f.val :=
  homCast rfl (ofGradedCat_comp_id_right G f)
    ((ofGradedCat G).id ((ofGradedCat G).comp f ((ofGradedCat G).id A)).val)

private theorem ofGraded_pentagon_equiv (G : GradedStrictOmega)
    {A B D E F : (ofGradedGlob G).Ob}
    (k : Hom (ofGradedGlob G) E F) (h : Hom (ofGradedGlob G) D E)
    (g : Hom (ofGradedGlob G) B D) (f : Hom (ofGradedGlob G) A B) :
    Nonempty (TreeEquiv (ofGradedCat G)
      ((ofGradedCat G).comp (ofGradedAssoc G k h ((ofGradedCat G).comp g f))
        (ofGradedAssoc G ((ofGradedCat G).comp k h) g f)).val
      ((ofGradedCat G).comp (ofGradedHcomp G ((ofGradedCat G).id k.val) (ofGradedAssoc G h g f))
        ((ofGradedCat G).comp (ofGradedAssoc G k ((ofGradedCat G).comp h g) f)
          (ofGradedHcomp G (ofGradedAssoc G k h g) ((ofGradedCat G).id f.val)))).val) := by
  have hL : ((ofGradedCat G).comp (ofGradedAssoc G k h ((ofGradedCat G).comp g f))
      (ofGradedAssoc G ((ofGradedCat G).comp k h) g f)).val =
      ((ofGradedCat G).id ((ofGradedCat G).comp ((ofGradedCat G).comp ((ofGradedCat G).comp k h) g) f).val).val :=
    comp_id_cast_val (ofGradedCat_comp_assoc G ((ofGradedCat G).comp k h) g f)
      (ofGradedCat_comp_assoc G k h ((ofGradedCat G).comp g f))
      _ _ rfl rfl (ofGradedCat_comp_id_left G ((ofGradedCat G).id _))
  have hR1 : (ofGradedHcomp G (ofGradedAssoc G k h g) ((ofGradedCat G).id f.val)).val =
      ((ofGradedCat G).id ((ofGradedCat G).comp ((ofGradedCat G).comp ((ofGradedCat G).comp k h) g) f).val).val := by
    have hkhg : (ofGradedCat G).comp ((ofGradedCat G).comp k h) g =
        (ofGradedCat G).comp k ((ofGradedCat G).comp h g) :=
      hom_eq_of_val (ofGradedCat_comp_assoc G k h g)
    exact (ofGradedHcomp_val_eq G _ _ _ _ rfl hkhg.symm rfl rfl rfl rfl).trans
      (ofGradedHcomp_id G ((ofGradedCat G).comp ((ofGradedCat G).comp k h) g) f)
  have hR3 : (ofGradedHcomp G ((ofGradedCat G).id k.val) (ofGradedAssoc G h g f)).val =
      ((ofGradedCat G).id ((ofGradedCat G).comp k ((ofGradedCat G).comp ((ofGradedCat G).comp h g) f)).val).val := by
    have hhgf : (ofGradedCat G).comp ((ofGradedCat G).comp h g) f =
        (ofGradedCat G).comp h ((ofGradedCat G).comp g f) :=
      hom_eq_of_val (ofGradedCat_comp_assoc G h g f)
    exact (ofGradedHcomp_val_eq G _ _ _ _ rfl rfl rfl hhgf.symm rfl rfl).trans
      (ofGradedHcomp_id G k ((ofGradedCat G).comp ((ofGradedCat G).comp h g) f))
  have hX01 : ((ofGradedCat G).comp ((ofGradedCat G).comp ((ofGradedCat G).comp k h) g) f).val =
      ((ofGradedCat G).comp ((ofGradedCat G).comp k ((ofGradedCat G).comp h g)) f).val := by
    have h' : (ofGradedCat G).comp ((ofGradedCat G).comp k h) g =
        (ofGradedCat G).comp k ((ofGradedCat G).comp h g) :=
      hom_eq_of_val (ofGradedCat_comp_assoc G k h g)
    rw [h']
  have hX12 : ((ofGradedCat G).comp ((ofGradedCat G).comp k ((ofGradedCat G).comp h g)) f).val =
      ((ofGradedCat G).comp k ((ofGradedCat G).comp ((ofGradedCat G).comp h g) f)).val :=
    ofGradedCat_comp_assoc G k ((ofGradedCat G).comp h g) f
  have hX23 : ((ofGradedCat G).comp k ((ofGradedCat G).comp ((ofGradedCat G).comp h g) f)).val =
      ((ofGradedCat G).comp k ((ofGradedCat G).comp h ((ofGradedCat G).comp g f))).val := by
    have h' : (ofGradedCat G).comp ((ofGradedCat G).comp h g) f =
        (ofGradedCat G).comp h ((ofGradedCat G).comp g f) :=
      hom_eq_of_val (ofGradedCat_comp_assoc G h g f)
    rw [h']
  have hR12 : ((ofGradedCat G).comp (ofGradedAssoc G k ((ofGradedCat G).comp h g) f)
      (ofGradedHcomp G (ofGradedAssoc G k h g) ((ofGradedCat G).id f.val))).val =
      ((ofGradedCat G).id ((ofGradedCat G).comp ((ofGradedCat G).comp ((ofGradedCat G).comp k h) g) f).val).val :=
    comp_id_cast_val hX01 hX12 _ _ rfl hR1 (ofGradedCat_comp_id_left G ((ofGradedCat G).id _))
  have hR : ((ofGradedCat G).comp (ofGradedHcomp G ((ofGradedCat G).id k.val) (ofGradedAssoc G h g f))
      ((ofGradedCat G).comp (ofGradedAssoc G k ((ofGradedCat G).comp h g) f)
        (ofGradedHcomp G (ofGradedAssoc G k h g) ((ofGradedCat G).id f.val)))).val =
      ((ofGradedCat G).id ((ofGradedCat G).comp ((ofGradedCat G).comp ((ofGradedCat G).comp k h) g) f).val).val :=
    comp_id_cast_val (hX01.trans hX12) hX23 _ _ hR3 hR12 (ofGradedCat_comp_id_left G ((ofGradedCat G).id _))
  rw [hL, hR]
  exact ⟨treeEquivRefl (ofGradedCat G) (fun x => ofGradedCat_comp_id_left G ((ofGradedCat G).id x)) _⟩

private theorem ofGraded_triangle_equiv (G : GradedStrictOmega)
    {A B D : (ofGradedGlob G).Ob}
    (g : Hom (ofGradedGlob G) B D) (f : Hom (ofGradedGlob G) A B) :
    Nonempty (TreeEquiv (ofGradedCat G)
      ((ofGradedCat G).comp (ofGradedHcomp G ((ofGradedCat G).id g.val) (ofGradedLeftUnit G f))
        (ofGradedAssoc G g ((ofGradedCat G).id B) f)).val
      (ofGradedHcomp G (ofGradedRightUnit G g) ((ofGradedCat G).id f.val)).val) := by
  have hR : (ofGradedHcomp G (ofGradedRightUnit G g) ((ofGradedCat G).id f.val)).val =
      ((ofGradedCat G).id ((ofGradedCat G).comp g f).val).val := by
    have h' : (ofGradedCat G).comp g ((ofGradedCat G).id B) = g :=
      hom_eq_of_val (ofGradedCat_comp_id_right G g)
    have hv : (ofGradedRightUnit G g).val = ((ofGradedCat G).id g.val).val := by
      dsimp only [ofGradedRightUnit, homCast]
      exact congrArg (fun x => ((ofGradedCat G).id x).val) (ofGradedCat_comp_id_right G g)
    exact (ofGradedHcomp_val_eq G _ _ _ _ h' rfl rfl rfl hv rfl).trans (ofGradedHcomp_id G g f)
  have hL2 : (ofGradedHcomp G ((ofGradedCat G).id g.val) (ofGradedLeftUnit G f)).val =
      ((ofGradedCat G).id ((ofGradedCat G).comp g ((ofGradedCat G).comp ((ofGradedCat G).id B) f)).val).val := by
    have h' : (ofGradedCat G).comp ((ofGradedCat G).id B) f = f :=
      hom_eq_of_val (ofGradedCat_comp_id_left G f)
    have hv : (ofGradedLeftUnit G f).val = ((ofGradedCat G).id f.val).val := by
      dsimp only [ofGradedLeftUnit, homCast]
      exact congrArg (fun x => ((ofGradedCat G).id x).val) (ofGradedCat_comp_id_left G f)
    have hstep := (ofGradedHcomp_val_eq G _ _ _ _ rfl rfl h' rfl rfl hv).trans (ofGradedHcomp_id G g f)
    exact hstep.trans (congrArg (fun x => ((ofGradedCat G).id ((ofGradedCat G).comp g x).val).val) h'.symm)
  have hX01 : ((ofGradedCat G).comp ((ofGradedCat G).comp g ((ofGradedCat G).id B)) f).val =
      ((ofGradedCat G).comp g ((ofGradedCat G).comp ((ofGradedCat G).id B) f)).val :=
    ofGradedCat_comp_assoc G g ((ofGradedCat G).id B) f
  have hX12 : ((ofGradedCat G).comp g ((ofGradedCat G).comp ((ofGradedCat G).id B) f)).val =
      ((ofGradedCat G).comp g f).val := by
    have h' : (ofGradedCat G).comp ((ofGradedCat G).id B) f = f :=
      hom_eq_of_val (ofGradedCat_comp_id_left G f)
    rw [h']
  have hL : ((ofGradedCat G).comp (ofGradedHcomp G ((ofGradedCat G).id g.val) (ofGradedLeftUnit G f))
      (ofGradedAssoc G g ((ofGradedCat G).id B) f)).val =
      ((ofGradedCat G).id ((ofGradedCat G).comp g f).val).val := by
    have h1 := comp_id_cast_val hX01 hX12
      (ofGradedHcomp G ((ofGradedCat G).id g.val) (ofGradedLeftUnit G f))
      (ofGradedAssoc G g ((ofGradedCat G).id B) f)
      hL2 rfl (ofGradedCat_comp_id_left G ((ofGradedCat G).id _))
    exact h1.trans (congrArg (fun x => ((ofGradedCat G).id x).val) (hX01.trans hX12))
  rw [hL, hR]
  exact ⟨treeEquivRefl (ofGradedCat G) (fun x => ofGradedCat_comp_id_left G ((ofGradedCat G).id x)) _⟩

private def ofGradedWeakOmega (G : GradedStrictOmega) : SingleSortedWeakOmega :=
  SingleSortedWeakOmega.mk
    (toSingleSortedCat := ofGradedCat G)
    (hcomp := @ofGradedHcomp G)
    (assoc := @ofGradedAssoc G)
    (leftUnit := @ofGradedLeftUnit G)
    (rightUnit := @ofGradedRightUnit G)
    (assoc_equiv := fun h g f => by
      rw [ofGradedCat_comp_assoc G h g f]
      exact ⟨treeEquivRefl (ofGradedCat G) (fun x => ofGradedCat_comp_id_left G ((ofGradedCat G).id x)) _⟩)
    (leftUnit_equiv := fun f => by
      rw [ofGradedCat_comp_id_left G f]
      exact ⟨treeEquivRefl (ofGradedCat G) (fun x => ofGradedCat_comp_id_left G ((ofGradedCat G).id x)) _⟩)
    (rightUnit_equiv := fun f => by
      rw [ofGradedCat_comp_id_right G f]
      exact ⟨treeEquivRefl (ofGradedCat G) (fun x => ofGradedCat_comp_id_left G ((ofGradedCat G).id x)) _⟩)
    (pentagon_equiv := @ofGraded_pentagon_equiv G)
    (triangle_equiv := @ofGraded_triangle_equiv G)

private theorem part2_isNCell_ofGraded (G : GradedStrictOmega) :
    ∀ (k n : Nat) (c : G.Cell n), isNCell (ofGradedGlob G) k ⟨n, c⟩ ↔ k ≤ n
  | 0, n, _ => ⟨fun _ => Nat.zero_le n, fun _ => trivial⟩
  | k + 1, 0, _ => ⟨fun ⟨h, _, _⟩ => False.elim (Nat.not_lt_zero 0 h),
      fun h => False.elim (Nat.not_succ_le_zero k h)⟩
  | k + 1, n + 1, c => by
    constructor
    · rintro ⟨_, hdom, _⟩
      exact Nat.succ_le_succ ((part2_isNCell_ofGraded G k n (G.src c)).mp hdom)
    · intro hle
      have hk := Nat.le_of_succ_le_succ hle
      exact ⟨Nat.zero_lt_succ n,
        (part2_isNCell_ofGraded G k n (G.src c)).mpr hk,
        (part2_isNCell_ofGraded G k n (G.tgt c)).mpr hk⟩

/-! ## Part 3: Untyped Single-Sorted Dimension Pathologies -/

private def cyclicCat : SingleSortedCat where
  Ob := Unit
  IsArrow := fun _ => True
  dom := fun _ _ => ()
  cod := fun _ _ => ()
  globular := fun _ _ _ _ => ⟨rfl, rfl⟩
  id := fun _ => ⟨(), trivial, rfl, rfl⟩
  comp := fun _ _ => ⟨(), trivial, rfl, rfl⟩

private def cyclicWeakOmega : SingleSortedWeakOmega where
  toSingleSortedCat := cyclicCat
  hcomp := fun _ _ => ⟨(), trivial, rfl, rfl⟩
  assoc := fun _ _ _ => ⟨(), trivial, rfl, rfl⟩
  leftUnit := fun _ => ⟨(), trivial, rfl, rfl⟩
  rightUnit := fun _ => ⟨(), trivial, rfl, rfl⟩
  assoc_equiv := fun _ _ _ => ⟨treeEquivRefl cyclicCat (fun _ => rfl) ()⟩
  leftUnit_equiv := fun _ => ⟨treeEquivRefl cyclicCat (fun _ => rfl) ()⟩
  rightUnit_equiv := fun _ => ⟨treeEquivRefl cyclicCat (fun _ => rfl) ()⟩
  pentagon_equiv := fun _ _ _ _ => ⟨treeEquivRefl cyclicCat (fun _ => rfl) ()⟩
  triangle_equiv := fun _ _ => ⟨treeEquivRefl cyclicCat (fun _ => rfl) ()⟩

private theorem cyclicWeakOmega_all_ncells :
    ∀ n : Nat, isNCell cyclicWeakOmega.toSingleSortedGlobular n ()
  | 0 => trivial
  | n + 1 => ⟨trivial, cyclicWeakOmega_all_ncells n, cyclicWeakOmega_all_ncells n⟩

private def mixedDimGlob : SingleSortedGlobular where
  Ob := Bool
  IsArrow := fun b => b = true
  dom := fun _ _ => true
  cod := fun _ _ => false
  globular := fun _ _ _ hcod => False.elim (by cases hcod)

/-! ## Part 4: Non-Contractibility of `TreeEquiv` and Higher Coherence Separation -/

private def deloopZ2_tree_false : TreeEquiv (ofGradedCat deloopZ2) ⟨0, ()⟩ ⟨0, ()⟩ :=
  treeEquivRefl (ofGradedCat deloopZ2) (fun x => ofGradedCat_comp_id_left deloopZ2 ((ofGradedCat deloopZ2).id x)) ⟨0, ()⟩

private def deloopZ2_tree_true : TreeEquiv (ofGradedCat deloopZ2) ⟨0, ()⟩ ⟨0, ()⟩ :=
  let f : Hom (ofGradedGlob deloopZ2) ⟨0, ()⟩ ⟨0, ()⟩ := ⟨⟨1, true⟩, Nat.zero_lt_one, rfl, rfl⟩
  have hcomp : ((ofGradedCat deloopZ2).comp f f).val = ((ofGradedCat deloopZ2).id ⟨0, ()⟩).val := rfl
  let Tsub : TreeEquiv (ofGradedCat deloopZ2) ((ofGradedCat deloopZ2).comp f f).val ((ofGradedCat deloopZ2).id ⟨0, ()⟩).val := by
    rw [hcomp]
    exact treeEquivRefl (ofGradedCat deloopZ2)
      (fun x => ofGradedCat_comp_id_left deloopZ2 ((ofGradedCat deloopZ2).id x)) _
  treeEquivBuild f f Tsub Tsub

private theorem deloopZ2_trees_ne : deloopZ2_tree_false ≠ deloopZ2_tree_true := by
  intro heq
  have hval := congrArg (fun T => (T.f0 []).val) heq
  dsimp only [deloopZ2_tree_false, deloopZ2_tree_true, treeEquivRefl, treeEquivBuild, homCast,
    ofGradedCat, iterId, deloopZ2] at hval
  have hb : false = true := eq_of_heq (Sigma.mk.inj hval).2
  cases hb

private theorem trunc2Z2_pentagon_not_equiv :
    ¬ Nonempty (TreeEquiv trunc2Z2Cat
      (.cell2 false (pentagonPath1Bit true true true false))
      (.cell2 false (pentagonPath2Bit true true true false))) := by
  rintro ⟨T⟩
  have hf := homCast T.root0 T.root1 (T.f0 [])
  cases hf with
  | mk v hv hd hc =>
    dsimp only [pentagonPath1Bit, pentagonPath2Bit, nonCocycleAssoc] at hd hc
    cases v with
    | obj0 => exact False.elim hv
    | cell1 _ => cases hd
    | cell2 _ _ => cases hd
    | idHigher n b c =>
      cases n with
      | zero =>
        dsimp only [trunc2Z2Cat] at hd hc
        have h1 : c = false := by injection hd
        have h2 : c = true := by injection hc
        rw [h1] at h2
        cases h2
      | succ _ => cases hd

/-! ### Indiscrete-at-Level-3 `ℤ/2` Model Satisfying All MO 153204 Axioms Yet Failing Strict Pentagon -/

private inductive IncohZ2Cell : Type where
  | obj0 : IncohZ2Cell
  | cell1 : Bool → IncohZ2Cell
  | cell2 : Bool → Bool → IncohZ2Cell
  | cell3 : Bool → Bool → Bool → IncohZ2Cell
  | cellHigher : Nat → Bool → Bool → Bool → IncohZ2Cell

private def incohZ2Glob : SingleSortedGlobular where
  Ob := IncohZ2Cell
  IsArrow := fun x => match x with | .obj0 => False | _ => True
  dom := fun x hx => match x, hx with
    | .obj0, h => False.elim h
    | .cell1 _, _ => .obj0
    | .cell2 b _, _ => .cell1 b
    | .cell3 b c1 _, _ => .cell2 b c1
    | .cellHigher 0 b c1 c2, _ => .cell3 b c1 c2
    | .cellHigher (n + 1) b c1 c2, _ => .cellHigher n b c1 c2
  cod := fun x hx => match x, hx with
    | .obj0, h => False.elim h
    | .cell1 _, _ => .obj0
    | .cell2 b _, _ => .cell1 b
    | .cell3 b _ c2, _ => .cell2 b c2
    | .cellHigher 0 b c1 c2, _ => .cell3 b c1 c2
    | .cellHigher (n + 1) b c1 c2, _ => .cellHigher n b c1 c2
  globular := fun α hα hdom hcod => by
    cases α with
    | obj0 => exact False.elim hα
    | cell1 _ => exact False.elim hdom
    | cell2 _ _ => exact ⟨rfl, rfl⟩
    | cell3 _ _ _ => exact ⟨rfl, rfl⟩
    | cellHigher n _ _ _ =>
      cases n with
      | zero => exact ⟨rfl, rfl⟩
      | succ _ => exact ⟨rfl, rfl⟩

private def incohZ2Cat : SingleSortedCat where
  toSingleSortedGlobular := incohZ2Glob
  id := fun x => match x with
    | .obj0 => ⟨.cell1 false, trivial, rfl, rfl⟩
    | .cell1 b => ⟨.cell2 b false, trivial, rfl, rfl⟩
    | .cell2 b c => ⟨.cell3 b c c, trivial, rfl, rfl⟩
    | .cell3 b c1 c2 => ⟨.cellHigher 0 b c1 c2, trivial, rfl, rfl⟩
    | .cellHigher n b c1 c2 => ⟨.cellHigher (n + 1) b c1 c2, trivial, rfl, rfl⟩
  comp := fun {A B D} g f => by
    cases g with
    | mk gv hgv hgd hgc =>
      cases f with
      | mk fv hfv hfd hfc =>
        cases gv with
        | obj0 => exact False.elim hgv
        | cell1 b2 =>
          cases fv with
          | obj0 => exact False.elim hfv
          | cell1 b1 => exact ⟨.cell1 (xor b2 b1), trivial, hfd, hgc⟩
          | cell2 _ _ => exact False.elim (by cases (hgd.trans hfc.symm))
          | cell3 _ _ _ => exact False.elim (by cases (hgd.trans hfc.symm))
          | cellHigher n _ _ _ => cases n <;> exact False.elim (by cases (hgd.trans hfc.symm))
        | cell2 b2 c2 =>
          cases fv with
          | obj0 => exact False.elim hfv
          | cell1 _ => exact False.elim (by cases (hgd.trans hfc.symm))
          | cell2 b1 c1 =>
            exact ⟨.cell2 b2 (xor c2 c1), trivial, by
              have hb : b2 = b1 := by injection (hgd.trans hfc.symm)
              rw [hb]; exact hfd, hgc⟩
          | cell3 _ _ _ => exact False.elim (by cases (hgd.trans hfc.symm))
          | cellHigher n _ _ _ => cases n <;> exact False.elim (by cases (hgd.trans hfc.symm))
        | cell3 b2 c2 c3 =>
          cases fv with
          | obj0 => exact False.elim hfv
          | cell1 _ => exact False.elim (by cases (hgd.trans hfc.symm))
          | cell2 _ _ => exact False.elim (by cases (hgd.trans hfc.symm))
          | cell3 b1 c1 c2' =>
            exact ⟨.cell3 b2 c1 c3, trivial, by
              have hbc : IncohZ2Cell.cell2 b2 c2 = IncohZ2Cell.cell2 b1 c2' := hgd.trans hfc.symm
              have hb : b2 = b1 := by injection hbc
              rw [hb]; exact hfd, hgc⟩
          | cellHigher n _ _ _ => cases n <;> exact False.elim (by cases (hgd.trans hfc.symm))
        | cellHigher n2 b2 c1 c2 =>
          cases n2 with
          | zero =>
            cases fv with
            | obj0 => exact False.elim hfv
            | cell1 _ => exact False.elim (by cases (hgd.trans hfc.symm))
            | cell2 _ _ => exact False.elim (by cases (hgd.trans hfc.symm))
            | cell3 _ _ _ => exact False.elim (by cases (hgd.trans hfc.symm))
            | cellHigher n1 b1 c1' c2' =>
              cases n1 with
              | zero =>
                exact ⟨.cellHigher 0 b2 c1 c2, trivial, by
                  have h3 := hgd.trans hfc.symm
                  rw [h3]; exact hfd, hgc⟩
              | succ _ => exact False.elim (by cases (hgd.trans hfc.symm))
          | succ m2 =>
            cases fv with
            | obj0 => exact False.elim hfv
            | cell1 _ => exact False.elim (by cases (hgd.trans hfc.symm))
            | cell2 _ _ => exact False.elim (by cases (hgd.trans hfc.symm))
            | cell3 _ _ _ => exact False.elim (by cases (hgd.trans hfc.symm))
            | cellHigher n1 b1 c1' c2' =>
              cases n1 with
              | zero => exact False.elim (by cases (hgd.trans hfc.symm))
              | succ m1 =>
                exact ⟨.cellHigher (m2 + 1) b2 c1 c2, trivial, by
                  have heq := hgd.trans hfc.symm
                  rw [heq]; exact hfd, hgc⟩

private theorem incohZ2Cat_id_idem (x : IncohZ2Cell) :
    (incohZ2Cat.comp (incohZ2Cat.id x) (incohZ2Cat.id x)).val = (incohZ2Cat.id x).val := by
  cases x with
  | obj0 => rfl
  | cell1 _ => rfl
  | cell2 _ _ => rfl
  | cell3 _ _ _ => rfl
  | cellHigher n _ _ _ => cases n <;> rfl

private theorem incohZ2Cat_cell2_equiv (b c1 c2 : Bool) :
    Nonempty (TreeEquiv incohZ2Cat (.cell2 b c1) (.cell2 b c2)) :=
  ⟨treeEquivBuild
    (f := (⟨.cell3 b c1 c2, trivial, rfl, rfl⟩ : Hom incohZ2Cat.toSingleSortedGlobular (.cell2 b c1) (.cell2 b c2)))
    (g := (⟨.cell3 b c2 c1, trivial, rfl, rfl⟩ : Hom incohZ2Cat.toSingleSortedGlobular (.cell2 b c2) (.cell2 b c1)))
    (treeEquivRefl incohZ2Cat incohZ2Cat_id_idem (.cell3 b c1 c1))
    (treeEquivRefl incohZ2Cat incohZ2Cat_id_idem (.cell3 b c2 c2))⟩

private theorem incohZ2Cat_comp_id_left {A B : IncohZ2Cell} (f : Hom incohZ2Glob A B) :
    (incohZ2Cat.comp (incohZ2Cat.id B) f).val = f.val := by
  cases f with
  | mk fv hfv hfd hfc =>
    cases fv with
    | obj0 => exact False.elim hfv
    | cell1 b =>
      dsimp only [incohZ2Glob] at hfc; subst hfc; cases b <;> rfl
    | cell2 b c =>
      dsimp only [incohZ2Glob] at hfc; subst hfc; cases c <;> rfl
    | cell3 b c1 c2 =>
      dsimp only [incohZ2Glob] at hfc; subst hfc; rfl
    | cellHigher n b c1 c2 =>
      cases n <;> (dsimp only [incohZ2Glob] at hfc; subst hfc; rfl)

private theorem incohZ2Cat_comp_id_right {A B : IncohZ2Cell} (f : Hom incohZ2Glob A B) :
    (incohZ2Cat.comp f (incohZ2Cat.id A)).val = f.val := by
  cases f with
  | mk fv hfv hfd hfc =>
    cases fv with
    | obj0 => exact False.elim hfv
    | cell1 b =>
      dsimp only [incohZ2Glob] at hfd; subst hfd; cases b <;> rfl
    | cell2 b c =>
      dsimp only [incohZ2Glob] at hfd; subst hfd; cases c <;> rfl
    | cell3 b c1 c2 =>
      dsimp only [incohZ2Glob] at hfd; subst hfd; rfl
    | cellHigher n b c1 c2 =>
      cases n <;> (dsimp only [incohZ2Glob] at hfd; subst hfd; rfl)

private theorem incohZ2Cat_comp_assoc {A B D E : IncohZ2Cell}
    (h : Hom incohZ2Glob D E) (g : Hom incohZ2Glob B D) (f : Hom incohZ2Glob A B) :
    (incohZ2Cat.comp (incohZ2Cat.comp h g) f).val =
      (incohZ2Cat.comp h (incohZ2Cat.comp g f)).val := by
  cases h with
  | mk hv hhv hhd hhc =>
    cases g with
    | mk gv hgv hgd hgc =>
      cases f with
      | mk fv hfv hfd hfc =>
        cases hv with
        | obj0 => exact False.elim hhv
        | cell1 b3 =>
          cases gv with
          | obj0 => exact False.elim hgv
          | cell1 b2 =>
            cases fv with
            | obj0 => exact False.elim hfv
            | cell1 b1 => dsimp only [incohZ2Cat]; cases b3 <;> cases b2 <;> cases b1 <;> rfl
            | cell2 _ _ => exact False.elim (by cases (hgd.trans hfc.symm))
            | cell3 _ _ _ => exact False.elim (by cases (hgd.trans hfc.symm))
            | cellHigher n _ _ _ => cases n <;> exact False.elim (by cases (hgd.trans hfc.symm))
          | cell2 _ _ => exact False.elim (by cases (hhd.trans hgc.symm))
          | cell3 _ _ _ => exact False.elim (by cases (hhd.trans hgc.symm))
          | cellHigher n _ _ _ => cases n <;> exact False.elim (by cases (hhd.trans hgc.symm))
        | cell2 b3 c3 =>
          cases gv with
          | obj0 => exact False.elim hgv
          | cell1 _ => exact False.elim (by cases (hhd.trans hgc.symm))
          | cell2 b2 c2 =>
            cases fv with
            | obj0 => exact False.elim hfv
            | cell1 _ => exact False.elim (by cases (hgd.trans hfc.symm))
            | cell2 b1 c1 => dsimp only [incohZ2Cat]; cases c3 <;> cases c2 <;> cases c1 <;> rfl
            | cell3 _ _ _ => exact False.elim (by cases (hgd.trans hfc.symm))
            | cellHigher n _ _ _ => cases n <;> exact False.elim (by cases (hgd.trans hfc.symm))
          | cell3 _ _ _ => exact False.elim (by cases (hhd.trans hgc.symm))
          | cellHigher n _ _ _ => cases n <;> exact False.elim (by cases (hhd.trans hgc.symm))
        | cell3 b3 c3a c3b =>
          cases gv with
          | obj0 => exact False.elim hgv
          | cell1 _ => exact False.elim (by cases (hhd.trans hgc.symm))
          | cell2 _ _ => exact False.elim (by cases (hhd.trans hgc.symm))
          | cell3 b2 c2a c2b =>
            cases fv with
            | obj0 => exact False.elim hfv
            | cell1 _ => exact False.elim (by cases (hgd.trans hfc.symm))
            | cell2 _ _ => exact False.elim (by cases (hgd.trans hfc.symm))
            | cell3 b1 c1a c1b => rfl
            | cellHigher n _ _ _ => cases n <;> exact False.elim (by cases (hgd.trans hfc.symm))
          | cellHigher n _ _ _ => cases n <;> exact False.elim (by cases (hhd.trans hgc.symm))
        | cellHigher n3 b3 c3a c3b =>
          cases n3 with
          | zero =>
            cases gv with
            | obj0 => exact False.elim hgv
            | cell1 _ => exact False.elim (by cases (hhd.trans hgc.symm))
            | cell2 _ _ => exact False.elim (by cases (hhd.trans hgc.symm))
            | cell3 _ _ _ => exact False.elim (by cases (hhd.trans hgc.symm))
            | cellHigher n2 b2 c2a c2b =>
              cases n2 with
              | zero =>
                cases fv with
                | obj0 => exact False.elim hfv
                | cell1 _ => exact False.elim (by cases (hgd.trans hfc.symm))
                | cell2 _ _ => exact False.elim (by cases (hgd.trans hfc.symm))
                | cell3 _ _ _ => exact False.elim (by cases (hgd.trans hfc.symm))
                | cellHigher n1 _ _ _ =>
                  cases n1 with
                  | zero => rfl
                  | succ _ => exact False.elim (by cases (hgd.trans hfc.symm))
              | succ _ => exact False.elim (by cases (hhd.trans hgc.symm))
          | succ m3 =>
            cases gv with
            | obj0 => exact False.elim hgv
            | cell1 _ => exact False.elim (by cases (hhd.trans hgc.symm))
            | cell2 _ _ => exact False.elim (by cases (hhd.trans hgc.symm))
            | cell3 _ _ _ => exact False.elim (by cases (hhd.trans hgc.symm))
            | cellHigher n2 b2 c2a c2b =>
              cases n2 with
              | zero => exact False.elim (by cases (hhd.trans hgc.symm))
              | succ m2 =>
                cases fv with
                | obj0 => exact False.elim hfv
                | cell1 _ => exact False.elim (by cases (hgd.trans hfc.symm))
                | cell2 _ _ => exact False.elim (by cases (hgd.trans hfc.symm))
                | cell3 _ _ _ => exact False.elim (by cases (hgd.trans hfc.symm))
                | cellHigher n1 _ _ _ =>
                  cases n1 with
                  | zero => exact False.elim (by cases (hgd.trans hfc.symm))
                  | succ m1 => rfl

private theorem incohZ2Cat_parallel_equiv {A B : IncohZ2Cell}
    (u v : Hom incohZ2Glob A B) (hnot1 : ∀ b, u.val ≠ .cell1 b) :
    Nonempty (TreeEquiv incohZ2Cat u.val v.val) := by
  cases u with
  | mk uv huv hud huc =>
    cases v with
    | mk vv hvv hvd hvc =>
      cases uv with
      | obj0 => exact False.elim huv
      | cell1 b => exact False.elim (hnot1 b rfl)
      | cell2 b c1 =>
        cases vv with
        | obj0 => exact False.elim hvv
        | cell1 _ => exact False.elim (by cases (hud.trans hvd.symm))
        | cell2 b' c2 =>
          have hb : b = b' := by injection (hud.trans hvd.symm)
          subst hb
          exact incohZ2Cat_cell2_equiv b c1 c2
        | cell3 _ _ _ => exact False.elim (by cases (hud.trans hvd.symm))
        | cellHigher n _ _ _ => cases n <;> exact False.elim (by cases (hud.trans hvd.symm))
      | cell3 b c1 c2 =>
        cases vv with
        | obj0 => exact False.elim hvv
        | cell1 _ => exact False.elim (by cases (hud.trans hvd.symm))
        | cell2 _ _ => exact False.elim (by cases (hud.trans hvd.symm))
        | cell3 b' c1' c2' =>
          have h1 : IncohZ2Cell.cell2 b c1 = IncohZ2Cell.cell2 b' c1' := hud.trans hvd.symm
          have h2 : IncohZ2Cell.cell2 b c2 = IncohZ2Cell.cell2 b' c2' := huc.trans hvc.symm
          have hb : b = b' := by injection h1
          have hc1 : c1 = c1' := by injection h1
          have hc2 : c2 = c2' := by injection h2
          subst hb; subst hc1; subst hc2
          exact ⟨treeEquivRefl incohZ2Cat incohZ2Cat_id_idem (.cell3 b c1 c2)⟩
        | cellHigher n _ _ _ => cases n <;> exact False.elim (by cases (hud.trans hvd.symm))
      | cellHigher n b c1 c2 =>
        cases n with
        | zero =>
          cases vv with
          | obj0 => exact False.elim hvv
          | cell1 _ => exact False.elim (by cases (hud.trans hvd.symm))
          | cell2 _ _ => exact False.elim (by cases (hud.trans hvd.symm))
          | cell3 _ _ _ => exact False.elim (by cases (hud.trans hvd.symm))
          | cellHigher n' b' c1' c2' =>
            cases n' with
            | zero =>
              have h3 : IncohZ2Cell.cell3 b c1 c2 = IncohZ2Cell.cell3 b' c1' c2' := hud.trans hvd.symm
              have hb : b = b' := by injection h3
              have hc1 : c1 = c1' := by injection h3
              have hc2 : c2 = c2' := by injection h3
              subst hb; subst hc1; subst hc2
              exact ⟨treeEquivRefl incohZ2Cat incohZ2Cat_id_idem (.cellHigher 0 b c1 c2)⟩
            | succ _ => exact False.elim (by cases (hud.trans hvd.symm))
        | succ k =>
          cases vv with
          | obj0 => exact False.elim hvv
          | cell1 _ => exact False.elim (by cases (hud.trans hvd.symm))
          | cell2 _ _ => exact False.elim (by cases (hud.trans hvd.symm))
          | cell3 _ _ _ => exact False.elim (by cases (hud.trans hvd.symm))
          | cellHigher n' b' c1' c2' =>
            cases n' with
            | zero => exact False.elim (by cases (hud.trans hvd.symm))
            | succ k' =>
              have h3 : IncohZ2Cell.cellHigher k b c1 c2 = IncohZ2Cell.cellHigher k' b' c1' c2' := hud.trans hvd.symm
              have hk : k = k' := by injection h3
              have hb : b = b' := by injection h3
              have hc1 : c1 = c1' := by injection h3
              have hc2 : c2 = c2' := by injection h3
              subst hk; subst hb; subst hc1; subst hc2
              exact ⟨treeEquivRefl incohZ2Cat incohZ2Cat_id_idem (.cellHigher (k + 1) b c1 c2)⟩

private def incohZ2Hcomp {A B D : IncohZ2Cell}
    {g1 g2 : Hom incohZ2Glob B D} {f1 f2 : Hom incohZ2Glob A B}
    (β : Hom incohZ2Glob g1.val g2.val) (α : Hom incohZ2Glob f1.val f2.val) :
    Hom incohZ2Glob (incohZ2Cat.comp g1 f1).val (incohZ2Cat.comp g2 f2).val := by
  cases g1 with
  | mk g1v hg1v hg1d hg1c =>
    cases g2 with
    | mk g2v hg2v hg2d hg2c =>
      cases f1 with
      | mk f1v hf1v hf1d hf1c =>
        cases f2 with
        | mk f2v hf2v hf2d hf2c =>
          cases β with
          | mk βv hβv hβd hβc =>
            cases α with
            | mk αv hαv hαd hαc =>
              cases g1v with
              | obj0 => exact False.elim hg1v
              | cell1 bg1 =>
                cases f1v with
                | obj0 => exact False.elim hf1v
                | cell1 bf1 =>
                  cases βv with
                  | obj0 => exact False.elim hβv
                  | cell1 _ => exact False.elim (by cases hβd)
                  | cell2 bβ cβ =>
                    cases αv with
                    | obj0 => exact False.elim hαv
                    | cell1 _ => exact False.elim (by cases hαd)
                    | cell2 bα cα =>
                      have h1 : bβ = bg1 := by injection hβd
                      have h2 : bα = bf1 := by injection hαd
                      have h3 : g2v = .cell1 bβ := hβc.symm
                      have h4 : f2v = .cell1 bα := hαc.symm
                      subst h1; subst h2; subst h3; subst h4
                      exact ⟨.cell2 (xor bβ bα) (xor cβ cα), trivial, rfl, rfl⟩
                    | cell3 _ _ _ => exact False.elim (by cases hαd)
                    | cellHigher n _ _ _ => cases n <;> exact False.elim (by cases hαd)
                  | cell3 _ _ _ => exact False.elim (by cases hβd)
                  | cellHigher n _ _ _ => cases n <;> exact False.elim (by cases hβd)
                | cell2 _ _ => exact False.elim (by cases (hg1d.trans hf1c.symm))
                | cell3 _ _ _ => exact False.elim (by cases (hg1d.trans hf1c.symm))
                | cellHigher n _ _ _ => cases n <;> exact False.elim (by cases (hg1d.trans hf1c.symm))
              | cell2 bg1 cg1 =>
                cases f1v with
                | obj0 => exact False.elim hf1v
                | cell1 _ => exact False.elim (by cases (hg1d.trans hf1c.symm))
                | cell2 bf1 cf1 =>
                  cases βv with
                  | obj0 => exact False.elim hβv
                  | cell1 _ => exact False.elim (by cases hβd)
                  | cell2 _ _ => exact False.elim (by cases hβd)
                  | cell3 bβ cβ1 cβ2 =>
                    cases αv with
                    | obj0 => exact False.elim hαv
                    | cell1 _ => exact False.elim (by cases hαd)
                    | cell2 _ _ => exact False.elim (by cases hαd)
                    | cell3 bα cα1 cα2 =>
                      have hb1 : bβ = bg1 := by injection hβd
                      have hc1 : cβ1 = cg1 := by injection hβd
                      have hb2 : bα = bf1 := by injection hαd
                      have hc2 : cα1 = cf1 := by injection hαd
                      have hg2e : g2v = .cell2 bβ cβ2 := hβc.symm
                      have hf2e : f2v = .cell2 bα cα2 := hαc.symm
                      have hbb : bg1 = bf1 := by injection (hg1d.trans hf1c.symm)
                      subst hb1; subst hc1; subst hb2; subst hc2; subst hg2e; subst hf2e; subst hbb
                      exact ⟨.cell3 bβ (xor cβ1 cα1) (xor cβ2 cα2), trivial, rfl, rfl⟩
                    | cellHigher n _ _ _ => cases n <;> exact False.elim (by cases hαd)
                  | cellHigher n _ _ _ => cases n <;> exact False.elim (by cases hβd)
                | cell3 _ _ _ => exact False.elim (by cases (hg1d.trans hf1c.symm))
                | cellHigher n _ _ _ => cases n <;> exact False.elim (by cases (hg1d.trans hf1c.symm))
              | cell3 bg1 cg1a cg1b =>
                cases f1v with
                | obj0 => exact False.elim hf1v
                | cell1 _ => exact False.elim (by cases (hg1d.trans hf1c.symm))
                | cell2 _ _ => exact False.elim (by cases (hg1d.trans hf1c.symm))
                | cell3 bf1 cf1a cf1b =>
                  cases βv with
                  | obj0 => exact False.elim hβv
                  | cell1 _ => exact False.elim (by cases hβd)
                  | cell2 _ _ => exact False.elim (by cases hβd)
                  | cell3 _ _ _ => exact False.elim (by cases hβd)
                  | cellHigher nβ bβ cβ1 cβ2 =>
                    cases nβ with
                    | zero =>
                      cases αv with
                      | obj0 => exact False.elim hαv
                      | cell1 _ => exact False.elim (by cases hαd)
                      | cell2 _ _ => exact False.elim (by cases hαd)
                      | cell3 _ _ _ => exact False.elim (by cases hαd)
                      | cellHigher nα bα cα1 cα2 =>
                        cases nα with
                        | zero =>
                          have hg2e : g2v = .cell3 bβ cβ1 cβ2 := hβc.symm
                          have hf2e : f2v = .cell3 bα cα1 cα2 := hαc.symm
                          have h1 : IncohZ2Cell.cell3 bβ cβ1 cβ2 = .cell3 bg1 cg1a cg1b := hβd
                          have h2 : IncohZ2Cell.cell3 bα cα1 cα2 = .cell3 bf1 cf1a cf1b := hαd
                          subst hg2e; subst hf2e
                          have hb1 : bβ = bg1 := by injection h1
                          have hc1a : cβ1 = cg1a := by injection h1
                          have hc1b : cβ2 = cg1b := by injection h1
                          have hb2 : bα = bf1 := by injection h2
                          have hc2a : cα1 = cf1a := by injection h2
                          have hc2b : cα2 = cf1b := by injection h2
                          subst hb1; subst hc1a; subst hc1b; subst hb2; subst hc2a; subst hc2b
                          exact ⟨.cellHigher 0 bβ cα1 cβ2, trivial, rfl, rfl⟩
                        | succ _ => exact False.elim (by cases hαd)
                    | succ _ => exact False.elim (by cases hβd)
                | cellHigher n _ _ _ => cases n <;> exact False.elim (by cases (hg1d.trans hf1c.symm))
              | cellHigher n1 bg1 cg1a cg1b =>
                cases f1v with
                | obj0 => exact False.elim hf1v
                | cell1 _ => cases n1 <;> exact False.elim (by cases (hg1d.trans hf1c.symm))
                | cell2 _ _ => cases n1 <;> exact False.elim (by cases (hg1d.trans hf1c.symm))
                | cell3 _ _ _ => cases n1 <;> exact False.elim (by cases (hg1d.trans hf1c.symm))
                | cellHigher n2 bf1 cf1a cf1b =>
                  cases βv with
                  | obj0 => exact False.elim hβv
                  | cell1 _ => exact False.elim (by cases hβd)
                  | cell2 _ _ => exact False.elim (by cases hβd)
                  | cell3 _ _ _ => exact False.elim (by cases hβd)
                  | cellHigher nβ bβ cβ1 cβ2 =>
                    cases nβ with
                    | zero => exact False.elim (by cases hβd)
                    | succ mβ =>
                      cases αv with
                      | obj0 => exact False.elim hαv
                      | cell1 _ => exact False.elim (by cases hαd)
                      | cell2 _ _ => exact False.elim (by cases hαd)
                      | cell3 _ _ _ => exact False.elim (by cases hαd)
                      | cellHigher nα bα cα1 cα2 =>
                        cases nα with
                        | zero => exact False.elim (by cases hαd)
                        | succ mα =>
                          have hg2e : g2v = .cellHigher mβ bβ cβ1 cβ2 := hβc.symm
                          have hf2e : f2v = .cellHigher mα bα cα1 cα2 := hαc.symm
                          have h1 : IncohZ2Cell.cellHigher mβ bβ cβ1 cβ2 = .cellHigher n1 bg1 cg1a cg1b := hβd
                          have h2 : IncohZ2Cell.cellHigher mα bα cα1 cα2 = .cellHigher n2 bf1 cf1a cf1b := hαd
                          subst hg2e; subst hf2e
                          have hm1 : mβ = n1 := by injection h1
                          have hb1 : bβ = bg1 := by injection h1
                          have hc1a : cβ1 = cg1a := by injection h1
                          have hc1b : cβ2 = cg1b := by injection h1
                          have hm2 : mα = n2 := by injection h2
                          have hb2 : bα = bf1 := by injection h2
                          have hc2a : cα1 = cf1a := by injection h2
                          have hc2b : cα2 = cf1b := by injection h2
                          subst hm1; subst hb1; subst hc1a; subst hc1b; subst hm2; subst hb2; subst hc2a; subst hc2b
                          cases mβ with
                          | zero =>
                            cases mα with
                            | zero => exact ⟨.cellHigher 1 bβ cβ1 cβ2, trivial, rfl, rfl⟩
                            | succ _ => exact False.elim (by cases (hg1d.trans hf1c.symm))
                          | succ kβ =>
                            cases mα with
                            | zero => exact False.elim (by cases (hg1d.trans hf1c.symm))
                            | succ kα => exact ⟨.cellHigher (kβ + 2) bβ cβ1 cβ2, trivial, rfl, rfl⟩

private def incohZ2Assoc {A B D E : IncohZ2Cell}
    (h : Hom incohZ2Glob D E) (g : Hom incohZ2Glob B D) (f : Hom incohZ2Glob A B) :
    Hom incohZ2Glob (incohZ2Cat.comp (incohZ2Cat.comp h g) f).val
      (incohZ2Cat.comp h (incohZ2Cat.comp g f)).val := by
  cases h with
  | mk hv hhv hhd hhc =>
    cases g with
    | mk gv hgv hgd hgc =>
      cases f with
      | mk fv hfv hfd hfc =>
        cases hv with
        | obj0 => exact False.elim hhv
        | cell1 bh =>
          cases gv with
          | obj0 => exact False.elim hgv
          | cell1 bg =>
            cases fv with
            | obj0 => exact False.elim hfv
            | cell1 bf =>
              refine ⟨.cell2 (xor (xor bh bg) bf) (nonCocycleAssoc bh bg bf), trivial, rfl, ?_⟩
              dsimp only [incohZ2Glob, incohZ2Cat]
              cases bh <;> cases bg <;> cases bf <;> rfl
            | cell2 _ _ => exact False.elim (by cases (hgd.trans hfc.symm))
            | cell3 _ _ _ => exact False.elim (by cases (hgd.trans hfc.symm))
            | cellHigher n _ _ _ => cases n <;> exact False.elim (by cases (hgd.trans hfc.symm))
          | cell2 _ _ => exact False.elim (by cases (hhd.trans hgc.symm))
          | cell3 _ _ _ => exact False.elim (by cases (hhd.trans hgc.symm))
          | cellHigher n _ _ _ => cases n <;> exact False.elim (by cases (hhd.trans hgc.symm))
        | cell2 _ _ =>
          exact homCast rfl (incohZ2Cat_comp_assoc ⟨_, hhv, hhd, hhc⟩ ⟨_, hgv, hgd, hgc⟩ ⟨_, hfv, hfd, hfc⟩)
            (incohZ2Cat.id _)
        | cell3 _ _ _ =>
          exact homCast rfl (incohZ2Cat_comp_assoc ⟨_, hhv, hhd, hhc⟩ ⟨_, hgv, hgd, hgc⟩ ⟨_, hfv, hfd, hfc⟩)
            (incohZ2Cat.id _)
        | cellHigher _ _ _ _ =>
          exact homCast rfl (incohZ2Cat_comp_assoc ⟨_, hhv, hhd, hhc⟩ ⟨_, hgv, hgd, hgc⟩ ⟨_, hfv, hfd, hfc⟩)
            (incohZ2Cat.id _)

private theorem incohZ2_hom_not_cell1 {A B : IncohZ2Cell}
    (hA : incohZ2Glob.IsArrow A) (u : Hom incohZ2Glob A B) (b : Bool) :
    u.val ≠ .cell1 b := by
  intro heq
  cases u with
  | mk uv huv hud huc =>
    dsimp only at heq
    subst heq
    dsimp only [incohZ2Glob] at hud
    rw [← hud] at hA
    exact hA

private def incohZ2LeftUnit {A B : IncohZ2Cell} (f : Hom incohZ2Glob A B) :
    Hom incohZ2Glob (incohZ2Cat.comp (incohZ2Cat.id B) f).val f.val :=
  homCast rfl (incohZ2Cat_comp_id_left f) (incohZ2Cat.id (incohZ2Cat.comp (incohZ2Cat.id B) f).val)

private def incohZ2RightUnit {A B : IncohZ2Cell} (f : Hom incohZ2Glob A B) :
    Hom incohZ2Glob (incohZ2Cat.comp f (incohZ2Cat.id A)).val f.val :=
  homCast rfl (incohZ2Cat_comp_id_right f) (incohZ2Cat.id (incohZ2Cat.comp f (incohZ2Cat.id A)).val)

private def incohZ2WeakOmega : SingleSortedWeakOmega :=
  SingleSortedWeakOmega.mk
    (toSingleSortedCat := incohZ2Cat)
    (hcomp := @incohZ2Hcomp)
    (assoc := @incohZ2Assoc)
    (leftUnit := @incohZ2LeftUnit)
    (rightUnit := @incohZ2RightUnit)
    (assoc_equiv := fun h g f => by
      rw [incohZ2Cat_comp_assoc h g f]
      exact ⟨treeEquivRefl incohZ2Cat incohZ2Cat_id_idem _⟩)
    (leftUnit_equiv := fun f => by
      rw [incohZ2Cat_comp_id_left f]
      exact ⟨treeEquivRefl incohZ2Cat incohZ2Cat_id_idem _⟩)
    (rightUnit_equiv := fun f => by
      rw [incohZ2Cat_comp_id_right f]
      exact ⟨treeEquivRefl incohZ2Cat incohZ2Cat_id_idem _⟩)
    (pentagon_equiv := fun k h g f =>
      incohZ2Cat_parallel_equiv _ _ (incohZ2_hom_not_cell1 (incohZ2Cat.comp (incohZ2Cat.comp (incohZ2Cat.comp k h) g) f).isArr _))
    (triangle_equiv := fun g f =>
      incohZ2Cat_parallel_equiv _ _ (incohZ2_hom_not_cell1 (incohZ2Cat.comp (incohZ2Cat.comp g (incohZ2Cat.id _)) f).isArr _))

private theorem incohZ2_pentagon_ne :
    let k : Hom incohZ2WeakOmega.toSingleSortedGlobular .obj0 .obj0 := ⟨.cell1 true, trivial, rfl, rfl⟩
    let h : Hom incohZ2WeakOmega.toSingleSortedGlobular .obj0 .obj0 := ⟨.cell1 true, trivial, rfl, rfl⟩
    let g : Hom incohZ2WeakOmega.toSingleSortedGlobular .obj0 .obj0 := ⟨.cell1 true, trivial, rfl, rfl⟩
    let f : Hom incohZ2WeakOmega.toSingleSortedGlobular .obj0 .obj0 := ⟨.cell1 false, trivial, rfl, rfl⟩
    (incohZ2WeakOmega.comp (incohZ2WeakOmega.assoc k h (incohZ2WeakOmega.comp g f))
        (incohZ2WeakOmega.assoc (incohZ2WeakOmega.comp k h) g f)).val ≠
      (incohZ2WeakOmega.comp (incohZ2WeakOmega.hcomp (incohZ2WeakOmega.id k.val) (incohZ2WeakOmega.assoc h g f))
        (incohZ2WeakOmega.comp (incohZ2WeakOmega.assoc k (incohZ2WeakOmega.comp h g) f)
          (incohZ2WeakOmega.hcomp (incohZ2WeakOmega.assoc k h g) (incohZ2WeakOmega.id f.val)))).val := by
  dsimp only
  intro heq
  cases heq

private theorem stasheffK5_obstruction :
    stasheffK5Lhs true true true true false ≠ stasheffK5Rhs true true true true false := by
  decide

/-! ## Main Theorem Assembly -/

private theorem main_proof : type_of% @OMA.S_mo_153204.main := by
  refine ⟨⟨part1_isNCell_cumulative, part1_treeEquiv_unfold,
      fun C A B ⟨T⟩ => ⟨treeEquivSymm T⟩,
      fun C hidem A => ⟨treeEquivRefl C hidem A⟩⟩,
    ?_, ?_, ?_⟩
  · intro G
    exact ⟨⟨ofGradedWeakOmega G, rfl⟩, part2_isNCell_ofGraded G⟩
  · refine ⟨⟨cyclicWeakOmega, (), trivial, rfl, rfl, cyclicWeakOmega_all_ncells⟩,
      ⟨mixedDimGlob, true, false, ⟨⟨true, rfl, rfl, rfl⟩⟩, rfl, fun h => by cases h⟩⟩
  · refine ⟨⟨deloopZ2_tree_false, deloopZ2_tree_true, deloopZ2_trees_ne⟩,
      trunc2Z2_pentagon_not_equiv,
      ⟨incohZ2WeakOmega, .obj0, .obj0, .obj0, .obj0, .obj0,
        ⟨.cell1 true, trivial, rfl, rfl⟩,
        ⟨.cell1 true, trivial, rfl, rfl⟩,
        ⟨.cell1 true, trivial, rfl, rfl⟩,
        ⟨.cell1 false, trivial, rfl, rfl⟩,
        incohZ2_pentagon_ne, stasheffK5_obstruction⟩⟩

end OMA.P_mo_153204

theorem OMA.solution : type_of% @OMA.S_mo_153204.main :=
  OMA.P_mo_153204.main_proof
