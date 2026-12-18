import OMAStatements.S_mo_450693

namespace OMA.S_mo_450693

/-! ### Part 1: Dwyer–Spalinski Left Deformation Theorem and Uniqueness -/

private theorem natTrans_ext.{u₁, u₂} {C : Cat.{u₁}} {D : Cat.{u₂}} {F G : Functor C D}
    {α β : NatTrans F G} (h : ∀ X : C.Obj, α.app X = β.app X) : α = β := by
  cases α with
  | mk a1 _ =>
    cases β with
    | mk a2 _ =>
      have ha : a1 = a2 := funext h
      cases ha
      rfl

private theorem ssetMap_ext {X Y : SSet} {f g : SSetMap X Y}
    (h : ∀ (n : Nat) (x : X.obj n), f.app n x = g.app n x) : f = g := by
  cases f with
  | mk a1 _ =>
    cases g with
    | mk a2 _ =>
      have ha : a1 = a2 := funext (fun n => funext (h n))
      cases ha
      rfl

private theorem simplexHom_ext {m n : Nat} {f g : SimplexHom m n}
    (h : ∀ i : Fin (m + 1), f.toFun i = g.toFun i) : f = g := by
  cases f with
  | mk f1 _ =>
    cases g with
    | mk g1 _ =>
      have hf : f1 = g1 := funext h
      cases hf
      rfl

private theorem nerveSimplex_ext {C : Cat.{0}} {n : Nat} {σ τ : NerveSimplex C n}
    (hobj : σ.obj = τ.obj)
    (harr : ∀ {i j : Fin (n + 1)} (hij : i.val ≤ j.val),
      HEq (σ.arr hij) (τ.arr hij)) : σ = τ := by
  cases σ with
  | mk o1 a1 _ _ =>
    cases τ with
    | mk o2 a2 _ _ =>
      dsimp only at hobj harr
      cases hobj
      have ha : @a1 = @a2 := by
        funext i j hij
        exact eq_of_heq (harr hij)
      cases ha
      rfl

private theorem iso_cancel_left {H : Cat.{1}} {X Y Z : H.Obj}
    {f : H.Hom Y Z} (hf : IsIso H f) {u v : H.Hom X Y}
    (h : H.comp f u = H.comp f v) : u = v := by
  rcases hf with ⟨g, hgf, _⟩
  calc u = H.comp (H.id Y) u := (H.id_comp u).symm
    _ = H.comp (H.comp g f) u := by rw [hgf]
    _ = H.comp g (H.comp f u) := H.assoc g f u
    _ = H.comp g (H.comp f v) := by rw [h]
    _ = H.comp (H.comp g f) v := (H.assoc g f v).symm
    _ = H.comp (H.id Y) v := by rw [hgf]
    _ = v := H.id_comp v

private theorem iso_cancel_right {H : Cat.{1}} {X Y Z : H.Obj}
    {f : H.Hom X Y} (hf : IsIso H f) {u v : H.Hom Y Z}
    (h : H.comp u f = H.comp v f) : u = v := by
  rcases hf with ⟨g, _, hfg⟩
  calc u = H.comp u (H.id Y) := (H.comp_id u).symm
    _ = H.comp u (H.comp f g) := by rw [hfg]
    _ = H.comp (H.comp u f) g := (H.assoc u f g).symm
    _ = H.comp (H.comp v f) g := by rw [h]
    _ = H.comp v (H.comp f g) := H.assoc v f g
    _ = H.comp v (H.id Y) := by rw [hfg]
    _ = v := H.comp_id v

private noncomputable def isoInv {H : Cat.{1}} {X Y : H.Obj}
    {f : H.Hom X Y} (hf : IsIso H f) : H.Hom Y X :=
  Classical.choose hf

private theorem isoInv_left {H : Cat.{1}} {X Y : H.Obj}
    {f : H.Hom X Y} (hf : IsIso H f) : H.comp (isoInv hf) f = H.id X :=
  (Classical.choose_spec hf).1

private theorem isoInv_right {H : Cat.{1}} {X Y : H.Obj}
    {f : H.Hom X Y} (hf : IsIso H f) : H.comp f (isoInv hf) = H.id Y :=
  (Classical.choose_spec hf).2

private theorem iso_comp {H : Cat.{1}} {X Y Z : H.Obj}
    {g : H.Hom Y Z} {f : H.Hom X Y} (hg : IsIso H g) (hf : IsIso H f) :
    IsIso H (H.comp g f) := by
  rcases hg with ⟨g', hg'l, hg'r⟩
  rcases hf with ⟨f', hf'l, hf'r⟩
  refine ⟨H.comp f' g', ?_, ?_⟩
  · calc H.comp (H.comp f' g') (H.comp g f)
        = H.comp f' (H.comp g' (H.comp g f)) := H.assoc f' g' (H.comp g f)
      _ = H.comp f' (H.comp (H.comp g' g) f) := by rw [H.assoc g' g f]
      _ = H.comp f' (H.comp (H.id Y) f) := by rw [hg'l]
      _ = H.comp f' f := by rw [H.id_comp f]
      _ = H.id X := hf'l
  · calc H.comp (H.comp g f) (H.comp f' g')
        = H.comp g (H.comp f (H.comp f' g')) := H.assoc g f (H.comp f' g')
      _ = H.comp g (H.comp (H.comp f f') g') := by rw [H.assoc f f' g']
      _ = H.comp g (H.comp (H.id Y) g') := by rw [hf'r]
      _ = H.comp g g' := by rw [H.id_comp g']
      _ = H.id Z := hg'r

private theorem left_deformation_iso_is_derived
    (C : HomotopicalCat.{1}) (D : HomotopicalCat.{1})
    (F : Functor C.cat D.cat) (H : Cat.{1}) (γD : Functor D.cat H)
    (Q : Functor C.cat C.cat) (q : NatTrans Q (idFunctor C.cat))
    (q_W : ∀ X : C.cat.Obj, C.W (q.app X))
    (hL_inv : InvertsW C (fcomp γD (fcomp F Q)))
    (h_qQ_iso : ∀ X : C.cat.Obj, IsIso H (γD.map (F.map (q.app (Q.obj X))))) :
    IsTotalLeftDerived C D F γD (fcomp γD (fcomp F Q))
      (whiskerLeft γD (whiskerLeft F q)) := by
  refine ⟨hL_inv, fun G hG α => ?_⟩
  have hQ_eq : ∀ X : C.cat.Obj,
      γD.map (F.map (Q.map (q.app X))) = γD.map (F.map (q.app (Q.obj X))) := by
    intro X
    have hq_nat : C.cat.comp (q.app X) (Q.map (q.app X)) =
        C.cat.comp (q.app X) (q.app (Q.obj X)) :=
      (q.naturality (q.app X)).symm
    have hL_nat : H.comp ((fcomp γD (fcomp F Q)).map (q.app X))
          ((fcomp γD (fcomp F Q)).map (Q.map (q.app X))) =
        H.comp ((fcomp γD (fcomp F Q)).map (q.app X))
          ((fcomp γD (fcomp F Q)).map (q.app (Q.obj X))) :=
      ((fcomp γD (fcomp F Q)).map_comp _ _).symm.trans
        ((congrArg (fcomp γD (fcomp F Q)).map hq_nat).trans
          ((fcomp γD (fcomp F Q)).map_comp _ _))
    have hL_eq : (fcomp γD (fcomp F Q)).map (Q.map (q.app X)) =
        (fcomp γD (fcomp F Q)).map (q.app (Q.obj X)) :=
      iso_cancel_left (hL_inv (q.app X) (q_W X)) hL_nat
    have hε1 : H.comp (γD.map (F.map (Q.map (q.app X)))) (γD.map (F.map (q.app (Q.obj (Q.obj X))))) =
        H.comp (γD.map (F.map (q.app (Q.obj X)))) ((fcomp γD (fcomp F Q)).map (Q.map (q.app X))) :=
      (whiskerLeft γD (whiskerLeft F q)).naturality (Q.map (q.app X))
    have hε2 : H.comp (γD.map (F.map (q.app (Q.obj X)))) (γD.map (F.map (q.app (Q.obj (Q.obj X))))) =
        H.comp (γD.map (F.map (q.app (Q.obj X)))) ((fcomp γD (fcomp F Q)).map (q.app (Q.obj X))) :=
      (whiskerLeft γD (whiskerLeft F q)).naturality (q.app (Q.obj X))
    have hε_eq : H.comp (γD.map (F.map (Q.map (q.app X)))) (γD.map (F.map (q.app (Q.obj (Q.obj X))))) =
        H.comp (γD.map (F.map (q.app (Q.obj X)))) (γD.map (F.map (q.app (Q.obj (Q.obj X))))) :=
      hε1.trans ((congrArg (H.comp (γD.map (F.map (q.app (Q.obj X))))) hL_eq).trans hε2.symm)
    exact iso_cancel_right (h_qQ_iso (Q.obj X)) hε_eq
  let θ : NatTrans G (fcomp γD (fcomp F Q)) :=
    { app := fun X => H.comp (α.app (Q.obj X)) (isoInv (hG (q.app X) (q_W X)))
      naturality := fun {X Y} f => by
        apply iso_cancel_right (hG (q.app X) (q_W X))
        have hGq_nat : H.comp (G.map (q.app Y)) (G.map (Q.map f)) =
            H.comp (G.map f) (G.map (q.app X)) :=
          (G.map_comp _ _).symm.trans ((congrArg G.map (q.naturality f).symm).trans (G.map_comp _ _))
        have hGq_inv : H.comp (isoInv (hG (q.app Y) (q_W Y))) (H.comp (G.map f) (G.map (q.app X))) =
            G.map (Q.map f) :=
          (congrArg (H.comp _) hGq_nat.symm).trans
            ((H.assoc _ _ _).symm.trans
              ((congrArg (fun k => H.comp k (G.map (Q.map f))) (isoInv_left (hG (q.app Y) (q_W Y)))).trans
                (H.id_comp _)))
        have hnat_α : H.comp ((fcomp γD (fcomp F Q)).map f) (α.app (Q.obj X)) =
            H.comp (α.app (Q.obj Y)) (G.map (Q.map f)) := α.naturality (Q.map f)
        have h1 : H.comp (H.comp ((fcomp γD (fcomp F Q)).map f)
              (H.comp (α.app (Q.obj X)) (isoInv (hG (q.app X) (q_W X))))) (G.map (q.app X)) =
            H.comp ((fcomp γD (fcomp F Q)).map f) (α.app (Q.obj X)) :=
          (H.assoc _ _ _).trans
            ((congrArg (H.comp _) (H.assoc _ _ _)).trans
              ((congrArg (H.comp _)
                ((congrArg (H.comp _) (isoInv_left (hG (q.app X) (q_W X)))).trans (H.comp_id _)))))
        have h2 : H.comp (α.app (Q.obj Y))
              (H.comp (isoInv (hG (q.app Y) (q_W Y))) (H.comp (G.map f) (G.map (q.app X)))) =
            H.comp (H.comp (H.comp (α.app (Q.obj Y)) (isoInv (hG (q.app Y) (q_W Y)))) (G.map f))
              (G.map (q.app X)) :=
          (H.assoc _ _ _).symm.trans (H.assoc _ _ _).symm
        exact h1.trans (hnat_α.trans ((congrArg (H.comp _) hGq_inv.symm).trans h2)) }
  refine ⟨θ, ?_, ?_⟩
  · apply natTrans_ext
    intro X
    change H.comp (γD.map (F.map (q.app X)))
        (H.comp (α.app (Q.obj X)) (isoInv (hG (q.app X) (q_W X)))) = α.app X
    have hnat_α : H.comp (γD.map (F.map (q.app X))) (α.app (Q.obj X)) =
        H.comp (α.app X) (G.map (q.app X)) := α.naturality (q.app X)
    exact (H.assoc _ _ _).symm.trans
      ((congrArg (fun k => H.comp k (isoInv (hG (q.app X) (q_W X)))) hnat_α).trans
        ((H.assoc _ _ _).trans
          ((congrArg (H.comp (α.app X)) (isoInv_right (hG (q.app X) (q_W X)))).trans
            (H.comp_id _))))
  · intro θ' hθ'
    apply natTrans_ext
    intro X
    apply iso_cancel_right (hG (q.app X) (q_W X))
    have hαQ : H.comp (γD.map (F.map (q.app (Q.obj X)))) (θ'.app (Q.obj X)) = α.app (Q.obj X) :=
      congrArg (fun (k : NatTrans G (fcomp γD F)) => k.app (Q.obj X)) hθ'
    have hnat_θ' : H.comp (θ'.app X) (G.map (q.app X)) =
        H.comp (γD.map (F.map (Q.map (q.app X)))) (θ'.app (Q.obj X)) :=
      (θ'.naturality (q.app X)).symm
    exact hnat_θ'.trans
      ((congrArg (fun k => H.comp k (θ'.app (Q.obj X))) (hQ_eq X)).trans
        (hαQ.trans
          ((H.comp_id _).symm.trans
            ((congrArg (H.comp (α.app (Q.obj X))) (isoInv_left (hG (q.app X) (q_W X))).symm).trans
              (H.assoc _ _ _).symm))))

private theorem part1_dwyer_spalinski
    (C : HomotopicalCat.{1}) (D : HomotopicalCat.{1})
    (F : Functor C.cat D.cat) (H : Cat.{1}) (γD : Functor D.cat H)
    (hγ : InvertsW D γD) :
    (∀ (defm : LeftDeformation C D F),
      IsTotalLeftDerived C D F γD (fcomp γD (fcomp F defm.Q))
        (whiskerLeft γD (whiskerLeft F defm.q))) ∧
    (∀ (L₁ L₂ : Functor C.cat H) (ε₁ : NatTrans L₁ (fcomp γD F))
       (ε₂ : NatTrans L₂ (fcomp γD F)),
       IsTotalLeftDerived C D F γD L₁ ε₁ →
       IsTotalLeftDerived C D F γD L₂ ε₂ →
       Nonempty (NatIso L₁ L₂)) := by
  refine ⟨fun defm => ?_, fun L₁ L₂ ε₁ ε₂ h1 h2 => ?_⟩
  · exact left_deformation_iso_is_derived C D F H γD defm.Q defm.q defm.q_W
      (fun f hf => hγ (F.map (defm.Q.map f)) (defm.F_Q_W f hf))
      (fun X => hγ (F.map (defm.q.app (defm.Q.obj X))) (defm.F_qQ_W X))
  · rcases h2.2 L₁ h1.1 ε₁ with ⟨u, hu, _⟩
    rcases h1.2 L₂ h2.1 ε₂ with ⟨v, hv, _⟩
    let id1 : NatTrans L₁ L₁ :=
      { app := fun X => H.id (L₁.obj X)
        naturality := fun f => by rw [H.comp_id, H.id_comp] }
    let id2 : NatTrans L₂ L₂ :=
      { app := fun X => H.id (L₂.obj X)
        naturality := fun f => by rw [H.comp_id, H.id_comp] }
    have hvu : vcomp v u = id1 := by
      rcases h1.2 L₁ h1.1 ε₁ with ⟨_, _, hw_uniq⟩
      have h1' : vcomp ε₁ (vcomp v u) = ε₁ := by
        apply natTrans_ext
        intro X
        have hvX : H.comp (ε₁.app X) (v.app X) = ε₂.app X :=
          congrArg (fun (k : NatTrans L₂ (fcomp γD F)) => k.app X) hv
        have huX : H.comp (ε₂.app X) (u.app X) = ε₁.app X :=
          congrArg (fun (k : NatTrans L₁ (fcomp γD F)) => k.app X) hu
        change H.comp (ε₁.app X) (H.comp (v.app X) (u.app X)) = ε₁.app X
        exact (H.assoc _ _ _).symm.trans ((congrArg (fun k => H.comp k (u.app X)) hvX).trans huX)
      have h2' : vcomp ε₁ id1 = ε₁ := by
        apply natTrans_ext
        intro X
        exact H.comp_id (ε₁.app X)
      exact (hw_uniq (vcomp v u) h1').trans (hw_uniq id1 h2').symm
    have huv : vcomp u v = id2 := by
      rcases h2.2 L₂ h2.1 ε₂ with ⟨_, _, hw_uniq⟩
      have h1' : vcomp ε₂ (vcomp u v) = ε₂ := by
        apply natTrans_ext
        intro X
        have huX : H.comp (ε₂.app X) (u.app X) = ε₁.app X :=
          congrArg (fun (k : NatTrans L₁ (fcomp γD F)) => k.app X) hu
        have hvX : H.comp (ε₁.app X) (v.app X) = ε₂.app X :=
          congrArg (fun (k : NatTrans L₂ (fcomp γD F)) => k.app X) hv
        change H.comp (ε₂.app X) (H.comp (u.app X) (v.app X)) = ε₂.app X
        exact (H.assoc _ _ _).symm.trans ((congrArg (fun k => H.comp k (v.app X)) huX).trans hvX)
      have h2' : vcomp ε₂ id2 = ε₂ := by
        apply natTrans_ext
        intro X
        exact H.comp_id (ε₂.app X)
      exact (hw_uniq (vcomp u v) h1').trans (hw_uniq id2 h2').symm
    exact ⟨{ hom := u
             inv := v
             inv_hom := fun X => congrArg (fun (k : NatTrans L₁ L₁) => k.app X) hvu
             hom_inv := fun X => congrArg (fun (k : NatTrans L₂ L₂) => k.app X) huv }⟩

/-! ### Part 2: Bar Replacement Factorization of Hirschhorn's Coequalizer in `SSet` -/

private def barNerveToUnder {C : Cat.{0}} {n : Nat}
    (nv : NerveSimplex (opCat C) n) :
    NerveSimplex (opCat (UnderCat C (nv.obj ⟨n, Nat.lt_succ_self n⟩))) n where
  obj := fun i => ⟨nv.obj i, nv.arr (i := i) (j := ⟨n, Nat.lt_succ_self n⟩) (Nat.le_of_lt_succ i.isLt)⟩
  arr := fun {_ j} hij =>
    ⟨nv.arr hij, nv.arr_comp hij (Nat.le_of_lt_succ j.isLt)⟩
  arr_id := fun i => Subtype.ext (nv.arr_id i)
  arr_comp := fun hij hjk => Subtype.ext (nv.arr_comp hij hjk)

private def underToOpNerve {C : Cat.{0}} {α : C.Obj} {n : Nat}
    (τ : NerveSimplex (opCat (UnderCat C α)) n) : NerveSimplex (opCat C) n where
  obj := fun i => (τ.obj i).1
  arr := fun hij => (τ.arr hij).1
  arr_id := fun i => congrArg (fun (k : (opCat (UnderCat C α)).Hom _ _) => k.1) (τ.arr_id i)
  arr_comp := fun hij hjk =>
    congrArg (fun (k : (opCat (UnderCat C α)).Hom _ _) => k.1) (τ.arr_comp hij hjk)

private def barColimToHirschhorn {C : Cat.{0}} (X : Functor C SSetCat) :
    SSetMap (ssetColim (barReplacement X)) (hirschhornHocolim X) where
  app := fun n =>
    Quot.lift (fun s =>
      Quot.mk (HirschhornRel X n)
        ⟨s.2.nerve.obj ⟨n, Nat.lt_succ_self n⟩, s.2.val, barNerveToUnder s.2.nerve⟩) (by
      intro a b ⟨σ, hσ⟩
      cases a with | mk α s1 =>
      cases b with | mk β s2 =>
      dsimp only [barReplacement, barObjMap] at σ hσ
      cases hσ
      rfl)
  naturality := fun {m n} θ q => Quot.inductionOn q (fun s => by
    cases s with | mk β bs =>
    cases bs with | mk nv tgt v =>
    apply Quot.sound
    let im : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    let jn : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    let σ : C.Hom (nv.obj jn) (nv.obj (θ.toFun im)) :=
      nv.arr (i := θ.toFun im) (j := jn) (Nat.le_of_lt_succ (θ.toFun im).isLt)
    refine ⟨σ, ?_, ?_⟩
    · exact ((X.map σ).naturality θ v).symm
    · have hobj : (nerveSimplexMap θ (barNerveToUnder nv)).obj =
          (underOpPrecompSimplex σ (barNerveToUnder (nerveSimplexMap θ nv))).obj := by
        funext i
        have hcomp := nv.arr_comp (i := θ.toFun i) (j := θ.toFun im) (k := jn)
          (θ.mono (i := i) (j := im) (Nat.le_of_lt_succ i.isLt))
          (Nat.le_of_lt_succ (θ.toFun im).isLt)
        exact Sigma.ext rfl (heq_of_eq hcomp.symm)
      apply nerveSimplex_ext hobj
      intro i j hij
      have hval : ((nerveSimplexMap θ (barNerveToUnder nv)).arr hij).1 =
          ((underOpPrecompSimplex σ (barNerveToUnder (nerveSimplexMap θ nv))).arr hij).1 := rfl
      have hcast : ∀ {A B A' B' : (UnderCat C (nv.obj jn)).Obj}
          (hA : A = A') (hB : B = B')
          (f1 : (UnderCat C (nv.obj jn)).Hom B A) (f2 : (UnderCat C (nv.obj jn)).Hom B' A'),
          HEq f1.1 f2.1 → HEq f1 f2 := by
        intro A B A' B' hA hB f1 f2 hf
        cases hA; cases hB
        exact heq_of_eq (Subtype.ext (eq_of_heq hf))
      exact hcast (congrFun hobj i) (congrFun hobj j) _ _ (heq_of_eq hval))

private def hirschhornToBarColim {C : Cat.{0}} (X : Functor C SSetCat) :
    SSetMap (hirschhornHocolim X) (ssetColim (barReplacement X)) where
  app := fun n =>
    Quot.lift (fun s =>
      Quot.mk (ColimGen (barReplacement X) n)
        ⟨(s.2.2.obj ⟨0, Nat.zero_lt_succ n⟩).1,
          { nerve := underToOpNerve s.2.2
            target := C.id (s.2.2.obj ⟨0, Nat.zero_lt_succ n⟩).1
            val := (X.map (s.2.2.obj ⟨n, Nat.lt_succ_self n⟩).2).app n s.2.1 }⟩) (by
      intro a b ⟨σ, hx, hτ⟩
      cases a with | mk α pa =>
      cases pa with | mk xa τa =>
      cases b with | mk β pb =>
      cases pb with | mk xb τb =>
      dsimp only at σ hx hτ
      cases hτ
      cases hx
      have hval : (X.map (τa.obj ⟨n, Nat.lt_succ_self n⟩).2).app n ((X.map σ).app n xb) =
          (X.map (C.comp (τa.obj ⟨n, Nat.lt_succ_self n⟩).2 σ)).app n xb :=
        (congrArg (fun (k : SSetMap (X.obj β) (X.obj (τa.obj ⟨n, Nat.lt_succ_self n⟩).1)) =>
          k.app n xb) (X.map_comp (τa.obj ⟨n, Nat.lt_succ_self n⟩).2 σ)).symm
      exact congrArg (fun w => Quot.mk (ColimGen (barReplacement X) n)
        ⟨(τa.obj ⟨0, Nat.zero_lt_succ n⟩).1, ⟨underToOpNerve τa, C.id _, w⟩⟩) hval)
  naturality := fun {m n} θ q => Quot.inductionOn q (fun s => by
    cases s with | mk α p =>
    cases p with | mk x τ =>
    apply Quot.sound
    let i0 : Fin (m + 1) := ⟨0, Nat.zero_lt_succ m⟩
    let im : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    let j0 : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
    let jn : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    refine ⟨(τ.arr (i := j0) (j := θ.toFun i0) (Nat.zero_le _)).1, ?_⟩
    have htgt : C.comp (τ.arr (i := j0) (j := θ.toFun i0) (Nat.zero_le _)).1 (C.id _) =
        C.comp (C.id _) (τ.arr (i := j0) (j := θ.toFun i0) (Nat.zero_le _)).1 :=
      (C.comp_id _).trans (C.id_comp _).symm
    have harr : C.comp (τ.arr (i := θ.toFun im) (j := jn) (Nat.le_of_lt_succ (θ.toFun im).isLt)).1
        (τ.obj jn).2 = (τ.obj (θ.toFun im)).2 :=
      (τ.arr (i := θ.toFun im) (j := jn) (Nat.le_of_lt_succ (θ.toFun im).isLt)).2
    have hval : (X.map (τ.obj (θ.toFun im)).2).app m ((X.obj α).map θ x) =
        (X.obj (τ.obj (θ.toFun im)).1).map θ
          ((X.map (τ.arr (i := θ.toFun im) (j := jn) (Nat.le_of_lt_succ (θ.toFun im).isLt)).1).app n
            ((X.map (τ.obj jn).2).app n x)) := by
      have h1 := (X.map (τ.obj (θ.toFun im)).2).naturality θ x
      have h2 := congrArg (fun (k : SSetMap (X.obj α) (X.obj (τ.obj (θ.toFun im)).1)) => k.app n x)
        ((congrArg X.map harr.symm).trans (X.map_comp _ _))
      exact h1.trans (congrArg ((X.obj (τ.obj (θ.toFun im)).1).map θ) h2)
    exact congr (congrArg (BarSimplex.mk (underToOpNerve (nerveSimplexMap θ τ))) htgt) hval)

private def barColimIsoHirschhorn {C : Cat.{0}} (X : Functor C SSetCat) :
    Iso SSetCat (ssetColim (barReplacement X)) (hirschhornHocolim X) where
  hom := barColimToHirschhorn X
  inv := hirschhornToBarColim X
  inv_hom := ssetMap_ext (fun n q => Quot.inductionOn q (fun s => by
    cases s with | mk β bs =>
    cases bs with | mk nv tgt v =>
    apply Quot.sound
    refine ⟨tgt, ?_⟩
    have htgt : C.comp tgt (C.id (nv.obj ⟨0, Nat.zero_lt_succ n⟩)) = tgt := C.comp_id tgt
    have hval : (X.map (nv.arr (i := ⟨n, Nat.lt_succ_self n⟩) (j := ⟨n, Nat.lt_succ_self n⟩)
        (Nat.le_of_lt_succ (Nat.lt_succ_self n)))).app n v = v := by
      have hid := (congrArg X.map (nv.arr_id ⟨n, Nat.lt_succ_self n⟩)).trans
        (X.map_id (nv.obj ⟨n, Nat.lt_succ_self n⟩))
      exact congrArg (fun (k : SSetMap _ _) => k.app n v) hid
    exact congr (congrArg (BarSimplex.mk nv) htgt) hval))
  hom_inv := ssetMap_ext (fun n q => Quot.inductionOn q (fun s => by
    cases s with | mk α p =>
    cases p with | mk x τ =>
    apply Quot.sound
    let jn : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    refine ⟨(τ.obj jn).2, rfl, ?_⟩
    have hobj : τ.obj = (underOpPrecompSimplex (τ.obj jn).2 (barNerveToUnder (underToOpNerve τ))).obj := by
      funext k
      exact Sigma.ext rfl (heq_of_eq (τ.arr (i := k) (j := jn) (Nat.le_of_lt_succ k.isLt)).2.symm)
    apply nerveSimplex_ext hobj
    intro i j hij
    have hcast : ∀ {A B A' B' : (UnderCat C α).Obj}
        (hA : A = A') (hB : B = B')
        (f1 : (UnderCat C α).Hom B A) (f2 : (UnderCat C α).Hom B' A'),
        HEq f1.1 f2.1 → HEq f1 f2 := by
      intro A B A' B' hA hB f1 f2 hf
      cases hA; cases hB
      exact heq_of_eq (Subtype.ext (eq_of_heq hf))
    exact hcast (congrFun hobj i) (congrFun hobj j) _ _ (heq_of_eq rfl)))

private def constOpNerve {C : Cat.{0}} (β : C.Obj) (n : Nat) : NerveSimplex (opCat C) n where
  obj := fun _ => β
  arr := fun _ => C.id β
  arr_id := fun _ => rfl
  arr_comp := fun _ _ => C.id_comp (C.id β)

private def barAugSection {C : Cat.{0}} (X : Functor C SSetCat) (β : C.Obj) :
    SSetMap (X.obj β) (barObj X β) where
  app := fun n x =>
    { nerve := constOpNerve β n
      target := C.id β
      val := x }
  naturality := fun {m n} θ x => by
    have htgt : C.id β = C.comp (C.id β) (C.id β) := (C.comp_id (C.id β)).symm
    have hval : (X.obj β).map θ x = (X.obj β).map θ ((X.map (C.id β)).app n x) := by
      have hid := congrArg (fun (k : SSetMap (X.obj β) (X.obj β)) => k.app n x) (X.map_id β)
      exact congrArg ((X.obj β).map θ) hid.symm
    exact congr (congrArg (BarSimplex.mk (constOpNerve β m)) htgt) hval

private theorem simplicialHomotopic_refl {X Y : SSet} (f : SSetMap X Y) :
    SimplicialHomotopic f f :=
  ⟨{ app := fun n p => f.app n p.1
     naturality := fun θ p => f.naturality θ p.1 }, rfl, rfl⟩

private def barContractObj {C : Cat.{0}} (β : C.Obj) {n : Nat}
    (nv : NerveSimplex (opCat C) n) (i : Fin (n + 1)) : Nat → C.Obj
  | 0 => β
  | _ + 1 => nv.obj i

private def barContractArr {C : Cat.{0}} {β : C.Obj} {n : Nat}
    (nv : NerveSimplex (opCat C) n) (tgt : C.Hom (nv.obj ⟨0, Nat.zero_lt_succ n⟩) β)
    {i j : Fin (n + 1)} (hij : i.val ≤ j.val) :
    ∀ (a b : Nat), a ≤ b → C.Hom (barContractObj β nv j b) (barContractObj β nv i a)
  | 0, 0, _ => C.id β
  | 0, _ + 1, _ => C.comp tgt (nv.arr (i := ⟨0, Nat.zero_lt_succ n⟩) (j := j) (Nat.zero_le _))
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ + 1, _ + 1, _ => nv.arr hij

private theorem barContractArr_id {C : Cat.{0}} {β : C.Obj} {n : Nat}
    (nv : NerveSimplex (opCat C) n) (tgt : C.Hom (nv.obj ⟨0, Nat.zero_lt_succ n⟩) β)
    (i : Fin (n + 1)) (a : Nat) (h : a ≤ a) :
    barContractArr (C := C) nv tgt (Nat.le_refl i.val) a a h =
      (opCat C).id (barContractObj (C := C) β nv i a) := by
  cases a with
  | zero => rfl
  | succ _ => exact nv.arr_id i

private theorem barContractArr_comp {C : Cat.{0}} {β : C.Obj} {n : Nat}
    (nv : NerveSimplex (opCat C) n) (tgt : C.Hom (nv.obj ⟨0, Nat.zero_lt_succ n⟩) β)
    {i j k : Fin (n + 1)} (hij : i.val ≤ j.val) (hjk : j.val ≤ k.val)
    (a b c : Nat) (h1 : a ≤ b) (h2 : b ≤ c) :
    (opCat C).comp (barContractArr (C := C) nv tgt hjk b c h2)
      (barContractArr (C := C) nv tgt hij a b h1) =
    barContractArr (C := C) nv tgt (Nat.le_trans hij hjk) a c (Nat.le_trans h1 h2) := by
  match a, b, c with
  | 0, 0, 0 => exact C.id_comp (C.id β)
  | 0, 0, _ + 1 => exact C.id_comp _
  | 0, _ + 1, _ + 1 =>
    exact (C.assoc tgt _ _).trans (congrArg (C.comp tgt) (nv.arr_comp (Nat.zero_le _) hjk))
  | _ + 1, _ + 1, _ + 1 => exact nv.arr_comp hij hjk
  | 0, _ + 1, 0 => exact absurd h2 (Nat.not_succ_le_zero _)
  | _ + 1, 0, _ => exact absurd h1 (Nat.not_succ_le_zero _)
  | _ + 1, _ + 1, 0 => exact absurd h2 (Nat.not_succ_le_zero _)

private def barContractNerve {C : Cat.{0}} {β : C.Obj} {n : Nat}
    (nv : NerveSimplex (opCat C) n) (tgt : C.Hom (nv.obj ⟨0, Nat.zero_lt_succ n⟩) β)
    (u : SimplexHom n 1) : NerveSimplex (opCat C) n where
  obj := fun i => barContractObj (C := C) β nv i (u.toFun i).val
  arr := fun hij => barContractArr (C := C) nv tgt hij (u.toFun _).val (u.toFun _).val (u.mono hij)
  arr_id := fun i => barContractArr_id nv tgt i (u.toFun i).val (u.mono (Nat.le_refl _))
  arr_comp := fun hij hjk => barContractArr_comp nv tgt hij hjk _ _ _ (u.mono hij) (u.mono hjk)

private def barContractTargetAux {C : Cat.{0}} {β : C.Obj} {n : Nat}
    (nv : NerveSimplex (opCat C) n) (tgt : C.Hom (nv.obj ⟨0, Nat.zero_lt_succ n⟩) β) :
    ∀ a : Nat, C.Hom (barContractObj β nv ⟨0, Nat.zero_lt_succ n⟩ a) β
  | 0 => C.id β
  | _ + 1 => tgt

private def barContractValAux {C : Cat.{0}} {X : Functor C SSetCat} {β : C.Obj} {n : Nat}
    (s : BarSimplex X β n) :
    ∀ a : Nat, (X.obj (barContractObj β s.nerve ⟨n, Nat.lt_succ_self n⟩ a)).obj n
  | 0 => (X.map (C.comp s.target (s.nerve.arr (i := ⟨0, Nat.zero_lt_succ n⟩)
      (j := ⟨n, Nat.lt_succ_self n⟩) (Nat.zero_le n)))).app n s.val
  | _ + 1 => s.val

private def barContractHomotopy {C : Cat.{0}} (X : Functor C SSetCat) (β : C.Obj) :
    SSetMap (ssetProd (barObj X β) (stdSimplex 1)) (barObj X β) where
  app := fun _ p =>
    { nerve := barContractNerve p.1.nerve p.1.target p.2
      target := barContractTargetAux p.1.nerve p.1.target (p.2.toFun ⟨0, Nat.zero_lt_succ _⟩).val
      val := barContractValAux p.1 (p.2.toFun ⟨_, Nat.lt_succ_self _⟩).val }
  naturality := fun {m n} θ p => by
    cases p with | mk s u =>
    cases s with | mk nv tgt v =>
    let i0 : Fin (m + 1) := ⟨0, Nat.zero_lt_succ m⟩
    let im : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    let j0 : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
    let jn : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    have hobj_eq : (barContractNerve (nerveSimplexMap θ nv)
        (C.comp tgt (nv.arr (i := j0) (j := θ.toFun i0) (Nat.zero_le _)))
        (simplexComp u θ)).obj =
        (nerveSimplexMap θ (barContractNerve nv tgt u)).obj := by
      funext i
      cases (u.toFun (θ.toFun i)).val <;> rfl
    have hnv : barContractNerve (nerveSimplexMap θ nv)
        (C.comp tgt (nv.arr (i := j0) (j := θ.toFun i0) (Nat.zero_le _)))
        (simplexComp u θ) =
        nerveSimplexMap θ (barContractNerve nv tgt u) := by
      apply nerveSimplex_ext hobj_eq
      intro i j hij
      have haux : ∀ (a b : Nat) (hle : a ≤ b),
          HEq (barContractArr (C := C) (nerveSimplexMap θ nv)
                (C.comp tgt (nv.arr (i := j0) (j := θ.toFun i0) (Nat.zero_le _))) hij a b hle)
              (barContractArr (C := C) nv tgt (θ.mono hij) a b hle) := by
        intro a b hle
        match a, b with
        | 0, 0 => rfl
        | 0, _ + 1 =>
          exact heq_of_eq ((C.assoc tgt _ _).trans (congrArg (C.comp tgt)
            (nv.arr_comp (Nat.zero_le _) (θ.mono (i := i0) (j := j) (Nat.zero_le j.val)))))
        | _ + 1, 0 => exact absurd hle (Nat.not_succ_le_zero _)
        | _ + 1, _ + 1 => rfl
      exact haux _ _ (u.mono (θ.mono hij))
    have htgt : HEq
        (barContractTargetAux (nerveSimplexMap θ nv)
          (C.comp tgt (nv.arr (i := j0) (j := θ.toFun i0) (Nat.zero_le _)))
          ((simplexComp u θ).toFun i0).val)
        (C.comp (barContractTargetAux nv tgt (u.toFun j0).val)
          ((barContractNerve nv tgt u).arr (i := j0) (j := θ.toFun i0) (Nat.zero_le _))) := by
      have haux : ∀ (a b : Nat) (hle : a ≤ b),
          HEq (barContractTargetAux (nerveSimplexMap θ nv)
                (C.comp tgt (nv.arr (i := j0) (j := θ.toFun i0) (Nat.zero_le _))) b)
              (C.comp (barContractTargetAux nv tgt a)
                (barContractArr (C := C) nv tgt (i := j0) (j := θ.toFun i0) (Nat.zero_le _) a b hle)) := by
        intro a b hle
        match a, b with
        | 0, 0 => exact heq_of_eq (C.id_comp (C.id β)).symm
        | 0, _ + 1 => exact heq_of_eq (C.id_comp _).symm
        | _ + 1, 0 => exact absurd hle (Nat.not_succ_le_zero _)
        | _ + 1, _ + 1 => rfl
      exact haux _ _ (u.mono (i := j0) (j := θ.toFun i0) (Nat.zero_le _))
    have hval : HEq
        (barContractValAux
          { nerve := nerveSimplexMap θ nv
            target := C.comp tgt (nv.arr (i := j0) (j := θ.toFun i0) (Nat.zero_le _))
            val := (X.obj (nv.obj (θ.toFun im))).map θ
              ((X.map (nv.arr (i := θ.toFun im) (j := jn) (Nat.le_of_lt_succ (θ.toFun im).isLt))).app n v) }
          ((simplexComp u θ).toFun im).val)
        ((X.obj ((barContractNerve nv tgt u).obj (θ.toFun im))).map θ
          ((X.map ((barContractNerve nv tgt u).arr (i := θ.toFun im) (j := jn)
            (Nat.le_of_lt_succ (θ.toFun im).isLt))).app n
            (barContractValAux ⟨nv, tgt, v⟩ (u.toFun jn).val))) := by
      have haux : ∀ (a b : Nat) (hle : a ≤ b),
          HEq (barContractValAux
                { nerve := nerveSimplexMap θ nv
                  target := C.comp tgt (nv.arr (i := j0) (j := θ.toFun i0) (Nat.zero_le _))
                  val := (X.obj (nv.obj (θ.toFun im))).map θ
                    ((X.map (nv.arr (i := θ.toFun im) (j := jn) (Nat.le_of_lt_succ (θ.toFun im).isLt))).app n v) }
                a)
              ((X.obj (barContractObj (C := C) β nv (θ.toFun im) a)).map θ
                ((X.map (barContractArr (C := C) nv tgt (i := θ.toFun im) (j := jn)
                  (Nat.le_of_lt_succ (θ.toFun im).isLt) a b hle)).app n
                  (barContractValAux ⟨nv, tgt, v⟩ b))) := by
        intro a b hle
        match a, b with
        | 0, 0 =>
          have hnat := (barAugApp X β).naturality θ ⟨nv, tgt, v⟩
          have hid : (X.map (C.id β)).app n
              ((X.map (C.comp tgt (nv.arr (i := j0) (j := jn) (Nat.zero_le n)))).app n v) =
              (X.map (C.comp tgt (nv.arr (i := j0) (j := jn) (Nat.zero_le n)))).app n v :=
            congrArg (fun (k : SSetMap (X.obj β) (X.obj β)) => k.app n _) (X.map_id β)
          exact heq_of_eq (hnat.trans (congrArg ((X.obj β).map θ) hid.symm))
        | 0, _ + 1 => exact heq_of_eq ((barAugApp X β).naturality θ ⟨nv, tgt, v⟩)
        | _ + 1, 0 => exact absurd hle (Nat.not_succ_le_zero _)
        | _ + 1, _ + 1 => rfl
      exact haux _ _ (u.mono (i := θ.toFun im) (j := jn) (Nat.le_of_lt_succ (θ.toFun im).isLt))
    have hmk : ∀ {nv1 nv2 : NerveSimplex (opCat C) m}
        {t1 : C.Hom (nv1.obj i0) β} {t2 : C.Hom (nv2.obj i0) β}
        {v1 : (X.obj (nv1.obj im)).obj m} {v2 : (X.obj (nv2.obj im)).obj m},
        nv1 = nv2 → HEq t1 t2 → HEq v1 v2 →
        (⟨nv1, t1, v1⟩ : BarSimplex X β m) = ⟨nv2, t2, v2⟩ := by
      intro nv1 nv2 t1 t2 v1 v2 h1 h2 h3
      cases h1; cases eq_of_heq h2; cases eq_of_heq h3; rfl
    exact hmk hnv htgt hval

private theorem barAug_is_simplicialHomotopyEquiv {C : Cat.{0}} (X : Functor C SSetCat) (β : C.Obj) :
    IsSimplicialHomotopyEquiv ((barAug X).app β) := by
  refine ⟨barAugSection X β, ?_, ?_⟩
  · refine ⟨barContractHomotopy X β, ?_, ?_⟩
    · apply ssetMap_ext
      intro n s
      cases s with | mk nv tgt v =>
      have hnv : barContractNerve nv tgt
          { toFun := fun _ => ⟨0, Nat.zero_lt_succ 1⟩, mono := fun _ => Nat.le_refl _ } =
          constOpNerve β n :=
        nerveSimplex_ext rfl (fun _ => HEq.rfl)
      have hmk : ∀ {nv1 nv2 : NerveSimplex (opCat C) n}
          {t1 : C.Hom (nv1.obj ⟨0, Nat.zero_lt_succ n⟩) β} {t2 : C.Hom (nv2.obj ⟨0, Nat.zero_lt_succ n⟩) β}
          {v1 : (X.obj (nv1.obj ⟨n, Nat.lt_succ_self n⟩)).obj n} {v2 : (X.obj (nv2.obj ⟨n, Nat.lt_succ_self n⟩)).obj n},
          nv1 = nv2 → HEq t1 t2 → HEq v1 v2 →
          (⟨nv1, t1, v1⟩ : BarSimplex X β n) = ⟨nv2, t2, v2⟩ := by
        intro nv1 nv2 t1 t2 v1 v2 h1 h2 h3
        cases h1; cases eq_of_heq h2; cases eq_of_heq h3; rfl
      exact hmk hnv HEq.rfl HEq.rfl
    · apply ssetMap_ext
      intro n s
      cases s with | mk nv tgt v =>
      have hnv : barContractNerve nv tgt
          { toFun := fun _ => ⟨1, Nat.lt_succ_self 1⟩, mono := fun _ => Nat.le_refl _ } =
          nv :=
        nerveSimplex_ext rfl (fun _ => HEq.rfl)
      have hmk : ∀ {nv1 nv2 : NerveSimplex (opCat C) n}
          {t1 : C.Hom (nv1.obj ⟨0, Nat.zero_lt_succ n⟩) β} {t2 : C.Hom (nv2.obj ⟨0, Nat.zero_lt_succ n⟩) β}
          {v1 : (X.obj (nv1.obj ⟨n, Nat.lt_succ_self n⟩)).obj n} {v2 : (X.obj (nv2.obj ⟨n, Nat.lt_succ_self n⟩)).obj n},
          nv1 = nv2 → HEq t1 t2 → HEq v1 v2 →
          (⟨nv1, t1, v1⟩ : BarSimplex X β n) = ⟨nv2, t2, v2⟩ := by
        intro nv1 nv2 t1 t2 v1 v2 h1 h2 h3
        cases h1; cases eq_of_heq h2; cases eq_of_heq h3; rfl
      exact hmk hnv HEq.rfl HEq.rfl
  · have hcomp : SSetCat.comp ((barAug X).app β) (barAugSection X β) = SSetCat.id (X.obj β) := by
      apply ssetMap_ext
      intro n x
      change (X.map (C.comp (C.id β) (C.id β))).app n x = x
      rw [C.comp_id]
      exact congrArg (fun (k : SSetMap (X.obj β) (X.obj β)) => k.app n x) (X.map_id β)
    rw [hcomp]
    exact simplicialHomotopic_refl (SSetCat.id (X.obj β))

/-! ### Part 3: Exact Identification: Hirschhorn = Dwyer–Spalinski -/

private def barReplacementMap {C : Cat.{0}} {X Y : Functor C SSetCat} (η : NatTrans X Y) :
    NatTrans (barReplacement X) (barReplacement Y) where
  app := fun β =>
    { app := fun n s =>
        { nerve := s.nerve
          target := s.target
          val := (η.app (s.nerve.obj ⟨n, Nat.lt_succ_self n⟩)).app n s.val }
      naturality := fun {m n} θ s => by
        dsimp only [barReplacement, barObj]
        congr 1
        have h1 := (η.app (s.nerve.obj (θ.toFun ⟨m, Nat.lt_succ_self m⟩))).naturality θ
          ((X.map (s.nerve.arr (i := θ.toFun ⟨m, Nat.lt_succ_self m⟩) (j := ⟨n, Nat.lt_succ_self n⟩)
            (Nat.le_of_lt_succ (θ.toFun ⟨m, Nat.lt_succ_self m⟩).isLt))).app n s.val)
        have h2 := congrArg (fun (k : SSetMap (X.obj (s.nerve.obj ⟨n, Nat.lt_succ_self n⟩))
              (Y.obj (s.nerve.obj (θ.toFun ⟨m, Nat.lt_succ_self m⟩)))) => k.app n s.val)
          (η.naturality (s.nerve.arr (i := θ.toFun ⟨m, Nat.lt_succ_self m⟩) (j := ⟨n, Nat.lt_succ_self n⟩)
            (Nat.le_of_lt_succ (θ.toFun ⟨m, Nat.lt_succ_self m⟩).isLt)))
        exact h1.trans (congrArg ((Y.obj _).map θ) h2.symm) }
  naturality := fun _ => ssetMap_ext (fun _ _ => rfl)

private def barReplacementFunctor (C : Cat.{0}) : Functor (DiagramCat C) (DiagramCat C) where
  obj := barReplacement
  map := barReplacementMap
  map_id := fun _ => natTrans_ext (fun _ => ssetMap_ext (fun _ _ => rfl))
  map_comp := fun _ _ => natTrans_ext (fun _ => ssetMap_ext (fun _ _ => rfl))

private def barAugNat (C : Cat.{0}) : NatTrans (barReplacementFunctor C) (idFunctor (DiagramCat C)) where
  app := barAug
  naturality := fun {X Y} η => natTrans_ext (fun β => ssetMap_ext (fun n s => by
    have hnat := congrArg (fun (k : SSetMap (X.obj (s.nerve.obj ⟨n, Nat.lt_succ_self n⟩)) (Y.obj β)) =>
      k.app n s.val) (η.naturality (C.comp s.target (s.nerve.arr (i := ⟨0, Nat.zero_lt_succ n⟩)
        (j := ⟨n, Nat.lt_succ_self n⟩) (Nat.zero_le n))))
    exact hnat.symm))

private def barColimToHirschhornNat (C : Cat.{0}) :
    NatIso (fcomp (ssetColimFunctor C) (barReplacementFunctor C)) (hirschhornHocolimFunctor C) where
  hom :=
    { app := barColimToHirschhorn
      naturality := fun _ => ssetMap_ext (fun _ q => Quot.inductionOn q (fun _ => rfl)) }
  inv :=
    { app := hirschhornToBarColim
      naturality := fun {X Y} η => ssetMap_ext (fun n q => Quot.inductionOn q (fun s => by
        have hnat := congrArg (fun (k : SSetMap (X.obj s.1) (Y.obj (s.2.2.obj ⟨n, Nat.lt_succ_self n⟩).1)) =>
          k.app n s.2.1) (η.naturality (s.2.2.obj ⟨n, Nat.lt_succ_self n⟩).2)
        exact congrArg (fun w => Quot.mk (ColimGen (barReplacement Y) n)
          ⟨(s.2.2.obj ⟨0, Nat.zero_lt_succ n⟩).1, ⟨underToOpNerve s.2.2, C.id _, w⟩⟩) hnat.symm)) }
  inv_hom := fun X => (barColimIsoHirschhorn X).inv_hom
  hom_inv := fun X => (barColimIsoHirschhorn X).hom_inv

private theorem hirschhornToColim_comp_barColim {C : Cat.{0}} (X : Functor C SSetCat) :
    SSetCat.comp (hirschhornToColim X) (barColimToHirschhorn X) = ssetColimMap (barAug X) := by
  apply ssetMap_ext
  intro n q
  refine Quot.inductionOn q (fun s => ?_)
  cases s with | mk β bs =>
  cases bs with | mk nv tgt v =>
  exact Quot.sound ⟨C.comp tgt (nv.arr (i := ⟨0, Nat.zero_lt_succ n⟩)
    (j := ⟨n, Nat.lt_succ_self n⟩) (Nat.zero_le n)), rfl⟩

private def minSimplex1 {n : Nat} (u v : SimplexHom n 1) : SimplexHom n 1 where
  toFun := fun i =>
    match (u.toFun i).val, (v.toFun i).val with
    | 0, _ => ⟨0, Nat.zero_lt_succ 1⟩
    | _, 0 => ⟨0, Nat.zero_lt_succ 1⟩
    | _ + 1, _ + 1 => ⟨1, Nat.lt_succ_self 1⟩
  mono := fun {i j} hij => by
    have hu := u.mono hij
    have hv := v.mono hij
    generalize (u.toFun i).val = a at hu ⊢
    generalize (v.toFun i).val = b at hv ⊢
    generalize (u.toFun j).val = c at hu ⊢
    generalize (v.toFun j).val = d at hv ⊢
    match a, b, c, d with
    | 0, _, _, _ => exact Nat.zero_le _
    | _ + 1, 0, _, _ => exact Nat.zero_le _
    | _ + 1, _ + 1, 0, _ => exact absurd hu (Nat.not_succ_le_zero _)
    | _ + 1, _ + 1, _ + 1, 0 => exact absurd hv (Nat.not_succ_le_zero _)
    | _ + 1, _ + 1, _ + 1, _ + 1 => exact Nat.le_refl 1

private theorem minSimplex1_zero {n : Nat} (u : SimplexHom n 1) :
    minSimplex1 u { toFun := fun _ => ⟨0, Nat.zero_lt_succ 1⟩, mono := fun _ => Nat.le_refl _ } =
    { toFun := fun _ => ⟨0, Nat.zero_lt_succ 1⟩, mono := fun _ => Nat.le_refl _ } := by
  apply simplexHom_ext
  intro i
  dsimp only [minSimplex1]
  cases (u.toFun i).val <;> rfl

private theorem minSimplex1_one {n : Nat} (u : SimplexHom n 1) :
    minSimplex1 u { toFun := fun _ => ⟨1, Nat.lt_succ_self 1⟩, mono := fun _ => Nat.le_refl _ } = u := by
  apply simplexHom_ext
  intro i
  dsimp only [minSimplex1]
  cases h : u.toFun i with | mk v hv =>
  match v, hv with
  | 0, _ => rfl
  | 1, _ => rfl

private theorem proj_is_simplicialHomotopyEquiv (X : SSet) :
    IsSimplicialHomotopyEquiv
      ({ app := fun _ p => p.1, naturality := fun _ _ => rfl } :
        SSetMap (ssetProd X (stdSimplex 1)) X) := by
  refine ⟨prodEndpoint X ⟨0, Nat.zero_lt_succ 1⟩, ?_, ?_⟩
  · refine ⟨{ app := fun _ p => (p.1.1, minSimplex1 p.1.2 p.2)
              naturality := fun _ _ => rfl }, ?_, ?_⟩
    · apply ssetMap_ext
      intro n p
      exact Prod.ext rfl (minSimplex1_zero p.2)
    · apply ssetMap_ext
      intro n p
      exact Prod.ext rfl (minSimplex1_one p.2)
  · exact simplicialHomotopic_refl (SSetCat.id X)

private theorem iso_is_simplicialHomotopyEquiv {X Y : SSet} (e : Iso SSetCat X Y) :
    IsSimplicialHomotopyEquiv e.hom := by
  refine ⟨e.inv, ?_, ?_⟩
  · rw [e.inv_hom]
    exact simplicialHomotopic_refl (SSetCat.id X)
  · rw [e.hom_inv]
    exact simplicialHomotopic_refl (SSetCat.id Y)

private theorem functor_identifies_homotopic
    (W : ∀ {X Y : SSet}, SSetMap X Y → Prop)
    (W_id : ∀ X : SSet, W (SSetCat.id X))
    (W_comp : ∀ {X Y Z : SSet} {g : SSetMap Y Z} {f : SSetMap X Y},
      W g → W f → W (SSetCat.comp g f))
    (H : Cat.{1}) (γ : Functor SSetCat H)
    (hShe : ∀ {X Y : SSet} (f : SSetMap X Y), IsSimplicialHomotopyEquiv f → W f)
    (hγ : InvertsW (SSetHomotopical W W_id W_comp) γ)
    {X Y : SSet} {f g : SSetMap X Y} (hfg : SimplicialHomotopic f g) :
    γ.map f = γ.map g := by
  rcases hfg with ⟨Hmap, h0, h1⟩
  let pr : SSetMap (ssetProd X (stdSimplex 1)) X :=
    { app := fun _ p => p.1, naturality := fun _ _ => rfl }
  have hpr_iso : IsIso H (γ.map pr) := hγ pr (hShe pr (proj_is_simplicialHomotopyEquiv X))
  have hi0 : SSetCat.comp pr (prodEndpoint X ⟨0, Nat.zero_lt_succ 1⟩) = SSetCat.id X := rfl
  have hi1 : SSetCat.comp pr (prodEndpoint X ⟨1, Nat.lt_succ_self 1⟩) = SSetCat.id X := rfl
  have hγ_eq : H.comp (γ.map pr) (γ.map (prodEndpoint X ⟨0, Nat.zero_lt_succ 1⟩)) =
      H.comp (γ.map pr) (γ.map (prodEndpoint X ⟨1, Nat.lt_succ_self 1⟩)) :=
    (γ.map_comp _ _).symm.trans ((congrArg γ.map (hi0.trans hi1.symm)).trans (γ.map_comp _ _))
  have heq_end : γ.map (prodEndpoint X ⟨0, Nat.zero_lt_succ 1⟩) =
      γ.map (prodEndpoint X ⟨1, Nat.lt_succ_self 1⟩) :=
    iso_cancel_left hpr_iso hγ_eq
  calc γ.map f = γ.map (SSetCat.comp Hmap (prodEndpoint X ⟨0, Nat.zero_lt_succ 1⟩)) := by rw [h0]
    _ = H.comp (γ.map Hmap) (γ.map (prodEndpoint X ⟨0, Nat.zero_lt_succ 1⟩)) := γ.map_comp _ _
    _ = H.comp (γ.map Hmap) (γ.map (prodEndpoint X ⟨1, Nat.lt_succ_self 1⟩)) := by rw [heq_end]
    _ = γ.map (SSetCat.comp Hmap (prodEndpoint X ⟨1, Nat.lt_succ_self 1⟩)) := (γ.map_comp _ _).symm
    _ = γ.map g := by rw [h1]

private def doubleBarObj {C : Cat.{0}} {n : Nat}
    (nv₂ : NerveSimplex (opCat C) n) (nv₁ : NerveSimplex (opCat C) n)
    (tgt₁ : C.Hom (nv₁.obj ⟨0, Nat.zero_lt_succ n⟩) (nv₂.obj ⟨n, Nat.lt_succ_self n⟩))
    (i : Fin (n + 1)) : Nat → (UnderCat C (nv₁.obj ⟨n, Nat.lt_succ_self n⟩)).Obj
  | 0 =>
    ⟨nv₂.obj i,
      C.comp (nv₂.arr (i := i) (j := ⟨n, Nat.lt_succ_self n⟩) (Nat.le_of_lt_succ i.isLt))
        (C.comp tgt₁ (nv₁.arr (i := ⟨0, Nat.zero_lt_succ n⟩) (j := ⟨n, Nat.lt_succ_self n⟩) (Nat.zero_le n)))⟩
  | _ + 1 =>
    ⟨nv₁.obj i, nv₁.arr (i := i) (j := ⟨n, Nat.lt_succ_self n⟩) (Nat.le_of_lt_succ i.isLt)⟩

private def doubleBarArr {C : Cat.{0}} {n : Nat}
    (nv₂ : NerveSimplex (opCat C) n) (nv₁ : NerveSimplex (opCat C) n)
    (tgt₁ : C.Hom (nv₁.obj ⟨0, Nat.zero_lt_succ n⟩) (nv₂.obj ⟨n, Nat.lt_succ_self n⟩))
    {i j : Fin (n + 1)} (hij : i.val ≤ j.val) :
    ∀ (a b : Nat), a ≤ b →
      (UnderCat C (nv₁.obj ⟨n, Nat.lt_succ_self n⟩)).Hom
        (doubleBarObj nv₂ nv₁ tgt₁ j b) (doubleBarObj nv₂ nv₁ tgt₁ i a)
  | 0, 0, _ =>
    ⟨nv₂.arr hij,
      (C.assoc _ _ _).symm.trans
        (congrArg (fun k => C.comp k _) (nv₂.arr_comp hij (Nat.le_of_lt_succ j.isLt)))⟩
  | 0, _ + 1, _ =>
    ⟨C.comp (nv₂.arr (i := i) (j := ⟨n, Nat.lt_succ_self n⟩) (Nat.le_of_lt_succ i.isLt))
      (C.comp tgt₁ (nv₁.arr (i := ⟨0, Nat.zero_lt_succ n⟩) (j := j) (Nat.zero_le _))),
      (C.assoc _ _ _).trans
        (congrArg (C.comp _) ((C.assoc _ _ _).trans
          (congrArg (C.comp tgt₁) (nv₁.arr_comp (Nat.zero_le _) (Nat.le_of_lt_succ j.isLt)))))⟩
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ + 1, _ + 1, _ =>
    ⟨nv₁.arr hij, nv₁.arr_comp hij (Nat.le_of_lt_succ j.isLt)⟩

private theorem doubleBarArr_id {C : Cat.{0}} {n : Nat}
    (nv₂ : NerveSimplex (opCat C) n) (nv₁ : NerveSimplex (opCat C) n)
    (tgt₁ : C.Hom (nv₁.obj ⟨0, Nat.zero_lt_succ n⟩) (nv₂.obj ⟨n, Nat.lt_succ_self n⟩))
    (i : Fin (n + 1)) (a : Nat) (h : a ≤ a) :
    doubleBarArr nv₂ nv₁ tgt₁ (Nat.le_refl i.val) a a h =
      (opCat (UnderCat C (nv₁.obj ⟨n, Nat.lt_succ_self n⟩))).id (doubleBarObj nv₂ nv₁ tgt₁ i a) := by
  cases a with
  | zero => exact Subtype.ext (nv₂.arr_id i)
  | succ _ => exact Subtype.ext (nv₁.arr_id i)

private theorem doubleBarArr_comp {C : Cat.{0}} {n : Nat}
    (nv₂ : NerveSimplex (opCat C) n) (nv₁ : NerveSimplex (opCat C) n)
    (tgt₁ : C.Hom (nv₁.obj ⟨0, Nat.zero_lt_succ n⟩) (nv₂.obj ⟨n, Nat.lt_succ_self n⟩))
    {i j k : Fin (n + 1)} (hij : i.val ≤ j.val) (hjk : j.val ≤ k.val)
    (a b c : Nat) (h1 : a ≤ b) (h2 : b ≤ c) :
    (opCat (UnderCat C (nv₁.obj ⟨n, Nat.lt_succ_self n⟩))).comp
      (doubleBarArr nv₂ nv₁ tgt₁ hjk b c h2) (doubleBarArr nv₂ nv₁ tgt₁ hij a b h1) =
    doubleBarArr nv₂ nv₁ tgt₁ (Nat.le_trans hij hjk) a c (Nat.le_trans h1 h2) := by
  match a, b, c with
  | 0, 0, 0 => exact Subtype.ext (nv₂.arr_comp hij hjk)
  | 0, 0, _ + 1 =>
    exact Subtype.ext ((C.assoc _ _ _).symm.trans
      (congrArg (fun w => C.comp w _) (nv₂.arr_comp hij (Nat.le_of_lt_succ j.isLt))))
  | 0, _ + 1, _ + 1 =>
    exact Subtype.ext ((C.assoc _ _ _).trans
      (congrArg (C.comp _) ((C.assoc _ _ _).trans
        (congrArg (C.comp tgt₁) (nv₁.arr_comp (Nat.zero_le _) hjk)))))
  | _ + 1, _ + 1, _ + 1 => exact Subtype.ext (nv₁.arr_comp hij hjk)
  | 0, _ + 1, 0 => exact absurd h2 (Nat.not_succ_le_zero _)
  | _ + 1, 0, _ => exact absurd h1 (Nat.not_succ_le_zero _)
  | _ + 1, _ + 1, 0 => exact absurd h2 (Nat.not_succ_le_zero _)

private def doubleBarBlendUnder {C : Cat.{0}} {n : Nat}
    (nv₂ : NerveSimplex (opCat C) n) (nv₁ : NerveSimplex (opCat C) n)
    (tgt₁ : C.Hom (nv₁.obj ⟨0, Nat.zero_lt_succ n⟩) (nv₂.obj ⟨n, Nat.lt_succ_self n⟩))
    (u : SimplexHom n 1) :
    NerveSimplex (opCat (UnderCat C (nv₁.obj ⟨n, Nat.lt_succ_self n⟩))) n where
  obj := fun i => doubleBarObj nv₂ nv₁ tgt₁ i (u.toFun i).val
  arr := fun hij => doubleBarArr nv₂ nv₁ tgt₁ hij (u.toFun _).val (u.toFun _).val (u.mono hij)
  arr_id := fun i => doubleBarArr_id nv₂ nv₁ tgt₁ i (u.toFun i).val (u.mono (Nat.le_refl _))
  arr_comp := fun hij hjk => doubleBarArr_comp nv₂ nv₁ tgt₁ hij hjk _ _ _ (u.mono hij) (u.mono hjk)

private def doubleBarHomotopy {C : Cat.{0}} (X : Functor C SSetCat) :
    SSetMap (ssetProd (ssetColim (barReplacement (barReplacement X))) (stdSimplex 1))
      (hirschhornHocolim X) where
  app := fun n p =>
    Quot.lift (fun s =>
      Quot.mk (HirschhornRel X n)
        ⟨s.2.val.nerve.obj ⟨n, Nat.lt_succ_self n⟩,
          s.2.val.val,
          doubleBarBlendUnder s.2.nerve s.2.val.nerve s.2.val.target p.2⟩) (by
      intro a b ⟨σ, hσ⟩
      cases a with | mk α s1 =>
      cases b with | mk β s2 =>
      dsimp only [barReplacement, barObjMap] at σ hσ
      cases hσ
      rfl) p.1
  naturality := fun {m n} θ p => by
    cases p with | mk q u =>
    refine Quot.inductionOn q (fun s => ?_)
    cases s with | mk γ₀ bs₂ =>
    cases bs₂ with | mk nv₂ tgt₂ bs₁ =>
    cases bs₁ with | mk nv₁ tgt₁ v =>
    apply Quot.sound
    let i0 : Fin (m + 1) := ⟨0, Nat.zero_lt_succ m⟩
    let im : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    let j0 : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
    let jn : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    let σ : C.Hom (nv₁.obj jn) (nv₁.obj (θ.toFun im)) :=
      nv₁.arr (i := θ.toFun im) (j := jn) (Nat.le_of_lt_succ (θ.toFun im).isLt)
    refine ⟨σ, ?_, ?_⟩
    · exact ((X.map σ).naturality θ v).symm
    · let tgt₁' : C.Hom ((nerveSimplexMap θ nv₁).obj i0) ((nerveSimplexMap θ nv₂).obj im) :=
        C.comp (nv₂.arr (i := θ.toFun im) (j := jn) (Nat.le_of_lt_succ (θ.toFun im).isLt))
          (C.comp tgt₁ (nv₁.arr (i := j0) (j := θ.toFun i0) (Nat.zero_le _)))
      have hobj : (nerveSimplexMap θ (doubleBarBlendUnder nv₂ nv₁ tgt₁ u)).obj =
          (underOpPrecompSimplex σ (doubleBarBlendUnder (nerveSimplexMap θ nv₂) (nerveSimplexMap θ nv₁)
            tgt₁' (simplexComp u θ))).obj := by
        funext i
        dsimp only [nerveSimplexMap, underOpPrecompSimplex, doubleBarBlendUnder, simplexComp]
        cases (u.toFun (θ.toFun i)).val with
        | zero =>
          dsimp only [doubleBarObj]
          have h2 := nv₂.arr_comp (i := θ.toFun i) (j := θ.toFun im) (k := jn)
            (θ.mono (Nat.le_of_lt_succ i.isLt)) (Nat.le_of_lt_succ (θ.toFun im).isLt)
          have h1a := nv₁.arr_comp (i := θ.toFun i0) (j := θ.toFun im) (k := jn)
            (θ.mono (Nat.zero_le m)) (Nat.le_of_lt_succ (θ.toFun im).isLt)
          have h1b := nv₁.arr_comp (i := j0) (j := θ.toFun i0) (k := jn)
            (Nat.zero_le _) (Nat.le_trans (θ.mono (Nat.zero_le m)) (Nat.le_of_lt_succ (θ.toFun im).isLt))
          have hmorph : C.comp (nv₂.arr (Nat.le_of_lt_succ (θ.toFun i).isLt))
                (C.comp tgt₁ (nv₁.arr (Nat.zero_le n))) =
              C.comp (C.comp (nv₂.arr (θ.mono (Nat.le_of_lt_succ i.isLt)))
                (C.comp tgt₁' (nv₁.arr (θ.mono (Nat.zero_le m)))))
                (nv₁.arr (Nat.le_of_lt_succ (θ.toFun im).isLt)) :=
            calc C.comp (nv₂.arr (Nat.le_of_lt_succ (θ.toFun i).isLt))
                    (C.comp tgt₁ (nv₁.arr (Nat.zero_le n)))
                = C.comp (C.comp (nv₂.arr (θ.mono (Nat.le_of_lt_succ i.isLt)))
                    (nv₂.arr (Nat.le_of_lt_succ (θ.toFun im).isLt)))
                    (C.comp tgt₁ (nv₁.arr (Nat.zero_le n))) :=
                  congrArg (fun k => C.comp k _) h2.symm
              _ = C.comp (nv₂.arr (θ.mono (Nat.le_of_lt_succ i.isLt)))
                    (C.comp (nv₂.arr (Nat.le_of_lt_succ (θ.toFun im).isLt))
                      (C.comp tgt₁ (C.comp (nv₁.arr (Nat.zero_le _))
                        (C.comp (nv₁.arr (θ.mono (Nat.zero_le m)))
                          (nv₁.arr (Nat.le_of_lt_succ (θ.toFun im).isLt)))))) :=
                  (C.assoc _ _ _).trans (congrArg (C.comp _) (congrArg (C.comp _)
                    (congrArg (C.comp tgt₁) (h1b.symm.trans (congrArg (C.comp _) h1a.symm)))))
              _ = C.comp (C.comp (nv₂.arr (θ.mono (Nat.le_of_lt_succ i.isLt)))
                    (C.comp tgt₁' (nv₁.arr (θ.mono (Nat.zero_le m)))))
                    (nv₁.arr (Nat.le_of_lt_succ (θ.toFun im).isLt)) := by
                  dsimp only [tgt₁']
                  have a1 := C.assoc (nv₁.arr (i := j0) (j := θ.toFun i0) (Nat.zero_le _))
                    (nv₁.arr (i := θ.toFun i0) (j := θ.toFun im) (θ.mono (Nat.zero_le m)))
                    (nv₁.arr (i := θ.toFun im) (j := jn) (Nat.le_of_lt_succ (θ.toFun im).isLt))
                  have a2 := C.assoc tgt₁
                    (C.comp (nv₁.arr (i := j0) (j := θ.toFun i0) (Nat.zero_le _))
                      (nv₁.arr (i := θ.toFun i0) (j := θ.toFun im) (θ.mono (Nat.zero_le m))))
                    (nv₁.arr (i := θ.toFun im) (j := jn) (Nat.le_of_lt_succ (θ.toFun im).isLt))
                  have a3 := C.assoc (nv₂.arr (i := θ.toFun im) (j := jn) (Nat.le_of_lt_succ (θ.toFun im).isLt))
                    (C.comp tgt₁ (C.comp (nv₁.arr (i := j0) (j := θ.toFun i0) (Nat.zero_le _))
                      (nv₁.arr (i := θ.toFun i0) (j := θ.toFun im) (θ.mono (Nat.zero_le m)))))
                    (nv₁.arr (i := θ.toFun im) (j := jn) (Nat.le_of_lt_succ (θ.toFun im).isLt))
                  have a4 := C.assoc (nv₂.arr (i := θ.toFun i) (j := θ.toFun im) (θ.mono (Nat.le_of_lt_succ i.isLt)))
                    (C.comp (nv₂.arr (i := θ.toFun im) (j := jn) (Nat.le_of_lt_succ (θ.toFun im).isLt))
                      (C.comp tgt₁ (C.comp (nv₁.arr (i := j0) (j := θ.toFun i0) (Nat.zero_le _))
                        (nv₁.arr (i := θ.toFun i0) (j := θ.toFun im) (θ.mono (Nat.zero_le m))))))
                    (nv₁.arr (i := θ.toFun im) (j := jn) (Nat.le_of_lt_succ (θ.toFun im).isLt))
                  have a5 := C.assoc tgt₁
                    (nv₁.arr (i := j0) (j := θ.toFun i0) (Nat.zero_le _))
                    (nv₁.arr (i := θ.toFun i0) (j := θ.toFun im) (θ.mono (Nat.zero_le m)))
                  have a6 := C.assoc (nv₂.arr (i := θ.toFun im) (j := jn) (Nat.le_of_lt_succ (θ.toFun im).isLt))
                    (C.comp tgt₁ (nv₁.arr (i := j0) (j := θ.toFun i0) (Nat.zero_le _)))
                    (nv₁.arr (i := θ.toFun i0) (j := θ.toFun im) (θ.mono (Nat.zero_le m)))
                  exact (congrArg (C.comp _) (congrArg (C.comp _) (congrArg (C.comp tgt₁) a1.symm))).trans
                    ((congrArg (C.comp _) (congrArg (C.comp _) a2.symm)).trans
                      ((congrArg (C.comp _) a3.symm).trans
                        (a4.symm.trans (congrArg (fun k => C.comp k _)
                          (congrArg (C.comp _) ((congrArg (C.comp _) a5.symm).trans a6.symm))))))
          exact Sigma.ext rfl (heq_of_eq hmorph)
        | succ _ =>
          dsimp only [doubleBarObj]
          exact Sigma.ext rfl (heq_of_eq (nv₁.arr_comp (i := θ.toFun i) (j := θ.toFun im) (k := jn)
            (θ.mono (Nat.le_of_lt_succ i.isLt)) (Nat.le_of_lt_succ (θ.toFun im).isLt)).symm)
      dsimp only [ssetProd, ssetColim, barReplacement, barObj, barObjMap, stdSimplex]
      have htgt₁'_eq : tgt₁' = C.comp (C.comp (nv₂.arr (i := θ.toFun im) (j := jn) (Nat.le_of_lt_succ (θ.toFun im).isLt)) tgt₁)
          (nv₁.arr (i := j0) (j := θ.toFun i0) (Nat.zero_le _)) :=
        (C.assoc _ _ _).symm
      refine Eq.trans ?_ (congrArg (fun t => underOpPrecompSimplex σ
        (doubleBarBlendUnder (nerveSimplexMap θ nv₂) (nerveSimplexMap θ nv₁) t (simplexComp u θ))) htgt₁'_eq)
      apply nerveSimplex_ext hobj
      intro i j hij
      have hcast : ∀ {A B A' B' : (UnderCat C (nv₁.obj jn)).Obj}
          (hA : A = A') (hB : B = B')
          (f1 : (UnderCat C (nv₁.obj jn)).Hom B A) (f2 : (UnderCat C (nv₁.obj jn)).Hom B' A'),
          HEq f1.1 f2.1 → HEq f1 f2 := by
        intro A B A' B' hA hB f1 f2 hf
        cases hA; cases hB
        exact heq_of_eq (Subtype.ext (eq_of_heq hf))
      apply hcast (congrFun hobj i) (congrFun hobj j)
      have haux : ∀ (a b : Nat) (hle : a ≤ b),
          HEq (doubleBarArr nv₂ nv₁ tgt₁ (θ.mono hij) a b hle).1
              (doubleBarArr (nerveSimplexMap θ nv₂) (nerveSimplexMap θ nv₁) tgt₁' hij a b hle).1 := by
        intro a b hle
        match a, b with
        | 0, 0 => rfl
        | 0, _ + 1 =>
          dsimp only [doubleBarArr, nerveSimplexMap, tgt₁']
          have h2 := nv₂.arr_comp (i := θ.toFun i) (j := θ.toFun im) (k := jn)
            (θ.mono (Nat.le_of_lt_succ i.isLt)) (Nat.le_of_lt_succ (θ.toFun im).isLt)
          have h1 := nv₁.arr_comp (i := j0) (j := θ.toFun i0) (k := θ.toFun j)
            (Nat.zero_le _) (θ.mono (i := i0) (j := j) (Nat.zero_le j.val))
          have s1 := congrArg (fun k => C.comp k (C.comp tgt₁ (nv₁.arr (i := j0) (j := θ.toFun j) (Nat.zero_le _)))) h2.symm
          have s2 := C.assoc (nv₂.arr (i := θ.toFun i) (j := θ.toFun im) (θ.mono (Nat.le_of_lt_succ i.isLt)))
            (nv₂.arr (i := θ.toFun im) (j := jn) (Nat.le_of_lt_succ (θ.toFun im).isLt))
            (C.comp tgt₁ (nv₁.arr (i := j0) (j := θ.toFun j) (Nat.zero_le _)))
          have s3 := congrArg (C.comp (nv₂.arr (i := θ.toFun i) (j := θ.toFun im) (θ.mono (Nat.le_of_lt_succ i.isLt))))
            (congrArg (C.comp (nv₂.arr (i := θ.toFun im) (j := jn) (Nat.le_of_lt_succ (θ.toFun im).isLt)))
              (congrArg (C.comp tgt₁) h1.symm))
          have s4 := C.assoc tgt₁
            (nv₁.arr (i := j0) (j := θ.toFun i0) (Nat.zero_le _))
            (nv₁.arr (i := θ.toFun i0) (j := θ.toFun j) (θ.mono (i := i0) (j := j) (Nat.zero_le j.val)))
          have s5 := C.assoc (nv₂.arr (i := θ.toFun im) (j := jn) (Nat.le_of_lt_succ (θ.toFun im).isLt))
            (C.comp tgt₁ (nv₁.arr (i := j0) (j := θ.toFun i0) (Nat.zero_le _)))
            (nv₁.arr (i := θ.toFun i0) (j := θ.toFun j) (θ.mono (i := i0) (j := j) (Nat.zero_le j.val)))
          exact heq_of_eq (s1.trans (s2.trans (s3.trans
            (congrArg (C.comp _) ((congrArg (C.comp _) s4.symm).trans s5.symm)))))
        | _ + 1, 0 => exact absurd hle (Nat.not_succ_le_zero _)
        | _ + 1, _ + 1 => rfl
      exact haux _ _ (u.mono (θ.mono hij))

private theorem doubleBar_homotopic {C : Cat.{0}} (X : Functor C SSetCat) :
    SimplicialHomotopic
      (SSetCat.comp (barColimToHirschhorn X) (ssetColimMap (barReplacementMap (barAug X))))
      (SSetCat.comp (barColimToHirschhorn X) (ssetColimMap (barAug (barReplacement X)))) := by
  refine ⟨doubleBarHomotopy X, ?_, ?_⟩
  · apply ssetMap_ext
    intro n q
    refine Quot.inductionOn q (fun s => ?_)
    cases s with | mk γ₀ bs₂ =>
    cases bs₂ with | mk nv₂ tgt₂ bs₁ =>
    cases bs₁ with | mk nv₁ tgt₁ v =>
    apply Eq.symm
    apply Quot.sound
    let j0 : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
    let jn : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    refine ⟨C.comp tgt₁ (nv₁.arr (i := j0) (j := jn) (Nat.zero_le n)), rfl, ?_⟩
    exact nerveSimplex_ext rfl (fun _ => HEq.rfl)
  · apply ssetMap_ext
    intro n q
    refine Quot.inductionOn q (fun s => ?_)
    cases s with | mk γ₀ bs₂ =>
    cases bs₂ with | mk nv₂ tgt₂ bs₁ =>
    cases bs₁ with | mk nv₁ tgt₁ v =>
    exact congrArg (fun τ => Quot.mk (HirschhornRel X n) ⟨nv₁.obj ⟨n, Nat.lt_succ_self n⟩, v, τ⟩)
      (nerveSimplex_ext rfl (fun _ => HEq.rfl))

private theorem totalLeftDerived_transport_iso
    (C : HomotopicalCat.{1}) (D : HomotopicalCat.{1})
    (F : Functor C.cat D.cat) {H : Cat.{1}} (γD : Functor D.cat H)
    {L₁ L₂ : Functor C.cat H} (ε₁ : NatTrans L₁ (fcomp γD F)) (ε₂ : NatTrans L₂ (fcomp γD F))
    (φ : NatIso L₁ L₂) (hε : vcomp ε₂ φ.hom = ε₁)
    (h1 : IsTotalLeftDerived C D F γD L₁ ε₁) :
    IsTotalLeftDerived C D F γD L₂ ε₂ := by
  refine ⟨?_, fun G hG α => ?_⟩
  · intro X Y f hf
    have hnat : L₂.map f = H.comp (H.comp (φ.hom.app Y) (L₁.map f)) (φ.inv.app X) := by
      calc L₂.map f = H.comp (L₂.map f) (H.id (L₂.obj X)) := (H.comp_id _).symm
        _ = H.comp (L₂.map f) (H.comp (φ.hom.app X) (φ.inv.app X)) :=
            congrArg (H.comp _) (φ.hom_inv X).symm
        _ = H.comp (H.comp (L₂.map f) (φ.hom.app X)) (φ.inv.app X) := (H.assoc _ _ _).symm
        _ = H.comp (H.comp (φ.hom.app Y) (L₁.map f)) (φ.inv.app X) :=
            congrArg (fun k => H.comp k _) (φ.hom.naturality f)
    have hφY : IsIso H (φ.hom.app Y) := ⟨φ.inv.app Y, φ.inv_hom Y, φ.hom_inv Y⟩
    have hφX : IsIso H (φ.inv.app X) := ⟨φ.hom.app X, φ.hom_inv X, φ.inv_hom X⟩
    rw [hnat]
    exact iso_comp (iso_comp hφY (h1.1 f hf)) hφX
  · rcases h1.2 G hG α with ⟨θ₁, hθ₁, hθ₁_uniq⟩
    refine ⟨vcomp φ.hom θ₁, ?_, ?_⟩
    · apply natTrans_ext
      intro X
      have hεX : H.comp (ε₂.app X) (φ.hom.app X) = ε₁.app X :=
        congrArg (fun (k : NatTrans L₁ (fcomp γD F)) => k.app X) hε
      have hθX : H.comp (ε₁.app X) (θ₁.app X) = α.app X :=
        congrArg (fun (k : NatTrans G (fcomp γD F)) => k.app X) hθ₁
      change H.comp (ε₂.app X) (H.comp (φ.hom.app X) (θ₁.app X)) = α.app X
      exact (H.assoc _ _ _).symm.trans ((congrArg (fun k => H.comp k (θ₁.app X)) hεX).trans hθX)
    · intro θ₂ hθ₂
      have hcomp : vcomp ε₁ (vcomp φ.inv θ₂) = α := by
        apply natTrans_ext
        intro X
        have hεX : H.comp (ε₂.app X) (φ.hom.app X) = ε₁.app X :=
          congrArg (fun (k : NatTrans L₁ (fcomp γD F)) => k.app X) hε
        have hθ₂X : H.comp (ε₂.app X) (θ₂.app X) = α.app X :=
          congrArg (fun (k : NatTrans G (fcomp γD F)) => k.app X) hθ₂
        change H.comp (ε₁.app X) (H.comp (φ.inv.app X) (θ₂.app X)) = α.app X
        calc H.comp (ε₁.app X) (H.comp (φ.inv.app X) (θ₂.app X))
            = H.comp (H.comp (ε₂.app X) (φ.hom.app X)) (H.comp (φ.inv.app X) (θ₂.app X)) :=
              congrArg (fun k => H.comp k _) hεX.symm
          _ = H.comp (ε₂.app X) (H.comp (H.comp (φ.hom.app X) (φ.inv.app X)) (θ₂.app X)) :=
              (H.assoc _ _ _).trans (congrArg (H.comp _) (H.assoc _ _ _).symm)
          _ = H.comp (ε₂.app X) (θ₂.app X) :=
              congrArg (H.comp _) ((congrArg (fun k => H.comp k _) (φ.hom_inv X)).trans (H.id_comp _))
          _ = α.app X := hθ₂X
      have heq := hθ₁_uniq (vcomp φ.inv θ₂) hcomp
      apply natTrans_ext
      intro X
      have heqX : H.comp (φ.inv.app X) (θ₂.app X) = θ₁.app X :=
        congrArg (fun (k : NatTrans G L₁) => k.app X) heq
      change θ₂.app X = H.comp (φ.hom.app X) (θ₁.app X)
      calc θ₂.app X = H.comp (H.id (L₂.obj X)) (θ₂.app X) := (H.id_comp _).symm
        _ = H.comp (H.comp (φ.hom.app X) (φ.inv.app X)) (θ₂.app X) :=
            congrArg (fun k => H.comp k _) (φ.hom_inv X).symm
        _ = H.comp (φ.hom.app X) (H.comp (φ.inv.app X) (θ₂.app X)) := H.assoc _ _ _
        _ = H.comp (φ.hom.app X) (θ₁.app X) := congrArg (H.comp _) heqX

private theorem part3_hirschhorn_is_derived
    (C : Cat.{0})
    (W : ∀ {X Y : SSet}, SSetMap X Y → Prop)
    (W_id : ∀ X : SSet, W (SSetCat.id X))
    (W_comp : ∀ {X Y Z : SSet} {g : SSetMap Y Z} {f : SSetMap X Y},
      W g → W f → W (SSetCat.comp g f))
    (H : Cat.{1}) (γ : Functor SSetCat H)
    (hShe : ∀ {X Y : SSet} (f : SSetMap X Y), IsSimplicialHomotopyEquiv f → W f)
    (hHom : IsHomotopical (LevelwiseHomotopical C W W_id W_comp) (SSetHomotopical W W_id W_comp)
      (hirschhornHocolimFunctor C))
    (hγ : InvertsW (SSetHomotopical W W_id W_comp) γ) :
    IsTotalLeftDerived (LevelwiseHomotopical C W W_id W_comp) (SSetHomotopical W W_id W_comp)
      (ssetColimFunctor C) γ
      (fcomp γ (hirschhornHocolimFunctor C))
      (whiskerLeft γ (hirschhornToColimNat C)) := by
  let LC := LevelwiseHomotopical C W W_id W_comp
  let MC := SSetHomotopical W W_id W_comp
  let Q := barReplacementFunctor C
  let q := barAugNat C
  let φ := barColimToHirschhornNat C
  have hq_W : ∀ X : LC.cat.Obj, LC.W (q.app X) := fun X β =>
    hShe ((barAug X).app β) (barAug_is_simplicialHomotopyEquiv X β)
  have hFQ_inv : InvertsW LC (fcomp γ (fcomp (ssetColimFunctor C) Q)) := by
    intro X Y η hη
    have hnat : (fcomp (ssetColimFunctor C) Q).map η =
        SSetCat.comp (φ.inv.app Y) (SSetCat.comp (hirschhornHocolimMap η) (φ.hom.app X)) := by
      have hn : SSetCat.comp (hirschhornHocolimMap η) (φ.hom.app X) =
          SSetCat.comp (φ.hom.app Y) ((fcomp (ssetColimFunctor C) Q).map η) :=
        φ.hom.naturality η
      calc (fcomp (ssetColimFunctor C) Q).map η
          = SSetCat.comp (SSetCat.id _) ((fcomp (ssetColimFunctor C) Q).map η) := rfl
        _ = SSetCat.comp (SSetCat.comp (φ.inv.app Y) (φ.hom.app Y))
              ((fcomp (ssetColimFunctor C) Q).map η) :=
            congrArg (fun k => SSetCat.comp k _) (φ.inv_hom Y).symm
        _ = SSetCat.comp (φ.inv.app Y)
              (SSetCat.comp (φ.hom.app Y) ((fcomp (ssetColimFunctor C) Q).map η)) := rfl
        _ = SSetCat.comp (φ.inv.app Y) (SSetCat.comp (hirschhornHocolimMap η) (φ.hom.app X)) :=
            congrArg (SSetCat.comp _) hn.symm
    have hW1 : W (φ.hom.app X) := hShe (φ.hom.app X) (iso_is_simplicialHomotopyEquiv (barColimIsoHirschhorn X))
    have hW2 : W (hirschhornHocolimMap η) := hHom η hη
    have hW3 : W (φ.inv.app Y) := hShe (φ.inv.app Y)
      (iso_is_simplicialHomotopyEquiv ⟨(barColimIsoHirschhorn Y).inv, (barColimIsoHirschhorn Y).hom,
        (barColimIsoHirschhorn Y).hom_inv, (barColimIsoHirschhorn Y).inv_hom⟩)
    have hW : W ((fcomp (ssetColimFunctor C) Q).map η) := by
      rw [hnat]
      exact W_comp hW3 (W_comp hW2 hW1)
    exact hγ _ hW
  have h_qQ_iso : ∀ X : LC.cat.Obj, IsIso H (γ.map ((ssetColimFunctor C).map (q.app (Q.obj X)))) := by
    intro X
    have hγ_eq := functor_identifies_homotopic W W_id W_comp H γ hShe hγ (doubleBar_homotopic X)
    have hγ_eq' : H.comp (γ.map (barColimToHirschhorn X)) (γ.map (ssetColimMap (barReplacementMap (barAug X)))) =
        H.comp (γ.map (barColimToHirschhorn X)) (γ.map (ssetColimMap (barAug (barReplacement X)))) :=
      (γ.map_comp _ _).symm.trans (hγ_eq.trans (γ.map_comp _ _))
    have hφ_iso : IsIso H (γ.map (barColimToHirschhorn X)) :=
      hγ _ (hShe _ (iso_is_simplicialHomotopyEquiv (barColimIsoHirschhorn X)))
    have heq : γ.map (ssetColimMap (barReplacementMap (barAug X))) =
        γ.map (ssetColimMap (barAug (barReplacement X))) :=
      iso_cancel_left hφ_iso hγ_eq'
    have hiso : IsIso H (γ.map (ssetColimMap (barReplacementMap (barAug X)))) :=
      hFQ_inv (q.app X) (hq_W X)
    exact heq ▸ hiso
  have hderived_bar := left_deformation_iso_is_derived LC MC (ssetColimFunctor C) H γ Q q hq_W hFQ_inv h_qQ_iso
  let γφ : NatIso (fcomp γ (fcomp (ssetColimFunctor C) Q)) (fcomp γ (hirschhornHocolimFunctor C)) :=
    { hom := whiskerLeft γ φ.hom
      inv := whiskerLeft γ φ.inv
      inv_hom := fun X => by
        change H.comp (γ.map (φ.inv.app X)) (γ.map (φ.hom.app X)) = H.id _
        exact (γ.map_comp _ _).symm.trans ((congrArg γ.map (φ.inv_hom X)).trans (γ.map_id _))
      hom_inv := fun X => by
        change H.comp (γ.map (φ.hom.app X)) (γ.map (φ.inv.app X)) = H.id _
        exact (γ.map_comp _ _).symm.trans ((congrArg γ.map (φ.hom_inv X)).trans (γ.map_id _)) }
  have hε : vcomp (whiskerLeft γ (hirschhornToColimNat C)) γφ.hom =
      whiskerLeft γ (whiskerLeft (ssetColimFunctor C) q) := by
    apply natTrans_ext
    intro X
    change H.comp (γ.map (hirschhornToColim X)) (γ.map (barColimToHirschhorn X)) =
      γ.map (ssetColimMap (barAug X))
    exact (γ.map_comp _ _).symm.trans (congrArg γ.map (hirschhornToColim_comp_barColim X))
  exact totalLeftDerived_transport_iso LC MC (ssetColimFunctor C) γ
    (whiskerLeft γ (whiskerLeft (ssetColimFunctor C) q))
    (whiskerLeft γ (hirschhornToColimNat C)) γφ hε hderived_bar

/-! ### Part 4: Concrete Homotopy Invariance Instance (`Pi0HomotopicalSSet`) -/

private theorem pi0Map_homotopic {X Y : SSet} {f g : SSetMap X Y}
    (hfg : SimplicialHomotopic f g) : pi0Map f = pi0Map g := by
  rcases hfg with ⟨Hmap, h0, h1⟩
  funext q
  refine Quot.inductionOn q (fun x => ?_)
  apply Quot.sound
  let s0 : SimplexHom 1 0 := { toFun := fun _ => ⟨0, Nat.zero_lt_succ 0⟩, mono := fun _ => Nat.le_refl _ }
  let d1 : SimplexHom 0 1 := { toFun := fun _ => ⟨0, Nat.zero_lt_succ 1⟩, mono := fun _ => Nat.le_refl _ }
  let d0 : SimplexHom 0 1 := { toFun := fun _ => ⟨1, Nat.lt_succ_self 1⟩, mono := fun _ => Nat.le_refl _ }
  refine ⟨Hmap.app 1 (X.map s0 x, simplexId 1), ?_, ?_⟩
  · have hnat := Hmap.naturality d1 (X.map s0 x, simplexId 1)
    have hid : simplexComp s0 d1 = simplexId 0 :=
      simplexHom_ext (fun i => Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt)).symm)
    have hx : X.map d1 (X.map s0 x) = x :=
      (X.map_comp s0 d1 x).symm.trans ((congrArg (fun k => X.map k x) hid).trans (X.map_id 0 x))
    have hf : Hmap.app 0 (x, d1) = f.app 0 x :=
      congrArg (fun (k : SSetMap X Y) => k.app 0 x) h0
    exact hnat.symm.trans ((congrArg (fun w => Hmap.app 0 (w, d1)) hx).trans hf)
  · have hnat := Hmap.naturality d0 (X.map s0 x, simplexId 1)
    have hid : simplexComp s0 d0 = simplexId 0 :=
      simplexHom_ext (fun i => Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt)).symm)
    have hx : X.map d0 (X.map s0 x) = x :=
      (X.map_comp s0 d0 x).symm.trans ((congrArg (fun k => X.map k x) hid).trans (X.map_id 0 x))
    have hg : Hmap.app 0 (x, d0) = g.app 0 x :=
      congrArg (fun (k : SSetMap X Y) => k.app 0 x) h1
    exact hnat.symm.trans ((congrArg (fun w => Hmap.app 0 (w, d0)) hx).trans hg)

private theorem part4a_she_implies_pi0 {X Y : SSet} (f : SSetMap X Y)
    (hf : IsSimplicialHomotopyEquiv f) : Pi0HomotopicalSSet.W f := by
  rcases hf with ⟨g, hgf, hfg⟩
  have h1 := pi0Map_homotopic hgf
  have h2 := pi0Map_homotopic hfg
  have hcomp_gf : ∀ a : Pi0 X, pi0Map g (pi0Map f a) = a := fun a =>
    Quot.inductionOn a (fun x => congrFun h1 (Quot.mk (Pi0Rel X) x))
  have hcomp_fg : ∀ b : Pi0 Y, pi0Map f (pi0Map g b) = b := fun b =>
    Quot.inductionOn b (fun y => congrFun h2 (Quot.mk (Pi0Rel Y) y))
  exact ⟨fun a b h => by rw [← hcomp_gf a, ← hcomp_gf b, h], fun b => ⟨pi0Map g b, hcomp_fg b⟩⟩

private def ColimPi0Rel {C : Cat.{0}} (X : Functor C SSetCat)
    (a b : Σ α : C.Obj, Pi0 (X.obj α)) : Prop :=
  ∃ σ : C.Hom a.1 b.1, pi0Map (X.map σ) a.2 = b.2

private def ColimPi0 {C : Cat.{0}} (X : Functor C SSetCat) : Type :=
  Quot (ColimPi0Rel X)

private def constUnderSimplex {C : Cat.{0}} (α : C.Obj) (n : Nat) :
    NerveSimplex (opCat (UnderCat C α)) n where
  obj := fun _ => ⟨α, C.id α⟩
  arr := fun _ => ⟨C.id α, C.id_comp (C.id α)⟩
  arr_id := fun _ => rfl
  arr_comp := fun _ _ => Subtype.ext (C.id_comp (C.id α))

private def underEdgeObj {C : Cat.{0}} {α β : C.Obj} (u : C.Hom α β) :
    Nat → (UnderCat C α).Obj
  | 0 => ⟨β, u⟩
  | _ + 1 => ⟨α, C.id α⟩

private def underEdgeArr {C : Cat.{0}} {α β : C.Obj} (u : C.Hom α β) :
    ∀ (a b : Nat), a ≤ b → (UnderCat C α).Hom (underEdgeObj u b) (underEdgeObj u a)
  | 0, 0, _ => ⟨C.id β, C.id_comp u⟩
  | 0, _ + 1, _ => ⟨u, C.comp_id u⟩
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ + 1, _ + 1, _ => ⟨C.id α, C.id_comp (C.id α)⟩

private def underEdgeToId {C : Cat.{0}} {α β : C.Obj} (u : C.Hom α β) :
    NerveSimplex (opCat (UnderCat C α)) 1 where
  obj := fun i => underEdgeObj u i.val
  arr := fun {i j} hij => underEdgeArr u i.val j.val hij
  arr_id := fun i => by
    cases i.val <;> rfl
  arr_comp := fun {i j k} hij hjk => by
    generalize i.val = a at hij ⊢
    generalize j.val = b at hij hjk ⊢
    generalize k.val = c at hjk ⊢
    match a, b, c with
    | 0, 0, 0 => exact Subtype.ext (C.id_comp (C.id β))
    | 0, 0, _ + 1 => exact Subtype.ext (C.id_comp u)
    | 0, _ + 1, _ + 1 => exact Subtype.ext (C.comp_id u)
    | _ + 1, _ + 1, _ + 1 => exact Subtype.ext (C.id_comp (C.id α))
    | 0, _ + 1, 0 => exact absurd hjk (Nat.not_succ_le_zero _)
    | _ + 1, 0, _ => exact absurd hij (Nat.not_succ_le_zero _)
    | _ + 1, _ + 1, 0 => exact absurd hjk (Nat.not_succ_le_zero _)

private def pi0HocolimToColimPi0 {C : Cat.{0}} (X : Functor C SSetCat) :
    Pi0 (hirschhornHocolim X) → ColimPi0 X :=
  Quot.lift
    (Quot.lift (fun s => Quot.mk (ColimPi0Rel X) ⟨s.1, Quot.mk (Pi0Rel (X.obj s.1)) s.2.1⟩) (by
      intro a b ⟨σ, hx, _⟩
      have hrel : ColimPi0Rel X ⟨b.1, Quot.mk (Pi0Rel (X.obj b.1)) b.2.1⟩
          ⟨a.1, Quot.mk (Pi0Rel (X.obj a.1)) a.2.1⟩ :=
        ⟨σ, congrArg (Quot.mk (Pi0Rel (X.obj a.1))) hx.symm⟩
      exact (Quot.sound hrel).symm))
    (by
      intro x y ⟨e, h0, h1⟩
      refine Quot.inductionOn e (fun s => ?_) h0 h1
      intro h0 h1
      rw [← h0, ← h1]
      exact congrArg (fun w => Quot.mk (ColimPi0Rel X) ⟨s.1, w⟩)
        (Quot.sound ⟨s.2.1, rfl, rfl⟩))

private theorem hocolim_pi0_forget_under {C : Cat.{0}} (X : Functor C SSetCat)
    (α : C.Obj) (x : (X.obj α).obj 0) (τ : NerveSimplex (opCat (UnderCat C α)) 0) :
    Quot.mk (Pi0Rel (hirschhornHocolim X)) (Quot.mk (HirschhornRel X 0) ⟨α, x, τ⟩) =
    Quot.mk (Pi0Rel (hirschhornHocolim X))
      (Quot.mk (HirschhornRel X 0) ⟨α, x, constUnderSimplex α 0⟩) := by
  apply Quot.sound
  let s0 : SimplexHom 1 0 := { toFun := fun _ => ⟨0, Nat.zero_lt_succ 0⟩, mono := fun _ => Nat.le_refl _ }
  let d1 : SimplexHom 0 1 := { toFun := fun _ => ⟨0, Nat.zero_lt_succ 1⟩, mono := fun _ => Nat.le_refl _ }
  let d0 : SimplexHom 0 1 := { toFun := fun _ => ⟨1, Nat.lt_succ_self 1⟩, mono := fun _ => Nat.le_refl _ }
  refine ⟨Quot.mk (HirschhornRel X 1) ⟨α, (X.obj α).map s0 x, underEdgeToId (τ.obj ⟨0, Nat.zero_lt_succ 0⟩).2⟩, ?_, ?_⟩
  · have hid : simplexComp s0 d1 = simplexId 0 :=
      simplexHom_ext (fun i => Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt)).symm)
    have hx : (X.obj α).map d1 ((X.obj α).map s0 x) = x :=
      ((X.obj α).map_comp s0 d1 x).symm.trans
        ((congrArg (fun k => (X.obj α).map k x) hid).trans ((X.obj α).map_id 0 x))
    have hτ : nerveSimplexMap d1 (underEdgeToId (τ.obj ⟨0, Nat.zero_lt_succ 0⟩).2) = τ := by
      have hobj : (nerveSimplexMap d1 (underEdgeToId (τ.obj ⟨0, Nat.zero_lt_succ 0⟩).2)).obj = τ.obj := by
        funext i
        have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ :=
          Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
        rw [hi]; rfl
      apply nerveSimplex_ext hobj
      intro i j hij
      have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ :=
        Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
      have hj : j = ⟨0, Nat.zero_lt_succ 0⟩ :=
        Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt))
      cases hi; cases hj
      exact heq_of_eq (τ.arr_id ⟨0, Nat.zero_lt_succ 0⟩).symm
    change Quot.mk (HirschhornRel X 0)
      ⟨α, (X.obj α).map d1 ((X.obj α).map s0 x), nerveSimplexMap d1 _⟩ = _
    rw [hx, hτ]
  · have hid : simplexComp s0 d0 = simplexId 0 :=
      simplexHom_ext (fun i => Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt)).symm)
    have hx : (X.obj α).map d0 ((X.obj α).map s0 x) = x :=
      ((X.obj α).map_comp s0 d0 x).symm.trans
        ((congrArg (fun k => (X.obj α).map k x) hid).trans ((X.obj α).map_id 0 x))
    have hτ : nerveSimplexMap d0 (underEdgeToId (τ.obj ⟨0, Nat.zero_lt_succ 0⟩).2) =
        constUnderSimplex α 0 :=
      nerveSimplex_ext rfl (fun _ => HEq.rfl)
    change Quot.mk (HirschhornRel X 0)
      ⟨α, (X.obj α).map d0 ((X.obj α).map s0 x), nerveSimplexMap d0 _⟩ = _
    rw [hx, hτ]

private def colimPi0ToPi0Hocolim {C : Cat.{0}} (X : Functor C SSetCat) :
    ColimPi0 X → Pi0 (hirschhornHocolim X) :=
  Quot.lift (fun s =>
    Quot.lift (fun x =>
      Quot.mk (Pi0Rel (hirschhornHocolim X))
        (Quot.mk (HirschhornRel X 0) ⟨s.1, x, constUnderSimplex s.1 0⟩)) (by
      intro x y ⟨e, h0, h1⟩
      apply Quot.sound
      refine ⟨Quot.mk (HirschhornRel X 1) ⟨s.1, e, constUnderSimplex s.1 1⟩, ?_, ?_⟩
      · exact congrArg (fun w => Quot.mk (HirschhornRel X 0) ⟨s.1, w, constUnderSimplex s.1 0⟩) h0
      · exact congrArg (fun w => Quot.mk (HirschhornRel X 0) ⟨s.1, w, constUnderSimplex s.1 0⟩) h1) s.2) (by
    intro a b ⟨σ, hσ⟩
    cases a with | mk α qa =>
    cases b with | mk β qb =>
    dsimp only at σ hσ
    refine Quot.inductionOn qa (fun x => ?_) hσ
    intro hσ
    rw [← hσ]
    have hrel : Quot.mk (HirschhornRel X 0) ⟨β, (X.map σ).app 0 x, constUnderSimplex β 0⟩ =
        Quot.mk (HirschhornRel X 0) ⟨α, x, underOpPrecompSimplex σ (constUnderSimplex β 0)⟩ :=
      Quot.sound ⟨σ, rfl, rfl⟩
    change Quot.mk (Pi0Rel (hirschhornHocolim X))
        (Quot.mk (HirschhornRel X 0) ⟨α, x, constUnderSimplex α 0⟩) =
      Quot.mk (Pi0Rel (hirschhornHocolim X))
        (Quot.mk (HirschhornRel X 0) ⟨β, (X.map σ).app 0 x, constUnderSimplex β 0⟩)
    rw [hrel]
    exact (hocolim_pi0_forget_under X α x (underOpPrecompSimplex σ (constUnderSimplex β 0))).symm)

private theorem part4b_hocolim_preserves_pi0 (C : Cat.{0}) :
    IsHomotopical
      (LevelwiseHomotopical C IsPi0Equiv Pi0HomotopicalSSet.W_id Pi0HomotopicalSSet.W_comp)
      Pi0HomotopicalSSet
      (hirschhornHocolimFunctor C) := by
  intro X Y η hη
  have hΦΨ_X : ∀ a : ColimPi0 X, pi0HocolimToColimPi0 X (colimPi0ToPi0Hocolim X a) = a := fun a =>
    Quot.inductionOn a (fun s => by
      cases s with | mk α q =>
      exact Quot.inductionOn q (fun _ => rfl))
  have hΨΦ_X : ∀ a : Pi0 (hirschhornHocolim X), colimPi0ToPi0Hocolim X (pi0HocolimToColimPi0 X a) = a := fun a =>
    Quot.inductionOn a (fun q => Quot.inductionOn q (fun s =>
      (hocolim_pi0_forget_under X s.1 s.2.1 s.2.2).symm))
  have hΨΦ_Y : ∀ b : Pi0 (hirschhornHocolim Y), colimPi0ToPi0Hocolim Y (pi0HocolimToColimPi0 Y b) = b := fun b =>
    Quot.inductionOn b (fun q => Quot.inductionOn q (fun s =>
      (hocolim_pi0_forget_under Y s.1 s.2.1 s.2.2).symm))
  let colimMap : ColimPi0 X → ColimPi0 Y :=
    Quot.lift (fun s => Quot.mk (ColimPi0Rel Y) ⟨s.1, pi0Map (η.app s.1) s.2⟩) (by
      intro a b ⟨σ, hσ⟩
      apply Quot.sound
      refine ⟨σ, ?_⟩
      cases a with | mk α qa =>
      cases b with | mk β qb =>
      dsimp only at σ hσ
      refine Quot.inductionOn qa (fun x => ?_) hσ
      intro hσ
      rw [← hσ]
      have hnat := congrArg (fun (k : SSetMap (X.obj α) (Y.obj β)) => k.app 0 x) (η.naturality σ)
      exact congrArg (Quot.mk (Pi0Rel (Y.obj β))) hnat)
  let invLevel : ∀ α : C.Obj, Pi0 (Y.obj α) → Pi0 (X.obj α) :=
    fun α y => Classical.choose ((hη α).2 y)
  have hinv_right : ∀ (α : C.Obj) (y : Pi0 (Y.obj α)), pi0Map (η.app α) (invLevel α y) = y :=
    fun α y => Classical.choose_spec ((hη α).2 y)
  have hinv_left : ∀ (α : C.Obj) (x : Pi0 (X.obj α)), invLevel α (pi0Map (η.app α) x) = x :=
    fun α x => (hη α).1 _ _ (hinv_right α (pi0Map (η.app α) x))
  let colimInv : ColimPi0 Y → ColimPi0 X :=
    Quot.lift (fun s => Quot.mk (ColimPi0Rel X) ⟨s.1, invLevel s.1 s.2⟩) (by
      intro a b ⟨σ, hσ⟩
      apply Quot.sound
      refine ⟨σ, ?_⟩
      apply (hη b.1).1
      rw [hinv_right b.1 b.2, ← hσ]
      have hnat : pi0Map (η.app b.1) (pi0Map (X.map σ) (invLevel a.1 a.2)) =
          pi0Map (Y.map σ) (pi0Map (η.app a.1) (invLevel a.1 a.2)) := by
        refine Quot.inductionOn (invLevel a.1 a.2) (fun x => ?_)
        have hn := congrArg (fun (k : SSetMap (X.obj a.1) (Y.obj b.1)) => k.app 0 x) (η.naturality σ)
        exact congrArg (Quot.mk (Pi0Rel (Y.obj b.1))) hn.symm
      rw [hnat, hinv_right a.1 a.2])
  have hcolim_left : ∀ a : ColimPi0 X, colimInv (colimMap a) = a := fun a =>
    Quot.inductionOn a (fun s => congrArg (fun w => Quot.mk (ColimPi0Rel X) ⟨s.1, w⟩) (hinv_left s.1 s.2))
  have hcolim_right : ∀ b : ColimPi0 Y, colimMap (colimInv b) = b := fun b =>
    Quot.inductionOn b (fun s => congrArg (fun w => Quot.mk (ColimPi0Rel Y) ⟨s.1, w⟩) (hinv_right s.1 s.2))
  have hnat : ∀ a : Pi0 (hirschhornHocolim X),
      pi0HocolimToColimPi0 Y (pi0Map (hirschhornHocolimMap η) a) =
      colimMap (pi0HocolimToColimPi0 X a) := fun a =>
    Quot.inductionOn a (fun q => Quot.inductionOn q (fun _ => rfl))
  refine ⟨fun a b h => ?_, fun b => ?_⟩
  · change pi0Map (hirschhornHocolimMap η) a = pi0Map (hirschhornHocolimMap η) b at h
    have h1 : colimMap (pi0HocolimToColimPi0 X a) = colimMap (pi0HocolimToColimPi0 X b) := by
      rw [← hnat a, ← hnat b, h]
    have h2 : pi0HocolimToColimPi0 X a = pi0HocolimToColimPi0 X b := by
      rw [← hcolim_left (pi0HocolimToColimPi0 X a), ← hcolim_left (pi0HocolimToColimPi0 X b), h1]
    rw [← hΨΦ_X a, ← hΨΦ_X b, h2]
  · refine ⟨colimPi0ToPi0Hocolim X (colimInv (pi0HocolimToColimPi0 Y b)), ?_⟩
    change pi0Map (hirschhornHocolimMap η) _ = b
    rw [← hΨΦ_Y (pi0Map (hirschhornHocolimMap η) _), ← hΨΦ_Y b]
    congr 1
    rw [hnat, hΦΨ_X, hcolim_right]
    exact congrArg (pi0HocolimToColimPi0 Y) (hΨΦ_Y b)

/-! ### Part 5: Failure of Ordinary Colimit on the Pushout Span (`S¹` vs `Δ⁰`) -/

private inductive SpanObj : Type
  | mid
  | left
  | right

private def SpanHom : SpanObj → SpanObj → Type
  | .mid, _ => Unit
  | .left, .left => Unit
  | .right, .right => Unit
  | _, _ => Empty

private def spanCat : Cat.{0} where
  Obj := SpanObj
  Hom := SpanHom
  id := fun i => match i with | .mid => () | .left => () | .right => ()
  comp := fun {i j k} g f =>
    match i, j, k, g, f with
    | .mid, .mid, .mid, (), () => ()
    | .mid, .mid, .left, (), () => ()
    | .mid, .mid, .right, (), () => ()
    | .mid, .left, .left, (), () => ()
    | .mid, .right, .right, (), () => ()
    | .left, .left, .left, (), () => ()
    | .right, .right, .right, (), () => ()
    | .left, .mid, _, _, f => Empty.elim f
    | .left, .right, _, _, f => Empty.elim f
    | .right, .mid, _, _, f => Empty.elim f
    | .right, .left, _, _, f => Empty.elim f
    | .mid, .left, .mid, g, _ => Empty.elim g
    | .mid, .left, .right, g, _ => Empty.elim g
    | .mid, .right, .mid, g, _ => Empty.elim g
    | .mid, .right, .left, g, _ => Empty.elim g
    | .left, .left, .mid, g, _ => Empty.elim g
    | .left, .left, .right, g, _ => Empty.elim g
    | .right, .right, .mid, g, _ => Empty.elim g
    | .right, .right, .left, g, _ => Empty.elim g
  id_comp := fun {i j} f => by
    cases i <;> cases j <;> cases f <;> rfl
  comp_id := fun {i j} f => by
    cases i <;> cases j <;> cases f <;> rfl
  assoc := fun {w x y z} h g f => by
    cases w <;> cases x <;> cases y <;> cases z <;> cases f <;> cases g <;> cases h <;> rfl

private def constSSet (A : Type) : SSet where
  obj := fun _ => A
  map := fun _ a => a
  map_id := fun _ _ => rfl
  map_comp := fun _ _ _ => rfl

private def spanObjX : SpanObj → SSet
  | .mid => constSSet Bool
  | .left => constSSet Unit
  | .right => constSSet Unit

private def spanDiagX : Functor spanCat SSetCat where
  obj := spanObjX
  map := fun {i j} f =>
    match i, j, f with
    | .mid, .mid, _ => SSetCat.id (constSSet Bool)
    | .mid, .left, _ => { app := fun _ _ => (), naturality := fun _ _ => rfl }
    | .mid, .right, _ => { app := fun _ _ => (), naturality := fun _ _ => rfl }
    | .left, .left, _ => SSetCat.id (constSSet Unit)
    | .right, .right, _ => SSetCat.id (constSSet Unit)
    | .left, .mid, f => Empty.elim f
    | .left, .right, f => Empty.elim f
    | .right, .mid, f => Empty.elim f
    | .right, .left, f => Empty.elim f
  map_id := fun i => by cases i <;> rfl
  map_comp := fun {i j k} g f => by
    cases i <;> cases j <;> cases k <;> cases f <;> cases g <;> rfl

private def boolToSimplex1 : SSetMap (constSSet Bool) (stdSimplex 1) where
  app := fun _ b =>
    { toFun := fun _ => match b with | false => ⟨0, Nat.zero_lt_succ 1⟩ | true => ⟨1, Nat.lt_succ_self 1⟩
      mono := fun _ => Nat.le_refl _ }
  naturality := fun _ b => by cases b <;> rfl

private def spanObjY : SpanObj → SSet
  | .mid => constSSet Bool
  | .left => stdSimplex 1
  | .right => stdSimplex 1

private def spanDiagY : Functor spanCat SSetCat where
  obj := spanObjY
  map := fun {i j} f =>
    match i, j, f with
    | .mid, .mid, _ => SSetCat.id (constSSet Bool)
    | .mid, .left, _ => boolToSimplex1
    | .mid, .right, _ => boolToSimplex1
    | .left, .left, _ => SSetCat.id (stdSimplex 1)
    | .right, .right, _ => SSetCat.id (stdSimplex 1)
    | .left, .mid, f => Empty.elim f
    | .left, .right, f => Empty.elim f
    | .right, .mid, f => Empty.elim f
    | .right, .left, f => Empty.elim f
  map_id := fun i => by cases i <;> rfl
  map_comp := fun {i j k} g f => by
    cases i <;> cases j <;> cases k <;> cases f <;> cases g <;> rfl

private def spanCollapse : NatTrans spanDiagY spanDiagX where
  app := fun i =>
    match i with
    | .mid => SSetCat.id (constSSet Bool)
    | .left => { app := fun _ _ => (), naturality := fun _ _ => rfl }
    | .right => { app := fun _ _ => (), naturality := fun _ _ => rfl }
  naturality := fun {i j} f => by
    cases i <;> cases j <;> cases f <;> rfl

private theorem stdSimplex1_contractible :
    IsSimplicialHomotopyEquiv
      ({ app := fun _ _ => (), naturality := fun _ _ => rfl } :
        SSetMap (stdSimplex 1) (constSSet Unit)) := by
  refine ⟨{ app := fun _ _ => { toFun := fun _ => ⟨0, Nat.zero_lt_succ 1⟩, mono := fun _ => Nat.le_refl _ }
            naturality := fun _ _ => rfl }, ?_, ?_⟩
  · refine ⟨{ app := fun _ p => minSimplex1 p.1 p.2
              naturality := fun _ _ => rfl }, ?_, ?_⟩
    · apply ssetMap_ext
      intro _ u
      exact minSimplex1_zero u
    · apply ssetMap_ext
      intro _ u
      exact minSimplex1_one u
  · exact simplicialHomotopic_refl (SSetCat.id (constSSet Unit))

private def circleCocycle : (ssetColim spanDiagY).obj 1 → Bool :=
  Quot.lift (fun s =>
    match s with
    | ⟨.mid, _⟩ => false
    | ⟨.left, u⟩ => decide ((u.toFun ⟨0, Nat.zero_lt_succ 1⟩).val = 0 ∧
        (u.toFun ⟨1, Nat.lt_succ_self 1⟩).val = 1)
    | ⟨.right, _⟩ => false) (by
    intro a b ⟨σ, hσ⟩
    cases a with | mk i x =>
    cases b with | mk j y =>
    cases i <;> cases j <;> cases σ
    · rfl
    · dsimp only [spanDiagY] at hσ ⊢; rw [← hσ]; cases x <;> rfl
    · rfl
    · dsimp only [spanDiagY] at hσ ⊢; rw [← hσ]; rfl
    · rfl)

private def face2 : SimplexHom 1 2 where
  toFun := fun i => ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self 2)⟩
  mono := fun h => h

private def face1 : SimplexHom 1 2 where
  toFun := fun i => match i.val with | 0 => ⟨0, Nat.zero_lt_succ 2⟩ | _ + 1 => ⟨2, Nat.lt_succ_self 2⟩
  mono := fun {i j} hij => by
    generalize i.val = a at hij ⊢
    generalize j.val = b at hij ⊢
    match a, b with
    | 0, _ => exact Nat.zero_le _
    | _ + 1, 0 => exact absurd hij (Nat.not_succ_le_zero _)
    | _ + 1, _ + 1 => exact Nat.le_refl 2

private def face0 : SimplexHom 1 2 where
  toFun := fun i => ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
  mono := fun h => Nat.succ_le_succ h

private theorem circleCocycle_closed (t : (ssetColim spanDiagY).obj 2) :
    Bool.xor (circleCocycle ((ssetColim spanDiagY).map face2 t))
      (circleCocycle ((ssetColim spanDiagY).map face0 t)) =
    circleCocycle ((ssetColim spanDiagY).map face1 t) := by
  refine Quot.inductionOn t (fun s => ?_)
  cases s with | mk i x =>
  cases i
  · rfl
  · change Bool.xor
        (decide ((x.toFun ⟨0, Nat.zero_lt_succ 2⟩).val = 0 ∧ (x.toFun ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩).val = 1))
        (decide ((x.toFun ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩).val = 0 ∧ (x.toFun ⟨2, Nat.lt_succ_self 2⟩).val = 1)) =
      decide ((x.toFun ⟨0, Nat.zero_lt_succ 2⟩).val = 0 ∧ (x.toFun ⟨2, Nat.lt_succ_self 2⟩).val = 1)
    have h01 := x.mono (i := ⟨0, Nat.zero_lt_succ 2⟩) (j := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩) (Nat.zero_le 1)
    have h12 := x.mono (i := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩) (j := ⟨2, Nat.lt_succ_self 2⟩) (Nat.le_succ 1)
    cases h0 : x.toFun ⟨0, Nat.zero_lt_succ 2⟩ with | mk a ha =>
    cases h1 : x.toFun ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ with | mk b hb =>
    cases h2 : x.toFun ⟨2, Nat.lt_succ_self 2⟩ with | mk c hc =>
    rw [h0, h1] at h01
    rw [h1, h2] at h12
    dsimp only at h01 h12 ⊢
    match a, ha, b, hb, c, hc with
    | 0, _, 0, _, 0, _ => rfl
    | 0, _, 0, _, 1, _ => rfl
    | 0, _, 1, _, 1, _ => rfl
    | 1, _, 1, _, 1, _ => rfl
    | 0, _, 1, _, 0, _ => exact absurd h12 (Nat.not_succ_le_zero 0)
    | 1, _, 0, _, 0, _ => exact absurd h01 (Nat.not_succ_le_zero 0)
    | 1, _, 0, _, 1, _ => exact absurd h01 (Nat.not_succ_le_zero 0)
    | 1, _, 1, _, 0, _ => exact absurd h12 (Nat.not_succ_le_zero 0)
  · rfl

private theorem circleCocycle_degen (y : (ssetColim spanDiagY).obj 0) :
    circleCocycle ((ssetColim spanDiagY).map
      { toFun := fun _ => ⟨0, Nat.zero_lt_succ 0⟩, mono := fun _ => Nat.le_refl _ } y) = false := by
  refine Quot.inductionOn y (fun s => ?_)
  cases s with | mk i x =>
  cases i
  · rfl
  · change decide ((x.toFun ⟨0, Nat.zero_lt_succ 0⟩).val = 0 ∧
      (x.toFun ⟨0, Nat.zero_lt_succ 0⟩).val = 1) = false
    rcases x.toFun ⟨0, Nat.zero_lt_succ 0⟩ with ⟨a, ha⟩
    match a, ha with
    | 0, _ => rfl
    | 1, _ => rfl
  · rfl

private theorem colimX_subsingleton (n : Nat) (a b : (ssetColim spanDiagX).obj n) : a = b := by
  have h1 : ∀ z : (ssetColim spanDiagX).obj n,
      z = Quot.mk (ColimGen spanDiagX n) ⟨.left, ()⟩ := fun z =>
    Quot.inductionOn z (fun s => by
      cases s with | mk i x =>
      cases i
      · exact Quot.sound ⟨(), rfl⟩
      · cases x; rfl
      · cases x
        have h2 : Quot.mk (ColimGen spanDiagX n) ⟨.mid, false⟩ =
            Quot.mk (ColimGen spanDiagX n) ⟨.right, ()⟩ :=
          Quot.sound ⟨(), rfl⟩
        have h1' : Quot.mk (ColimGen spanDiagX n) ⟨.mid, false⟩ =
            Quot.mk (ColimGen spanDiagX n) ⟨.left, ()⟩ :=
          Quot.sound ⟨(), rfl⟩
        exact h2.symm.trans h1')
  exact (h1 a).trans (h1 b).symm

private theorem part5_colimit_not_homotopy_invariant :
    ∃ (Span : Cat.{0}) (X Y : Functor Span SSetCat) (p : NatTrans Y X),
      (∀ α : Span.Obj, IsSimplicialHomotopyEquiv (p.app α)) ∧
      ¬ IsSimplicialHomotopyEquiv (ssetColimMap p) := by
  refine ⟨spanCat, spanDiagX, spanDiagY, spanCollapse, ?_, ?_⟩
  · intro α
    cases α
    · exact ⟨SSetCat.id (constSSet Bool),
        simplicialHomotopic_refl (SSetCat.id (constSSet Bool)),
        simplicialHomotopic_refl (SSetCat.id (constSSet Bool))⟩
    · exact stdSimplex1_contractible
    · exact stdSimplex1_contractible
  · intro ⟨g, hgf, _⟩
    rcases hgf with ⟨Hmap, h0, h1⟩
    let s0_1 : SimplexHom 1 0 := { toFun := fun _ => ⟨0, Nat.zero_lt_succ 0⟩, mono := fun _ => Nat.le_refl _ }
    let d1_0 : SimplexHom 0 1 := { toFun := fun _ => ⟨0, Nat.zero_lt_succ 1⟩, mono := fun _ => Nat.le_refl _ }
    let d0_0 : SimplexHom 0 1 := { toFun := fun _ => ⟨1, Nat.lt_succ_self 1⟩, mono := fun _ => Nat.le_refl _ }
    let deg0 : SimplexHom 2 1 :=
      { toFun := fun i => match i.val with | 2 => ⟨1, Nat.lt_succ_self 1⟩ | _ => ⟨0, Nat.zero_lt_succ 1⟩
        mono := fun {i j} hij => by
          rcases i with ⟨a, ha⟩
          rcases j with ⟨b, hb⟩
          dsimp only at hij ⊢
          match a, ha, b, hb with
          | 0, _, _, _ => exact Nat.zero_le _
          | 1, _, _, _ => exact Nat.zero_le _
          | 2, _, 2, _ => exact Nat.le_refl 1
          | 2, _, 0, _ => exact absurd hij (Nat.not_succ_le_zero 1)
          | 2, _, 1, _ => exact absurd hij (fun h => Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ h)) }
    let deg1 : SimplexHom 2 1 :=
      { toFun := fun i => match i.val with | 0 => ⟨0, Nat.zero_lt_succ 1⟩ | _ + 1 => ⟨1, Nat.lt_succ_self 1⟩
        mono := fun {i j} hij => by
          generalize i.val = a at hij ⊢
          generalize j.val = b at hij ⊢
          match a, b with
          | 0, _ => exact Nat.zero_le _
          | _ + 1, 0 => exact absurd hij (Nat.not_succ_le_zero _)
          | _ + 1, _ + 1 => exact Nat.le_refl 1 }
    let hVert : (ssetColim spanDiagY).obj 0 → Bool :=
      fun v => circleCocycle (Hmap.app 1 ((ssetColim spanDiagY).map s0_1 v, simplexId 1))
    have hEdge : ∀ e : (ssetColim spanDiagY).obj 1,
        Bool.xor (hVert ((ssetColim spanDiagY).map d1_0 e)) (circleCocycle e) =
        hVert ((ssetColim spanDiagY).map d0_0 e) := by
      intro e
      let t1 := Hmap.app 2 ((ssetColim spanDiagY).map deg0 e, deg1)
      let t2 := Hmap.app 2 ((ssetColim spanDiagY).map deg1 e, deg0)
      have hc1 := circleCocycle_closed t1
      have hc2 := circleCocycle_closed t2
      have ht1_d2 : (ssetColim spanDiagY).map face2 t1 =
          Hmap.app 1 ((ssetColim spanDiagY).map s0_1 ((ssetColim spanDiagY).map d1_0 e), simplexId 1) := by
        refine (Hmap.naturality face2 ((ssetColim spanDiagY).map deg0 e, deg1)).symm.trans ?_
        have he1 : simplexComp deg0 face2 = simplexComp d1_0 s0_1 := by
          apply simplexHom_ext; intro i
          rcases i with ⟨v, hv⟩
          match v, hv with | 0, _ => rfl | 1, _ => rfl
        have hu1 : simplexComp deg1 face2 = simplexId 1 := by
          apply simplexHom_ext; intro i
          rcases i with ⟨v, hv⟩
          match v, hv with | 0, _ => rfl | 1, _ => rfl
        change Hmap.app 1 ((ssetColim spanDiagY).map face2 ((ssetColim spanDiagY).map deg0 e),
          simplexComp deg1 face2) = _
        rw [← (ssetColim spanDiagY).map_comp, he1, hu1, (ssetColim spanDiagY).map_comp]
      have ht1_d0 : (ssetColim spanDiagY).map face0 t1 = e := by
        refine (Hmap.naturality face0 ((ssetColim spanDiagY).map deg0 e, deg1)).symm.trans ?_
        have he1 : simplexComp deg0 face0 = simplexId 1 := by
          apply simplexHom_ext; intro i
          rcases i with ⟨v, hv⟩
          match v, hv with | 0, _ => rfl | 1, _ => rfl
        have hu1 : simplexComp deg1 face0 =
            { toFun := fun _ => ⟨1, Nat.lt_succ_self 1⟩, mono := fun _ => Nat.le_refl _ } := by
          apply simplexHom_ext; intro i
          rcases i with ⟨v, hv⟩
          match v, hv with | 0, _ => rfl | 1, _ => rfl
        change Hmap.app 1 ((ssetColim spanDiagY).map face0 ((ssetColim spanDiagY).map deg0 e),
          simplexComp deg1 face0) = e
        rw [← (ssetColim spanDiagY).map_comp, he1, hu1, (ssetColim spanDiagY).map_id]
        exact congrArg (fun (k : SSetMap (ssetColim spanDiagY) (ssetColim spanDiagY)) => k.app 1 e) h1
      have ht2_d0 : (ssetColim spanDiagY).map face0 t2 =
          Hmap.app 1 ((ssetColim spanDiagY).map s0_1 ((ssetColim spanDiagY).map d0_0 e), simplexId 1) := by
        refine (Hmap.naturality face0 ((ssetColim spanDiagY).map deg1 e, deg0)).symm.trans ?_
        have he2 : simplexComp deg1 face0 = simplexComp d0_0 s0_1 := by
          apply simplexHom_ext; intro i
          rcases i with ⟨v, hv⟩
          match v, hv with | 0, _ => rfl | 1, _ => rfl
        have hu2 : simplexComp deg0 face0 = simplexId 1 := by
          apply simplexHom_ext; intro i
          rcases i with ⟨v, hv⟩
          match v, hv with | 0, _ => rfl | 1, _ => rfl
        change Hmap.app 1 ((ssetColim spanDiagY).map face0 ((ssetColim spanDiagY).map deg1 e),
          simplexComp deg0 face0) = _
        rw [← (ssetColim spanDiagY).map_comp, he2, hu2, (ssetColim spanDiagY).map_comp]
      have ht2_d2 : circleCocycle ((ssetColim spanDiagY).map face2 t2) = false := by
        refine (congrArg circleCocycle (Hmap.naturality face2 ((ssetColim spanDiagY).map deg1 e, deg0)).symm).trans ?_
        have he2 : simplexComp deg1 face2 = simplexId 1 := by
          apply simplexHom_ext; intro i
          rcases i with ⟨v, hv⟩
          match v, hv with | 0, _ => rfl | 1, _ => rfl
        have hu2 : simplexComp deg0 face2 =
            { toFun := fun _ => ⟨0, Nat.zero_lt_succ 1⟩, mono := fun _ => Nat.le_refl _ } := by
          apply simplexHom_ext; intro i
          rcases i with ⟨v, hv⟩
          match v, hv with | 0, _ => rfl | 1, _ => rfl
        change circleCocycle (Hmap.app 1 ((ssetColim spanDiagY).map face2 ((ssetColim spanDiagY).map deg1 e),
          simplexComp deg0 face2)) = false
        rw [← (ssetColim spanDiagY).map_comp, he2, hu2, (ssetColim spanDiagY).map_id]
        have hbot := congrArg (fun (k : SSetMap (ssetColim spanDiagY) (ssetColim spanDiagY)) => k.app 1 e) h0
        change circleCocycle ((SSetCat.comp Hmap (prodEndpoint (ssetColim spanDiagY) ⟨0, Nat.zero_lt_succ 1⟩)).app 1 e) = false
        rw [hbot]
        change circleCocycle (g.app 1 ((ssetColimMap spanCollapse).app 1 e)) = false
        have hconst : (ssetColimMap spanCollapse).app 1 e =
            (ssetColim spanDiagX).map s0_1 ((ssetColimMap spanCollapse).app 0 ((ssetColim spanDiagY).map d1_0 e)) :=
          colimX_subsingleton 1 _ _
        rw [hconst, g.naturality s0_1]
        exact circleCocycle_degen _
      have hdiag : (ssetColim spanDiagY).map face1 t1 = (ssetColim spanDiagY).map face1 t2 := by
        refine (Hmap.naturality face1 ((ssetColim spanDiagY).map deg0 e, deg1)).symm.trans
          (Eq.trans ?_ (Hmap.naturality face1 ((ssetColim spanDiagY).map deg1 e, deg0)))
        have he1 : simplexComp deg0 face1 = simplexId 1 := by
          apply simplexHom_ext; intro i
          rcases i with ⟨v, hv⟩
          match v, hv with | 0, _ => rfl | 1, _ => rfl
        have he2 : simplexComp deg1 face1 = simplexId 1 := by
          apply simplexHom_ext; intro i
          rcases i with ⟨v, hv⟩
          match v, hv with | 0, _ => rfl | 1, _ => rfl
        change Hmap.app 1 ((ssetColim spanDiagY).map face1 ((ssetColim spanDiagY).map deg0 e),
            simplexComp deg1 face1) =
          Hmap.app 1 ((ssetColim spanDiagY).map face1 ((ssetColim spanDiagY).map deg1 e),
            simplexComp deg0 face1)
        rw [← (ssetColim spanDiagY).map_comp, ← (ssetColim spanDiagY).map_comp, he1, he2]
      rw [ht1_d2, ht1_d0] at hc1
      rw [ht2_d2, ht2_d0, Bool.false_xor] at hc2
      rw [hdiag] at hc1
      exact hc1.trans hc2.symm
    let eL : (ssetColim spanDiagY).obj 1 := Quot.mk (ColimGen spanDiagY 1) ⟨.left, simplexId 1⟩
    let eR : (ssetColim spanDiagY).obj 1 := Quot.mk (ColimGen spanDiagY 1) ⟨.right, simplexId 1⟩
    have hd1_eq : (ssetColim spanDiagY).map d1_0 eL = (ssetColim spanDiagY).map d1_0 eR := by
      have hL : Quot.mk (ColimGen spanDiagY 0) ⟨.mid, false⟩ = (ssetColim spanDiagY).map d1_0 eL :=
        Quot.sound ⟨(), simplexHom_ext (fun _ => rfl)⟩
      have hR : Quot.mk (ColimGen spanDiagY 0) ⟨.mid, false⟩ = (ssetColim spanDiagY).map d1_0 eR :=
        Quot.sound ⟨(), simplexHom_ext (fun _ => rfl)⟩
      exact hL.symm.trans hR
    have hd0_eq : (ssetColim spanDiagY).map d0_0 eL = (ssetColim spanDiagY).map d0_0 eR := by
      have hL : Quot.mk (ColimGen spanDiagY 0) ⟨.mid, true⟩ = (ssetColim spanDiagY).map d0_0 eL :=
        Quot.sound ⟨(), simplexHom_ext (fun _ => rfl)⟩
      have hR : Quot.mk (ColimGen spanDiagY 0) ⟨.mid, true⟩ = (ssetColim spanDiagY).map d0_0 eR :=
        Quot.sound ⟨(), simplexHom_ext (fun _ => rfl)⟩
      exact hL.symm.trans hR
    have hL := hEdge eL
    have hR := hEdge eR
    have hωL : circleCocycle eL = true := rfl
    have hωR : circleCocycle eR = false := rfl
    rw [hωL] at hL
    rw [hωR, ← hd1_eq, ← hd0_eq] at hR
    have hcontra : Bool.xor (hVert ((ssetColim spanDiagY).map d1_0 eL)) true =
        Bool.xor (hVert ((ssetColim spanDiagY).map d1_0 eL)) false :=
      hL.trans hR.symm
    cases hb : hVert ((ssetColim spanDiagY).map d1_0 eL) <;> rw [hb] at hcontra <;> cases hcontra

end OMA.S_mo_450693

theorem OMA.solution : type_of% @OMA.S_mo_450693.main :=
  ⟨OMA.S_mo_450693.part1_dwyer_spalinski,
   fun _ X => ⟨⟨OMA.S_mo_450693.barColimIsoHirschhorn X⟩,
     OMA.S_mo_450693.barAug_is_simplicialHomotopyEquiv X⟩,
   OMA.S_mo_450693.part3_hirschhorn_is_derived,
   ⟨OMA.S_mo_450693.part4a_she_implies_pi0, OMA.S_mo_450693.part4b_hocolim_preserves_pi0⟩,
   OMA.S_mo_450693.part5_colimit_not_homotopy_invariant⟩
