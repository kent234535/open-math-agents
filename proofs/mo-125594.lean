import OMAStatements.S_mo_125594

namespace OMA.S_mo_125594.Proof

open OMA.S_mo_125594

private theorem TotalHom.ext {D : SmallCat} {C : InternalCat D} {x y : Σ d : D.Obj, C.Obj0 d}
    {f g : TotalHom C x y} (hb : f.base = g.base) (hm : f.fib = g.fib) : f = g := by
  cases f
  cases g
  cases hb
  cases hm
  rfl

private theorem Sieve.ext {C : SmallCat} {c : C.Obj} {S R : Sieve C c}
    (h : ∀ {x} (f : C.Hom x c), S.mem f ↔ R.mem f) : S = R := by
  cases S with
  | mk m1 d1 =>
    cases R with
    | mk m2 d2 =>
      have hm : @m1 = @m2 := by
        funext x f
        exact propext (h f)
      cases hm
      rfl

private theorem pullback_covers_of_coveringLifting {D : SmallCat} {C : InternalCat D}
    {K : GrothendieckTopology D} {J : GrothendieckTopology (totalCat C)}
    (hCL : HasCoveringLifting C K J) (d : D.Obj) (c : C.Obj0 d) (S : Sieve D d)
    (hS : K.covers d S) : J.covers ⟨d, c⟩ (projPullbackSieve C c S) := by
  obtain ⟨R, hR, hsub⟩ := hCL d c S hS
  refine J.transitive R (projPullbackSieve C c S) hR ?_
  intro x h hh
  have htop : (projPullbackSieve C c S).pullback h = Sieve.top (totalCat C) x := by
    apply Sieve.ext
    intro y g
    constructor
    · intro _
      trivial
    · intro _
      exact S.downward g.base h.base (hsub h hh)
  rw [htop]
  exact J.top_mem x

private theorem map_cast_sigma {D : SmallCat} {C : InternalCat D} (P : Presheaf (totalCat C))
    {d' d : D.Obj} {c₁' c₂' : C.Obj0 d'} {c₁ c₂ : C.Obj0 d}
    (hx : c₁' = c₂') (hy : c₂ = c₁)
    (h : (totalCat C).Hom ⟨d', c₁'⟩ ⟨d, c₁⟩)
    (h' : (totalCat C).Hom ⟨d', c₂'⟩ ⟨d, c₂⟩)
    (hb : h.base = h'.base) (hm : h.fib = h'.fib) (a : P.val ⟨d, c₂⟩) :
    (hx ▸ P.map h (hy ▸ a) : P.val ⟨d', c₂'⟩) = P.map h' a := by
  cases hx
  cases hy
  have heq : h = h' := TotalHom.ext hb hm
  rw [heq]

private theorem map_cast_sigma_left {D : SmallCat} {C : InternalCat D} (P : Presheaf (totalCat C))
    {d' d : D.Obj} {c₁' c₂' : C.Obj0 d'} {c : C.Obj0 d}
    (hx : c₁' = c₂')
    (h : (totalCat C).Hom ⟨d', c₁'⟩ ⟨d, c⟩)
    (h' : (totalCat C).Hom ⟨d', c₂'⟩ ⟨d, c⟩)
    (hb : h.base = h'.base) (hm : h.fib = h'.fib) (a : P.val ⟨d, c⟩) :
    (hx ▸ P.map h a : P.val ⟨d', c₂'⟩) = P.map h' a :=
  map_cast_sigma P hx rfl h h' hb hm a

private def toInternal {D : SmallCat} {C : InternalCat D}
    (P : Presheaf (totalCat C)) : InternalPresheaf C where
  val := fun d c => P.val ⟨d, c⟩
  resBase := fun {_ _} u {_} x => P.map (cartesianLift C u _) x
  resVert := fun {_} α x => P.map (verticalMor C α) x
  resBase_id := fun {d} {c} x => by
    have h := map_cast_sigma_left P (C.actObj_id c)
      (cartesianLift C (D.id d) c) ((totalCat C).id ⟨d, c⟩) rfl
      (by simp [cartesianLift, totalCat, C.actObj_id]) x
    exact h.trans (P.map_id (x := (⟨d, c⟩ : (totalCat C).Obj)) x)
  resBase_comp := fun {d'' d' d} u v {c} x => by
    have hmc :
        P.map ((totalCat C).comp (cartesianLift C u (C.actObj v c)) (cartesianLift C v c)) x =
        P.map (cartesianLift C u (C.actObj v c)) (P.map (cartesianLift C v c) x) :=
      P.map_comp (cartesianLift C u (C.actObj v c)) (cartesianLift C v c) x
    rw [← hmc]
    exact map_cast_sigma_left P (C.actObj_comp u v c)
      (cartesianLift C (D.comp u v) c)
      ((totalCat C).comp (cartesianLift C u (C.actObj v c)) (cartesianLift C v c))
      rfl
      (by
        dsimp [cartesianLift, totalCat]
        have h1 : C.actMor u (C.idMor (C.actObj v c)) = C.idMor (C.actObj u (C.actObj v c)) :=
          C.actMor_idMor u (C.actObj v c)
        have h2 :
            C.compMor (C.idMor (C.actObj u (C.actObj v c))) (C.actMor u (C.idMor (C.actObj v c)))
              (by rw [C.cod_idMor, C.dom_actMor, C.dom_idMor]) =
            C.compMor (C.idMor (C.dom (C.idMor (C.actObj u (C.actObj v c)))))
              (C.idMor (C.actObj u (C.actObj v c)))
              (C.cod_idMor (C.dom (C.idMor (C.actObj u (C.actObj v c))))) := by
          simp [h1, C.dom_idMor]
        rw [h2, C.idMor_compMor, C.actObj_comp]) x
  resVert_id := fun {d} c x => by
    have h := map_cast_sigma P (C.dom_idMor c) (C.cod_idMor c).symm
      (verticalMor C (C.idMor c)) ((totalCat C).id ⟨d, c⟩) rfl rfl x
    exact h.trans (P.map_id (x := (⟨d, c⟩ : (totalCat C).Obj)) x)
  resVert_comp := fun {d} α β h x => by
    let vβ : (totalCat C).Hom ⟨d, C.cod α⟩ ⟨d, C.cod β⟩ :=
      { base := D.id d
        fib := β
        dom_eq := h.symm
        cod_eq := (C.actObj_id (C.cod β)).symm }
    have hstep :
        P.map (verticalMor C α) (h.symm ▸ P.map (verticalMor C β) x) =
        P.map ((totalCat C).comp (verticalMor C α) vβ) x := by
      have h1 : h.symm ▸ P.map (verticalMor C β) x = P.map vβ x :=
        map_cast_sigma_left P h.symm (verticalMor C β) vβ rfl rfl x
      rw [h1]
      exact (P.map_comp (verticalMor C α) vβ x).symm
    rw [hstep]
    exact map_cast_sigma P (C.dom_compMor α β h) (C.cod_compMor α β h).symm
      (verticalMor C (C.compMor α β h))
      ((totalCat C).comp (verticalMor C α) vβ)
      (D.id_comp (D.id d)).symm
      (by
        dsimp [verticalMor, totalCat, vβ]
        simp [C.actMor_id]) x
  resBase_resVert := fun {d' d} u α x => by
    let vαu : (totalCat C).Hom ⟨d', C.actObj u (C.dom α)⟩ ⟨d', C.actObj u (C.cod α)⟩ :=
      { base := D.id d'
        fib := C.actMor u α
        dom_eq := C.dom_actMor u α
        cod_eq := by rw [C.cod_actMor, C.actObj_id] }
    have hL :
        (C.dom_actMor u α ▸
          P.map (verticalMor C (C.actMor u α))
            ((C.cod_actMor u α).symm ▸ P.map (cartesianLift C u (C.cod α)) x) :
          P.val ⟨d', C.actObj u (C.dom α)⟩) =
        P.map ((totalCat C).comp vαu (cartesianLift C u (C.cod α))) x := by
      have h1 := map_cast_sigma P (C.dom_actMor u α) (C.cod_actMor u α).symm
        (verticalMor C (C.actMor u α)) vαu rfl rfl (P.map (cartesianLift C u (C.cod α)) x)
      exact h1.trans (P.map_comp vαu (cartesianLift C u (C.cod α)) x).symm
    have hR :
        P.map (cartesianLift C u (C.dom α)) (P.map (verticalMor C α) x) =
        P.map ((totalCat C).comp (cartesianLift C u (C.dom α)) (verticalMor C α)) x :=
      (P.map_comp (cartesianLift C u (C.dom α)) (verticalMor C α) x).symm
    rw [hL, hR]
    congr 1
    apply TotalHom.ext
    · dsimp [cartesianLift, verticalMor, totalCat, vαu]
      rw [D.id_comp, D.comp_id]
    · dsimp [cartesianLift, verticalMor, totalCat, vαu]
      have h1 :
          C.compMor (C.actMor u α) (C.actMor (D.id d') (C.idMor (C.actObj u (C.cod α))))
            (by rw [C.cod_actMor, C.dom_actMor, C.dom_idMor, C.actObj_id]) =
          C.compMor (C.actMor u α) (C.idMor (C.cod (C.actMor u α)))
            (C.dom_idMor (C.cod (C.actMor u α))).symm := by
        simp [C.actMor_id, C.cod_actMor]
      have h2 :
          C.compMor (C.idMor (C.actObj u (C.dom α))) (C.actMor u α)
            (by rw [C.cod_idMor, C.dom_actMor]) =
          C.compMor (C.idMor (C.dom (C.actMor u α))) (C.actMor u α)
            (C.cod_idMor (C.dom (C.actMor u α))) := by
        simp [C.dom_actMor]
      rw [h1, h2, C.compMor_idMor, C.idMor_compMor]

private theorem toInternal_action_eq_map {D : SmallCat} {C : InternalCat D}
    (P : Presheaf (totalCat C)) {x y : (totalCat C).Obj}
    (h : (totalCat C).Hom x y) (a : P.val y) :
    (h.dom_eq ▸ (toInternal P).resVert h.fib
      (h.cod_eq.symm ▸ (toInternal P).resBase h.base a) : (toInternal P).val x.1 x.2) =
    P.map h a := by
  cases x with
  | mk d' c' =>
    cases y with
    | mk d c =>
      cases h with
      | mk b m hd hc =>
        dsimp [toInternal]
        let vm : (totalCat C).Hom ⟨d', c'⟩ ⟨d', C.actObj b c⟩ :=
          { base := D.id d'
            fib := m
            dom_eq := hd
            cod_eq := by rw [hc, C.actObj_id] }
        have hstep := map_cast_sigma P hd hc.symm
          (verticalMor C m) vm rfl rfl (P.map (cartesianLift C b c) a)
        have hmc : P.map vm (P.map (cartesianLift C b c) a) =
            P.map ((totalCat C).comp vm (cartesianLift C b c)) a :=
          (P.map_comp vm (cartesianLift C b c) a).symm
        rw [hstep, hmc]
        congr 1
        apply TotalHom.ext
        · dsimp [cartesianLift, totalCat, vm]
          exact D.id_comp b
        · dsimp [cartesianLift, totalCat, vm]
          have h1 :
              C.compMor m (C.actMor (D.id d') (C.idMor (C.actObj b c)))
                (by rw [hc, C.dom_actMor, C.dom_idMor, C.actObj_id]) =
              C.compMor m (C.idMor (C.cod m)) (C.dom_idMor (C.cod m)).symm := by
            simp [C.actMor_id, hc]
          rw [h1, C.compMor_idMor]

private theorem eq_rec_comp {α : Type} {P : α → Type} {a b c : α}
    (h1 : a = b) (h2 : b = c) (x : P a) :
    (h2 ▸ (h1 ▸ x) : P c) = ((h1.trans h2) ▸ x : P c) := by
  cases h1
  cases h2
  rfl

private theorem resBase_cast {D : SmallCat} {C : InternalCat D} (Q : InternalPresheaf C)
    {d' d : D.Obj} (u : D.Hom d' d) {c1 c2 : C.Obj0 d} (h : c1 = c2) (x : Q.val d c1) :
    Q.resBase u (h ▸ x) = congrArg (C.actObj u) h ▸ Q.resBase u x := by
  cases h
  rfl

private def fromInternal {D : SmallCat} {C : InternalCat D}
    (Q : InternalPresheaf C) : Presheaf (totalCat C) where
  val := fun x => Q.val x.1 x.2
  map := fun h a => h.dom_eq ▸ Q.resVert h.fib (h.cod_eq.symm ▸ Q.resBase h.base a)
  map_id := fun {x} a => by
    cases x with
    | mk d c =>
      dsimp [totalCat]
      have h1 :
          ((by rw [C.cod_idMor, C.actObj_id] : C.cod (C.idMor c) = C.actObj (D.id d) c).symm ▸
            Q.resBase (D.id d) a : Q.val d (C.cod (C.idMor c))) =
          ((C.cod_idMor c).symm ▸ a : Q.val d (C.cod (C.idMor c))) := by
        have hb := Q.resBase_id a
        have hstep := eq_rec_comp (P := Q.val d) (C.actObj_id c) (C.cod_idMor c).symm
          (Q.resBase (D.id d) a)
        rw [hb] at hstep
        exact hstep.symm
      rw [h1, Q.resVert_id]
  map_comp := fun {x y z} f g a => by
    cases x with
    | mk d'' c'' =>
      cases y with
      | mk d' c' =>
        cases z with
        | mk d c =>
          cases f with
          | mk bf mf hdf hcf =>
            cases g with
            | mk bg mg hdg hcg =>
              dsimp only [totalCat] at bf mf hdf hcf bg mg hdg hcg a ⊢
              have hmid : C.cod mf = C.dom (C.actMor bf mg) := by
                rw [hcf, C.dom_actMor, hdg]
              have hbase :
                  ((by rw [C.cod_compMor, C.cod_actMor, hcg, C.actObj_comp] :
                      C.cod (C.compMor mf (C.actMor bf mg) hmid) =
                      C.actObj (D.comp bf bg) c).symm ▸
                    Q.resBase (D.comp bf bg) a) =
                  ((C.cod_compMor mf (C.actMor bf mg) hmid).symm ▸
                    ((C.cod_actMor bf mg).symm ▸
                      Q.resBase bf (hcg.symm ▸ Q.resBase bg a))) := by
                have hbc :
                    C.actObj_comp bf bg c ▸ Q.resBase (D.comp bf bg) a =
                      Q.resBase bf (Q.resBase bg a) := Q.resBase_comp bf bg a
                have hnat :
                    Q.resBase bf (hcg.symm ▸ Q.resBase bg a) =
                      ((congrArg (C.actObj bf) hcg).symm ▸
                        Q.resBase bf (Q.resBase bg a)) := by
                  generalize hcg_eq : C.cod mg = c1 at hcg ⊢
                  cases hcg
                  rfl
                rw [hnat, ← hbc, eq_rec_comp, eq_rec_comp, eq_rec_comp]
              rw [hbase]
              have hvcomp := Q.resVert_comp mf (C.actMor bf mg) hmid
                ((C.cod_actMor bf mg).symm ▸ Q.resBase bf (hcg.symm ▸ Q.resBase bg a))
              have hdom :
                  ((by rw [C.dom_compMor, hdf] :
                      C.dom (C.compMor mf (C.actMor bf mg) hmid) = c'') ▸
                    Q.resVert (C.compMor mf (C.actMor bf mg) hmid)
                      ((C.cod_compMor mf (C.actMor bf mg) hmid).symm ▸
                        ((C.cod_actMor bf mg).symm ▸
                          Q.resBase bf (hcg.symm ▸ Q.resBase bg a)))) =
                  (hdf ▸ Q.resVert mf
                    (hmid.symm ▸
                      Q.resVert (C.actMor bf mg)
                        ((C.cod_actMor bf mg).symm ▸
                          Q.resBase bf (hcg.symm ▸ Q.resBase bg a)))) := by
                have h1 := eq_rec_comp (P := Q.val d'')
                  (C.dom_compMor mf (C.actMor bf mg) hmid) hdf
                  (Q.resVert (C.compMor mf (C.actMor bf mg) hmid)
                    ((C.cod_compMor mf (C.actMor bf mg) hmid).symm ▸
                      ((C.cod_actMor bf mg).symm ▸
                        Q.resBase bf (hcg.symm ▸ Q.resBase bg a))))
                rw [hvcomp] at h1
                exact h1.symm
              rw [hdom]
              congr 1
              have hbv := Q.resBase_resVert bf mg (hcg.symm ▸ Q.resBase bg a)
              have hnat2 :
                  Q.resBase bf (hdg ▸ Q.resVert mg (hcg.symm ▸ Q.resBase bg a)) =
                    (congrArg (C.actObj bf) hdg ▸
                      Q.resBase bf (Q.resVert mg (hcg.symm ▸ Q.resBase bg a))) :=
                resBase_cast Q bf hdg (Q.resVert mg (hcg.symm ▸ Q.resBase bg a))
              rw [hnat2, ← hbv, eq_rec_comp, eq_rec_comp]

private theorem presheaf_ext {E : SmallCat} {P Q : Presheaf E}
    (hval : P.val = Q.val)
    (hmap : ∀ {x y : E.Obj} (h : E.Hom x y) (a : P.val y),
      congrFun hval x ▸ P.map h a = Q.map h (congrFun hval y ▸ a)) : P = Q := by
  cases P
  cases Q
  dsimp only at hval hmap
  cases hval
  congr
  funext x y h a
  exact hmap h a

private theorem internalPresheaf_ext {D : SmallCat} {C : InternalCat D}
    {P Q : InternalPresheaf C} (hval : P.val = Q.val)
    (hrb : ∀ {d' d : D.Obj} (u : D.Hom d' d) {c : C.Obj0 d} (x : P.val d c),
      congrFun (congrFun hval d') (C.actObj u c) ▸ P.resBase u x =
        Q.resBase u (congrFun (congrFun hval d) c ▸ x))
    (hrv : ∀ {d : D.Obj} (α : C.Mor1 d) (x : P.val d (C.cod α)),
      congrFun (congrFun hval d) (C.dom α) ▸ P.resVert α x =
        Q.resVert α (congrFun (congrFun hval d) (C.cod α) ▸ x)) : P = Q := by
  cases P
  cases Q
  dsimp only at hval hrb hrv
  cases hval
  congr
  · funext d' d u c x
    exact hrb u x
  · funext d α x
    exact hrv α x

private theorem fromInternal_toInternal {D : SmallCat} {C : InternalCat D}
    (P : Presheaf (totalCat C)) : fromInternal (toInternal P) = P := by
  refine presheaf_ext (funext fun ⟨_, _⟩ => rfl) ?_
  intro x y h a
  cases x
  cases y
  exact toInternal_action_eq_map P h a

private theorem toInternal_fromInternal {D : SmallCat} {C : InternalCat D}
    (Q : InternalPresheaf C) : toInternal (fromInternal Q) = Q := by
  refine internalPresheaf_ext rfl ?_ ?_
  · intro d' d u c x
    dsimp [toInternal, fromInternal, cartesianLift]
    exact Q.resVert_id (C.actObj u c) (Q.resBase u x)
  · intro d α x
    dsimp [toInternal, fromInternal, verticalMor]
    have h1 :
        ((C.actObj_id (C.cod α)).symm.symm ▸ Q.resBase (D.id d) x : Q.val d (C.cod α)) = x :=
      Q.resBase_id x
    rw [h1]

private theorem isSheaf_iff_internal {D : SmallCat} {C : InternalCat D}
    {K : GrothendieckTopology D} {J : GrothendieckTopology (totalCat C)}
    (hCL : HasCoveringLifting C K J) (P : Presheaf (totalCat C)) :
    IsSheaf J P ↔ (IsBaseCartesianSheaf K (toInternal P) ∧ IsInternalSheaf J (toInternal P)) := by
  have hInt : IsSheaf J P ↔ IsInternalSheaf J (toInternal P) := by
    constructor
    · intro hSh d c R hR fam hcompat
      have hcompat' :
          ∀ {x y : (totalCat C).Obj} (g : (totalCat C).Hom x y)
            (h : (totalCat C).Hom y ⟨d, c⟩) (hh : R.mem h),
            P.map g (fam h hh) = fam ((totalCat C).comp g h) (R.downward g h hh) := by
        intro x y g h hh
        rw [← toInternal_action_eq_map P g (fam h hh)]
        exact hcompat g h hh
      obtain ⟨a, ha, huniq⟩ := hSh ⟨d, c⟩ R hR fam hcompat'
      refine ⟨a, ?_, ?_⟩
      · intro x h hh
        rw [toInternal_action_eq_map P h a]
        exact ha h hh
      · intro b hb
        refine huniq b ?_
        intro x h hh
        rw [← toInternal_action_eq_map P h b]
        exact hb h hh
    · intro hISh x R hR fam hcompat
      cases x with
      | mk d c =>
        have hcompat' :
            ∀ {x y : (totalCat C).Obj} (g : (totalCat C).Hom x y)
              (h : (totalCat C).Hom y ⟨d, c⟩) (hh : R.mem h),
              (g.dom_eq ▸ (toInternal P).resVert g.fib
                (g.cod_eq.symm ▸ (toInternal P).resBase g.base (fam h hh)) :
                (toInternal P).val x.1 x.2) =
                fam ((totalCat C).comp g h) (R.downward g h hh) := by
          intro x y g h hh
          exact (toInternal_action_eq_map P g (fam h hh)).trans (hcompat g h hh)
        obtain ⟨a, ha, huniq⟩ := hISh d c R hR fam hcompat'
        refine ⟨a, ?_, ?_⟩
        · intro x h hh
          exact (toInternal_action_eq_map P h a).symm.trans (ha h hh)
        · intro b hb
          refine huniq b ?_
          intro x h hh
          exact (toInternal_action_eq_map P h b).trans (hb h hh)
  constructor
  · intro hSh
    refine ⟨?_, hInt.mp hSh⟩
    intro d c S hS fam hcompat
    have hcov := pullback_covers_of_coveringLifting hCL d c S hS
    exact hInt.mp hSh d c (projPullbackSieve C c S) hcov fam hcompat
  · intro h
    exact hInt.mpr h.2

end OMA.S_mo_125594.Proof

theorem OMA.solution : type_of% @OMA.S_mo_125594.main := by
  intro D K C J hCL
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact OMA.S_mo_125594.Proof.pullback_covers_of_coveringLifting hCL
  · intro d' d u c R hR
    exact J.pullback_stable R (OMA.S_mo_125594.cartesianLift C u c) hR
  · intro d α R hR
    exact J.pullback_stable R (OMA.S_mo_125594.verticalMor C α) hR
  · refine ⟨OMA.S_mo_125594.Proof.toInternal, OMA.S_mo_125594.Proof.fromInternal,
      OMA.S_mo_125594.Proof.fromInternal_toInternal,
      OMA.S_mo_125594.Proof.toInternal_fromInternal,
      OMA.S_mo_125594.Proof.isSheaf_iff_internal hCL⟩
