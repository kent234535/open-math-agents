import OMAStatements.S_mo_485264

open OMA.S_mo_485264

private theorem trans_act_self {G : GroupData} (E : PrincipalBundle G)
    (x : E.Carrier) (g : G.Carrier)
    (h : proj E.toRightGSet x = proj E.toRightGSet (E.act x g)) :
    E.trans x (E.act x g) h = g := by
  apply E.act_free x
  exact E.act_trans x (E.act x g) h

private theorem trans_act_right {G : GroupData} (E : PrincipalBundle G)
    (x y : E.Carrier) (g : G.Carrier)
    (h1 : proj E.toRightGSet x = proj E.toRightGSet y)
    (h2 : proj E.toRightGSet x = proj E.toRightGSet (E.act y g)) :
    E.trans x (E.act y g) h2 = G.mul (E.trans x y h1) g := by
  apply E.act_free x
  rw [E.act_trans, ← E.act_mul, E.act_trans]

private theorem inducedToTotal_act {H G : GroupData} {φ : GroupHomData H G}
    {E_H : RightGSet H} {E_G : RightGSet G}
    (j : EquivMap φ E_H E_G) (x : InducedCarrier φ E_H) (g : G.Carrier) :
    inducedToTotal j (inducedAct φ E_H x g) = E_G.act (inducedToTotal j x) g := by
  induction x using Quot.ind with
  | _ p =>
    change E_G.act (j.toFun p.1) (G.mul p.2 g) = E_G.act (E_G.act (j.toFun p.1) p.2) g
    rw [E_G.act_mul]

private theorem inducedToBase_act {H G : GroupData} (φ : GroupHomData H G)
    (E_H : RightGSet H) (x : InducedCarrier φ E_H) (g : G.Carrier) :
    inducedToBase φ E_H (inducedAct φ E_H x g) = inducedToBase φ E_H x := by
  induction x using Quot.ind with
  | _ p => rfl

private theorem baseMap_inducedToBase {H G : GroupData} {φ : GroupHomData H G}
    {E_H : RightGSet H} {E_G : RightGSet G}
    (j : EquivMap φ E_H E_G) (x : InducedCarrier φ E_H) :
    baseMap j (inducedToBase φ E_H x) = proj E_G (inducedToTotal j x) := by
  induction x using Quot.ind with
  | _ p =>
    change proj E_G (j.toFun p.1) = proj E_G (E_G.act (j.toFun p.1) p.2)
    apply Quot.sound
    exact ⟨p.2, rfl⟩

private theorem pullbackCarrier_ext {H G : GroupData} {φ : GroupHomData H G}
    {E_H : RightGSet H} {E_G : RightGSet G}
    {j : EquivMap φ E_H E_G} {x y : PullbackCarrier j}
    (hb : x.base = y.base) (ht : x.total = y.total) : x = y := by
  cases x with
  | mk xb xt _ =>
    cases y with
    | mk yb yt _ =>
      dsimp only at hb ht
      subst hb
      subst ht
      rfl

private def inducedToPullback {H G : GroupData} {φ : GroupHomData H G}
    {E_H : PrincipalBundle H} {E_G : PrincipalBundle G}
    (j : EquivMap φ E_H.toRightGSet E_G.toRightGSet) :
    EquivMap (idHom G) (InducedRightGSet φ E_H.toRightGSet) (PullbackRightGSet j) where
  toFun := fun x =>
    { base := inducedToBase φ E_H.toRightGSet x
      total := inducedToTotal j x
      compat := baseMap_inducedToBase j x }
  map_act := fun x g =>
    pullbackCarrier_ext
      (inducedToBase_act φ E_H.toRightGSet x g)
      (inducedToTotal_act j x g)

private theorem sigma_fn_eq {α γ δ : Type} {p : γ → α}
    {a1 a2 : α}
    {f1 : (e : γ) → a1 = p e → δ}
    {f2 : (e : γ) → a2 = p e → δ}
    (ha : a1 = a2)
    (hf : ∀ e h1 h2, f1 e h1 = f2 e h2) :
    (⟨a1, f1⟩ : Sigma (fun a : α => (e : γ) → a = p e → δ)) = ⟨a2, f2⟩ := by
  subst ha
  congr 1
  funext e h1
  exact hf e h1 h1

private def liftFiber {H G : GroupData} {φ : GroupHomData H G}
    {E_H : PrincipalBundle H} {E_G : PrincipalBundle G}
    (j : EquivMap φ E_H.toRightGSet E_G.toRightGSet)
    (b : BaseSpace E_H.toRightGSet) :
    Sigma (fun b0 : BaseSpace E_G.toRightGSet =>
      (e : E_G.Carrier) → b0 = proj E_G.toRightGSet e → InducedCarrier φ E_H.toRightGSet) :=
  Quot.lift
    (fun e_h =>
      ⟨proj E_G.toRightGSet (j.toFun e_h),
       fun e_g h => Quot.mk (BalancedRel φ E_H.toRightGSet) (e_h, E_G.trans (j.toFun e_h) e_g h)⟩)
    (by
      intro a c hac
      cases hac with
      | intro h hh =>
        subst hh
        apply sigma_fn_eq (p := proj E_G.toRightGSet)
        · rw [j.map_act]
          apply Quot.sound
          exact ⟨φ.toFun h, rfl⟩
        · intro e_g ha hc
          apply Quot.sound
          refine ⟨h, rfl, ?_⟩
          apply E_G.act_free (j.toFun a)
          rw [E_G.act_trans, ← E_G.act_mul, ← j.map_act, E_G.act_trans])
    b

private theorem liftFiber_fst {H G : GroupData} {φ : GroupHomData H G}
    {E_H : PrincipalBundle H} {E_G : PrincipalBundle G}
    (j : EquivMap φ E_H.toRightGSet E_G.toRightGSet)
    (b : BaseSpace E_H.toRightGSet) :
    (liftFiber j b).1 = baseMap j b := by
  induction b using Quot.ind with
  | _ e_h => rfl

private def pullbackLift {H G : GroupData} {φ : GroupHomData H G}
    {E_H : PrincipalBundle H} {E_G : PrincipalBundle G}
    (j : EquivMap φ E_H.toRightGSet E_G.toRightGSet)
    (b : BaseSpace E_H.toRightGSet) (e : E_G.Carrier)
    (h : baseMap j b = proj E_G.toRightGSet e) :
    InducedCarrier φ E_H.toRightGSet :=
  (liftFiber j b).2 e ((liftFiber_fst j b).trans h)

private theorem pullbackLift_congr {H G : GroupData} {φ : GroupHomData H G}
    {E_H : PrincipalBundle H} {E_G : PrincipalBundle G}
    (j : EquivMap φ E_H.toRightGSet E_G.toRightGSet)
    {b1 b2 : BaseSpace E_H.toRightGSet} {e1 e2 : E_G.Carrier}
    (hb : b1 = b2) (he : e1 = e2)
    (h1 : baseMap j b1 = proj E_G.toRightGSet e1)
    (h2 : baseMap j b2 = proj E_G.toRightGSet e2) :
    pullbackLift j b1 e1 h1 = pullbackLift j b2 e2 h2 := by
  subst hb
  subst he
  rfl

private theorem pullbackLift_act {H G : GroupData} {φ : GroupHomData H G}
    {E_H : PrincipalBundle H} {E_G : PrincipalBundle G}
    (j : EquivMap φ E_H.toRightGSet E_G.toRightGSet)
    (b : BaseSpace E_H.toRightGSet) (e : E_G.Carrier) (g : G.Carrier)
    (h1 : baseMap j b = proj E_G.toRightGSet e)
    (h2 : baseMap j b = proj E_G.toRightGSet (E_G.act e g)) :
    pullbackLift j b (E_G.act e g) h2 = inducedAct φ E_H.toRightGSet (pullbackLift j b e h1) g := by
  induction b using Quot.ind with
  | _ e_h =>
    change Quot.mk (BalancedRel φ E_H.toRightGSet) (e_h, E_G.trans (j.toFun e_h) (E_G.act e g) h2) =
      Quot.mk (BalancedRel φ E_H.toRightGSet) (e_h, G.mul (E_G.trans (j.toFun e_h) e h1) g)
    rw [trans_act_right E_G (j.toFun e_h) e g h1 h2]

private theorem pullbackLift_toBase {H G : GroupData} {φ : GroupHomData H G}
    {E_H : PrincipalBundle H} {E_G : PrincipalBundle G}
    (j : EquivMap φ E_H.toRightGSet E_G.toRightGSet)
    (b : BaseSpace E_H.toRightGSet) (e : E_G.Carrier)
    (h : baseMap j b = proj E_G.toRightGSet e) :
    inducedToBase φ E_H.toRightGSet (pullbackLift j b e h) = b := by
  induction b using Quot.ind with
  | _ e_h => rfl

private theorem pullbackLift_toTotal {H G : GroupData} {φ : GroupHomData H G}
    {E_H : PrincipalBundle H} {E_G : PrincipalBundle G}
    (j : EquivMap φ E_H.toRightGSet E_G.toRightGSet)
    (b : BaseSpace E_H.toRightGSet) (e : E_G.Carrier)
    (h : baseMap j b = proj E_G.toRightGSet e) :
    inducedToTotal j (pullbackLift j b e h) = e := by
  induction b using Quot.ind with
  | _ e_h =>
    exact E_G.act_trans (j.toFun e_h) e h

private theorem pullbackLift_induced {H G : GroupData} {φ : GroupHomData H G}
    {E_H : PrincipalBundle H} {E_G : PrincipalBundle G}
    (j : EquivMap φ E_H.toRightGSet E_G.toRightGSet)
    (x : InducedCarrier φ E_H.toRightGSet) :
    pullbackLift j (inducedToBase φ E_H.toRightGSet x) (inducedToTotal j x)
      (baseMap_inducedToBase j x) = x := by
  induction x using Quot.ind with
  | _ p =>
    have htrans : E_G.trans (j.toFun p.1) (E_G.act (j.toFun p.1) p.2)
        (Quot.sound ⟨p.2, rfl⟩) = p.2 :=
      trans_act_self E_G (j.toFun p.1) p.2 (Quot.sound ⟨p.2, rfl⟩)
    exact congrArg (fun g => Quot.mk (BalancedRel φ E_H.toRightGSet) (p.1, g)) htrans

private def pullbackToInduced {H G : GroupData} {φ : GroupHomData H G}
    {E_H : PrincipalBundle H} {E_G : PrincipalBundle G}
    (j : EquivMap φ E_H.toRightGSet E_G.toRightGSet) :
    EquivMap (idHom G) (PullbackRightGSet j) (InducedRightGSet φ E_H.toRightGSet) where
  toFun := fun y => pullbackLift j y.base y.total y.compat
  map_act := fun y g => pullbackLift_act j y.base y.total g y.compat _

private def compEquiv {G2 G1 G0 : GroupData}
    {ψ : GroupHomData G2 G1} {φ : GroupHomData G1 G0}
    {E2 : RightGSet G2} {E1 : RightGSet G1} {E0 : RightGSet G0}
    (j2 : EquivMap ψ E2 E1) (j1 : EquivMap φ E1 E0) :
    EquivMap (compHom ψ φ) E2 E0 where
  toFun := fun x => j1.toFun (j2.toFun x)
  map_act := fun x g => by
    rw [j2.map_act, j1.map_act]
    rfl

private theorem baseMap_compEquiv {G2 G1 G0 : GroupData}
    {ψ : GroupHomData G2 G1} {φ : GroupHomData G1 G0}
    {E2 : RightGSet G2} {E1 : RightGSet G1} {E0 : RightGSet G0}
    (j2 : EquivMap ψ E2 E1) (j1 : EquivMap φ E1 E0) (b : BaseSpace E2) :
    baseMap (compEquiv j2 j1) b = baseMap j1 (baseMap j2 b) := by
  induction b using Quot.ind with
  | _ x => rfl

private theorem inducedToBase_transition {G2 G1 G0 : GroupData}
    {ψ : GroupHomData G2 G1} {φ : GroupHomData G1 G0}
    {E2 : RightGSet G2} {E1 : RightGSet G1}
    (j2 : EquivMap ψ E2 E1) (x : InducedCarrier (compHom ψ φ) E2) :
    inducedToBase φ E1 (inducedTransition j2 x) = baseMap j2 (inducedToBase (compHom ψ φ) E2 x) := by
  induction x using Quot.ind with
  | _ p => rfl

private theorem inducedToTotal_transition {G2 G1 G0 : GroupData}
    {ψ : GroupHomData G2 G1} {φ : GroupHomData G1 G0}
    {E2 : RightGSet G2} {E1 : RightGSet G1} {E0 : RightGSet G0}
    (j2 : EquivMap ψ E2 E1) (j1 : EquivMap φ E1 E0)
    (x : InducedCarrier (compHom ψ φ) E2) :
    inducedToTotal j1 (inducedTransition j2 x) = inducedToTotal (compEquiv j2 j1) x := by
  induction x using Quot.ind with
  | _ p => rfl

private theorem induced_ext {H G : GroupData} {φ : GroupHomData H G}
    {E_H : PrincipalBundle H} {E_G : PrincipalBundle G}
    (j : EquivMap φ E_H.toRightGSet E_G.toRightGSet)
    {x y : InducedCarrier φ E_H.toRightGSet}
    (hb : inducedToBase φ E_H.toRightGSet x = inducedToBase φ E_H.toRightGSet y)
    (ht : inducedToTotal j x = inducedToTotal j y) :
    x = y := by
  rw [← pullbackLift_induced j x, ← pullbackLift_induced j y]
  exact pullbackLift_congr j hb ht _ _

private theorem equivMap_ext {G H : GroupData} {φ : GroupHomData G H}
    {X : RightGSet G} {Y : RightGSet H}
    {f g : EquivMap φ X Y} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f with
  | mk f_fun _ =>
    cases g with
    | mk g_fun _ =>
      have hfun : f_fun = g_fun := funext h
      subst hfun
      rfl

private theorem baseLiftTriangle_ext {G2 G1 G0 : GroupData}
    {ψ : GroupHomData G2 G1} {φ : GroupHomData G1 G0}
    {E2 : PrincipalBundle G2} {E1 : PrincipalBundle G1} {E0 : PrincipalBundle G0}
    {P : PrincipalBundle G0}
    {j2 : EquivMap ψ E2.toRightGSet E1.toRightGSet}
    {j1 : EquivMap φ E1.toRightGSet E0.toRightGSet}
    {f0 : EquivMap (idHom G0) P.toRightGSet E0.toRightGSet}
    {A B : BaseLiftTriangle j2 j1 f0}
    (h1 : A.tau1 = B.tau1) (h2 : A.tau2 = B.tau2) : A = B := by
  cases A with
  | mk a1 a2 _ _ =>
    cases B with
    | mk b1 b2 _ _ =>
      dsimp only at h1 h2
      subst h1
      subst h2
      rfl

private theorem frameLiftTriangle_ext {G2 G1 G0 : GroupData}
    {ψ : GroupHomData G2 G1} {φ : GroupHomData G1 G0}
    {E2 : PrincipalBundle G2} {E1 : PrincipalBundle G1} {E0 : PrincipalBundle G0}
    {P : PrincipalBundle G0}
    {j2 : EquivMap ψ E2.toRightGSet E1.toRightGSet}
    {j1 : EquivMap φ E1.toRightGSet E0.toRightGSet}
    {f0 : EquivMap (idHom G0) P.toRightGSet E0.toRightGSet}
    {A B : FrameLiftTriangle j2 j1 f0}
    (h1 : A.f1 = B.f1) (h2 : A.f2 = B.f2) : A = B := by
  cases A with
  | mk a1 a2 _ _ =>
    cases B with
    | mk b1 b2 _ _ =>
      dsimp only at h1 h2
      subst h1
      subst h2
      rfl

private theorem baseHomotopyTriangle_ext {G2 G1 G0 : GroupData}
    {ψ : GroupHomData G2 G1} {φ : GroupHomData G1 G0}
    {E2 : PrincipalBundle G2} {E1 : PrincipalBundle G1} {E0 : PrincipalBundle G0}
    {P : PrincipalBundle G0}
    {I : IntervalData}
    {j2 : EquivMap ψ E2.toRightGSet E1.toRightGSet}
    {j1 : EquivMap φ E1.toRightGSet E0.toRightGSet}
    {H0 : I.Carrier → EquivMap (idHom G0) P.toRightGSet E0.toRightGSet}
    {B0 : BaseLiftTriangle j2 j1 (H0 I.i0)}
    {B1 : BaseLiftTriangle j2 j1 (H0 I.i1)}
    {A B : BaseHomotopyTriangle I j2 j1 H0 B0 B1}
    (h1 : A.H1 = B.H1) (h2 : A.H2 = B.H2) : A = B := by
  cases A with
  | mk a1 a2 _ _ _ _ _ _ =>
    cases B with
    | mk b1 b2 _ _ _ _ _ _ =>
      dsimp only at h1 h2
      subst h1
      subst h2
      rfl

private theorem frameHomotopyTriangle_ext {G2 G1 G0 : GroupData}
    {ψ : GroupHomData G2 G1} {φ : GroupHomData G1 G0}
    {E2 : PrincipalBundle G2} {E1 : PrincipalBundle G1} {E0 : PrincipalBundle G0}
    {P : PrincipalBundle G0}
    {I : IntervalData}
    {j2 : EquivMap ψ E2.toRightGSet E1.toRightGSet}
    {j1 : EquivMap φ E1.toRightGSet E0.toRightGSet}
    {H0 : I.Carrier → EquivMap (idHom G0) P.toRightGSet E0.toRightGSet}
    {F0 : FrameLiftTriangle j2 j1 (H0 I.i0)}
    {F1 : FrameLiftTriangle j2 j1 (H0 I.i1)}
    {A B : FrameHomotopyTriangle I j2 j1 H0 F0 F1}
    (h1 : A.L1 = B.L1) (h2 : A.L2 = B.L2) : A = B := by
  cases A with
  | mk a1 a2 _ _ _ _ _ _ =>
    cases B with
    | mk b1 b2 _ _ _ _ _ _ =>
      dsimp only at h1 h2
      subst h1
      subst h2
      rfl

private theorem baseLift_comm21 {G2 G1 G0 : GroupData}
    {ψ : GroupHomData G2 G1} {φ : GroupHomData G1 G0}
    {E2 : PrincipalBundle G2} {E1 : PrincipalBundle G1} {E0 : PrincipalBundle G0}
    {P : PrincipalBundle G0}
    {j2 : EquivMap ψ E2.toRightGSet E1.toRightGSet}
    {j1 : EquivMap φ E1.toRightGSet E0.toRightGSet}
    {f0 : EquivMap (idHom G0) P.toRightGSet E0.toRightGSet}
    (B : BaseLiftTriangle j2 j1 f0) (p : P.Carrier) :
    baseMap (compEquiv j2 j1) (B.tau2 (proj P.toRightGSet p)) =
      proj E0.toRightGSet (f0.toFun p) := by
  rw [baseMap_compEquiv, B.comm2, B.comm1]
  rfl

private def frameToBase {G2 G1 G0 : GroupData}
    {ψ : GroupHomData G2 G1} {φ : GroupHomData G1 G0}
    {E2 : PrincipalBundle G2} {E1 : PrincipalBundle G1} {E0 : PrincipalBundle G0}
    {P : PrincipalBundle G0}
    (j2 : EquivMap ψ E2.toRightGSet E1.toRightGSet)
    (j1 : EquivMap φ E1.toRightGSet E0.toRightGSet)
    (f0 : EquivMap (idHom G0) P.toRightGSet E0.toRightGSet)
    (F : FrameLiftTriangle j2 j1 f0) : BaseLiftTriangle j2 j1 f0 where
  tau1 := Quot.lift (fun p => inducedToBase φ E1.toRightGSet (F.f1.toFun p)) (by
    intro a b hab
    cases hab with
    | intro g hg =>
      subst hg
      rw [F.f1.map_act]
      exact (inducedToBase_act φ E1.toRightGSet (F.f1.toFun a) g).symm)
  tau2 := Quot.lift (fun p => inducedToBase (compHom ψ φ) E2.toRightGSet (F.f2.toFun p)) (by
    intro a b hab
    cases hab with
    | intro g hg =>
      subst hg
      rw [F.f2.map_act]
      exact (inducedToBase_act (compHom ψ φ) E2.toRightGSet (F.f2.toFun a) g).symm)
  comm1 := fun m => by
    induction m using Quot.ind with
    | _ p =>
      change baseMap j1 (inducedToBase φ E1.toRightGSet (F.f1.toFun p)) =
        proj E0.toRightGSet (f0.toFun p)
      rw [baseMap_inducedToBase j1 (F.f1.toFun p), F.comm1 p]
  comm2 := fun m => by
    induction m using Quot.ind with
    | _ p =>
      change baseMap j2 (inducedToBase (compHom ψ φ) E2.toRightGSet (F.f2.toFun p)) =
        inducedToBase φ E1.toRightGSet (F.f1.toFun p)
      rw [← inducedToBase_transition j2 (F.f2.toFun p), F.comm2 p]

private def baseToFrame {G2 G1 G0 : GroupData}
    {ψ : GroupHomData G2 G1} {φ : GroupHomData G1 G0}
    {E2 : PrincipalBundle G2} {E1 : PrincipalBundle G1} {E0 : PrincipalBundle G0}
    {P : PrincipalBundle G0}
    (j2 : EquivMap ψ E2.toRightGSet E1.toRightGSet)
    (j1 : EquivMap φ E1.toRightGSet E0.toRightGSet)
    (f0 : EquivMap (idHom G0) P.toRightGSet E0.toRightGSet)
    (B : BaseLiftTriangle j2 j1 f0) : FrameLiftTriangle j2 j1 f0 where
  f1 :=
    { toFun := fun p =>
        pullbackLift j1 (B.tau1 (proj P.toRightGSet p)) (f0.toFun p) (B.comm1 (proj P.toRightGSet p))
      map_act := fun p g => by
        have hproj : proj P.toRightGSet (P.act p g) = proj P.toRightGSet p :=
          (Quot.sound ⟨g, rfl⟩).symm
        have hact : f0.toFun (P.act p g) = E0.act (f0.toFun p) g := f0.map_act p g
        have hc2 : baseMap j1 (B.tau1 (proj P.toRightGSet p)) =
            proj E0.toRightGSet (E0.act (f0.toFun p) g) := by
          rw [← hproj, ← hact]
          exact B.comm1 (proj P.toRightGSet (P.act p g))
        exact (pullbackLift_congr j1 (congrArg B.tau1 hproj) hact _ hc2).trans
          (pullbackLift_act j1 (B.tau1 (proj P.toRightGSet p)) (f0.toFun p) g
            (B.comm1 (proj P.toRightGSet p)) hc2) }
  f2 :=
    { toFun := fun p =>
        pullbackLift (compEquiv j2 j1) (B.tau2 (proj P.toRightGSet p)) (f0.toFun p)
          (baseLift_comm21 B p)
      map_act := fun p g => by
        have hproj : proj P.toRightGSet (P.act p g) = proj P.toRightGSet p :=
          (Quot.sound ⟨g, rfl⟩).symm
        have hact : f0.toFun (P.act p g) = E0.act (f0.toFun p) g := f0.map_act p g
        have hc2 : baseMap (compEquiv j2 j1) (B.tau2 (proj P.toRightGSet p)) =
            proj E0.toRightGSet (E0.act (f0.toFun p) g) := by
          rw [← hproj, ← hact]
          exact baseLift_comm21 B (P.act p g)
        exact (pullbackLift_congr (compEquiv j2 j1) (congrArg B.tau2 hproj) hact _ hc2).trans
          (pullbackLift_act (compEquiv j2 j1) (B.tau2 (proj P.toRightGSet p)) (f0.toFun p) g
            (baseLift_comm21 B p) hc2) }
  comm1 := fun p =>
    pullbackLift_toTotal j1 (B.tau1 (proj P.toRightGSet p)) (f0.toFun p) (B.comm1 (proj P.toRightGSet p))
  comm2 := fun p => by
    apply induced_ext j1
    · calc
        inducedToBase φ E1.toRightGSet
            (inducedTransition j2
              (pullbackLift (compEquiv j2 j1) (B.tau2 (proj P.toRightGSet p)) (f0.toFun p)
                (baseLift_comm21 B p)))
            = baseMap j2 (B.tau2 (proj P.toRightGSet p)) := by
              rw [inducedToBase_transition, pullbackLift_toBase]
        _ = B.tau1 (proj P.toRightGSet p) := B.comm2 (proj P.toRightGSet p)
        _ = inducedToBase φ E1.toRightGSet
              (pullbackLift j1 (B.tau1 (proj P.toRightGSet p)) (f0.toFun p)
                (B.comm1 (proj P.toRightGSet p))) :=
            (pullbackLift_toBase j1 (B.tau1 (proj P.toRightGSet p)) (f0.toFun p)
              (B.comm1 (proj P.toRightGSet p))).symm
    · calc
        inducedToTotal j1
            (inducedTransition j2
              (pullbackLift (compEquiv j2 j1) (B.tau2 (proj P.toRightGSet p)) (f0.toFun p)
                (baseLift_comm21 B p)))
            = f0.toFun p := by
              rw [inducedToTotal_transition, pullbackLift_toTotal]
        _ = inducedToTotal j1
              (pullbackLift j1 (B.tau1 (proj P.toRightGSet p)) (f0.toFun p)
                (B.comm1 (proj P.toRightGSet p))) :=
            (pullbackLift_toTotal j1 (B.tau1 (proj P.toRightGSet p)) (f0.toFun p)
              (B.comm1 (proj P.toRightGSet p))).symm

private theorem baseToFrame_frameToBase {G2 G1 G0 : GroupData}
    {ψ : GroupHomData G2 G1} {φ : GroupHomData G1 G0}
    {E2 : PrincipalBundle G2} {E1 : PrincipalBundle G1} {E0 : PrincipalBundle G0}
    {P : PrincipalBundle G0}
    (j2 : EquivMap ψ E2.toRightGSet E1.toRightGSet)
    (j1 : EquivMap φ E1.toRightGSet E0.toRightGSet)
    (f0 : EquivMap (idHom G0) P.toRightGSet E0.toRightGSet)
    (F : FrameLiftTriangle j2 j1 f0) :
    baseToFrame j2 j1 f0 (frameToBase j2 j1 f0 F) = F := by
  apply frameLiftTriangle_ext
  · apply equivMap_ext
    intro p
    apply induced_ext j1
    · exact pullbackLift_toBase j1 ((frameToBase j2 j1 f0 F).tau1 (proj P.toRightGSet p))
        (f0.toFun p) ((frameToBase j2 j1 f0 F).comm1 (proj P.toRightGSet p))
    · exact (pullbackLift_toTotal j1 ((frameToBase j2 j1 f0 F).tau1 (proj P.toRightGSet p))
        (f0.toFun p) ((frameToBase j2 j1 f0 F).comm1 (proj P.toRightGSet p))).trans (F.comm1 p).symm
  · apply equivMap_ext
    intro p
    apply induced_ext (compEquiv j2 j1)
    · exact pullbackLift_toBase (compEquiv j2 j1)
        ((frameToBase j2 j1 f0 F).tau2 (proj P.toRightGSet p)) (f0.toFun p)
        (baseLift_comm21 (frameToBase j2 j1 f0 F) p)
    · calc
        inducedToTotal (compEquiv j2 j1) ((baseToFrame j2 j1 f0 (frameToBase j2 j1 f0 F)).f2.toFun p)
            = f0.toFun p := pullbackLift_toTotal (compEquiv j2 j1)
                ((frameToBase j2 j1 f0 F).tau2 (proj P.toRightGSet p)) (f0.toFun p)
                (baseLift_comm21 (frameToBase j2 j1 f0 F) p)
        _ = inducedToTotal j1 (F.f1.toFun p) := (F.comm1 p).symm
        _ = inducedToTotal j1 (inducedTransition j2 (F.f2.toFun p)) := by rw [F.comm2 p]
        _ = inducedToTotal (compEquiv j2 j1) (F.f2.toFun p) :=
            inducedToTotal_transition j2 j1 (F.f2.toFun p)

private theorem frameToBase_baseToFrame {G2 G1 G0 : GroupData}
    {ψ : GroupHomData G2 G1} {φ : GroupHomData G1 G0}
    {E2 : PrincipalBundle G2} {E1 : PrincipalBundle G1} {E0 : PrincipalBundle G0}
    {P : PrincipalBundle G0}
    (j2 : EquivMap ψ E2.toRightGSet E1.toRightGSet)
    (j1 : EquivMap φ E1.toRightGSet E0.toRightGSet)
    (f0 : EquivMap (idHom G0) P.toRightGSet E0.toRightGSet)
    (B : BaseLiftTriangle j2 j1 f0) :
    frameToBase j2 j1 f0 (baseToFrame j2 j1 f0 B) = B := by
  apply baseLiftTriangle_ext
  · funext m
    induction m using Quot.ind with
    | _ p =>
      exact pullbackLift_toBase j1 (B.tau1 (proj P.toRightGSet p)) (f0.toFun p)
        (B.comm1 (proj P.toRightGSet p))
  · funext m
    induction m using Quot.ind with
    | _ p =>
      exact pullbackLift_toBase (compEquiv j2 j1) (B.tau2 (proj P.toRightGSet p)) (f0.toFun p)
        (baseLift_comm21 B p)

private def z2Group : GroupData where
  Carrier := Bool
  mul := xor
  one := false
  inv := fun b => b
  mul_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  one_mul := fun a => by cases a <;> rfl
  mul_one := fun a => by cases a <;> rfl
  inv_mul := fun a => by cases a <;> rfl
  mul_inv := fun a => by cases a <;> rfl

private def trivialGroup : GroupData where
  Carrier := Unit
  mul := fun _ _ => ()
  one := ()
  inv := fun _ => ()
  mul_assoc := fun _ _ _ => rfl
  one_mul := fun _ => rfl
  mul_one := fun _ => rfl
  inv_mul := fun _ => rfl
  mul_inv := fun _ => rfl

private def inclHom : GroupHomData trivialGroup z2Group where
  toFun := fun _ => false
  map_mul := fun _ _ => rfl
  map_one := rfl

private def z2Bundle : PrincipalBundle z2Group where
  Carrier := Bool
  act := xor
  act_one := fun x => by cases x <;> rfl
  act_mul := fun x g h => by cases x <;> cases g <;> cases h <;> rfl
  act_free := fun x g h hEq => by cases x <;> cases g <;> cases h <;> first | rfl | cases hEq
  trans := fun x y _ => xor x y
  act_trans := fun x y _ => by cases x <;> cases y <;> rfl

private def twoPointTrivialBundle : PrincipalBundle trivialGroup where
  Carrier := Bool
  act := fun x _ => x
  act_one := fun _ => rfl
  act_mul := fun _ _ _ => rfl
  act_free := fun _ _ _ _ => rfl
  trans := fun _ _ _ => ()
  act_trans := fun x y h => by
    have hval : x = y := by
      have hlift := congrArg
        (Quot.lift (fun b : Bool => b) (fun a b hab => by
          cases hab with
          | intro u hu => exact hu))
        h
      exact hlift
    exact hval

theorem OMA.solution : type_of% @OMA.S_mo_485264.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro H G φ E_H E_G j
    refine ⟨?_, ?_⟩
    · intro x g1 g2 hEq
      have htot : E_G.act (inducedToTotal j x) g1 = E_G.act (inducedToTotal j x) g2 := by
        rw [← inducedToTotal_act j x g1, ← inducedToTotal_act j x g2, hEq]
      exact E_G.act_free (inducedToTotal j x) g1 g2 htot
    · refine ⟨inducedToPullback j, pullbackToInduced j, ?_, ?_, ?_, ?_⟩
      · intro x
        exact pullbackLift_induced j x
      · intro y
        exact pullbackCarrier_ext
          (pullbackLift_toBase j y.base y.total y.compat)
          (pullbackLift_toTotal j y.base y.total y.compat)
      · intro x
        rfl
      · intro x
        rfl
  · intro G2 G1 G0 ψ φ E2 E1 E0 P j2 j1 f0
    refine ⟨frameToBase j2 j1 f0, baseToFrame j2 j1 f0, ?_, ?_, ?_, ?_⟩
    · intro F
      exact baseToFrame_frameToBase j2 j1 f0 F
    · intro B
      exact frameToBase_baseToFrame j2 j1 f0 B
    · intro F p
      rfl
    · intro F p
      rfl
  · intro G2 G1 G0 ψ φ E2 E1 E0 P I j2 j1 H0 F0 F1 B0 B1 hB0_1 hB0_2 hB1_1 hB1_2
    have hB0_eq : B0 = frameToBase j2 j1 (H0 I.i0) F0 := by
      apply baseLiftTriangle_ext
      · funext m
        induction m using Quot.ind with
        | _ p => exact hB0_1 p
      · funext m
        induction m using Quot.ind with
        | _ p => exact hB0_2 p
    have hB1_eq : B1 = frameToBase j2 j1 (H0 I.i1) F1 := by
      apply baseLiftTriangle_ext
      · funext m
        induction m using Quot.ind with
        | _ p => exact hB1_1 p
      · funext m
        induction m using Quot.ind with
        | _ p => exact hB1_2 p
    let sliceF (F : FrameHomotopyTriangle I j2 j1 H0 F0 F1) (t : I.Carrier) :
        FrameLiftTriangle j2 j1 (H0 t) :=
      { f1 := F.L1 t
        f2 := F.L2 t
        comm1 := F.comm1 t
        comm2 := F.comm2 t }
    let sliceB (B : BaseHomotopyTriangle I j2 j1 H0 B0 B1) (t : I.Carrier) :
        BaseLiftTriangle j2 j1 (H0 t) :=
      { tau1 := fun m => B.H1 m t
        tau2 := fun m => B.H2 m t
        comm1 := fun m => B.comm1 m t
        comm2 := fun m => B.comm2 m t }
    let toBaseH : FrameHomotopyTriangle I j2 j1 H0 F0 F1 → BaseHomotopyTriangle I j2 j1 H0 B0 B1 :=
      fun F =>
        { H1 := fun m t => (frameToBase j2 j1 (H0 t) (sliceF F t)).tau1 m
          H2 := fun m t => (frameToBase j2 j1 (H0 t) (sliceF F t)).tau2 m
          comm1 := fun m t => (frameToBase j2 j1 (H0 t) (sliceF F t)).comm1 m
          comm2 := fun m t => (frameToBase j2 j1 (H0 t) (sliceF F t)).comm2 m
          end1_i0 := fun m => by
            induction m using Quot.ind with
            | _ p =>
              change inducedToBase φ E1.toRightGSet ((F.L1 I.i0).toFun p) = B0.tau1 (proj P.toRightGSet p)
              rw [F.end1_i0, hB0_1]
          end1_i1 := fun m => by
            induction m using Quot.ind with
            | _ p =>
              change inducedToBase φ E1.toRightGSet ((F.L1 I.i1).toFun p) = B1.tau1 (proj P.toRightGSet p)
              rw [F.end1_i1, hB1_1]
          end2_i0 := fun m => by
            induction m using Quot.ind with
            | _ p =>
              change inducedToBase (compHom ψ φ) E2.toRightGSet ((F.L2 I.i0).toFun p) = B0.tau2 (proj P.toRightGSet p)
              rw [F.end2_i0, hB0_2]
          end2_i1 := fun m => by
            induction m using Quot.ind with
            | _ p =>
              change inducedToBase (compHom ψ φ) E2.toRightGSet ((F.L2 I.i1).toFun p) = B1.tau2 (proj P.toRightGSet p)
              rw [F.end2_i1, hB1_2] }
    let toFrameH : BaseHomotopyTriangle I j2 j1 H0 B0 B1 → FrameHomotopyTriangle I j2 j1 H0 F0 F1 :=
      fun B =>
        { L1 := fun t => (baseToFrame j2 j1 (H0 t) (sliceB B t)).f1
          L2 := fun t => (baseToFrame j2 j1 (H0 t) (sliceB B t)).f2
          comm1 := fun t p => (baseToFrame j2 j1 (H0 t) (sliceB B t)).comm1 p
          comm2 := fun t p => (baseToFrame j2 j1 (H0 t) (sliceB B t)).comm2 p
          end1_i0 := by
            have hs : sliceB B I.i0 = B0 :=
              baseLiftTriangle_ext (funext B.end1_i0) (funext B.end2_i0)
            rw [hs, hB0_eq, baseToFrame_frameToBase]
          end1_i1 := by
            have hs : sliceB B I.i1 = B1 :=
              baseLiftTriangle_ext (funext B.end1_i1) (funext B.end2_i1)
            rw [hs, hB1_eq, baseToFrame_frameToBase]
          end2_i0 := by
            have hs : sliceB B I.i0 = B0 :=
              baseLiftTriangle_ext (funext B.end1_i0) (funext B.end2_i0)
            rw [hs, hB0_eq, baseToFrame_frameToBase]
          end2_i1 := by
            have hs : sliceB B I.i1 = B1 :=
              baseLiftTriangle_ext (funext B.end1_i1) (funext B.end2_i1)
            rw [hs, hB1_eq, baseToFrame_frameToBase] }
    refine ⟨toBaseH, toFrameH, ?_, ?_, ?_, ?_⟩
    · intro F
      apply frameHomotopyTriangle_ext
      · funext t
        have hstep := baseToFrame_frameToBase j2 j1 (H0 t) (sliceF F t)
        exact congrArg FrameLiftTriangle.f1 hstep
      · funext t
        have hstep := baseToFrame_frameToBase j2 j1 (H0 t) (sliceF F t)
        exact congrArg FrameLiftTriangle.f2 hstep
    · intro B
      apply baseHomotopyTriangle_ext
      · funext m t
        have hstep := frameToBase_baseToFrame j2 j1 (H0 t) (sliceB B t)
        exact congrFun (congrArg BaseLiftTriangle.tau1 hstep) m
      · funext m t
        have hstep := frameToBase_baseToFrame j2 j1 (H0 t) (sliceB B t)
        exact congrFun (congrArg BaseLiftTriangle.tau2 hstep) m
    · intro F p t
      rfl
    · intro F p t
      rfl
  · let j1 : EquivMap inclHom twoPointTrivialBundle.toRightGSet z2Bundle.toRightGSet :=
      { toFun := fun _ => false
        map_act := fun _ _ => rfl }
    let f0 : EquivMap (idHom z2Group) z2Bundle.toRightGSet z2Bundle.toRightGSet :=
      { toFun := fun b => b
        map_act := fun _ _ => rfl }
    let f1_raw : z2Bundle.Carrier → InducedCarrier inclHom twoPointTrivialBundle.toRightGSet :=
      fun b => Quot.mk (BalancedRel inclHom twoPointTrivialBundle.toRightGSet) (b, b)
    refine ⟨trivialGroup, z2Group, inclHom, twoPointTrivialBundle, z2Bundle, z2Bundle,
      j1, f0, f1_raw, ?_, ?_, ?_⟩
    · exact ⟨true, by intro h; cases h⟩
    · intro p
      cases p <;> rfl
    · intro hex
      cases hex with
      | intro τ1 hτ =>
        have horb : proj z2Bundle.toRightGSet (false : z2Bundle.Carrier) =
            proj z2Bundle.toRightGSet (true : z2Bundle.Carrier) := by
          apply Quot.sound
          exact ⟨true, rfl⟩
        have hEq : proj twoPointTrivialBundle.toRightGSet (false : twoPointTrivialBundle.Carrier) =
            proj twoPointTrivialBundle.toRightGSet (true : twoPointTrivialBundle.Carrier) :=
          (hτ false).symm.trans ((congrArg τ1 horb).trans (hτ true))
        have hbool : false = true := congrArg
          (Quot.lift (fun b : Bool => b) (fun a b hab => by
            cases hab with
            | intro u hu => exact hu))
          hEq
        cases hbool
