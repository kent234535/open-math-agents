import OMAStatements.S_mo_455462

open OMA.S_mo_455462

namespace OMA.S_mo_455462.Proof

universe u

/-! ## Section 1: TypeEquiv combinators and Grothendieck lift homotopy cartesianness -/

private def typeEquivId (α : Type u) : TypeEquiv α α where
  toFun := fun x => x
  invFun := fun x => x
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private def typeEquivSymm {α β : Type u} (e : TypeEquiv α β) : TypeEquiv β α where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv

private def typeEquivComp {α β γ : Type u}
    (e₂ : TypeEquiv β γ) (e₁ : TypeEquiv α β) : TypeEquiv α γ where
  toFun := fun x => e₂.toFun (e₁.toFun x)
  invFun := fun z => e₁.invFun (e₂.invFun z)
  left_inv := fun x => by rw [e₂.left_inv, e₁.left_inv]
  right_inv := fun z => by rw [e₁.right_inv, e₂.right_inv]

private theorem typeEquiv_eq_of_toFun {α β : Type u} {e₁ e₂ : TypeEquiv α β}
    (h : ∀ x : α, e₁.toFun x = e₂.toFun x) : e₁ = e₂ := by
  cases e₁ with
  | mk f₁ g₁ l₁ r₁ =>
    cases e₂ with
    | mk f₂ g₂ l₂ r₂ =>
      have hf : f₁ = f₂ := funext h
      have hg : g₁ = g₂ := by
        funext y
        have h1 : f₁ (g₂ y) = y := by rw [hf, r₂ y]
        have h2 := congrArg g₁ h1
        rw [l₁ (g₂ y)] at h2
        exact h2.symm
      subst hf
      subst hg
      rfl

private theorem grothLift_isHoCartesian {A B : Grpd.{u}} (F : GrpdFunctor A B)
    (Q : GrpdFunctor A coreType.{u}) (P : GrpdFunctor B coreType.{u})
    (φ : NatIso Q (GrpdFunctor.comp P F)) :
    IsHoCartesian (grothLift F Q P φ) (grothProj Q) F (grothProj P) (NatIso.refl _) := by
  let C := hoSquareCompare (grothLift F Q P φ) (grothProj Q) F (grothProj P) (NatIso.refl _)
  let invF : GrpdFunctor (HoPullback F (grothProj P)) (Groth Q) :=
    { obj := fun w => ⟨w.fst, (φ.app w.fst).down.invFun ((P.map w.iso).down.invFun w.snd.2)⟩
      map := fun {w₁ w₂} m =>
        { base := m.fst
          eq := by
            let z := (φ.app w₁.fst).down.invFun ((P.map w₁.iso).down.invFun w₁.snd.2)
            have hnat := congrArg (fun e => e.down.toFun z) (φ.naturality m.fst)
            change (φ.app w₂.fst).down.toFun ((Q.map m.fst).down.toFun z) =
              (P.map (F.map m.fst)).down.toFun ((φ.app w₁.fst).down.toFun z) at hnat
            have hz : (φ.app w₁.fst).down.toFun z = (P.map w₁.iso).down.invFun w₁.snd.2 :=
              (φ.app w₁.fst).down.right_inv _
            rw [hz] at hnat
            have h1 := congrArg (fun t => (P.map w₂.iso).down.toFun t) hnat
            have hmc1 : (P.map (B.comp w₂.iso (F.map m.fst))).down.toFun ((P.map w₁.iso).down.invFun w₁.snd.2) =
                (P.map w₂.iso).down.toFun ((P.map (F.map m.fst)).down.toFun ((P.map w₁.iso).down.invFun w₁.snd.2)) :=
              congrArg (fun e => e.down.toFun ((P.map w₁.iso).down.invFun w₁.snd.2))
                (P.map_comp w₂.iso (F.map m.fst))
            have hmc2 : (P.map (B.comp m.snd.base w₁.iso)).down.toFun ((P.map w₁.iso).down.invFun w₁.snd.2) =
                (P.map m.snd.base).down.toFun ((P.map w₁.iso).down.toFun ((P.map w₁.iso).down.invFun w₁.snd.2)) :=
              congrArg (fun e => e.down.toFun ((P.map w₁.iso).down.invFun w₁.snd.2))
                (P.map_comp m.snd.base w₁.iso)
            have hcommP : (P.map (B.comp m.snd.base w₁.iso)).down.toFun ((P.map w₁.iso).down.invFun w₁.snd.2) =
                (P.map (B.comp w₂.iso (F.map m.fst))).down.toFun ((P.map w₁.iso).down.invFun w₁.snd.2) :=
              congrArg (fun u => (P.map u).down.toFun ((P.map w₁.iso).down.invFun w₁.snd.2)) m.comm
            have h3 : (P.map w₂.iso).down.toFun ((φ.app w₂.fst).down.toFun ((Q.map m.fst).down.toFun z)) =
                w₂.snd.2 :=
              h1.trans (hmc1.symm.trans (hcommP.symm.trans (hmc2.trans
                ((congrArg (P.map m.snd.base).down.toFun ((P.map w₁.iso).down.right_inv w₁.snd.2)).trans
                  m.snd.eq))))
            have h4 := congrArg (fun t => (φ.app w₂.fst).down.invFun ((P.map w₂.iso).down.invFun t)) h3
            exact (((φ.app w₂.fst).down.left_inv ((Q.map m.fst).down.toFun z)).symm.trans
              (congrArg (φ.app w₂.fst).down.invFun
                ((P.map w₂.iso).down.left_inv ((φ.app w₂.fst).down.toFun ((Q.map m.fst).down.toFun z))).symm)).trans
              h4 }
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  let leftI : NatIso (GrpdFunctor.comp invF C) (GrpdFunctor.id (Groth Q)) :=
    { app := fun x =>
        { base := A.id x.1
          eq := by
            have hqid : (Q.map (A.id x.1)).down.toFun
                ((φ.app x.1).down.invFun ((P.map (B.id (F.obj x.1))).down.invFun ((φ.app x.1).down.toFun x.2))) =
              (φ.app x.1).down.invFun ((P.map (B.id (F.obj x.1))).down.invFun ((φ.app x.1).down.toFun x.2)) :=
              congrArg (fun e => e.down.toFun
                ((φ.app x.1).down.invFun ((P.map (B.id (F.obj x.1))).down.invFun ((φ.app x.1).down.toFun x.2))))
                (Q.map_id x.1)
            have hpid : (P.map (B.id (F.obj x.1))).down.invFun ((φ.app x.1).down.toFun x.2) =
                (φ.app x.1).down.toFun x.2 :=
              congrArg (fun e => e.down.invFun ((φ.app x.1).down.toFun x.2)) (P.map_id (F.obj x.1))
            exact hqid.trans ((congrArg (φ.app x.1).down.invFun hpid).trans ((φ.app x.1).down.left_inv x.2)) }
      naturality := fun u => by
        show GrothHom.mk _ _ = GrothHom.mk _ _
        congr 1
        exact (A.id_comp u.base).trans (A.comp_id u.base).symm }
  let rightI : NatIso (GrpdFunctor.comp C invF) (GrpdFunctor.id (HoPullback F (grothProj P))) :=
    { app := fun w =>
        { fst := A.id w.fst
          snd :=
            { base := w.iso
              eq :=
                (congrArg (P.map w.iso).down.toFun
                  ((φ.app w.fst).down.right_inv ((P.map w.iso).down.invFun w.snd.2))).trans
                  ((P.map w.iso).down.right_inv w.snd.2) }
          comm := by
            change B.comp w.iso (B.id (F.obj w.fst)) = B.comp w.iso (F.map (A.id w.fst))
            rw [F.map_id] }
      naturality := fun m => by
        show HoPullbackHom.mk _ _ _ = HoPullbackHom.mk _ _ _
        congr 1
        · exact (A.id_comp m.fst).trans (A.comp_id m.fst).symm
        · show GrothHom.mk _ _ = GrothHom.mk _ _
          congr 1
          exact m.comm.symm }
  exact ⟨⟨C, invF, leftI, rightI⟩, rfl⟩

/-! ## Section 2: Flattening / homotopy descent for coequalizers in `Grpd` -/

private def evalPath {A B : Grpd.{u}} {f g : GrpdFunctor A B}
    {Q : GrpdFunctor A coreType.{u}} (P : GrpdFunctor B coreType.{u})
    (φf : NatIso Q (GrpdFunctor.comp P f)) (φg : NatIso Q (GrpdFunctor.comp P g))
    {b₁ b₂ : B.Obj} :
    HoPath f g b₁ b₂ → TypeEquiv (P.obj b₁) (P.obj b₂)
  | HoPath.nil b => typeEquivId (P.obj b)
  | HoPath.hom u p => typeEquivComp (evalPath P φf φg p) (P.map u).down
  | HoPath.fwd a p =>
      typeEquivComp (evalPath P φf φg p)
        (typeEquivComp (φg.app a).down (typeEquivSymm (φf.app a).down))
  | HoPath.bwd a p =>
      typeEquivComp (evalPath P φf φg p)
        (typeEquivComp (φf.app a).down (typeEquivSymm (φg.app a).down))

private theorem evalPath_append {A B : Grpd.{u}} {f g : GrpdFunctor A B}
    {Q : GrpdFunctor A coreType.{u}} (P : GrpdFunctor B coreType.{u})
    (φf : NatIso Q (GrpdFunctor.comp P f)) (φg : NatIso Q (GrpdFunctor.comp P g))
    {b₁ b₂ b₃ : B.Obj} (p : HoPath f g b₁ b₂) (q : HoPath f g b₂ b₃) :
    evalPath P φf φg (p.append q) = typeEquivComp (evalPath P φf φg q) (evalPath P φf φg p) := by
  induction p with
  | nil _ =>
    apply typeEquiv_eq_of_toFun
    intro x
    rfl
  | hom u p ih =>
    apply typeEquiv_eq_of_toFun
    intro x
    change (evalPath P φf φg (p.append q)).toFun ((P.map u).down.toFun x) = _
    rw [ih q]
    rfl
  | fwd a p ih =>
    apply typeEquiv_eq_of_toFun
    intro x
    change (evalPath P φf φg (p.append q)).toFun _ = _
    rw [ih q]
    rfl
  | bwd a p ih =>
    apply typeEquiv_eq_of_toFun
    intro x
    change (evalPath P φf φg (p.append q)).toFun _ = _
    rw [ih q]
    rfl

private theorem evalPath_rel {A B : Grpd.{u}} {f g : GrpdFunctor A B}
    {Q : GrpdFunctor A coreType.{u}} (P : GrpdFunctor B coreType.{u})
    (φf : NatIso Q (GrpdFunctor.comp P f)) (φg : NatIso Q (GrpdFunctor.comp P g))
    {b₁ b₂ : B.Obj} {p q : HoPath f g b₁ b₂} (h : HoPathRel f g p q) :
    evalPath P φf φg p = evalPath P φf φg q := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | hom_id p =>
    apply typeEquiv_eq_of_toFun
    intro x
    change (evalPath P φf φg p).toFun ((P.map (B.id _)).down.toFun x) = (evalPath P φf φg p).toFun x
    have hid := congrArg (fun e => e.down.toFun x) (P.map_id _)
    exact congrArg (evalPath P φf φg p).toFun hid
  | hom_comp u v p =>
    apply typeEquiv_eq_of_toFun
    intro x
    change (evalPath P φf φg p).toFun ((P.map v).down.toFun ((P.map u).down.toFun x)) =
      (evalPath P φf φg p).toFun ((P.map (B.comp v u)).down.toFun x)
    have hmc := congrArg (fun e => e.down.toFun x) (P.map_comp v u)
    exact congrArg (evalPath P φf φg p).toFun hmc.symm
  | fwd_bwd a p =>
    apply typeEquiv_eq_of_toFun
    intro x
    exact congrArg (evalPath P φf φg p).toFun
      ((congrArg (φf.app a).down.toFun ((φg.app a).down.left_inv ((φf.app a).down.invFun x))).trans
        ((φf.app a).down.right_inv x))
  | bwd_fwd a p =>
    apply typeEquiv_eq_of_toFun
    intro x
    exact congrArg (evalPath P φf φg p).toFun
      ((congrArg (φg.app a).down.toFun ((φf.app a).down.left_inv ((φg.app a).down.invFun x))).trans
        ((φg.app a).down.right_inv x))
  | @nat a₁ a₂ u _ p =>
    apply typeEquiv_eq_of_toFun
    intro x
    apply congrArg (evalPath P φf φg p).toFun
    let q₁ := (φf.app a₁).down.invFun x
    have hnf : (φf.app a₂).down.toFun ((Q.map u).down.toFun q₁) =
        (P.map (f.map u)).down.toFun x :=
      (congrArg (fun e => e.down.toFun q₁) (φf.naturality u)).trans
        (congrArg (P.map (f.map u)).down.toFun ((φf.app a₁).down.right_inv x))
    have hq2 : (φf.app a₂).down.invFun ((P.map (f.map u)).down.toFun x) = (Q.map u).down.toFun q₁ :=
      (congrArg (φf.app a₂).down.invFun hnf.symm).trans
        ((φf.app a₂).down.left_inv ((Q.map u).down.toFun q₁))
    exact (congrArg (φg.app a₂).down.toFun hq2).trans
      (congrArg (fun e => e.down.toFun q₁) (φg.naturality u))
  | cong_hom u _ ih => exact congrArg (fun e => typeEquivComp e (P.map u).down) ih
  | cong_fwd a _ ih =>
    exact congrArg (fun e => typeEquivComp e (typeEquivComp (φg.app a).down (typeEquivSymm (φf.app a).down))) ih
  | cong_bwd a _ ih =>
    exact congrArg (fun e => typeEquivComp e (typeEquivComp (φf.app a).down (typeEquivSymm (φg.app a).down))) ih

private def evalQuot {A B : Grpd.{u}} {f g : GrpdFunctor A B}
    {Q : GrpdFunctor A coreType.{u}} (P : GrpdFunctor B coreType.{u})
    (φf : NatIso Q (GrpdFunctor.comp P f)) (φg : NatIso Q (GrpdFunctor.comp P g))
    {b₁ b₂ : B.Obj} :
    (HoCoequalizer f g).Hom b₁ b₂ → TypeEquiv (P.obj b₁) (P.obj b₂) :=
  Quot.lift (evalPath P φf φg) (fun _ _ h => evalPath_rel P φf φg h)

private theorem evalQuot_comp {A B : Grpd.{u}} {f g : GrpdFunctor A B}
    {Q : GrpdFunctor A coreType.{u}} (P : GrpdFunctor B coreType.{u})
    (φf : NatIso Q (GrpdFunctor.comp P f)) (φg : NatIso Q (GrpdFunctor.comp P g))
    {b₁ b₂ b₃ : B.Obj} (γ₂ : (HoCoequalizer f g).Hom b₂ b₃) (γ₁ : (HoCoequalizer f g).Hom b₁ b₂) :
    evalQuot P φf φg ((HoCoequalizer f g).comp γ₂ γ₁) =
      typeEquivComp (evalQuot P φf φg γ₂) (evalQuot P φf φg γ₁) := by
  induction γ₁ using Quot.ind with
  | _ p₁ =>
    induction γ₂ using Quot.ind with
    | _ p₂ =>
      exact evalPath_append P φf φg p₁ p₂

private theorem evalPath_mapStrict {A B : Grpd.{u}} {f g : GrpdFunctor A B}
    {Q : GrpdFunctor A coreType.{u}} (P : GrpdFunctor B coreType.{u})
    (φf : NatIso Q (GrpdFunctor.comp P f)) (φg : NatIso Q (GrpdFunctor.comp P g))
    {x₁ x₂ : (Groth P).Obj}
    (p : HoPath (grothLift f Q P φf) (grothLift g Q P φg) x₁ x₂) :
    (evalPath P φf φg
      (p.mapStrict (grothProj Q) (grothProj P) (fun _ => rfl) (fun _ => rfl))).toFun x₁.2 = x₂.2 := by
  induction p with
  | nil _ => rfl
  | hom u p ih =>
    change (evalPath P φf φg _).toFun ((P.map u.base).down.toFun _) = _
    rw [u.eq]
    exact ih
  | fwd a p ih =>
    change (evalPath P φf φg _).toFun
      ((φg.app a.1).down.toFun ((φf.app a.1).down.invFun ((φf.app a.1).down.toFun a.2))) = _
    rw [(φf.app a.1).down.left_inv]
    exact ih
  | bwd a p ih =>
    change (evalPath P φf φg _).toFun
      ((φf.app a.1).down.toFun ((φg.app a.1).down.invFun ((φg.app a.1).down.toFun a.2))) = _
    rw [(φg.app a.1).down.left_inv]
    exact ih

private theorem evalQuot_proj {A B : Grpd.{u}} {f g : GrpdFunctor A B}
    {Q : GrpdFunctor A coreType.{u}} (P : GrpdFunctor B coreType.{u})
    (φf : NatIso Q (GrpdFunctor.comp P f)) (φg : NatIso Q (GrpdFunctor.comp P g))
    {x₁ x₂ : (Groth P).Obj}
    (δ : (HoCoequalizer (grothLift f Q P φf) (grothLift g Q P φg)).Hom x₁ x₂) :
    (evalQuot P φf φg ((grothCoeqProj f g Q P φf φg).map δ)).toFun x₁.2 = x₂.2 := by
  induction δ using Quot.ind with
  | _ p => exact evalPath_mapStrict P φf φg p

private def grothStep {B : Grpd.{u}} (P : GrpdFunctor B coreType.{u})
    {b₁ b₂ : B.Obj} (u : B.Hom b₁ b₂) (x : P.obj b₁) :
    (Groth P).Hom ⟨b₁, x⟩ ⟨b₂, (P.map u).down.toFun x⟩ :=
  ⟨u, rfl⟩

private theorem proj_eqRec_src {A B : Grpd.{u}} {f g : GrpdFunctor A B}
    {Q : GrpdFunctor A coreType.{u}} (P : GrpdFunctor B coreType.{u})
    (φf : NatIso Q (GrpdFunctor.comp P f)) (φg : NatIso Q (GrpdFunctor.comp P g))
    {b₁ b₂ : B.Obj} {x₁ x₁' : P.obj b₁} {x₂ : P.obj b₂} (hx : x₁ = x₁')
    (δ : (HoCoequalizer (grothLift f Q P φf) (grothLift g Q P φg)).Hom ⟨b₁, x₁⟩ ⟨b₂, x₂⟩) :
    (grothCoeqProj f g Q P φf φg).map
      (Eq.ndrec (motive := fun t =>
        (HoCoequalizer (grothLift f Q P φf) (grothLift g Q P φg)).Hom ⟨b₁, t⟩ ⟨b₂, x₂⟩) δ hx) =
      (grothCoeqProj f g Q P φf φg).map δ := by
  subst hx
  rfl

private def fwdLiftStep {A B : Grpd.{u}} {f g : GrpdFunctor A B}
    {Q : GrpdFunctor A coreType.{u}} (P : GrpdFunctor B coreType.{u})
    (φf : NatIso Q (GrpdFunctor.comp P f)) (φg : NatIso Q (GrpdFunctor.comp P g))
    (a : A.Obj) (x : P.obj (f.obj a)) :
    (HoCoequalizer (grothLift f Q P φf) (grothLift g Q P φg)).Hom
      ⟨f.obj a, x⟩ ⟨g.obj a, (φg.app a).down.toFun ((φf.app a).down.invFun x)⟩ :=
  Eq.ndrec
    (motive := fun t =>
      (HoCoequalizer (grothLift f Q P φf) (grothLift g Q P φg)).Hom
        ⟨f.obj a, t⟩ ⟨g.obj a, (φg.app a).down.toFun ((φf.app a).down.invFun x)⟩)
    (Quot.mk _ (HoPath.fwd (f := grothLift f Q P φf) (g := grothLift g Q P φg)
      ⟨a, (φf.app a).down.invFun x⟩ (HoPath.nil _)))
    ((φf.app a).down.right_inv x)

private def bwdLiftStep {A B : Grpd.{u}} {f g : GrpdFunctor A B}
    {Q : GrpdFunctor A coreType.{u}} (P : GrpdFunctor B coreType.{u})
    (φf : NatIso Q (GrpdFunctor.comp P f)) (φg : NatIso Q (GrpdFunctor.comp P g))
    (a : A.Obj) (y : P.obj (g.obj a)) :
    (HoCoequalizer (grothLift f Q P φf) (grothLift g Q P φg)).Hom
      ⟨g.obj a, y⟩ ⟨f.obj a, (φf.app a).down.toFun ((φg.app a).down.invFun y)⟩ :=
  Eq.ndrec
    (motive := fun t =>
      (HoCoequalizer (grothLift f Q P φf) (grothLift g Q P φg)).Hom
        ⟨g.obj a, t⟩ ⟨f.obj a, (φf.app a).down.toFun ((φg.app a).down.invFun y)⟩)
    (Quot.mk _ (HoPath.bwd (f := grothLift f Q P φf) (g := grothLift g Q P φg)
      ⟨a, (φg.app a).down.invFun y⟩ (HoPath.nil _)))
    ((φg.app a).down.right_inv y)

private def liftPathQuot {A B : Grpd.{u}} {f g : GrpdFunctor A B}
    {Q : GrpdFunctor A coreType.{u}} (P : GrpdFunctor B coreType.{u})
    (φf : NatIso Q (GrpdFunctor.comp P f)) (φg : NatIso Q (GrpdFunctor.comp P g))
    {b₁ b₂ : B.Obj} :
    (p : HoPath f g b₁ b₂) → (x : P.obj b₁) → (y : P.obj b₂) →
    (evalPath P φf φg p).toFun x = y →
    (HoCoequalizer (grothLift f Q P φf) (grothLift g Q P φg)).Hom ⟨b₁, x⟩ ⟨b₂, y⟩
  | HoPath.nil _, _, _, h => by
    subst h
    exact (HoCoequalizer (grothLift f Q P φf) (grothLift g Q P φg)).id _
  | HoPath.hom u p, x, y, h =>
    (HoCoequalizer (grothLift f Q P φf) (grothLift g Q P φg)).comp
      (liftPathQuot P φf φg p ((P.map u).down.toFun x) y h)
      (Quot.mk _ (HoPath.hom ⟨u, rfl⟩ (HoPath.nil _)))
  | HoPath.fwd a p, x, y, h =>
    (HoCoequalizer (grothLift f Q P φf) (grothLift g Q P φg)).comp
      (liftPathQuot P φf φg p ((φg.app a).down.toFun ((φf.app a).down.invFun x)) y h)
      (fwdLiftStep P φf φg a x)
  | HoPath.bwd a p, x, y, h =>
    (HoCoequalizer (grothLift f Q P φf) (grothLift g Q P φg)).comp
      (liftPathQuot P φf φg p ((φf.app a).down.toFun ((φg.app a).down.invFun x)) y h)
      (bwdLiftStep P φf φg a x)

private theorem liftPathQuot_fwd_at_toFun {A B : Grpd.{u}} {f g : GrpdFunctor A B}
    {Q : GrpdFunctor A coreType.{u}} (P : GrpdFunctor B coreType.{u})
    (φf : NatIso Q (GrpdFunctor.comp P f)) (φg : NatIso Q (GrpdFunctor.comp P g))
    (a : A.Obj) (q : Q.obj a) {b : B.Obj} (p : HoPath f g (g.obj a) b) (y : P.obj b)
    (h1 : (evalPath P φf φg (HoPath.fwd a p)).toFun ((φf.app a).down.toFun q) = y)
    (h2 : (evalPath P φf φg p).toFun ((φg.app a).down.toFun q) = y) :
    liftPathQuot P φf φg (HoPath.fwd a p) ((φf.app a).down.toFun q) y h1 =
      (HoCoequalizer (grothLift f Q P φf) (grothLift g Q P φg)).comp
        (liftPathQuot P φf φg p ((φg.app a).down.toFun q) y h2)
        (Quot.mk _ (HoPath.fwd (f := grothLift f Q P φf) (g := grothLift g Q P φg)
          ⟨a, q⟩ (HoPath.nil _))) := by
  have haux : ∀ (q' : Q.obj a) (hl : q' = q)
      (hr : (φf.app a).down.toFun q' = (φf.app a).down.toFun q)
      (h1' : (evalPath P φf φg p).toFun ((φg.app a).down.toFun q') = y),
      (HoCoequalizer (grothLift f Q P φf) (grothLift g Q P φg)).comp
          (liftPathQuot P φf φg p ((φg.app a).down.toFun q') y h1')
          (Eq.ndrec
            (motive := fun t =>
              (HoCoequalizer (grothLift f Q P φf) (grothLift g Q P φg)).Hom
                ⟨f.obj a, t⟩ ⟨g.obj a, (φg.app a).down.toFun q'⟩)
            (Quot.mk _ (HoPath.fwd (f := grothLift f Q P φf) (g := grothLift g Q P φg)
              ⟨a, q'⟩ (HoPath.nil _)))
            hr) =
        (HoCoequalizer (grothLift f Q P φf) (grothLift g Q P φg)).comp
          (liftPathQuot P φf φg p ((φg.app a).down.toFun q) y h2)
          (Quot.mk _ (HoPath.fwd (f := grothLift f Q P φf) (g := grothLift g Q P φg)
            ⟨a, q⟩ (HoPath.nil _))) := by
    intro q' hl hr h1'
    subst hl
    rfl
  exact haux ((φf.app a).down.invFun ((φf.app a).down.toFun q))
    ((φf.app a).down.left_inv q) ((φf.app a).down.right_inv ((φf.app a).down.toFun q)) h1

private theorem liftPathQuot_bwd_at_toFun {A B : Grpd.{u}} {f g : GrpdFunctor A B}
    {Q : GrpdFunctor A coreType.{u}} (P : GrpdFunctor B coreType.{u})
    (φf : NatIso Q (GrpdFunctor.comp P f)) (φg : NatIso Q (GrpdFunctor.comp P g))
    (a : A.Obj) (q : Q.obj a) {b : B.Obj} (p : HoPath f g (f.obj a) b) (y : P.obj b)
    (h1 : (evalPath P φf φg (HoPath.bwd a p)).toFun ((φg.app a).down.toFun q) = y)
    (h2 : (evalPath P φf φg p).toFun ((φf.app a).down.toFun q) = y) :
    liftPathQuot P φf φg (HoPath.bwd a p) ((φg.app a).down.toFun q) y h1 =
      (HoCoequalizer (grothLift f Q P φf) (grothLift g Q P φg)).comp
        (liftPathQuot P φf φg p ((φf.app a).down.toFun q) y h2)
        (Quot.mk _ (HoPath.bwd (f := grothLift f Q P φf) (g := grothLift g Q P φg)
          ⟨a, q⟩ (HoPath.nil _))) := by
  have haux : ∀ (q' : Q.obj a) (hl : q' = q)
      (hr : (φg.app a).down.toFun q' = (φg.app a).down.toFun q)
      (h1' : (evalPath P φf φg p).toFun ((φf.app a).down.toFun q') = y),
      (HoCoequalizer (grothLift f Q P φf) (grothLift g Q P φg)).comp
          (liftPathQuot P φf φg p ((φf.app a).down.toFun q') y h1')
          (Eq.ndrec
            (motive := fun t =>
              (HoCoequalizer (grothLift f Q P φf) (grothLift g Q P φg)).Hom
                ⟨g.obj a, t⟩ ⟨f.obj a, (φf.app a).down.toFun q'⟩)
            (Quot.mk _ (HoPath.bwd (f := grothLift f Q P φf) (g := grothLift g Q P φg)
              ⟨a, q'⟩ (HoPath.nil _)))
            hr) =
        (HoCoequalizer (grothLift f Q P φf) (grothLift g Q P φg)).comp
          (liftPathQuot P φf φg p ((φf.app a).down.toFun q) y h2)
          (Quot.mk _ (HoPath.bwd (f := grothLift f Q P φf) (g := grothLift g Q P φg)
            ⟨a, q⟩ (HoPath.nil _))) := by
    intro q' hl hr h1'
    subst hl
    rfl
  exact haux ((φg.app a).down.invFun ((φg.app a).down.toFun q))
    ((φg.app a).down.left_inv q) ((φg.app a).down.right_inv ((φg.app a).down.toFun q)) h1

private theorem liftPathQuot_nat_aux {A B : Grpd.{u}} {f g : GrpdFunctor A B}
    {Q : GrpdFunctor A coreType.{u}} (P : GrpdFunctor B coreType.{u})
    (φf : NatIso Q (GrpdFunctor.comp P f)) (φg : NatIso Q (GrpdFunctor.comp P g))
    {a₁ a₂ : A.Obj} (u : A.Hom a₁ a₂) (q₁ : Q.obj a₁) {b : B.Obj}
    (p : HoPath f g (g.obj a₂) b) (y : P.obj b)
    (xf : P.obj (f.obj a₂)) (xg : P.obj (g.obj a₂))
    (hxf_map : (P.map (f.map u)).down.toFun ((φf.app a₁).down.toFun q₁) = xf)
    (hxg_map : (P.map (g.map u)).down.toFun ((φg.app a₁).down.toFun q₁) = xg)
    (hxf_eq : xf = (φf.app a₂).down.toFun ((Q.map u).down.toFun q₁))
    (hxg_eq : xg = (φg.app a₂).down.toFun ((Q.map u).down.toFun q₁))
    (hp : (evalPath P φf φg (HoPath.fwd a₂ p)).toFun xf = y)
    (hq : (evalPath P φf φg p).toFun xg = y) :
    (HoCoequalizer (grothLift f Q P φf) (grothLift g Q P φg)).comp
        (liftPathQuot P φf φg (HoPath.fwd a₂ p) xf y hp)
        (Quot.mk _ (HoPath.hom (f := grothLift f Q P φf) (g := grothLift g Q P φg)
          (⟨f.map u, hxf_map⟩ : (Groth P).Hom ⟨f.obj a₁, (φf.app a₁).down.toFun q₁⟩ ⟨f.obj a₂, xf⟩)
          (HoPath.nil _))) =
      (HoCoequalizer (grothLift f Q P φf) (grothLift g Q P φg)).comp
        ((HoCoequalizer (grothLift f Q P φf) (grothLift g Q P φg)).comp
          (liftPathQuot P φf φg p xg y hq)
          (Quot.mk _ (HoPath.hom (f := grothLift f Q P φf) (g := grothLift g Q P φg)
            (⟨g.map u, hxg_map⟩ : (Groth P).Hom ⟨g.obj a₁, (φg.app a₁).down.toFun q₁⟩ ⟨g.obj a₂, xg⟩)
            (HoPath.nil _))))
        (Quot.mk _ (HoPath.fwd (f := grothLift f Q P φf) (g := grothLift g Q P φg)
          ⟨a₁, q₁⟩ (HoPath.nil _))) := by
  subst hxf_eq
  subst hxg_eq
  let fBar := grothLift f Q P φf
  let gBar := grothLift g Q P φg
  let H := HoCoequalizer fBar gBar
  let q₂ := (Q.map u).down.toFun q₁
  refine (congrArg (fun t => H.comp t
      (Quot.mk _ (HoPath.hom (f := fBar) (g := gBar)
        (⟨f.map u, hxf_map⟩ : (Groth P).Hom (fBar.obj ⟨a₁, q₁⟩) (fBar.obj ⟨a₂, q₂⟩)) (HoPath.nil _))))
      (liftPathQuot_fwd_at_toFun P φf φg a₂ q₂ p y hp hq)).trans ?_
  refine (H.comp_assoc _ _ _).trans ?_
  refine Eq.trans ?_ (H.comp_assoc _ _ _).symm
  exact congrArg (fun t => H.comp (liftPathQuot P φf φg p ((φg.app a₂).down.toFun q₂) y hq) t)
    (Quot.sound (HoPathRel.nat (f := fBar) (g := gBar)
      (⟨u, rfl⟩ : GrothHom (P := Q) ⟨a₁, q₁⟩ ⟨a₂, q₂⟩) (HoPath.nil _)))

private theorem liftPathQuot_rel {A B : Grpd.{u}} {f g : GrpdFunctor A B}
    {Q : GrpdFunctor A coreType.{u}} (P : GrpdFunctor B coreType.{u})
    (φf : NatIso Q (GrpdFunctor.comp P f)) (φg : NatIso Q (GrpdFunctor.comp P g))
    {b₁ b₂ : B.Obj} {p q : HoPath f g b₁ b₂} (hrel : HoPathRel f g p q) :
    ∀ (x : P.obj b₁) (y : P.obj b₂)
      (hp : (evalPath P φf φg p).toFun x = y)
      (hq : (evalPath P φf φg q).toFun x = y),
      liftPathQuot P φf φg p x y hp = liftPathQuot P φf φg q x y hq := by
  let fBar := grothLift f Q P φf
  let gBar := grothLift g Q P φg
  let H := HoCoequalizer fBar gBar
  induction hrel with
  | refl _ =>
    intro _ _ _ _
    rfl
  | symm _ ih =>
    intro x y hp hq
    exact (ih x y hq hp).symm
  | @trans _ _ _ q' _ h₁ _ ih1 ih2 =>
    intro x y hp hr
    have hq : (evalPath P φf φg q').toFun x = y := by
      rw [← evalPath_rel P φf φg h₁]
      exact hp
    exact (ih1 x y hp hq).trans (ih2 x y hq hr)
  | @hom_id b₁ b₂ p =>
    intro x y hp hq
    have hid : (P.map (B.id b₁)).down.toFun x = x := congrArg (fun e => e.down.toFun x) (P.map_id b₁)
    have haux : ∀ (x' : P.obj b₁) (hx' : (P.map (B.id b₁)).down.toFun x = x') (heq : x' = x)
        (hp' : (evalPath P φf φg p).toFun x' = y),
        H.comp (liftPathQuot P φf φg p x' y hp')
          (Quot.mk _ (HoPath.hom (f := fBar) (g := gBar)
            (⟨B.id b₁, hx'⟩ : (Groth P).Hom ⟨b₁, x⟩ ⟨b₁, x'⟩) (HoPath.nil _))) =
          liftPathQuot P φf φg p x y hq := by
      intro x' hx' heq hp'
      subst heq
      have hstep : (Quot.mk (HoPathRel fBar gBar)
          (HoPath.hom (f := fBar) (g := gBar) (⟨B.id b₁, hx'⟩ : (Groth P).Hom ⟨b₁, x'⟩ ⟨b₁, x'⟩) (HoPath.nil _))) =
          H.id ⟨b₁, x'⟩ :=
        Quot.sound (HoPathRel.hom_id (f := fBar) (g := gBar) (HoPath.nil _))
      exact (congrArg (fun t => H.comp (liftPathQuot P φf φg p x' y hp') t) hstep).trans (H.comp_id _)
    exact haux ((P.map (B.id b₁)).down.toFun x) rfl hid hp
  | @hom_comp b₁ b₂ b₃ b₄ u v p =>
    intro x y hp hq
    have hmc : (P.map (B.comp v u)).down.toFun x = (P.map v).down.toFun ((P.map u).down.toFun x) :=
      congrArg (fun e => e.down.toFun x) (P.map_comp v u)
    refine (H.comp_assoc _ _ _).trans ?_
    have haux : ∀ (x3 : P.obj b₃) (hx3 : (P.map (B.comp v u)).down.toFun x = x3)
        (heq : x3 = (P.map v).down.toFun ((P.map u).down.toFun x))
        (hq' : (evalPath P φf φg p).toFun x3 = y),
        H.comp (liftPathQuot P φf φg p ((P.map v).down.toFun ((P.map u).down.toFun x)) y hp)
          (H.comp (Quot.mk _ (HoPath.hom (f := fBar) (g := gBar) (grothStep P v ((P.map u).down.toFun x)) (HoPath.nil _)))
            (Quot.mk _ (HoPath.hom (f := fBar) (g := gBar) (grothStep P u x) (HoPath.nil _)))) =
        H.comp (liftPathQuot P φf φg p x3 y hq')
          (Quot.mk _ (HoPath.hom (f := fBar) (g := gBar)
            (⟨B.comp v u, hx3⟩ : (Groth P).Hom ⟨b₁, x⟩ ⟨b₃, x3⟩) (HoPath.nil _))) := by
      intro x3 hx3 heq hq'
      subst heq
      exact congrArg (fun t => H.comp (liftPathQuot P φf φg p _ y hq') t)
        (Quot.sound (HoPathRel.hom_comp (f := fBar) (g := gBar)
          (grothStep P u x) (grothStep P v ((P.map u).down.toFun x)) (HoPath.nil _)))
    exact haux ((P.map (B.comp v u)).down.toFun x) rfl hmc hq
  | @fwd_bwd a b p =>
    intro x y hp hq
    let q0 := (φf.app a).down.invFun x
    have hx : (φf.app a).down.toFun q0 = x := (φf.app a).down.right_inv x
    revert hp hq
    rw [← hx]
    intro hp hq
    have hmid : (evalPath P φf φg (HoPath.bwd a p)).toFun ((φg.app a).down.toFun q0) = y := by
      change (evalPath P φf φg p).toFun ((φf.app a).down.toFun ((φg.app a).down.invFun ((φg.app a).down.toFun q0))) = y
      rw [(φg.app a).down.left_inv]
      exact hq
    refine (liftPathQuot_fwd_at_toFun P φf φg a q0 (HoPath.bwd a p) y hp hmid).trans ?_
    refine (congrArg (fun t => H.comp t (Quot.mk _ (HoPath.fwd (f := fBar) (g := gBar) ⟨a, q0⟩ (HoPath.nil _))))
      (liftPathQuot_bwd_at_toFun P φf φg a q0 p y hmid hq)).trans ?_
    refine (H.comp_assoc _ _ _).trans ?_
    have hcancel : H.comp
        (Quot.mk _ (HoPath.bwd (f := fBar) (g := gBar) ⟨a, q0⟩ (HoPath.nil _)))
        (Quot.mk _ (HoPath.fwd (f := fBar) (g := gBar) ⟨a, q0⟩ (HoPath.nil _))) =
        H.id (fBar.obj ⟨a, q0⟩) :=
      Quot.sound (HoPathRel.fwd_bwd (f := fBar) (g := gBar) ⟨a, q0⟩ (HoPath.nil _))
    exact (congrArg (fun t => H.comp (liftPathQuot P φf φg p ((φf.app a).down.toFun q0) y hq) t) hcancel).trans
      (H.comp_id _)
  | @bwd_fwd a b p =>
    intro x y hp hq
    let q0 := (φg.app a).down.invFun x
    have hx : (φg.app a).down.toFun q0 = x := (φg.app a).down.right_inv x
    revert hp hq
    rw [← hx]
    intro hp hq
    have hmid : (evalPath P φf φg (HoPath.fwd a p)).toFun ((φf.app a).down.toFun q0) = y := by
      change (evalPath P φf φg p).toFun ((φg.app a).down.toFun ((φf.app a).down.invFun ((φf.app a).down.toFun q0))) = y
      rw [(φf.app a).down.left_inv]
      exact hq
    refine (liftPathQuot_bwd_at_toFun P φf φg a q0 (HoPath.fwd a p) y hp hmid).trans ?_
    refine (congrArg (fun t => H.comp t (Quot.mk _ (HoPath.bwd (f := fBar) (g := gBar) ⟨a, q0⟩ (HoPath.nil _))))
      (liftPathQuot_fwd_at_toFun P φf φg a q0 p y hmid hq)).trans ?_
    refine (H.comp_assoc _ _ _).trans ?_
    have hcancel : H.comp
        (Quot.mk _ (HoPath.fwd (f := fBar) (g := gBar) ⟨a, q0⟩ (HoPath.nil _)))
        (Quot.mk _ (HoPath.bwd (f := fBar) (g := gBar) ⟨a, q0⟩ (HoPath.nil _))) =
        H.id (gBar.obj ⟨a, q0⟩) :=
      Quot.sound (HoPathRel.bwd_fwd (f := fBar) (g := gBar) ⟨a, q0⟩ (HoPath.nil _))
    exact (congrArg (fun t => H.comp (liftPathQuot P φf φg p ((φg.app a).down.toFun q0) y hq) t) hcancel).trans
      (H.comp_id _)
  | @nat a₁ a₂ u b p =>
    intro x y hp hq
    let q₁ := (φf.app a₁).down.invFun x
    have hx : (φf.app a₁).down.toFun q₁ = x := (φf.app a₁).down.right_inv x
    revert hp hq
    rw [← hx]
    intro hp hq
    have hnf : (P.map (f.map u)).down.toFun ((φf.app a₁).down.toFun q₁) =
        (φf.app a₂).down.toFun ((Q.map u).down.toFun q₁) :=
      (congrArg (fun e => e.down.toFun q₁) (φf.naturality u)).symm
    have hng : (P.map (g.map u)).down.toFun ((φg.app a₁).down.toFun q₁) =
        (φg.app a₂).down.toFun ((Q.map u).down.toFun q₁) :=
      (congrArg (fun e => e.down.toFun q₁) (φg.naturality u)).symm
    have hmid : (evalPath P φf φg (HoPath.hom (g.map u) p)).toFun ((φg.app a₁).down.toFun q₁) = y := by
      change (evalPath P φf φg p).toFun ((P.map (g.map u)).down.toFun ((φg.app a₁).down.toFun q₁)) = y
      have h2 := hq
      change (evalPath P φf φg p).toFun
        ((P.map (g.map u)).down.toFun ((φg.app a₁).down.toFun ((φf.app a₁).down.invFun ((φf.app a₁).down.toFun q₁)))) = y at h2
      rw [(φf.app a₁).down.left_inv] at h2
      exact h2
    exact (liftPathQuot_nat_aux P φf φg u q₁ p y _ _ rfl rfl hnf hng hp hmid).trans
      (liftPathQuot_fwd_at_toFun P φf φg a₁ q₁ (HoPath.hom (g.map u) p) y hq hmid).symm
  | cong_hom u _ ih =>
    intro x y hp hq
    exact congrArg (fun t => H.comp t (Quot.mk _ (HoPath.hom (grothStep P u x) (HoPath.nil _))))
      (ih ((P.map u).down.toFun x) y hp hq)
  | cong_fwd a _ ih =>
    intro x y hp hq
    exact congrArg (fun t => H.comp t (fwdLiftStep P φf φg a x))
      (ih ((φg.app a).down.toFun ((φf.app a).down.invFun x)) y hp hq)
  | cong_bwd a _ ih =>
    intro x y hp hq
    exact congrArg (fun t => H.comp t (bwdLiftStep P φf φg a x))
      (ih ((φf.app a).down.toFun ((φg.app a).down.invFun x)) y hp hq)

private theorem eqRec_prop_fn {α : Type u} {PropF : α → Prop} {R : Type u}
    {a b : α} (e : a = b) (f₁ : PropF a → R) (f₂ : PropF b → R)
    (h : ∀ (ha : PropF a) (hb : PropF b), f₁ ha = f₂ hb) :
    Eq.ndrec (motive := fun x => PropF x → R) f₁ e = f₂ := by
  subst e
  funext ha
  exact h ha ha

private def liftQuot {A B : Grpd.{u}} {f g : GrpdFunctor A B}
    {Q : GrpdFunctor A coreType.{u}} (P : GrpdFunctor B coreType.{u})
    (φf : NatIso Q (GrpdFunctor.comp P f)) (φg : NatIso Q (GrpdFunctor.comp P g))
    {b₁ b₂ : B.Obj} (γ : (HoCoequalizer f g).Hom b₁ b₂)
    (x : P.obj b₁) (y : P.obj b₂) (h : (evalQuot P φf φg γ).toFun x = y) :
    (HoCoequalizer (grothLift f Q P φf) (grothLift g Q P φg)).Hom ⟨b₁, x⟩ ⟨b₂, y⟩ :=
  Quot.rec
    (motive := fun γ =>
      (evalQuot P φf φg γ).toFun x = y →
      (HoCoequalizer (grothLift f Q P φf) (grothLift g Q P φg)).Hom ⟨b₁, x⟩ ⟨b₂, y⟩)
    (fun p hp => liftPathQuot P φf φg p x y hp)
    (fun _ _ hrel =>
      eqRec_prop_fn (PropF := fun γ => (evalQuot P φf φg γ).toFun x = y) (Quot.sound hrel) _ _ (fun hp hq => liftPathQuot_rel P φf φg hrel x y hp hq))
    γ h

private theorem proj_fwdLiftStep {A B : Grpd.{u}} {f g : GrpdFunctor A B}
    {Q : GrpdFunctor A coreType.{u}} (P : GrpdFunctor B coreType.{u})
    (φf : NatIso Q (GrpdFunctor.comp P f)) (φg : NatIso Q (GrpdFunctor.comp P g))
    (a : A.Obj) (x : P.obj (f.obj a)) :
    (grothCoeqProj f g Q P φf φg).map (fwdLiftStep P φf φg a x) =
      Quot.mk _ (HoPath.fwd a (HoPath.nil _)) :=
  proj_eqRec_src P φf φg ((φf.app a).down.right_inv x) _

private theorem proj_bwdLiftStep {A B : Grpd.{u}} {f g : GrpdFunctor A B}
    {Q : GrpdFunctor A coreType.{u}} (P : GrpdFunctor B coreType.{u})
    (φf : NatIso Q (GrpdFunctor.comp P f)) (φg : NatIso Q (GrpdFunctor.comp P g))
    (a : A.Obj) (y : P.obj (g.obj a)) :
    (grothCoeqProj f g Q P φf φg).map (bwdLiftStep P φf φg a y) =
      Quot.mk _ (HoPath.bwd a (HoPath.nil _)) :=
  proj_eqRec_src P φf φg ((φg.app a).down.right_inv y) _

private theorem proj_liftPathQuot {A B : Grpd.{u}} {f g : GrpdFunctor A B}
    {Q : GrpdFunctor A coreType.{u}} (P : GrpdFunctor B coreType.{u})
    (φf : NatIso Q (GrpdFunctor.comp P f)) (φg : NatIso Q (GrpdFunctor.comp P g))
    {b₁ b₂ : B.Obj} (p : HoPath f g b₁ b₂) (x : P.obj b₁) (y : P.obj b₂)
    (h : (evalPath P φf φg p).toFun x = y) :
    (grothCoeqProj f g Q P φf φg).map (liftPathQuot P φf φg p x y h) = Quot.mk _ p := by
  let proj := grothCoeqProj f g Q P φf φg
  induction p with
  | nil b =>
    subst h
    rfl
  | hom u p ih =>
    have hmc := proj.map_comp
      (liftPathQuot P φf φg p ((P.map u).down.toFun x) y h)
      (Quot.mk _ (HoPath.hom (f := grothLift f Q P φf) (g := grothLift g Q P φg) (grothStep P u x) (HoPath.nil _)))
    have hstep : proj.map (Quot.mk _ (HoPath.hom (f := grothLift f Q P φf) (g := grothLift g Q P φg)
        (grothStep P u x) (HoPath.nil _))) = Quot.mk _ (HoPath.hom u (HoPath.nil _)) := rfl
    exact hmc.trans ((congrArg (fun t => (HoCoequalizer f g).comp t _) (ih ((P.map u).down.toFun x) y h)).trans
      (congrArg (fun t => (HoCoequalizer f g).comp (Quot.mk _ p) t) hstep))
  | fwd a p ih =>
    have hmc := proj.map_comp
      (liftPathQuot P φf φg p ((φg.app a).down.toFun ((φf.app a).down.invFun x)) y h)
      (fwdLiftStep P φf φg a x)
    exact hmc.trans ((congrArg (fun t => (HoCoequalizer f g).comp t _)
      (ih ((φg.app a).down.toFun ((φf.app a).down.invFun x)) y h)).trans
      (congrArg (fun t => (HoCoequalizer f g).comp (Quot.mk _ p) t) (proj_fwdLiftStep P φf φg a x)))
  | bwd a p ih =>
    have hmc := proj.map_comp
      (liftPathQuot P φf φg p ((φf.app a).down.toFun ((φg.app a).down.invFun x)) y h)
      (bwdLiftStep P φf φg a x)
    exact hmc.trans ((congrArg (fun t => (HoCoequalizer f g).comp t _)
      (ih ((φf.app a).down.toFun ((φg.app a).down.invFun x)) y h)).trans
      (congrArg (fun t => (HoCoequalizer f g).comp (Quot.mk _ p) t) (proj_bwdLiftStep P φf φg a x)))

private theorem proj_liftQuot {A B : Grpd.{u}} {f g : GrpdFunctor A B}
    {Q : GrpdFunctor A coreType.{u}} (P : GrpdFunctor B coreType.{u})
    (φf : NatIso Q (GrpdFunctor.comp P f)) (φg : NatIso Q (GrpdFunctor.comp P g))
    {b₁ b₂ : B.Obj} (γ : (HoCoequalizer f g).Hom b₁ b₂)
    (x : P.obj b₁) (y : P.obj b₂) (h : (evalQuot P φf φg γ).toFun x = y) :
    (grothCoeqProj f g Q P φf φg).map (liftQuot P φf φg γ x y h) = γ := by
  induction γ using Quot.ind with
  | _ p => exact proj_liftPathQuot P φf φg p x y h

private theorem liftPathQuot_hom_aux {A B : Grpd.{u}} {f g : GrpdFunctor A B}
    {Q : GrpdFunctor A coreType.{u}} (P : GrpdFunctor B coreType.{u})
    (φf : NatIso Q (GrpdFunctor.comp P f)) (φg : NatIso Q (GrpdFunctor.comp P g))
    {b₁ b₂ : B.Obj} {x₃ : (Groth P).Obj}
    (ub : B.Hom b₁ b₂) (v₁ : P.obj b₁) (v₂ : P.obj b₂)
    (ueq : (P.map ub).down.toFun v₁ = v₂)
    (p : HoPath (grothLift f Q P φf) (grothLift g Q P φg) ⟨b₂, v₂⟩ x₃)
    (ih : liftPathQuot P φf φg
      (p.mapStrict (grothProj Q) (grothProj P) (fun _ => rfl) (fun _ => rfl))
      v₂ x₃.2 (evalPath_mapStrict P φf φg p) = Quot.mk _ p) :
    liftPathQuot P φf φg
      ((HoPath.hom (f := grothLift f Q P φf) (g := grothLift g Q P φg)
        (⟨ub, ueq⟩ : (Groth P).Hom ⟨b₁, v₁⟩ ⟨b₂, v₂⟩) p).mapStrict
        (grothProj Q) (grothProj P) (fun _ => rfl) (fun _ => rfl))
      v₁ x₃.2
      (evalPath_mapStrict P φf φg (HoPath.hom (f := grothLift f Q P φf) (g := grothLift g Q P φg)
        (⟨ub, ueq⟩ : (Groth P).Hom ⟨b₁, v₁⟩ ⟨b₂, v₂⟩) p)) =
      Quot.mk _ (HoPath.hom (f := grothLift f Q P φf) (g := grothLift g Q P φg)
        (⟨ub, ueq⟩ : (Groth P).Hom ⟨b₁, v₁⟩ ⟨b₂, v₂⟩) p) := by
  subst ueq
  exact congrArg (fun t => (HoCoequalizer (grothLift f Q P φf) (grothLift g Q P φg)).comp t
    (Quot.mk _ (HoPath.hom (f := grothLift f Q P φf) (g := grothLift g Q P φg)
      (grothStep P ub v₁) (HoPath.nil _)))) ih

private theorem liftPathQuot_mapStrict {A B : Grpd.{u}} {f g : GrpdFunctor A B}
    {Q : GrpdFunctor A coreType.{u}} (P : GrpdFunctor B coreType.{u})
    (φf : NatIso Q (GrpdFunctor.comp P f)) (φg : NatIso Q (GrpdFunctor.comp P g))
    {x₁ x₂ : (Groth P).Obj}
    (p : HoPath (grothLift f Q P φf) (grothLift g Q P φg) x₁ x₂) :
    liftPathQuot P φf φg
      (p.mapStrict (grothProj Q) (grothProj P) (fun _ => rfl) (fun _ => rfl))
      x₁.2 x₂.2 (evalPath_mapStrict P φf φg p) = Quot.mk _ p := by
  induction p with
  | nil x => rfl
  | @hom x₁ x₂ x₃ u p ih =>
    cases x₁ with
    | mk b₁ v₁ =>
      cases x₂ with
      | mk b₂ v₂ =>
        cases u with
        | mk ub ueq =>
          exact liftPathQuot_hom_aux P φf φg ub v₁ v₂ ueq p ih
  | @fwd a x₃ p ih =>
    cases a with
    | mk a₀ q₀ =>
      refine (liftPathQuot_fwd_at_toFun P φf φg a₀ q₀
        (p.mapStrict (grothProj Q) (grothProj P) (fun _ => rfl) (fun _ => rfl))
        x₃.2
        (evalPath_mapStrict P φf φg (HoPath.fwd (f := grothLift f Q P φf) (g := grothLift g Q P φg) ⟨a₀, q₀⟩ p))
        (evalPath_mapStrict P φf φg p)).trans ?_
      exact congrArg (fun t => (HoCoequalizer (grothLift f Q P φf) (grothLift g Q P φg)).comp t
        (Quot.mk _ (HoPath.fwd (f := grothLift f Q P φf) (g := grothLift g Q P φg) ⟨a₀, q₀⟩ (HoPath.nil _)))) ih
  | @bwd a x₃ p ih =>
    cases a with
    | mk a₀ q₀ =>
      refine (liftPathQuot_bwd_at_toFun P φf φg a₀ q₀
        (p.mapStrict (grothProj Q) (grothProj P) (fun _ => rfl) (fun _ => rfl))
        x₃.2
        (evalPath_mapStrict P φf φg (HoPath.bwd (f := grothLift f Q P φf) (g := grothLift g Q P φg) ⟨a₀, q₀⟩ p))
        (evalPath_mapStrict P φf φg p)).trans ?_
      exact congrArg (fun t => (HoCoequalizer (grothLift f Q P φf) (grothLift g Q P φg)).comp t
        (Quot.mk _ (HoPath.bwd (f := grothLift f Q P φf) (g := grothLift g Q P φg) ⟨a₀, q₀⟩ (HoPath.nil _)))) ih

private theorem liftQuot_congr {A B : Grpd.{u}} {f g : GrpdFunctor A B}
    {Q : GrpdFunctor A coreType.{u}} (P : GrpdFunctor B coreType.{u})
    (φf : NatIso Q (GrpdFunctor.comp P f)) (φg : NatIso Q (GrpdFunctor.comp P g))
    {b₁ b₂ : B.Obj} {γ₁ γ₂ : (HoCoequalizer f g).Hom b₁ b₂} (hγ : γ₁ = γ₂)
    (x : P.obj b₁) (y : P.obj b₂)
    (h1 : (evalQuot P φf φg γ₁).toFun x = y) (h2 : (evalQuot P φf φg γ₂).toFun x = y) :
    liftQuot P φf φg γ₁ x y h1 = liftQuot P φf φg γ₂ x y h2 := by
  subst hγ
  rfl

private theorem proj_faithful {A B : Grpd.{u}} {f g : GrpdFunctor A B}
    {Q : GrpdFunctor A coreType.{u}} (P : GrpdFunctor B coreType.{u})
    (φf : NatIso Q (GrpdFunctor.comp P f)) (φg : NatIso Q (GrpdFunctor.comp P g))
    {x₁ x₂ : (Groth P).Obj}
    {δ₁ δ₂ : (HoCoequalizer (grothLift f Q P φf) (grothLift g Q P φg)).Hom x₁ x₂}
    (h : (grothCoeqProj f g Q P φf φg).map δ₁ = (grothCoeqProj f g Q P φf φg).map δ₂) :
    δ₁ = δ₂ := by
  have h1 : liftQuot P φf φg ((grothCoeqProj f g Q P φf φg).map δ₁) x₁.2 x₂.2
      (evalQuot_proj P φf φg δ₁) = δ₁ := by
    induction δ₁ using Quot.ind with
    | _ p =>
      exact liftPathQuot_mapStrict P φf φg p
  have h2 : liftQuot P φf φg ((grothCoeqProj f g Q P φf φg).map δ₂) x₁.2 x₂.2
      (evalQuot_proj P φf φg δ₂) = δ₂ := by
    induction δ₂ using Quot.ind with
    | _ p =>
      exact liftPathQuot_mapStrict P φf φg p
  exact h1.symm.trans ((liftQuot_congr P φf φg h x₁.2 x₂.2 _ _).trans h2)

private theorem hoCoeq_isHoCartesian {A B : Grpd.{u}} (f g : GrpdFunctor A B)
    (Q : GrpdFunctor A coreType.{u}) (P : GrpdFunctor B coreType.{u})
    (φf : NatIso Q (GrpdFunctor.comp P f)) (φg : NatIso Q (GrpdFunctor.comp P g)) :
    IsHoCartesian
      (hoCoeqIncl (grothLift f Q P φf) (grothLift g Q P φg))
      (grothProj P)
      (hoCoeqIncl f g)
      (grothCoeqProj f g Q P φf φg)
      (NatIso.refl _) := by
  let fBar := grothLift f Q P φf
  let gBar := grothLift g Q P φg
  let proj := grothCoeqProj f g Q P φf φg
  let incl := hoCoeqIncl f g
  let inclBar := hoCoeqIncl fBar gBar
  let C := hoSquareCompare inclBar (grothProj P) incl proj (NatIso.refl _)
  let invF : GrpdFunctor (HoPullback incl proj) (Groth P) :=
    { obj := fun w => ⟨w.fst, (evalQuot P φf φg w.iso).invFun w.snd.2⟩
      map := fun {w₁ w₂} m =>
        { base := m.fst
          eq := by
            have h1 : (evalQuot P φf φg ((HoCoequalizer f g).comp w₂.iso (incl.map m.fst))).toFun
                ((evalQuot P φf φg w₁.iso).invFun w₁.snd.2) =
              (evalQuot P φf φg w₂.iso).toFun
                ((P.map m.fst).down.toFun ((evalQuot P φf φg w₁.iso).invFun w₁.snd.2)) := by
              rw [evalQuot_comp P φf φg w₂.iso (incl.map m.fst)]
              rfl
            have h2 : (evalQuot P φf φg ((HoCoequalizer f g).comp (proj.map m.snd) w₁.iso)).toFun
                ((evalQuot P φf φg w₁.iso).invFun w₁.snd.2) = w₂.snd.2 := by
              rw [evalQuot_comp P φf φg (proj.map m.snd) w₁.iso]
              exact (congrArg (evalQuot P φf φg (proj.map m.snd)).toFun
                ((evalQuot P φf φg w₁.iso).right_inv w₁.snd.2)).trans (evalQuot_proj P φf φg m.snd)
            rw [← m.comm] at h1
            have h3 : (evalQuot P φf φg w₂.iso).toFun
                ((P.map m.fst).down.toFun ((evalQuot P φf φg w₁.iso).invFun w₁.snd.2)) = w₂.snd.2 :=
              h1.symm.trans h2
            have h4 := congrArg (evalQuot P φf φg w₂.iso).invFun h3
            exact ((evalQuot P φf φg w₂.iso).left_inv
              ((P.map m.fst).down.toFun ((evalQuot P φf φg w₁.iso).invFun w₁.snd.2))).symm.trans h4 }
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  let leftI : NatIso (GrpdFunctor.comp invF C) (GrpdFunctor.id (Groth P)) :=
    { app := fun x =>
        { base := B.id x.1
          eq := congrArg (fun e => e.down.toFun x.2) (P.map_id x.1) }
      naturality := fun u => by
        show GrothHom.mk _ _ = GrothHom.mk _ _
        congr 1
        exact (B.id_comp u.base).trans (B.comp_id u.base).symm }
  let rightI : NatIso (GrpdFunctor.comp C invF) (GrpdFunctor.id (HoPullback incl proj)) :=
    { app := fun w =>
        { fst := B.id w.fst
          snd := liftQuot P φf φg w.iso ((evalQuot P φf φg w.iso).invFun w.snd.2) w.snd.2
            ((evalQuot P φf φg w.iso).right_inv w.snd.2)
          comm := by
            have hp : proj.map (liftQuot P φf φg w.iso ((evalQuot P φf φg w.iso).invFun w.snd.2) w.snd.2
                ((evalQuot P φf φg w.iso).right_inv w.snd.2)) = w.iso :=
              proj_liftQuot P φf φg w.iso ((evalQuot P φf φg w.iso).invFun w.snd.2) w.snd.2
                ((evalQuot P φf φg w.iso).right_inv w.snd.2)
            have hi : incl.map (B.id w.fst) = (HoCoequalizer f g).id w.fst := incl.map_id w.fst
            exact (congrArg (fun t => (HoCoequalizer f g).comp t ((HoCoequalizer f g).id w.fst)) hp).trans
              (congrArg (fun t => (HoCoequalizer f g).comp w.iso t) hi.symm) }
      naturality := fun {w₁ w₂} m => by
        show HoPullbackHom.mk _ _ _ = HoPullbackHom.mk _ _ _
        congr 1
        · exact (B.id_comp m.fst).trans (B.comp_id m.fst).symm
        · apply proj_faithful P φf φg
          have hl : proj.map (liftQuot P φf φg w₂.iso ((evalQuot P φf φg w₂.iso).invFun w₂.snd.2) w₂.snd.2
              ((evalQuot P φf φg w₂.iso).right_inv w₂.snd.2)) = w₂.iso :=
            proj_liftQuot P φf φg w₂.iso ((evalQuot P φf φg w₂.iso).invFun w₂.snd.2) w₂.snd.2
              ((evalQuot P φf φg w₂.iso).right_inv w₂.snd.2)
          have hr : proj.map (liftQuot P φf φg w₁.iso ((evalQuot P φf φg w₁.iso).invFun w₁.snd.2) w₁.snd.2
              ((evalQuot P φf φg w₁.iso).right_inv w₁.snd.2)) = w₁.iso :=
            proj_liftQuot P φf φg w₁.iso ((evalQuot P φf φg w₁.iso).invFun w₁.snd.2) w₁.snd.2
              ((evalQuot P φf φg w₁.iso).right_inv w₁.snd.2)
          have hL := (proj.map_comp
            (liftQuot P φf φg w₂.iso ((evalQuot P φf φg w₂.iso).invFun w₂.snd.2) w₂.snd.2
              ((evalQuot P φf φg w₂.iso).right_inv w₂.snd.2))
            (inclBar.map (invF.map m))).trans
            (congrArg (fun t => (HoCoequalizer f g).comp t (incl.map m.fst)) hl)
          have hR := (proj.map_comp m.snd
            (liftQuot P φf φg w₁.iso ((evalQuot P φf φg w₁.iso).invFun w₁.snd.2) w₁.snd.2
              ((evalQuot P φf φg w₁.iso).right_inv w₁.snd.2))).trans
            (congrArg (fun t => (HoCoequalizer f g).comp (proj.map m.snd) t) hr)
          exact hL.trans (m.comm.symm.trans hR.symm) }
  exact ⟨⟨C, invF, leftI, rightI⟩, rfl⟩

/-! ## Section 3: Left-exact localization transfer via adjunction -/

private theorem leftAdjoint_preservesCoequalizer {C D : Cat.{u}}
    (L : CatFunctor C D) (R : CatFunctor D C) (adj : Adjunction L R)
    {A B Q : C.Obj} (f g : C.Hom A B) (q : C.Hom B Q)
    (hq : IsCoequalizerCat f g q) :
    IsCoequalizerCat (L.map f) (L.map g) (L.map q) := by
  refine ⟨?_, ?_⟩
  · rw [← L.map_comp, ← L.map_comp, hq.1]
  · intro T h hh
    let h' : C.Hom B (R.obj T) := C.comp (R.map h) (adj.unit B)
    have hh' : C.comp h' f = C.comp h' g := by
      change C.comp (C.comp (R.map h) (adj.unit B)) f = C.comp (C.comp (R.map h) (adj.unit B)) g
      rw [C.comp_assoc, C.comp_assoc, ← adj.unit_nat f, ← adj.unit_nat g,
          ← C.comp_assoc, ← C.comp_assoc, ← R.map_comp, ← R.map_comp, hh]
    rcases hq.2 (R.obj T) h' hh' with ⟨u, hu, huniq⟩
    refine ⟨D.comp (adj.counit T) (L.map u), ?_, ?_⟩
    · rw [D.comp_assoc, ← L.map_comp, hu]
      change D.comp (adj.counit T) (L.map (C.comp (R.map h) (adj.unit B))) = h
      rw [L.map_comp, ← D.comp_assoc, adj.counit_nat h, D.comp_assoc, adj.left_triangle B, D.comp_id]
    · intro v' hv'
      let u' : C.Hom Q (R.obj T) := C.comp (R.map v') (adj.unit Q)
      have hu' : C.comp u' q = h' := by
        change C.comp (C.comp (R.map v') (adj.unit Q)) q = C.comp (R.map h) (adj.unit B)
        rw [C.comp_assoc, ← adj.unit_nat q, ← C.comp_assoc, ← R.map_comp, hv']
      have heq : u' = u := huniq u' hu'
      rw [← heq]
      change v' = D.comp (adj.counit T) (L.map (C.comp (R.map v') (adj.unit Q)))
      rw [L.map_comp, ← D.comp_assoc, adj.counit_nat v', D.comp_assoc, adj.left_triangle Q, D.comp_id]

/-! ## Section 4: Concrete `Set` counterexample -/

private theorem set_id_pullback :
    IsSetPullback (fun b : Bool => b) (fun _ : Bool => PUnit.unit)
      (fun x : PUnit => x) (fun _ : Bool => PUnit.unit) :=
  ⟨fun _ => rfl, fun p => p.1.2, fun _ => rfl, fun p => ⟨by cases p.1.1; rfl, rfl⟩⟩

private theorem set_not_pullback :
    IsSetPullback Bool.not (fun _ : Bool => PUnit.unit)
      (fun x : PUnit => x) (fun _ : Bool => PUnit.unit) :=
  ⟨fun _ => rfl, fun p => Bool.not p.1.2, fun b => Bool.not_not b,
   fun p => ⟨by cases p.1.1; rfl, Bool.not_not p.1.2⟩⟩

private theorem set_coeq_not_pullback :
    ¬ IsSetPullback
      (setCoeqIncl (fun b : Bool => b) Bool.not)
      (fun _ : Bool => PUnit.unit)
      (setCoeqIncl (fun x : PUnit => x) (fun x : PUnit => x))
      (setCoeqMap (f := fun b : Bool => b) (g := Bool.not)
        (f' := fun x : PUnit => x) (g' := fun x : PUnit => x)
        (fun _ => PUnit.unit) (fun _ => PUnit.unit) (fun _ => rfl) (fun _ => rfl)) := by
  rintro ⟨hcomm, inv, hleft, _⟩
  have htf : setCoeqIncl (fun b : Bool => b) Bool.not true =
      setCoeqIncl (fun b : Bool => b) Bool.not false :=
    Quot.sound ⟨true, rfl, rfl⟩
  have hp : (⟨(PUnit.unit, setCoeqIncl (fun b : Bool => b) Bool.not true), hcomm true⟩ :
      { p : PUnit × SetCoequalizer (fun b : Bool => b) Bool.not //
        setCoeqIncl (fun x : PUnit => x) (fun x : PUnit => x) p.1 =
          setCoeqMap (f := fun b : Bool => b) (g := Bool.not)
            (f' := fun x : PUnit => x) (g' := fun x : PUnit => x)
            (fun _ => PUnit.unit) (fun _ => PUnit.unit) (fun _ => rfl) (fun _ => rfl) p.2 }) =
      ⟨(PUnit.unit, setCoeqIncl (fun b : Bool => b) Bool.not false), hcomm false⟩ := by
    apply Subtype.ext
    exact congrArg (fun q => (PUnit.unit, q)) htf
  have hbool : true = false := (hleft true).symm.trans ((congrArg inv hp).trans (hleft false))
  exact Bool.noConfusion hbool

end OMA.S_mo_455462.Proof

theorem OMA.solution : type_of% @OMA.S_mo_455462.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro A B f g Q P φf φg
    exact ⟨OMA.S_mo_455462.Proof.grothLift_isHoCartesian f Q P φf,
      OMA.S_mo_455462.Proof.grothLift_isHoCartesian g Q P φg,
      OMA.S_mo_455462.Proof.hoCoeq_isHoCartesian f g Q P φf φg⟩
  · intro I A B f g Q P φf φg i
    exact OMA.S_mo_455462.Proof.hoCoeq_isHoCartesian (f i) (g i) (Q i) (P i) (φf i) (φg i)
  · intro C D L R adj hpb A B Q A' B' Q' f g q f' g' q' pB pQ hq hq' hsq
    exact ⟨OMA.S_mo_455462.Proof.leftAdjoint_preservesCoequalizer L R adj f g q hq,
      OMA.S_mo_455462.Proof.leftAdjoint_preservesCoequalizer L R adj f' g' q' hq',
      hpb q' pB q pQ hsq⟩
  · exact ⟨OMA.S_mo_455462.Proof.hoCoeq_isHoCartesian
        (GrpdFunctor.id punitGrpd) (GrpdFunctor.id punitGrpd)
        boolFiber boolFiber (NatIso.refl _) boolNotNatIso,
      OMA.S_mo_455462.Proof.set_id_pullback,
      OMA.S_mo_455462.Proof.set_not_pullback,
      OMA.S_mo_455462.Proof.set_coeq_not_pullback⟩
