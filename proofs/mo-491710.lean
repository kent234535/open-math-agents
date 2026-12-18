import OMAStatements.S_mo_491710

namespace OMA.S_mo_491710.Proof

open OMA.S_mo_491710

/-!
## Section 1: `castHom`, Bijections, `OpLift`, and `LiftOver` Utilities
-/

private lemma castHom_rfl {C : Cat} {A B : C.Obj} (f : C.Hom A B) :
    castHom rfl rfl f = f := rfl

private lemma castHom_castHom {C : Cat} {A B A' B' A'' B'' : C.Obj}
    (hA : A = A') (hB : B = B') (hA' : A' = A'') (hB' : B' = B'') (f : C.Hom A B) :
    castHom hA' hB' (castHom hA hB f) = castHom (hA.trans hA') (hB.trans hB') f := by
  cases hA; cases hB; cases hA'; cases hB'; rfl

private lemma castHom_id_swap {C : Cat} {A B : C.Obj} (h : A = B) :
    castHom rfl h (C.id A) = castHom h.symm rfl (C.id B) := by
  cases h; rfl

private def castObj {S : Cat} (p : Diagram S TypeCat) {s₁ s₂ : S.Obj}
    (h : s₁ = s₂) (x : p.obj s₁) : p.obj s₂ := by
  cases h; exact x

private lemma comp_castHom_mid {C : Cat} {A B D A' B' D' : C.Obj}
    (hA : A = A') (hB : B = B') (hD : D = D')
    (g : C.Hom B D) (f : C.Hom A B) :
    C.comp (castHom hB hD g) (castHom hA hB f) = castHom hA hD (C.comp g f) := by
  cases hA; cases hB; cases hD; rfl

private lemma map_castHom {C D : Cat} (F : Functor C D) {A B A' B' : C.Obj}
    (hA : A = A') (hB : B = B') (f : C.Hom A B) :
    F.map (castHom hA hB f) = castHom (congrArg F.obj hA) (congrArg F.obj hB) (F.map f) := by
  cases hA; cases hB; rfl

private lemma bijective_comp {α β γ : Type} {g : β → γ} {f : α → β}
    (hg : IsBijective g) (hf : IsBijective f) : IsBijective (fun a => g (f a)) := by
  obtain ⟨gInv, hg1, hg2⟩ := hg
  obtain ⟨fInv, hf1, hf2⟩ := hf
  refine ⟨fun c => fInv (gInv c), fun a => ?_, fun c => ?_⟩
  · dsimp only; rw [hg1, hf1]
  · dsimp only; rw [hf2, hg2]

private lemma bijective_of_square {α β γ δ : Type}
    {f : α → β} {g : γ → δ} {e1 : α → γ} {e2 : β → δ}
    (he1 : IsBijective e1) (he2 : IsBijective e2)
    (hsq : ∀ a : α, e2 (f a) = g (e1 a)) (hg : IsBijective g) :
    IsBijective f := by
  obtain ⟨e1Inv, he1L, he1R⟩ := he1
  obtain ⟨e2Inv, he2L, he2R⟩ := he2
  obtain ⟨gInv, hgL, hgR⟩ := hg
  refine ⟨fun b => e1Inv (gInv (e2 b)), fun a => ?_, fun b => ?_⟩
  · dsimp only; rw [hsq a, hgL, he1L]
  · have h1 : e2 (f (e1Inv (gInv (e2 b)))) = e2 b := by
      rw [hsq, he1R, hgR]
    have h2 := congrArg e2Inv h1
    rw [he2L, he2L] at h2
    exact h2

private lemma liftOver_ext {B S : Cat} {g : Functor B S} {E : LeftFib S}
    {σ1 σ2 : LiftOver g E}
    (hObj : ∀ b : B.Obj, σ1.obj b = σ2.obj b)
    (hMor : ∀ {b₁ b₂ : B.Obj} (u : B.Hom b₁ b₂),
      castHom (hObj b₁) (hObj b₂) (σ1.map u) = σ2.map u) : σ1 = σ2 := by
  cases σ1 with
  | mk o1 oe1 m1 mi1 mc1 mp1 =>
    cases σ2 with
    | mk o2 oe2 m2 mi2 mc2 mp2 =>
      dsimp only at hObj hMor
      have ho : o1 = o2 := funext hObj
      subst ho
      have hm : @m1 = @m2 := by
        funext b₁ b₂ u
        exact hMor u
      subst hm
      rfl

/-!
## Section 2: Completeness of `TypeCat` and Characterization of Limit Cones
-/

private def typeLimCone {K : Cat} (D : Diagram K TypeCat) : Cone D (typeLimObj D) where
  leg := fun k x => x.1 k
  comm := fun u => funext fun x => x.2 u

private lemma typeLimCone_isLimit {K : Cat} (D : Diagram K TypeCat) :
    IsLimitCone (typeLimCone D) := by
  intro W d
  refine ⟨fun w => ⟨fun k => d.leg k w, fun u => congrFun (d.comm u) w⟩,
    fun _ => rfl, fun u' hu' => ?_⟩
  funext w
  apply Subtype.ext
  funext k
  exact congrFun (hu' k) w

private def coneToLim {K : Cat} {D : Diagram K TypeCat} {L : Type} (c : Cone D L) :
    L → typeLimObj D :=
  fun x => ⟨fun k => c.leg k x, fun u => congrFun (c.comm u) x⟩

private lemma type_isLimit_iff_bijective {K : Cat} {D : Diagram K TypeCat}
    {L : Type} (c : Cone D L) :
    IsLimitCone c ↔ IsBijective (coneToLim c) := by
  constructor
  · intro hc
    obtain ⟨ψ, hψ_comm, hψ_uniq⟩ := hc (typeLimObj D) (typeLimCone D)
    refine ⟨ψ, fun x => ?_, fun y => ?_⟩
    · have h1 : (fun z : L => ψ (coneToLim c z)) = TypeCat.id L := by
        obtain ⟨_, _, huniqL⟩ := hc L c
        have hcomp : ∀ k : K.Obj, TypeCat.comp (c.leg k) (fun z => ψ (coneToLim c z)) = c.leg k := by
          intro k
          funext z
          exact congrFun (hψ_comm k) (coneToLim c z)
        exact (huniqL _ hcomp).trans (huniqL (TypeCat.id L) (fun _ => rfl)).symm
      exact congrFun h1 x
    · apply Subtype.ext
      funext k
      exact congrFun (hψ_comm k) y
  · intro ⟨ψ, hψL, hψR⟩ W d
    refine ⟨fun w => ψ (coneToLim d w), fun k => ?_, fun u' hu' => ?_⟩
    · funext w
      have h := congrArg (fun z : typeLimObj D => z.1 k) (hψR (coneToLim d w))
      exact h
    · funext w
      have h1 : coneToLim c (u' w) = coneToLim d w := by
        apply Subtype.ext
        funext k
        exact congrFun (hu' k) w
      have h2 := congrArg ψ h1
      rw [hψL] at h2
      exact h2

private lemma typeLimitPreserved_iff_res_bijective {A B S : Cat}
    (f : Functor A B) (g : Functor B S) :
    TypeLimitPreserved f g ↔
      ∀ p : Diagram S TypeCat, IsBijective (typeLimRes f (p.precomp g)) := by
  constructor
  · intro hT p
    have hlim : IsLimitCone ((typeLimCone (p.precomp g)).whisker f) :=
      hT p (typeLimObj (p.precomp g)) (typeLimCone (p.precomp g)) (typeLimCone_isLimit _)
    exact (type_isLimit_iff_bijective _).mp hlim
  · intro hRes p L c hc
    have hcBij : IsBijective (coneToLim c) := (type_isLimit_iff_bijective c).mp hc
    have hcompBij : IsBijective (fun x : L => typeLimRes f (p.precomp g) (coneToLim c x)) :=
      bijective_comp (hRes p) hcBij
    exact (type_isLimit_iff_bijective (c.whisker f)).mpr hcompBij

/-!
## Section 3: Unstraightening, Straightening, and HTT Corollary 3.3.3.4
-/

private def unCat {S : Cat} (p : Diagram S TypeCat) : Cat where
  Obj := (s : S.Obj) × p.obj s
  Hom := fun e₁ e₂ => { u : S.Hom e₁.1 e₂.1 // p.map u e₁.2 = e₂.2 }
  id := fun e => ⟨S.id e.1, congrFun (p.map_id e.1) e.2⟩
  comp := fun v u => ⟨S.comp v.1 u.1, by rw [p.map_comp]; exact (congrArg (p.map v.1) u.2).trans v.2⟩
  id_comp := fun u => Subtype.ext (S.id_comp u.1)
  comp_id := fun u => Subtype.ext (S.comp_id u.1)
  assoc := fun w v u => Subtype.ext (S.assoc w.1 v.1 u.1)

private def unProj {S : Cat} (p : Diagram S TypeCat) : Functor (unCat p) S where
  obj := fun e => e.1
  map := fun u => u.1
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

private def unFib {S : Cat} (p : Diagram S TypeCat) : LeftFib S where
  E := unCat p
  proj := unProj p
  lift := fun e {s} u =>
    { tgt := ⟨s, p.map u e.2⟩
      tgt_eq := rfl
      mor := ⟨u, rfl⟩
      mor_eq := rfl }
  lift_uniq := fun e {s} u L => by
    cases L with
    | mk t te m me =>
      cases t with
      | mk s' x' =>
        cases m with
        | mk u' hu' =>
          dsimp only [unProj] at te me
          subst te
          rw [castHom_rfl] at me
          subst me
          have hEq : ∀ (y : p.obj s') (hy : p.map u' e.2 = y)
              (hme : castHom rfl rfl (⟨u', hy⟩ : (unCat p).Hom e ⟨s', y⟩).1 = u'),
              ({ tgt := ⟨s', y⟩, tgt_eq := rfl, mor := ⟨u', hy⟩, mor_eq := hme } :
                OpLift (unProj p) e u') =
              { tgt := ⟨s', p.map u' e.2⟩, tgt_eq := rfl, mor := ⟨u', rfl⟩, mor_eq := rfl } := by
            intro y hy
            cases hy
            intro _
            rfl
          exact hEq x' hu' _

private def unLiftToLim {B S : Cat} (g : Functor B S) (p : Diagram S TypeCat)
    (σ : LiftOver g (unFib p)) : typeLimObj (p.precomp g) :=
  ⟨fun b => castObj p (σ.obj_eq b) (σ.obj b).2, fun {b₁ b₂} u => by
    have h1 := (σ.map u).2
    have h2 : castHom (σ.obj_eq b₁) (σ.obj_eq b₂) (σ.map u).1 = g.map u := σ.map_proj u
    have hGen : ∀ {s₁ s₂ : S.Obj} (h₁ : (σ.obj b₁).1 = s₁) (h₂ : (σ.obj b₂).1 = s₂)
        (v : S.Hom (σ.obj b₁).1 (σ.obj b₂).1) (hv : p.map v (σ.obj b₁).2 = (σ.obj b₂).2),
        p.map (castHom h₁ h₂ v) (castObj p h₁ (σ.obj b₁).2) = castObj p h₂ (σ.obj b₂).2 := by
      intro s₁ s₂ h₁ h₂ v hv
      cases h₁; cases h₂
      exact hv
    show p.map (g.map u) (castObj p (σ.obj_eq b₁) (σ.obj b₁).2) = castObj p (σ.obj_eq b₂) (σ.obj b₂).2
    rw [← h2]
    exact hGen (σ.obj_eq b₁) (σ.obj_eq b₂) (σ.map u).1 h1⟩

private def unLimToLift {B S : Cat} (g : Functor B S) (p : Diagram S TypeCat)
    (x : typeLimObj (p.precomp g)) : LiftOver g (unFib p) where
  obj := fun b => ⟨g.obj b, x.1 b⟩
  obj_eq := fun _ => rfl
  map := fun u => ⟨g.map u, x.2 u⟩
  map_id := fun b => Subtype.ext (g.map_id b)
  map_comp := fun v u => Subtype.ext (g.map_comp v u)
  map_proj := fun _ => rfl

private lemma unLimToLift_bijective {B S : Cat} (g : Functor B S) (p : Diagram S TypeCat) :
    IsBijective (unLimToLift g p) := by
  refine ⟨unLiftToLim g p, fun x => ?_, fun σ => ?_⟩
  · apply Subtype.ext
    funext b
    rfl
  · refine liftOver_ext (fun b => ?_) (fun {b₁ b₂} u => ?_)
    · have hobj : ∀ (e : (unCat p).Obj) (he : e.1 = g.obj b),
          (⟨g.obj b, castObj p he e.2⟩ : (unCat p).Obj) = e := by
        intro ⟨s, y⟩ he
        dsimp only at he
        subst he
        rfl
      exact hobj (σ.obj b) (σ.obj_eq b)
    · have hGen : ∀ {e₁ e₂ e₁' e₂' : (unCat p).Obj} (h1 : e₁ = e₁') (h2 : e₂ = e₂')
          (m1 : (unCat p).Hom e₁ e₂) (m2 : (unCat p).Hom e₁' e₂'),
          castHom (congrArg Sigma.fst h1) (congrArg Sigma.fst h2) m1.1 = m2.1 →
          castHom h1 h2 m1 = m2 := by
        intro e₁ e₂ e₁' e₂' h1 h2 m1 m2 hval
        cases h1; cases h2
        exact Subtype.ext hval
      apply hGen
      have hproj := σ.map_proj u
      have hcast := congrArg (castHom (σ.obj_eq b₁).symm (σ.obj_eq b₂).symm) hproj
      rw [castHom_castHom, castHom_rfl] at hcast
      exact hcast.symm

private def stFunctor {S : Cat} (E : LeftFib S) : Diagram S TypeCat where
  obj := fun s => { e : E.E.Obj // E.proj.obj e = s }
  map := fun {s₁ s₂} u e =>
    let L := E.lift e.1 (castHom e.2.symm rfl u)
    ⟨L.tgt, L.tgt_eq⟩
  map_id := fun s => funext fun ⟨e, he⟩ => by
    let L_id : OpLift E.proj e (castHom he.symm rfl (S.id s)) :=
      { tgt := e
        tgt_eq := he
        mor := E.E.id e
        mor_eq := by
          rw [E.proj.map_id]
          cases he
          rfl }
    have huniq := E.lift_uniq e (castHom he.symm rfl (S.id s)) L_id
    exact Subtype.ext (congrArg OpLift.tgt huniq).symm
  map_comp := fun {s₁ s₂ s₃} v u => funext fun ⟨e, he⟩ => by
    let L1 := E.lift e (castHom he.symm rfl u)
    let L2 := E.lift L1.tgt (castHom L1.tgt_eq.symm rfl v)
    let Lcomp : OpLift E.proj e (castHom he.symm rfl (S.comp v u)) :=
      { tgt := L2.tgt
        tgt_eq := L2.tgt_eq
        mor := E.E.comp L2.mor L1.mor
        mor_eq := by
          rw [E.proj.map_comp]
          have h1 : E.proj.map L1.mor = castHom rfl L1.tgt_eq.symm (castHom he.symm rfl u) := by
            have := congrArg (castHom rfl L1.tgt_eq.symm) L1.mor_eq
            rw [castHom_castHom, castHom_rfl] at this
            exact this
          have h2 : E.proj.map L2.mor = castHom rfl L2.tgt_eq.symm (castHom L1.tgt_eq.symm rfl v) := by
            have := congrArg (castHom rfl L2.tgt_eq.symm) L2.mor_eq
            rw [castHom_castHom, castHom_rfl] at this
            exact this
          rw [h1, h2, castHom_castHom, castHom_castHom, comp_castHom_mid, castHom_castHom] }
    have huniq := E.lift_uniq e (castHom he.symm rfl (S.comp v u)) Lcomp
    exact Subtype.ext (congrArg OpLift.tgt huniq).symm

private def stLiftToLim {B S : Cat} (g : Functor B S) (E : LeftFib S)
    (σ : LiftOver g E) : typeLimObj ((stFunctor E).precomp g) :=
  ⟨fun b => ⟨σ.obj b, σ.obj_eq b⟩, fun {b₁ b₂} u => by
    let Lσ : OpLift E.proj (σ.obj b₁) (castHom (σ.obj_eq b₁).symm rfl (g.map u)) :=
      { tgt := σ.obj b₂
        tgt_eq := σ.obj_eq b₂
        mor := σ.map u
        mor_eq := by
          have h := congrArg (castHom (σ.obj_eq b₁).symm rfl) (σ.map_proj u)
          rw [castHom_castHom] at h
          exact h }
    have huniq := E.lift_uniq (σ.obj b₁) (castHom (σ.obj_eq b₁).symm rfl (g.map u)) Lσ
    exact Subtype.ext (congrArg OpLift.tgt huniq).symm⟩

private def stLimToLift {B S : Cat} (g : Functor B S) (E : LeftFib S)
    (x : typeLimObj ((stFunctor E).precomp g)) : LiftOver g E where
  obj := fun b => (x.1 b).1
  obj_eq := fun b => (x.1 b).2
  map := fun {b₁ b₂} u =>
    let L := E.lift (x.1 b₁).1 (castHom (x.1 b₁).2.symm rfl (g.map u))
    castHom rfl (congrArg Subtype.val (x.2 u)) L.mor
  map_id := fun b => by
    let u0 := castHom (x.1 b).2.symm rfl (g.map (B.id b))
    let L_id : OpLift E.proj (x.1 b).1 u0 :=
      { tgt := (x.1 b).1
        tgt_eq := (x.1 b).2
        mor := E.E.id (x.1 b).1
        mor_eq := by
          rw [E.proj.map_id]
          dsimp only [u0]
          rw [g.map_id]
          exact castHom_id_swap (x.1 b).2 }
    have huniq := E.lift_uniq (x.1 b).1 u0 L_id
    have hmor : ∀ {L1 L2 : OpLift E.proj (x.1 b).1 u0} (h : L1 = L2)
        (ht : L2.tgt = (x.1 b).1) (ht1 : L1.tgt = (x.1 b).1),
        castHom rfl ht L2.mor = castHom rfl ht1 L1.mor := by
      intro L1 L2 h ht ht1
      subst h
      rfl
    exact (hmor huniq (congrArg Subtype.val (x.2 (B.id b))) rfl).trans (castHom_rfl _)
  map_comp := fun {b₁ b₂ b₃} v u => by
    let e1 := (x.1 b₁).1
    let he1 := (x.1 b₁).2
    let e2 := (x.1 b₂).1
    let he2 := (x.1 b₂).2
    let e3 := (x.1 b₃).1
    let he3 := (x.1 b₃).2
    let L1 := E.lift e1 (castHom he1.symm rfl (g.map u))
    let L2 := E.lift e2 (castHom he2.symm rfl (g.map v))
    have ht1 : L1.tgt = e2 := congrArg Subtype.val (x.2 u)
    have ht2 : L2.tgt = e3 := congrArg Subtype.val (x.2 v)
    let m1 : E.E.Hom e1 e2 := castHom rfl ht1 L1.mor
    let m2 : E.E.Hom e2 e3 := castHom rfl ht2 L2.mor
    let Lcomp : OpLift E.proj e1 (castHom he1.symm rfl (g.map (B.comp v u))) :=
      { tgt := e3
        tgt_eq := he3
        mor := E.E.comp m2 m1
        mor_eq := by
          rw [E.proj.map_comp]
          have hm1 : E.proj.map m1 = castHom rfl he2.symm (castHom he1.symm rfl (g.map u)) := by
            dsimp only [m1]
            rw [map_castHom]
            have h := congrArg (castHom rfl he2.symm) L1.mor_eq
            rw [castHom_castHom] at h
            exact h
          have hm2 : E.proj.map m2 = castHom rfl he3.symm (castHom he2.symm rfl (g.map v)) := by
            dsimp only [m2]
            rw [map_castHom]
            have h := congrArg (castHom rfl he3.symm) L2.mor_eq
            rw [castHom_castHom] at h
            exact h
          rw [hm1, hm2, castHom_castHom, castHom_castHom, comp_castHom_mid, castHom_castHom, g.map_comp] }
    have huniq := E.lift_uniq e1 (castHom he1.symm rfl (g.map (B.comp v u))) Lcomp
    have hmor : ∀ {La Lb : OpLift E.proj e1 (castHom he1.symm rfl (g.map (B.comp v u)))}
        (h : La = Lb) (htb : Lb.tgt = e3) (hta : La.tgt = e3),
        castHom rfl htb Lb.mor = castHom rfl hta La.mor := by
      intro La Lb h htb hta
      subst h
      rfl
    exact (hmor huniq (congrArg Subtype.val (x.2 (B.comp v u))) rfl).trans (castHom_rfl _)
  map_proj := fun {b₁ b₂} u => by
    let L := E.lift (x.1 b₁).1 (castHom (x.1 b₁).2.symm rfl (g.map u))
    have h1 := congrArg (castHom (x.1 b₁).2 (x.1 b₂).2)
      (map_castHom E.proj rfl (congrArg Subtype.val (x.2 u)) L.mor)
    have h2 := h1.trans (castHom_castHom _ _ _ _ _)
    have h3 := congrArg (castHom (x.1 b₁).2 rfl) L.mor_eq
    rw [castHom_castHom, castHom_castHom, castHom_rfl] at h3
    exact h2.trans h3

private lemma stLiftToLim_bijective {B S : Cat} (g : Functor B S) (E : LeftFib S) :
    IsBijective (stLiftToLim g E) := by
  refine ⟨stLimToLift g E, fun σ => ?_, fun x => ?_⟩
  · refine liftOver_ext (fun _ => rfl) (fun {b₁ b₂} u => ?_)
    dsimp only [stLimToLift, stLiftToLim]
    rw [castHom_rfl]
    let u0 := castHom (σ.obj_eq b₁).symm rfl (g.map u)
    let Lσ : OpLift E.proj (σ.obj b₁) u0 :=
      { tgt := σ.obj b₂
        tgt_eq := σ.obj_eq b₂
        mor := σ.map u
        mor_eq := by
          have h := congrArg (castHom (σ.obj_eq b₁).symm rfl) (σ.map_proj u)
          rw [castHom_castHom] at h
          exact h }
    have huniq := E.lift_uniq (σ.obj b₁) u0 Lσ
    have hmor : ∀ {La Lb : OpLift E.proj (σ.obj b₁) u0} (h : La = Lb)
        (htb : Lb.tgt = σ.obj b₂) (hta : La.tgt = σ.obj b₂),
        castHom rfl htb Lb.mor = castHom rfl hta La.mor := by
      intro La Lb h htb hta
      subst h
      rfl
    exact (hmor huniq _ rfl).trans (castHom_rfl _)
  · apply Subtype.ext
    funext b
    rfl

private theorem cor_3_3_3_4 {S : Cat} (E : LeftFib S) :
    ∃ (St : Diagram S TypeCat),
      ∀ {A B : Cat} (f : Functor A B) (g : Functor B S),
        ∃ (toB : LiftOver g E → typeLimObj (St.precomp g))
          (toA : LiftOver (Functor.comp g f) E → typeLimObj (St.precomp (Functor.comp g f))),
          IsBijective toB ∧ IsBijective toA ∧
          ∀ σ : LiftOver g E, toA (σ.precomp f) = typeLimRes f (St.precomp g) (toB σ) :=
  ⟨stFunctor E, fun f g =>
    ⟨stLiftToLim g E, stLiftToLim (Functor.comp g f) E,
      stLiftToLim_bijective g E, stLiftToLim_bijective (Functor.comp g f) E,
      fun _ => rfl⟩⟩

/-!
## Section 4: HTT Lemma 5.1.5.4 — `(1) ↔ (3)` and `(3) ↔ (2)` (Yoneda `j_C`)
-/

private lemma covariantEquiv_iff_typeLimitPreserved {A B S : Cat}
    (f : Functor A B) (g : Functor B S) :
    CovariantEquiv f g ↔ TypeLimitPreserved f g := by
  rw [typeLimitPreserved_iff_res_bijective]
  constructor
  · intro hCov p
    exact bijective_of_square (unLimToLift_bijective g p)
      (unLimToLift_bijective (Functor.comp g f) p)
      (fun _ => rfl)
      (hCov (unFib p))
  · intro hRes E
    exact bijective_of_square (stLiftToLim_bijective g E)
      (stLiftToLim_bijective (Functor.comp g f) E)
      (fun _ => rfl)
      (hRes (stFunctor E))

private def yonedaDiagram {K : Cat} {C : LocSmallCat} (D : Diagram K C) (c : C.Obj) :
    Diagram K TypeCat where
  obj := fun k => C.Hom c (D.obj k)
  map := fun u h => C.comp (D.map u) h
  map_id := fun k => funext fun h => by rw [D.map_id, C.id_comp]; rfl
  map_comp := fun v u => funext fun h => by rw [D.map_comp, C.assoc]; rfl

private def yonedaCone {K : Cat} {C : LocSmallCat} {D : Diagram K C} {L : C.Obj}
    (c : Cone D L) (X : C.Obj) : Cone (yonedaDiagram D X) (C.Hom X L) where
  leg := fun k h => C.comp (c.leg k) h
  comm := fun u => funext fun h => by
    change C.comp (D.map u) (C.comp (c.leg _) h) = C.comp (c.leg _) h
    rw [← C.assoc, c.comm u]

private lemma isLimitCone_iff_yoneda {K : Cat} {C : LocSmallCat} {D : Diagram K C}
    {L : C.Obj} (c : Cone D L) :
    IsLimitCone c ↔ ∀ X : C.Obj, IsLimitCone (yonedaCone c X) := by
  constructor
  · intro hc X
    rw [type_isLimit_iff_bijective]
    refine ⟨fun y => (hc X ⟨y.1, fun u => y.2 u⟩).choose, ?_, ?_⟩
    · intro h
      have hspec := (hc X ⟨(coneToLim (yonedaCone c X) h).1, fun u => (coneToLim (yonedaCone c X) h).2 u⟩).choose_spec
      exact (hspec.2 h (fun _ => rfl)).symm
    · intro y
      apply Subtype.ext
      funext k
      exact (hc X ⟨y.1, fun u => y.2 u⟩).choose_spec.1 k
  · intro hY W d
    have hBij := (type_isLimit_iff_bijective (yonedaCone c W)).mp (hY W)
    obtain ⟨ψ, hψL, hψR⟩ := hBij
    let dLim : typeLimObj (yonedaDiagram D W) := ⟨d.leg, fun u => d.comm u⟩
    refine ⟨ψ dLim, fun k => ?_, fun u' hu' => ?_⟩
    · exact congrArg (fun z : typeLimObj (yonedaDiagram D W) => z.1 k) (hψR dLim)
    · have h1 : coneToLim (yonedaCone c W) u' = dLim := by
        apply Subtype.ext
        funext k
        exact hu' k
      have h2 := congrArg ψ h1
      rw [hψL] at h2
      exact h2

private lemma allCatLimitPreserved_iff_typeLimitPreserved {A B S : Cat}
    (f : Functor A B) (g : Functor B S) :
    AllCatLimitPreserved f g ↔ TypeLimitPreserved f g := by
  constructor
  · intro hAll p L c hc
    exact hAll TypeCat p L c hc
  · intro hType C p L c hc
    rw [isLimitCone_iff_yoneda]
    intro X
    have hYonC : IsLimitCone (yonedaCone c X) := (isLimitCone_iff_yoneda c).mp hc X
    exact hType (yonedaDiagram p X) (C.Hom X L) (yonedaCone c X) hYonC

private theorem htt_lemma_5_1_5_4 {A B S : Cat} (f : Functor A B) (g : Functor B S) :
    (CovariantEquiv f g ↔ AllCatLimitPreserved f g) ∧
    (AllCatLimitPreserved f g ↔ TypeLimitPreserved f g) := by
  have h13 := covariantEquiv_iff_typeLimitPreserved f g
  have h23 := allCatLimitPreserved_iff_typeLimitPreserved f g
  exact ⟨h13.trans h23.symm, h23⟩

/-!
## Section 5: Concrete Positive and Negative Benchmarks on `[1]`
-/

private theorem arrowInit_covariantEquiv :
    CovariantEquiv arrowInit (Functor.id arrowCat) := by
  rw [covariantEquiv_iff_typeLimitPreserved, typeLimitPreserved_iff_res_bijective]
  intro p
  let f01 : arrowCat.Hom false true := PLift.up (Or.inl rfl)
  refine ⟨fun x => ⟨fun b => match b with
      | false => x.1 ()
      | true => p.map f01 (x.1 ()),
      fun {k₁ k₂} u => by
        cases k₁ <;> cases k₂
        · exact congrFun (p.map_id false) (x.1 ())
        · rfl
        · cases u with
          | up h => cases h with
            | inl h1 => exact False.elim (Bool.noConfusion h1)
            | inr h2 => exact False.elim (Bool.noConfusion h2)
        · exact congrFun (p.map_id true) (p.map f01 (x.1 ()))⟩,
    fun y => ?_, fun x => ?_⟩
  · apply Subtype.ext
    funext b
    cases b
    · rfl
    · exact y.2 f01
  · apply Subtype.ext
    funext u
    cases u
    rfl

private theorem arrowTerm_not_covariantEquiv :
    ¬ CovariantEquiv arrowTerm (Functor.id arrowCat) := by
  intro hCov
  have hRes := (typeLimitPreserved_iff_res_bijective arrowTerm (Functor.id arrowCat)).mp
    ((covariantEquiv_iff_typeLimitPreserved arrowTerm (Functor.id arrowCat)).mp hCov)
  let p : Diagram arrowCat TypeCat :=
    { obj := fun b => match b with | false => Bool | true => Unit
      map := fun {X Y} u => match X, Y, u with
        | false, false, _ => fun b => b
        | false, true, _ => fun _ => ()
        | true, true, _ => fun _ => ()
        | true, false, PLift.up h => False.elim (by cases h with | inl h1 => exact Bool.noConfusion h1 | inr h2 => exact Bool.noConfusion h2)
      map_id := fun X => by cases X <;> rfl
      map_comp := fun {X Y Z} v u => by
        cases X <;> cases Y <;> cases Z
        · rfl
        · rfl
        · cases v with | up h => cases h with | inl h1 => exact False.elim (Bool.noConfusion h1) | inr h2 => exact False.elim (Bool.noConfusion h2)
        · rfl
        · cases u with | up h => cases h with | inl h1 => exact False.elim (Bool.noConfusion h1) | inr h2 => exact False.elim (Bool.noConfusion h2)
        · cases u with | up h => cases h with | inl h1 => exact False.elim (Bool.noConfusion h1) | inr h2 => exact False.elim (Bool.noConfusion h2)
        · cases v with | up h => cases h with | inl h1 => exact False.elim (Bool.noConfusion h1) | inr h2 => exact False.elim (Bool.noConfusion h2)
        · rfl }
  obtain ⟨ψ, hψL, _⟩ := hRes p
  let xF : typeLimObj (p.precomp (Functor.id arrowCat)) :=
    ⟨fun b => match b with | false => false | true => (),
      fun {k₁ k₂} u => by
        cases k₁ <;> cases k₂
        · rfl
        · rfl
        · cases u with | up h => cases h with | inl h1 => exact False.elim (Bool.noConfusion h1) | inr h2 => exact False.elim (Bool.noConfusion h2)
        · rfl⟩
  let xT : typeLimObj (p.precomp (Functor.id arrowCat)) :=
    ⟨fun b => match b with | false => true | true => (),
      fun {k₁ k₂} u => by
        cases k₁ <;> cases k₂
        · rfl
        · rfl
        · cases u with | up h => cases h with | inl h1 => exact False.elim (Bool.noConfusion h1) | inr h2 => exact False.elim (Bool.noConfusion h2)
        · rfl⟩
  have hSame : typeLimRes arrowTerm (p.precomp (Functor.id arrowCat)) xF =
      typeLimRes arrowTerm (p.precomp (Functor.id arrowCat)) xT := by
    apply Subtype.ext
    funext u
    rfl
  have hEq : xF = xT := by
    have h1 := congrArg ψ hSame
    rw [hψL, hψL] at h1
    exact h1
  have hBool : false = true := congrArg (fun z : typeLimObj (p.precomp (Functor.id arrowCat)) => z.1 false) hEq
  exact Bool.noConfusion hBool

end OMA.S_mo_491710.Proof

theorem OMA.solution : type_of% @OMA.S_mo_491710.main :=
  ⟨fun f g => OMA.S_mo_491710.Proof.htt_lemma_5_1_5_4 f g,
   fun E => OMA.S_mo_491710.Proof.cor_3_3_3_4 E,
   OMA.S_mo_491710.Proof.arrowInit_covariantEquiv,
   OMA.S_mo_491710.Proof.arrowTerm_not_covariantEquiv⟩
