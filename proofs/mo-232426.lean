import OMAStatements.S_mo_232426

open OMA.S_mo_232426

namespace OMA.P_mo_232426

/-! ## 1. Transport, Groupoid, and Functoriality Helpers -/

private theorem ndrec_ndrec {α : Type} {P : α → Type} {a b c : α}
    (x : P a) (h₁ : a = b) (h₂ : b = c) :
    Eq.ndrec (Eq.ndrec x h₁) h₂ = Eq.ndrec x (h₁.trans h₂) := by
  cases h₁; cases h₂; rfl

private theorem ndrec_inj {α : Type} {P : α → Type} {a b : α}
    (x y : P a) (h : a = b) (heq : Eq.ndrec x h = Eq.ndrec y h) : x = y := by
  cases h; exact heq

private theorem ndrec_const {α β : Type} {a b : α} (x : β) (h : a = b) :
    Eq.ndrec (motive := fun _ => β) x h = x := by
  cases h; rfl

private theorem slice_res_ndrec {C : Site} {T U' U : C.Obj} (P : SliceSheaf C T)
    {v₁ v₂ : C.Hom U T} (h : v₁ = v₂) (k : C.Hom U' U) (x : P.val v₁) :
    P.res k (Eq.ndrec x h) = Eq.ndrec (P.res k x) (congrArg (fun w => C.comp w k) h) := by
  cases h; rfl

private theorem torsor_smul_ndrec {C : Site} {G : GroupSheaf C} {T U : C.Obj}
    (P : GTorsor G T) {v₁ v₂ : C.Hom U T} (h : v₁ = v₂)
    (g : G.sheaf.val U) (p : P.slice.val v₁) :
    P.smul g (Eq.ndrec p h) = Eq.ndrec (P.smul g p) h := by
  cases h; rfl

private theorem equivMap_ndrec {C : Site} {G : GroupSheaf C} {X : GSheaf G} {T U : C.Obj}
    {P : GTorsor G T} (m : EquivMap P X) {v₁ v₂ : C.Hom U T} (h : v₁ = v₂) (p : P.slice.val v₁) :
    m.toFun v₂ (Eq.ndrec p h) = m.toFun v₁ p := by
  cases h; rfl

private theorem quotientIso_ndrec {C : Site} {G : GroupSheaf C} {X : GSheaf G} {T U : C.Obj}
    {a b : QuotientObj X T} (φ : QuotientIso a b) {v₁ v₂ : C.Hom U T} (h : v₁ = v₂)
    (p : a.torsor.slice.val v₁) :
    φ.toFun v₂ (Eq.ndrec p h) = Eq.ndrec (φ.toFun v₁ p) h := by
  cases h; rfl

private theorem quotientIso_ext {C : Site} {G : GroupSheaf C} {X : GSheaf G} {T : C.Obj}
    {a b : QuotientObj X T} {φ₁ φ₂ : QuotientIso a b}
    (h : ∀ {U} (v : C.Hom U T) (p : a.torsor.slice.val v), φ₁.toFun v p = φ₂.toFun v p) :
    φ₁ = φ₂ := by
  cases φ₁ with | mk f₁ n₁ e₁ c₁ =>
  cases φ₂ with | mk f₂ n₂ e₂ c₂ =>
  have hf : @f₁ = @f₂ := by
    funext U v p
    exact h v p
  subst hf
  rfl

private theorem stack_isoComp_inj_left {C : Site} (S : Stack C) {T : C.Obj}
    {x y z : S.Obj T} (ψ : S.Iso y z) {φ₁ φ₂ : S.Iso x y}
    (h : S.isoComp ψ φ₁ = S.isoComp ψ φ₂) : φ₁ = φ₂ := by
  have h1 := congrArg (S.isoComp (S.isoInv ψ)) h
  rw [← S.isoComp_assoc, ← S.isoComp_assoc, S.isoInv_comp, S.isoId_comp, S.isoId_comp] at h1
  exact h1

private theorem stack_isoComp_inj_right {C : Site} (S : Stack C) {T : C.Obj}
    {x y z : S.Obj T} {ψ₁ ψ₂ : S.Iso y z} (φ : S.Iso x y)
    (h : S.isoComp ψ₁ φ = S.isoComp ψ₂ φ) : ψ₁ = ψ₂ := by
  have h1 := congrArg (fun u => S.isoComp u (S.isoInv φ)) h
  rw [S.isoComp_assoc, S.isoComp_assoc, S.isoComp_inv, S.isoComp_id, S.isoComp_id] at h1
  exact h1

private theorem map_inv_apply {C : Site} {G : GroupSheaf C} {Y_stack : Stack C} {X : GSheaf G}
    (F : StackMorphism Y_stack X) {T U : C.Obj} {x y : Y_stack.Obj T}
    (φ : Y_stack.Iso x y) (v : C.Hom U T) (p : (F.obj x).torsor.slice.val v) :
    (F.map (Y_stack.isoInv φ)).toFun v ((F.map φ).toFun v p) = p := by
  exact congrArg (fun (q : QuotientIso (F.obj x) (F.obj x)) => q.toFun v p)
    ((F.map_comp (Y_stack.isoInv φ) φ).symm.trans
      ((congrArg F.map (Y_stack.isoInv_comp φ)).trans (F.map_id x)))

private theorem map_pullComp_inv {C : Site} {G : GroupSheaf C} {Y_stack : Stack C} {X : GSheaf G}
    (F : StackMorphism Y_stack X) {A B D U : C.Obj}
    (g : C.Hom B D) (f : C.Hom A B) (x : Y_stack.Obj D)
    (v : C.Hom U A) (p : (F.obj x).torsor.slice.val (C.comp (C.comp g f) v)) :
    (F.map (Y_stack.isoInv (Y_stack.pullComp g f x))).toFun v
      ((F.pullCompat f (Y_stack.pull g x)).toFun v
        ((F.pullCompat g x).toFun (C.comp f v) (Eq.ndrec p (C.comp_assoc g f v)))) =
    (F.pullCompat (C.comp g f) x).toFun v p := by
  rw [← F.pullCompat_comp g f x v p, map_inv_apply]

private theorem map_eqPull {C : Site} {G : GroupSheaf C} {Y_stack : Stack C} {X : GSheaf G}
    (F : StackMorphism Y_stack X) {A B U : C.Obj} {f₁ f₂ : C.Hom A B} (e : f₁ = f₂)
    (x : Y_stack.Obj B) (v : C.Hom U A) (p : (F.obj x).torsor.slice.val (C.comp f₁ v)) :
    (F.map (e ▸ Y_stack.isoId (Y_stack.pull f₁ x))).toFun v ((F.pullCompat f₁ x).toFun v p) =
      (F.pullCompat f₂ x).toFun v (Eq.ndrec p (congrArg (fun w => C.comp w v) e)) := by
  cases e
  exact congrArg (fun (q : QuotientIso (F.obj (Y_stack.pull f₁ x)) (F.obj (Y_stack.pull f₁ x))) =>
    q.toFun v ((F.pullCompat f₁ x).toFun v p)) (F.map_id (Y_stack.pull f₁ x))

private theorem pullCompat_nat_apply {C : Site} {G : GroupSheaf C} {Y_stack : Stack C}
    {X : GSheaf G} (F : StackMorphism Y_stack X) {T' T U : C.Obj}
    (f : C.Hom T' T) {x y : Y_stack.Obj T} (φ : Y_stack.Iso x y)
    (v : C.Hom U T') (p : (F.obj x).torsor.slice.val (C.comp f v)) :
    (F.map (Y_stack.pullMap f φ)).toFun v ((F.pullCompat f x).toFun v p) =
      (F.pullCompat f y).toFun v ((F.map φ).toFun (C.comp f v) p) := by
  exact congrArg (fun q => q.toFun v p) (F.pullCompat_nat f φ)

private theorem quotientIso_toFun_inj {C : Site} {G : GroupSheaf C} {X : GSheaf G} {T U : C.Obj}
    {a b : QuotientObj X T} (φ : QuotientIso a b) (v : C.Hom U T)
    {p₁ p₂ : a.torsor.slice.val v} (h : φ.toFun v p₁ = φ.toFun v p₂) : p₁ = p₂ := by
  let g := a.torsor.trans p₁ p₂
  have hg : b.torsor.smul g.1 (φ.toFun v p₁) = b.torsor.smul G.one (φ.toFun v p₁) := by
    rw [← φ.equivariant, g.2, b.torsor.one_smul, h]
  have h1 : g.1 = G.one := b.torsor.free g.1 G.one (φ.toFun v p₁) hg
  rw [← g.2, h1, a.torsor.one_smul]

private theorem eta_trivial_eq {C : Site} {G : GroupSheaf C} {X : GSheaf G} {T U : C.Obj}
    {a : QuotientObj X T} {x : X.sheaf.val T}
    (φ : QuotientIso (quotientMap X x) a) (v : C.Hom U T) (g : G.sheaf.val U) :
    φ.toFun v g = a.torsor.smul g (φ.toFun v G.one) := by
  have h := φ.equivariant v g G.one
  change φ.toFun v (G.mul g G.one) = a.torsor.smul g (φ.toFun v G.one) at h
  rw [G.mul_one] at h
  exact h

private theorem eta_natural_one {C : Site} {G : GroupSheaf C} {X : GSheaf G} {T U : C.Obj}
    {a : QuotientObj X T} {x : X.sheaf.val T}
    (φ : QuotientIso (quotientMap X x) a) (v : C.Hom U T) :
    φ.toFun v G.one = Eq.ndrec (a.torsor.slice.res v (φ.toFun (C.id T) G.one)) (C.id_comp v) := by
  have h := φ.natural (C.id T) v G.one
  change φ.toFun (C.comp (C.id T) v) (G.sheaf.res v G.one) =
    a.torsor.slice.res v (φ.toFun (C.id T) G.one) at h
  rw [G.res_one] at h
  have h2 := quotientIso_ndrec φ (C.id_comp v) (G.one : (quotientMap X x).torsor.slice.val (C.comp (C.id T) v))
  have nc : Eq.ndrec (motive := fun _ => G.sheaf.val U) G.one (C.id_comp v) = G.one :=
    ndrec_const G.one (C.id_comp v)
  change φ.toFun v (Eq.ndrec (motive := fun _ => G.sheaf.val U) G.one (C.id_comp v)) =
    Eq.ndrec (φ.toFun (C.comp (C.id T) v) G.one) (C.id_comp v) at h2
  rw [nc, h] at h2
  exact h2

/-! ## 2. Canonical `G`-Action on `Y`, Equivariance of `pr1`, and Cocycle `psi` -/

private def rightMulIso {C : Site} {G : GroupSheaf C} {Y_stack : Stack C} {X : GSheaf G}
    {F : StackMorphism Y_stack X} (R : RepFiberProd F) {T : C.Obj}
    (g : G.sheaf.val T) (y₀ : R.Y.val T) :
    QuotientIso (quotientMap X (X.act.smul g (R.pr1.app y₀))) (F.obj (R.pr2 y₀)) where
  toFun v h := (R.eta y₀).toFun v (G.mul h (G.sheaf.res v g))
  natural v k (h : G.sheaf.val _) := by
    change (R.eta y₀).toFun (C.comp v k) (G.mul (G.sheaf.res k h) (G.sheaf.res (C.comp v k) g)) =
      (F.obj (R.pr2 y₀)).torsor.slice.res k ((R.eta y₀).toFun v (G.mul h (G.sheaf.res v g)))
    rw [G.sheaf.res_comp, ← G.res_mul]
    exact (R.eta y₀).natural v k (G.mul h (G.sheaf.res v g))
  equivariant v k (h : G.sheaf.val _) := by
    change (R.eta y₀).toFun v (G.mul (G.mul k h) (G.sheaf.res v g)) =
      (F.obj (R.pr2 y₀)).torsor.smul k ((R.eta y₀).toFun v (G.mul h (G.sheaf.res v g)))
    rw [G.mul_assoc]
    exact (R.eta y₀).equivariant v k (G.mul h (G.sheaf.res v g))
  compat_map v (h : G.sheaf.val _) := by
    have hc := (R.eta y₀).compat_map v (G.mul h (G.sheaf.res v g))
    change (F.obj (R.pr2 y₀)).map.toFun v ((R.eta y₀).toFun v (G.mul h (G.sheaf.res v g))) =
      X.act.smul (G.mul h (G.sheaf.res v g)) (X.sheaf.res v (R.pr1.app y₀)) at hc
    change (F.obj (R.pr2 y₀)).map.toFun v ((R.eta y₀).toFun v (G.mul h (G.sheaf.res v g))) =
      X.act.smul h (X.sheaf.res v (X.act.smul g (R.pr1.app y₀)))
    rw [hc, X.act.mul_smul, X.act.res_smul]

private def actLift {C : Site} {G : GroupSheaf C} {Y_stack : Stack C} {X : GSheaf G}
    {F : StackMorphism Y_stack X} (R : RepFiberProd F) {T : C.Obj}
    (g : G.sheaf.val T) (y₀ : R.Y.val T) :=
  R.lift ⟨X.act.smul g (R.pr1.app y₀), R.pr2 y₀, rightMulIso R g y₀⟩

private def smulY {C : Site} {G : GroupSheaf C} {Y_stack : Stack C} {X : GSheaf G}
    {F : StackMorphism Y_stack X} (R : RepFiberProd F) {T : C.Obj}
    (g : G.sheaf.val T) (y₀ : R.Y.val T) : R.Y.val T :=
  (actLift R g y₀).y0

private def psiY {C : Site} {G : GroupSheaf C} {Y_stack : Stack C} {X : GSheaf G}
    {F : StackMorphism Y_stack X} (R : RepFiberProd F) {T : C.Obj}
    (g : G.sheaf.val T) (y₀ : R.Y.val T) :
    Y_stack.Iso (R.pr2 (smulY R g y₀)) (R.pr2 y₀) :=
  (actLift R g y₀).phi

private theorem pr1_smulY {C : Site} {G : GroupSheaf C} {Y_stack : Stack C} {X : GSheaf G}
    {F : StackMorphism Y_stack X} (R : RepFiberProd F) {T : C.Obj}
    (g : G.sheaf.val T) (y₀ : R.Y.val T) :
    R.pr1.app (smulY R g y₀) = X.act.smul g (R.pr1.app y₀) :=
  (actLift R g y₀).pr1_eq

private theorem psiY_compat {C : Site} {G : GroupSheaf C} {Y_stack : Stack C} {X : GSheaf G}
    {F : StackMorphism Y_stack X} (R : RepFiberProd F) {T U : C.Obj}
    (g : G.sheaf.val T) (y₀ : R.Y.val T) (v : C.Hom U T) (h : G.sheaf.val U) :
    (F.map (psiY R g y₀)).toFun v ((R.eta (smulY R g y₀)).toFun v h) =
      (R.eta y₀).toFun v (G.mul h (G.sheaf.res v g)) :=
  (actLift R g y₀).compat v h

private theorem one_smulY {C : Site} {G : GroupSheaf C} {Y_stack : Stack C} {X : GSheaf G}
    {F : StackMorphism Y_stack X} (R : RepFiberProd F) {T : C.Obj} (y₀ : R.Y.val T) :
    smulY R G.one y₀ = y₀ := by
  apply R.lift_unique_obj (psiY R G.one y₀)
  · rw [pr1_smulY, X.act.one_smul]
  · intro U v h
    rw [psiY_compat, G.res_one, G.mul_one]

private theorem mul_smulY {C : Site} {G : GroupSheaf C} {Y_stack : Stack C} {X : GSheaf G}
    {F : StackMorphism Y_stack X} (R : RepFiberProd F) {T : C.Obj}
    (g₁ g₂ : G.sheaf.val T) (y₀ : R.Y.val T) :
    smulY R (G.mul g₁ g₂) y₀ = smulY R g₁ (smulY R g₂ y₀) := by
  let phi := Y_stack.isoComp (Y_stack.isoInv (psiY R g₁ (smulY R g₂ y₀)))
    (Y_stack.isoComp (Y_stack.isoInv (psiY R g₂ y₀)) (psiY R (G.mul g₁ g₂) y₀))
  apply R.lift_unique_obj phi
  · rw [pr1_smulY, pr1_smulY, pr1_smulY, X.act.mul_smul]
  · intro U v h
    have h1 : (F.map (Y_stack.isoComp (psiY R g₂ y₀) (psiY R g₁ (smulY R g₂ y₀)))).toFun v
        ((R.eta (smulY R g₁ (smulY R g₂ y₀))).toFun v h) =
      (R.eta y₀).toFun v (G.mul h (G.sheaf.res v (G.mul g₁ g₂))) := by
      rw [F.map_comp]
      change (F.map (psiY R g₂ y₀)).toFun v
        ((F.map (psiY R g₁ (smulY R g₂ y₀))).toFun v ((R.eta (smulY R g₁ (smulY R g₂ y₀))).toFun v h)) = _
      rw [psiY_compat, psiY_compat, G.mul_assoc, G.res_mul]
    have h2 : (F.map (psiY R (G.mul g₁ g₂) y₀)).toFun v
        ((R.eta (smulY R (G.mul g₁ g₂) y₀)).toFun v h) =
      (F.map (Y_stack.isoComp (psiY R g₂ y₀) (psiY R g₁ (smulY R g₂ y₀)))).toFun v
        ((R.eta (smulY R g₁ (smulY R g₂ y₀))).toFun v h) := by
      rw [psiY_compat, h1]
    dsimp only [phi]
    rw [F.map_comp, F.map_comp]
    change (F.map (Y_stack.isoInv (psiY R g₁ (smulY R g₂ y₀)))).toFun v
      ((F.map (Y_stack.isoInv (psiY R g₂ y₀))).toFun v
        ((F.map (psiY R (G.mul g₁ g₂) y₀)).toFun v
          ((R.eta (smulY R (G.mul g₁ g₂) y₀)).toFun v h))) = _
    rw [h2, F.map_comp]
    change (F.map (Y_stack.isoInv (psiY R g₁ (smulY R g₂ y₀)))).toFun v
      ((F.map (Y_stack.isoInv (psiY R g₂ y₀))).toFun v
        ((F.map (psiY R g₂ y₀)).toFun v
          ((F.map (psiY R g₁ (smulY R g₂ y₀))).toFun v
            ((R.eta (smulY R g₁ (smulY R g₂ y₀))).toFun v h)))) = _
    rw [map_inv_apply, map_inv_apply]

private theorem res_smulY {C : Site} {G : GroupSheaf C} {Y_stack : Stack C} {X : GSheaf G}
    {F : StackMorphism Y_stack X} (R : RepFiberProd F) {A B : C.Obj}
    (f : C.Hom A B) (g : G.sheaf.val B) (y₀ : R.Y.val B) :
    R.Y.res f (smulY R g y₀) = smulY R (G.sheaf.res f g) (R.Y.res f y₀) := by
  let phi := Y_stack.isoComp (Y_stack.isoInv (psiY R (G.sheaf.res f g) (R.Y.res f y₀)))
    (Y_stack.isoComp (R.pr2_res f y₀)
      (Y_stack.isoComp (Y_stack.pullMap f (psiY R g y₀))
        (Y_stack.isoInv (R.pr2_res f (smulY R g y₀)))))
  apply R.lift_unique_obj phi
  · rw [R.pr1.natural, pr1_smulY, pr1_smulY, X.act.res_smul, R.pr1.natural]
  · intro U v h
    have hstep : (F.map (Y_stack.isoComp (R.pr2_res f y₀)
        (Y_stack.isoComp (Y_stack.pullMap f (psiY R g y₀))
          (Y_stack.isoInv (R.pr2_res f (smulY R g y₀)))))).toFun v
        ((R.eta (R.Y.res f (smulY R g y₀))).toFun v h) =
      (F.map (psiY R (G.sheaf.res f g) (R.Y.res f y₀))).toFun v
        ((R.eta (smulY R (G.sheaf.res f g) (R.Y.res f y₀))).toFun v h) := by
      rw [F.map_comp, F.map_comp, psiY_compat]
      change (F.map (R.pr2_res f y₀)).toFun v
        ((F.map (Y_stack.pullMap f (psiY R g y₀))).toFun v
          ((F.map (Y_stack.isoInv (R.pr2_res f (smulY R g y₀)))).toFun v
            ((R.eta (R.Y.res f (smulY R g y₀))).toFun v h))) = _
      rw [← R.eta_res f (smulY R g y₀) v h, map_inv_apply, pullCompat_nat_apply,
        psiY_compat, R.eta_res, G.sheaf.res_comp]
    dsimp only [phi]
    rw [F.map_comp]
    change (F.map (Y_stack.isoInv (psiY R (G.sheaf.res f g) (R.Y.res f y₀)))).toFun v
      ((F.map (Y_stack.isoComp (R.pr2_res f y₀)
        (Y_stack.isoComp (Y_stack.pullMap f (psiY R g y₀))
          (Y_stack.isoInv (R.pr2_res f (smulY R g y₀)))))).toFun v
        ((R.eta (R.Y.res f (smulY R g y₀))).toFun v h)) = _
    rw [hstep, map_inv_apply]

private def actY {C : Site} {G : GroupSheaf C} {Y_stack : Stack C} {X : GSheaf G}
    {F : StackMorphism Y_stack X} (R : RepFiberProd F) : GAction G R.Y where
  smul := smulY R
  one_smul := one_smulY R
  mul_smul := mul_smulY R
  res_smul := res_smulY R

private def Y_GSheaf {C : Site} {G : GroupSheaf C} {Y_stack : Stack C} {X : GSheaf G}
    {F : StackMorphism Y_stack X} (R : RepFiberProd F) : GSheaf G :=
  ⟨R.Y, actY R⟩

private theorem psiY_one {C : Site} {G : GroupSheaf C} {Y_stack : Stack C} {X : GSheaf G}
    {F : StackMorphism Y_stack X} (R : RepFiberProd F) {T : C.Obj} (y₀ : R.Y.val T) :
    psiY R G.one y₀ =
      Eq.ndrec (motive := fun z => Y_stack.Iso (R.pr2 z) (R.pr2 y₀))
        (Y_stack.isoId (R.pr2 y₀)) ((actY R).one_smul y₀).symm := by
  have hcast : ∀ {y₁ : R.Y.val T} (e : y₁ = y₀) (φ : Y_stack.Iso (R.pr2 y₁) (R.pr2 y₀)),
      (∀ {U} (v : C.Hom U T) (h : G.sheaf.val U),
        (F.map φ).toFun v ((R.eta y₁).toFun v h) = (R.eta y₀).toFun v h) →
      φ = Eq.ndrec (motive := fun z => Y_stack.Iso (R.pr2 z) (R.pr2 y₀))
        (Y_stack.isoId (R.pr2 y₀)) e.symm := by
    intro y₁ e φ hφ
    cases e
    exact R.lift_unique_iso φ hφ
  apply hcast ((actY R).one_smul y₀) (psiY R G.one y₀)
  intro U v h
  dsimp only [actY]
  rw [psiY_compat, G.res_one, G.mul_one]

private theorem psiY_mul {C : Site} {G : GroupSheaf C} {Y_stack : Stack C} {X : GSheaf G}
    {F : StackMorphism Y_stack X} (R : RepFiberProd F) {T : C.Obj}
    (g₁ g₂ : G.sheaf.val T) (y₀ : R.Y.val T) :
    psiY R (G.mul g₁ g₂) y₀ =
      Eq.ndrec (motive := fun z => Y_stack.Iso (R.pr2 z) (R.pr2 y₀))
        (Y_stack.isoComp (psiY R g₂ y₀) (psiY R g₁ (smulY R g₂ y₀)))
        ((actY R).mul_smul g₁ g₂ y₀).symm := by
  have hcast : ∀ {y₁ y₂ : R.Y.val T} (e : y₁ = y₂)
      (φ₁ : Y_stack.Iso (R.pr2 y₁) (R.pr2 y₀))
      (φ₂ : Y_stack.Iso (R.pr2 y₂) (R.pr2 y₀)),
      (∀ {U} (v : C.Hom U T) (h : G.sheaf.val U),
        (F.map φ₁).toFun v ((R.eta y₁).toFun v h) = (F.map φ₂).toFun v ((R.eta y₂).toFun v h)) →
      φ₁ = Eq.ndrec (motive := fun z => Y_stack.Iso (R.pr2 z) (R.pr2 y₀)) φ₂ e.symm := by
    intro y₁ y₂ e φ₁ φ₂ hφ
    cases e
    have hcomp := R.lift_unique_iso (Y_stack.isoComp (Y_stack.isoInv φ₂) φ₁) (by
      intro U v h
      rw [F.map_comp]
      change (F.map (Y_stack.isoInv φ₂)).toFun v ((F.map φ₁).toFun v ((R.eta y₁).toFun v h)) = _
      rw [hφ, map_inv_apply])
    apply stack_isoComp_inj_left Y_stack (Y_stack.isoInv φ₂)
    rw [hcomp, Y_stack.isoInv_comp]
  apply hcast ((actY R).mul_smul g₁ g₂ y₀) (psiY R (G.mul g₁ g₂) y₀)
    (Y_stack.isoComp (psiY R g₂ y₀) (psiY R g₁ (smulY R g₂ y₀)))
  intro U v h
  dsimp only [actY]
  rw [psiY_compat, F.map_comp]
  change (R.eta y₀).toFun v (G.mul h (G.sheaf.res v (G.mul g₁ g₂))) =
    (F.map (psiY R g₂ y₀)).toFun v
      ((F.map (psiY R g₁ (smulY R g₂ y₀))).toFun v
        ((R.eta (smulY R g₁ (smulY R g₂ y₀))).toFun v h))
  rw [psiY_compat, psiY_compat, G.mul_assoc, G.res_mul]

/-! ## 3. Presentation Bijection `G × Y ≃ Y ×_{Y_stack} Y` -/

private theorem presentation_bijective {C : Site} {G : GroupSheaf C} {Y_stack : Stack C}
    {X : GSheaf G} {F : StackMorphism Y_stack X} (R : RepFiberProd F) (T : C.Obj) :
    (∀ (g₁ g₂ : G.sheaf.val T) (y₁ y₂ : R.Y.val T),
      SelfFiberProd.mk (smulY R g₁ y₁) y₁ (psiY R g₁ y₁) =
        SelfFiberProd.mk (smulY R g₂ y₂) y₂ (psiY R g₂ y₂) →
      g₁ = g₂ ∧ y₁ = y₂) ∧
    (∀ (s : SelfFiberProd R T),
      ∃ (g : G.sheaf.val T),
        SelfFiberProd.mk (smulY R g s.y2) s.y2 (psiY R g s.y2) = s) := by
  constructor
  · intro g₁ g₂ y₁ y₂ heq
    have hy : y₁ = y₂ := congrArg SelfFiberProd.y2 heq
    refine ⟨?_, hy⟩
    subst hy
    have hpsi : ∀ (a b : R.Y.val T) (φ₁ : Y_stack.Iso (R.pr2 a) (R.pr2 y₁))
        (φ₂ : Y_stack.Iso (R.pr2 b) (R.pr2 y₁)),
        SelfFiberProd.mk a y₁ φ₁ = SelfFiberProd.mk b y₁ φ₂ →
        (F.map φ₁).toFun (C.id T) ((R.eta a).toFun (C.id T) G.one) =
          (F.map φ₂).toFun (C.id T) ((R.eta b).toFun (C.id T) G.one) := by
      intro a b φ₁ φ₂ h
      cases h
      rfl
    have h1 := hpsi _ _ _ _ heq
    rw [psiY_compat, psiY_compat, G.one_mul, G.one_mul, G.sheaf.res_id, G.sheaf.res_id] at h1
    rw [eta_trivial_eq (R.eta y₁) (C.id T) g₁, eta_trivial_eq (R.eta y₁) (C.id T) g₂] at h1
    exact (F.obj (R.pr2 y₁)).torsor.free g₁ g₂ ((R.eta y₁).toFun (C.id T) G.one) h1
  · intro s
    cases s with | mk y1 y2 iso =>
    let p₁ := (F.map iso).toFun (C.id T) ((R.eta y1).toFun (C.id T) G.one)
    let p₂ := (R.eta y2).toFun (C.id T) G.one
    let tr := (F.obj (R.pr2 y2)).torsor.trans p₂ p₁
    refine ⟨tr.1, ?_⟩
    have hcompat : ∀ {U} (v : C.Hom U T) (h : G.sheaf.val U),
        (F.map iso).toFun v ((R.eta y1).toFun v h) =
          (R.eta y2).toFun v (G.mul h (G.sheaf.res v tr.1)) := by
      intro U v h
      rw [eta_trivial_eq (R.eta y1) v h, (F.map iso).equivariant,
        eta_trivial_eq (R.eta y2) v (G.mul h (G.sheaf.res v tr.1)),
        (F.obj (R.pr2 y2)).torsor.mul_smul]
      apply congrArg ((F.obj (R.pr2 y2)).torsor.smul h)
      rw [eta_natural_one (R.eta y1) v, eta_natural_one (R.eta y2) v,
        quotientIso_ndrec, (F.map iso).natural, torsor_smul_ndrec,
        ← (F.obj (R.pr2 y2)).torsor.res_smul]
      exact congrArg (fun z => Eq.ndrec ((F.obj (R.pr2 y2)).torsor.slice.res v z) (C.id_comp v))
        tr.2.symm
    have hpr1 : R.pr1.app y1 = X.act.smul tr.1 (R.pr1.app y2) := by
      have hm := congrArg ((F.obj (R.pr2 y2)).map.toFun (C.id T)) tr.2
      dsimp only [p₁, p₂] at hm
      rw [(F.obj (R.pr2 y2)).map.equivariant, (F.map iso).compat_map] at hm
      have hc1 := (R.eta y1).compat_map (C.id T) G.one
      have hc2 := (R.eta y2).compat_map (C.id T) G.one
      change (F.obj (R.pr2 y1)).map.toFun (C.id T) ((R.eta y1).toFun (C.id T) G.one) =
        X.act.smul G.one (X.sheaf.res (C.id T) (R.pr1.app y1)) at hc1
      change (F.obj (R.pr2 y2)).map.toFun (C.id T) ((R.eta y2).toFun (C.id T) G.one) =
        X.act.smul G.one (X.sheaf.res (C.id T) (R.pr1.app y2)) at hc2
      rw [hc1, hc2, X.act.one_smul, X.act.one_smul, X.sheaf.res_id, X.sheaf.res_id] at hm
      exact hm.symm
    have hy1 : smulY R tr.1 y2 = y1 := by
      apply R.lift_unique_obj (Y_stack.isoComp (Y_stack.isoInv iso) (psiY R tr.1 y2))
      · rw [pr1_smulY, hpr1]
      · intro U v h
        rw [F.map_comp]
        change (F.map (Y_stack.isoInv iso)).toFun v
          ((F.map (psiY R tr.1 y2)).toFun v ((R.eta (smulY R tr.1 y2)).toFun v h)) = _
        rw [psiY_compat, ← hcompat v h, map_inv_apply]
    have hiso : ∀ {a : R.Y.val T} (e : a = y1) (φ : Y_stack.Iso (R.pr2 a) (R.pr2 y2)),
        (∀ {U} (v : C.Hom U T) (h : G.sheaf.val U),
          (F.map φ).toFun v ((R.eta a).toFun v h) = (F.map iso).toFun v ((R.eta y1).toFun v h)) →
        SelfFiberProd.mk a y2 φ = SelfFiberProd.mk y1 y2 iso := by
      intro a e φ hφ
      cases e
      have h1 := R.lift_unique_iso (Y_stack.isoComp (Y_stack.isoInv iso) φ) (by
        intro U v h
        rw [F.map_comp]
        change (F.map (Y_stack.isoInv iso)).toFun v ((F.map φ).toFun v ((R.eta y1).toFun v h)) = _
        rw [hφ, map_inv_apply])
      have h2 : φ = iso := by
        apply stack_isoComp_inj_left Y_stack (Y_stack.isoInv iso)
        rw [h1, Y_stack.isoInv_comp]
      rw [h2]
    exact hiso hy1 (psiY R tr.1 y2) (fun v h => (psiY_compat R tr.1 y2 v h).trans (hcompat v h).symm)

/-! ## 4. The Canonical Stack Equivalence `Ψ : Y_stack → [Y/G]` -/

private def trivIsoOfSec {C : Site} {G : GroupSheaf C} {Y_stack : Stack C} {X : GSheaf G}
    (F : StackMorphism Y_stack X) {T U : C.Obj} (y : Y_stack.Obj T)
    (v : C.Hom U T) (p : (F.obj y).torsor.slice.val v) :
    QuotientIso (quotientMap X ((F.obj y).map.toFun v p)) (F.obj (Y_stack.pull v y)) where
  toFun w h := (F.pullCompat v y).toFun w
    ((F.obj y).torsor.smul h ((F.obj y).torsor.slice.res w p))
  natural w k (h : G.sheaf.val _) := by
    have hnat := (F.pullCompat v y).natural w k
      ((F.obj y).torsor.smul h ((F.obj y).torsor.slice.res w p))
    change (F.pullCompat v y).toFun (C.comp w k)
        (Eq.ndrec ((F.obj y).torsor.slice.res k
          ((F.obj y).torsor.smul h ((F.obj y).torsor.slice.res w p)))
          (C.comp_assoc v w k)) =
      (F.obj (Y_stack.pull v y)).torsor.slice.res k
        ((F.pullCompat v y).toFun w ((F.obj y).torsor.smul h ((F.obj y).torsor.slice.res w p))) at hnat
    change (F.pullCompat v y).toFun (C.comp w k)
        ((F.obj y).torsor.smul (G.sheaf.res k h) ((F.obj y).torsor.slice.res (C.comp w k) p)) =
      (F.obj (Y_stack.pull v y)).torsor.slice.res k
        ((F.pullCompat v y).toFun w ((F.obj y).torsor.smul h ((F.obj y).torsor.slice.res w p)))
    rw [(F.obj y).torsor.res_smul, ← torsor_smul_ndrec,
      ← (F.obj y).torsor.slice.res_comp w k p, ndrec_ndrec] at hnat
    exact hnat
  equivariant w g (h : G.sheaf.val _) := by
    change (F.pullCompat v y).toFun w
        ((F.obj y).torsor.smul (G.mul g h) ((F.obj y).torsor.slice.res w p)) =
      (F.obj (Y_stack.pull v y)).torsor.smul g
        ((F.pullCompat v y).toFun w ((F.obj y).torsor.smul h ((F.obj y).torsor.slice.res w p)))
    rw [(F.obj y).torsor.mul_smul]
    exact (F.pullCompat v y).equivariant w g ((F.obj y).torsor.smul h ((F.obj y).torsor.slice.res w p))
  compat_map w (h : G.sheaf.val _) := by
    have hc := (F.pullCompat v y).compat_map w
      ((F.obj y).torsor.smul h ((F.obj y).torsor.slice.res w p))
    change (F.obj (Y_stack.pull v y)).map.toFun w
        ((F.pullCompat v y).toFun w ((F.obj y).torsor.smul h ((F.obj y).torsor.slice.res w p))) =
      (F.obj y).map.toFun (C.comp v w) ((F.obj y).torsor.smul h ((F.obj y).torsor.slice.res w p)) at hc
    change (F.obj (Y_stack.pull v y)).map.toFun w
        ((F.pullCompat v y).toFun w ((F.obj y).torsor.smul h ((F.obj y).torsor.slice.res w p))) =
      X.act.smul h (X.sheaf.res w ((F.obj y).map.toFun v p))
    rw [hc, (F.obj y).map.equivariant, (F.obj y).map.natural]

private def gammaLift {C : Site} {G : GroupSheaf C} {Y_stack : Stack C} {X : GSheaf G}
    {F : StackMorphism Y_stack X} (R : RepFiberProd F) {T U : C.Obj}
    (y : Y_stack.Obj T) (v : C.Hom U T) (p : (F.obj y).torsor.slice.val v) :=
  R.lift ⟨(F.obj y).map.toFun v p, Y_stack.pull v y, trivIsoOfSec F y v p⟩

private def gammaY {C : Site} {G : GroupSheaf C} {Y_stack : Stack C} {X : GSheaf G}
    {F : StackMorphism Y_stack X} (R : RepFiberProd F) {T U : C.Obj}
    (y : Y_stack.Obj T) (v : C.Hom U T) (p : (F.obj y).torsor.slice.val v) : R.Y.val U :=
  (gammaLift R y v p).y0

private def gammaPhi {C : Site} {G : GroupSheaf C} {Y_stack : Stack C} {X : GSheaf G}
    {F : StackMorphism Y_stack X} (R : RepFiberProd F) {T U : C.Obj}
    (y : Y_stack.Obj T) (v : C.Hom U T) (p : (F.obj y).torsor.slice.val v) :
    Y_stack.Iso (R.pr2 (gammaY R y v p)) (Y_stack.pull v y) :=
  (gammaLift R y v p).phi

private theorem gammaY_pr1 {C : Site} {G : GroupSheaf C} {Y_stack : Stack C} {X : GSheaf G}
    {F : StackMorphism Y_stack X} (R : RepFiberProd F) {T U : C.Obj}
    (y : Y_stack.Obj T) (v : C.Hom U T) (p : (F.obj y).torsor.slice.val v) :
    R.pr1.app (gammaY R y v p) = (F.obj y).map.toFun v p :=
  (gammaLift R y v p).pr1_eq

private theorem gammaPhi_compat {C : Site} {G : GroupSheaf C} {Y_stack : Stack C} {X : GSheaf G}
    {F : StackMorphism Y_stack X} (R : RepFiberProd F) {T U U' : C.Obj}
    (y : Y_stack.Obj T) (v : C.Hom U T) (p : (F.obj y).torsor.slice.val v)
    (w : C.Hom U' U) (h : G.sheaf.val U') :
    (F.map (gammaPhi R y v p)).toFun w ((R.eta (gammaY R y v p)).toFun w h) =
      (F.pullCompat v y).toFun w ((F.obj y).torsor.smul h ((F.obj y).torsor.slice.res w p)) :=
  (gammaLift R y v p).compat w h

private theorem gammaY_natural {C : Site} {G : GroupSheaf C} {Y_stack : Stack C} {X : GSheaf G}
    {F : StackMorphism Y_stack X} (R : RepFiberProd F) {T U' U : C.Obj}
    (y : Y_stack.Obj T) (v : C.Hom U T) (k : C.Hom U' U) (p : (F.obj y).torsor.slice.val v) :
    gammaY R y (C.comp v k) ((F.obj y).torsor.slice.res k p) = R.Y.res k (gammaY R y v p) := by
  let phi := Y_stack.isoComp (R.pr2_res k (gammaY R y v p))
    (Y_stack.isoComp (Y_stack.pullMap k (Y_stack.isoInv (gammaPhi R y v p)))
      (Y_stack.isoComp (Y_stack.pullComp v k y) (gammaPhi R y (C.comp v k) ((F.obj y).torsor.slice.res k p))))
  apply R.lift_unique_obj phi
  · rw [gammaY_pr1, R.pr1.natural, gammaY_pr1, (F.obj y).map.natural]
  · intro W w h
    dsimp only [phi]
    rw [F.map_comp, F.map_comp, F.map_comp]
    change (F.map (R.pr2_res k (gammaY R y v p))).toFun w
      ((F.map (Y_stack.pullMap k (Y_stack.isoInv (gammaPhi R y v p)))).toFun w
        ((F.map (Y_stack.pullComp v k y)).toFun w
          ((F.map (gammaPhi R y (C.comp v k) ((F.obj y).torsor.slice.res k p))).toFun w
            ((R.eta (gammaY R y (C.comp v k) ((F.obj y).torsor.slice.res k p))).toFun w h)))) = _
    rw [gammaPhi_compat, F.pullCompat_comp v k y w]
    have hsm : Eq.ndrec ((F.obj y).torsor.smul h ((F.obj y).torsor.slice.res w ((F.obj y).torsor.slice.res k p)))
        (C.comp_assoc v k w) =
      (F.obj y).torsor.smul h ((F.obj y).torsor.slice.res (C.comp k w) p) := by
      rw [← torsor_smul_ndrec, ← (F.obj y).torsor.slice.res_comp k w p, ndrec_ndrec]
    change (F.map (R.pr2_res k (gammaY R y v p))).toFun w
      ((F.map (Y_stack.pullMap k (Y_stack.isoInv (gammaPhi R y v p)))).toFun w
        ((F.pullCompat k (Y_stack.pull v y)).toFun w
          ((F.pullCompat v y).toFun (C.comp k w)
            (Eq.ndrec ((F.obj y).torsor.smul h ((F.obj y).torsor.slice.res w ((F.obj y).torsor.slice.res k p)))
              (C.comp_assoc v k w))))) = _
    rw [hsm, ← gammaPhi_compat R y v p (C.comp k w) h, pullCompat_nat_apply, map_inv_apply, R.eta_res]

private theorem gammaY_equivariant {C : Site} {G : GroupSheaf C} {Y_stack : Stack C} {X : GSheaf G}
    {F : StackMorphism Y_stack X} (R : RepFiberProd F) {T U : C.Obj}
    (y : Y_stack.Obj T) (v : C.Hom U T) (g : G.sheaf.val U) (p : (F.obj y).torsor.slice.val v) :
    gammaY R y v ((F.obj y).torsor.smul g p) = smulY R g (gammaY R y v p) := by
  let phi := Y_stack.isoComp (Y_stack.isoInv (psiY R g (gammaY R y v p)))
    (Y_stack.isoComp (Y_stack.isoInv (gammaPhi R y v p)) (gammaPhi R y v ((F.obj y).torsor.smul g p)))
  apply R.lift_unique_obj phi
  · rw [gammaY_pr1, pr1_smulY, gammaY_pr1, (F.obj y).map.equivariant]
  · intro W w h
    dsimp only [phi]
    rw [F.map_comp, F.map_comp]
    change (F.map (Y_stack.isoInv (psiY R g (gammaY R y v p)))).toFun w
      ((F.map (Y_stack.isoInv (gammaPhi R y v p))).toFun w
        ((F.map (gammaPhi R y v ((F.obj y).torsor.smul g p))).toFun w
          ((R.eta (gammaY R y v ((F.obj y).torsor.smul g p))).toFun w h))) = _
    rw [gammaPhi_compat, (F.obj y).torsor.res_smul, ← (F.obj y).torsor.mul_smul,
      ← gammaPhi_compat R y v p w (G.mul h (G.sheaf.res w g)), map_inv_apply,
      ← psiY_compat R g (gammaY R y v p) w h, map_inv_apply]

private def gammaMap {C : Site} {G : GroupSheaf C} {Y_stack : Stack C} {X : GSheaf G}
    {F : StackMorphism Y_stack X} (R : RepFiberProd F) {T : C.Obj} (y : Y_stack.Obj T) :
    EquivMap (F.obj y).torsor (Y_GSheaf R) where
  toFun v p := gammaY R y v p
  natural v k p := gammaY_natural R y v k p
  equivariant v g p := gammaY_equivariant R y v g p

private theorem gammaY_map_compat {C : Site} {G : GroupSheaf C} {Y_stack : Stack C} {X : GSheaf G}
    {F : StackMorphism Y_stack X} (R : RepFiberProd F) {T U : C.Obj}
    {y₁ y₂ : Y_stack.Obj T} (φ : Y_stack.Iso y₁ y₂) (v : C.Hom U T)
    (p : (F.obj y₁).torsor.slice.val v) :
    gammaY R y₂ v ((F.map φ).toFun v p) = gammaY R y₁ v p := by
  let ψ := Y_stack.isoComp (Y_stack.isoInv (gammaPhi R y₁ v p))
    (Y_stack.isoComp (Y_stack.pullMap v (Y_stack.isoInv φ))
      (gammaPhi R y₂ v ((F.map φ).toFun v p)))
  apply R.lift_unique_obj ψ
  · rw [gammaY_pr1, gammaY_pr1, (F.map φ).compat_map]
  · intro W w h
    dsimp only [ψ]
    rw [F.map_comp, F.map_comp]
    change (F.map (Y_stack.isoInv (gammaPhi R y₁ v p))).toFun w
      ((F.map (Y_stack.pullMap v (Y_stack.isoInv φ))).toFun w
        ((F.map (gammaPhi R y₂ v ((F.map φ).toFun v p))).toFun w
          ((R.eta (gammaY R y₂ v ((F.map φ).toFun v p))).toFun w h))) = _
    rw [gammaPhi_compat, pullCompat_nat_apply, (F.map (Y_stack.isoInv φ)).equivariant,
      ← (F.map φ).natural, map_inv_apply, ← gammaPhi_compat R y₁ v p w h, map_inv_apply]

private theorem gammaY_pullCompat {C : Site} {G : GroupSheaf C} {Y_stack : Stack C} {X : GSheaf G}
    {F : StackMorphism Y_stack X} (R : RepFiberProd F) {T' T U : C.Obj}
    (f : C.Hom T' T) (y : Y_stack.Obj T) (v : C.Hom U T')
    (p : (F.obj y).torsor.slice.val (C.comp f v)) :
    gammaY R (Y_stack.pull f y) v ((F.pullCompat f y).toFun v p) =
      gammaY R y (C.comp f v) p := by
  let ψ := Y_stack.isoComp (Y_stack.isoInv (gammaPhi R y (C.comp f v) p))
    (Y_stack.isoComp (Y_stack.isoInv (Y_stack.pullComp f v y))
      (gammaPhi R (Y_stack.pull f y) v ((F.pullCompat f y).toFun v p)))
  apply R.lift_unique_obj ψ
  · rw [gammaY_pr1, gammaY_pr1]
    exact (F.pullCompat f y).compat_map v p
  · intro W w h
    dsimp only [ψ]
    rw [F.map_comp, F.map_comp]
    change (F.map (Y_stack.isoInv (gammaPhi R y (C.comp f v) p))).toFun w
      ((F.map (Y_stack.isoInv (Y_stack.pullComp f v y))).toFun w
        ((F.map (gammaPhi R (Y_stack.pull f y) v ((F.pullCompat f y).toFun v p))).toFun w
          ((R.eta (gammaY R (Y_stack.pull f y) v ((F.pullCompat f y).toFun v p))).toFun w h))) = _
    rw [gammaPhi_compat]
    have hnat := (F.pullCompat f y).natural v w p
    have heqv := (F.pullCompat f y).equivariant (C.comp v w) h
      (Eq.ndrec ((F.obj y).torsor.slice.res w p) (C.comp_assoc f v w))
    change (F.pullCompat f y).toFun (C.comp v w)
        (Eq.ndrec ((F.obj y).torsor.slice.res w p) (C.comp_assoc f v w)) =
      (F.obj (Y_stack.pull f y)).torsor.slice.res w ((F.pullCompat f y).toFun v p) at hnat
    change (F.pullCompat f y).toFun (C.comp v w)
        ((F.obj y).torsor.smul h (Eq.ndrec ((F.obj y).torsor.slice.res w p) (C.comp_assoc f v w))) =
      (F.obj (Y_stack.pull f y)).torsor.smul h
        ((F.pullCompat f y).toFun (C.comp v w)
          (Eq.ndrec ((F.obj y).torsor.slice.res w p) (C.comp_assoc f v w))) at heqv
    rw [← hnat, ← heqv, torsor_smul_ndrec, map_pullComp_inv,
      ← gammaPhi_compat R y (C.comp f v) p w h, map_inv_apply]

private def psiMorphism {C : Site} {G : GroupSheaf C} {Y_stack : Stack C} {X : GSheaf G}
    {F : StackMorphism Y_stack X} (R : RepFiberProd F) :
    StackMorphism Y_stack (Y_GSheaf R) where
  obj y := ⟨(F.obj y).torsor, gammaMap R y⟩
  map φ := {
    toFun := (F.map φ).toFun
    natural := (F.map φ).natural
    equivariant := (F.map φ).equivariant
    compat_map := fun v p => gammaY_map_compat R φ v p
  }
  map_id x := by
    apply quotientIso_ext
    intro U v p
    exact congrArg (fun q => q.toFun v p) (F.map_id x)
  map_comp ψ φ := by
    apply quotientIso_ext
    intro U v p
    exact congrArg (fun q => q.toFun v p) (F.map_comp ψ φ)
  pullCompat f x := {
    toFun := (F.pullCompat f x).toFun
    natural := (F.pullCompat f x).natural
    equivariant := (F.pullCompat f x).equivariant
    compat_map := fun v p => gammaY_pullCompat R f x v p
  }
  pullCompat_nat := fun {_ _} f {_ _} φ => by
    apply quotientIso_ext
    intro U v p
    exact congrArg (fun q => q.toFun v p) (F.pullCompat_nat f φ)
  pullCompat_comp := fun {_ _ _} g f x {_} v p => F.pullCompat_comp g f x v p

private def pr2_compat_iso {C : Site} {G : GroupSheaf C} {Y_stack : Stack C} {X : GSheaf G}
    {F : StackMorphism Y_stack X} (R : RepFiberProd F) {T : C.Obj} (y₀ : R.Y.val T) :
    QuotientIso (quotientMap (Y_GSheaf R) y₀) ((psiMorphism R).obj (R.pr2 y₀)) where
  toFun := (R.eta y₀).toFun
  natural := (R.eta y₀).natural
  equivariant := (R.eta y₀).equivariant
  compat_map v (g : G.sheaf.val _) := by
    change gammaY R (R.pr2 y₀) v ((R.eta y₀).toFun v g) = smulY R g (R.Y.res v y₀)
    let ψ := Y_stack.isoComp (Y_stack.isoInv (psiY R g (R.Y.res v y₀)))
      (Y_stack.isoComp (R.pr2_res v y₀) (gammaPhi R (R.pr2 y₀) v ((R.eta y₀).toFun v g)))
    apply R.lift_unique_obj ψ
    · rw [gammaY_pr1, pr1_smulY, R.pr1.natural]
      exact (R.eta y₀).compat_map v g
    · intro W w h
      dsimp only [ψ]
      rw [F.map_comp, F.map_comp]
      change (F.map (Y_stack.isoInv (psiY R g (R.Y.res v y₀)))).toFun w
        ((F.map (R.pr2_res v y₀)).toFun w
          ((F.map (gammaPhi R (R.pr2 y₀) v ((R.eta y₀).toFun v g))).toFun w
            ((R.eta (gammaY R (R.pr2 y₀) v ((R.eta y₀).toFun v g))).toFun w h))) = _
      rw [gammaPhi_compat]
      have hnat := (R.eta y₀).natural v w g
      have heqv := (R.eta y₀).equivariant (C.comp v w) h (G.sheaf.res w g)
      change (R.eta y₀).toFun (C.comp v w) (G.sheaf.res w g) =
        (F.obj (R.pr2 y₀)).torsor.slice.res w ((R.eta y₀).toFun v g) at hnat
      change (R.eta y₀).toFun (C.comp v w) (G.mul h (G.sheaf.res w g)) =
        (F.obj (R.pr2 y₀)).torsor.smul h ((R.eta y₀).toFun (C.comp v w) (G.sheaf.res w g)) at heqv
      rw [← hnat, ← heqv, R.eta_res, ← psiY_compat R g (R.Y.res v y₀) w h, map_inv_apply]

/-! ## 5. Faithfulness, Fullness, and Essential Surjectivity of `Ψ` -/

private theorem F_map_faithful {C : Site} {G : GroupSheaf C} {Y_stack : Stack C} {X : GSheaf G}
    {F : StackMorphism Y_stack X} (R : RepFiberProd F) {T : C.Obj}
    {y₁ y₂ : Y_stack.Obj T} (φ₁ φ₂ : Y_stack.Iso y₁ y₂)
    (heq : F.map φ₁ = F.map φ₂) : φ₁ = φ₂ := by
  obtain ⟨W, hW⟩ := (F.obj y₁).torsor.loc_nonempty
  apply Y_stack.iso_sep W
  intro i
  obtain ⟨p⟩ := hW i
  let gPhi := gammaPhi R y₁ (C.mor W i) p
  let auto := Y_stack.isoComp (Y_stack.isoInv gPhi)
    (Y_stack.isoComp (Y_stack.pullMap (C.mor W i) (Y_stack.isoInv φ₂))
      (Y_stack.isoComp (Y_stack.pullMap (C.mor W i) φ₁) gPhi))
  have hauto : auto = Y_stack.isoId (R.pr2 (gammaY R y₁ (C.mor W i) p)) := by
    apply R.lift_unique_iso auto
    intro U w h
    dsimp only [auto]
    rw [F.map_comp, F.map_comp, F.map_comp]
    change (F.map (Y_stack.isoInv gPhi)).toFun w
      ((F.map (Y_stack.pullMap (C.mor W i) (Y_stack.isoInv φ₂))).toFun w
        ((F.map (Y_stack.pullMap (C.mor W i) φ₁)).toFun w
          ((F.map gPhi).toFun w ((R.eta (gammaY R y₁ (C.mor W i) p)).toFun w h)))) = _
    rw [gammaPhi_compat, pullCompat_nat_apply, heq, ← pullCompat_nat_apply]
    have hcomp := congrArg (fun q => q.toFun w
      ((F.pullCompat (C.mor W i) y₁).toFun w
        ((F.obj y₁).torsor.smul h ((F.obj y₁).torsor.slice.res w p))))
      ((F.map_comp (Y_stack.pullMap (C.mor W i) (Y_stack.isoInv φ₂))
        (Y_stack.pullMap (C.mor W i) φ₂)).symm.trans
        ((congrArg F.map ((Y_stack.pullMap_comp (C.mor W i) (Y_stack.isoInv φ₂) φ₂).symm.trans
          ((congrArg (Y_stack.pullMap (C.mor W i)) (Y_stack.isoInv_comp φ₂)).trans
            (Y_stack.pullMap_id (C.mor W i) y₁)))).trans
          (F.map_id (Y_stack.pull (C.mor W i) y₁))))
    change (F.map (Y_stack.pullMap (C.mor W i) (Y_stack.isoInv φ₂))).toFun w
      ((F.map (Y_stack.pullMap (C.mor W i) φ₂)).toFun w
        ((F.pullCompat (C.mor W i) y₁).toFun w
          ((F.obj y₁).torsor.smul h ((F.obj y₁).torsor.slice.res w p)))) =
      (F.pullCompat (C.mor W i) y₁).toFun w
        ((F.obj y₁).torsor.smul h ((F.obj y₁).torsor.slice.res w p)) at hcomp
    rw [hcomp, ← gammaPhi_compat R y₁ (C.mor W i) p w h, map_inv_apply]
  have h1 := stack_isoComp_inj_left Y_stack (Y_stack.isoInv gPhi)
    (hauto.trans (Y_stack.isoInv_comp gPhi).symm)
  rw [← Y_stack.isoComp_assoc] at h1
  have h2 := stack_isoComp_inj_right Y_stack gPhi
    (h1.trans (Y_stack.isoId_comp gPhi).symm)
  apply stack_isoComp_inj_left Y_stack (Y_stack.pullMap (C.mor W i) (Y_stack.isoInv φ₂))
  rw [h2, ← Y_stack.pullMap_comp, Y_stack.isoInv_comp, Y_stack.pullMap_id]

private theorem psiMorphism_faithful {C : Site} {G : GroupSheaf C} {Y_stack : Stack C}
    {X : GSheaf G} {F : StackMorphism Y_stack X} (R : RepFiberProd F) {T : C.Obj}
    {y₁ y₂ : Y_stack.Obj T} (φ₁ φ₂ : Y_stack.Iso y₁ y₂)
    (h : (psiMorphism R).map φ₁ = (psiMorphism R).map φ₂) : φ₁ = φ₂ := by
  apply F_map_faithful R φ₁ φ₂
  apply quotientIso_ext
  intro U v p
  exact congrArg (fun q => q.toFun v p) h

private theorem psiMorphism_full {C : Site} {G : GroupSheaf C} {Y_stack : Stack C}
    {X : GSheaf G} {F : StackMorphism Y_stack X} (R : RepFiberProd F) {T : C.Obj}
    {y₁ y₂ : Y_stack.Obj T} (χ : QuotientIso ((psiMorphism R).obj y₁) ((psiMorphism R).obj y₂)) :
    ∃ (φ : Y_stack.Iso y₁ y₂), (psiMorphism R).map φ = χ := by
  obtain ⟨W, hW⟩ := (F.obj y₁).torsor.loc_nonempty
  let p : ∀ i, (F.obj y₁).torsor.slice.val (C.mor W i) := fun i => Classical.choice (hW i)
  let p' : ∀ i, (F.obj y₂).torsor.slice.val (C.mor W i) := fun i => χ.toFun (C.mor W i) (p i)
  have hgam : ∀ i, gammaY R y₂ (C.mor W i) (p' i) = gammaY R y₁ (C.mor W i) (p i) :=
    fun i => χ.compat_map (C.mor W i) (p i)
  let φ_loc : ∀ i, Y_stack.Iso (Y_stack.pull (C.mor W i) y₁) (Y_stack.pull (C.mor W i) y₂) :=
    fun i => Y_stack.isoComp (gammaPhi R y₂ (C.mor W i) (p' i))
      (Y_stack.isoComp ((hgam i).symm ▸ Y_stack.isoId (R.pr2 (gammaY R y₁ (C.mor W i) (p i))))
        (Y_stack.isoInv (gammaPhi R y₁ (C.mor W i) (p i))))
  have hloc_F : ∀ i {U} (w : C.Hom U (C.dom W i))
      (q : (F.obj y₁).torsor.slice.val (C.comp (C.mor W i) w)),
      (F.map (φ_loc i)).toFun w ((F.pullCompat (C.mor W i) y₁).toFun w q) =
        (F.pullCompat (C.mor W i) y₂).toFun w (χ.toFun (C.comp (C.mor W i) w) q) := by
    intro i U w q
    let tr := (F.obj y₁).torsor.trans ((F.obj y₁).torsor.slice.res w (p i)) q
    have hχ_eq : χ.toFun (C.comp (C.mor W i) w)
        ((F.obj y₁).torsor.smul tr.1 ((F.obj y₁).torsor.slice.res w (p i))) =
      (F.obj y₂).torsor.smul tr.1 ((F.obj y₂).torsor.slice.res w (p' i)) := by
      have h1 := χ.equivariant (C.comp (C.mor W i) w) tr.1 ((F.obj y₁).torsor.slice.res w (p i))
      have h2 := χ.natural (C.mor W i) w (p i)
      exact h1.trans (congrArg ((F.obj y₂).torsor.smul tr.1) h2)
    rw [← tr.2, hχ_eq]
    rw [← gammaPhi_compat R y₁ (C.mor W i) (p i) w tr.1,
      ← gammaPhi_compat R y₂ (C.mor W i) (p' i) w tr.1]
    dsimp only [φ_loc]
    rw [F.map_comp, F.map_comp]
    change (F.map (gammaPhi R y₂ (C.mor W i) (p' i))).toFun w
      ((F.map ((hgam i).symm ▸ Y_stack.isoId _)).toFun w
        ((F.map (Y_stack.isoInv (gammaPhi R y₁ (C.mor W i) (p i)))).toFun w
          ((F.map (gammaPhi R y₁ (C.mor W i) (p i))).toFun w
            ((R.eta (gammaY R y₁ (C.mor W i) (p i))).toFun w tr.1)))) = _
    rw [map_inv_apply]
    have htr : ∀ {a b : R.Y.val (C.dom W i)} (e : a = b),
        (F.map (e.symm ▸ Y_stack.isoId (R.pr2 b))).toFun w ((R.eta b).toFun w tr.1) =
          (R.eta a).toFun w tr.1 := by
      intro a b e; cases e
      exact congrArg (fun z => z.toFun w ((R.eta a).toFun w tr.1)) (F.map_id (R.pr2 a))
    rw [htr (hgam i)]
  have hoverlap : ∀ i j,
      let ovx := Y_stack.isoComp (Y_stack.pullComp (C.mor W j) (C.p2 W i j) y₁)
        (Y_stack.isoComp (C.overlap_comm W i j ▸ Y_stack.isoId (Y_stack.pull (C.comp (C.mor W i) (C.p1 W i j)) y₁))
          (Y_stack.isoInv (Y_stack.pullComp (C.mor W i) (C.p1 W i j) y₁)))
      let ovy := Y_stack.isoComp (Y_stack.pullComp (C.mor W j) (C.p2 W i j) y₂)
        (Y_stack.isoComp (C.overlap_comm W i j ▸ Y_stack.isoId (Y_stack.pull (C.comp (C.mor W i) (C.p1 W i j)) y₂))
          (Y_stack.isoInv (Y_stack.pullComp (C.mor W i) (C.p1 W i j) y₂)))
      Y_stack.isoComp ovy (Y_stack.pullMap (C.p1 W i j) (φ_loc i)) =
        Y_stack.isoComp (Y_stack.pullMap (C.p2 W i j) (φ_loc j)) ovx := by
    intro i j
    apply F_map_faithful R
    apply quotientIso_ext
    intro U v q
    let q0 : (F.obj y₁).torsor.slice.val (C.comp (C.comp (C.mor W i) (C.p1 W i j)) v) :=
      Eq.ndrec ((F.obj y₁).torsor.slice.res (C.comp (C.p1 W i j) v) (p i)) (C.comp_assoc _ _ _).symm
    let p_in := (F.pullCompat (C.p1 W i j) (Y_stack.pull (C.mor W i) y₁)).toFun v
      ((F.pullCompat (C.mor W i) y₁).toFun (C.comp (C.p1 W i j) v)
        (Eq.ndrec q0 (C.comp_assoc (C.mor W i) (C.p1 W i j) v)))
    let tr := (F.obj (Y_stack.pull (C.p1 W i j) (Y_stack.pull (C.mor W i) y₁))).torsor.trans p_in q
    rw [← tr.2, (F.map _).equivariant, (F.map _).equivariant]
    apply congrArg ((F.obj (Y_stack.pull (C.p2 W i j) (Y_stack.pull (C.mor W j) y₂))).torsor.smul tr.1)
    dsimp only [p_in]
    rw [F.map_comp, F.map_comp, F.map_comp, F.map_comp, F.map_comp, F.map_comp]
    change (F.map (Y_stack.pullComp (C.mor W j) (C.p2 W i j) y₂)).toFun v
      ((F.map (C.overlap_comm W i j ▸ Y_stack.isoId _)).toFun v
        ((F.map (Y_stack.isoInv (Y_stack.pullComp (C.mor W i) (C.p1 W i j) y₂))).toFun v
          ((F.map (Y_stack.pullMap (C.p1 W i j) (φ_loc i))).toFun v
            ((F.pullCompat (C.p1 W i j) (Y_stack.pull (C.mor W i) y₁)).toFun v
              ((F.pullCompat (C.mor W i) y₁).toFun (C.comp (C.p1 W i j) v)
                (Eq.ndrec q0 (C.comp_assoc (C.mor W i) (C.p1 W i j) v))))))) =
      (F.map (Y_stack.pullMap (C.p2 W i j) (φ_loc j))).toFun v
        ((F.map (Y_stack.pullComp (C.mor W j) (C.p2 W i j) y₁)).toFun v
          ((F.map (C.overlap_comm W i j ▸ Y_stack.isoId _)).toFun v
            ((F.map (Y_stack.isoInv (Y_stack.pullComp (C.mor W i) (C.p1 W i j) y₁))).toFun v
              ((F.pullCompat (C.p1 W i j) (Y_stack.pull (C.mor W i) y₁)).toFun v
                ((F.pullCompat (C.mor W i) y₁).toFun (C.comp (C.p1 W i j) v)
                  (Eq.ndrec q0 (C.comp_assoc (C.mor W i) (C.p1 W i j) v)))))))
    have hχ_nd : ∀ {v₁ v₂ : C.Hom U T} (e : v₁ = v₂) (x : (F.obj y₁).torsor.slice.val v₁),
        χ.toFun v₂ (Eq.ndrec x e) = Eq.ndrec (χ.toFun v₁ x) e :=
      fun e x => quotientIso_ndrec χ e x
    rw [pullCompat_nat_apply, hloc_F i]
    change (F.map (Y_stack.pullComp (C.mor W j) (C.p2 W i j) y₂)).toFun v
      ((F.map (C.overlap_comm W i j ▸ Y_stack.isoId _)).toFun v
        ((F.map (Y_stack.isoInv (Y_stack.pullComp (C.mor W i) (C.p1 W i j) y₂))).toFun v
          ((F.pullCompat (C.p1 W i j) (Y_stack.pull (C.mor W i) y₂)).toFun v
            ((F.pullCompat (C.mor W i) y₂).toFun (C.comp (C.p1 W i j) v)
              (χ.toFun (C.comp (C.mor W i) (C.comp (C.p1 W i j) v))
                (Eq.ndrec q0 (C.comp_assoc (C.mor W i) (C.p1 W i j) v))))))) = _
    rw [hχ_nd (C.comp_assoc (C.mor W i) (C.p1 W i j) v) q0]
    let q1 : (F.obj y₂).torsor.slice.val (C.comp (C.comp (C.mor W i) (C.p1 W i j)) v) :=
      χ.toFun (C.comp (C.comp (C.mor W i) (C.p1 W i j)) v) q0
    change (F.map (Y_stack.pullComp (C.mor W j) (C.p2 W i j) y₂)).toFun v
      ((F.map (C.overlap_comm W i j ▸ Y_stack.isoId _)).toFun v
        ((F.map (Y_stack.isoInv (Y_stack.pullComp (C.mor W i) (C.p1 W i j) y₂))).toFun v
          ((F.pullCompat (C.p1 W i j) (Y_stack.pull (C.mor W i) y₂)).toFun v
            ((F.pullCompat (C.mor W i) y₂).toFun (C.comp (C.p1 W i j) v)
              (Eq.ndrec q1 (C.comp_assoc (C.mor W i) (C.p1 W i j) v)))))) = _
    rw [map_pullComp_inv, map_eqPull, F.pullCompat_comp,
      map_pullComp_inv, map_eqPull, F.pullCompat_comp, pullCompat_nat_apply, hloc_F j,
      hχ_nd, hχ_nd]
    rfl
  obtain ⟨φ, hφ⟩ := Y_stack.iso_glue W φ_loc hoverlap
  refine ⟨φ, ?_⟩
  apply quotientIso_ext
  intro U v q
  let W' := C.pbCover v W
  apply (F.obj y₂).torsor.slice.sep v W'
  intro a
  let i := C.pbIdx v W a
  let k := C.pbMor v W a
  let e := C.pbComm v W a
  apply ndrec_inj _ _ e
  have h1 : Eq.ndrec ((F.obj y₂).torsor.slice.res (C.mor W' a) ((F.map φ).toFun v q)) e =
      (F.map φ).toFun (C.comp (C.mor W i) k) (Eq.ndrec ((F.obj y₁).torsor.slice.res (C.mor W' a) q) e) := by
    rw [← (F.map φ).natural v (C.mor W' a) q, ← quotientIso_ndrec (F.map φ) e]
  have h2 : Eq.ndrec ((F.obj y₂).torsor.slice.res (C.mor W' a) (χ.toFun v q)) e =
      χ.toFun (C.comp (C.mor W i) k) (Eq.ndrec ((F.obj y₁).torsor.slice.res (C.mor W' a) q) e) := by
    have hn := χ.natural v (C.mor W' a) q
    change χ.toFun (C.comp v (C.mor W' a)) ((F.obj y₁).torsor.slice.res (C.mor W' a) q) =
      (F.obj y₂).torsor.slice.res (C.mor W' a) (χ.toFun v q) at hn
    rw [← hn]
    exact (quotientIso_ndrec χ e ((F.obj y₁).torsor.slice.res (C.mor W' a) q)).symm
  change Eq.ndrec ((F.obj y₂).torsor.slice.res (C.mor W' a) ((F.map φ).toFun v q)) e =
    Eq.ndrec ((F.obj y₂).torsor.slice.res (C.mor W' a) (χ.toFun v q)) e
  rw [h1, h2]
  apply quotientIso_toFun_inj (F.pullCompat (C.mor W i) y₂) k
  rw [← pullCompat_nat_apply F (C.mor W i) φ k, hφ i, hloc_F i]

private theorem psiMorphism_ess_surj {C : Site} {G : GroupSheaf C} {Y_stack : Stack C}
    {X : GSheaf G} {F : StackMorphism Y_stack X} (R : RepFiberProd F) {T : C.Obj}
    (q : QuotientObj (Y_GSheaf R) T) :
    ∃ (y : Y_stack.Obj T), Nonempty (QuotientIso ((psiMorphism R).obj y) q) := by
  obtain ⟨W, hW⟩ := q.torsor.loc_nonempty
  let qs : ∀ i, q.torsor.slice.val (C.mor W i) := fun i => Classical.choice (hW i)
  let ys : ∀ i, R.Y.val (C.dom W i) := fun i => q.map.toFun (C.mor W i) (qs i)
  let y_loc : ∀ i, Y_stack.Obj (C.dom W i) := fun i => R.pr2 (ys i)
  let q_p1 : ∀ i j, q.torsor.slice.val (C.comp (C.mor W i) (C.p1 W i j)) :=
    fun i j => q.torsor.slice.res (C.p1 W i j) (qs i)
  let q_p2 : ∀ i j, q.torsor.slice.val (C.comp (C.mor W i) (C.p1 W i j)) :=
    fun i j => Eq.ndrec (q.torsor.slice.res (C.p2 W i j) (qs j)) (C.overlap_comm W i j).symm
  let g_tr : ∀ i j, { g : G.sheaf.val (C.overlap W i j) // q.torsor.smul g (q_p2 i j) = q_p1 i j } :=
    fun i j => q.torsor.trans (q_p2 i j) (q_p1 i j)
  have hy_ov : ∀ i j, R.Y.res (C.p1 W i j) (ys i) = smulY R (g_tr i j).1 (R.Y.res (C.p2 W i j) (ys j)) := by
    intro i j
    have hn1 := q.map.natural (C.mor W i) (C.p1 W i j) (qs i)
    have hn2 := q.map.natural (C.mor W j) (C.p2 W i j) (qs j)
    change q.map.toFun (C.comp (C.mor W i) (C.p1 W i j)) (q_p1 i j) = R.Y.res (C.p1 W i j) (ys i) at hn1
    change q.map.toFun (C.comp (C.mor W j) (C.p2 W i j)) (q.torsor.slice.res (C.p2 W i j) (qs j)) =
      R.Y.res (C.p2 W i j) (ys j) at hn2
    have hq_map := congrArg (q.map.toFun (C.comp (C.mor W i) (C.p1 W i j))) (g_tr i j).2
    have heqv := q.map.equivariant (C.comp (C.mor W i) (C.p1 W i j)) (g_tr i j).1 (q_p2 i j)
    change q.map.toFun (C.comp (C.mor W i) (C.p1 W i j)) (q.torsor.smul (g_tr i j).1 (q_p2 i j)) =
      smulY R (g_tr i j).1 (q.map.toFun (C.comp (C.mor W i) (C.p1 W i j)) (q_p2 i j)) at heqv
    rw [← hn1, ← hq_map, heqv, equivMap_ndrec q.map (C.overlap_comm W i j).symm _, hn2]
  let φ_ij : ∀ i j, Y_stack.Iso (Y_stack.pull (C.p1 W i j) (y_loc i))
      (Y_stack.pull (C.p2 W i j) (y_loc j)) := fun i j =>
    Y_stack.isoComp (Y_stack.isoInv (R.pr2_res (C.p2 W i j) (ys j)))
      (Y_stack.isoComp (psiY R (g_tr i j).1 (R.Y.res (C.p2 W i j) (ys j)))
        (Y_stack.isoComp ((hy_ov i j) ▸ Y_stack.isoId (R.pr2 (R.Y.res (C.p1 W i j) (ys i))))
          (R.pr2_res (C.p1 W i j) (ys i))))
  have hφ_ij_F : ∀ i j {U} (v : C.Hom U (C.overlap W i j)) (h : G.sheaf.val U),
      (F.map (φ_ij i j)).toFun v
        ((F.pullCompat (C.p1 W i j) (y_loc i)).toFun v
          ((R.eta (ys i)).toFun (C.comp (C.p1 W i j) v) h)) =
      (F.pullCompat (C.p2 W i j) (y_loc j)).toFun v
        ((R.eta (ys j)).toFun (C.comp (C.p2 W i j) v) (G.mul h (G.sheaf.res v (g_tr i j).1))) := by
    intro i j U v h
    dsimp only [φ_ij]
    rw [F.map_comp, F.map_comp, F.map_comp]
    change (F.map (Y_stack.isoInv (R.pr2_res (C.p2 W i j) (ys j)))).toFun v
      ((F.map (psiY R (g_tr i j).1 (R.Y.res (C.p2 W i j) (ys j)))).toFun v
        ((F.map ((hy_ov i j) ▸ Y_stack.isoId _)).toFun v
          ((F.map (R.pr2_res (C.p1 W i j) (ys i))).toFun v
            ((F.pullCompat (C.p1 W i j) (y_loc i)).toFun v
              ((R.eta (ys i)).toFun (C.comp (C.p1 W i j) v) h))))) = _
    rw [R.eta_res]
    have htr : ∀ {a b : R.Y.val (C.overlap W i j)} (e : a = b),
        (F.map (e ▸ Y_stack.isoId (R.pr2 a))).toFun v ((R.eta a).toFun v h) =
          (R.eta b).toFun v h := by
      intro a b e; cases e
      exact congrArg (fun z => z.toFun v ((R.eta a).toFun v h)) (F.map_id (R.pr2 a))
    rw [htr (hy_ov i j), psiY_compat, ← R.eta_res (C.p2 W i j) (ys j) v, map_inv_apply]
  have hcocycle_g : ∀ i j k,
      G.mul (G.sheaf.res (C.p12 W i j k) (g_tr i j).1)
            (G.sheaf.res (C.p23 W i j k) (g_tr j k).1) =
        G.sheaf.res (C.p13 W i j k) (g_tr i k).1 := by
    intro i j k
    let e_base : C.comp (C.comp (C.mor W i) (C.p1 W i j)) (C.p12 W i j k) =
        C.comp (C.comp (C.mor W k) (C.p2 W i k)) (C.p13 W i j k) :=
      (C.comp_assoc _ _ _).trans
        ((congrArg (C.comp (C.mor W i)) (C.triple_1 W i j k)).trans
          ((C.comp_assoc _ _ _).symm.trans
            (congrArg (fun w => C.comp w (C.p13 W i j k)) (C.overlap_comm W i k))))
    let base_k : q.torsor.slice.val (C.comp (C.comp (C.mor W i) (C.p1 W i j)) (C.p12 W i j k)) :=
      Eq.ndrec (q.torsor.slice.res (C.p13 W i j k) (q.torsor.slice.res (C.p2 W i k) (qs k))) e_base.symm
    apply q.torsor.free _ _ base_k
    have h1 : q.torsor.smul (G.sheaf.res (C.p12 W i j k) (g_tr i j).1)
        (q.torsor.slice.res (C.p12 W i j k) (q_p2 i j)) =
        q.torsor.slice.res (C.p12 W i j k) (q_p1 i j) := by
      rw [← q.torsor.res_smul, (g_tr i j).2]
    have h2 : q.torsor.smul (G.sheaf.res (C.p23 W i j k) (g_tr j k).1)
        (q.torsor.slice.res (C.p23 W i j k) (q_p2 j k)) =
        q.torsor.slice.res (C.p23 W i j k) (q_p1 j k) := by
      rw [← q.torsor.res_smul, (g_tr j k).2]
    have h3 : q.torsor.smul (G.sheaf.res (C.p13 W i j k) (g_tr i k).1)
        (q.torsor.slice.res (C.p13 W i j k) (q_p2 i k)) =
        q.torsor.slice.res (C.p13 W i j k) (q_p1 i k) := by
      rw [← q.torsor.res_smul, (g_tr i k).2]
    have e_12_23 : C.comp (C.comp (C.mor W j) (C.p1 W j k)) (C.p23 W i j k) =
        C.comp (C.comp (C.mor W i) (C.p1 W i j)) (C.p12 W i j k) :=
      (C.comp_assoc _ _ _).trans
        ((congrArg (C.comp (C.mor W j)) (C.triple_2 W i j k).symm).trans
          ((C.comp_assoc _ _ _).symm.trans
            (congrArg (fun w => C.comp w (C.p12 W i j k)) (C.overlap_comm W i j).symm)))
    have e_13 : C.comp (C.comp (C.mor W i) (C.p1 W i k)) (C.p13 W i j k) =
        C.comp (C.comp (C.mor W i) (C.p1 W i j)) (C.p12 W i j k) :=
      (C.comp_assoc _ _ _).trans
        ((congrArg (C.comp (C.mor W i)) (C.triple_1 W i j k).symm).trans
          (C.comp_assoc _ _ _).symm)
    have hres_eq : ∀ {A : C.Obj} (idx : C.Idx W) {f₁ f₂ : C.Hom A (C.dom W idx)} (e : f₁ = f₂)
        {w : C.Hom A T} (e₁ : C.comp (C.mor W idx) f₁ = w) (e₂ : C.comp (C.mor W idx) f₂ = w),
        Eq.ndrec (q.torsor.slice.res f₁ (qs idx)) e₁ = Eq.ndrec (q.torsor.slice.res f₂ (qs idx)) e₂ := by
      intro _ _ _ _ e _ _ _; cases e; rfl
    have hbase_23 : Eq.ndrec (q.torsor.slice.res (C.p23 W i j k) (q_p2 j k)) e_12_23 = base_k := by
      dsimp only [q_p2, base_k]
      rw [slice_res_ndrec, ← q.torsor.slice.res_comp, ← q.torsor.slice.res_comp]
      exact (ndrec_ndrec _ _ _).trans ((ndrec_ndrec _ _ _).trans
        ((hres_eq k (C.triple_3 W i j k) _ _).trans (ndrec_ndrec _ _ _).symm))
    have hbase_13 : Eq.ndrec (q.torsor.slice.res (C.p13 W i j k) (q_p2 i k)) e_13 = base_k := by
      dsimp only [q_p2, base_k]
      rw [slice_res_ndrec]
      exact ndrec_ndrec _ _ _
    have hmid : Eq.ndrec (q.torsor.slice.res (C.p23 W i j k) (q_p1 j k)) e_12_23 =
        q.torsor.slice.res (C.p12 W i j k) (q_p2 i j) := by
      dsimp only [q_p1, q_p2]
      rw [slice_res_ndrec, ← q.torsor.slice.res_comp, ← q.torsor.slice.res_comp]
      exact (ndrec_ndrec _ _ _).trans
        ((hres_eq j (C.triple_2 W i j k).symm _ _).trans (ndrec_ndrec _ _ _).symm)
    have htop : Eq.ndrec (q.torsor.slice.res (C.p13 W i j k) (q_p1 i k)) e_13 =
        q.torsor.slice.res (C.p12 W i j k) (q_p1 i j) := by
      dsimp only [q_p1]
      rw [← q.torsor.slice.res_comp, ← q.torsor.slice.res_comp]
      exact (ndrec_ndrec _ _ _).trans (hres_eq i (C.triple_1 W i j k).symm _ _)
    calc q.torsor.smul (G.mul (G.sheaf.res (C.p12 W i j k) (g_tr i j).1)
            (G.sheaf.res (C.p23 W i j k) (g_tr j k).1)) base_k
        = q.torsor.smul (G.sheaf.res (C.p12 W i j k) (g_tr i j).1)
            (q.torsor.smul (G.sheaf.res (C.p23 W i j k) (g_tr j k).1)
              (Eq.ndrec (q.torsor.slice.res (C.p23 W i j k) (q_p2 j k)) e_12_23)) := by
            rw [q.torsor.mul_smul, hbase_23]
      _ = q.torsor.slice.res (C.p12 W i j k) (q_p1 i j) := by
            rw [torsor_smul_ndrec, h2, hmid, h1]
      _ = q.torsor.smul (G.sheaf.res (C.p13 W i j k) (g_tr i k).1)
            (Eq.ndrec (q.torsor.slice.res (C.p13 W i j k) (q_p2 i k)) e_13) := by
            rw [torsor_smul_ndrec, h3, htop]
      _ = q.torsor.smul (G.sheaf.res (C.p13 W i j k) (g_tr i k).1) base_k := by
            rw [hbase_13]
  have hcocycle : ∀ i j k,
      let t1 := Y_stack.isoComp (Y_stack.pullComp (C.p1 W i k) (C.p13 W i j k) (y_loc i))
        (Y_stack.isoComp (C.triple_1 W i j k ▸ Y_stack.isoId (Y_stack.pull (C.comp (C.p1 W i j) (C.p12 W i j k)) (y_loc i)))
          (Y_stack.isoInv (Y_stack.pullComp (C.p1 W i j) (C.p12 W i j k) (y_loc i))))
      let t2 := Y_stack.isoComp (Y_stack.pullComp (C.p1 W j k) (C.p23 W i j k) (y_loc j))
        (Y_stack.isoComp (C.triple_2 W i j k ▸ Y_stack.isoId (Y_stack.pull (C.comp (C.p2 W i j) (C.p12 W i j k)) (y_loc j)))
          (Y_stack.isoInv (Y_stack.pullComp (C.p2 W i j) (C.p12 W i j k) (y_loc j))))
      let t3 := Y_stack.isoComp (Y_stack.pullComp (C.p2 W i k) (C.p13 W i j k) (y_loc k))
        (Y_stack.isoComp (C.triple_3 W i j k ▸ Y_stack.isoId (Y_stack.pull (C.comp (C.p2 W j k) (C.p23 W i j k)) (y_loc k)))
          (Y_stack.isoInv (Y_stack.pullComp (C.p2 W j k) (C.p23 W i j k) (y_loc k))))
      Y_stack.isoComp t3 (Y_stack.isoComp (Y_stack.pullMap (C.p23 W i j k) (φ_ij j k))
        (Y_stack.isoComp t2 (Y_stack.pullMap (C.p12 W i j k) (φ_ij i j)))) =
      Y_stack.isoComp (Y_stack.pullMap (C.p13 W i j k) (φ_ij i k)) t1 := by
    intro i j k
    apply F_map_faithful R
    apply quotientIso_ext
    intro U v p
    let p_in := (F.pullCompat (C.p12 W i j k) (Y_stack.pull (C.p1 W i j) (y_loc i))).toFun v
      ((F.pullCompat (C.p1 W i j) (y_loc i)).toFun (C.comp (C.p12 W i j k) v)
        ((R.eta (ys i)).toFun (C.comp (C.p1 W i j) (C.comp (C.p12 W i j k) v)) G.one))
    let tr := (F.obj (Y_stack.pull (C.p12 W i j k) (Y_stack.pull (C.p1 W i j) (y_loc i)))).torsor.trans p_in p
    rw [← tr.2, (F.map _).equivariant, (F.map _).equivariant]
    apply congrArg ((F.obj (Y_stack.pull (C.p13 W i j k) (Y_stack.pull (C.p2 W i k) (y_loc k)))).torsor.smul tr.1)
    dsimp only [p_in]
    repeat rw [F.map_comp]
    change (F.map (Y_stack.pullComp (C.p2 W i k) (C.p13 W i j k) (y_loc k))).toFun v
      ((F.map (C.triple_3 W i j k ▸ Y_stack.isoId _)).toFun v
        ((F.map (Y_stack.isoInv (Y_stack.pullComp (C.p2 W j k) (C.p23 W i j k) (y_loc k)))).toFun v
          ((F.map (Y_stack.pullMap (C.p23 W i j k) (φ_ij j k))).toFun v
            ((F.map (Y_stack.pullComp (C.p1 W j k) (C.p23 W i j k) (y_loc j))).toFun v
              ((F.map (C.triple_2 W i j k ▸ Y_stack.isoId _)).toFun v
                ((F.map (Y_stack.isoInv (Y_stack.pullComp (C.p2 W i j) (C.p12 W i j k) (y_loc j)))).toFun v
                  ((F.map (Y_stack.pullMap (C.p12 W i j k) (φ_ij i j))).toFun v
                    ((F.pullCompat (C.p12 W i j k) (Y_stack.pull (C.p1 W i j) (y_loc i))).toFun v
                      ((F.pullCompat (C.p1 W i j) (y_loc i)).toFun (C.comp (C.p12 W i j k) v)
                        ((R.eta (ys i)).toFun (C.comp (C.p1 W i j) (C.comp (C.p12 W i j k) v)) G.one)))))))))) =
      (F.map (Y_stack.pullMap (C.p13 W i j k) (φ_ij i k))).toFun v
        ((F.map (Y_stack.pullComp (C.p1 W i k) (C.p13 W i j k) (y_loc i))).toFun v
          ((F.map (C.triple_1 W i j k ▸ Y_stack.isoId _)).toFun v
            ((F.map (Y_stack.isoInv (Y_stack.pullComp (C.p1 W i j) (C.p12 W i j k) (y_loc i)))).toFun v
              ((F.pullCompat (C.p12 W i j k) (Y_stack.pull (C.p1 W i j) (y_loc i))).toFun v
                ((F.pullCompat (C.p1 W i j) (y_loc i)).toFun (C.comp (C.p12 W i j k) v)
                  ((R.eta (ys i)).toFun (C.comp (C.p1 W i j) (C.comp (C.p12 W i j k) v)) G.one))))))
    have eta_cast : ∀ {A B : C.Obj} (y₀ : R.Y.val B) {w₁ w₂ : C.Hom A B} (e : w₁ = w₂)
        (g : G.sheaf.val A),
        Eq.ndrec ((R.eta y₀).toFun w₁ g) e = (R.eta y₀).toFun w₂ g := by
      intro _ _ _ _ _ e _; cases e; rfl
    rw [pullCompat_nat_apply, hφ_ij_F i j,
      ← eta_cast (ys j) (C.comp_assoc (C.p2 W i j) (C.p12 W i j k) v),
      map_pullComp_inv, map_eqPull, F.pullCompat_comp,
      eta_cast (ys j) _, eta_cast (ys j) _,
      pullCompat_nat_apply, hφ_ij_F j k,
      ← eta_cast (ys k) (C.comp_assoc (C.p2 W j k) (C.p23 W i j k) v),
      map_pullComp_inv, map_eqPull, F.pullCompat_comp,
      eta_cast (ys k) _, eta_cast (ys k) _,
      ← eta_cast (ys i) (C.comp_assoc (C.p1 W i j) (C.p12 W i j k) v),
      map_pullComp_inv, map_eqPull, F.pullCompat_comp,
      eta_cast (ys i) _, eta_cast (ys i) _,
      pullCompat_nat_apply, hφ_ij_F i k]
    have hg_eq : G.mul (G.mul G.one (G.sheaf.res (C.comp (C.p12 W i j k) v) (g_tr i j).1))
          (G.sheaf.res (C.comp (C.p23 W i j k) v) (g_tr j k).1) =
        G.mul G.one (G.sheaf.res (C.comp (C.p13 W i j k) v) (g_tr i k).1) := by
      rw [G.one_mul, G.one_mul, G.sheaf.res_comp, G.sheaf.res_comp, G.sheaf.res_comp,
        ← G.res_mul, hcocycle_g i j k]
    exact congrArg (fun z => (F.pullCompat (C.p13 W i j k) (Y_stack.pull (C.p2 W i k) (y_loc k))).toFun v
      ((F.pullCompat (C.p2 W i k) (y_loc k)).toFun (C.comp (C.p13 W i j k) v)
        ((R.eta (ys k)).toFun (C.comp (C.p2 W i k) (C.comp (C.p13 W i j k) v)) z))) hg_eq
  obtain ⟨y, α, hα⟩ := Y_stack.obj_descent W y_loc φ_ij hcocycle
  refine ⟨y, ⟨?_⟩⟩
  -- Local comparison lemma: if `v = mor W i ∘ h₁ = mor W j ∘ h₂`, the two local sections agree
  let g_loc : ∀ {U} (v : C.Hom U T) (p : (F.obj y).torsor.slice.val v)
      (i : C.Idx W) (h : C.Hom U (C.dom W i)) (e : v = C.comp (C.mor W i) h),
      { g : G.sheaf.val U //
        (F.obj (y_loc i)).torsor.smul g ((R.eta (ys i)).toFun h G.one) =
          (F.map (α i)).toFun h ((F.pullCompat (C.mor W i) y).toFun h (Eq.ndrec p e)) } :=
    fun v p i h e => (F.obj (y_loc i)).torsor.trans ((R.eta (ys i)).toFun h G.one)
      ((F.map (α i)).toFun h ((F.pullCompat (C.mor W i) y).toFun h (Eq.ndrec p e)))
  have hloc_agree : ∀ {U} (v : C.Hom U T) (p : (F.obj y).torsor.slice.val v)
      (i j : C.Idx W) (h₁ : C.Hom U (C.dom W i)) (h₂ : C.Hom U (C.dom W j))
      (e₁ : v = C.comp (C.mor W i) h₁) (e₂ : v = C.comp (C.mor W j) h₂),
      Eq.ndrec (q.torsor.smul (g_loc v p i h₁ e₁).1 (q.torsor.slice.res h₁ (qs i))) e₁.symm =
      Eq.ndrec (q.torsor.smul (g_loc v p j h₂ e₂).1 (q.torsor.slice.res h₂ (qs j))) e₂.symm := by
    intro U v p i j h₁ h₂ e₁ e₂
    let e₁₂ : C.comp (C.mor W i) h₁ = C.comp (C.mor W j) h₂ := e₁.symm.trans e₂
    let k : C.Hom U (C.overlap W i j) := C.overlapUniv W i j h₁ h₂ e₁₂
    have hk1 : C.comp (C.p1 W i j) k = h₁ := C.overlapUniv_p1 W i j h₁ h₂ e₁₂
    have hk2 : C.comp (C.p2 W i j) k = h₂ := C.overlapUniv_p2 W i j h₁ h₂ e₁₂
    -- Evaluate `F.map (hα i j)` at `C.id U` (via `k`) to get `g₁ * res k g_ij = g₂`
    have hα_k := congrArg (fun (qiso : QuotientIso _ _) =>
      qiso.toFun k ((F.pullCompat (C.p1 W i j) (Y_stack.pull (C.mor W i) y)).toFun k
        ((F.pullCompat (C.mor W i) y).toFun (C.comp (C.p1 W i j) k)
          (Eq.ndrec p (e₁.trans (congrArg (C.comp (C.mor W i)) hk1.symm))))))
      (congrArg F.map (hα i j))
    rw [F.map_comp (φ_ij i j), F.map_comp (Y_stack.pullMap (C.p2 W i j) (α j)),
      F.map_comp (Y_stack.pullComp (C.mor W j) (C.p2 W i j) y),
      F.map_comp _ (Y_stack.isoInv (Y_stack.pullComp (C.mor W i) (C.p1 W i j) y))] at hα_k
    dsimp only [QuotientIso.comp] at hα_k
    have hlhs : (F.map (φ_ij i j)).toFun k
        ((F.map (Y_stack.pullMap (C.p1 W i j) (α i))).toFun k
          ((F.pullCompat (C.p1 W i j) (Y_stack.pull (C.mor W i) y)).toFun k
            ((F.pullCompat (C.mor W i) y).toFun (C.comp (C.p1 W i j) k)
              (Eq.ndrec p (e₁.trans (congrArg (C.comp (C.mor W i)) hk1.symm)))))) =
      (F.pullCompat (C.p2 W i j) (y_loc j)).toFun k
        ((R.eta (ys j)).toFun (C.comp (C.p2 W i j) k)
          (G.mul (g_loc v p i h₁ e₁).1 (G.sheaf.res k (g_tr i j).1))) := by
      rw [pullCompat_nat_apply]
      have hcast1 : (F.map (α i)).toFun (C.comp (C.p1 W i j) k)
          ((F.pullCompat (C.mor W i) y).toFun (C.comp (C.p1 W i j) k)
            (Eq.ndrec p (e₁.trans (congrArg (C.comp (C.mor W i)) hk1.symm)))) =
        (R.eta (ys i)).toFun (C.comp (C.p1 W i j) k) (g_loc v p i h₁ e₁).1 := by
        have hstep := (g_loc v p i h₁ e₁).2
        rw [← eta_trivial_eq (R.eta (ys i)) h₁ (g_loc v p i h₁ e₁).1] at hstep
        have htr : ∀ {w₁ w₂ : C.Hom U (C.dom W i)} (ew : w₁ = w₂) (ev : v = C.comp (C.mor W i) w₁)
            (g : G.sheaf.val U),
            (F.map (α i)).toFun w₁ ((F.pullCompat (C.mor W i) y).toFun w₁ (Eq.ndrec p ev)) =
              (R.eta (ys i)).toFun w₁ g →
            (F.map (α i)).toFun w₂ ((F.pullCompat (C.mor W i) y).toFun w₂
              (Eq.ndrec p (ev.trans (congrArg (C.comp (C.mor W i)) ew)))) =
              (R.eta (ys i)).toFun w₂ g := by
          intro _ _ ew _ _ h; cases ew; exact h
        exact htr hk1.symm e₁ (g_loc v p i h₁ e₁).1 hstep.symm
      rw [hcast1, hφ_ij_F i j]
    have hrhs : (F.map (Y_stack.pullMap (C.p2 W i j) (α j))).toFun k
        ((F.map (Y_stack.pullComp (C.mor W j) (C.p2 W i j) y)).toFun k
          ((F.map (C.overlap_comm W i j ▸ Y_stack.isoId _)).toFun k
            ((F.map (Y_stack.isoInv (Y_stack.pullComp (C.mor W i) (C.p1 W i j) y))).toFun k
              ((F.pullCompat (C.p1 W i j) (Y_stack.pull (C.mor W i) y)).toFun k
                ((F.pullCompat (C.mor W i) y).toFun (C.comp (C.p1 W i j) k)
                  (Eq.ndrec p (e₁.trans (congrArg (C.comp (C.mor W i)) hk1.symm)))))))) =
      (F.pullCompat (C.p2 W i j) (y_loc j)).toFun k
        ((R.eta (ys j)).toFun (C.comp (C.p2 W i j) k) (g_loc v p j h₂ e₂).1) := by
      let p0 : (F.obj y).torsor.slice.val (C.comp (C.comp (C.mor W i) (C.p1 W i j)) k) :=
        Eq.ndrec p ((e₁.trans (congrArg (C.comp (C.mor W i)) hk1.symm)).trans (C.comp_assoc _ _ _).symm)
      have hp0 : Eq.ndrec p (e₁.trans (congrArg (C.comp (C.mor W i)) hk1.symm)) =
          Eq.ndrec p0 (C.comp_assoc (C.mor W i) (C.p1 W i j) k) := by
        dsimp only [p0]; exact (ndrec_ndrec _ _ _).symm
      rw [hp0, map_pullComp_inv, map_eqPull, F.pullCompat_comp, pullCompat_nat_apply]
      apply congrArg ((F.pullCompat (C.p2 W i j) (y_loc j)).toFun k)
      have hp2 : Eq.ndrec (Eq.ndrec p0 (congrArg (fun w => C.comp w k) (C.overlap_comm W i j)))
          (C.comp_assoc (C.mor W j) (C.p2 W i j) k) =
        Eq.ndrec p (e₂.trans (congrArg (C.comp (C.mor W j)) hk2.symm)) := by
        dsimp only [p0]; exact (ndrec_ndrec _ _ _).trans (ndrec_ndrec _ _ _)
      rw [hp2]
      have hstep := (g_loc v p j h₂ e₂).2
      rw [← eta_trivial_eq (R.eta (ys j)) h₂ (g_loc v p j h₂ e₂).1] at hstep
      have htr : ∀ {w₁ w₂ : C.Hom U (C.dom W j)} (ew : w₁ = w₂) (ev : v = C.comp (C.mor W j) w₁)
          (g : G.sheaf.val U),
          (F.map (α j)).toFun w₁ ((F.pullCompat (C.mor W j) y).toFun w₁ (Eq.ndrec p ev)) =
            (R.eta (ys j)).toFun w₁ g →
          (F.map (α j)).toFun w₂ ((F.pullCompat (C.mor W j) y).toFun w₂
            (Eq.ndrec p (ev.trans (congrArg (C.comp (C.mor W j)) ew)))) =
            (R.eta (ys j)).toFun w₂ g := by
        intro _ _ ew _ _ h; cases ew; exact h
      exact htr hk2.symm e₂ (g_loc v p j h₂ e₂).1 hstep.symm
    change (F.map (φ_ij i j)).toFun k
        ((F.map (Y_stack.pullMap (C.p1 W i j) (α i))).toFun k
          ((F.pullCompat (C.p1 W i j) (Y_stack.pull (C.mor W i) y)).toFun k
            ((F.pullCompat (C.mor W i) y).toFun (C.comp (C.p1 W i j) k)
              (Eq.ndrec p (e₁.trans (congrArg (C.comp (C.mor W i)) hk1.symm)))))) =
      (F.map (Y_stack.pullMap (C.p2 W i j) (α j))).toFun k
        ((F.map (Y_stack.pullComp (C.mor W j) (C.p2 W i j) y)).toFun k
          ((F.map (C.overlap_comm W i j ▸ Y_stack.isoId _)).toFun k
            ((F.map (Y_stack.isoInv (Y_stack.pullComp (C.mor W i) (C.p1 W i j) y))).toFun k
              ((F.pullCompat (C.p1 W i j) (Y_stack.pull (C.mor W i) y)).toFun k
                ((F.pullCompat (C.mor W i) y).toFun (C.comp (C.p1 W i j) k)
                  (Eq.ndrec p (e₁.trans (congrArg (C.comp (C.mor W i)) hk1.symm)))))))) at hα_k
    rw [hlhs, hrhs] at hα_k
    have hη_eq := quotientIso_toFun_inj (F.pullCompat (C.p2 W i j) (y_loc j)) k hα_k
    rw [eta_trivial_eq (R.eta (ys j)) (C.comp (C.p2 W i j) k) (G.mul (g_loc v p i h₁ e₁).1 (G.sheaf.res k (g_tr i j).1)),
      eta_trivial_eq (R.eta (ys j)) (C.comp (C.p2 W i j) k) (g_loc v p j h₂ e₂).1] at hη_eq
    have hg_eq : G.mul (g_loc v p i h₁ e₁).1 (G.sheaf.res k (g_tr i j).1) = (g_loc v p j h₂ e₂).1 :=
      (F.obj (y_loc j)).torsor.free _ _ _ hη_eq
    -- Deduce equality of the two local sections in `q.torsor.slice.val v`
    have hq_rel : Eq.ndrec (q.torsor.slice.res h₁ (qs i)) e₁.symm =
        q.torsor.smul (G.sheaf.res k (g_tr i j).1)
          (Eq.ndrec (q.torsor.slice.res h₂ (qs j)) e₂.symm) := by
      have hk_tr : q.torsor.smul (G.sheaf.res k (g_tr i j).1) (q.torsor.slice.res k (q_p2 i j)) =
          q.torsor.slice.res k (q_p1 i j) := by
        rw [← q.torsor.res_smul, (g_tr i j).2]
      have e_k : C.comp (C.comp (C.mor W i) (C.p1 W i j)) k = v :=
        (C.comp_assoc _ _ _).trans ((congrArg (C.comp (C.mor W i)) hk1).trans e₁.symm)
      have hres_eq : ∀ (idx : C.Idx W) {f₁ f₂ : C.Hom U (C.dom W idx)} (e : f₁ = f₂)
          (ef₁ : C.comp (C.mor W idx) f₁ = v) (ef₂ : C.comp (C.mor W idx) f₂ = v),
          Eq.ndrec (q.torsor.slice.res f₁ (qs idx)) ef₁ =
            Eq.ndrec (q.torsor.slice.res f₂ (qs idx)) ef₂ := by
        intro _ _ _ e _ _; cases e; rfl
      have hL : Eq.ndrec (q.torsor.slice.res k (q_p1 i j)) e_k =
          Eq.ndrec (q.torsor.slice.res h₁ (qs i)) e₁.symm := by
        dsimp only [q_p1]
        rw [← q.torsor.slice.res_comp]
        exact (ndrec_ndrec _ _ _).trans (hres_eq i hk1 _ _)
      have hR : Eq.ndrec (q.torsor.slice.res k (q_p2 i j)) e_k =
          Eq.ndrec (q.torsor.slice.res h₂ (qs j)) e₂.symm := by
        dsimp only [q_p2]
        rw [slice_res_ndrec, ← q.torsor.slice.res_comp]
        exact (ndrec_ndrec _ _ _).trans ((ndrec_ndrec _ _ _).trans (hres_eq j hk2 _ _))
      rw [← hL, ← hk_tr, ← torsor_smul_ndrec, hR]
    rw [← torsor_smul_ndrec, hq_rel, ← q.torsor.mul_smul, hg_eq, torsor_smul_ndrec]
  -- Glue local sections along `pbCover v W` to obtain `χ_fun v p`
  let χ_val : ∀ {U} (v : C.Hom U T) (p : (F.obj y).torsor.slice.val v),
      { r : q.torsor.slice.val v //
        ∀ (a : C.Idx (C.pbCover v W)),
          q.torsor.slice.res (C.mor (C.pbCover v W) a) r =
            Eq.ndrec (q.torsor.smul
              (g_loc (C.comp v (C.mor (C.pbCover v W) a))
                ((F.obj y).torsor.slice.res (C.mor (C.pbCover v W) a) p)
                (C.pbIdx v W a) (C.pbMor v W a) (C.pbComm v W a)).1
              (q.torsor.slice.res (C.pbMor v W a) (qs (C.pbIdx v W a))))
              (C.pbComm v W a).symm } := fun {U} v p =>
    q.torsor.slice.glue v (C.pbCover v W)
      (fun a => Eq.ndrec (q.torsor.smul
          (g_loc (C.comp v (C.mor (C.pbCover v W) a))
            ((F.obj y).torsor.slice.res (C.mor (C.pbCover v W) a) p)
            (C.pbIdx v W a) (C.pbMor v W a) (C.pbComm v W a)).1
          (q.torsor.slice.res (C.pbMor v W a) (qs (C.pbIdx v W a))))
          (C.pbComm v W a).symm)
      (by
        intro a b
        let W' := C.pbCover v W
        let i := C.pbIdx v W a
        let j := C.pbIdx v W b
        let ha := C.pbMor v W a
        let hb := C.pbMor v W b
        let ea := C.pbComm v W a
        let eb := C.pbComm v W b
        let v_ov := C.comp (C.comp v (C.mor W' b)) (C.p2 W' a b)
        let p_ov : (F.obj y).torsor.slice.val v_ov :=
          (F.obj y).torsor.slice.res (C.p2 W' a b) ((F.obj y).torsor.slice.res (C.mor W' b) p)
        let e1 : v_ov = C.comp (C.mor W i) (C.comp ha (C.p1 W' a b)) :=
          (C.comp_assoc v (C.mor W' b) (C.p2 W' a b)).trans
            ((congrArg (C.comp v) (C.overlap_comm W' a b).symm).trans
              ((C.comp_assoc v (C.mor W' a) (C.p1 W' a b)).symm.trans
                ((congrArg (fun w => C.comp w (C.p1 W' a b)) ea).trans (C.comp_assoc _ _ _))))
        let e2 : v_ov = C.comp (C.mor W j) (C.comp hb (C.p2 W' a b)) :=
          (congrArg (fun w => C.comp w (C.p2 W' a b)) eb).trans (C.comp_assoc _ _ _)
        have h_res_g : ∀ {A B : C.Obj} {v' : C.Hom B T} (p' : (F.obj y).torsor.slice.val v')
            (idx : C.Idx W) (h : C.Hom B (C.dom W idx)) (e : v' = C.comp (C.mor W idx) h)
            (k : C.Hom A B) (e' : C.comp v' k = C.comp (C.mor W idx) (C.comp h k)),
            G.sheaf.res k (g_loc v' p' idx h e).1 =
              (g_loc (C.comp v' k) ((F.obj y).torsor.slice.res k p') idx (C.comp h k) e').1 := by
          intro A B v' p' idx h e k e'
          apply (F.obj (y_loc idx)).torsor.free _ _ ((R.eta (ys idx)).toFun (C.comp h k) G.one)
          rw [(g_loc _ _ _ _ e').2]
          have h1 := congrArg ((F.obj (y_loc idx)).torsor.slice.res k) (g_loc v' p' idx h e).2
          have hpc := (F.pullCompat (C.mor W idx) y).natural h k (Eq.ndrec p' e)
          rw [(F.obj (y_loc idx)).torsor.res_smul, ← (R.eta (ys idx)).natural h k G.one,
            ← (F.map (α idx)).natural h k, ← hpc] at h1
          change (F.obj (y_loc idx)).torsor.smul (G.sheaf.res k (g_loc v' p' idx h e).1)
              ((R.eta (ys idx)).toFun (C.comp h k) (G.sheaf.res k G.one)) =
            (F.map (α idx)).toFun (C.comp h k)
              ((F.pullCompat (C.mor W idx) y).toFun (C.comp h k)
                (Eq.ndrec ((F.obj y).torsor.slice.res k (Eq.ndrec p' e)) (C.comp_assoc (C.mor W idx) h k))) at h1
          rw [G.res_one, slice_res_ndrec, ndrec_ndrec] at h1
          exact h1
        have hga : G.sheaf.res (C.p1 W' a b)
            (g_loc (C.comp v (C.mor W' a)) ((F.obj y).torsor.slice.res (C.mor W' a) p) i ha ea).1 =
            (g_loc v_ov p_ov i (C.comp ha (C.p1 W' a b)) e1).1 := by
          have h1 := h_res_g ((F.obj y).torsor.slice.res (C.mor W' a) p) i ha ea (C.p1 W' a b)
            ((congrArg (fun w => C.comp w (C.p1 W' a b)) ea).trans (C.comp_assoc _ _ _))
          rw [h1]
          have hp_eq : Eq.ndrec ((F.obj y).torsor.slice.res (C.p1 W' a b)
              ((F.obj y).torsor.slice.res (C.mor W' a) p))
              ((C.comp_assoc v (C.mor W' a) (C.p1 W' a b)).trans
                ((congrArg (C.comp v) (C.overlap_comm W' a b)).trans
                  (C.comp_assoc v (C.mor W' b) (C.p2 W' a b)).symm)) = p_ov := by
            dsimp only [p_ov]
            rw [← (F.obj y).torsor.slice.res_comp, ← (F.obj y).torsor.slice.res_comp]
            have hres : ∀ {f₁ f₂ : C.Hom (C.overlap W' a b) U} (ef : f₁ = f₂)
                (ef₁ : C.comp v f₁ = v_ov) (ef₂ : C.comp v f₂ = v_ov),
                Eq.ndrec ((F.obj y).torsor.slice.res f₁ p) ef₁ =
                  Eq.ndrec ((F.obj y).torsor.slice.res f₂ p) ef₂ := by
              intro _ _ ef _ _; cases ef; rfl
            exact (ndrec_ndrec _ _ _).trans
              (hres (C.overlap_comm W' a b) _ _)
          have hcast_g : ∀ {w₁ w₂ : C.Hom (C.overlap W' a b) T} (ew : w₁ = w₂)
              (q₁ : (F.obj y).torsor.slice.val w₁) (e₁' : w₁ = C.comp (C.mor W i) (C.comp ha (C.p1 W' a b)))
              (e₂' : w₂ = C.comp (C.mor W i) (C.comp ha (C.p1 W' a b))),
              (g_loc w₁ q₁ i (C.comp ha (C.p1 W' a b)) e₁').1 =
                (g_loc w₂ (Eq.ndrec q₁ ew) i (C.comp ha (C.p1 W' a b)) e₂').1 := by
            intro _ _ ew _ _ _; cases ew; rfl
          rw [← hp_eq]
          exact hcast_g _ _ _ _
        have hgb : G.sheaf.res (C.p2 W' a b)
            (g_loc (C.comp v (C.mor W' b)) ((F.obj y).torsor.slice.res (C.mor W' b) p) j hb eb).1 =
            (g_loc v_ov p_ov j (C.comp hb (C.p2 W' a b)) e2).1 :=
          h_res_g ((F.obj y).torsor.slice.res (C.mor W' b) p) j hb eb (C.p2 W' a b) e2
        have hMain := hloc_agree v_ov p_ov i j (C.comp ha (C.p1 W' a b)) (C.comp hb (C.p2 W' a b)) e1 e2
        rw [slice_res_ndrec, q.torsor.res_smul, hga,
          ← q.torsor.slice.res_comp, torsor_smul_ndrec, ndrec_ndrec, ndrec_ndrec,
          slice_res_ndrec, q.torsor.res_smul, hgb,
          ← q.torsor.slice.res_comp, torsor_smul_ndrec, ndrec_ndrec]
        exact hMain)
  refine {
    toFun := fun v p => (χ_val v p).1
    natural := fun {_ U} v r p => by
      dsimp only [psiMorphism] at p ⊢
      apply q.torsor.slice.sep (C.comp v r) (C.pbCover (C.comp v r) W)
      intro a
      let W'' := C.pbCover (C.comp v r) W
      let i := C.pbIdx (C.comp v r) W a
      let hi := C.pbMor (C.comp v r) W a
      let ei := C.pbComm (C.comp v r) W a
      rw [(χ_val (C.comp v r) ((F.obj y).torsor.slice.res r p)).2 a]
      -- On the RHS, use `q.torsor.slice.sep` on `C.pbCover (C.comp v r) W`? Already inside `intro a`!
      -- Use `hχ_char` on `res (C.comp r (C.mor W'' a))`
      have h_lhs_rhs : q.torsor.slice.res (C.mor W'' a) (q.torsor.slice.res r (χ_val v p).1) =
          Eq.ndrec (q.torsor.slice.res (C.comp r (C.mor W'' a)) (χ_val v p).1)
            (C.comp_assoc v r (C.mor W'' a)).symm := by
        rw [q.torsor.slice.res_comp]
      rw [h_lhs_rhs]
      -- Compare `q.torsor.slice.res (C.comp r (C.mor W'' a)) (χ_val v p).1` with `χ_val` at `C.comp v (C.comp r (C.mor W'' a))`
      -- Better: restrict `(χ_val v p).1` to `C.pbCover v W`? Use `C.pbCover (C.comp r (C.mor W'' a)) (C.pbCover v W)`!
      let W3 := C.pbCover (C.comp r (C.mor W'' a)) (C.pbCover v W)
      apply q.torsor.slice.sep _ W3
      intro b
      let a' := C.pbIdx (C.comp r (C.mor W'' a)) (C.pbCover v W) b
      let kb := C.pbMor (C.comp r (C.mor W'' a)) (C.pbCover v W) b
      let eb := C.pbComm (C.comp r (C.mor W'' a)) (C.pbCover v W) b
      let j := C.pbIdx v W a'
      let hj := C.pbMor v W a'
      let ej := C.pbComm v W a'
      let mb := C.mor W3 b
      let v3 := C.comp (C.comp (C.comp v r) (C.mor W'' a)) mb
      let p3 : (F.obj y).torsor.slice.val v3 :=
        (F.obj y).torsor.slice.res mb ((F.obj y).torsor.slice.res (C.mor W'' a) ((F.obj y).torsor.slice.res r p))
      let e_i3 : v3 = C.comp (C.mor W i) (C.comp hi mb) :=
        (congrArg (fun w => C.comp w mb) ei).trans (C.comp_assoc _ _ _)
      let e_j3 : v3 = C.comp (C.mor W j) (C.comp hj kb) :=
        (congrArg (fun w => C.comp w mb) (C.comp_assoc v r (C.mor W'' a))).trans
          ((C.comp_assoc v (C.comp r (C.mor W'' a)) mb).trans
            ((congrArg (C.comp v) eb).trans
              ((C.comp_assoc v (C.mor (C.pbCover v W) a') kb).symm.trans
                ((congrArg (fun w => C.comp w kb) ej).trans (C.comp_assoc _ _ _)))))
      have h_res_g : ∀ {A B : C.Obj} {v' : C.Hom B T} (p' : (F.obj y).torsor.slice.val v')
          (idx : C.Idx W) (h : C.Hom B (C.dom W idx)) (e : v' = C.comp (C.mor W idx) h)
          (k : C.Hom A B) (e' : C.comp v' k = C.comp (C.mor W idx) (C.comp h k)),
          G.sheaf.res k (g_loc v' p' idx h e).1 =
            (g_loc (C.comp v' k) ((F.obj y).torsor.slice.res k p') idx (C.comp h k) e').1 := by
        intro A B v' p' idx h e k e'
        apply (F.obj (y_loc idx)).torsor.free _ _ ((R.eta (ys idx)).toFun (C.comp h k) G.one)
        rw [(g_loc _ _ _ _ e').2]
        have h1 := congrArg ((F.obj (y_loc idx)).torsor.slice.res k) (g_loc v' p' idx h e).2
        have hpc := (F.pullCompat (C.mor W idx) y).natural h k (Eq.ndrec p' e)
        rw [(F.obj (y_loc idx)).torsor.res_smul, ← (R.eta (ys idx)).natural h k G.one,
          ← (F.map (α idx)).natural h k, ← hpc] at h1
        change (F.obj (y_loc idx)).torsor.smul (G.sheaf.res k (g_loc v' p' idx h e).1)
            ((R.eta (ys idx)).toFun (C.comp h k) (G.sheaf.res k G.one)) =
          (F.map (α idx)).toFun (C.comp h k)
            ((F.pullCompat (C.mor W idx) y).toFun (C.comp h k)
              (Eq.ndrec ((F.obj y).torsor.slice.res k (Eq.ndrec p' e)) (C.comp_assoc (C.mor W idx) h k))) at h1
        rw [G.res_one, slice_res_ndrec, ndrec_ndrec] at h1
        exact h1
      -- Simplify LHS (using i)
      have hL : q.torsor.slice.res mb
          (Eq.ndrec (q.torsor.smul (g_loc (C.comp (C.comp v r) (C.mor W'' a))
              ((F.obj y).torsor.slice.res (C.mor W'' a) ((F.obj y).torsor.slice.res r p)) i hi ei).1
            (q.torsor.slice.res hi (qs i))) ei.symm) =
          Eq.ndrec (q.torsor.smul (g_loc v3 p3 i (C.comp hi mb) e_i3).1
            (q.torsor.slice.res (C.comp hi mb) (qs i))) e_i3.symm := by
        rw [slice_res_ndrec, q.torsor.res_smul,
          h_res_g _ i hi ei mb e_i3, ← q.torsor.slice.res_comp, torsor_smul_ndrec, ndrec_ndrec]
      -- Simplify RHS (using j)
      have hR : q.torsor.slice.res mb
          (Eq.ndrec (q.torsor.slice.res (C.comp r (C.mor W'' a)) (χ_val v p).1)
            (C.comp_assoc v r (C.mor W'' a)).symm) =
          Eq.ndrec (q.torsor.smul (g_loc v3 p3 j (C.comp hj kb) e_j3).1
            (q.torsor.slice.res (C.comp hj kb) (qs j))) e_j3.symm := by
        have hres_eq : ∀ {f₁ f₂ : C.Hom (C.dom W3 b) U} (ef : f₁ = f₂)
            (ef₁ : C.comp v f₁ = v3) (ef₂ : C.comp v f₂ = v3),
            Eq.ndrec (q.torsor.slice.res f₁ (χ_val v p).1) ef₁ =
              Eq.ndrec (q.torsor.slice.res f₂ (χ_val v p).1) ef₂ := by
          intro _ _ ef _ _; cases ef; rfl
        have hR1 : q.torsor.slice.res mb
            (Eq.ndrec (q.torsor.slice.res (C.comp r (C.mor W'' a)) (χ_val v p).1)
              (C.comp_assoc v r (C.mor W'' a)).symm) =
            Eq.ndrec (q.torsor.slice.res kb (q.torsor.slice.res (C.mor (C.pbCover v W) a') (χ_val v p).1))
              ((C.comp_assoc v (C.mor (C.pbCover v W) a') kb).trans
                ((congrArg (C.comp v) eb.symm).trans
                  ((C.comp_assoc v (C.comp r (C.mor W'' a)) mb).symm.trans
                    (congrArg (fun w => C.comp w mb) (C.comp_assoc v r (C.mor W'' a)).symm)))) := by
          rw [slice_res_ndrec, ← q.torsor.slice.res_comp, ← q.torsor.slice.res_comp]
          exact (ndrec_ndrec _ _ _).trans ((hres_eq eb _ _).trans (ndrec_ndrec _ _ _).symm)
        rw [hR1, (χ_val v p).2 a', slice_res_ndrec, q.torsor.res_smul,
          h_res_g _ j hj ej kb ((congrArg (fun w => C.comp w kb) ej).trans (C.comp_assoc _ _ _)),
          ← q.torsor.slice.res_comp, torsor_smul_ndrec, ndrec_ndrec, ndrec_ndrec]
        have hp3_eq : Eq.ndrec ((F.obj y).torsor.slice.res kb
            ((F.obj y).torsor.slice.res (C.mor (C.pbCover v W) a') p))
            ((C.comp_assoc v (C.mor (C.pbCover v W) a') kb).trans
              ((congrArg (C.comp v) eb.symm).trans
                ((C.comp_assoc v (C.comp r (C.mor W'' a)) mb).symm.trans
                  (congrArg (fun w => C.comp w mb) (C.comp_assoc v r (C.mor W'' a)).symm)))) = p3 := by
          dsimp only [p3]
          rw [← (F.obj y).torsor.slice.res_comp, ← (F.obj y).torsor.slice.res_comp,
            ← (F.obj y).torsor.slice.res_comp]
          have hfp : ∀ {f₁ f₂ : C.Hom (C.dom W3 b) U} (ef : f₁ = f₂)
              (ef₁ : C.comp v f₁ = v3) (ef₂ : C.comp v f₂ = v3),
              Eq.ndrec ((F.obj y).torsor.slice.res f₁ p) ef₁ =
                Eq.ndrec ((F.obj y).torsor.slice.res f₂ p) ef₂ := by
            intro _ _ ef _ _; cases ef; rfl
          exact (ndrec_ndrec _ _ _).trans
            ((hfp (eb.symm.trans (C.comp_assoc r (C.mor W'' a) mb)) _ _).trans
              ((ndrec_ndrec _ _ _).symm.trans (by rw [ndrec_ndrec])))
        have hcast_g : ∀ {w₁ w₂ : C.Hom (C.dom W3 b) T} (ew : w₁ = w₂)
            (q₁ : (F.obj y).torsor.slice.val w₁) (e₁' : w₁ = C.comp (C.mor W j) (C.comp hj kb))
            (e₂' : w₂ = C.comp (C.mor W j) (C.comp hj kb)),
            (g_loc w₁ q₁ j (C.comp hj kb) e₁').1 =
              (g_loc w₂ (Eq.ndrec q₁ ew) j (C.comp hj kb) e₂').1 := by
          intro _ _ ew _ _ _; cases ew; rfl
        have hg_eq' : (g_loc (C.comp (C.comp v (C.mor (C.pbCover v W) a')) kb)
            ((F.obj y).torsor.slice.res kb ((F.obj y).torsor.slice.res (C.mor (C.pbCover v W) a') p))
            j (C.comp hj kb) ((congrArg (fun w => C.comp w kb) ej).trans (C.comp_assoc _ _ _))).1 =
          (g_loc v3 p3 j (C.comp hj kb) e_j3).1 := by
          rw [← hp3_eq]
          exact hcast_g _ _ _ _
        rw [hg_eq']
      rw [hL, hR]
      exact hloc_agree v3 p3 i j (C.comp hi mb) (C.comp hj kb) e_i3 e_j3
    equivariant := fun v g p => by
      dsimp only [psiMorphism] at p ⊢
      apply q.torsor.slice.sep v (C.pbCover v W)
      intro a
      let W' := C.pbCover v W
      let i := C.pbIdx v W a
      let hi := C.pbMor v W a
      let ei := C.pbComm v W a
      rw [(χ_val v ((F.obj y).torsor.smul g p)).2 a, q.torsor.res_smul, (χ_val v p).2 a,
        torsor_smul_ndrec, ← q.torsor.mul_smul]
      have hg_mul : (g_loc (C.comp v (C.mor W' a))
          ((F.obj y).torsor.slice.res (C.mor W' a) ((F.obj y).torsor.smul g p)) i hi ei).1 =
        G.mul (G.sheaf.res (C.mor W' a) g)
          (g_loc (C.comp v (C.mor W' a)) ((F.obj y).torsor.slice.res (C.mor W' a) p) i hi ei).1 := by
        apply (F.obj (y_loc i)).torsor.free _ _ ((R.eta (ys i)).toFun hi G.one)
        have hres := (F.obj y).torsor.res_smul (C.mor W' a) g p
        have hpc := (F.pullCompat (C.mor W i) y).equivariant hi (G.sheaf.res (C.mor W' a) g)
          (Eq.ndrec ((F.obj y).torsor.slice.res (C.mor W' a) p) ei)
        dsimp only [pullQuotientObj, pullGTorsor] at hpc
        rw [(g_loc _ _ _ _ _).2, (F.obj (y_loc i)).torsor.mul_smul, (g_loc _ _ _ _ _).2,
          hres, ← torsor_smul_ndrec, hpc, (F.map (α i)).equivariant]
      rw [hg_mul]
    compat_map := fun v p => by
      change q.map.toFun v (χ_val v p).1 = gammaY R y v p
      let W' := C.pbCover v W
      apply R.Y.sep W'
      intro a
      let i := C.pbIdx v W a
      let hi := C.pbMor v W a
      let ei := C.pbComm v W a
      have hL : R.Y.res (C.mor W' a) (q.map.toFun v (χ_val v p).1) =
          smulY R (g_loc (C.comp v (C.mor W' a)) ((F.obj y).torsor.slice.res (C.mor W' a) p) i hi ei).1
            (R.Y.res hi (ys i)) := by
        have hn1 := q.map.natural v (C.mor W' a) (χ_val v p).1
        change q.map.toFun (C.comp v (C.mor W' a)) (q.torsor.slice.res (C.mor W' a) (χ_val v p).1) =
          R.Y.res (C.mor W' a) (q.map.toFun v (χ_val v p).1) at hn1
        rw [← hn1, (χ_val v p).2 a, equivMap_ndrec, q.map.equivariant]
        exact congrArg (smulY R _) (q.map.natural (C.mor W i) hi (qs i))
      have hR : R.Y.res (C.mor W' a) (gammaY R y v p) =
          gammaY R y (C.comp v (C.mor W' a)) ((F.obj y).torsor.slice.res (C.mor W' a) p) :=
        (gammaY_natural R y v (C.mor W' a) p).symm
      rw [hL, hR]
      let p_a := (F.obj y).torsor.slice.res (C.mor W' a) p
      let g_a := (g_loc (C.comp v (C.mor W' a)) p_a i hi ei).1
      let ψ := Y_stack.isoComp (Y_stack.isoInv (gammaPhi R y (C.comp v (C.mor W' a)) p_a))
        (Y_stack.isoComp (ei.symm ▸ Y_stack.isoId (Y_stack.pull (C.comp (C.mor W i) hi) y))
          (Y_stack.isoComp (Y_stack.isoInv (Y_stack.pullComp (C.mor W i) hi y))
            (Y_stack.isoComp (Y_stack.pullMap hi (Y_stack.isoInv (α i)))
              (Y_stack.isoComp (Y_stack.isoInv (R.pr2_res hi (ys i)))
                (psiY R g_a (R.Y.res hi (ys i)))))))
      apply R.lift_unique_obj ψ
      · rw [pr1_smulY, R.pr1.natural, gammaY_pr1]
        have hga_eq := congrArg ((F.obj (y_loc i)).map.toFun hi) (g_loc (C.comp v (C.mor W' a)) p_a i hi ei).2
        have hpc_m := (F.pullCompat (C.mor W i) y).compat_map hi (Eq.ndrec p_a ei)
        rw [(F.obj (y_loc i)).map.equivariant, (F.map (α i)).compat_map,
          hpc_m] at hga_eq
        change X.act.smul g_a ((F.obj (y_loc i)).map.toFun hi ((R.eta (ys i)).toFun hi G.one)) =
          (F.obj y).map.toFun (C.comp (C.mor W i) hi) (Eq.ndrec p_a ei) at hga_eq
        rw [equivMap_ndrec] at hga_eq
        have hc := (R.eta (ys i)).compat_map hi G.one
        change (F.obj (y_loc i)).map.toFun hi ((R.eta (ys i)).toFun hi G.one) =
          X.act.smul G.one (X.sheaf.res hi (R.pr1.app (ys i))) at hc
        rw [hc, X.act.one_smul] at hga_eq
        exact hga_eq
      · intro B w h
        dsimp only [ψ]
        repeat rw [F.map_comp]
        change (F.map (Y_stack.isoInv (gammaPhi R y (C.comp v (C.mor W' a)) p_a))).toFun w
          ((F.map (ei.symm ▸ Y_stack.isoId _)).toFun w
            ((F.map (Y_stack.isoInv (Y_stack.pullComp (C.mor W i) hi y))).toFun w
              ((F.map (Y_stack.pullMap hi (Y_stack.isoInv (α i)))).toFun w
                ((F.map (Y_stack.isoInv (R.pr2_res hi (ys i)))).toFun w
                  ((F.map (psiY R g_a (R.Y.res hi (ys i)))).toFun w
                    ((R.eta (smulY R g_a (R.Y.res hi (ys i)))).toFun w h)))))) = _
        rw [psiY_compat, ← R.eta_res hi (ys i) w, map_inv_apply, pullCompat_nat_apply]
        have hstep : (F.map (Y_stack.isoInv (α i))).toFun (C.comp hi w)
            ((R.eta (ys i)).toFun (C.comp hi w) (G.mul h (G.sheaf.res w g_a))) =
          (F.pullCompat (C.mor W i) y).toFun (C.comp hi w)
            (Eq.ndrec ((F.obj y).torsor.smul h ((F.obj y).torsor.slice.res w (Eq.ndrec p_a ei)))
              (C.comp_assoc (C.mor W i) hi w)) := by
          rw [eta_trivial_eq (R.eta (ys i)), (F.obj (y_loc i)).torsor.mul_smul,
            (F.map (Y_stack.isoInv (α i))).equivariant]
          have h1 := congrArg ((F.obj (y_loc i)).torsor.slice.res w)
            (g_loc (C.comp v (C.mor W' a)) p_a i hi ei).2
          have hpc := (F.pullCompat (C.mor W i) y).natural hi w (Eq.ndrec p_a ei)
          rw [(F.obj (y_loc i)).torsor.res_smul, ← (R.eta (ys i)).natural hi w G.one,
            ← (F.map (α i)).natural hi w, ← hpc] at h1
          change (F.obj (y_loc i)).torsor.smul (G.sheaf.res w g_a)
              ((R.eta (ys i)).toFun (C.comp hi w) (G.sheaf.res w G.one)) =
            (F.map (α i)).toFun (C.comp hi w)
              ((F.pullCompat (C.mor W i) y).toFun (C.comp hi w)
                (Eq.ndrec ((F.obj y).torsor.slice.res w (Eq.ndrec p_a ei))
                  (C.comp_assoc (C.mor W i) hi w))) at h1
          rw [G.res_one] at h1
          have hpc2 := (F.pullCompat (C.mor W i) y).equivariant (C.comp hi w) h
            (Eq.ndrec ((F.obj y).torsor.slice.res w (Eq.ndrec p_a ei)) (C.comp_assoc (C.mor W i) hi w))
          rw [h1, map_inv_apply, ← hpc2]
          dsimp only [pullQuotientObj, pullGTorsor]
          rw [torsor_smul_ndrec]
        rw [hstep, map_pullComp_inv, map_eqPull,
          slice_res_ndrec, torsor_smul_ndrec, ndrec_ndrec,
          ← gammaPhi_compat R y (C.comp v (C.mor W' a)) p_a w h, map_inv_apply]
  }

/-! ## 6. Concrete Finite-Group Witness (`G = Z/2Z`) -/

/-- The trivial 1-point stack `Spec k` over `ptSite`. -/
private def z2PointStack : Stack ptSite where
  Obj _ := Unit
  Iso _ _ := Unit
  isoId _ := ()
  isoComp _ _ := ()
  isoInv _ := ()
  isoId_comp _ := rfl
  isoComp_id _ := rfl
  isoComp_assoc _ _ _ := rfl
  isoInv_comp _ := rfl
  isoComp_inv _ := rfl
  pull _ _ := ()
  pullMap := fun {_ _} _ {_ _} _ => ()
  pullMap_id := fun {_ _} _ _ => rfl
  pullMap_comp := fun {_ _} _ {_ _ _} _ _ => rfl
  pullComp := fun {_ _ _} _ _ _ => ()
  iso_sep := fun {_} _ {_ _} _ _ _ => rfl
  iso_glue := fun {_} _ {_ _} _ _ => ⟨(), fun _ => rfl⟩
  obj_descent _ _ _ _ := ⟨(), fun _ => (), fun _ _ => rfl⟩

/-- The canonical morphism `Spec k → [Bool / Z/2Z]` picking the trivial `Z/2Z`-torsor. -/
private def z2StackMorphism : StackMorphism z2PointStack z2BaseSheaf where
  obj _ := quotientMap z2BaseSheaf false
  map _ := QuotientIso.id (quotientMap z2BaseSheaf false)
  map_id _ := rfl
  map_comp _ _ := rfl
  pullCompat _ _ := {
    toFun := fun _ b => b
    natural := fun _ _ _ => rfl
    equivariant := fun _ _ _ => rfl
    compat_map := fun _ _ => rfl
  }
  pullCompat_nat := fun {_ _} _ {_ _} _ => rfl
  pullCompat_comp := fun {_ _ _} _ _ _ {_} _ _ => rfl

/-- The 2-fiber product `Bool ×_{[Bool / Z/2Z]} Spec k ≃ Bool`. -/
private def z2RepFiberProd : RepFiberProd z2StackMorphism where
  Y := z2GroupSheaf.sheaf
  pr1 := { app := fun b => b, natural := fun _ _ => rfl }
  pr2 _ := ()
  pr2_res _ _ := ()
  eta b := {
    toFun := fun _ g => xor g b
    natural := fun _ _ _ => rfl
    equivariant := fun _ g₁ g₂ => by cases g₁ <;> cases g₂ <;> cases b <;> rfl
    compat_map := fun _ g => by cases g <;> cases b <;> rfl
  }
  eta_res := fun {_ _} _ _ {_} _ _ => rfl
  lift pt := {
    y0 := pt.x
    phi := ()
    pr1_eq := rfl
    compat := fun v g => by
      have hm := pt.iso.compat_map v g
      change xor (pt.iso.toFun v g) false = xor g pt.x at hm
      change xor g pt.x = pt.iso.toFun v g
      cases h1 : pt.iso.toFun v g <;> rw [h1] at hm <;> cases g <;> cases hx : pt.x <;> rw [hx] at hm <;> first | rfl | exact absurd hm (by decide)
  }
  lift_unique_obj _ h _ := h
  lift_unique_iso _ _ := rfl

end OMA.P_mo_232426

theorem OMA.solution : type_of% @OMA.S_mo_232426.main := by
  refine ⟨?_, ?_⟩
  · intro C G X Y_stack F R
    exact ⟨OMA.P_mo_232426.actY R, OMA.P_mo_232426.psiY R, OMA.P_mo_232426.psiMorphism R,
      OMA.P_mo_232426.pr1_smulY R, OMA.P_mo_232426.psiY_one R, OMA.P_mo_232426.psiY_mul R,
      OMA.P_mo_232426.presentation_bijective R,
      fun y => ⟨rfl, fun v p => OMA.P_mo_232426.gammaY_pr1 R y v p⟩,
      fun y₀ => ⟨OMA.P_mo_232426.pr2_compat_iso R y₀⟩,
      OMA.P_mo_232426.psiMorphism_faithful R, OMA.P_mo_232426.psiMorphism_full R,
      OMA.P_mo_232426.psiMorphism_ess_surj R⟩
  · exact ⟨OMA.P_mo_232426.z2PointStack, OMA.P_mo_232426.z2StackMorphism,
      OMA.P_mo_232426.z2RepFiberProd, false, rfl, true, rfl, ⟨()⟩⟩
