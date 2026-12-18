import OMAStatements.S_mo_470124
import Mathlib.Init

/-!
# Proof of MathOverflow 470124: Animating cocartesian fibrations

Complete first-principles proof of `OMA.S_mo_470124.main`.
-/

namespace OMA.P_mo_470124

open OMA.S_mo_470124

/-! ## Helper Lemmas for Categories, Functors, and Casts -/

private theorem functor_ext {C D : Cat} {F G : Functor C D}
    (hobj : ∀ X, F.obj X = G.obj X)
    (hmap : ∀ {X Y} (f : C.Hom X Y), homCast (hobj X) (hobj Y) (F.map f) = G.map f) :
    F = G := by
  cases F with
  | mk Fo Fm Fmi Fmc =>
    cases G with
    | mk Go Gm Gmi Gmc =>
      have ho : Fo = Go := funext hobj
      subst ho
      have hm : @Fm = @Gm := by
        funext X Y f
        exact hmap f
      subst hm
      rfl

private theorem natTrans_ext {C D : Cat} {F G : Functor C D} {α β : NatTrans F G}
    (h : ∀ X, α.app X = β.app X) : α = β := by
  cases α; cases β
  congr 1; funext X; exact h X

private theorem simpMap_ext {X Y : SimpSet} {f g : SimpMap X Y}
    (h : ∀ n x, f.app n x = g.app n x) : f = g := by
  cases f; cases g
  congr 1; funext n x; exact h n x

private theorem nerveSimplex_ext {C : Cat} {n : Nat} {σ τ : NerveSimplex C n}
    (hobj : ∀ i, σ.obj i = τ.obj i)
    (hmor : ∀ (i j : Fin (n + 1)) (hij : i ≤ j),
      homCast (hobj i) (hobj j) (σ.mor i j hij) = τ.mor i j hij) :
    σ = τ := by
  cases σ with
  | mk so sm smi smc =>
    cases τ with
    | mk to tm tmi tmc =>
      have ho : so = to := funext hobj
      subst ho
      have hm : @sm = @tm := by
        funext i j hij
        exact hmor i j hij
      subst hm
      rfl

private theorem homCast_comp_right {C : Cat} {X Y Z₁ Z₂ : C.Obj} (hZ : Z₁ = Z₂)
    (g : C.Hom Y Z₁) (f : C.Hom X Y) :
    C.comp (homCast rfl hZ g) f = homCast rfl hZ (C.comp g f) := by
  subst hZ; rfl

private theorem homCast_comp_mid {C : Cat} {X Y₁ Y₂ Z : C.Obj} (hY : Y₁ = Y₂)
    (g : C.Hom Y₁ Z) (f : C.Hom X Y₁) :
    C.comp (homCast hY rfl g) (homCast rfl hY f) = C.comp g f := by
  subst hY; rfl

private theorem homCast_trans {C : Cat} {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C.Obj}
    (hX1 : X₁ = X₂) (hX2 : X₂ = X₃) (hY1 : Y₁ = Y₂) (hY2 : Y₂ = Y₃)
    (f : C.Hom X₁ Y₁) :
    homCast hX2 hY2 (homCast hX1 hY1 f) = homCast (hX1.trans hX2) (hY1.trans hY2) f := by
  subst hX1; subst hX2; subst hY1; subst hY2; rfl

private theorem functor_map_homCast {C D : Cat} (F : Functor C D) {X₁ X₂ Y₁ Y₂ : C.Obj}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂) (f : C.Hom X₁ Y₁) :
    F.map (homCast hX hY f) = homCast (congrArg F.obj hX) (congrArg F.obj hY) (F.map f) := by
  subst hX; subst hY; rfl

private noncomputable def cocartFactor {E C : Cat} {p : Functor E C} {x y z : E.Obj}
    {u : E.Hom x y} (hu : IsCocartesian p u) (v : E.Hom x z)
    (h : C.Hom (p.obj y) (p.obj z)) (hcomm : C.comp h (p.map u) = p.map v) :
    E.Hom y z :=
  Classical.choose (hu z v h hcomm)

private theorem cocartFactor_proj {E C : Cat} {p : Functor E C} {x y z : E.Obj}
    {u : E.Hom x y} (hu : IsCocartesian p u) (v : E.Hom x z)
    (h : C.Hom (p.obj y) (p.obj z)) (hcomm : C.comp h (p.map u) = p.map v) :
    p.map (cocartFactor hu v h hcomm) = h :=
  (Classical.choose_spec (hu z v h hcomm)).1

private theorem cocartFactor_comp {E C : Cat} {p : Functor E C} {x y z : E.Obj}
    {u : E.Hom x y} (hu : IsCocartesian p u) (v : E.Hom x z)
    (h : C.Hom (p.obj y) (p.obj z)) (hcomm : C.comp h (p.map u) = p.map v) :
    E.comp (cocartFactor hu v h hcomm) u = v :=
  (Classical.choose_spec (hu z v h hcomm)).2.1

private theorem cocartFactor_unique {E C : Cat} {p : Functor E C} {x y z : E.Obj}
    {u : E.Hom x y} (hu : IsCocartesian p u) (v : E.Hom x z)
    (h : C.Hom (p.obj y) (p.obj z)) (hcomm : C.comp h (p.map u) = p.map v)
    (w' : E.Hom y z) (hp : p.map w' = h) (hc : E.comp w' u = v) :
    w' = cocartFactor hu v h hcomm :=
  (Classical.choose_spec (hu z v h hcomm)).2.2 w' hp hc

/-! ## Part 1: Grothendieck Unstraightening is a Cocartesian Fibration -/

private theorem part1_groth_cocart (C : Cat) (Φ : CatDiagram C) :
    CocartFib (grothProj Φ) := by
  intro x d f
  refine ⟨⟨d, (Φ.push f).obj x.fiber⟩, rfl,
    ⟨f, (Φ.fib d).id ((Φ.push f).obj x.fiber)⟩, rfl, ?_⟩
  intro z v h hcomm
  cases v with
  | mk bv fv =>
    dsimp only [grothProj] at hcomm
    have hobj : (Φ.push h).obj ((Φ.push f).obj x.fiber) = (Φ.push bv).obj x.fiber :=
      (congrArg (fun K => K.obj x.fiber) (Φ.push_comp h f)).symm.trans
        (congrArg (fun k => (Φ.push k).obj x.fiber) hcomm)
    let w : GrothHom ⟨d, (Φ.push f).obj x.fiber⟩ z :=
      ⟨h, homCast hobj.symm rfl fv⟩
    refine ⟨w, rfl, ?_, ?_⟩
    · have hmk : ∀ (k₁ k₂ : C.Hom x.base z.base) (hk : k₁ = k₂)
          (δ₁ : (Φ.fib z.base).Hom ((Φ.push k₁).obj x.fiber) z.fiber)
          (δ₂ : (Φ.fib z.base).Hom ((Φ.push k₂).obj x.fiber) z.fiber),
          δ₁ = homCast (congrArg (fun k => (Φ.push k).obj x.fiber) hk.symm) rfl δ₂ →
          (⟨k₁, δ₁⟩ : GrothHom x z) = ⟨k₂, δ₂⟩ := by
        intro k₁ k₂ hk δ₁ δ₂ hδ; subst hk; subst hδ; rfl
      dsimp only [grothProj] at h hcomm ⊢
      refine hmk (C.comp h f) bv hcomm _ fv ?_
      have hstep : ∀ (K₁ K₂ : Functor (Φ.fib x.base) (Φ.fib z.base))
          (hK : K₁ = Functor.comp (Φ.push h) (Φ.push f))
          (hKb : K₁ = K₂)
          (fv' : (Φ.fib z.base).Hom (K₂.obj x.fiber) z.fiber),
          (Φ.fib z.base).comp
            (homCast ((congrArg (fun M => M.obj x.fiber) hK).symm.trans
              (congrArg (fun M => M.obj x.fiber) hKb)).symm rfl fv')
            (homCast (congrArg (fun M => M.obj x.fiber) hK).symm rfl
              ((Φ.push h).map ((Φ.fib d).id ((Φ.push f).obj x.fiber)) :
                (Φ.fib z.base).Hom ((Functor.comp (Φ.push h) (Φ.push f)).obj x.fiber)
                  ((Functor.comp (Φ.push h) (Φ.push f)).obj x.fiber))) =
          homCast (congrArg (fun M => M.obj x.fiber) hKb).symm rfl fv' := by
        intro K₁ K₂ hK hKb fv'
        subst hK; subst hKb
        change (Φ.fib z.base).comp fv' ((Φ.push h).map ((Φ.fib d).id ((Φ.push f).obj x.fiber))) = fv'
        erw [(Φ.push h).map_id, (Φ.fib z.base).comp_id]
      exact hstep (Φ.push (C.comp h f)) (Φ.push bv) (Φ.push_comp h f) (congrArg Φ.push hcomm) fv
    · intro w' hpw' hcw'
      cases w' with
      | mk bw' fw' =>
        dsimp only [grothProj] at h hcomm hpw' ⊢
        cases hpw'
        have hfib_eq :
            ∀ (k₁ k₂ : C.Hom x.base z.base) (hk : k₁ = k₂)
              (δ₁ : (Φ.fib z.base).Hom ((Φ.push k₁).obj x.fiber) z.fiber)
              (δ₂ : (Φ.fib z.base).Hom ((Φ.push k₂).obj x.fiber) z.fiber),
              (⟨k₁, δ₁⟩ : GrothHom x z) = ⟨k₂, δ₂⟩ →
              homCast (congrArg (fun k => (Φ.push k).obj x.fiber) hk) rfl δ₁ = δ₂ := by
          intro k₁ k₂ hk δ₁ δ₂ heq; subst hk; cases heq; rfl
        have h1 := hfib_eq (C.comp h f) bv hcomm _ fv hcw'
        have hstep2 : ∀ (K₁ K₂ : Functor (Φ.fib x.base) (Φ.fib z.base))
            (hK : K₁ = Functor.comp (Φ.push h) (Φ.push f))
            (hKb : K₁ = K₂)
            (fv' : (Φ.fib z.base).Hom (K₂.obj x.fiber) z.fiber),
            homCast (congrArg (fun M => M.obj x.fiber) hKb) rfl
              ((Φ.fib z.base).comp fw'
                (homCast (congrArg (fun M => M.obj x.fiber) hK).symm rfl
                  ((Φ.push h).map ((Φ.fib d).id ((Φ.push f).obj x.fiber)) :
                    (Φ.fib z.base).Hom ((Functor.comp (Φ.push h) (Φ.push f)).obj x.fiber)
                      ((Functor.comp (Φ.push h) (Φ.push f)).obj x.fiber)))) = fv' →
            fw' = homCast ((congrArg (fun M => M.obj x.fiber) hK).symm.trans
              (congrArg (fun M => M.obj x.fiber) hKb)).symm rfl fv' := by
          intro K₁ K₂ hK hKb fv' heq
          subst hK; subst hKb
          change (Φ.fib z.base).comp fw' ((Φ.push h).map ((Φ.fib d).id ((Φ.push f).obj x.fiber))) = fv' at heq
          erw [(Φ.push h).map_id, (Φ.fib z.base).comp_id] at heq
          exact heq
        have hfw := hstep2 (Φ.push (C.comp h f)) (Φ.push bv) (Φ.push_comp h f) (congrArg Φ.push hcomm) fv h1
        subst hfw; rfl

/-! ## Part 2: Functor-Category / Simplicial-Level Cocartesian Fibration -/

private theorem liftMor_proj_raw {E C : Cat} {p : Functor E C} (cf : ClovenCocartFib p)
    (x : E.Obj) {d : C.Obj} (f : C.Hom (p.obj x) d) :
    p.map (cf.liftMor x f) = homCast rfl (cf.liftObj_proj x f).symm f := by
  have h := cf.liftMor_proj x f
  have haux : ∀ (d₁ d₂ : C.Obj) (hd : d₁ = d₂) (a : C.Hom (p.obj x) d₁) (b : C.Hom (p.obj x) d₂),
      homCast rfl hd a = b → a = homCast rfl hd.symm b := by
    intro d₁ d₂ hd a b hab; subst hd; exact hab
  exact haux _ _ (cf.liftObj_proj x f) _ f h

private noncomputable def postcompLiftFunctor (I : Cat) {E C : Cat} {p : Functor E C}
    (cf : ClovenCocartFib p) (F : Functor I E) (G : Functor I C)
    (α : NatTrans (Functor.comp p F) G) : Functor I E where
  obj := fun i => cf.liftObj (F.obj i) (α.app i)
  map := fun {i j} k =>
    let li := cf.liftMor (F.obj i) (α.app i)
    let lj := cf.liftMor (F.obj j) (α.app j)
    let hbase : C.Hom (p.obj (cf.liftObj (F.obj i) (α.app i)))
                      (p.obj (cf.liftObj (F.obj j) (α.app j))) :=
      homCast (cf.liftObj_proj (F.obj i) (α.app i)).symm
              (cf.liftObj_proj (F.obj j) (α.app j)).symm (G.map k)
    have hcomm : C.comp hbase (p.map li) = p.map (E.comp lj (F.map k)) := by
      rw [p.map_comp, liftMor_proj_raw cf (F.obj i) (α.app i),
          liftMor_proj_raw cf (F.obj j) (α.app j)]
      dsimp only [hbase, Functor.comp]
      erw [homCast_comp_mid (cf.liftObj_proj (F.obj i) (α.app i)).symm,
           homCast_comp_right (cf.liftObj_proj (F.obj j) (α.app j)).symm,
           homCast_comp_right (cf.liftObj_proj (F.obj j) (α.app j)).symm]
      exact congrArg (homCast rfl (cf.liftObj_proj (F.obj j) (α.app j)).symm) (α.naturality k)
    cocartFactor (cf.liftMor_cocart (F.obj i) (α.app i)) (E.comp lj (F.map k)) hbase hcomm
  map_id := fun i => by
    symm
    apply cocartFactor_unique
    · rw [p.map_id, G.map_id]
      have haux : ∀ (a b : C.Obj) (hab : a = b), homCast hab.symm hab.symm (C.id b) = C.id a := by
        intro a b hab; subst hab; rfl
      exact (haux _ _ (cf.liftObj_proj (F.obj i) (α.app i))).symm
    · rw [E.id_comp, F.map_id, E.comp_id]
  map_comp := fun {i j l} k₂ k₁ => by
    symm
    apply cocartFactor_unique
    · rw [p.map_comp, cocartFactor_proj, cocartFactor_proj, G.map_comp]
      have haux : ∀ (a₁ a₂ b₁ b₂ c₁ c₂ : C.Obj)
          (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂)
          (g : C.Hom b₂ c₂) (f : C.Hom a₂ b₂),
          C.comp (homCast hb.symm hc.symm g) (homCast ha.symm hb.symm f) =
            homCast ha.symm hc.symm (C.comp g f) := by
        intro a₁ a₂ b₁ b₂ c₁ c₂ ha hb hc g f; subst ha; subst hb; subst hc; rfl
      exact haux _ _ _ _ _ _
        (cf.liftObj_proj (F.obj i) (α.app i))
        (cf.liftObj_proj (F.obj j) (α.app j))
        (cf.liftObj_proj (F.obj l) (α.app l))
        (G.map k₂) (G.map k₁)
    · rw [E.assoc, cocartFactor_comp, ← E.assoc, cocartFactor_comp, E.assoc, F.map_comp]

private theorem postcompLiftFunctor_proj (I : Cat) {E C : Cat} {p : Functor E C}
    (cf : ClovenCocartFib p) (F : Functor I E) (G : Functor I C)
    (α : NatTrans (Functor.comp p F) G) :
    Functor.comp p (postcompLiftFunctor I cf F G α) = G := by
  refine functor_ext (fun i => cf.liftObj_proj (F.obj i) (α.app i)) (fun {i j} k => ?_)
  dsimp only [Functor.comp, postcompLiftFunctor]
  rw [cocartFactor_proj]
  have haux : ∀ (a₁ a₂ b₁ b₂ : C.Obj) (ha : a₁ = a₂) (hb : b₁ = b₂) (f : C.Hom a₂ b₂),
      homCast ha hb (homCast ha.symm hb.symm f) = f := by
    intro a₁ a₂ b₁ b₂ ha hb f; subst ha; subst hb; rfl
  exact haux _ _ _ _ (cf.liftObj_proj (F.obj i) (α.app i))
    (cf.liftObj_proj (F.obj j) (α.app j)) (G.map k)

private noncomputable def postcompLiftMor (I : Cat) {E C : Cat} {p : Functor E C}
    (cf : ClovenCocartFib p) (F : Functor I E) (G : Functor I C)
    (α : NatTrans (Functor.comp p F) G) :
    NatTrans F (postcompLiftFunctor I cf F G α) where
  app := fun i => cf.liftMor (F.obj i) (α.app i)
  naturality := fun {_ _} _ => cocartFactor_comp _ _ _ _

private theorem componentwise_isCocartesian (I : Cat) {E C : Cat} (p : Functor E C)
    {F G : Functor I E} (α : NatTrans F G)
    (hcomp : ∀ i : I.Obj, IsCocartesian p (α.app i)) :
    IsCocartesian (postcompFun I p) α := by
  intro (H : Functor I E) (β : NatTrans F H) (γ : NatTrans (Functor.comp p G) (Functor.comp p H)) hcomm
  have hcomm_i : ∀ i : I.Obj,
      C.comp (γ.app i) (p.map (α.app i)) = p.map (β.app i) := fun i =>
    congrArg (fun t => t.app i) hcomm
  let w : NatTrans G H :=
    { app := fun i => cocartFactor (hcomp i) (β.app i) (γ.app i) (hcomm_i i)
      naturality := fun {i j} k => by
        have h1 : E.comp (E.comp (H.map k) (cocartFactor (hcomp i) (β.app i) (γ.app i) (hcomm_i i)))
            (α.app i) = E.comp (β.app j) (F.map k) := by
          erw [E.assoc, cocartFactor_comp, β.naturality k]
        have h2 : E.comp (E.comp (cocartFactor (hcomp j) (β.app j) (γ.app j) (hcomm_i j)) (G.map k))
            (α.app i) = E.comp (β.app j) (F.map k) := by
          erw [E.assoc, α.naturality k, ← E.assoc, cocartFactor_comp]
        have hp1 : p.map (E.comp (H.map k) (cocartFactor (hcomp i) (β.app i) (γ.app i) (hcomm_i i))) =
            C.comp (γ.app j) (p.map (G.map k)) := by
          erw [p.map_comp, cocartFactor_proj]
          exact γ.naturality k
        have hp2 : p.map (E.comp (cocartFactor (hcomp j) (β.app j) (γ.app j) (hcomm_i j)) (G.map k)) =
            C.comp (γ.app j) (p.map (G.map k)) := by
          erw [p.map_comp, cocartFactor_proj]; rfl
        have hu1 := cocartFactor_unique (hcomp i) (E.comp (β.app j) (F.map k))
          (C.comp (γ.app j) (p.map (G.map k)))
          (by erw [← hp1, ← p.map_comp, h1])
          _ hp1 h1
        have hu2 := cocartFactor_unique (hcomp i) (E.comp (β.app j) (F.map k))
          (C.comp (γ.app j) (p.map (G.map k)))
          (by erw [← hp1, ← p.map_comp, h1])
          _ hp2 h2
        exact hu1.trans hu2.symm }
  refine ⟨w, natTrans_ext (fun i => cocartFactor_proj _ _ _ _),
    natTrans_ext (fun i => cocartFactor_comp _ _ _ _), ?_⟩
  intro w' hpw' hcw'
  refine natTrans_ext (fun i => ?_)
  exact cocartFactor_unique (hcomp i) (β.app i) (γ.app i) (hcomm_i i) (w'.app i)
    (congrArg (fun t => t.app i) hpw') (congrArg (fun t => t.app i) hcw')

private noncomputable def postcompCloven (I : Cat) {E C : Cat} {p : Functor E C}
    (cf : ClovenCocartFib p) : ClovenCocartFib (postcompFun I p) where
  liftObj := fun F {G} α => postcompLiftFunctor I cf F G α
  liftObj_proj := fun F {G} α => postcompLiftFunctor_proj I cf F G α
  liftMor := fun F {G} α => postcompLiftMor I cf F G α
  liftMor_proj := fun F {G} α => by
    have haux : ∀ (G₁ G₂ : Functor I C) (hG : G₁ = G₂)
        (η₁ : NatTrans (Functor.comp p F) G₁) (η₂ : NatTrans (Functor.comp p F) G₂),
        (∀ i, homCast rfl (congrArg (fun K => K.obj i) hG) (η₁.app i) = η₂.app i) →
        @homCast (funCat I C) _ _ G₁ G₂ rfl hG η₁ = η₂ := by
      intro G₁ G₂ hG η₁ η₂ hall
      subst hG
      exact natTrans_ext hall
    refine haux _ G (postcompLiftFunctor_proj I cf F G α) _ α (fun i => ?_)
    exact cf.liftMor_proj (F.obj i) (α.app i)
  liftMor_cocart := fun F {G} α =>
    componentwise_isCocartesian I p (postcompLiftMor I cf F G α)
      (fun i => cf.liftMor_cocart (F.obj i) (α.app i))

private theorem cocart_of_iso {E C : Cat} (p : Functor E C) {x y₁ y₂ : E.Obj}
    (u₁ : E.Hom x y₁) (u₂ : E.Hom x y₂)
    (e : E.Hom y₁ y₂) (eInv : E.Hom y₂ y₁)
    (he_l : E.comp eInv e = E.id y₁) (he_r : E.comp e eInv = E.id y₂)
    (hpe : p.obj y₁ = p.obj y₂)
    (hpe_map : homCast hpe rfl (p.map e) = C.id (p.obj y₂))
    (hpeInv_map : homCast hpe.symm rfl (p.map eInv) = C.id (p.obj y₁))
    (hcomm : E.comp e u₁ = u₂) (hu₁ : IsCocartesian p u₁) :
    IsCocartesian p u₂ := by
  intro z v h hvh
  have hvh' : C.comp (homCast hpe.symm rfl h) (p.map u₁) = p.map v := by
    have hpu : p.map u₂ = C.comp (p.map e) (p.map u₁) := by rw [← hcomm, p.map_comp]
    rw [hpu] at hvh
    have haux : ∀ {A B D X : C.Obj} (hAB : A = B) (me : C.Hom A B)
        (mu : C.Hom X A) (mh : C.Hom B D),
        homCast hAB rfl me = C.id B →
        C.comp (homCast hAB.symm rfl mh) mu = C.comp mh (C.comp me mu) := by
      intro A B D X hAB me mu mh hme; subst hAB
      dsimp only [homCast] at hme ⊢; rw [hme, C.id_comp]
    exact (haux hpe (p.map e) (p.map u₁) h hpe_map).trans hvh
  let w₁ := cocartFactor hu₁ v (homCast hpe.symm rfl h) hvh'
  refine ⟨E.comp w₁ eInv, ?_, ?_, ?_⟩
  · rw [p.map_comp, cocartFactor_proj]
    have haux : ∀ {A B D : C.Obj} (hAB : A = B) (meI : C.Hom B A) (mh : C.Hom B D),
        homCast hAB.symm rfl meI = C.id A →
        C.comp (homCast hAB.symm rfl mh) meI = mh := by
      intro A B D hAB meI mh hmeI; subst hAB
      dsimp only [homCast] at hmeI ⊢; rw [hmeI, C.comp_id]
    exact haux hpe (p.map eInv) h hpeInv_map
  · rw [← hcomm, E.assoc, ← E.assoc eInv, he_l, E.id_comp, cocartFactor_comp]
  · intro w' hpw' hcw'
    have hwe : E.comp w' e = w₁ := by
      apply cocartFactor_unique
      · rw [p.map_comp, hpw']
        have haux : ∀ {A B D : C.Obj} (hAB : A = B) (me : C.Hom A B) (mh : C.Hom B D),
            homCast hAB rfl me = C.id B →
            C.comp mh me = homCast hAB.symm rfl mh := by
          intro A B D hAB me mh hme; subst hAB
          dsimp only [homCast] at hme ⊢; rw [hme, C.comp_id]
        exact haux hpe (p.map e) h hpe_map
      · rw [E.assoc, hcomm, hcw']
    calc w' = E.comp w' (E.id y₂) := (E.comp_id w').symm
      _ = E.comp w' (E.comp e eInv) := by rw [he_r]
      _ = E.comp (E.comp w' e) eInv := (E.assoc w' e eInv).symm
      _ = E.comp w₁ eInv := by rw [hwe]

private theorem part2_postcomp_cocart (I E C : Cat) (p : Functor E C) (cf : ClovenCocartFib p) :
    CocartFib (postcompFun I p) ∧
    ∀ (F G : (funCat I E).Obj) (α : (funCat I E).Hom F G),
      IsCocartesian (postcompFun I p) α ↔ ∀ i : I.Obj, IsCocartesian p (α.app i) := by
  let pcf := postcompCloven I cf
  refine ⟨fun F G α => ⟨pcf.liftObj F α, pcf.liftObj_proj F α, pcf.liftMor F α,
    pcf.liftMor_proj F α, pcf.liftMor_cocart F α⟩, ?_⟩
  intro F G α
  refine ⟨?_, componentwise_isCocartesian I p α⟩
  intro hα
  let G' := pcf.liftObj F ((postcompFun I p).map α)
  let β := pcf.liftMor F ((postcompFun I p).map α)
  have hG' : (postcompFun I p).obj G' = (postcompFun I p).obj G :=
    pcf.liftObj_proj F ((postcompFun I p).map α)
  have hβ_proj : (postcompFun I p).map β =
      homCast rfl hG'.symm ((postcompFun I p).map α) :=
    liftMor_proj_raw pcf F ((postcompFun I p).map α)
  have hβ_cocart : IsCocartesian (postcompFun I p) β :=
    pcf.liftMor_cocart F ((postcompFun I p).map α)
  let idFwd : (funCat I C).Hom ((postcompFun I p).obj G') ((postcompFun I p).obj G) :=
    homCast hG'.symm rfl ((funCat I C).id ((postcompFun I p).obj G))
  let idBwd : (funCat I C).Hom ((postcompFun I p).obj G) ((postcompFun I p).obj G') :=
    homCast rfl hG'.symm ((funCat I C).id ((postcompFun I p).obj G))
  have hcomm1 : (funCat I C).comp idFwd ((postcompFun I p).map β) = (postcompFun I p).map α := by
    rw [hβ_proj]
    dsimp only [idFwd]
    rw [homCast_comp_mid hG'.symm, (funCat I C).id_comp]
  have hcomm2 : (funCat I C).comp idBwd ((postcompFun I p).map α) = (postcompFun I p).map β := by
    rw [hβ_proj]
    dsimp only [idBwd]
    rw [homCast_comp_right hG'.symm, (funCat I C).id_comp]
  let e : (funCat I E).Hom G' G := cocartFactor hβ_cocart α idFwd hcomm1
  let eInv : (funCat I E).Hom G G' := cocartFactor hα β idBwd hcomm2
  have he_l : (funCat I E).comp eInv e = (funCat I E).id G' := by
    have h1 := cocartFactor_unique hβ_cocart β ((funCat I C).id ((postcompFun I p).obj G'))
      ((funCat I C).id_comp _) ((funCat I E).comp eInv e)
      (by
        rw [(postcompFun I p).map_comp, cocartFactor_proj, cocartFactor_proj]
        dsimp only [idFwd, idBwd]
        have haux : ∀ (A B : (funCat I C).Obj) (hAB : A = B),
            (funCat I C).comp (homCast rfl hAB.symm ((funCat I C).id B))
              (homCast hAB.symm rfl ((funCat I C).id B)) = (funCat I C).id A := by
          intro A B hAB; subst hAB; exact (funCat I C).id_comp _
        exact haux _ _ hG')
      (by rw [(funCat I E).assoc, cocartFactor_comp, cocartFactor_comp])
    have h2 := cocartFactor_unique hβ_cocart β ((funCat I C).id ((postcompFun I p).obj G'))
      ((funCat I C).id_comp _) ((funCat I E).id G')
      ((postcompFun I p).map_id G')
      ((funCat I E).id_comp β)
    exact h1.trans h2.symm
  have he_r : (funCat I E).comp e eInv = (funCat I E).id G := by
    have h1 := cocartFactor_unique hα α ((funCat I C).id ((postcompFun I p).obj G))
      ((funCat I C).id_comp _) ((funCat I E).comp e eInv)
      (by
        rw [(postcompFun I p).map_comp, cocartFactor_proj, cocartFactor_proj]
        dsimp only [idFwd, idBwd]
        rw [homCast_comp_mid hG'.symm, (funCat I C).id_comp])
      (by rw [(funCat I E).assoc, cocartFactor_comp, cocartFactor_comp])
    have h2 := cocartFactor_unique hα α ((funCat I C).id ((postcompFun I p).obj G))
      ((funCat I C).id_comp _) ((funCat I E).id G)
      ((postcompFun I p).map_id G)
      ((funCat I E).id_comp α)
    exact h1.trans h2.symm
  intro i
  have hpe : p.obj (G'.obj i) = p.obj (G.obj i) := congrArg (fun K => K.obj i) hG'
  have hpe_map : homCast hpe rfl (p.map (e.app i)) = C.id (p.obj (G.obj i)) := by
    have h1 : (postcompFun I p).map e = idFwd := cocartFactor_proj _ _ _ _
    have haux : ∀ (A B : Functor I C) (hAB : A = B) (η : NatTrans A B),
        η = @homCast (funCat I C) B A B B hAB.symm rfl ((funCat I C).id B) →
        homCast (congrArg (fun K => K.obj i) hAB) rfl (η.app i) = C.id (B.obj i) := by
      intro A B hAB η hη; subst hAB; rw [hη]; rfl
    exact haux _ _ hG' ((postcompFun I p).map e) h1
  have hpeInv_map : homCast hpe.symm rfl (p.map (eInv.app i)) = C.id (p.obj (G'.obj i)) := by
    have h1 : (postcompFun I p).map eInv = idBwd := cocartFactor_proj _ _ _ _
    have haux : ∀ (A B : Functor I C) (hAB : A = B) (η : NatTrans B A),
        η = @homCast (funCat I C) B B B A rfl hAB.symm ((funCat I C).id B) →
        homCast (congrArg (fun K => K.obj i) hAB).symm rfl (η.app i) = C.id (A.obj i) := by
      intro A B hAB η hη; subst hAB; rw [hη]; rfl
    exact haux _ _ hG' ((postcompFun I p).map eInv) h1
  exact cocart_of_iso p (β.app i) (α.app i) (e.app i) (eInv.app i)
    (congrArg (fun t => t.app i) he_l) (congrArg (fun t => t.app i) he_r)
    hpe hpe_map hpeInv_map (congrArg (fun t => t.app i) (cocartFactor_comp hβ_cocart α idFwd hcomm1))
    (cf.liftMor_cocart (F.obj i) (p.map (α.app i)))

/-! ## Part 3a: Lurie `∞`-Categorical Cocartesian Fibration on Nerves -/

private theorem simpHom_ext {m n : Nat} {f g : SimpHom m n} (h : ∀ i, f.fn i = g.fn i) : f = g := by
  cases f; cases g; congr 1; exact funext h

private def vertHom (n : Nat) (v : Fin (n + 1)) : SimpHom 0 n where
  fn := fun _ => v
  mono := fun _ _ _ => Nat.le_refl _

private def edgeHom (n : Nat) (a b : Fin (n + 1)) (hab : a ≤ b) : SimpHom 1 n where
  fn := fun | ⟨0, _⟩ => a | ⟨1, _⟩ => b
  mono := fun i j hij => by
    match i, j, hij with
    | ⟨0, _⟩, ⟨0, _⟩, _ => exact Nat.le_refl _
    | ⟨0, _⟩, ⟨1, _⟩, _ => exact hab
    | ⟨1, _⟩, ⟨1, _⟩, _ => exact Nat.le_refl _
    | ⟨1, _⟩, ⟨0, _⟩, h => exact False.elim (by have := Fin.le_def.mp h; dsimp only at this; omega)

private def triHom (n : Nat) (a b c : Fin (n + 1)) (hab : a ≤ b) (hbc : b ≤ c) : SimpHom 2 n where
  fn := fun | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c
  mono := fun i j hij => by
    match i, j, hij with
    | ⟨0, _⟩, ⟨0, _⟩, _ => exact Nat.le_refl _
    | ⟨0, _⟩, ⟨1, _⟩, _ => exact hab
    | ⟨0, _⟩, ⟨2, _⟩, _ => exact Nat.le_trans hab hbc
    | ⟨1, _⟩, ⟨1, _⟩, _ => exact Nat.le_refl _
    | ⟨1, _⟩, ⟨2, _⟩, _ => exact hbc
    | ⟨2, _⟩, ⟨2, _⟩, _ => exact Nat.le_refl _
    | ⟨1, _⟩, ⟨0, _⟩, h => exact False.elim (by have := Fin.le_def.mp h; dsimp only at this; omega)
    | ⟨2, _⟩, ⟨0, _⟩, h => exact False.elim (by have := Fin.le_def.mp h; dsimp only at this; omega)
    | ⟨2, _⟩, ⟨1, _⟩, h => exact False.elim (by have := Fin.le_def.mp h; dsimp only at this; omega)

private def vertInHorn {n : Nat} (k : Fin (n + 1)) (hn : 2 ≤ n) (v : Fin (n + 1)) :
    (horn n k).obj 0 :=
  ⟨vertHom n v,
    if h0 : k.1 ≠ 0 ∧ v.1 ≠ 0 then
      ⟨⟨0, by omega⟩, fun h => h0.1 (congrArg Fin.val h).symm,
        fun _ h => h0.2 (congrArg Fin.val h)⟩
    else if h1 : k.1 ≠ 1 ∧ v.1 ≠ 1 then
      ⟨⟨1, by omega⟩, fun h => h1.1 (congrArg Fin.val h).symm,
        fun _ h => h1.2 (congrArg Fin.val h)⟩
    else
      ⟨⟨2, by omega⟩,
        fun h => by have := congrArg Fin.val h; dsimp at this; omega,
        fun _ h => by have := congrArg Fin.val h; dsimp [vertHom] at this; omega⟩⟩

private def stepEdgeInInnerHorn {n : Nat} (k : Fin (n + 1)) (hk0 : 0 < k.1) (hkn : k.1 < n)
    (m : Nat) (hm : m < n) : (horn n k).obj 1 :=
  ⟨edgeHom n ⟨m, by omega⟩ ⟨m + 1, by omega⟩ (Fin.le_def.mpr (by dsimp; omega)),
    if hm0 : m = 0 then
      ⟨⟨n, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega,
        fun i h => by
          match i with
          | ⟨0, _⟩ => have := congrArg Fin.val h; dsimp [edgeHom] at this; omega
          | ⟨1, _⟩ => have := congrArg Fin.val h; dsimp [edgeHom] at this; omega⟩
    else
      ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega,
        fun i h => by
          match i with
          | ⟨0, _⟩ => have := congrArg Fin.val h; dsimp [edgeHom] at this; omega
          | ⟨1, _⟩ => have := congrArg Fin.val h; dsimp [edgeHom] at this; omega⟩⟩

private theorem nerve_obj_from_vert {C : Cat} {n : Nat} {k : Fin (n + 1)} (hn : 2 ≤ n)
    (f : SimpMap (horn n k) (nerve C)) {m : Nat} (τ : (horn n k).obj m) (r : Fin (m + 1)) :
    (f.app m τ).obj r = (f.app 0 (vertInHorn k hn (τ.1.fn r))).obj ⟨0, by decide⟩ := by
  have h1 := congrArg (fun σ => σ.obj ⟨0, by decide⟩) (f.nat (vertHom m r) τ)
  have hsub : (horn n k).map (vertHom m r) τ = vertInHorn k hn (τ.1.fn r) := by
    apply Subtype.ext
    cases τ; rfl
  rw [hsub] at h1
  exact h1.symm

private theorem nerve_mor_from_edge {C : Cat} {n : Nat} {k : Fin (n + 1)} (hn : 2 ≤ n)
    (f : SimpMap (horn n k) (nerve C)) {m : Nat} (τ : (horn n k).obj m)
    (r s : Fin (m + 1)) (hrs : r ≤ s) (e : (horn n k).obj 1)
    (he : e.1 = edgeHom n (τ.1.fn r) (τ.1.fn s) (τ.1.mono r s hrs)) :
    homCast (nerve_obj_from_vert hn f τ r) (nerve_obj_from_vert hn f τ s) ((f.app m τ).mor r s hrs) =
      homCast ((nerve_obj_from_vert hn f e ⟨0, by decide⟩).trans
                (congrArg (fun v => (f.app 0 (vertInHorn k hn v)).obj ⟨0, by decide⟩)
                  (congrArg (fun φ => φ.fn ⟨0, by decide⟩) he)))
              ((nerve_obj_from_vert hn f e ⟨1, by decide⟩).trans
                (congrArg (fun v => (f.app 0 (vertInHorn k hn v)).obj ⟨0, by decide⟩)
                  (congrArg (fun φ => φ.fn ⟨1, by decide⟩) he)))
              ((f.app 1 e).mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) := by
  have hsub : (horn n k).map (edgeHom m r s hrs) τ = e := by
    apply Subtype.ext
    rw [he]
    exact simpHom_ext fun i => by match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  have hnat := f.nat (edgeHom m r s hrs) τ
  rw [hsub] at hnat
  have haux : ∀ (σ₁ σ₂ : NerveSimplex C 1) (h : σ₁ = σ₂)
      (A B : C.Obj) (hA₁ : σ₁.obj ⟨0, by decide⟩ = A) (hB₁ : σ₁.obj ⟨1, by decide⟩ = B)
      (hA₂ : σ₂.obj ⟨0, by decide⟩ = A) (hB₂ : σ₂.obj ⟨1, by decide⟩ = B),
      homCast hA₁ hB₁ (σ₁.mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) =
        homCast hA₂ hB₂ (σ₂.mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) := by
    intro σ₁ σ₂ h A B hA₁ hB₁ hA₂ hB₂; subst h; rfl
  exact haux _ _ hnat.symm _ _ _ _ _ _

private def chainComp {E : Cat} {n : Nat} (obj : Fin (n + 1) → E.Obj)
    (step : (m : Nat) → (hm : m < n) → E.Hom (obj ⟨m, by omega⟩) (obj ⟨m + 1, by omega⟩)) :
    (d : Nat) → (i : Fin (n + 1)) → (hi : i.1 + d ≤ n) →
    E.Hom (obj i) (obj ⟨i.1 + d, by omega⟩)
  | 0, i, _ => E.id (obj i)
  | d + 1, i, hi =>
    E.comp (step (i.1 + d) (by omega)) (chainComp obj step d i (by omega))

private theorem chainComp_add {E : Cat} {n : Nat} (obj : Fin (n + 1) → E.Obj)
    (step : (m : Nat) → (hm : m < n) → E.Hom (obj ⟨m, by omega⟩) (obj ⟨m + 1, by omega⟩))
    (d₁ d₂ : Nat) (i : Fin (n + 1)) (h12 : i.1 + (d₁ + d₂) ≤ n) :
    E.comp
      (homCast rfl (congrArg obj (Fin.ext (Nat.add_assoc i.1 d₁ d₂)))
        (chainComp obj step d₂ ⟨i.1 + d₁, by omega⟩ (by dsimp; omega)))
      (chainComp obj step d₁ i (by omega)) =
    chainComp obj step (d₁ + d₂) i h12 := by
  induction d₂ with
  | zero =>
    dsimp only [chainComp]
    exact E.id_comp _
  | succ d₂ ih =>
    have hstep : E.comp
        (homCast rfl (congrArg obj (Fin.ext (Nat.add_assoc i.1 d₁ (d₂ + 1))))
          (E.comp (step (i.1 + d₁ + d₂) (by omega))
            (chainComp obj step d₂ ⟨i.1 + d₁, by omega⟩ (by dsimp; omega))))
        (chainComp obj step d₁ i (by omega)) =
      E.comp (step (i.1 + (d₁ + d₂)) (by omega))
        (E.comp
          (homCast rfl (congrArg obj (Fin.ext (Nat.add_assoc i.1 d₁ d₂)))
            (chainComp obj step d₂ ⟨i.1 + d₁, by omega⟩ (by dsimp; omega)))
          (chainComp obj step d₁ i (by omega))) := by
      have haux : ∀ (a b : Nat) (ha : a < n) (hb : b < n) (hab : a = b)
          (X : E.Obj) (f : E.Hom X (obj ⟨a, by omega⟩)),
          homCast rfl (congrArg obj (Fin.ext (congrArg (· + 1) hab))) (E.comp (step a ha) f) =
            E.comp (step b hb) (homCast rfl (congrArg obj (Fin.ext hab)) f) := by
        intro a b ha hb hab X f; subst hab; rfl
      rw [haux (i.1 + d₁ + d₂) (i.1 + (d₁ + d₂)) (by omega) (by omega) (Nat.add_assoc i.1 d₁ d₂)
        _ (chainComp obj step d₂ ⟨i.1 + d₁, by omega⟩ (by dsimp; omega))]
      exact E.assoc _ _ _
    exact hstep.trans (congrArg (E.comp _) (ih (by omega)))

private theorem nerve_innerFib {E C : Cat} (p : Functor E C) :
    IsInnerFib (nerveMap p) := by
  intro n k hk0 hkn f g hfg
  have hn : 2 ≤ n := by omega
  let obj : Fin (n + 1) → E.Obj := fun i => (f.app 0 (vertInHorn k hn i)).obj ⟨0, by decide⟩
  let step : (m : Nat) → (hm : m < n) → E.Hom (obj ⟨m, by omega⟩) (obj ⟨m + 1, by omega⟩) :=
    fun m hm =>
      let e := stepEdgeInInnerHorn k hk0 hkn m hm
      homCast (nerve_obj_from_vert hn f e ⟨0, by decide⟩)
              (nerve_obj_from_vert hn f e ⟨1, by decide⟩)
              ((f.app 1 e).mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide))
  let σ : NerveSimplex E n :=
    { obj := obj
      mor := fun i j hij =>
        homCast rfl (congrArg obj (Fin.ext (by dsimp; have := Fin.le_def.mp hij; omega)))
          (chainComp obj step (j.1 - i.1) i (by have := Fin.le_def.mp hij; omega))
      mor_id := fun i => by
        have hz : i.1 - i.1 = 0 := Nat.sub_self i.1
        have haux : ∀ (d : Nat) (hd : d = 0) (hi : i.1 + d ≤ n) (heq : (⟨i.1 + d, by omega⟩ : Fin (n + 1)) = i),
            homCast rfl (congrArg obj heq) (chainComp obj step d i hi) = E.id (obj i) := by
          intro d hd hi heq; subst hd; rfl
        exact haux (i.1 - i.1) hz _ (Fin.ext (by dsimp; omega))
      mor_comp := fun i j l hij hjl => by
        have h1 := Fin.le_def.mp hij
        have h2 := Fin.le_def.mp hjl
        have hadd : (j.1 - i.1) + (l.1 - j.1) = l.1 - i.1 := by omega
        have haux : ∀ (d₁ d₂ d₃ : Nat) (hd : d₁ + d₂ = d₃)
            (h1' : i.1 + d₁ ≤ n) (j' : Fin (n + 1)) (ej : (⟨i.1 + d₁, by omega⟩ : Fin (n + 1)) = j')
            (h2' : j'.1 + d₂ ≤ n) (h3' : i.1 + d₃ ≤ n)
            (el2 : (⟨j'.1 + d₂, by omega⟩ : Fin (n + 1)) = l)
            (el3 : (⟨i.1 + d₃, by omega⟩ : Fin (n + 1)) = l),
            E.comp
              (homCast rfl (congrArg obj el2) (chainComp obj step d₂ j' h2'))
              (homCast rfl (congrArg obj ej) (chainComp obj step d₁ i h1')) =
            homCast rfl (congrArg obj el3) (chainComp obj step d₃ i h3') := by
          intro d₁ d₂ d₃ hd h1' j' ej h2' h3' el2 el3
          subst hd; subst ej
          have hcc := chainComp_add obj step d₁ d₂ i h3'
          have hcast : homCast rfl (congrArg obj el2)
              (chainComp obj step d₂ ⟨i.1 + d₁, by omega⟩ h2') =
            homCast rfl (congrArg obj el3)
              (homCast rfl (congrArg obj (Fin.ext (Nat.add_assoc i.1 d₁ d₂)))
                (chainComp obj step d₂ ⟨i.1 + d₁, by omega⟩ h2')) := by
            rw [homCast_trans]
          change E.comp (homCast rfl (congrArg obj el2) (chainComp obj step d₂ ⟨i.1 + d₁, by omega⟩ h2'))
            (chainComp obj step d₁ i h1') =
            homCast rfl (congrArg obj el3) (chainComp obj step (d₁ + d₂) i h3')
          rw [hcast, homCast_comp_right (congrArg obj el3), hcc]
        exact haux (j.1 - i.1) (l.1 - j.1) (l.1 - i.1) hadd (by omega) j
          (Fin.ext (by dsimp; omega)) (by omega) (by omega)
          (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)) }
  let h : SimpMap (stdSimplex n) (nerve E) :=
    { app := fun _ τ => (nerve E).map τ σ
      nat := fun _ _ => rfl }
  -- Key lemma: every edge in Λ^n_k agrees with σ.mor
  have hedge_agree : ∀ (d : Nat) (a b : Fin (n + 1)) (hab : a ≤ b),
      b.1 - a.1 ≤ d →
      ∀ (e : (horn n k).obj 1) (he : e.1 = edgeHom n a b hab),
      homCast ((nerve_obj_from_vert hn f e ⟨0, by decide⟩).trans
                (congrArg (fun v => obj v) (congrArg (fun φ => φ.fn ⟨0, by decide⟩) he)))
              ((nerve_obj_from_vert hn f e ⟨1, by decide⟩).trans
                (congrArg (fun v => obj v) (congrArg (fun φ => φ.fn ⟨1, by decide⟩) he)))
              ((f.app 1 e).mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) =
        σ.mor a b hab := by
    intro d
    induction d with
    | zero =>
      intro a b hab hle e he
      have hab_eq : a = b := Fin.ext (by have := Fin.le_def.mp hab; omega)
      subst hab_eq
      rw [σ.mor_id]
      have he_deg : e = (horn n k).map (codegMap ⟨0, by decide⟩) (vertInHorn k hn a) := by
        apply Subtype.ext
        rw [he]
        exact simpHom_ext fun i => by match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
      have hnat := f.nat (codegMap ⟨0, by decide⟩) (vertInHorn k hn a)
      rw [← he_deg] at hnat
      have haux : ∀ (σ₁ σ₂ : NerveSimplex E 1) (h : σ₁ = σ₂)
          (h0 : σ₁.obj ⟨0, by decide⟩ = obj a) (h1 : σ₁.obj ⟨1, by decide⟩ = obj a),
          σ₂ = (nerve E).map (codegMap ⟨0, by decide⟩) (f.app 0 (vertInHorn k hn a)) →
          homCast h0 h1 (σ₁.mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) = E.id (obj a) := by
        intro σ₁ σ₂ h h0 h1 h2; subst h; subst h2
        exact (f.app 0 (vertInHorn k hn a)).mor_id ⟨0, by decide⟩
      exact haux _ _ hnat _ _ rfl
    | succ d ih =>
      intro a b hab hle e he
      have hab_le := Fin.le_def.mp hab
      by_cases h0 : b.1 - a.1 ≤ d
      · exact ih a b hab h0 e he
      · by_cases h1 : b.1 = a.1 + 1
        · have he_eq : e = stepEdgeInInnerHorn k hk0 hkn a.1 (by omega) := by
            apply Subtype.ext; rw [he]
            exact simpHom_ext fun i => by match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => exact Fin.ext h1
          have hstep_eq : σ.mor a b hab =
              homCast rfl (congrArg obj (Fin.ext (by dsimp; omega) : (⟨a.1 + 1, by omega⟩ : Fin (n + 1)) = b)) (step a.1 (by omega)) := by
            dsimp only [σ]
            have hsub : b.1 - a.1 = 1 := by omega
            have haux : ∀ (m : Nat) (hm : m = 1) (h1' : a.1 + m ≤ n) (hb' : (⟨a.1 + m, by omega⟩ : Fin (n + 1)) = b),
                homCast rfl (congrArg obj hb') (chainComp obj step m a h1') =
                homCast rfl (congrArg obj (Fin.ext (by dsimp; omega) : (⟨a.1 + 1, by omega⟩ : Fin (n + 1)) = b)) (step a.1 (by omega)) := by
              intro m hm h1' hb'; subst hm; dsimp only [chainComp]; rw [E.comp_id]
              have h0 : a.1 + 0 = a.1 := Nat.add_zero a.1
              have haux2 : ∀ (x y : Nat) (hxy : x = y) (hx : x < n) (hy : y < n)
                  (hA : (⟨x, by omega⟩ : Fin (n + 1)) = a) (hB : (⟨x + 1, by omega⟩ : Fin (n + 1)) = b)
                  (hA' : (⟨y, by omega⟩ : Fin (n + 1)) = a) (hB' : (⟨y + 1, by omega⟩ : Fin (n + 1)) = b),
                  homCast (congrArg obj hA) (congrArg obj hB) (step x hx) =
                    homCast (congrArg obj hA') (congrArg obj hB') (step y hy) := by
                intro x y hxy hx hy hA hB hA' hB'; subst hxy; rfl
              exact haux2 (a.1 + 0) a.1 h0 (by omega) (by omega) (Fin.ext h0) hb' rfl (Fin.ext (by dsimp; omega))
            exact haux (b.1 - a.1) hsub _ (Fin.ext (by dsimp; omega))
          rw [hstep_eq]
          have haux : ∀ (b' : Fin (n + 1)) (hb' : b' = ⟨a.1 + 1, by omega⟩) (hab' : a ≤ b')
              (e' : (horn n k).obj 1) (he' : e' = stepEdgeInInnerHorn k hk0 hkn a.1 (by omega))
              (he1' : e'.1 = edgeHom n a b' hab'),
              homCast ((nerve_obj_from_vert hn f e' ⟨0, by decide⟩).trans
                        (congrArg (fun v => obj v) (congrArg (fun φ => φ.fn ⟨0, by decide⟩) he1')))
                      ((nerve_obj_from_vert hn f e' ⟨1, by decide⟩).trans
                        (congrArg (fun v => obj v) (congrArg (fun φ => φ.fn ⟨1, by decide⟩) he1')))
                      ((f.app 1 e').mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) =
              homCast rfl (congrArg obj hb'.symm) (step a.1 (by omega)) := by
            intro b' hb' hab' e' he' he1'; subst hb'; subst he'; rfl
          exact haux b (Fin.ext h1) hab e he_eq he
        · -- b.1 ≥ a.1 + 2, so n ≥ 3 (for n = 2, a = 0, b = 2, k = 1, edge (0,2) omits only 1 = k, impossible)
          have hba2 : a.1 + 2 ≤ b.1 := by omega
          have hn3 : 3 ≤ n := by
            rcases e.2 with ⟨j, hjk, hj⟩
            have hja : j ≠ a := fun h => hj ⟨0, by decide⟩ (by rw [he]; exact h.symm)
            have hjb : j ≠ b := fun h => hj ⟨1, by decide⟩ (by rw [he]; exact h.symm)
            have hjv : j.1 ≠ k.1 := fun h => hjk (Fin.ext h)
            have hja' : j.1 ≠ a.1 := fun h => hja (Fin.ext h)
            have hjb' : j.1 ≠ b.1 := fun h => hjb (Fin.ext h)
            omega
          -- Choose middle vertex c with a < c < b such that (a, c, b) ∈ Λ^n_k
          let c : Fin (n + 1) := if a.1 < k.1 ∧ k.1 < b.1 then k else ⟨a.1 + 1, by omega⟩
          have hac : a ≤ c := Fin.le_def.mpr (by by_cases hmid : a.1 < k.1 ∧ k.1 < b.1 <;> simp only [c, hmid, ↓reduceIte] <;> (try dsimp) <;> omega)
          have hcb : c ≤ b := Fin.le_def.mpr (by by_cases hmid : a.1 < k.1 ∧ k.1 < b.1 <;> simp only [c, hmid, ↓reduceIte] <;> (try dsimp) <;> omega)
          have hca_lt : c.1 - a.1 ≤ d := by by_cases hmid : a.1 < k.1 ∧ k.1 < b.1 <;> simp only [c, hmid, ↓reduceIte] <;> (try dsimp) <;> omega
          have hbc_lt : b.1 - c.1 ≤ d := by by_cases hmid : a.1 < k.1 ∧ k.1 < b.1 <;> simp only [c, hmid, ↓reduceIte] <;> (try dsimp) <;> omega
          have htri_mem : ∃ j : Fin (n + 1), j ≠ k ∧
              ∀ i : Fin 3, (triHom n a c b hac hcb).fn i ≠ j := by
            by_cases hmid : a.1 < k.1 ∧ k.1 < b.1
            · have hex : ∃ j : Fin (n + 1), j.1 ≠ a.1 ∧ j.1 ≠ k.1 ∧ j.1 ≠ b.1 := by
                by_cases ha0 : 0 < a.1
                · exact ⟨⟨0, by omega⟩, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
                · by_cases hak : a.1 + 1 < k.1
                  · exact ⟨⟨a.1 + 1, by omega⟩, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
                  · by_cases hkb : k.1 + 1 < b.1
                    · exact ⟨⟨k.1 + 1, by omega⟩, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
                    · exact ⟨⟨n, by omega⟩, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
              rcases hex with ⟨j, hja, hjk', hjb⟩
              refine ⟨j, fun h => hjk' (congrArg Fin.val h), fun i h => ?_⟩
              match i with
              | ⟨0, _⟩ => exact hja (congrArg Fin.val h).symm
              | ⟨1, _⟩ =>
                have hc_eq : c = k := by dsimp only [c]; simp [hmid]
                have hv : (triHom n a c b hac hcb).fn ⟨1, by decide⟩ = c := rfl
                rw [hv, hc_eq] at h; exact hjk' (congrArg Fin.val h).symm
              | ⟨2, _⟩ => exact hjb (congrArg Fin.val h).symm
            · by_cases ha0 : 0 < a.1
              · refine ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega,
                  fun i h => ?_⟩
                match i with
                | ⟨0, _⟩ => have := congrArg Fin.val h; dsimp [triHom] at this; omega
                | ⟨1, _⟩ => have := congrArg Fin.val h; by_cases hmid : a.1 < k.1 ∧ k.1 < b.1 <;> simp only [triHom, c, hmid, ↓reduceIte] at this <;> omega
                | ⟨2, _⟩ => have := congrArg Fin.val h; dsimp [triHom] at this; omega
              · have hbn : b.1 < n := by omega
                refine ⟨⟨n, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega,
                  fun i h => ?_⟩
                match i with
                | ⟨0, _⟩ => have := congrArg Fin.val h; dsimp [triHom] at this; omega
                | ⟨1, _⟩ => have := congrArg Fin.val h; by_cases hmid : a.1 < k.1 ∧ k.1 < b.1 <;> simp only [triHom, c, hmid, ↓reduceIte] at this <;> omega
                | ⟨2, _⟩ => have := congrArg Fin.val h; dsimp [triHom] at this; omega
          let tri : (horn n k).obj 2 := ⟨triHom n a c b hac hcb, htri_mem⟩
          let e_ac : (horn n k).obj 1 := (horn n k).map (edgeHom 2 ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) tri
          let e_cb : (horn n k).obj 1 := (horn n k).map (edgeHom 2 ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)) tri
          have he_ac : e_ac.1 = edgeHom n a c hac :=
            simpHom_ext fun i => by match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
          have he_cb : e_cb.1 = edgeHom n c b hcb :=
            simpHom_ext fun i => by match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
          have h1 := nerve_mor_from_edge hn f tri ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) e_ac he_ac
          have h2 := nerve_mor_from_edge hn f tri ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) e_cb he_cb
          have h3 := nerve_mor_from_edge hn f tri ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide) e he
          have ih1 := ih a c hac hca_lt e_ac he_ac
          have ih2 := ih c b hcb hbc_lt e_cb he_cb
          erw [← h3]
          have hcomp_tri := (f.app 2 tri).mor_comp ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide)
          have haux : ∀ {A₁ A₂ B₁ B₂ C₁ C₂ : E.Obj} (hA : A₁ = A₂) (hB : B₁ = B₂) (hC : C₁ = C₂)
              (m2 : E.Hom B₁ C₁) (m1 : E.Hom A₁ B₁) (m3 : E.Hom A₁ C₁),
              E.comp m2 m1 = m3 →
              homCast hA hC m3 = E.comp (homCast hB hC m2) (homCast hA hB m1) := by
            intro A₁ A₂ B₁ B₂ C₁ C₂ hA hB hC m2 m1 m3 hm; subst hA; subst hB; subst hC; exact hm.symm
          erw [haux _ _ _ _ _ _ hcomp_tri, h1, h2, ih1, ih2, σ.mor_comp]
          exact nerve_obj_from_vert hn f tri ⟨1, by decide⟩
  refine ⟨h, ?_, ?_⟩
  · refine simpMap_ext (fun m τ => ?_)
    refine nerveSimplex_ext (fun r => (nerve_obj_from_vert hn f τ r).symm) (fun r s hrs => ?_)
    let e : (horn n k).obj 1 := (horn n k).map (edgeHom m r s hrs) τ
    have he : e.1 = edgeHom n (τ.1.fn r) (τ.1.fn s) (τ.1.mono r s hrs) :=
      simpHom_ext fun i => by match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    have h1 := nerve_mor_from_edge hn f τ r s hrs e he
    have h2 := hedge_agree n (τ.1.fn r) (τ.1.fn s) (τ.1.mono r s hrs) (by omega) e he
    have haux : ∀ {A₁ A₂ B₁ B₂ : E.Obj} (hA : A₁ = A₂) (hB : B₁ = B₂)
        (u : E.Hom A₁ B₁) (v : E.Hom A₂ B₂),
        homCast hA hB u = v → homCast hA.symm hB.symm v = u := by
      intro A₁ A₂ B₁ B₂ hA hB u v huv; subst hA; subst hB; exact huv.symm
    exact haux _ _ _ _ (h1.trans h2)
  · refine simpMap_ext (fun m τ => ?_)
    have htop : (nerveMap p).app n σ = g.app n (simplexCat.id n) := by
      have hobj_eq : ∀ i : Fin (n + 1), p.obj (obj i) = (g.app n (simplexCat.id n)).obj i := fun i => by
        have h1 := congrArg (fun φ => (φ.app 0 (vertInHorn k hn i)).obj ⟨0, by decide⟩) hfg
        have h2 := congrArg (fun σ' => σ'.obj ⟨0, by decide⟩) (g.nat (vertHom n i) (simplexCat.id n))
        exact h1.trans h2
      refine nerveSimplex_ext hobj_eq (fun i j hij => ?_)
      have h1 := Fin.le_def.mp hij
      -- Prove by induction on d = j - i
      have hgen : ∀ (d : Nat) (a b : Fin (n + 1)) (hab : a ≤ b),
          b.1 - a.1 = d →
          homCast (hobj_eq a) (hobj_eq b) (p.map (σ.mor a b hab)) =
            (g.app n (simplexCat.id n)).mor a b hab := by
        intro d
        induction d with
        | zero =>
          intro a b hab hd
          have hab_eq : a = b := Fin.ext (by have := Fin.le_def.mp hab; omega)
          subst hab_eq
          rw [σ.mor_id, p.map_id, (g.app n (simplexCat.id n)).mor_id]
          have haux : ∀ (x y : C.Obj) (hxy : x = y), homCast hxy hxy (C.id x) = C.id y := by
            intro x y hxy; subst hxy; rfl
          exact haux _ _ (hobj_eq a)
        | succ d ih =>
          intro a b hab hd
          let c : Fin (n + 1) := ⟨a.1 + 1, by omega⟩
          have hac : a ≤ c := Fin.le_def.mpr (by dsimp [c]; omega)
          have hcb : c ≤ b := Fin.le_def.mpr (by dsimp [c]; have := Fin.le_def.mp hab; omega)
          rw [← σ.mor_comp a c b hac hcb, p.map_comp,
              ← (g.app n (simplexCat.id n)).mor_comp a c b hac hcb]
          have haux : ∀ {A₁ A₂ B₁ B₂ C₁ C₂ : C.Obj} (hA : A₁ = A₂) (hB : B₁ = B₂) (hC : C₁ = C₂)
              (m2 : C.Hom B₁ C₁) (m1 : C.Hom A₁ B₁),
              homCast hA hC (C.comp m2 m1) = C.comp (homCast hB hC m2) (homCast hA hB m1) := by
            intro A₁ A₂ B₁ B₂ C₁ C₂ hA hB hC m2 m1; subst hA; subst hB; subst hC; rfl
          rw [haux (hobj_eq a) (hobj_eq c) (hobj_eq b), ih c b hcb (by dsimp [c]; omega)]
          congr 1
          let e := stepEdgeInInnerHorn k hk0 hkn a.1 (by omega)
          have he_eq : e.1 = edgeHom n a c hac :=
            simpHom_ext fun r => by match r with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
          have hstep_mor := (hedge_agree n a c hac (by omega) e he_eq).symm
          rw [hstep_mor]
          rw [functor_map_homCast p, homCast_trans]
          have hfg1 := congrArg (fun φ => φ.app 1 e) hfg
          have hgnat := g.nat e.1 (simplexCat.id n)
          have heq_simp : (nerveMap p).app 1 (f.app 1 e) = (nerve C).map (edgeHom n a c hac) (g.app n (simplexCat.id n)) := by
            calc (nerveMap p).app 1 (f.app 1 e)
              _ = g.app 1 e.1 := hfg1
              _ = (nerve C).map e.1 (g.app n (simplexCat.id n)) := hgnat
              _ = (nerve C).map (edgeHom n a c hac) (g.app n (simplexCat.id n)) := by rw [he_eq]
          have haux2 : ∀ (σ₁ σ₂ : NerveSimplex C 1) (h : σ₁ = σ₂)
              (h0 : σ₁.obj ⟨0, by decide⟩ = σ₂.obj ⟨0, by decide⟩)
              (h1 : σ₁.obj ⟨1, by decide⟩ = σ₂.obj ⟨1, by decide⟩),
              homCast h0 h1 (σ₁.mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) =
                σ₂.mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) := by
            intro σ₁ σ₂ h h0 h1; subst h; rfl
          exact haux2 _ _ heq_simp _ _
      exact hgen (j.1 - i.1) i j hij rfl
    calc (nerveMap p).app m ((nerve E).map τ σ)
      _ = (nerve C).map τ ((nerveMap p).app n σ) := rfl
      _ = (nerve C).map τ (g.app n (simplexCat.id n)) := by rw [htop]
      _ = g.app m τ := (g.nat τ (simplexCat.id n)).symm

private theorem isCocart_to_infCocart {E C : Cat} (p : Functor E C) {x y : E.Obj}
    (u : E.Hom x y) (hu : IsCocartesian p u) :
    IsInfCocartEdge (nerveMap p) (morToEdge u) := by
  intro n hn f g hfg hf01
  let k0 : Fin (n + 1) := ⟨0, by omega⟩
  let obj : Fin (n + 1) → E.Obj := fun i => (f.app 0 (vertInHorn k0 hn i)).obj ⟨0, by decide⟩
  -- Key: the (0,1)-edge of f is morToEdge u, hence is p-cocartesian!
  have h01_cocart : IsCocartesian p
      (homCast (nerve_obj_from_vert hn f (edge01InHorn0 n hn) ⟨0, by decide⟩)
               (nerve_obj_from_vert hn f (edge01InHorn0 n hn) ⟨1, by decide⟩)
               ((f.app 1 (edge01InHorn0 n hn)).mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide))) := by
    have haux : ∀ (σ : NerveSimplex E 1) (hσ : σ = morToEdge u)
        (A B : E.Obj) (hA : σ.obj ⟨0, by decide⟩ = A) (hB : σ.obj ⟨1, by decide⟩ = B),
        IsCocartesian p (homCast hA hB (σ.mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide))) := by
      intro σ hσ A B hA hB; subst hσ; subst hA; subst hB; exact hu
    exact haux _ hf01 _ _ _ _
  have hobj_g : ∀ i : Fin (n + 1), p.obj (obj i) = (g.app n (simplexCat.id n)).obj i := fun i => by
    have h1 := congrArg (fun φ => (φ.app 0 (vertInHorn k0 hn i)).obj ⟨0, by decide⟩) hfg
    have h2 := congrArg (fun σ' => σ'.obj ⟨0, by decide⟩) (g.nat (vertHom n i) (simplexCat.id n))
    exact h1.trans h2
  -- Helper: given any e ∈ Λ^n_0 of dim 1 with e.1 = edgeHom n a b hab, its p.map matches g
  have h_edge_proj : ∀ (a b : Fin (n + 1)) (hab : a ≤ b) (e : (horn n k0).obj 1)
      (he : e.1 = edgeHom n a b hab),
      homCast (hobj_g a) (hobj_g b)
        (p.map (homCast ((nerve_obj_from_vert hn f e ⟨0, by decide⟩).trans
                          (congrArg obj (congrArg (fun φ => φ.fn ⟨0, by decide⟩) he)))
                        ((nerve_obj_from_vert hn f e ⟨1, by decide⟩).trans
                          (congrArg obj (congrArg (fun φ => φ.fn ⟨1, by decide⟩) he)))
                        ((f.app 1 e).mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)))) =
      (g.app n (simplexCat.id n)).mor a b hab := by
    intro a b hab e he
    rw [functor_map_homCast p, homCast_trans]
    have hfg1 := congrArg (fun φ => φ.app 1 e) hfg
    have hgnat := g.nat e.1 (simplexCat.id n)
    have heq_simp : (nerveMap p).app 1 (f.app 1 e) = (nerve C).map (edgeHom n a b hab) (g.app n (simplexCat.id n)) := by
      calc (nerveMap p).app 1 (f.app 1 e)
        _ = g.app 1 e.1 := hfg1
        _ = (nerve C).map e.1 (g.app n (simplexCat.id n)) := hgnat
        _ = (nerve C).map (edgeHom n a b hab) (g.app n (simplexCat.id n)) := by rw [he]
    have haux : ∀ (σ₁ σ₂ : NerveSimplex C 1) (h : σ₁ = σ₂)
        (h0 : σ₁.obj ⟨0, by decide⟩ = σ₂.obj ⟨0, by decide⟩)
        (h1 : σ₁.obj ⟨1, by decide⟩ = σ₂.obj ⟨1, by decide⟩),
        homCast h0 h1 (σ₁.mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) =
          σ₂.mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) := by
      intro σ₁ σ₂ h h0 h1; subst h; rfl
    exact haux _ _ heq_simp _ _
  -- Split into n = 2 and n ≥ 3
  by_cases hn2 : n = 2
  · subst hn2
    let e01 : (horn 2 k0).obj 1 := edge01InHorn0 2 (by decide)
    let e02 : (horn 2 k0).obj 1 :=
      ⟨edgeHom 2 ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide),
        ⟨⟨1, by decide⟩, fun h => by have := congrArg Fin.val h; dsimp [k0] at this; omega,
          fun i h => by
            match i with
            | ⟨0, _⟩ => have := congrArg Fin.val h; dsimp [edgeHom] at this; omega
            | ⟨1, _⟩ => have := congrArg Fin.val h; dsimp [edgeHom] at this; omega⟩⟩
    let u01 : E.Hom (obj ⟨0, by decide⟩) (obj ⟨1, by decide⟩) :=
      homCast (nerve_obj_from_vert (by decide) f e01 ⟨0, by decide⟩)
              (nerve_obj_from_vert (by decide) f e01 ⟨1, by decide⟩)
              ((f.app 1 e01).mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide))
    let u02 : E.Hom (obj ⟨0, by decide⟩) (obj ⟨2, by decide⟩) :=
      homCast (nerve_obj_from_vert (by decide) f e02 ⟨0, by decide⟩)
              (nerve_obj_from_vert (by decide) f e02 ⟨1, by decide⟩)
              ((f.app 1 e02).mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide))
    let h12 : C.Hom (p.obj (obj ⟨1, by decide⟩)) (p.obj (obj ⟨2, by decide⟩)) :=
      homCast (hobj_g ⟨1, by decide⟩).symm (hobj_g ⟨2, by decide⟩).symm
        ((g.app 2 (simplexCat.id (2 : Nat))).mor ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide))
    have hcomm12 : C.comp h12 (p.map u01) = p.map u02 := by
      have hp01 := h_edge_proj ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) e01
        (simpHom_ext fun i => by match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
      have hp02 := h_edge_proj ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide) e02 rfl
      have haux : ∀ {A₁ A₂ B₁ B₂ C₁ C₂ : C.Obj} (hA : A₁ = A₂) (hB : B₁ = B₂) (hC : C₁ = C₂)
          (m2 : C.Hom B₂ C₂) (m1 : C.Hom A₁ B₁) (m3 : C.Hom A₁ C₁),
          C.comp m2 (homCast hA hB m1) = homCast hA hC m3 →
          C.comp (homCast hB.symm hC.symm m2) m1 = m3 := by
        intro A₁ A₂ B₁ B₂ C₁ C₂ hA hB hC m2 m1 m3 hm; subst hA; subst hB; subst hC; exact hm
      refine haux (hobj_g ⟨0, by decide⟩) (hobj_g ⟨1, by decide⟩) (hobj_g ⟨2, by decide⟩) _ _ _ ?_
      rw [hp01, hp02]
      exact (g.app 2 (simplexCat.id (2 : Nat))).mor_comp ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide)
    let w12 : E.Hom (obj ⟨1, by decide⟩) (obj ⟨2, by decide⟩) :=
      cocartFactor h01_cocart u02 h12 hcomm12
    let σ : NerveSimplex E 2 :=
      { obj := obj
        mor := fun i j hij =>
          match i, j, hij with
          | ⟨0, _⟩, ⟨0, _⟩, _ => E.id (obj ⟨0, by decide⟩)
          | ⟨0, _⟩, ⟨1, _⟩, _ => u01
          | ⟨0, _⟩, ⟨2, _⟩, _ => u02
          | ⟨1, _⟩, ⟨1, _⟩, _ => E.id (obj ⟨1, by decide⟩)
          | ⟨1, _⟩, ⟨2, _⟩, _ => w12
          | ⟨2, _⟩, ⟨2, _⟩, _ => E.id (obj ⟨2, by decide⟩)
          | ⟨1, _⟩, ⟨0, _⟩, h => False.elim (by have := Fin.le_def.mp h; dsimp at this; omega)
          | ⟨2, _⟩, ⟨0, _⟩, h => False.elim (by have := Fin.le_def.mp h; dsimp at this; omega)
          | ⟨2, _⟩, ⟨1, _⟩, h => False.elim (by have := Fin.le_def.mp h; dsimp at this; omega)
        mor_id := fun i => by match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
        mor_comp := fun i j l hij hjl => by
          match i, j, l, hij, hjl with
          | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩, _, _ => exact E.id_comp _
          | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, _, _ => exact E.comp_id _
          | ⟨0, _⟩, ⟨0, _⟩, ⟨2, _⟩, _, _ => exact E.comp_id _
          | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩, _, _ => exact E.id_comp _
          | ⟨0, _⟩, ⟨1, _⟩, ⟨2, _⟩, _, _ => exact cocartFactor_comp h01_cocart u02 h12 hcomm12
          | ⟨0, _⟩, ⟨2, _⟩, ⟨2, _⟩, _, _ => exact E.id_comp _
          | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩, _, _ => exact E.id_comp _
          | ⟨1, _⟩, ⟨1, _⟩, ⟨2, _⟩, _, _ => exact E.comp_id _
          | ⟨1, _⟩, ⟨2, _⟩, ⟨2, _⟩, _, _ => exact E.id_comp _
          | ⟨2, _⟩, ⟨2, _⟩, ⟨2, _⟩, _, _ => exact E.id_comp _
          | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩, _, h => exact False.elim (by have := Fin.le_def.mp h; dsimp at this; omega)
          | ⟨0, _⟩, ⟨2, _⟩, ⟨0, _⟩, _, h => exact False.elim (by have := Fin.le_def.mp h; dsimp at this; omega)
          | ⟨0, _⟩, ⟨2, _⟩, ⟨1, _⟩, _, h => exact False.elim (by have := Fin.le_def.mp h; dsimp at this; omega)
          | ⟨1, _⟩, ⟨0, _⟩, _, h, _ => exact False.elim (by have := Fin.le_def.mp h; dsimp at this; omega)
          | ⟨1, _⟩, ⟨2, _⟩, ⟨0, _⟩, _, h => exact False.elim (by have := Fin.le_def.mp h; dsimp at this; omega)
          | ⟨1, _⟩, ⟨2, _⟩, ⟨1, _⟩, _, h => exact False.elim (by have := Fin.le_def.mp h; dsimp at this; omega)
          | ⟨2, _⟩, ⟨0, _⟩, _, h, _ => exact False.elim (by have := Fin.le_def.mp h; dsimp at this; omega)
          | ⟨2, _⟩, ⟨1, _⟩, _, h, _ => exact False.elim (by have := Fin.le_def.mp h; dsimp at this; omega)
          | ⟨2, _⟩, ⟨2, _⟩, ⟨0, _⟩, _, h => exact False.elim (by have := Fin.le_def.mp h; dsimp at this; omega)
          | ⟨2, _⟩, ⟨2, _⟩, ⟨1, _⟩, _, h => exact False.elim (by have := Fin.le_def.mp h; dsimp at this; omega) }
    let h : SimpMap (stdSimplex 2) (nerve E) :=
      { app := fun _ τ => (nerve E).map τ σ, nat := fun _ _ => rfl }
    refine ⟨h, ?_, ?_⟩
    · refine simpMap_ext (fun m τ => ?_)
      refine nerveSimplex_ext (fun r => (nerve_obj_from_vert (by decide) f τ r).symm) (fun r s hrs => ?_)
      have haux : ∀ {A₁ A₂ B₁ B₂ : E.Obj} (hA : A₁ = A₂) (hB : B₁ = B₂)
          (u₁ : E.Hom A₁ B₁) (v₁ : E.Hom A₂ B₂),
          homCast hA hB u₁ = v₁ → homCast hA.symm hB.symm v₁ = u₁ := by
        intro A₁ A₂ B₁ B₂ hA hB u₁ v₁ huv; subst hA; subst hB; exact huv.symm
      refine haux (nerve_obj_from_vert (by decide) f τ r) (nerve_obj_from_vert (by decide) f τ s) _ _ ?_
      have hgoal : ∀ (a b : Fin 3) (ha : τ.1.fn r = a) (hb : τ.1.fn s = b) (hab : a ≤ b),
          homCast ((nerve_obj_from_vert (by decide) f τ r).trans (congrArg obj ha))
                  ((nerve_obj_from_vert (by decide) f τ s).trans (congrArg obj hb))
                  ((f.app m τ).mor r s hrs) = σ.mor a b hab := by
        intro a b ha hb hab
        match a, b, ha, hb, hab with
        | ⟨0, _⟩, ⟨0, _⟩, ha, hb, _ =>
          have hdeg : (horn 2 k0).map (edgeHom m r s hrs) τ =
              (horn 2 k0).map (codegMap ⟨0, by decide⟩) (vertInHorn k0 (by decide) ⟨0, by decide⟩) := by
            apply Subtype.ext; exact simpHom_ext fun i => by match i with | ⟨0, _⟩ => exact ha | ⟨1, _⟩ => exact hb
          have h1 := nerve_mor_from_edge (by decide) f τ r s hrs
            ((horn 2 k0).map (edgeHom m r s hrs) τ) (simpHom_ext fun i => by match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
          have hnat := f.nat (codegMap ⟨0, by decide⟩) (vertInHorn k0 (by decide) ⟨0, by decide⟩)
          rw [← hdeg] at hnat
          have haux2 : ∀ (σ₁ σ₂ : NerveSimplex E 1) (h : σ₁ = σ₂)
              (h0 : σ₁.obj ⟨0, by decide⟩ = obj ⟨0, by decide⟩)
              (h1' : σ₁.obj ⟨1, by decide⟩ = obj ⟨0, by decide⟩),
              σ₂ = (nerve E).map (codegMap ⟨0, by decide⟩) (f.app 0 (vertInHorn k0 (by decide) ⟨0, by decide⟩)) →
              homCast h0 h1' (σ₁.mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) = E.id (obj ⟨0, by decide⟩) := by
            intro σ₁ σ₂ h h0 h1' h2; subst h; subst h2
            exact (f.app 0 (vertInHorn k0 (by decide) ⟨0, by decide⟩)).mor_id ⟨0, by decide⟩
          exact (homCast_trans _ _ _ _ _).symm.trans ((congrArg (homCast (congrArg obj ha) (congrArg obj hb)) h1).trans
            ((homCast_trans _ _ _ _ _).trans (haux2 _ _ hnat _ _ rfl)))
        | ⟨1, _⟩, ⟨1, _⟩, ha, hb, _ =>
          have hdeg : (horn 2 k0).map (edgeHom m r s hrs) τ =
              (horn 2 k0).map (codegMap ⟨0, by decide⟩) (vertInHorn k0 (by decide) ⟨1, by decide⟩) := by
            apply Subtype.ext; exact simpHom_ext fun i => by match i with | ⟨0, _⟩ => exact ha | ⟨1, _⟩ => exact hb
          have h1 := nerve_mor_from_edge (by decide) f τ r s hrs
            ((horn 2 k0).map (edgeHom m r s hrs) τ) (simpHom_ext fun i => by match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
          have hnat := f.nat (codegMap ⟨0, by decide⟩) (vertInHorn k0 (by decide) ⟨1, by decide⟩)
          rw [← hdeg] at hnat
          have haux2 : ∀ (σ₁ σ₂ : NerveSimplex E 1) (h : σ₁ = σ₂)
              (h0 : σ₁.obj ⟨0, by decide⟩ = obj ⟨1, by decide⟩)
              (h1' : σ₁.obj ⟨1, by decide⟩ = obj ⟨1, by decide⟩),
              σ₂ = (nerve E).map (codegMap ⟨0, by decide⟩) (f.app 0 (vertInHorn k0 (by decide) ⟨1, by decide⟩)) →
              homCast h0 h1' (σ₁.mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) = E.id (obj ⟨1, by decide⟩) := by
            intro σ₁ σ₂ h h0 h1' h2; subst h; subst h2
            exact (f.app 0 (vertInHorn k0 (by decide) ⟨1, by decide⟩)).mor_id ⟨0, by decide⟩
          exact (homCast_trans _ _ _ _ _).symm.trans ((congrArg (homCast (congrArg obj ha) (congrArg obj hb)) h1).trans
            ((homCast_trans _ _ _ _ _).trans (haux2 _ _ hnat _ _ rfl)))
        | ⟨2, _⟩, ⟨2, _⟩, ha, hb, _ =>
          have hdeg : (horn 2 k0).map (edgeHom m r s hrs) τ =
              (horn 2 k0).map (codegMap ⟨0, by decide⟩) (vertInHorn k0 (by decide) ⟨2, by decide⟩) := by
            apply Subtype.ext; exact simpHom_ext fun i => by match i with | ⟨0, _⟩ => exact ha | ⟨1, _⟩ => exact hb
          have h1 := nerve_mor_from_edge (by decide) f τ r s hrs
            ((horn 2 k0).map (edgeHom m r s hrs) τ) (simpHom_ext fun i => by match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
          have hnat := f.nat (codegMap ⟨0, by decide⟩) (vertInHorn k0 (by decide) ⟨2, by decide⟩)
          rw [← hdeg] at hnat
          have haux2 : ∀ (σ₁ σ₂ : NerveSimplex E 1) (h : σ₁ = σ₂)
              (h0 : σ₁.obj ⟨0, by decide⟩ = obj ⟨2, by decide⟩)
              (h1' : σ₁.obj ⟨1, by decide⟩ = obj ⟨2, by decide⟩),
              σ₂ = (nerve E).map (codegMap ⟨0, by decide⟩) (f.app 0 (vertInHorn k0 (by decide) ⟨2, by decide⟩)) →
              homCast h0 h1' (σ₁.mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) = E.id (obj ⟨2, by decide⟩) := by
            intro σ₁ σ₂ h h0 h1' h2; subst h; subst h2
            exact (f.app 0 (vertInHorn k0 (by decide) ⟨2, by decide⟩)).mor_id ⟨0, by decide⟩
          exact (homCast_trans _ _ _ _ _).symm.trans ((congrArg (homCast (congrArg obj ha) (congrArg obj hb)) h1).trans
            ((homCast_trans _ _ _ _ _).trans (haux2 _ _ hnat _ _ rfl)))
        | ⟨0, _⟩, ⟨1, _⟩, ha, hb, _ =>
          have he1 : e01.1 = edgeHom 2 (τ.1.fn r) (τ.1.fn s) (τ.1.mono r s hrs) :=
            simpHom_ext fun i => by match i with | ⟨0, _⟩ => exact ha.symm | ⟨1, _⟩ => exact hb.symm
          have h1 := nerve_mor_from_edge (by decide) f τ r s hrs e01 he1
          exact (homCast_trans _ _ _ _ _).symm.trans ((congrArg (homCast (congrArg obj ha) (congrArg obj hb)) h1).trans
            (homCast_trans _ _ _ _ _))
        | ⟨0, _⟩, ⟨2, _⟩, ha, hb, _ =>
          have he2 : e02.1 = edgeHom 2 (τ.1.fn r) (τ.1.fn s) (τ.1.mono r s hrs) :=
            simpHom_ext fun i => by match i with | ⟨0, _⟩ => exact ha.symm | ⟨1, _⟩ => exact hb.symm
          have h1 := nerve_mor_from_edge (by decide) f τ r s hrs e02 he2
          exact (homCast_trans _ _ _ _ _).symm.trans ((congrArg (homCast (congrArg obj ha) (congrArg obj hb)) h1).trans
            (homCast_trans _ _ _ _ _))
        | ⟨1, _⟩, ⟨2, _⟩, ha, hb, _ =>
          exfalso
          rcases τ.2 with ⟨j, hjk, hj⟩
          have hj1 : j.1 ≠ 1 := fun h => hj r (ha.trans (Fin.ext h.symm))
          have hj2 : j.1 ≠ 2 := fun h => hj s (hb.trans (Fin.ext h.symm))
          have hj0 : j.1 ≠ 0 := fun h => hjk (Fin.ext h)
          omega
        | ⟨1, _⟩, ⟨0, _⟩, _, _, hab => exact False.elim (by have := Fin.le_def.mp hab; dsimp at this; omega)
        | ⟨2, _⟩, ⟨0, _⟩, _, _, hab => exact False.elim (by have := Fin.le_def.mp hab; dsimp at this; omega)
        | ⟨2, _⟩, ⟨1, _⟩, _, _, hab => exact False.elim (by have := Fin.le_def.mp hab; dsimp at this; omega)
      exact hgoal (τ.1.fn r) (τ.1.fn s) rfl rfl (τ.1.mono r s hrs)
    · refine simpMap_ext (fun m τ => ?_)
      have htop : (nerveMap p).app 2 σ = g.app 2 (simplexCat.id (2 : Nat)) := by
        refine nerveSimplex_ext hobj_g (fun i j hij => ?_)
        have hid_cast : ∀ (a : Fin 3),
            homCast (hobj_g a) (hobj_g a) (p.map (E.id (obj a))) =
              (g.app 2 (simplexCat.id (2 : Nat))).mor a a (Nat.le_refl _) := fun a => by
          rw [p.map_id, (g.app 2 (simplexCat.id (2 : Nat))).mor_id]
          have haux : ∀ (x y : C.Obj) (hxy : x = y), homCast hxy hxy (C.id x) = C.id y := by
            intro x y hxy; subst hxy; rfl
          exact haux _ _ (hobj_g a)
        match i, j, hij with
        | ⟨0, _⟩, ⟨0, _⟩, _ => exact hid_cast ⟨0, by decide⟩
        | ⟨1, _⟩, ⟨1, _⟩, _ => exact hid_cast ⟨1, by decide⟩
        | ⟨2, _⟩, ⟨2, _⟩, _ => exact hid_cast ⟨2, by decide⟩
        | ⟨0, _⟩, ⟨1, _⟩, _ =>
          exact h_edge_proj ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) e01
            (simpHom_ext fun r => by match r with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
        | ⟨0, _⟩, ⟨2, _⟩, _ =>
          exact h_edge_proj ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide) e02 rfl
        | ⟨1, _⟩, ⟨2, _⟩, _ =>
          dsimp only [nerveMap, σ, w12]
          erw [cocartFactor_proj]
          dsimp only [h12]
          erw [homCast_trans]; rfl
        | ⟨1, _⟩, ⟨0, _⟩, h => exact False.elim (by have := Fin.le_def.mp h; dsimp at this; omega)
        | ⟨2, _⟩, ⟨0, _⟩, h => exact False.elim (by have := Fin.le_def.mp h; dsimp at this; omega)
        | ⟨2, _⟩, ⟨1, _⟩, h => exact False.elim (by have := Fin.le_def.mp h; dsimp at this; omega)
      calc (nerveMap p).app m ((nerve E).map τ σ)
        _ = (nerve C).map τ ((nerveMap p).app 2 σ) := rfl
        _ = (nerve C).map τ (g.app 2 (simplexCat.id (2 : Nat))) := by rw [htop]
        _ = g.app m τ := (g.nat τ (simplexCat.id (2 : Nat))).symm
  · -- n ≥ 3: every edge (a, b) already lies in Λ^n_0!
    have hn3 : 3 ≤ n := by omega
    let edgeInH0 : (a b : Fin (n + 1)) → (hab : a ≤ b) → (horn n k0).obj 1 := fun a b hab =>
      ⟨edgeHom n a b hab,
        if h1 : 1 ≠ a.1 ∧ 1 ≠ b.1 then
          ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp [k0] at this; omega,
            fun i h => by match i with
              | ⟨0, _⟩ => exact h1.1 (congrArg Fin.val h).symm
              | ⟨1, _⟩ => exact h1.2 (congrArg Fin.val h).symm⟩
        else if h2 : 2 ≠ a.1 ∧ 2 ≠ b.1 then
          ⟨⟨2, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp [k0] at this; omega,
            fun i h => by match i with
              | ⟨0, _⟩ => exact h2.1 (congrArg Fin.val h).symm
              | ⟨1, _⟩ => exact h2.2 (congrArg Fin.val h).symm⟩
        else
          ⟨⟨3, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp [k0] at this; omega,
            fun i h => by match i with
              | ⟨0, _⟩ => have := congrArg Fin.val h; dsimp [edgeHom] at this; omega
              | ⟨1, _⟩ => have := congrArg Fin.val h; dsimp [edgeHom] at this; omega⟩⟩
    let edgeMor : (a b : Fin (n + 1)) → (hab : a ≤ b) → E.Hom (obj a) (obj b) := fun a b hab =>
      let e := edgeInH0 a b hab
      homCast (nerve_obj_from_vert hn f e ⟨0, by decide⟩)
              (nerve_obj_from_vert hn f e ⟨1, by decide⟩)
              ((f.app 1 e).mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide))
    have htri_comp : ∀ (a b c : Fin (n + 1)) (hab : a ≤ b) (hbc : b ≤ c)
        (hmem : ∃ j : Fin (n + 1), j ≠ k0 ∧ ∀ i : Fin 3, (triHom n a b c hab hbc).fn i ≠ j),
        E.comp (edgeMor b c hbc) (edgeMor a b hab) = edgeMor a c (Nat.le_trans hab hbc) := by
      intro a b c hab hbc hmem
      let tri : (horn n k0).obj 2 := ⟨triHom n a b c hab hbc, hmem⟩
      have h1 := nerve_mor_from_edge hn f tri ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
        (edgeInH0 a b hab) rfl
      have h2 := nerve_mor_from_edge hn f tri ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
        (edgeInH0 b c hbc) rfl
      have h3 := nerve_mor_from_edge hn f tri ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)
        (edgeInH0 a c (Nat.le_trans hab hbc)) rfl
      have hcomp := (f.app 2 tri).mor_comp ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide)
      have haux : ∀ {A₁ A₂ B₁ B₂ C₁ C₂ : E.Obj} (hA : A₁ = A₂) (hB : B₁ = B₂) (hC : C₁ = C₂)
          (m2 : E.Hom B₁ C₁) (m1 : E.Hom A₁ B₁) (m3 : E.Hom A₁ C₁),
          E.comp m2 m1 = m3 →
          E.comp (homCast hB hC m2) (homCast hA hB m1) = homCast hA hC m3 := by
        intro A₁ A₂ B₁ B₂ C₁ C₂ hA hB hC m2 m1 m3 hm; subst hA; subst hB; subst hC; exact hm
      dsimp only [edgeMor]
      erw [← h1, ← h2, ← h3]
      exact haux _ _ _ _ _ _ hcomp
    let σ : NerveSimplex E n :=
      { obj := obj
        mor := edgeMor
        mor_id := fun a => by
          have he_deg : edgeInH0 a a (Nat.le_refl _) =
              (horn n k0).map (codegMap ⟨0, by decide⟩) (vertInHorn k0 hn a) := by
            apply Subtype.ext; exact simpHom_ext fun i => by match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
          have hnat := f.nat (codegMap ⟨0, by decide⟩) (vertInHorn k0 hn a)
          rw [← he_deg] at hnat
          have haux : ∀ (σ₁ σ₂ : NerveSimplex E 1) (h : σ₁ = σ₂)
              (h0 : σ₁.obj ⟨0, by decide⟩ = obj a) (h1 : σ₁.obj ⟨1, by decide⟩ = obj a),
              σ₂ = (nerve E).map (codegMap ⟨0, by decide⟩) (f.app 0 (vertInHorn k0 hn a)) →
              homCast h0 h1 (σ₁.mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) = E.id (obj a) := by
            intro σ₁ σ₂ h h0 h1 h2; subst h; subst h2
            exact (f.app 0 (vertInHorn k0 hn a)).mor_id ⟨0, by decide⟩
          exact haux _ _ hnat _ _ rfl
        mor_comp := fun a b c hab hbc => by
          by_cases hmem : ∃ j : Fin (n + 1), j ≠ k0 ∧ ∀ i : Fin 3, (triHom n a b c hab hbc).fn i ≠ j
          · exact htri_comp a b c hab hbc hmem
          · -- Only possible when n = 3 and (a, b, c) = (1, 2, 3)!
            have ha1 : a.1 = 1 := by
              by_cases ha1_c : a.1 = 1
              · exact ha1_c
              · exfalso
                have hex : ∃ j : Fin (n + 1), j.1 ≠ 0 ∧ j.1 ≠ a.1 ∧ j.1 ≠ b.1 ∧ j.1 ≠ c.1 := by
                  have h1 := Fin.le_def.mp hab; have h2 := Fin.le_def.mp hbc
                  by_cases h1' : 1 ≠ a.1 ∧ 1 ≠ b.1 ∧ 1 ≠ c.1
                  · exact ⟨⟨1, by omega⟩, by dsimp; omega, h1'.1, h1'.2.1, h1'.2.2⟩
                  · by_cases h2' : 2 ≠ a.1 ∧ 2 ≠ b.1 ∧ 2 ≠ c.1
                    · exact ⟨⟨2, by omega⟩, by dsimp; omega, h2'.1, h2'.2.1, h2'.2.2⟩
                    · by_cases h3' : 3 ≠ a.1 ∧ 3 ≠ b.1 ∧ 3 ≠ c.1
                      · exact ⟨⟨3, by omega⟩, by dsimp; omega, h3'.1, h3'.2.1, h3'.2.2⟩
                      · omega
                rcases hex with ⟨j, hj0, hja, hjb, hjc⟩
                exact hmem ⟨j, fun h => hj0 (congrArg Fin.val h), fun i h => by
                  match i with
                  | ⟨0, _⟩ => exact hja (congrArg Fin.val h).symm
                  | ⟨1, _⟩ => exact hjb (congrArg Fin.val h).symm
                  | ⟨2, _⟩ => exact hjc (congrArg Fin.val h).symm⟩
            have hb2 : b.1 = 2 := by
              by_cases hb2_c : b.1 = 2
              · exact hb2_c
              · exfalso
                have h1 := Fin.le_def.mp hab; have h2 := Fin.le_def.mp hbc
                have hex : ∃ j : Fin (n + 1), j.1 ≠ 0 ∧ j.1 ≠ a.1 ∧ j.1 ≠ b.1 ∧ j.1 ≠ c.1 := by
                  by_cases h2' : 2 ≠ a.1 ∧ 2 ≠ b.1 ∧ 2 ≠ c.1
                  · exact ⟨⟨2, by omega⟩, by dsimp; omega, h2'.1, h2'.2.1, h2'.2.2⟩
                  · by_cases h3' : 3 ≠ a.1 ∧ 3 ≠ b.1 ∧ 3 ≠ c.1
                    · exact ⟨⟨3, by omega⟩, by dsimp; omega, h3'.1, h3'.2.1, h3'.2.2⟩
                    · omega
                rcases hex with ⟨j, hj0, hja, hjb, hjc⟩
                exact hmem ⟨j, fun h => hj0 (congrArg Fin.val h), fun i h => by
                  match i with
                  | ⟨0, _⟩ => exact hja (congrArg Fin.val h).symm
                  | ⟨1, _⟩ => exact hjb (congrArg Fin.val h).symm
                  | ⟨2, _⟩ => exact hjc (congrArg Fin.val h).symm⟩
            have hc3 : c.1 = 3 := by
              by_cases hc3_c : c.1 = 3
              · exact hc3_c
              · exfalso
                have h1 := Fin.le_def.mp hab; have h2 := Fin.le_def.mp hbc
                exact hmem ⟨⟨3, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp [k0] at this; omega,
                  fun i h => by match i with
                    | ⟨0, _⟩ => have := congrArg Fin.val h; dsimp [triHom] at this; omega
                    | ⟨1, _⟩ => have := congrArg Fin.val h; dsimp [triHom] at this; omega
                    | ⟨2, _⟩ => have := congrArg Fin.val h; dsimp [triHom] at this; omega⟩
            have h0a : k0 ≤ a := Fin.le_def.mpr (by dsimp [k0]; omega)
            have h0b : k0 ≤ b := Fin.le_def.mpr (by dsimp [k0]; omega)
            have h0c : k0 ≤ c := Fin.le_def.mpr (by dsimp [k0]; omega)
            have h012 : E.comp (edgeMor a b hab) (edgeMor k0 a h0a) = edgeMor k0 b h0b :=
              htri_comp k0 a b h0a hab ⟨c, fun h => by have := congrArg Fin.val h; dsimp [k0] at this; omega,
                fun i h => by match i with
                  | ⟨0, _⟩ => have := congrArg Fin.val h; dsimp [triHom, k0] at this; omega
                  | ⟨1, _⟩ => have := congrArg Fin.val h; dsimp [triHom] at this; omega
                  | ⟨2, _⟩ => have := congrArg Fin.val h; dsimp [triHom] at this; omega⟩
            have h023 : E.comp (edgeMor b c hbc) (edgeMor k0 b h0b) = edgeMor k0 c h0c :=
              htri_comp k0 b c h0b hbc ⟨a, fun h => by have := congrArg Fin.val h; dsimp [k0] at this; omega,
                fun i h => by match i with
                  | ⟨0, _⟩ => have := congrArg Fin.val h; dsimp [triHom, k0] at this; omega
                  | ⟨1, _⟩ => have := congrArg Fin.val h; dsimp [triHom] at this; omega
                  | ⟨2, _⟩ => have := congrArg Fin.val h; dsimp [triHom] at this; omega⟩
            have h013 : E.comp (edgeMor a c (Nat.le_trans hab hbc)) (edgeMor k0 a h0a) = edgeMor k0 c h0c :=
              htri_comp k0 a c h0a (Nat.le_trans hab hbc) ⟨b, fun h => by have := congrArg Fin.val h; dsimp [k0] at this; omega,
                fun i h => by match i with
                  | ⟨0, _⟩ => have := congrArg Fin.val h; dsimp [triHom, k0] at this; omega
                  | ⟨1, _⟩ => have := congrArg Fin.val h; dsimp [triHom] at this; omega
                  | ⟨2, _⟩ => have := congrArg Fin.val h; dsimp [triHom] at this; omega⟩
            have he01_eq : edgeInH0 k0 a h0a = edge01InHorn0 n hn := by
              apply Subtype.ext
              exact simpHom_ext fun i => by match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => exact Fin.ext ha1
            have h0a_cocart : IsCocartesian p (edgeMor k0 a h0a) := by
              have haux : ∀ (e₁ e₂ : (horn n k0).obj 1) (he : e₁ = e₂)
                  (A₁ B₁ : E.Obj) (hA₁ : (f.app 1 e₁).obj ⟨0, by decide⟩ = A₁) (hB₁ : (f.app 1 e₁).obj ⟨1, by decide⟩ = B₁)
                  (A₂ B₂ : E.Obj) (hA₂ : (f.app 1 e₂).obj ⟨0, by decide⟩ = A₂) (hB₂ : (f.app 1 e₂).obj ⟨1, by decide⟩ = B₂),
                  A₁ = A₂ → B₁ = B₂ →
                  IsCocartesian p (homCast hA₂ hB₂ ((f.app 1 e₂).mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide))) →
                  IsCocartesian p (homCast hA₁ hB₁ ((f.app 1 e₁).mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide))) := by
                intro e₁ e₂ he A₁ B₁ hA₁ hB₁ A₂ B₂ hA₂ hB₂ hA hB hc
                subst he; subst hA; subst hB; exact hc
              exact haux _ _ he01_eq _ _ _ _ _ _ _ _ rfl (congrArg obj (Fin.ext ha1)) h01_cocart
            have hp_eq : p.map (E.comp (edgeMor b c hbc) (edgeMor a b hab)) =
                p.map (edgeMor a c (Nat.le_trans hab hbc)) := by
              have hpb := h_edge_proj b c hbc (edgeInH0 b c hbc) rfl
              have hpa := h_edge_proj a b hab (edgeInH0 a b hab) rfl
              have hpc := h_edge_proj a c (Nat.le_trans hab hbc) (edgeInH0 a c (Nat.le_trans hab hbc)) rfl
              have hg_comp := (g.app n (simplexCat.id n)).mor_comp a b c hab hbc
              rw [p.map_comp]
              have haux : ∀ {A₁ A₂ B₁ B₂ C₁ C₂ : C.Obj} (hA : A₁ = A₂) (hB : B₁ = B₂) (hC : C₁ = C₂)
                  (m2 : C.Hom B₁ C₁) (m1 : C.Hom A₁ B₁) (m3 : C.Hom A₁ C₁),
                  C.comp (homCast hB hC m2) (homCast hA hB m1) = homCast hA hC m3 →
                  C.comp m2 m1 = m3 := by
                intro A₁ A₂ B₁ B₂ C₁ C₂ hA hB hC m2 m1 m3 hm; subst hA; subst hB; subst hC; exact hm
              refine haux (hobj_g a) (hobj_g b) (hobj_g c) _ _ _ ?_
              rw [hpb, hpa, hpc, hg_comp]
            have hcomp_lhs : E.comp (E.comp (edgeMor b c hbc) (edgeMor a b hab)) (edgeMor k0 a h0a) =
                edgeMor k0 c h0c := by
              rw [E.assoc, h012, h023]
            have hu1 := cocartFactor_unique h0a_cocart (edgeMor k0 c h0c)
              (p.map (edgeMor a c (Nat.le_trans hab hbc)))
              (by rw [← p.map_comp, h013])
              (E.comp (edgeMor b c hbc) (edgeMor a b hab)) hp_eq hcomp_lhs
            have hu2 := cocartFactor_unique h0a_cocart (edgeMor k0 c h0c)
              (p.map (edgeMor a c (Nat.le_trans hab hbc)))
              (by rw [← p.map_comp, h013])
              (edgeMor a c (Nat.le_trans hab hbc)) rfl h013
            exact hu1.trans hu2.symm }
    let h : SimpMap (stdSimplex n) (nerve E) :=
      { app := fun _ τ => (nerve E).map τ σ, nat := fun _ _ => rfl }
    refine ⟨h, ?_, ?_⟩
    · refine simpMap_ext (fun m τ => ?_)
      refine nerveSimplex_ext (fun r => (nerve_obj_from_vert hn f τ r).symm) (fun r s hrs => ?_)
      have h1 := nerve_mor_from_edge hn f τ r s hrs
        (edgeInH0 (τ.1.fn r) (τ.1.fn s) (τ.1.mono r s hrs)) rfl
      have haux : ∀ {A₁ A₂ B₁ B₂ : E.Obj} (hA : A₁ = A₂) (hB : B₁ = B₂)
          (u₁ : E.Hom A₁ B₁) (v₁ : E.Hom A₂ B₂),
          homCast hA hB u₁ = v₁ → homCast hA.symm hB.symm v₁ = u₁ := by
        intro A₁ A₂ B₁ B₂ hA hB u₁ v₁ huv; subst hA; subst hB; exact huv.symm
      exact haux _ _ _ _ h1
    · refine simpMap_ext (fun m τ => ?_)
      have htop : (nerveMap p).app n σ = g.app n (simplexCat.id n) :=
        nerveSimplex_ext hobj_g (fun i j hij => h_edge_proj i j hij (edgeInH0 i j hij) rfl)
      calc (nerveMap p).app m ((nerve E).map τ σ)
        _ = (nerve C).map τ ((nerveMap p).app n σ) := rfl
        _ = (nerve C).map τ (g.app n (simplexCat.id n)) := by rw [htop]
        _ = g.app m τ := (g.nat τ (simplexCat.id n)).symm

private theorem infCocart_to_isCocart {E C : Cat} (p : Functor E C) {x y : E.Obj}
    (u : E.Hom x y) (hu : IsInfCocartEdge (nerveMap p) (morToEdge u)) :
    IsCocartesian p u := by
  intro z v h hcomm
  -- Existence via Λ^2_0 ↪ Δ^2
  let g2Simp : NerveSimplex C 2 :=
    { obj := fun | ⟨0, _⟩ => p.obj x | ⟨1, _⟩ => p.obj y | ⟨2, _⟩ => p.obj z
      mor := fun i j hij =>
        match i, j, hij with
        | ⟨0, _⟩, ⟨0, _⟩, _ => C.id (p.obj x)
        | ⟨0, _⟩, ⟨1, _⟩, _ => p.map u
        | ⟨0, _⟩, ⟨2, _⟩, _ => p.map v
        | ⟨1, _⟩, ⟨1, _⟩, _ => C.id (p.obj y)
        | ⟨1, _⟩, ⟨2, _⟩, _ => h
        | ⟨2, _⟩, ⟨2, _⟩, _ => C.id (p.obj z)
        | ⟨1, _⟩, ⟨0, _⟩, hlt => False.elim (by have := Fin.le_def.mp hlt; dsimp at this; omega)
        | ⟨2, _⟩, ⟨0, _⟩, hlt => False.elim (by have := Fin.le_def.mp hlt; dsimp at this; omega)
        | ⟨2, _⟩, ⟨1, _⟩, hlt => False.elim (by have := Fin.le_def.mp hlt; dsimp at this; omega)
      mor_id := fun i => by match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
      mor_comp := fun i j l hij hjl => by
        match i, j, l, hij, hjl with
        | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩, _, _ => exact C.id_comp _
        | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, _, _ => exact C.comp_id _
        | ⟨0, _⟩, ⟨0, _⟩, ⟨2, _⟩, _, _ => exact C.comp_id _
        | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩, _, _ => exact C.id_comp _
        | ⟨0, _⟩, ⟨1, _⟩, ⟨2, _⟩, _, _ => exact hcomm
        | ⟨0, _⟩, ⟨2, _⟩, ⟨2, _⟩, _, _ => exact C.id_comp _
        | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩, _, _ => exact C.id_comp _
        | ⟨1, _⟩, ⟨1, _⟩, ⟨2, _⟩, _, _ => exact C.comp_id _
        | ⟨1, _⟩, ⟨2, _⟩, ⟨2, _⟩, _, _ => exact C.id_comp _
        | ⟨2, _⟩, ⟨2, _⟩, ⟨2, _⟩, _, _ => exact C.id_comp _
        | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩, _, hlt => exact False.elim (by have := Fin.le_def.mp hlt; dsimp at this; omega)
        | ⟨0, _⟩, ⟨2, _⟩, ⟨0, _⟩, _, hlt => exact False.elim (by have := Fin.le_def.mp hlt; dsimp at this; omega)
        | ⟨0, _⟩, ⟨2, _⟩, ⟨1, _⟩, _, hlt => exact False.elim (by have := Fin.le_def.mp hlt; dsimp at this; omega)
        | ⟨1, _⟩, ⟨0, _⟩, _, hlt, _ => exact False.elim (by have := Fin.le_def.mp hlt; dsimp at this; omega)
        | ⟨1, _⟩, ⟨2, _⟩, ⟨0, _⟩, _, hlt => exact False.elim (by have := Fin.le_def.mp hlt; dsimp at this; omega)
        | ⟨1, _⟩, ⟨2, _⟩, ⟨1, _⟩, _, hlt => exact False.elim (by have := Fin.le_def.mp hlt; dsimp at this; omega)
        | ⟨2, _⟩, ⟨0, _⟩, _, hlt, _ => exact False.elim (by have := Fin.le_def.mp hlt; dsimp at this; omega)
        | ⟨2, _⟩, ⟨1, _⟩, _, hlt, _ => exact False.elim (by have := Fin.le_def.mp hlt; dsimp at this; omega)
        | ⟨2, _⟩, ⟨2, _⟩, ⟨0, _⟩, _, hlt => exact False.elim (by have := Fin.le_def.mp hlt; dsimp at this; omega)
        | ⟨2, _⟩, ⟨2, _⟩, ⟨1, _⟩, _, hlt => exact False.elim (by have := Fin.le_def.mp hlt; dsimp at this; omega) }
  let g2 : SimpMap (stdSimplex 2) (nerve C) :=
    { app := fun _ τ => (nerve C).map τ g2Simp, nat := fun _ _ => rfl }
  let f2Obj : Fin 3 → E.Obj | ⟨0, _⟩ => x | ⟨1, _⟩ => y | ⟨2, _⟩ => z
  let f2Edge : (a b : Fin 3) → a ≤ b → ¬ (a.1 = 1 ∧ b.1 = 2) → E.Hom (f2Obj a) (f2Obj b) :=
    fun a b hab h12 =>
      match a, b, hab, h12 with
      | ⟨0, _⟩, ⟨0, _⟩, _, _ => E.id x
      | ⟨0, _⟩, ⟨1, _⟩, _, _ => u
      | ⟨0, _⟩, ⟨2, _⟩, _, _ => v
      | ⟨1, _⟩, ⟨1, _⟩, _, _ => E.id y
      | ⟨2, _⟩, ⟨2, _⟩, _, _ => E.id z
      | ⟨1, _⟩, ⟨2, _⟩, _, h12 => False.elim (h12 ⟨rfl, rfl⟩)
      | ⟨1, _⟩, ⟨0, _⟩, hlt, _ => False.elim (by have := Fin.le_def.mp hlt; dsimp at this; omega)
      | ⟨2, _⟩, ⟨0, _⟩, hlt, _ => False.elim (by have := Fin.le_def.mp hlt; dsimp at this; omega)
      | ⟨2, _⟩, ⟨1, _⟩, hlt, _ => False.elim (by have := Fin.le_def.mp hlt; dsimp at this; omega)
  have hno12 : ∀ {m : Nat} (τ : (horn 2 ⟨0, by decide⟩).obj m) (r s : Fin (m + 1)),
      ¬ ((τ.1.fn r).1 = 1 ∧ (τ.1.fn s).1 = 2) := fun τ r s ⟨h1, h2⟩ => by
    rcases τ.2 with ⟨j, hjk, hj⟩
    have hj0 : j.1 ≠ 0 := fun h0 => hjk (Fin.ext h0)
    have hj1 : j.1 ≠ 1 := fun h1' => hj r (Fin.ext (h1.trans h1'.symm))
    have hj2 : j.1 ≠ 2 := fun h2' => hj s (Fin.ext (h2.trans h2'.symm))
    omega
  let f2 : SimpMap (horn 2 ⟨0, by decide⟩) (nerve E) :=
    { app := fun m τ =>
        { obj := fun r => f2Obj (τ.1.fn r)
          mor := fun r s hrs => f2Edge (τ.1.fn r) (τ.1.fn s) (τ.1.mono r s hrs) (hno12 τ r s)
          mor_id := fun r => by
            have haux : ∀ (a : Fin 3) (haa : a ≤ a) (h12 : ¬ (a.1 = 1 ∧ a.1 = 2)),
                f2Edge a a haa h12 = E.id (f2Obj a) := by
              intro a haa h12; match a with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
            exact haux (τ.1.fn r) _ _
          mor_comp := fun r s t hrs hst => by
            have haux : ∀ (a b c : Fin 3) (hab : a ≤ b) (hbc : b ≤ c)
                (h1 : ¬ (a.1 = 1 ∧ b.1 = 2)) (h2 : ¬ (b.1 = 1 ∧ c.1 = 2)) (h3 : ¬ (a.1 = 1 ∧ c.1 = 2)),
                E.comp (f2Edge b c hbc h2) (f2Edge a b hab h1) = f2Edge a c (Nat.le_trans hab hbc) h3 := by
              intro a b c hab hbc h1 h2 h3
              rcases a with ⟨av, ha⟩; rcases b with ⟨bv, hb⟩; rcases c with ⟨cv, hc⟩
              have hle1 : av ≤ bv := Fin.le_def.mp hab
              have hle2 : bv ≤ cv := Fin.le_def.mp hbc
              (rcases av with _ | _ | _ | _ <;> try omega) <;>
              (rcases bv with _ | _ | _ | _ <;> try omega) <;>
              (rcases cv with _ | _ | _ | _ <;>
                first | omega | exact E.id_comp _ | exact E.comp_id _ | exact False.elim (h1 ⟨rfl, rfl⟩) | exact False.elim (h2 ⟨rfl, rfl⟩))
            exact haux (τ.1.fn r) (τ.1.fn s) (τ.1.fn t) _ _ _ _ _ }
      nat := fun _ _ => rfl }
  have hfg2 : SimpMap.comp (nerveMap p) f2 = SimpMap.comp g2 (hornIncl 2 ⟨0, by decide⟩) := by
    refine simpMap_ext (fun m τ => ?_)
    refine nerveSimplex_ext (fun r => by
      dsimp only [SimpMap.comp, nerveMap, f2, g2, g2Simp, nerve, hornIncl]
      match τ.1.fn r with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl) (fun r s hrs => ?_)
    have hobj2 : ∀ a : Fin 3, p.obj (f2Obj a) = g2Simp.obj a := fun a => by
      match a with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
    have haux : ∀ (a b : Fin 3) (hab : a ≤ b) (h12 : ¬ (a.1 = 1 ∧ b.1 = 2)),
        homCast (hobj2 a) (hobj2 b) (p.map (f2Edge a b hab h12)) = g2Simp.mor a b hab := by
      intro a b hab h12
      rcases a with ⟨av, ha⟩; rcases b with ⟨bv, hb⟩
      have hle : av ≤ bv := Fin.le_def.mp hab
      rcases av with _ | _ | _ | _ <;> rcases bv with _ | _ | _ | _ <;>
        first | omega | rfl | exact p.map_id _ | exact False.elim (h12 ⟨rfl, rfl⟩)
    exact haux (τ.1.fn r) (τ.1.fn s) _ _
  have hf2_01 : f2.app 1 (edge01InHorn0 2 (by decide)) = morToEdge u := by
    refine nerveSimplex_ext (fun r => by match r with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl) (fun r s hrs => ?_)
    match r, s, hrs with
    | ⟨0, _⟩, ⟨0, _⟩, _ => rfl
    | ⟨0, _⟩, ⟨1, _⟩, _ => rfl
    | ⟨1, _⟩, ⟨1, _⟩, _ => rfl
    | ⟨1, _⟩, ⟨0, _⟩, hlt => exact False.elim (by have := Fin.le_def.mp hlt; dsimp at this; omega)
  obtain ⟨fill, hfill_f, hfill_g⟩ := hu 2 (by decide) f2 g2 hfg2 hf2_01
  let σ := fill.app 2 (simplexCat.id (2 : Nat))
  have hobj0 : σ.obj ⟨0, by decide⟩ = x := by
    have h1 := congrArg (fun φ => (φ.app 0 (vertInHorn ⟨0, by decide⟩ (by decide) ⟨0, by decide⟩)).obj ⟨0, by decide⟩) hfill_f
    have h2 := congrArg (fun σ' => σ'.obj ⟨0, by decide⟩) (fill.nat (vertHom 2 ⟨0, by decide⟩) (simplexCat.id (2 : Nat)))
    exact h2.symm.trans h1
  have hobj1 : σ.obj ⟨1, by decide⟩ = y := by
    have h1 := congrArg (fun φ => (φ.app 0 (vertInHorn ⟨0, by decide⟩ (by decide) ⟨1, by decide⟩)).obj ⟨0, by decide⟩) hfill_f
    have h2 := congrArg (fun σ' => σ'.obj ⟨0, by decide⟩) (fill.nat (vertHom 2 ⟨1, by decide⟩) (simplexCat.id (2 : Nat)))
    exact h2.symm.trans h1
  have hobj2 : σ.obj ⟨2, by decide⟩ = z := by
    have h1 := congrArg (fun φ => (φ.app 0 (vertInHorn ⟨0, by decide⟩ (by decide) ⟨2, by decide⟩)).obj ⟨0, by decide⟩) hfill_f
    have h2 := congrArg (fun σ' => σ'.obj ⟨0, by decide⟩) (fill.nat (vertHom 2 ⟨2, by decide⟩) (simplexCat.id (2 : Nat)))
    exact h2.symm.trans h1
  let w : E.Hom y z := homCast hobj1 hobj2 (σ.mor ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide))
  have hfill_edge : ∀ (a b : Fin 3) (hab : a ≤ b) (e : (horn 2 ⟨0, by decide⟩).obj 1),
      e.1 = edgeHom 2 a b hab →
      (nerve E).map (edgeHom 2 a b hab) σ = f2.app 1 e := fun a b hab e he => by
    rw [← he]
    exact (fill.nat e.1 (simplexCat.id (2 : Nat))).symm.trans (congrArg (fun φ => φ.app 1 e) hfill_f)
  have hσ01 : homCast hobj0 hobj1 (σ.mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) = u := by
    have h1 := hfill_edge ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (edge01InHorn0 2 (by decide))
      (simpHom_ext fun r => by match r with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
    rw [hf2_01] at h1
    have haux : ∀ (σ₁ σ₂ : NerveSimplex E 1) (h : σ₁ = σ₂)
        (h0 : σ₁.obj ⟨0, by decide⟩ = σ₂.obj ⟨0, by decide⟩)
        (h1' : σ₁.obj ⟨1, by decide⟩ = σ₂.obj ⟨1, by decide⟩),
        homCast h0 h1' (σ₁.mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) =
          σ₂.mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) := by
      intro σ₁ σ₂ h h0 h1'; subst h; rfl
    exact haux _ _ h1 hobj0 hobj1
  have hσ02 : homCast hobj0 hobj2 (σ.mor ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)) = v := by
    let e02 : (horn 2 ⟨0, by decide⟩).obj 1 :=
      ⟨edgeHom 2 ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide),
        ⟨⟨1, by decide⟩, by decide, fun i hi => by
          match i with
          | ⟨0, _⟩ => exact absurd (congrArg Fin.val hi) (by dsimp [edgeHom]; decide)
          | ⟨1, _⟩ => exact absurd (congrArg Fin.val hi) (by dsimp [edgeHom]; decide)⟩⟩
    have h1 := hfill_edge ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide) e02 rfl
    have haux : ∀ (σ₁ σ₂ : NerveSimplex E 1) (h : σ₁ = σ₂)
        (h0 : σ₁.obj ⟨0, by decide⟩ = σ₂.obj ⟨0, by decide⟩)
        (h1' : σ₁.obj ⟨1, by decide⟩ = σ₂.obj ⟨1, by decide⟩),
        homCast h0 h1' (σ₁.mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) =
          σ₂.mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) := by
      intro σ₁ σ₂ h h0 h1'; subst h; rfl
    exact haux _ _ h1 hobj0 hobj2
  have hpw : p.map w = h := by
    dsimp only [w]
    rw [functor_map_homCast p]
    have h1 : (nerveMap p).app 2 σ = g2Simp := congrArg (fun φ => φ.app 2 (simplexCat.id (2 : Nat))) hfill_g
    have haux : ∀ (σ₁ σ₂ : NerveSimplex C 2) (heq : σ₁ = σ₂)
        (h1' : σ₁.obj ⟨1, by decide⟩ = σ₂.obj ⟨1, by decide⟩)
        (h2' : σ₁.obj ⟨2, by decide⟩ = σ₂.obj ⟨2, by decide⟩),
        homCast h1' h2' (σ₁.mor ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)) =
          σ₂.mor ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) := by
      intro σ₁ σ₂ heq h1' h2'; subst heq; rfl
    exact haux _ _ h1 (congrArg p.obj hobj1) (congrArg p.obj hobj2)
  have hcw : E.comp w u = v := by
    dsimp only [w]
    rw [← hσ01, ← hσ02]
    have haux : ∀ {A₁ A₂ B₁ B₂ C₁ C₂ : E.Obj} (hA : A₁ = A₂) (hB : B₁ = B₂) (hC : C₁ = C₂)
        (m2 : E.Hom B₁ C₁) (m1 : E.Hom A₁ B₁),
        E.comp (homCast hB hC m2) (homCast hA hB m1) = homCast hA hC (E.comp m2 m1) := by
      intro A₁ A₂ B₁ B₂ C₁ C₂ hA hB hC m2 m1; subst hA; subst hB; subst hC; rfl
    rw [haux hobj0 hobj1 hobj2, σ.mor_comp]
  refine ⟨w, hpw, hcw, ?_⟩
  -- Uniqueness via Λ^3_0 ↪ Δ^3 on (x, y, y, z) with edges (u, u, v, id_y, w', w)
  intro w' hpw' hcw'
  let g3Obj : Fin 4 → C.Obj | ⟨0, _⟩ => p.obj x | ⟨1, _⟩ => p.obj y | ⟨2, _⟩ => p.obj y | ⟨3, _⟩ => p.obj z
  let g3Simp : NerveSimplex C 3 :=
    { obj := g3Obj
      mor := fun i j hij =>
        match i, j, hij with
        | ⟨0, _⟩, ⟨0, _⟩, _ => C.id (p.obj x)
        | ⟨0, _⟩, ⟨1, _⟩, _ => p.map u
        | ⟨0, _⟩, ⟨2, _⟩, _ => p.map u
        | ⟨0, _⟩, ⟨3, _⟩, _ => p.map v
        | ⟨1, _⟩, ⟨1, _⟩, _ => C.id (p.obj y)
        | ⟨1, _⟩, ⟨2, _⟩, _ => C.id (p.obj y)
        | ⟨1, _⟩, ⟨3, _⟩, _ => h
        | ⟨2, _⟩, ⟨2, _⟩, _ => C.id (p.obj y)
        | ⟨2, _⟩, ⟨3, _⟩, _ => h
        | ⟨3, _⟩, ⟨3, _⟩, _ => C.id (p.obj z)
        | ⟨1, _⟩, ⟨0, _⟩, hlt => False.elim (by have := Fin.le_def.mp hlt; dsimp at this; omega)
        | ⟨2, _⟩, ⟨0, _⟩, hlt => False.elim (by have := Fin.le_def.mp hlt; dsimp at this; omega)
        | ⟨2, _⟩, ⟨1, _⟩, hlt => False.elim (by have := Fin.le_def.mp hlt; dsimp at this; omega)
        | ⟨3, _⟩, ⟨0, _⟩, hlt => False.elim (by have := Fin.le_def.mp hlt; dsimp at this; omega)
        | ⟨3, _⟩, ⟨1, _⟩, hlt => False.elim (by have := Fin.le_def.mp hlt; dsimp at this; omega)
        | ⟨3, _⟩, ⟨2, _⟩, hlt => False.elim (by have := Fin.le_def.mp hlt; dsimp at this; omega)
      mor_id := fun i => by match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
      mor_comp := fun i j l hij hjl => by
        rcases i with ⟨iv, hi⟩; rcases j with ⟨jv, hj⟩; rcases l with ⟨lv, hl⟩
        have h1 : iv ≤ jv := Fin.le_def.mp hij
        have h2 : jv ≤ lv := Fin.le_def.mp hjl
        (rcases iv with _ | _ | _ | _ | _ <;> try omega) <;>
        (rcases jv with _ | _ | _ | _ | _ <;> try omega) <;>
        (rcases lv with _ | _ | _ | _ | _ <;>
          first | exact hcomm | exact C.id_comp _ | exact C.comp_id _ | omega) }
  let g3 : SimpMap (stdSimplex 3) (nerve C) :=
    { app := fun _ τ => (nerve C).map τ g3Simp, nat := fun _ _ => rfl }
  let f3Obj : Fin 4 → E.Obj | ⟨0, _⟩ => x | ⟨1, _⟩ => y | ⟨2, _⟩ => y | ⟨3, _⟩ => z
  let f3Edge : (a b : Fin 4) → a ≤ b → E.Hom (f3Obj a) (f3Obj b) := fun a b hab =>
    match a, b, hab with
    | ⟨0, _⟩, ⟨0, _⟩, _ => E.id x
    | ⟨0, _⟩, ⟨1, _⟩, _ => u
    | ⟨0, _⟩, ⟨2, _⟩, _ => u
    | ⟨0, _⟩, ⟨3, _⟩, _ => v
    | ⟨1, _⟩, ⟨1, _⟩, _ => E.id y
    | ⟨1, _⟩, ⟨2, _⟩, _ => E.id y
    | ⟨1, _⟩, ⟨3, _⟩, _ => w'
    | ⟨2, _⟩, ⟨2, _⟩, _ => E.id y
    | ⟨2, _⟩, ⟨3, _⟩, _ => w
    | ⟨3, _⟩, ⟨3, _⟩, _ => E.id z
    | ⟨1, _⟩, ⟨0, _⟩, hlt => False.elim (by have := Fin.le_def.mp hlt; dsimp at this; omega)
    | ⟨2, _⟩, ⟨0, _⟩, hlt => False.elim (by have := Fin.le_def.mp hlt; dsimp at this; omega)
    | ⟨2, _⟩, ⟨1, _⟩, hlt => False.elim (by have := Fin.le_def.mp hlt; dsimp at this; omega)
    | ⟨3, _⟩, ⟨0, _⟩, hlt => False.elim (by have := Fin.le_def.mp hlt; dsimp at this; omega)
    | ⟨3, _⟩, ⟨1, _⟩, hlt => False.elim (by have := Fin.le_def.mp hlt; dsimp at this; omega)
    | ⟨3, _⟩, ⟨2, _⟩, hlt => False.elim (by have := Fin.le_def.mp hlt; dsimp at this; omega)
  let f3 : SimpMap (horn 3 ⟨0, by decide⟩) (nerve E) :=
    { app := fun m τ =>
        { obj := fun r => f3Obj (τ.1.fn r)
          mor := fun r s hrs => f3Edge (τ.1.fn r) (τ.1.fn s) (τ.1.mono r s hrs)
          mor_id := fun r => by
            have haux : ∀ (a : Fin 4) (haa : a ≤ a), f3Edge a a haa = E.id (f3Obj a) := by
              intro a haa; match a with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
            exact haux (τ.1.fn r) _
          mor_comp := fun r s t hrs hst => by
            have hno123 : ¬ ((τ.1.fn r).1 = 1 ∧ (τ.1.fn s).1 = 2 ∧ (τ.1.fn t).1 = 3) := by
              intro ⟨h1', h2', h3'⟩
              rcases τ.2 with ⟨j, hjk, hj⟩
              have : j.1 ≠ 0 := fun h0 => hjk (Fin.ext h0)
              have : j.1 ≠ 1 := fun hj1 => hj r (Fin.ext (h1'.trans hj1.symm))
              have : j.1 ≠ 2 := fun hj2 => hj s (Fin.ext (h2'.trans hj2.symm))
              have : j.1 ≠ 3 := fun hj3 => hj t (Fin.ext (h3'.trans hj3.symm))
              omega
            have haux : ∀ (a b c : Fin 4) (hab : a ≤ b) (hbc : b ≤ c)
                (hno : ¬ (a.1 = 1 ∧ b.1 = 2 ∧ c.1 = 3)),
                E.comp (f3Edge b c hbc) (f3Edge a b hab) = f3Edge a c (Nat.le_trans hab hbc) := by
              intro a b c hab hbc hno
              rcases a with ⟨av, ha⟩; rcases b with ⟨bv, hb⟩; rcases c with ⟨cv, hc⟩
              have h1 : av ≤ bv := Fin.le_def.mp hab
              have h2 : bv ≤ cv := Fin.le_def.mp hbc
              (rcases av with _ | _ | _ | _ | _ <;> try omega) <;>
              (rcases bv with _ | _ | _ | _ | _ <;> try omega) <;>
              (rcases cv with _ | _ | _ | _ | _ <;>
                first | omega | exact E.id_comp _ | exact E.comp_id _ | exact hcw' | exact hcw | exact False.elim (hno ⟨rfl, rfl, rfl⟩))
            exact haux (τ.1.fn r) (τ.1.fn s) (τ.1.fn t) _ _ hno123 }
      nat := fun _ _ => rfl }
  have hfg3 : SimpMap.comp (nerveMap p) f3 = SimpMap.comp g3 (hornIncl 3 ⟨0, by decide⟩) := by
    refine simpMap_ext (fun m τ => ?_)
    refine nerveSimplex_ext (fun r => by
      dsimp only [SimpMap.comp, nerveMap, f3, g3, g3Simp, nerve, hornIncl]
      match τ.1.fn r with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl) (fun r s hrs => ?_)
    have hobj3 : ∀ a : Fin 4, p.obj (f3Obj a) = g3Simp.obj a := fun a => by
      match a with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
    have haux : ∀ (a b : Fin 4) (hab : a ≤ b),
        homCast (hobj3 a) (hobj3 b) (p.map (f3Edge a b hab)) = g3Simp.mor a b hab := by
      intro a b hab
      rcases a with ⟨av, ha⟩; rcases b with ⟨bv, hb⟩
      have h1 : av ≤ bv := Fin.le_def.mp hab
      rcases av with _ | _ | _ | _ | _ <;> rcases bv with _ | _ | _ | _ | _ <;>
        first | omega | rfl | exact p.map_id _ | exact hpw' | exact hpw
    exact haux (τ.1.fn r) (τ.1.fn s) _
  have hf3_01 : f3.app 1 (edge01InHorn0 3 (by decide)) = morToEdge u := by
    refine nerveSimplex_ext (fun r => by match r with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl) (fun r s hrs => ?_)
    match r, s, hrs with
    | ⟨0, _⟩, ⟨0, _⟩, _ => rfl
    | ⟨0, _⟩, ⟨1, _⟩, _ => rfl
    | ⟨1, _⟩, ⟨1, _⟩, _ => rfl
    | ⟨1, _⟩, ⟨0, _⟩, hlt => exact False.elim (by have := Fin.le_def.mp hlt; dsimp at this; omega)
  obtain ⟨fill3, hfill3_f, _⟩ := hu 3 (by decide) f3 g3 hfg3 hf3_01
  let σ3 := fill3.app 3 (simplexCat.id (3 : Nat))
  have h3obj : ∀ i : Fin 4, σ3.obj i = f3Obj i := fun i => by
    have h1 := congrArg (fun φ => (φ.app 0 (vertInHorn ⟨0, by decide⟩ (by decide) i)).obj ⟨0, by decide⟩) hfill3_f
    have h2 := congrArg (fun σ' => σ'.obj ⟨0, by decide⟩) (fill3.nat (vertHom 3 i) (simplexCat.id (3 : Nat)))
    exact h2.symm.trans h1
  have h3edge : ∀ (a b : Fin 4) (hab : a ≤ b) (j : Fin 4) (hj0 : j ≠ ⟨0, by decide⟩)
      (hja : a ≠ j) (hjb : b ≠ j),
      homCast (h3obj a) (h3obj b) (σ3.mor a b hab) = f3Edge a b hab := by
    intro a b hab j hj0 hja hjb
    let e : (horn 3 ⟨0, by decide⟩).obj 1 :=
      ⟨edgeHom 3 a b hab, ⟨j, hj0, fun i => by match i with | ⟨0, _⟩ => exact hja | ⟨1, _⟩ => exact hjb⟩⟩
    have h1 := congrArg (fun φ => φ.app 1 e) hfill3_f
    have h2 := fill3.nat e.1 (simplexCat.id (3 : Nat))
    have heq := h2.symm.trans h1
    have haux : ∀ (σ₁ σ₂ : NerveSimplex E 1) (h : σ₁ = σ₂)
        (h0 : σ₁.obj ⟨0, by decide⟩ = σ₂.obj ⟨0, by decide⟩)
        (h1' : σ₁.obj ⟨1, by decide⟩ = σ₂.obj ⟨1, by decide⟩),
        homCast h0 h1' (σ₁.mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) =
          σ₂.mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) := by
      intro σ₁ σ₂ h h0 h1'; subst h; rfl
    exact haux _ _ heq (h3obj a) (h3obj b)
  have h12 := h3edge ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) ⟨3, by decide⟩ (by decide) (by decide) (by decide)
  have h23 := h3edge ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide) ⟨1, by decide⟩ (by decide) (by decide) (by decide)
  have h13 := h3edge ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide) ⟨2, by decide⟩ (by decide) (by decide) (by decide)
  have hcomp3 := σ3.mor_comp ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide)
  have haux : ∀ {A₁ A₂ B₁ B₂ C₁ C₂ : E.Obj} (hA : A₁ = A₂) (hB : B₁ = B₂) (hC : C₁ = C₂)
      (m2 : E.Hom B₁ C₁) (m1 : E.Hom A₁ B₁) (m3 : E.Hom A₁ C₁),
      E.comp m2 m1 = m3 →
      E.comp (homCast hB hC m2) (homCast hA hB m1) = homCast hA hC m3 := by
    intro A₁ A₂ B₁ B₂ C₁ C₂ hA hB hC m2 m1 m3 hm; subst hA; subst hB; subst hC; exact hm
  have hfin := haux (h3obj ⟨1, by decide⟩) (h3obj ⟨2, by decide⟩) (h3obj ⟨3, by decide⟩) _ _ _ hcomp3
  rw [h23, h12, h13] at hfin
  dsimp only [f3Edge] at hfin
  rw [E.comp_id] at hfin
  exact hfin.symm

private theorem nerve_infCocartFib {E C : Cat} {p : Functor E C} (cf : ClovenCocartFib p) :
    IsInfCocartFib (nerveMap p) := by
  refine ⟨nerve_innerFib p, ?_⟩
  intro x s hxs
  let x0 : E.Obj := x.obj ⟨0, by decide⟩
  have hx0 : p.obj x0 = s.obj ⟨0, by decide⟩ :=
    (congrArg (fun σ => σ.obj ⟨0, by decide⟩) hxs).symm
  let f : C.Hom (p.obj x0) (s.obj ⟨1, by decide⟩) :=
    homCast hx0.symm rfl (s.mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide))
  let y := cf.liftObj x0 f
  let hy := cf.liftObj_proj x0 f
  let u := cf.liftMor x0 f
  refine ⟨morToEdge u, ?_, ?_, isCocart_to_infCocart p u (cf.liftMor_cocart x0 f)⟩
  · refine nerveSimplex_ext (fun r => by match r with | ⟨0, _⟩ => rfl) (fun r s' hrs => ?_)
    match r, s' with
    | ⟨0, _⟩, ⟨0, _⟩ => exact (x.mor_id ⟨0, by decide⟩).symm
  · refine nerveSimplex_ext
      (fun r => by match r with | ⟨0, _⟩ => exact hx0 | ⟨1, _⟩ => exact hy)
      (fun r s' hrs => ?_)
    match r, s', hrs with
    | ⟨0, _⟩, ⟨0, _⟩, _ =>
      dsimp only [nerveMap, morToEdge]
      rw [p.map_id, s.mor_id]
      have haux : ∀ (a b : C.Obj) (hab : a = b), homCast hab hab (C.id a) = C.id b := by
        intro a b hab; subst hab; rfl
      exact haux _ _ hx0
    | ⟨1, _⟩, ⟨1, _⟩, _ =>
      dsimp only [nerveMap, morToEdge]
      rw [p.map_id, s.mor_id]
      have haux : ∀ (a b : C.Obj) (hab : a = b), homCast hab hab (C.id a) = C.id b := by
        intro a b hab; subst hab; rfl
      exact haux _ _ hy
    | ⟨0, _⟩, ⟨1, _⟩, _ =>
      dsimp only [nerveMap, morToEdge]
      have hproj := cf.liftMor_proj x0 f
      have haux : ∀ (a₁ a₂ b₁ b₂ : C.Obj) (ha : a₁ = a₂) (hb : b₁ = b₂)
          (m : C.Hom a₁ b₁) (m' : C.Hom a₂ b₂),
          homCast rfl hb m = homCast ha.symm rfl m' → homCast ha hb m = m' := by
        intro a₁ a₂ b₁ b₂ ha hb m m' hm; subst ha; subst hb; exact hm
      exact haux _ _ _ _ hx0 hy (p.map u) (s.mor ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) hproj
    | ⟨1, _⟩, ⟨0, _⟩, hlt => exact False.elim (by have := Fin.le_def.mp hlt; dsimp at this; omega)

private theorem part3a_nerve_cocart (E C : Cat) (p : Functor E C) (cf : ClovenCocartFib p) :
    IsInfCocartFib (nerveMap p) ∧
    (∀ (x y : E.Obj) (u : E.Hom x y),
      IsInfCocartEdge (nerveMap p) (morToEdge u) ↔ IsCocartesian p u) ∧
    IsInfCocartFib (nerveMap (postcompFun (opCat simplexCat) p)) :=
  ⟨nerve_infCocartFib cf,
   fun _ _ u => ⟨infCocart_to_isCocart p u, isCocart_to_infCocart p u⟩,
   nerve_infCocartFib (postcompCloven (opCat simplexCat) cf)⟩

/-! ## Part 3b: Cocartesian Pushforward Preserves Fiberwise Simplicial Homotopies -/

private theorem simp_d0_s0 {C : Cat} (Y : Functor (opCat simplexCat) C) (n : Nat) :
    C.comp (Y.map (cofaceMap ⟨0, by omega⟩)) (Y.map (codegMap ⟨0, by omega⟩)) = C.id (Y.obj n) := by
  erw [← Y.map_comp]
  have hcomp : (opCat simplexCat).comp (cofaceMap ⟨0, by omega⟩) (codegMap ⟨0, by omega⟩) =
      (opCat simplexCat).id n := by
    exact simpHom_ext fun k => by
      dsimp only [opCat, simplexCat, codegMap, cofaceMap]
      have hk : ¬ (k.1 < 0) := by omega
      have hle : ¬ (k.1 + 1 ≤ 0) := by omega
      simp only [hk, hle, ↓reduceDIte]
      exact Fin.ext (by dsimp)
  erw [hcomp, Y.map_id]

private theorem simp_dn1_sn {C : Cat} (Y : Functor (opCat simplexCat) C) (n : Nat) :
    C.comp (Y.map (cofaceMap ⟨n + 1, by omega⟩)) (Y.map (codegMap ⟨n, by omega⟩)) = C.id (Y.obj n) := by
  erw [← Y.map_comp]
  have hcomp : (opCat simplexCat).comp (cofaceMap ⟨n + 1, by omega⟩) (codegMap ⟨n, by omega⟩) =
      (opCat simplexCat).id n := by
    exact simpHom_ext fun k => by
      dsimp only [opCat, simplexCat, codegMap, cofaceMap]
      have hk : k.1 < n + 1 := k.2
      have hle : k.1 ≤ n := by omega
      simp only [hk, hle, ↓reduceDIte]
  erw [hcomp, Y.map_id]

private theorem simp_d_s_lt {C : Cat} (Y : Functor (opCat simplexCat) C) (n : Nat)
    (i : Fin (n + 3)) (j : Fin (n + 2)) (hij : i.1 < j.1) :
    C.comp (Y.map (cofaceMap i)) (Y.map (codegMap j)) =
      C.comp (Y.map (codegMap ⟨j.1 - 1, by omega⟩)) (Y.map (cofaceMap ⟨i.1, by omega⟩)) := by
  erw [← Y.map_comp, ← Y.map_comp]
  congr 1; exact simpHom_ext fun k => by
    dsimp only [opCat, simplexCat, codegMap, cofaceMap]
    by_cases h1 : k.1 < i.1
    · have h2 : k.1 ≤ j.1 := by omega
      have h3 : k.1 ≤ j.1 - 1 := by omega
      simp only [h1, h2, h3, ↓reduceDIte]
    · by_cases h2 : k.1 + 1 ≤ j.1
      · have h3 : k.1 ≤ j.1 - 1 := by omega
        simp only [h1, h2, h3, ↓reduceDIte]
      · have h3 : ¬ (k.1 ≤ j.1 - 1) := by omega
        have h4 : ¬ (k.1 - 1 < i.1) := by omega
        simp only [h1, h2, h3, h4, ↓reduceDIte]
        exact Fin.ext (by dsimp; omega)

private theorem simp_d_s_eq {C : Cat} (Y : Functor (opCat simplexCat) C) (n : Nat) (j : Fin n) :
    C.comp (Y.map (@cofaceMap n ⟨j.1 + 1, by omega⟩)) (Y.map (@codegMap n ⟨j.1 + 1, by omega⟩)) =
      C.comp (Y.map (@cofaceMap n ⟨j.1 + 1, by omega⟩)) (Y.map (@codegMap n ⟨j.1, by omega⟩)) := by
  erw [← Y.map_comp, ← Y.map_comp]
  congr 1; exact simpHom_ext fun k => by
    dsimp only [opCat, simplexCat, codegMap, cofaceMap]
    by_cases h1 : k.1 < j.1 + 1
    · have h2 : k.1 ≤ j.1 + 1 := by omega
      have h3 : k.1 ≤ j.1 := by omega
      simp only [h1, h2, h3, ↓reduceDIte]
    · have h2 : ¬ (k.1 + 1 ≤ j.1 + 1) := by omega
      have h3 : ¬ (k.1 + 1 ≤ j.1) := by omega
      simp only [h1, h2, h3, ↓reduceDIte]

private theorem simp_d_s_gt {C : Cat} (Y : Functor (opCat simplexCat) C) (n : Nat)
    (i : Fin (n + 3)) (j : Fin (n + 2)) (hij : j.1 + 1 < i.1) :
    C.comp (Y.map (cofaceMap i)) (Y.map (codegMap j)) =
      C.comp (Y.map (codegMap ⟨j.1, by omega⟩)) (Y.map (cofaceMap ⟨i.1 - 1, by omega⟩)) := by
  erw [← Y.map_comp, ← Y.map_comp]
  congr 1; exact simpHom_ext fun k => by
    dsimp only [opCat, simplexCat, codegMap, cofaceMap]
    by_cases h1 : k.1 ≤ j.1
    · have h2 : k.1 < i.1 := by omega
      have h3 : k.1 < i.1 - 1 := by omega
      simp only [h1, h2, h3, ↓reduceDIte]
    · by_cases h2 : k.1 < i.1
      · have h3 : k.1 - 1 < i.1 - 1 := by omega
        simp only [h1, h2, h3, ↓reduceDIte]
      · have h3 : ¬ (k.1 - 1 < i.1 - 1) := by omega
        have h4 : ¬ (k.1 + 1 ≤ j.1) := by omega
        simp only [h1, h2, h3, h4, ↓reduceDIte]
        exact Fin.ext (by dsimp; omega)

private theorem simp_s_s_le {C : Cat} (Y : Functor (opCat simplexCat) C) (n : Nat)
    (i : Fin (n + 2)) (j : Fin (n + 1)) (hij : i.1 ≤ j.1) :
    C.comp (Y.map (codegMap i)) (Y.map (codegMap j)) =
      C.comp (Y.map (codegMap ⟨j.1 + 1, by omega⟩)) (Y.map (codegMap ⟨i.1, by omega⟩)) := by
  erw [← Y.map_comp, ← Y.map_comp]
  congr 1; exact simpHom_ext fun k => by
    dsimp only [opCat, simplexCat, codegMap]
    by_cases h1 : k.1 ≤ i.1
    · have h2 : k.1 ≤ j.1 := by omega
      have h3 : k.1 ≤ j.1 + 1 := by omega
      simp only [h1, h2, h3, ↓reduceDIte]
    · by_cases h2 : k.1 - 1 ≤ j.1
      · have h3 : k.1 ≤ j.1 + 1 := by omega
        simp only [h1, h2, h3, ↓reduceDIte]
      · have h3 : ¬ (k.1 ≤ j.1 + 1) := by omega
        have h4 : ¬ (k.1 - 1 ≤ i.1) := by omega
        simp only [h1, h2, h3, h4, ↓reduceDIte]

private theorem simp_s_s_gt {C : Cat} (Y : Functor (opCat simplexCat) C) (n : Nat)
    (i : Fin (n + 2)) (j : Fin (n + 1)) (hij : j.1 < i.1) :
    C.comp (Y.map (codegMap i)) (Y.map (codegMap j)) =
      C.comp (Y.map (codegMap ⟨j.1, by omega⟩)) (Y.map (codegMap ⟨i.1 - 1, by omega⟩)) := by
  erw [← Y.map_comp, ← Y.map_comp]
  congr 1; exact simpHom_ext fun k => by
    dsimp only [opCat, simplexCat, codegMap]
    by_cases h1 : k.1 ≤ j.1
    · have h2 : k.1 ≤ i.1 := by omega
      have h3 : k.1 ≤ i.1 - 1 := by omega
      simp only [h1, h2, h3, ↓reduceDIte]
    · by_cases h2 : k.1 ≤ i.1
      · have h3 : k.1 - 1 ≤ i.1 - 1 := by omega
        simp only [h1, h2, h3, ↓reduceDIte]
      · have h3 : ¬ (k.1 - 1 ≤ i.1 - 1) := by omega
        have h4 : ¬ (k.1 - 1 ≤ j.1) := by omega
        simp only [h1, h2, h3, h4, ↓reduceDIte]

private theorem part3b_homotopy_pushforward (E C : Cat) (p : Functor E C) (cf : ClovenCocartFib p)
    (X Y : Functor (opCat simplexCat) C) (α : NatTrans X Y)
    (E₁ E₂ : Functor (opCat simplexCat) E)
    (hE₁ : Functor.comp p E₁ = X) (hE₂ : Functor.comp p E₂ = X)
    (u v : NatTrans E₁ E₂)
    (hH : Nonempty (FiberSimpHomotopy p hE₁ hE₂ u v)) :
    ∃ (F₁ F₂ : (SimpObjCat E).Obj)
      (hF₁ : Functor.comp p F₁ = Y) (hF₂ : Functor.comp p F₂ = Y)
      (l₁ : (SimpObjCat E).Hom E₁ F₁) (l₂ : (SimpObjCat E).Hom E₂ F₂)
      (u' v' : (SimpObjCat E).Hom F₁ F₂),
      IsCocartesian (postcompFun (opCat simplexCat) p) l₁ ∧
      IsCocartesian (postcompFun (opCat simplexCat) p) l₂ ∧
      homCast hE₁ hF₁ ((postcompFun (opCat simplexCat) p).map l₁) = α ∧
      homCast hE₂ hF₂ ((postcompFun (opCat simplexCat) p).map l₂) = α ∧
      (SimpObjCat E).comp u' l₁ = (SimpObjCat E).comp l₂ u ∧
      (SimpObjCat E).comp v' l₁ = (SimpObjCat E).comp l₂ v ∧
      Nonempty (FiberSimpHomotopy p hF₁ hF₂ u' v') := by
  rcases hH with ⟨H⟩
  let pcf := postcompCloven (opCat simplexCat) cf
  let α₁ : (SimpObjCat C).Hom (Functor.comp p E₁) Y := homCast hE₁.symm rfl α
  let α₂ : (SimpObjCat C).Hom (Functor.comp p E₂) Y := homCast hE₂.symm rfl α
  let F₁ : Functor (opCat simplexCat) E := pcf.liftObj E₁ α₁
  let F₂ : Functor (opCat simplexCat) E := pcf.liftObj E₂ α₂
  let hF₁ : Functor.comp p F₁ = Y := pcf.liftObj_proj E₁ α₁
  let hF₂ : Functor.comp p F₂ = Y := pcf.liftObj_proj E₂ α₂
  let l₁ : NatTrans E₁ F₁ := pcf.liftMor E₁ α₁
  let l₂ : NatTrans E₂ F₂ := pcf.liftMor E₂ α₂
  have hl₁_cocart : IsCocartesian (postcompFun (opCat simplexCat) p) l₁ := pcf.liftMor_cocart E₁ α₁
  have hl₂_cocart : IsCocartesian (postcompFun (opCat simplexCat) p) l₂ := pcf.liftMor_cocart E₂ α₂
  have hl₁_proj : homCast hE₁ hF₁ ((postcompFun (opCat simplexCat) p).map l₁) = α := by
    have h1 := pcf.liftMor_proj E₁ α₁
    dsimp only [α₁] at h1
    have haux : ∀ {A₁ A₂ B₁ B₂ : (SimpObjCat C).Obj} (hA : A₁ = A₂) (hB : B₁ = B₂)
        (f : (SimpObjCat C).Hom A₁ B₁) (g : (SimpObjCat C).Hom A₂ B₂),
        homCast rfl hB f = homCast hA.symm rfl g → homCast hA hB f = g := by
      intro A₁ A₂ B₁ B₂ hA hB f g hf; subst hA; subst hB; exact hf
    exact haux hE₁ hF₁ _ α h1
  have hl₂_proj : homCast hE₂ hF₂ ((postcompFun (opCat simplexCat) p).map l₂) = α := by
    have h1 := pcf.liftMor_proj E₂ α₂
    dsimp only [α₂] at h1
    have haux : ∀ {A₁ A₂ B₁ B₂ : (SimpObjCat C).Obj} (hA : A₁ = A₂) (hB : B₁ = B₂)
        (f : (SimpObjCat C).Hom A₁ B₁) (g : (SimpObjCat C).Hom A₂ B₂),
        homCast rfl hB f = homCast hA.symm rfl g → homCast hA hB f = g := by
      intro A₁ A₂ B₁ B₂ hA hB f g hf; subst hA; subst hB; exact hf
    exact haux hE₂ hF₂ _ α h1
  -- Show u and v lie over id_X
  have hu_proj : homCast hE₁ hE₂ ((postcompFun (opCat simplexCat) p).map u) = (SimpObjCat C).id X := by
    have haux : ∀ (A B : (SimpObjCat C).Obj) (hA : A = X) (hB : B = X) (η : (SimpObjCat C).Hom A B),
        (∀ (n : Nat), homCast (congrArg (fun K => K.obj n) hA) (congrArg (fun K => K.obj n) hB) (η.app n) = C.id (X.obj n)) →
        homCast hA hB η = (SimpObjCat C).id X := by
      intro A B hA hB η hall; subst hA; subst hB; exact natTrans_ext hall
    refine haux _ _ hE₁ hE₂ _ (fun n => ?_)
    have hd0 := H.d0_h0 n
    dsimp only [postcompFun, Functor.comp]
    rw [← hd0, p.map_comp]
    have haux2 : ∀ {A₁ A₂ B₁ B₂ C₁ C₂ : C.Obj} (hA : A₁ = A₂) (hB : B₁ = B₂) (hC : C₁ = C₂)
        (m2 : C.Hom B₁ C₁) (m1 : C.Hom A₁ B₁),
        homCast hA hC (C.comp m2 m1) = C.comp (homCast hB hC m2) (homCast hA hB m1) := by
      intro A₁ A₂ B₁ B₂ C₁ C₂ hA hB hC m2 m1; subst hA; subst hB; subst hC; rfl
    refine (haux2 (congrArg (fun (K : Functor (opCat simplexCat) C) => K.obj n) hE₁)
                  (congrArg (fun (K : Functor (opCat simplexCat) C) => K.obj (n + 1)) hE₂)
                  (congrArg (fun (K : Functor (opCat simplexCat) C) => K.obj n) hE₂) _ _).trans ?_
    erw [H.proj n ⟨0, by omega⟩]
    have hd_proj : homCast (congrArg (fun K => K.obj (n + 1)) hE₂) (congrArg (fun K => K.obj n) hE₂)
        (p.map (E₂.map (cofaceMap ⟨0, by omega⟩))) = X.map (cofaceMap ⟨0, by omega⟩) := by
      have haux3 : ∀ (K₁ K₂ : (SimpObjCat C).Obj) (hK : K₁ = K₂),
          homCast (congrArg (fun K => K.obj (n + 1)) hK) (congrArg (fun K => K.obj n) hK)
            (K₁.map (cofaceMap ⟨0, by omega⟩)) = K₂.map (cofaceMap ⟨0, by omega⟩) := by
        intro K₁ K₂ hK; subst hK; rfl
      exact haux3 (Functor.comp p E₂) X hE₂
    rw [hd_proj]
    exact simp_d0_s0 X n
  have hv_proj : homCast hE₁ hE₂ ((postcompFun (opCat simplexCat) p).map v) = (SimpObjCat C).id X := by
    have haux : ∀ (A B : (SimpObjCat C).Obj) (hA : A = X) (hB : B = X) (η : (SimpObjCat C).Hom A B),
        (∀ (n : Nat), homCast (congrArg (fun K => K.obj n) hA) (congrArg (fun K => K.obj n) hB) (η.app n) = C.id (X.obj n)) →
        homCast hA hB η = (SimpObjCat C).id X := by
      intro A B hA hB η hall; subst hA; subst hB; exact natTrans_ext hall
    refine haux _ _ hE₁ hE₂ _ (fun n => ?_)
    have hdn := H.dn1_hn n
    dsimp only [postcompFun, Functor.comp]
    rw [← hdn, p.map_comp]
    have haux2 : ∀ {A₁ A₂ B₁ B₂ C₁ C₂ : C.Obj} (hA : A₁ = A₂) (hB : B₁ = B₂) (hC : C₁ = C₂)
        (m2 : C.Hom B₁ C₁) (m1 : C.Hom A₁ B₁),
        homCast hA hC (C.comp m2 m1) = C.comp (homCast hB hC m2) (homCast hA hB m1) := by
      intro A₁ A₂ B₁ B₂ C₁ C₂ hA hB hC m2 m1; subst hA; subst hB; subst hC; rfl
    refine (haux2 (congrArg (fun (K : Functor (opCat simplexCat) C) => K.obj n) hE₁)
                  (congrArg (fun (K : Functor (opCat simplexCat) C) => K.obj (n + 1)) hE₂)
                  (congrArg (fun (K : Functor (opCat simplexCat) C) => K.obj n) hE₂) _ _).trans ?_
    erw [H.proj n ⟨n, by omega⟩]
    have hd_proj : homCast (congrArg (fun K => K.obj (n + 1)) hE₂) (congrArg (fun K => K.obj n) hE₂)
        (p.map (E₂.map (cofaceMap ⟨n + 1, by omega⟩))) = X.map (cofaceMap ⟨n + 1, by omega⟩) := by
      have haux3 : ∀ (K₁ K₂ : (SimpObjCat C).Obj) (hK : K₁ = K₂),
          homCast (congrArg (fun K => K.obj (n + 1)) hK) (congrArg (fun K => K.obj n) hK)
            (K₁.map (cofaceMap ⟨n + 1, by omega⟩)) = K₂.map (cofaceMap ⟨n + 1, by omega⟩) := by
        intro K₁ K₂ hK; subst hK; rfl
      exact haux3 (Functor.comp p E₂) X hE₂
    rw [hd_proj]
    exact simp_dn1_sn X n
  let idY : (SimpObjCat C).Hom (Functor.comp p F₁) (Functor.comp p F₂) :=
    homCast hF₁.symm hF₂.symm ((SimpObjCat C).id Y)
  have hu_comm : (SimpObjCat C).comp idY ((postcompFun (opCat simplexCat) p).map l₁) =
      (postcompFun (opCat simplexCat) p).map ((SimpObjCat E).comp l₂ u) := by
    erw [(postcompFun (opCat simplexCat) p).map_comp]
    have haux : ∀ {A₁ A₂ B₁ B₂ : (SimpObjCat C).Obj}
        (hA₁ : A₁ = X) (hA₂ : A₂ = X) (hB₁ : B₁ = Y) (hB₂ : B₂ = Y)
        (m1 : (SimpObjCat C).Hom A₁ B₁) (m2 : (SimpObjCat C).Hom A₂ B₂)
        (mu : (SimpObjCat C).Hom A₁ A₂),
        homCast hA₁ hB₁ m1 = α → homCast hA₂ hB₂ m2 = α →
        homCast hA₁ hA₂ mu = (SimpObjCat C).id X →
        (SimpObjCat C).comp (homCast hB₁.symm hB₂.symm ((SimpObjCat C).id Y)) m1 =
          (SimpObjCat C).comp m2 mu := by
      intro A₁ A₂ B₁ B₂ hA₁ hA₂ hB₁ hB₂ m1 m2 mu h1 h2 h3
      subst hA₁; subst hA₂; subst hB₁; subst hB₂
      dsimp only [homCast] at h1 h2 h3 ⊢
      erw [h1, h2, h3, (SimpObjCat C).id_comp, (SimpObjCat C).comp_id]
    exact haux hE₁ hE₂ hF₁ hF₂ _ _ _ hl₁_proj hl₂_proj hu_proj
  have hv_comm : (SimpObjCat C).comp idY ((postcompFun (opCat simplexCat) p).map l₁) =
      (postcompFun (opCat simplexCat) p).map ((SimpObjCat E).comp l₂ v) := by
    erw [(postcompFun (opCat simplexCat) p).map_comp]
    have haux : ∀ {A₁ A₂ B₁ B₂ : (SimpObjCat C).Obj}
        (hA₁ : A₁ = X) (hA₂ : A₂ = X) (hB₁ : B₁ = Y) (hB₂ : B₂ = Y)
        (m1 : (SimpObjCat C).Hom A₁ B₁) (m2 : (SimpObjCat C).Hom A₂ B₂)
        (mv : (SimpObjCat C).Hom A₁ A₂),
        homCast hA₁ hB₁ m1 = α → homCast hA₂ hB₂ m2 = α →
        homCast hA₁ hA₂ mv = (SimpObjCat C).id X →
        (SimpObjCat C).comp (homCast hB₁.symm hB₂.symm ((SimpObjCat C).id Y)) m1 =
          (SimpObjCat C).comp m2 mv := by
      intro A₁ A₂ B₁ B₂ hA₁ hA₂ hB₁ hB₂ m1 m2 mv h1 h2 h3
      subst hA₁; subst hA₂; subst hB₁; subst hB₂
      dsimp only [homCast] at h1 h2 h3 ⊢
      erw [h1, h2, h3, (SimpObjCat C).id_comp, (SimpObjCat C).comp_id]
    exact haux hE₁ hE₂ hF₁ hF₂ _ _ _ hl₁_proj hl₂_proj hv_proj
  let u' : NatTrans F₁ F₂ := cocartFactor hl₁_cocart ((SimpObjCat E).comp l₂ u) idY hu_comm
  let v' : NatTrans F₁ F₂ := cocartFactor hl₁_cocart ((SimpObjCat E).comp l₂ v) idY hv_comm
  -- Levelwise helper lemmas
  have hl1_comp_cocart : ∀ n : Nat, IsCocartesian p (l₁.app n) :=
    fun n => cf.liftMor_cocart (E₁.obj n) (α₁.app n)
  have hl1_n_proj : ∀ n : Nat,
      homCast (congrArg (fun K => K.obj n) hE₁) (congrArg (fun K => K.obj n) hF₁) (p.map (l₁.app n)) =
        α.app n := fun n => by
    have haux : ∀ (A B : (SimpObjCat C).Obj) (hA : A = X) (hB : B = Y) (η : (SimpObjCat C).Hom A B),
        homCast hA hB η = α →
        homCast (congrArg (fun K => K.obj n) hA) (congrArg (fun K => K.obj n) hB) (η.app n) = α.app n := by
      intro A B hA hB η hη; subst hA; subst hB; exact congrArg (fun t => t.app n) hη
    exact haux _ _ hE₁ hF₁ _ hl₁_proj
  have hl2_n_proj : ∀ n : Nat,
      homCast (congrArg (fun K => K.obj n) hE₂) (congrArg (fun K => K.obj n) hF₂) (p.map (l₂.app n)) =
        α.app n := fun n => by
    have haux : ∀ (A B : (SimpObjCat C).Obj) (hA : A = X) (hB : B = Y) (η : (SimpObjCat C).Hom A B),
        homCast hA hB η = α →
        homCast (congrArg (fun K => K.obj n) hA) (congrArg (fun K => K.obj n) hB) (η.app n) = α.app n := by
      intro A B hA hB η hη; subst hA; subst hB; exact congrArg (fun t => t.app n) hη
    exact haux _ _ hE₂ hF₂ _ hl₂_proj
  have hF_map_proj : ∀ (G : Functor (opCat simplexCat) E) (Z : Functor (opCat simplexCat) C) (hG : Functor.comp p G = Z)
      {a b : Nat} (φ : (opCat simplexCat).Hom a b),
      homCast (congrArg (fun K => K.obj a) hG) (congrArg (fun K => K.obj b) hG) (p.map (G.map φ)) =
        Z.map φ := fun G Z hG {a b} φ => by
    have haux : ∀ (K₁ K₂ : (SimpObjCat C).Obj) (hK : K₁ = K₂),
        homCast (congrArg (fun K => K.obj a) hK) (congrArg (fun K => K.obj b) hK) (K₁.map φ) = K₂.map φ := by
      intro K₁ K₂ hK; subst hK; rfl
    exact haux (Functor.comp p G) Z hG
  -- Construct pushed-forward homotopy h' n i : F₁.obj n → F₂.obj (n + 1)
  have h'_comm : ∀ (n : Nat) (i : Fin (n + 1)),
      C.comp
        (homCast (congrArg (fun K => K.obj n) hF₁).symm
                 (congrArg (fun K => K.obj (n + 1)) hF₂).symm (Y.map (codegMap i)))
        (p.map (l₁.app n)) =
      p.map (E.comp (l₂.app (n + 1)) (H.h n i)) := fun n i => by
    rw [p.map_comp]
    have haux : ∀ {A₁ A₂ B₁ B₂ C₁ C₂ D₁ D₂ : C.Obj}
        (hA : A₁ = A₂) (hB : B₁ = B₂) (hC : C₁ = C₂) (hD : D₁ = D₂)
        (sY : C.Hom B₂ D₂) (m1 : C.Hom A₁ B₁) (m2 : C.Hom C₁ D₁) (mh : C.Hom A₁ C₁),
        C.comp sY (homCast hA hB m1) = C.comp (homCast hC hD m2) (homCast hA hC mh) →
        C.comp (homCast hB.symm hD.symm sY) m1 = C.comp m2 mh := by
      intro A₁ A₂ B₁ B₂ C₁ C₂ D₁ D₂ hA hB hC hD sY m1 m2 mh hm
      subst hA; subst hB; subst hC; subst hD; exact hm
    refine haux (congrArg (fun (K : Functor (opCat simplexCat) C) => K.obj n) hE₁)
      (congrArg (fun (K : Functor (opCat simplexCat) C) => K.obj n) hF₁)
      (congrArg (fun (K : Functor (opCat simplexCat) C) => K.obj (n + 1)) hE₂)
      (congrArg (fun (K : Functor (opCat simplexCat) C) => K.obj (n + 1)) hF₂)
      (Y.map (codegMap i)) (p.map (l₁.app n)) (p.map (l₂.app (n + 1)))
      (p.map (H.h n i) : C.Hom ((Functor.comp p E₁).obj n) ((Functor.comp p E₂).obj (n + 1))) ?_
    erw [hl1_n_proj n, hl2_n_proj (n + 1), H.proj n i]
    exact α.naturality (codegMap i)
  let h' : (n : Nat) → (i : Fin (n + 1)) → E.Hom (F₁.obj n) (F₂.obj (n + 1)) := fun n i =>
    cocartFactor (hl1_comp_cocart n) (E.comp (l₂.app (n + 1)) (H.h n i))
      (homCast (congrArg (fun K => K.obj n) hF₁).symm
               (congrArg (fun K => K.obj (n + 1)) hF₂).symm (Y.map (codegMap i)))
      (h'_comm n i)
  have h'_proj_raw : ∀ (n : Nat) (i : Fin (n + 1)),
      p.map (h' n i) =
        homCast (congrArg (fun (K : Functor (opCat simplexCat) C) => K.obj n) hF₁).symm
                (congrArg (fun (K : Functor (opCat simplexCat) C) => K.obj (n + 1)) hF₂).symm
                (Y.map (codegMap i)) :=
    fun n i => cocartFactor_proj _ _ _ _
  have h'_proj : ∀ n i,
      homCast (congrArg (fun K => K.obj n) hF₁) (congrArg (fun K => K.obj (n + 1)) hF₂)
        (p.map (h' n i)) = Y.map (codegMap i) := fun n i => by
    erw [h'_proj_raw n i, homCast_trans]; rfl
  have h'_comp_l1 : ∀ n i, E.comp (h' n i) (l₁.app n) = E.comp (l₂.app (n + 1)) (H.h n i) :=
    fun n i => cocartFactor_comp _ _ _ _
  -- Helper: to show two morphisms m₁ m₂ : F₁.obj a → F₂.obj b are equal, check precomp with l₁.app a & proj
  have h_uniq : ∀ {a b : Nat} (m₁ m₂ : E.Hom (F₁.obj a) (F₂.obj b)),
      homCast (congrArg (fun K => K.obj a) hF₁) (congrArg (fun K => K.obj b) hF₂) (p.map m₁) =
      homCast (congrArg (fun K => K.obj a) hF₁) (congrArg (fun K => K.obj b) hF₂) (p.map m₂) →
      E.comp m₁ (l₁.app a) = E.comp m₂ (l₁.app a) →
      m₁ = m₂ := by
    intro a b m₁ m₂ hp hc
    have hp' : p.map m₁ = p.map m₂ := by
      have haux : ∀ {A₁ A₂ B₁ B₂ : C.Obj} (hA : A₁ = A₂) (hB : B₁ = B₂) (x₁ x₂ : C.Hom A₁ B₁),
          homCast hA hB x₁ = homCast hA hB x₂ → x₁ = x₂ := by
        intro A₁ A₂ B₁ B₂ hA hB x₁ x₂ hx; subst hA; subst hB; exact hx
      exact haux _ _ _ _ hp
    have hu1 := cocartFactor_unique (hl1_comp_cocart a) (E.comp m₂ (l₁.app a)) (p.map m₂)
      (p.map_comp m₂ (l₁.app a)).symm m₁ hp' hc
    have hu2 := cocartFactor_unique (hl1_comp_cocart a) (E.comp m₂ (l₁.app a)) (p.map m₂)
      (p.map_comp m₂ (l₁.app a)).symm m₂ rfl rfl
    exact hu1.trans hu2.symm
  have hcast_comp : ∀ {A₁ A₂ B₁ B₂ C₁ C₂ : C.Obj} (hA : A₁ = A₂) (hB : B₁ = B₂) (hC : C₁ = C₂)
      (m2 : C.Hom B₁ C₁) (m1 : C.Hom A₁ B₁),
      homCast hA hC (C.comp m2 m1) = C.comp (homCast hB hC m2) (homCast hA hB m1) := by
    intro A₁ A₂ B₁ B₂ C₁ C₂ hA hB hC m2 m1; subst hA; subst hB; subst hC; rfl
  have hu'_n_proj : ∀ n,
      homCast (congrArg (fun K => K.obj n) hF₁) (congrArg (fun K => K.obj n) hF₂) (p.map (u'.app n)) =
        C.id (Y.obj n) := fun n => by
    have hp := cocartFactor_proj hl₁_cocart ((SimpObjCat E).comp l₂ u) idY hu_comm
    have haux : ∀ (A B : (SimpObjCat C).Obj) (hA : A = Y) (hB : B = Y) (η : (SimpObjCat C).Hom A B),
        η = homCast hA.symm hB.symm ((SimpObjCat C).id Y) →
        homCast (congrArg (fun K => K.obj n) hA) (congrArg (fun K => K.obj n) hB) (η.app n) = C.id (Y.obj n) := by
      intro A B hA hB η hη; subst hA; subst hB; rw [hη]; rfl
    exact haux _ _ hF₁ hF₂ ((postcompFun (opCat simplexCat) p).map u') hp
  have hv'_n_proj : ∀ n,
      homCast (congrArg (fun K => K.obj n) hF₁) (congrArg (fun K => K.obj n) hF₂) (p.map (v'.app n)) =
        C.id (Y.obj n) := fun n => by
    have hp := cocartFactor_proj hl₁_cocart ((SimpObjCat E).comp l₂ v) idY hv_comm
    have haux : ∀ (A B : (SimpObjCat C).Obj) (hA : A = Y) (hB : B = Y) (η : (SimpObjCat C).Hom A B),
        η = homCast hA.symm hB.symm ((SimpObjCat C).id Y) →
        homCast (congrArg (fun K => K.obj n) hA) (congrArg (fun K => K.obj n) hB) (η.app n) = C.id (Y.obj n) := by
      intro A B hA hB η hη; subst hA; subst hB; rw [hη]; rfl
    exact haux _ _ hF₁ hF₂ ((postcompFun (opCat simplexCat) p).map v') hp
  have hu'_comp : (SimpObjCat E).comp u' l₁ = (SimpObjCat E).comp l₂ u :=
    cocartFactor_comp hl₁_cocart ((SimpObjCat E).comp l₂ u) idY hu_comm
  have hv'_comp : (SimpObjCat E).comp v' l₁ = (SimpObjCat E).comp l₂ v :=
    cocartFactor_comp hl₁_cocart ((SimpObjCat E).comp l₂ v) idY hv_comm
  let H' : FiberSimpHomotopy p hF₁ hF₂ u' v' :=
    { h := h'
      proj := h'_proj
      d0_h0 := fun n => by
        apply h_uniq
        · rw [p.map_comp]
          refine (hcast_comp _ (congrArg (fun (K : Functor (opCat simplexCat) C) => K.obj (n + 1)) hF₂) _ _ _).trans ?_
          erw [hF_map_proj F₂ Y hF₂, h'_proj, hu'_n_proj]
          exact simp_d0_s0 Y n
        · erw [E.assoc, h'_comp_l1, ← E.assoc, l₂.naturality, E.assoc, H.d0_h0 n]
          exact (congrArg (fun t => t.app n) hu'_comp).symm
      dn1_hn := fun n => by
        apply h_uniq
        · rw [p.map_comp]
          refine (hcast_comp _ (congrArg (fun (K : Functor (opCat simplexCat) C) => K.obj (n + 1)) hF₂) _ _ _).trans ?_
          erw [hF_map_proj F₂ Y hF₂, h'_proj, hv'_n_proj]
          exact simp_dn1_sn Y n
        · erw [E.assoc, h'_comp_l1, ← E.assoc, l₂.naturality, E.assoc, H.dn1_hn n]
          exact (congrArg (fun t => t.app n) hv'_comp).symm
      d_h_lt := fun n i j hij => by
        apply h_uniq
        · rw [p.map_comp, p.map_comp]
          refine (hcast_comp _ (congrArg (fun (K : Functor (opCat simplexCat) C) => K.obj (n + 2)) hF₂) _ _ _).trans ?_
          refine Eq.trans ?_ (hcast_comp _ (congrArg (fun (K : Functor (opCat simplexCat) C) => K.obj n) hF₁) _ _ _).symm
          erw [hF_map_proj F₂ Y hF₂, h'_proj, h'_proj, hF_map_proj F₁ Y hF₁]
          exact simp_d_s_lt Y n i j hij
        · erw [E.assoc, h'_comp_l1, ← E.assoc, l₂.naturality, E.assoc, H.d_h_lt n i j hij,
               ← E.assoc, ← h'_comp_l1, E.assoc, ← l₁.naturality, ← E.assoc]
      d_h_eq := fun n j => by
        apply h_uniq
        · rw [p.map_comp, p.map_comp]
          refine (hcast_comp _ (congrArg (fun (K : Functor (opCat simplexCat) C) => K.obj (n + 1)) hF₂) _ _ _).trans ?_
          refine Eq.trans ?_ (hcast_comp _ (congrArg (fun (K : Functor (opCat simplexCat) C) => K.obj (n + 1)) hF₂) _ _ _).symm
          erw [hF_map_proj F₂ Y hF₂, h'_proj, h'_proj]
          exact simp_d_s_eq Y n j
        · erw [E.assoc, h'_comp_l1, ← E.assoc, l₂.naturality, E.assoc, H.d_h_eq n j,
               ← E.assoc, ← l₂.naturality, E.assoc, ← h'_comp_l1, ← E.assoc]
      d_h_gt := fun n i j hij => by
        apply h_uniq
        · rw [p.map_comp, p.map_comp]
          refine (hcast_comp _ (congrArg (fun (K : Functor (opCat simplexCat) C) => K.obj (n + 2)) hF₂) _ _ _).trans ?_
          refine Eq.trans ?_ (hcast_comp _ (congrArg (fun (K : Functor (opCat simplexCat) C) => K.obj n) hF₁) _ _ _).symm
          erw [hF_map_proj F₂ Y hF₂, h'_proj, h'_proj, hF_map_proj F₁ Y hF₁]
          exact simp_d_s_gt Y n i j hij
        · erw [E.assoc, h'_comp_l1, ← E.assoc, l₂.naturality, E.assoc, H.d_h_gt n i j hij,
               ← E.assoc, ← h'_comp_l1, E.assoc, ← l₁.naturality, ← E.assoc]
      s_h_le := fun n i j hij => by
        apply h_uniq
        · rw [p.map_comp, p.map_comp]
          refine (hcast_comp _ (congrArg (fun (K : Functor (opCat simplexCat) C) => K.obj (n + 1)) hF₂) _ _ _).trans ?_
          refine Eq.trans ?_ (hcast_comp _ (congrArg (fun (K : Functor (opCat simplexCat) C) => K.obj (n + 1)) hF₁) _ _ _).symm
          erw [hF_map_proj F₂ Y hF₂, h'_proj, h'_proj, hF_map_proj F₁ Y hF₁]
          exact simp_s_s_le Y n i j hij
        · erw [E.assoc, h'_comp_l1, ← E.assoc, l₂.naturality, E.assoc, H.s_h_le n i j hij,
               ← E.assoc, ← h'_comp_l1, E.assoc, ← l₁.naturality, ← E.assoc]
      s_h_gt := fun n i j hij => by
        apply h_uniq
        · rw [p.map_comp, p.map_comp]
          refine (hcast_comp _ (congrArg (fun (K : Functor (opCat simplexCat) C) => K.obj (n + 1)) hF₂) _ _ _).trans ?_
          refine Eq.trans ?_ (hcast_comp _ (congrArg (fun (K : Functor (opCat simplexCat) C) => K.obj (n + 1)) hF₁) _ _ _).symm
          erw [hF_map_proj F₂ Y hF₂, h'_proj, h'_proj, hF_map_proj F₁ Y hF₁]
          exact simp_s_s_gt Y n i j hij
        · erw [E.assoc, h'_comp_l1, ← E.assoc, l₂.naturality, E.assoc, H.s_h_gt n i j hij,
               ← E.assoc, ← h'_comp_l1, E.assoc, ← l₁.naturality, ← E.assoc] }
  exact ⟨F₁, F₂, hF₁, hF₂, l₁, l₂, u', v',
    hl₁_cocart, hl₂_cocart, hl₁_proj, hl₂_proj, hu'_comp, hv'_comp, ⟨H'⟩⟩

/-! ## Part 4: Concrete Witness (`cod : Ar(FinSet) → FinSet`) -/

private def codCloven : ClovenCocartFib codFun where
  liftObj := fun x {d} f => ⟨x.dom, d, fun i => f (x.arr i)⟩
  liftObj_proj := fun _ {_} _ => rfl
  liftMor := fun x {d} f => ⟨fun i => i, f, fun _ => rfl⟩
  liftMor_proj := fun _ {_} _ => rfl
  liftMor_cocart := fun x {d} f z v h hcomm => by
    refine ⟨⟨v.domMap, h, fun i => (v.comm i).trans (congrFun hcomm.symm (x.arr i))⟩,
      rfl, ?_, ?_⟩
    · cases v; dsimp only [arFinSetCat, codFun] at hcomm ⊢; congr 1
    · intro w' hpw' hcw'
      cases w' with
      | mk dm cm cw =>
        dsimp only [codFun] at hpw'
        subst hpw'
        have hdm : dm = v.domMap := congrArg ArFinHom.domMap hcw'
        subst hdm
        rfl

private theorem part4_cod_witness :
    Nonempty (ClovenCocartFib codFun) ∧
    ∃ (x y : arFinSetCat.Obj) (hx : codFun.obj x = (2 : Nat)),
      codFun.obj y = (2 : Nat) ∧ x ≠ y ∧
      ∃ (f : finSetCat.Hom (2 : Nat) (1 : Nat)) (z : arFinSetCat.Obj) (hz : codFun.obj z = (1 : Nat))
        (u : arFinSetCat.Hom x z),
        homCast hx hz (codFun.map u) = f ∧ IsCocartesian codFun u := by
  let x : ArFinObj := ⟨1, 2, fun _ => ⟨0, by decide⟩⟩
  let y : ArFinObj := ⟨1, 2, fun _ => ⟨1, by decide⟩⟩
  let f : Fin 2 → Fin 1 := fun _ => ⟨0, by decide⟩
  have hxy : x ≠ y := by
    intro h
    have haux : ∀ (a b : ArFinObj) (hab : a = b) (ha : 0 < a.dom) (hb : 0 < b.dom),
        (a.arr ⟨0, ha⟩).1 = (b.arr ⟨0, hb⟩).1 := by
      intro a b hab ha hb; subst hab; rfl
    have h1 := haux x y h (by decide) (by decide)
    dsimp only [x, y] at h1
    omega
  refine ⟨⟨codCloven⟩, x, y, rfl, rfl, hxy, f,
    codCloven.liftObj x f, rfl, codCloven.liftMor x f, rfl, codCloven.liftMor_cocart x f⟩

end OMA.P_mo_470124

/-! ## Assembly of `OMA.solution` -/

theorem OMA.solution : type_of% @OMA.S_mo_470124.main :=
  ⟨OMA.P_mo_470124.part1_groth_cocart,
   OMA.P_mo_470124.part2_postcomp_cocart,
   OMA.P_mo_470124.part3a_nerve_cocart,
   OMA.P_mo_470124.part3b_homotopy_pushforward,
   OMA.P_mo_470124.part4_cod_witness⟩
