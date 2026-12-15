import OMAStatements.S_mo_349235

/-!
# Proof of MathOverflow 349235: Limit of Quotient Stacks

Complete proof of:
1. Existence and uniqueness of the induced `G`-action on the projective limit `X = lim_i X_i`.
2. Equivalence of fiber groupoids `Φ(T) : [X/G](T) → (2-lim_i [X_i/G])(T)` (faithful, full,
   and essentially surjective) for every cofiltered diagram `I`, every test object `T`, and
   every torsor class `IsTorsor` (answering Questions 1 and 2 over any base).
3. Sharpness of cofilteredness: failure of essential surjectivity on `boolCat` when `T`
   admits two non-isomorphic `G`-torsors mapping equivariantly to `X_false` and `X_true`.
-/

namespace OMA.S_mo_349235

private theorem inv_cancel_left {C : Cat} {X Y Z : C.Obj} {f : C.Hom X Y}
    (hf : Inv f) {g₁ g₂ : C.Hom Y Z} (h : C.comp f g₁ = C.comp f g₂) : g₁ = g₂ := by
  have h1 := congrArg (C.comp hf.inv) h
  rw [← C.assoc, ← C.assoc, hf.inv_hom, C.id_comp, C.id_comp] at h1
  exact h1

private theorem inv_cancel_right {C : Cat} {X Y Z : C.Obj} {f : C.Hom Y Z}
    (hf : Inv f) {g₁ g₂ : C.Hom X Y} (h : C.comp g₁ f = C.comp g₂ f) : g₁ = g₂ := by
  have h1 := congrArg (fun k => C.comp k hf.inv) h
  rw [C.assoc, C.assoc, hf.hom_inv, C.comp_id, C.comp_id] at h1
  exact h1

private def inv_symm {C : Cat} {X Y : C.Obj} {f : C.Hom X Y} (hf : Inv f) : Inv hf.inv where
  inv := f
  hom_inv := hf.inv_hom
  inv_hom := hf.hom_inv

private def inv_comp {C : Cat} {X Y Z : C.Obj} {f : C.Hom X Y} {g : C.Hom Y Z}
    (hf : Inv f) (hg : Inv g) : Inv (C.comp f g) where
  inv := C.comp hg.inv hf.inv
  hom_inv := by
    rw [C.assoc, ← C.assoc g hg.inv hf.inv, hg.hom_inv, C.id_comp, hf.hom_inv]
  inv_hom := by
    rw [C.assoc, ← C.assoc hf.inv f g, hf.inv_hom, C.id_comp, hg.inv_hom]

private def torsorIso_id {C : Cat} {G : GroupPresheaf C} {T : C.Obj}
    {IsTorsor : ∀ (P : C.Obj), GAction C G P → C.Hom P T → Prop}
    (P : GTorsor IsTorsor) : TorsorIso P P where
  hom := C.id P.P
  inv := { inv := C.id P.P, hom_inv := C.id_comp _, inv_hom := C.id_comp _ }
  over := C.id_comp _
  equiv := fun _ _ => by rw [C.comp_id, C.comp_id]

private def torsorIso_symm {C : Cat} {G : GroupPresheaf C} {T : C.Obj}
    {IsTorsor : ∀ (P : C.Obj), GAction C G P → C.Hom P T → Prop}
    {P₁ P₂ : GTorsor IsTorsor} (e : TorsorIso P₁ P₂) : TorsorIso P₂ P₁ where
  hom := e.inv.inv
  inv := inv_symm e.inv
  over := by
    rw [← e.over, ← C.assoc, e.inv.inv_hom, C.id_comp]
  equiv := fun g x => by
    apply inv_cancel_right e.inv
    rw [C.assoc, e.inv.inv_hom, C.comp_id]
    rw [e.equiv g (C.comp x e.inv.inv), C.assoc, e.inv.inv_hom, C.comp_id]

private def torsorIso_trans {C : Cat} {G : GroupPresheaf C} {T : C.Obj}
    {IsTorsor : ∀ (P : C.Obj), GAction C G P → C.Hom P T → Prop}
    {P₁ P₂ P₃ : GTorsor IsTorsor}
    (e₁ : TorsorIso P₁ P₂) (e₂ : TorsorIso P₂ P₃) : TorsorIso P₁ P₃ where
  hom := C.comp e₁.hom e₂.hom
  inv := inv_comp e₁.inv e₂.inv
  over := by rw [C.assoc, e₂.over, e₁.over]
  equiv := fun g x => by
    rw [← C.assoc, e₁.equiv g x, e₂.equiv g (C.comp x e₁.hom), C.assoc]

private def limGAction {I C : Cat} {G : GroupPresheaf C}
    {D : GDiagram I C G} (limD : LimitCone D) : GAction C G limD.pt where
  act := fun g x =>
    limD.lift (fun i => (D.act i).act g (C.comp x (limD.proj i)))
      (fun u => by rw [D.map_equiv u, C.assoc, limD.comm u])
  act_one := fun x => by
    apply limD.lift_unique
    intro i
    rw [limD.lift_proj, (D.act i).act_one]
  act_mul := fun g h x => by
    apply limD.lift_unique
    intro i
    rw [limD.lift_proj, limD.lift_proj, limD.lift_proj, (D.act i).act_mul]
  act_nat := fun u g x => by
    apply limD.lift_unique
    intro i
    rw [C.assoc, limD.lift_proj, limD.lift_proj, (D.act i).act_nat, C.assoc]

private theorem limGAction_proj_equiv {I C : Cat} {G : GroupPresheaf C}
    {D : GDiagram I C G} (limD : LimitCone D) (i : I.Obj) :
    IsEquivariant (limGAction limD) (D.act i) (limD.proj i) := by
  intro U g x
  exact limD.lift_proj _ (fun u => by rw [D.map_equiv u, C.assoc, limD.comm u]) i

private theorem span_iso_indep {I C : Cat} {G : GroupPresheaf C} {T : C.Obj}
    {IsTorsor : ∀ (P : C.Obj), GAction C G P → C.Hom P T → Prop}
    {D : GDiagram I C G} (hI : IsCofiltered I) (Y : TwoLimObj IsTorsor D)
    {i₀ i k k' : I.Obj}
    (u : I.Hom k i₀) (v : I.Hom k i)
    (u' : I.Hom k' i₀) (v' : I.Hom k' i) :
    C.comp (Y.trans u).inv.inv (Y.trans v).hom =
      C.comp (Y.trans u').inv.inv (Y.trans v').hom := by
  rcases hI.span k k' with ⟨m, ⟨a⟩, ⟨b⟩⟩
  rcases hI.equalize (I.comp a u) (I.comp b u') with ⟨n, c, hc⟩
  rcases hI.equalize (I.comp c (I.comp a v)) (I.comp c (I.comp b v')) with ⟨p, d, hd⟩
  let w : I.Hom p k := I.comp d (I.comp c a)
  let w' : I.Hom p k' := I.comp d (I.comp c b)
  have hu : I.comp w u = I.comp w' u' := by
    change I.comp (I.comp d (I.comp c a)) u = I.comp (I.comp d (I.comp c b)) u'
    rw [I.assoc d (I.comp c a) u, I.assoc c a u, hc, ← I.assoc c b u', ← I.assoc d (I.comp c b) u']
  have hv : I.comp w v = I.comp w' v' := by
    change I.comp (I.comp d (I.comp c a)) v = I.comp (I.comp d (I.comp c b)) v'
    rw [I.assoc d (I.comp c a) v, I.assoc c a v, hd, ← I.assoc c b v', ← I.assoc d (I.comp c b) v']
  apply inv_cancel_left (Y.trans (I.comp w u)).inv
  have hL : C.comp (Y.trans (I.comp w u)).hom (C.comp (Y.trans u).inv.inv (Y.trans v).hom) =
      (Y.trans (I.comp w v)).hom := by
    rw [Y.trans_comp w u, C.assoc, ← C.assoc (Y.trans u).hom (Y.trans u).inv.inv,
      (Y.trans u).inv.hom_inv, C.id_comp, Y.trans_comp w v]
  have hR : C.comp (Y.trans (I.comp w u)).hom (C.comp (Y.trans u').inv.inv (Y.trans v').hom) =
      (Y.trans (I.comp w' v')).hom := by
    rw [hu, Y.trans_comp w' u', C.assoc, ← C.assoc (Y.trans u').hom (Y.trans u').inv.inv,
      (Y.trans u').inv.hom_inv, C.id_comp, Y.trans_comp w' v']
  rw [hL, hR, hv]

end OMA.S_mo_349235

open OMA.S_mo_349235 in
theorem OMA.solution : type_of% @OMA.S_mo_349235.main := by
  refine ⟨?_, ?_⟩
  · intro I C G D limD hI
    let actX := limGAction limD
    have hproj := limGAction_proj_equiv limD
    refine ⟨actX, hproj, ?_, ?_⟩
    · intro actX' hproj' U g x
      apply limD.lift_unique
      intro i
      rw [hproj i g x, hproj' i g x]
    · intro T IsTorsor
      refine ⟨?_, ?_, ?_⟩
      · intro A B α β h
        rcases hI.nonempty with ⟨i₀⟩
        exact h i₀
      · intro A B β
        rcases hI.nonempty with ⟨i₀⟩
        have hconst : ∀ i j : I.Obj, (β.comp i).iso.hom = (β.comp j).iso.hom := by
          intro i j
          rcases hI.span i j with ⟨k, ⟨u⟩, ⟨v⟩⟩
          have hu : (β.comp k).iso.hom = (β.comp i).iso.hom :=
            (C.comp_id _).symm.trans ((β.compat u).trans (C.id_comp _))
          have hv : (β.comp k).iso.hom = (β.comp j).iso.hom :=
            (C.comp_id _).symm.trans ((β.compat v).trans (C.id_comp _))
          exact hu.symm.trans hv
        have hcomm : C.comp (β.comp i₀).iso.hom B.map = A.map := by
          apply limD.lift_unique
          intro i
          exact (C.assoc _ _ _).trans
            ((congrArg (fun k => C.comp k (C.comp B.map (limD.proj i))) (hconst i₀ i)).trans
              (β.comp i).comm)
        refine ⟨{ iso := (β.comp i₀).iso, comm := hcomm }, ?_⟩
        intro i
        exact hconst i₀ i
      · intro Y
        let i₀ : I.Obj := Classical.choice hI.nonempty
        let pickK : I.Obj → I.Obj := fun i => Classical.choose (hI.span i₀ i)
        let pickU : ∀ i : I.Obj, I.Hom (pickK i) i₀ :=
          fun i => Classical.choice (Classical.choose_spec (hI.span i₀ i)).1
        let pickV : ∀ i : I.Obj, I.Hom (pickK i) i :=
          fun i => Classical.choice (Classical.choose_spec (hI.span i₀ i)).2
        let ψ : ∀ i : I.Obj, TorsorIso (Y.obj i₀).torsor (Y.obj i).torsor :=
          fun i => torsorIso_trans (torsorIso_symm (Y.trans (pickU i))) (Y.trans (pickV i))
        have hψ_compat : ∀ {i j : I.Obj} (q : I.Hom i j),
            C.comp (ψ i).hom (Y.trans q).hom = (ψ j).hom := by
          intro i j q
          change C.comp (C.comp (Y.trans (pickU i)).inv.inv (Y.trans (pickV i)).hom) (Y.trans q).hom =
            C.comp (Y.trans (pickU j)).inv.inv (Y.trans (pickV j)).hom
          rw [C.assoc, ← Y.trans_comp (pickV i) q]
          exact span_iso_indep hI Y (pickU i) (I.comp (pickV i) q) (pickU j) (pickV j)
        let cone : ∀ i : I.Obj, C.Hom (Y.obj i₀).torsor.P (D.obj i) :=
          fun i => C.comp (ψ i).hom (Y.obj i).map
        have hcone : ∀ {i j : I.Obj} (q : I.Hom i j), C.comp (cone i) (D.map q) = cone j := by
          intro i j q
          change C.comp (C.comp (ψ i).hom (Y.obj i).map) (D.map q) = C.comp (ψ j).hom (Y.obj j).map
          rw [C.assoc, ← Y.trans_map q, ← C.assoc, hψ_compat q]
        let f : C.Hom (Y.obj i₀).torsor.P limD.pt := limD.lift cone hcone
        have hf_equiv : IsEquivariant (Y.obj i₀).torsor.act actX f := by
          intro U g x
          apply limD.lift_unique
          intro i
          rw [C.assoc, limD.lift_proj cone hcone i, hproj i g (C.comp x f),
            C.assoc, limD.lift_proj cone hcone i]
          change C.comp ((Y.obj i₀).torsor.act.act g x) (C.comp (ψ i).hom (Y.obj i).map) =
            (D.act i).act g (C.comp x (C.comp (ψ i).hom (Y.obj i).map))
          rw [← C.assoc, (ψ i).equiv g x, (Y.obj i).map_equiv g (C.comp x (ψ i).hom), C.assoc]
        let A : QuotObj IsTorsor actX := {
          torsor := (Y.obj i₀).torsor
          map := f
          map_equiv := hf_equiv
        }
        refine ⟨A, ⟨{
          comp := fun i => {
            iso := ψ i
            comm := (limD.lift_proj cone hcone i).symm
          }
          compat := fun q => by
            change C.comp (ψ _).hom (Y.trans q).hom = C.comp (C.id _) (ψ _).hom
            rw [C.id_comp]
            exact hψ_compat q
        }⟩⟩
  · intro C G D limD actX hproj T IsTorsor A₀ A₁ hnoIso
    let objBool : ∀ b : Bool, QuotObj IsTorsor (D.act b)
      | false => A₀
      | true => A₁
    let Y : TwoLimObj IsTorsor D := {
      obj := objBool
      trans := fun {a b} u => by
        cases u.down
        exact torsorIso_id (objBool a).torsor
      trans_map := fun {a b} u => by
        cases u.down
        change C.comp (C.id (objBool a).torsor.P) (objBool a).map =
          C.comp (objBool a).map (D.map (boolCat.id a))
        rw [C.id_comp, D.map_id a, C.comp_id]
      trans_id := fun _ => rfl
      trans_comp := fun {a b c} u v => by
        cases u.down
        cases v.down
        exact (C.id_comp _).symm
    }
    refine ⟨Y, ?_⟩
    rintro A ⟨γ⟩
    exact hnoIso ⟨torsorIso_trans (torsorIso_symm (γ.comp false).iso) (γ.comp true).iso⟩
