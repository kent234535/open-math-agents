import OMAStatements.S_mo_476113

/-!
# Proof of MathOverflow 476113: The Étale Fundamental Group of a DM Stack Acting on a Locally Constant Sheaf

Purely constructive proof (zero `Classical.choice`) of the main theorem:
1. `StalkRel M` is an equivalence relation on germ representatives `(Y, y, t)`.
2. Explicit `R`-module structure `stalkMod` on `Stalk M` via the fiber products of `EtaleFiberSite`.
3. Well-defined `R`-linear group action of `Pi1 F` on `Stalk M` via `σ • [(Y, y, t)] = [(Y, σ_Y(y), t)]`,
   with identity, multiplicativity, and inverses.
4. Functoriality and `Pi1 F`-equivariance of induced stalk maps `φ_w : Stalk M → Stalk N`.
5. Canonical bijection `RepStalk F X ≃ F.obj X` intertwining the tuple action with `σ.app X`.
-/

namespace OMA.P_mo_476113

open OMA.S_mo_476113

/-- Every `R`-linear map preserves negation. -/
private theorem modHom_map_neg {R : RingData} {A B : Type}
    {MA : ModStruct R A} {MB : ModStruct R B} (h : ModHom MA MB) (x : A) :
    h.toFun (MA.neg x) = MB.neg (h.toFun x) := by
  have hsum : MB.add (h.toFun (MA.neg x)) (h.toFun x) = MB.zero := by
    rw [← h.map_add, MA.neg_add, h.map_zero]
  calc h.toFun (MA.neg x)
      = MB.add MB.zero (h.toFun (MA.neg x)) := (MB.zero_add _).symm
    _ = MB.add (MB.add (MB.neg (h.toFun x)) (h.toFun x)) (h.toFun (MA.neg x)) := by
        rw [MB.neg_add]
    _ = MB.add (MB.neg (h.toFun x)) (MB.add (h.toFun x) (h.toFun (MA.neg x))) :=
        MB.add_assoc _ _ _
    _ = MB.add (MB.neg (h.toFun x)) (MB.add (h.toFun (MA.neg x)) (h.toFun x)) := by
        rw [MB.add_comm (h.toFun x)]
    _ = MB.add (MB.neg (h.toFun x)) MB.zero := by rw [hsum]
    _ = MB.add MB.zero (MB.neg (h.toFun x)) := MB.add_comm _ _
    _ = MB.neg (h.toFun x) := MB.zero_add _

/-- The fiber functor preserves paired morphisms into products. -/
private theorem map_pair {C : Cat} {F : FiberFunctor C} (S : EtaleFiberSite C F)
    {Z X Y : C.Obj} (f : C.Hom Z X) (g : C.Hom Z Y) (z : F.obj Z) :
    F.map (S.pair f g) z = S.prodPt (F.map f z) (F.map g z) := by
  apply S.prodPt_uniq
  · rw [← F.map_comp, S.pair_fst]
  · rw [← F.map_comp, S.pair_snd]

/-- Every element `σ ∈ Pi1 F` preserves product points `prodPt`. -/
private theorem sigma_prodPt {C : Cat} {F : FiberFunctor C} (S : EtaleFiberSite C F)
    (σ : Pi1 F) {X Y : C.Obj} (x : F.obj X) (y : F.obj Y) :
    σ.app (S.prodObj X Y) (S.prodPt x y) = S.prodPt (σ.app X x) (σ.app Y y) := by
  apply S.prodPt_uniq
  · rw [σ.naturality, S.prodPt_fst]
  · rw [σ.naturality, S.prodPt_snd]

/-- `StalkRel M` is an equivalence relation on `GermRep M`. -/
private theorem stalkRel_equiv {C : Cat} {F : FiberFunctor C} (S : EtaleFiberSite C F)
    {R : RingData} (M : ModPresheaf C R) :
    Equivalence (StalkRel (F := F) M) where
  refl := fun a =>
    ⟨a.Y, a.y, C.id a.Y, C.id a.Y, F.map_id a.Y a.y, F.map_id a.Y a.y, rfl⟩
  symm := fun ⟨Z, z, p₁, p₂, h₁, h₂, ht⟩ =>
    ⟨Z, z, p₂, p₁, h₂, h₁, ht.symm⟩
  trans := fun {a b c} ⟨Z₁, z₁, p₁, q₁, hp₁, hq₁, ht₁⟩ ⟨Z₂, z₂, q₂, p₂, hq₂, hp₂, ht₂⟩ => by
    have hq : F.map q₁ z₁ = F.map q₂ z₂ := hq₁.trans hq₂.symm
    obtain ⟨W, w, r₁, r₂, hr₁, hr₂, hcomm⟩ := S.pullback q₁ q₂ z₁ z₂ hq
    refine ⟨W, w, C.comp r₁ p₁, C.comp r₂ p₂, ?_, ?_, ?_⟩
    · rw [F.map_comp, hr₁, hp₁]
    · rw [F.map_comp, hr₂, hp₂]
    · calc (M.res (C.comp r₁ p₁)).toFun a.t
          = (M.res r₁).toFun ((M.res p₁).toFun a.t) := M.res_comp r₁ p₁ a.t
        _ = (M.res r₁).toFun ((M.res q₁).toFun b.t) := by rw [ht₁]
        _ = (M.res (C.comp r₁ q₁)).toFun b.t := (M.res_comp r₁ q₁ b.t).symm
        _ = (M.res (C.comp r₂ q₂)).toFun b.t := by rw [hcomm]
        _ = (M.res r₂).toFun ((M.res q₂).toFun b.t) := M.res_comp r₂ q₂ b.t
        _ = (M.res r₂).toFun ((M.res p₂).toFun c.t) := by rw [ht₂]
        _ = (M.res (C.comp r₂ p₂)).toFun c.t := (M.res_comp r₂ p₂ c.t).symm

/-- Representative-level addition of germs via fiber products. -/
private abbrev germAdd {C : Cat} {F : FiberFunctor C} (S : EtaleFiberSite C F)
    {R : RingData} {M : ModPresheaf C R} (a b : GermRep (F := F) M) :
    GermRep (F := F) M :=
  ⟨S.prodObj a.Y b.Y, S.prodPt a.y b.y,
    (M.mod (S.prodObj a.Y b.Y)).add ((M.res S.fst).toFun a.t) ((M.res S.snd).toFun b.t)⟩

private theorem germAdd_rel_left {C : Cat} {F : FiberFunctor C} (S : EtaleFiberSite C F)
    {R : RingData} {M : ModPresheaf C R} {a₁ a₂ : GermRep (F := F) M} (b : GermRep (F := F) M)
    (h : StalkRel (F := F) M a₁ a₂) :
    StalkRel (F := F) M (germAdd S a₁ b) (germAdd S a₂ b) := by
  obtain ⟨Z, z, p₁, p₂, hp₁, hp₂, ht⟩ := h
  refine ⟨S.prodObj Z b.Y, S.prodPt z b.y,
    S.pair (C.comp S.fst p₁) S.snd, S.pair (C.comp S.fst p₂) S.snd, ?_, ?_, ?_⟩
  · rw [map_pair S, F.map_comp, S.prodPt_fst, hp₁, S.prodPt_snd]
  · rw [map_pair S, F.map_comp, S.prodPt_fst, hp₂, S.prodPt_snd]
  · dsimp only [germAdd]
    rw [(M.res _).map_add, (M.res _).map_add,
      ← M.res_comp, S.pair_fst, ← M.res_comp, S.pair_snd,
      ← M.res_comp, S.pair_fst, ← M.res_comp, S.pair_snd,
      M.res_comp, M.res_comp, ht]

private theorem germAdd_rel_right {C : Cat} {F : FiberFunctor C} (S : EtaleFiberSite C F)
    {R : RingData} {M : ModPresheaf C R} (a : GermRep (F := F) M) {b₁ b₂ : GermRep (F := F) M}
    (h : StalkRel (F := F) M b₁ b₂) :
    StalkRel (F := F) M (germAdd S a b₁) (germAdd S a b₂) := by
  obtain ⟨Z, z, p₁, p₂, hp₁, hp₂, ht⟩ := h
  refine ⟨S.prodObj a.Y Z, S.prodPt a.y z,
    S.pair S.fst (C.comp S.snd p₁), S.pair S.fst (C.comp S.snd p₂), ?_, ?_, ?_⟩
  · rw [map_pair S, S.prodPt_fst, F.map_comp, S.prodPt_snd, hp₁]
  · rw [map_pair S, S.prodPt_fst, F.map_comp, S.prodPt_snd, hp₂]
  · dsimp only [germAdd]
    rw [(M.res _).map_add, (M.res _).map_add,
      ← M.res_comp, S.pair_fst, ← M.res_comp, S.pair_snd,
      ← M.res_comp, S.pair_fst, ← M.res_comp, S.pair_snd,
      M.res_comp, M.res_comp, ht]

/-- Addition on the stalk `Stalk M`. -/
private def stalkAdd {C : Cat} {F : FiberFunctor C} (S : EtaleFiberSite C F)
    {R : RingData} (M : ModPresheaf C R) :
    Stalk (F := F) M → Stalk (F := F) M → Stalk (F := F) M :=
  Quot.lift
    (fun a => Quot.lift
      (fun b => Quot.mk _ (germAdd S a b))
      (fun _ _ hb => Quot.sound (germAdd_rel_right S a hb)))
    (fun _ _ ha => funext (fun y =>
      Quot.inductionOn y (fun b => Quot.sound (germAdd_rel_left S b ha))))

/-- Negation on the stalk `Stalk M`. -/
private def stalkNeg {C : Cat} {F : FiberFunctor C} {R : RingData} (M : ModPresheaf C R) :
    Stalk (F := F) M → Stalk (F := F) M :=
  Quot.lift
    (fun a => Quot.mk _ ⟨a.Y, a.y, (M.mod a.Y).neg a.t⟩)
    (fun a b ⟨Z, z, p₁, p₂, h₁, h₂, ht⟩ =>
      Quot.sound ⟨Z, z, p₁, p₂, h₁, h₂, by
        rw [modHom_map_neg (M.res p₁), modHom_map_neg (M.res p₂), ht]⟩)

/-- Scalar multiplication on the stalk `Stalk M`. -/
private def stalkSmul {C : Cat} {F : FiberFunctor C} {R : RingData} (M : ModPresheaf C R)
    (r : R.Carrier) : Stalk (F := F) M → Stalk (F := F) M :=
  Quot.lift
    (fun a => Quot.mk _ ⟨a.Y, a.y, (M.mod a.Y).smul r a.t⟩)
    (fun a b ⟨Z, z, p₁, p₂, h₁, h₂, ht⟩ =>
      Quot.sound ⟨Z, z, p₁, p₂, h₁, h₂, by
        rw [(M.res p₁).map_smul, (M.res p₂).map_smul, ht]⟩)

/-- The canonical `R`-module structure on the stalk `Stalk M`. -/
private def mkStalkMod {C : Cat} {F : FiberFunctor C} (S : EtaleFiberSite C F)
    {R : RingData} (M : ModPresheaf C R) : ModStruct R (Stalk (F := F) M) where
  zero := Quot.mk (StalkRel (F := F) M) ⟨S.baseObj, S.basePt, (M.mod S.baseObj).zero⟩
  add := stalkAdd S M
  neg := stalkNeg M
  smul := stalkSmul M
  add_assoc := fun x y z =>
    Quot.inductionOn x fun a => Quot.inductionOn y fun b => Quot.inductionOn z fun c =>
      Quot.sound <| by
        refine ⟨S.prodObj (S.prodObj a.Y b.Y) c.Y, S.prodPt (S.prodPt a.y b.y) c.y,
          C.id _,
          S.pair (C.comp S.fst S.fst) (S.pair (C.comp S.fst S.snd) S.snd), ?_, ?_, ?_⟩
        · exact F.map_id _ _
        · rw [map_pair S, F.map_comp, S.prodPt_fst, S.prodPt_fst,
            map_pair S, F.map_comp, S.prodPt_fst, S.prodPt_snd, S.prodPt_snd]
        · dsimp only [germAdd]
          rw [M.res_id, (M.res S.fst).map_add, ← M.res_comp, ← M.res_comp]
          rw [(M.res (S.pair (C.comp S.fst S.fst) (S.pair (C.comp S.fst S.snd) S.snd))).map_add]
          rw [← M.res_comp, S.pair_fst, ← M.res_comp, S.pair_snd]
          rw [(M.res (S.pair (C.comp S.fst S.snd) S.snd)).map_add]
          rw [← M.res_comp, S.pair_fst, ← M.res_comp, S.pair_snd, (M.mod _).add_assoc]
  add_comm := fun x y =>
    Quot.inductionOn x fun a => Quot.inductionOn y fun b =>
      Quot.sound <| by
        refine ⟨S.prodObj a.Y b.Y, S.prodPt a.y b.y, C.id _, S.pair S.snd S.fst, ?_, ?_, ?_⟩
        · exact F.map_id _ _
        · rw [map_pair S, S.prodPt_snd, S.prodPt_fst]
        · dsimp only [germAdd]
          rw [M.res_id, (M.res _).map_add, ← M.res_comp, S.pair_fst,
            ← M.res_comp, S.pair_snd, (M.mod _).add_comm]
  zero_add := fun x =>
    Quot.inductionOn x fun a =>
      Quot.sound <| by
        refine ⟨S.prodObj S.baseObj a.Y, S.prodPt S.basePt a.y, C.id _, S.snd, ?_, ?_, ?_⟩
        · exact F.map_id _ _
        · exact S.prodPt_snd S.basePt a.y
        · dsimp only [germAdd]
          rw [M.res_id, (M.res S.fst).map_zero, (M.mod _).zero_add]
  neg_add := fun x =>
    Quot.inductionOn x fun a =>
      Quot.sound <| by
        refine ⟨S.prodObj a.Y S.baseObj, S.prodPt a.y S.basePt,
          S.pair S.fst S.fst, S.snd, ?_, ?_, ?_⟩
        · rw [map_pair S, S.prodPt_fst]
        · exact S.prodPt_snd a.y S.basePt
        · dsimp only [germAdd]
          rw [(M.res _).map_add, ← M.res_comp, S.pair_fst, ← M.res_comp, S.pair_snd,
            modHom_map_neg (M.res S.fst), (M.mod _).neg_add, (M.res S.snd).map_zero]
  one_smul := fun x =>
    Quot.inductionOn x fun a => by
      change Quot.mk (StalkRel (F := F) M) ⟨a.Y, a.y, (M.mod a.Y).smul R.one a.t⟩ = Quot.mk _ a
      rw [(M.mod a.Y).one_smul]
  mul_smul := fun r s x =>
    Quot.inductionOn x fun a => by
      change Quot.mk (StalkRel (F := F) M) ⟨a.Y, a.y, (M.mod a.Y).smul (R.mul r s) a.t⟩ =
        Quot.mk _ ⟨a.Y, a.y, (M.mod a.Y).smul r ((M.mod a.Y).smul s a.t)⟩
      rw [(M.mod a.Y).mul_smul]
  smul_add := fun r x y =>
    Quot.inductionOn x fun a => Quot.inductionOn y fun b => by
      change Quot.mk (StalkRel (F := F) M) ⟨S.prodObj a.Y b.Y, S.prodPt a.y b.y,
          (M.mod _).smul r ((M.mod _).add ((M.res S.fst).toFun a.t) ((M.res S.snd).toFun b.t))⟩ =
        Quot.mk _ ⟨S.prodObj a.Y b.Y, S.prodPt a.y b.y,
          (M.mod _).add ((M.res S.fst).toFun ((M.mod a.Y).smul r a.t))
            ((M.res S.snd).toFun ((M.mod b.Y).smul r b.t))⟩
      rw [(M.mod _).smul_add, (M.res S.fst).map_smul, (M.res S.snd).map_smul]
  add_smul := fun r s x =>
    Quot.inductionOn x fun a =>
      Quot.sound <| by
        refine ⟨a.Y, a.y, C.id a.Y, S.pair (C.id a.Y) (C.id a.Y), ?_, ?_, ?_⟩
        · exact F.map_id a.Y a.y
        · rw [map_pair S, F.map_id]
        · dsimp only [germAdd]
          rw [M.res_id, (M.res _).map_add, ← M.res_comp, S.pair_fst,
            ← M.res_comp, S.pair_snd, M.res_id, M.res_id, (M.mod a.Y).add_smul]
  zero_smul := fun x =>
    Quot.inductionOn x fun a =>
      Quot.sound <| by
        refine ⟨S.prodObj a.Y S.baseObj, S.prodPt a.y S.basePt, S.fst, S.snd, ?_, ?_, ?_⟩
        · exact S.prodPt_fst a.y S.basePt
        · exact S.prodPt_snd a.y S.basePt
        · rw [(M.mod a.Y).zero_smul, (M.res S.fst).map_zero, (M.res S.snd).map_zero]

/-- The natural `R`-linear action of `σ ∈ Pi1 F` on `Stalk M`:
    `σ • [(Y, y, t)] = [(Y, σ.app Y y, t)]`. -/
private def mkStalkAct {C : Cat} {F : FiberFunctor C} (S : EtaleFiberSite C F)
    {R : RingData} (M : ModPresheaf C R) (σ : Pi1 F) :
    ModHom (mkStalkMod S M) (mkStalkMod S M) where
  toFun := Quot.lift
    (fun a => Quot.mk _ ⟨a.Y, σ.app a.Y a.y, a.t⟩)
    (fun a b ⟨Z, z, p₁, p₂, h₁, h₂, ht⟩ =>
      Quot.sound ⟨Z, σ.app Z z, p₁, p₂,
        by rw [σ.naturality, h₁],
        by rw [σ.naturality, h₂],
        ht⟩)
  map_zero :=
    Quot.sound ⟨S.prodObj S.baseObj S.baseObj,
      S.prodPt (σ.app S.baseObj S.basePt) S.basePt, S.fst, S.snd,
      S.prodPt_fst _ _, S.prodPt_snd _ _,
      by rw [(M.res S.fst).map_zero, (M.res S.snd).map_zero]⟩
  map_add := fun x y =>
    Quot.inductionOn x fun a => Quot.inductionOn y fun b => by
      change Quot.mk (StalkRel (F := F) M) ⟨S.prodObj a.Y b.Y, σ.app (S.prodObj a.Y b.Y) (S.prodPt a.y b.y), _⟩ =
        Quot.mk _ ⟨S.prodObj a.Y b.Y, S.prodPt (σ.app a.Y a.y) (σ.app b.Y b.y), _⟩
      rw [sigma_prodPt S σ a.y b.y]
  map_smul := fun r x =>
    Quot.inductionOn x fun a => rfl

/-- The induced `R`-linear map on stalks `φ_w : Stalk M → Stalk N` for a presheaf morphism `φ : M → N`. -/
private def mkStalkMap {C : Cat} {F : FiberFunctor C} (S : EtaleFiberSite C F)
    {R : RingData} {M N : ModPresheaf C R} (φ : ModPresheafHom M N) :
    ModHom (mkStalkMod S M) (mkStalkMod S N) where
  toFun := Quot.lift
    (fun a => Quot.mk _ ⟨a.Y, a.y, (φ.app a.Y).toFun a.t⟩)
    (fun a b ⟨Z, z, p₁, p₂, h₁, h₂, ht⟩ =>
      Quot.sound ⟨Z, z, p₁, p₂, h₁, h₂, by
        rw [φ.naturality p₁, φ.naturality p₂, ht]⟩)
  map_zero := by
    change Quot.mk (StalkRel (F := F) N) ⟨S.baseObj, S.basePt, (φ.app S.baseObj).toFun (M.mod S.baseObj).zero⟩ =
      Quot.mk _ ⟨S.baseObj, S.basePt, (N.mod S.baseObj).zero⟩
    rw [(φ.app S.baseObj).map_zero]
  map_add := fun x y =>
    Quot.inductionOn x fun a => Quot.inductionOn y fun b => by
      change Quot.mk (StalkRel (F := F) N) ⟨S.prodObj a.Y b.Y, S.prodPt a.y b.y,
          (φ.app _).toFun ((M.mod _).add ((M.res S.fst).toFun a.t) ((M.res S.snd).toFun b.t))⟩ =
        Quot.mk _ ⟨S.prodObj a.Y b.Y, S.prodPt a.y b.y,
          (N.mod _).add ((N.res S.fst).toFun ((φ.app a.Y).toFun a.t))
            ((N.res S.snd).toFun ((φ.app b.Y).toFun b.t))⟩
      rw [(φ.app _).map_add, φ.naturality S.fst, φ.naturality S.snd]
  map_smul := fun r x =>
    Quot.inductionOn x fun a => by
      change Quot.mk (StalkRel (F := F) N) ⟨a.Y, a.y, (φ.app a.Y).toFun ((M.mod a.Y).smul r a.t)⟩ =
        Quot.mk _ ⟨a.Y, a.y, (N.mod a.Y).smul r ((φ.app a.Y).toFun a.t)⟩
      rw [(φ.app a.Y).map_smul]

/-- Evaluation `[(Y, y, f)] ↦ F.map f y` on the stalk of the representable presheaf `Hom(-, X)`. -/
private def repEval {C : Cat} (F : FiberFunctor C) (X : C.Obj) :
    RepStalk F X → F.obj X :=
  Quot.lift
    (fun a => F.map a.f a.y)
    (fun a b ⟨Z, z, p₁, p₂, h₁, h₂, hf⟩ => by
      calc F.map a.f a.y
          = F.map a.f (F.map p₁ z) := by rw [h₁]
        _ = F.map (C.comp p₁ a.f) z := (F.map_comp p₁ a.f z).symm
        _ = F.map (C.comp p₂ b.f) z := by rw [hf]
        _ = F.map b.f (F.map p₂ z) := F.map_comp p₂ b.f z
        _ = F.map b.f b.y := by rw [h₂])

/-- Section `x ↦ [(X, x, id_X)]` inverse to `repEval`. -/
private def repSec {C : Cat} (F : FiberFunctor C) (X : C.Obj) (x : F.obj X) :
    RepStalk F X :=
  Quot.mk _ ⟨X, x, C.id X⟩

/-- The tuple action of `Pi1 F` on `RepStalk F X`. -/
private def repAct {C : Cat} (F : FiberFunctor C) (X : C.Obj) (σ : Pi1 F) :
    RepStalk F X → RepStalk F X :=
  Quot.lift
    (fun a => Quot.mk _ ⟨a.Y, σ.app a.Y a.y, a.f⟩)
    (fun a b ⟨Z, z, p₁, p₂, h₁, h₂, hf⟩ =>
      Quot.sound ⟨Z, σ.app Z z, p₁, p₂,
        by rw [σ.naturality, h₁],
        by rw [σ.naturality, h₂],
        hf⟩)

end OMA.P_mo_476113

theorem OMA.solution : type_of% @OMA.S_mo_476113.main := by
  intro C F S R
  refine ⟨?_, ?_⟩
  · refine ⟨fun M => OMA.P_mo_476113.mkStalkMod S M,
      fun M σ => OMA.P_mo_476113.mkStalkAct S M σ,
      fun M => OMA.P_mo_476113.stalkRel_equiv S M,
      fun M σ a => rfl,
      fun M x => Quot.inductionOn x (fun _ => rfl),
      fun M σ τ x => Quot.inductionOn x (fun _ => rfl),
      fun M σ x => ⟨Quot.inductionOn x (fun a => by
          change Quot.mk (OMA.S_mo_476113.StalkRel (F := F) M) ⟨a.Y, σ.inv a.Y (σ.app a.Y a.y), a.t⟩ = Quot.mk _ a
          rw [σ.inv_app]),
        Quot.inductionOn x (fun a => by
          change Quot.mk (OMA.S_mo_476113.StalkRel (F := F) M) ⟨a.Y, σ.app a.Y (σ.inv a.Y a.y), a.t⟩ = Quot.mk _ a
          rw [σ.app_inv])⟩,
      fun {M N} φ => ⟨OMA.P_mo_476113.mkStalkMap S φ,
        fun _ => rfl,
        fun _ x => Quot.inductionOn x (fun _ => rfl)⟩⟩
  · intro X
    refine ⟨OMA.P_mo_476113.repEval F X, OMA.P_mo_476113.repSec F X,
      OMA.P_mo_476113.repAct F X,
      fun _ => rfl,
      fun x => F.map_id X x,
      fun q => Quot.inductionOn q (fun a =>
        Quot.sound ⟨a.Y, a.y, a.f, C.id a.Y, rfl, F.map_id a.Y a.y,
          by rw [C.comp_id, C.id_comp]⟩),
      fun _ _ => rfl,
      fun σ q => Quot.inductionOn q (fun a => σ.naturality a.f a.y)⟩
