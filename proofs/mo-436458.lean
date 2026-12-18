import OMAStatements.S_mo_436458

/-!
# Proof of MathOverflow 436458 (Higher Algebra, Propositions 2.3.4.5 and 2.3.4.9)

Complete first-principles proof of `OMA.S_mo_436458.main`:
- **Section 1**: `homCast` calculus and categorical equality lemmas.
- **Section 2**: Pillar 1 — Refutation of Lurie's simplex equivalence claim + concrete witness.
- **Section 3**: CoCartesian morphisms over a groupoid are precisely isomorphisms (`coCartIso`,
  `iso_isCoCart`), plus unique coCartesian factorization (`coCartFact`).
- **Section 4**: Pillar 2 — Canonical extension `Δⁿ ↪ Jⁿ` into any groupoid and fiber
  equivalence `E ×_S {0} ≃ E ×_S Jⁿ`.
- **Section 5**: Pillar 3 — Global-from-local relative adjunction over a groupoid (3A) and
  induced adjunction on global section categories `Sect_S(P) ⇄ Sect_S(Q)` (3B).
- **Section 6**: Pillar 4 — Concrete finite counterexample over `Δ¹` showing necessity of the
  groupoid hypothesis.
- **Section 7**: Final assembly of `OMA.solution`.
-/

namespace OMA.P_mo_436458

open OMA.S_mo_436458

/-! ## Section 1: `homCast` Calculus and Categorical Equalities -/

private theorem homCast_rfl {C : Cat} {a b : C.Obj} (f : C.Hom a b) :
    homCast rfl rfl f = f := rfl

private theorem homCast_id {C : Cat} {a b : C.Obj} (h : a = b) :
    homCast h h (C.id a) = C.id b := by
  subst h; rfl

private theorem homCast_comp {C : Cat} {a a' b b' c c' : C.Obj}
    (ha : a = a') (hb : b = b') (hc : c = c')
    (f : C.Hom a b) (g : C.Hom b c) :
    homCast ha hc (C.comp f g) = C.comp (homCast ha hb f) (homCast hb hc g) := by
  subst ha; subst hb; subst hc; rfl

private theorem homCast_trans {C : Cat} {a b c d e f : C.Obj}
    (h1 : a = b) (h2 : b = c) (h3 : d = e) (h4 : e = f) (k : C.Hom a d) :
    homCast (h1.trans h2) (h3.trans h4) k = homCast h2 h4 (homCast h1 h3 k) := by
  subst h1; subst h2; subst h3; subst h4; rfl

private theorem homCast_cancel {C : Cat} {a b c d : C.Obj}
    (h1 : a = b) (h2 : c = d) (f : C.Hom a c) :
    homCast h1.symm h2.symm (homCast h1 h2 f) = f := by
  subst h1; subst h2; rfl

private theorem homCast_inj {C : Cat} {a a' b b' : C.Obj}
    (ha : a = a') (hb : b = b') {f g : C.Hom a b}
    (h : homCast ha hb f = homCast ha hb g) : f = g := by
  subst ha; subst hb; exact h

private theorem homCast_inv {S : Groupoid} {a a' b b' : S.Obj}
    (ha : a = a') (hb : b = b') (f : S.Hom a b) :
    S.inv (homCast ha hb f) = homCast hb ha (S.inv f) := by
  subst ha; subst hb; rfl

private theorem functor_ext {C D : Cat} {F G : Functor C D}
    (hobj : F.obj = G.obj)
    (hmap : ∀ (X Y : C.Obj) (f : C.Hom X Y),
      homCast (congrFun hobj X) (congrFun hobj Y) (F.map f) = G.map f) :
    F = G := by
  cases F with | mk fobj fmap fmid fmc =>
  cases G with | mk gobj gmap gmid gmc =>
  dsimp only at hobj hmap
  subst hobj
  have hm : @fmap = @gmap := by
    funext X Y f
    exact hmap X Y f
  subst hm
  rfl

private theorem pullbackHom_ext {E S B : Cat} {p : Functor E S} {σ : Functor B S}
    {u v : PullbackObj p σ} {f g : PullbackHom u v}
    (hb : f.fb = g.fb) (hx : f.fx = g.fx) : f = g := by
  cases f; cases g; dsimp only at hb hx; subst hb; subst hx; rfl

private theorem fiberHom_ext {E S : Cat} {p : Functor E S} {s : S.Obj}
    {u v : FiberObj p s} {f g : FiberHom u v} (hx : f.fx = g.fx) : f = g := by
  cases f; cases g; dsimp only at hx; subst hx; rfl

private theorem sectionHom_ext {S : Cat} {P : CoCartFib S}
    {σ₁ σ₂ : SectionObj P} {α β : SectionHom σ₁ σ₂}
    (h : ∀ s : S.Obj, α.nt.app s = β.nt.app s) : α = β := by
  cases α with | mk n1 _ =>
  cases β with | mk n2 _ =>
  cases n1 with | mk a1 _ =>
  cases n2 with | mk a2 _ =>
  dsimp only at h
  have ha : a1 = a2 := funext h
  subst ha
  rfl

/-! ## Section 2: Pillar 1 — Refutation of Lurie's Simplex Equivalence Claim -/

private theorem pillar1_refutation (E S : Cat) (p : Functor E S) (n : Nat) (hn : 1 ≤ n)
    (σ : Functor (SimplexCat n) S)
    (hnonempty : ∃ x : E.Obj, p.obj x = σ.obj ⟨1, Nat.succ_le_succ hn⟩) :
    ¬ ∃ e : CatEquiv (FiberCat p (σ.obj (finZero n))) (PullbackCat p σ),
        e.toFun = fiberInclSimplex p σ := by
  rintro ⟨e, he⟩
  rcases hnonempty with ⟨x, hx⟩
  let u : PullbackObj p σ := { b := ⟨1, Nat.succ_le_succ hn⟩, x := x, eq := hx }
  let α : PullbackHom u (e.toFun.obj (e.invFun.obj u)) := e.counitIso.inv.app u
  have hb_eq : (e.toFun.obj (e.invFun.obj u)).b = finZero n := by
    rw [he]; rfl
  have hle : (1 : Nat) ≤ 0 := by
    have h1 := α.fb.down
    rw [hb_eq] at h1
    exact h1
  exact Nat.not_succ_le_zero 0 hle

private def trivialCoCartFib (S : Cat) : CoCartFib S where
  E := S
  proj := Functor.idCat S
  liftObj := fun _ {t} _ => t
  liftProj := fun _ {_} _ => rfl
  liftHom := fun _ {_} f => f
  liftMap := fun _ {_} _ => rfl
  liftCoCart := fun X {t} f {Z} h g hg =>
    ⟨h, by exact hg.symm, rfl, fun u' _ hu' => hu'⟩

private theorem pillar1_witness :
    ∃ (S : Groupoid) (P : CoCartFib S.toCat) (σ : Functor (SimplexCat 1) S.toCat),
      (∃ x : P.E.Obj, P.proj.obj x = σ.obj ⟨1, by decide⟩) ∧
      ¬ ∃ e : CatEquiv (FiberCat P.proj (σ.obj (finZero 1))) (PullbackCat P.proj σ),
          e.toFun = fiberInclSimplex P.proj σ := by
  let S : Groupoid := IndiscreteGrpd 1
  let P : CoCartFib S.toCat := trivialCoCartFib S.toCat
  let σ : Functor (SimplexCat 1) S.toCat := simplexToJ 1
  have hne : ∃ x : P.E.Obj, P.proj.obj x = σ.obj ⟨1, by decide⟩ :=
    ⟨⟨1, by decide⟩, rfl⟩
  exact ⟨S, P, σ, hne, pillar1_refutation P.E S.toCat P.proj 1 (Nat.le_refl 1) σ hne⟩

/-! ## Section 3: CoCartesian Factorization and Isomorphisms over a Groupoid -/

private noncomputable def coCartFact {E S : Cat} {p : Functor E S}
    {X Y Z : E.Obj} {ℓ : E.Hom X Y} (hℓ : IsCoCart p ℓ)
    (h : S.Hom (p.obj Y) (p.obj Z)) (g : E.Hom X Z)
    (hg : p.map g = S.comp (p.map ℓ) h) : E.Hom Y Z :=
  Classical.choose (hℓ h g hg)

private theorem coCartFact_comp {E S : Cat} {p : Functor E S}
    {X Y Z : E.Obj} {ℓ : E.Hom X Y} (hℓ : IsCoCart p ℓ)
    (h : S.Hom (p.obj Y) (p.obj Z)) (g : E.Hom X Z)
    (hg : p.map g = S.comp (p.map ℓ) h) :
    E.comp ℓ (coCartFact hℓ h g hg) = g :=
  (Classical.choose_spec (hℓ h g hg)).1

private theorem coCartFact_proj {E S : Cat} {p : Functor E S}
    {X Y Z : E.Obj} {ℓ : E.Hom X Y} (hℓ : IsCoCart p ℓ)
    (h : S.Hom (p.obj Y) (p.obj Z)) (g : E.Hom X Z)
    (hg : p.map g = S.comp (p.map ℓ) h) :
    p.map (coCartFact hℓ h g hg) = h :=
  (Classical.choose_spec (hℓ h g hg)).2.1

private theorem coCartFact_uniq {E S : Cat} {p : Functor E S}
    {X Y Z : E.Obj} {ℓ : E.Hom X Y} (hℓ : IsCoCart p ℓ)
    (h : S.Hom (p.obj Y) (p.obj Z)) (g : E.Hom X Z)
    (hg : p.map g = S.comp (p.map ℓ) h)
    (u' : E.Hom Y Z) (hc : E.comp ℓ u' = g) (hp : p.map u' = h) :
    u' = coCartFact hℓ h g hg :=
  (Classical.choose_spec (hℓ h g hg)).2.2 u' hc hp

private theorem coCart_eq_of_comp {E S : Cat} {p : Functor E S}
    {X Y Z : E.Obj} {ℓ : E.Hom X Y} (hℓ : IsCoCart p ℓ)
    {u v : E.Hom Y Z} (hc : E.comp ℓ u = E.comp ℓ v) (hp : p.map u = p.map v) :
    u = v := by
  have h1 := coCartFact_uniq hℓ (p.map v) (E.comp ℓ v) (p.map_comp ℓ v) u hc hp
  have h2 := coCartFact_uniq hℓ (p.map v) (E.comp ℓ v) (p.map_comp ℓ v) v rfl rfl
  exact h1.trans h2.symm

private theorem iso_isCoCart {E S : Cat} {p : Functor E S}
    {X Y : E.Obj} (f : E.Hom X Y) (g : E.Hom Y X)
    (hfg : E.comp f g = E.id X) (hgf : E.comp g f = E.id Y) :
    IsCoCart p f := by
  intro Z h k hk
  refine ⟨E.comp g k, ?_, ?_, ?_⟩
  · rw [← E.comp_assoc, hfg, E.id_comp]
  · rw [p.map_comp, hk, ← S.comp_assoc, ← p.map_comp, hgf, p.map_id, S.id_comp]
  · intro u' hc _
    rw [← E.id_comp u', ← hgf, E.comp_assoc, hc]

/-- Over a groupoid `S`, every coCartesian morphism `ℓ : X → Y` in a coCartesian fibration
    has a canonical inverse `coCartInv`. -/
private noncomputable def coCartInv {S : Groupoid} {P : CoCartFib S.toCat}
    {X Y : P.E.Obj} {ℓ : P.E.Hom X Y} (hℓ : IsCoCart P.proj ℓ) : P.E.Hom Y X :=
  coCartFact hℓ (S.inv (P.proj.map ℓ)) (P.E.id X) (by rw [P.proj.map_id, S.comp_inv])

private theorem coCartInv_proj {S : Groupoid} {P : CoCartFib S.toCat}
    {X Y : P.E.Obj} {ℓ : P.E.Hom X Y} (hℓ : IsCoCart P.proj ℓ) :
    P.proj.map (coCartInv hℓ) = S.inv (P.proj.map ℓ) :=
  coCartFact_proj hℓ _ _ _

private theorem comp_coCartInv {S : Groupoid} {P : CoCartFib S.toCat}
    {X Y : P.E.Obj} {ℓ : P.E.Hom X Y} (hℓ : IsCoCart P.proj ℓ) :
    P.E.comp ℓ (coCartInv hℓ) = P.E.id X :=
  coCartFact_comp hℓ _ _ _

private theorem coCartInv_comp {S : Groupoid} {P : CoCartFib S.toCat}
    {X Y : P.E.Obj} {ℓ : P.E.Hom X Y} (hℓ : IsCoCart P.proj ℓ) :
    P.E.comp (coCartInv hℓ) ℓ = P.E.id Y := by
  apply coCart_eq_of_comp hℓ
  · rw [← P.E.comp_assoc, comp_coCartInv hℓ, P.E.id_comp, P.E.comp_id]
  · rw [P.proj.map_comp, coCartInv_proj hℓ, S.inv_comp, P.proj.map_id]

private theorem coCart_is_iso {S : Groupoid} {P : CoCartFib S.toCat}
    {X Y : P.E.Obj} {ℓ : P.E.Hom X Y} (hℓ : IsCoCart P.proj ℓ) :
    P.E.comp ℓ (coCartInv hℓ) = P.E.id X ∧ P.E.comp (coCartInv hℓ) ℓ = P.E.id Y :=
  ⟨comp_coCartInv hℓ, coCartInv_comp hℓ⟩

/-! ## Section 4: Pillar 2 — Groupoid Replacement Fix (`Δⁿ ↪ Jⁿ` and `E ×_S {0} ≃ E ×_S Jⁿ`) -/

private theorem pillar2_extend (S : Groupoid) (n : Nat) (σ : Functor (SimplexCat n) S.toCat) :
    ∃ τ : Functor (IndiscreteGrpd n).toCat S.toCat,
      Functor.compCat (simplexToJ n) τ = σ := by
  let leg : ∀ i : Fin (n + 1), S.Hom (σ.obj (finZero n)) (σ.obj i) :=
    fun i => σ.map ⟨Nat.zero_le i.val⟩
  let τ : Functor (IndiscreteGrpd n).toCat S.toCat := {
    obj := σ.obj
    map := fun {i j} _ => S.comp (S.inv (leg i)) (leg j)
    map_id := fun i => S.inv_comp (leg i)
    map_comp := fun {i j k} _ _ => by
      rw [S.comp_assoc, ← S.comp_assoc (leg j), S.comp_inv, S.id_comp]
  }
  refine ⟨τ, functor_ext rfl ?_⟩
  intro i j f
  change homCast rfl rfl (S.comp (S.inv (leg i)) (leg j)) = σ.map f
  rw [homCast_rfl]
  have hcomp : S.comp (leg i) (σ.map f) = leg j :=
    (σ.map_comp ({ down := Nat.zero_le i.val } : (SimplexCat n).Hom (finZero n) i) f).symm
  rw [← hcomp, ← S.comp_assoc, S.inv_comp, S.id_comp]

private theorem pillar2_equiv (S : Groupoid) (P : CoCartFib S.toCat) (n : Nat)
    (τ : Functor (IndiscreteGrpd n).toCat S.toCat) :
    ∃ e : CatEquiv (FiberCat P.proj (τ.obj (finZero n))) (PullbackCat P.proj τ),
      e.toFun = fiberInclJ P.proj τ := by
  -- For each object `u = (b, x, eq)` of `E ×_S Jⁿ`, lift `τ(b → 0)` starting at `u.x`
  let liftF : ∀ u : PullbackObj P.proj τ, S.Hom (P.proj.obj u.x) (τ.obj (finZero n)) :=
    fun u => homCast u.eq.symm rfl (τ.map (X := u.b) (Y := finZero n) PUnit.unit)
  let invObj : PullbackObj P.proj τ → FiberObj P.proj (τ.obj (finZero n)) :=
    fun u => { x := P.liftObj u.x (liftF u), eq := P.liftProj u.x (liftF u) }
  let ℓ : ∀ u : PullbackObj P.proj τ, P.E.Hom u.x (invObj u).x :=
    fun u => P.liftHom u.x (liftF u)
  have hℓ : ∀ u, IsCoCart P.proj (ℓ u) := fun u => P.liftCoCart u.x (liftF u)
  have hℓ_map : ∀ u, homCast rfl (invObj u).eq (P.proj.map (ℓ u)) = liftF u :=
    fun u => P.liftMap u.x (liftF u)
  -- Helper: projection of `α.fx ∘ ℓ v` equals `P.proj.map (ℓ u) ∘ id_cast`
  have hproj_sq : ∀ {u v : PullbackObj P.proj τ} (α : PullbackHom u v),
      P.proj.map (P.E.comp α.fx (ℓ v)) =
      S.comp (P.proj.map (ℓ u)) (homCast (invObj u).eq.symm (invObj v).eq.symm (S.id (τ.obj (finZero n)))) := by
    intro u v α
    apply homCast_inj u.eq (invObj v).eq
    rw [P.proj.map_comp, homCast_comp u.eq v.eq (invObj v).eq, α.comm,
      homCast_comp u.eq (invObj u).eq (invObj v).eq]
    have hlv : homCast v.eq (invObj v).eq (P.proj.map (ℓ v)) =
        τ.map (X := v.b) (Y := finZero n) PUnit.unit := by
      have h3 : homCast v.eq (invObj v).eq (P.proj.map (ℓ v)) =
          homCast v.eq rfl (homCast rfl (invObj v).eq (P.proj.map (ℓ v))) :=
        (homCast_trans rfl v.eq (invObj v).eq rfl _).symm
      rw [h3, hℓ_map v]; dsimp only [liftF]; rw [homCast_cancel]
    have hlu : homCast u.eq (invObj u).eq (P.proj.map (ℓ u)) =
        τ.map (X := u.b) (Y := finZero n) PUnit.unit := by
      have h3 : homCast u.eq (invObj u).eq (P.proj.map (ℓ u)) =
          homCast u.eq rfl (homCast rfl (invObj u).eq (P.proj.map (ℓ u))) :=
        (homCast_trans rfl u.eq (invObj u).eq rfl _).symm
      rw [h3, hℓ_map u]; dsimp only [liftF]; rw [homCast_cancel]
    have hmid : homCast (invObj u).eq (invObj v).eq
        (homCast (invObj u).eq.symm (invObj v).eq.symm (S.id (τ.obj (finZero n)))) =
        S.id (τ.obj (finZero n)) := homCast_cancel _ _ _
    rw [hlv, hlu, hmid, S.comp_id]
    exact (τ.map_comp α.fb (PUnit.unit : (IndiscreteGrpd n).Hom v.b (finZero n))).symm
  let invMap : ∀ {u v : PullbackObj P.proj τ}, PullbackHom u v → FiberHom (invObj u) (invObj v) :=
    fun {u v} α =>
      { fx := coCartFact (hℓ u) _ (P.E.comp α.fx (ℓ v)) (hproj_sq α)
        comm := by
          rw [coCartFact_proj (hℓ u), homCast_cancel] }
  let invFun : Functor (PullbackCat P.proj τ) (FiberCat P.proj (τ.obj (finZero n))) := {
    obj := invObj
    map := invMap
    map_id := fun u => by
      apply fiberHom_ext
      dsimp only [PullbackCat, FiberCat, invMap]
      symm
      apply coCartFact_uniq (hℓ u)
      · rw [P.E.comp_id, P.E.id_comp]
      · rw [P.proj.map_id]
        apply homCast_inj (invObj u).eq (invObj u).eq
        rw [homCast_id, homCast_cancel]
    map_comp := fun {u v w} α β => by
      apply fiberHom_ext
      dsimp only [PullbackCat, FiberCat, invMap]
      symm
      apply coCartFact_uniq (hℓ u)
      · rw [← P.E.comp_assoc, coCartFact_comp (hℓ u), P.E.comp_assoc,
          coCartFact_comp (hℓ v), ← P.E.comp_assoc]
      · rw [P.proj.map_comp, coCartFact_proj (hℓ u), coCartFact_proj (hℓ v)]
        apply homCast_inj (invObj u).eq (invObj w).eq
        rw [homCast_comp (invObj u).eq (invObj v).eq (invObj w).eq,
          homCast_cancel, homCast_cancel, homCast_cancel, S.id_comp]
  }
  -- Unit isomorphism: `Id ≅ invFun ∘ fiberInclJ`
  have hℓ_fib_proj : ∀ u : FiberObj P.proj (τ.obj (finZero n)),
      homCast u.eq (invObj ((fiberInclJ P.proj τ).obj u)).eq
        (P.proj.map (ℓ ((fiberInclJ P.proj τ).obj u))) = S.id (τ.obj (finZero n)) := by
    intro u
    let u' := (fiberInclJ P.proj τ).obj u
    have h3 : homCast u'.eq (invObj u').eq (P.proj.map (ℓ u')) =
        homCast u'.eq rfl (homCast rfl (invObj u').eq (P.proj.map (ℓ u'))) :=
      (homCast_trans rfl u'.eq (invObj u').eq rfl _).symm
    change homCast u'.eq (invObj u').eq (P.proj.map (ℓ u')) = S.id (τ.obj (finZero n))
    rw [h3, hℓ_map u']; dsimp only [liftF]; rw [homCast_cancel]
    exact τ.map_id (finZero n)
  let unitHom : NatTrans (Functor.idCat (FiberCat P.proj (τ.obj (finZero n))))
      (Functor.compCat (fiberInclJ P.proj τ) invFun) := {
    app := fun u => { fx := ℓ ((fiberInclJ P.proj τ).obj u), comm := hℓ_fib_proj u }
    naturality := fun {u v} f => by
      apply fiberHom_ext
      dsimp only [FiberCat, Functor.idCat, Functor.compCat, invFun, invMap, fiberInclJ]
      exact (coCartFact_comp (hℓ ((fiberInclJ P.proj τ).obj u)) _ _ _).symm
  }
  let unitInv : NatTrans (Functor.compCat (fiberInclJ P.proj τ) invFun)
      (Functor.idCat (FiberCat P.proj (τ.obj (finZero n)))) := {
    app := fun u =>
      { fx := coCartInv (hℓ ((fiberInclJ P.proj τ).obj u))
        comm := by
          have h0 := congrArg (homCast (invObj ((fiberInclJ P.proj τ).obj u)).eq u.eq)
            (coCartInv_proj (hℓ ((fiberInclJ P.proj τ).obj u)))
          have h1 := congrArg S.inv (hℓ_fib_proj u)
          rw [homCast_inv] at h1
          have hinv_id : S.inv (S.id (τ.obj (finZero n))) = S.id (τ.obj (finZero n)) := by
            have := S.comp_inv (S.id (τ.obj (finZero n)))
            rw [S.id_comp] at this; exact this
          rw [hinv_id] at h1
          exact h0.trans h1 }
    naturality := fun {u v} f => by
      apply fiberHom_ext
      change P.E.comp (invMap ((fiberInclJ P.proj τ).map f)).fx (coCartInv (hℓ _)) =
        P.E.comp (coCartInv (hℓ _)) f.fx
      have hnat := congrArg FiberHom.fx (unitHom.naturality f)
      dsimp only [FiberCat, Functor.idCat, Functor.compCat, unitHom] at hnat
      have hstep : ∀ {A B C D : P.E.Obj} (a : P.E.Hom A B) (b : P.E.Hom B D) (c : P.E.Hom C D)
          (ai : P.E.Hom B A) (ci : P.E.Hom D C) (g : P.E.Hom A C),
          P.E.comp a b = P.E.comp g c →
          P.E.comp ai a = P.E.id B →
          P.E.comp c ci = P.E.id C →
          P.E.comp b ci = P.E.comp ai g := fun a b c ai ci g hab hai hci => by
        rw [← P.E.id_comp (P.E.comp b ci), ← hai, P.E.comp_assoc, ← P.E.comp_assoc a b ci,
          hab, P.E.comp_assoc g c ci, hci, P.E.comp_id]
      exact hstep (ℓ ((fiberInclJ P.proj τ).obj u)) (invMap ((fiberInclJ P.proj τ).map f)).fx
        (ℓ ((fiberInclJ P.proj τ).obj v)) (coCartInv (hℓ ((fiberInclJ P.proj τ).obj u)))
        (coCartInv (hℓ ((fiberInclJ P.proj τ).obj v))) f.fx
        hnat.symm (coCartInv_comp _) (comp_coCartInv _)
  }
  -- Counit isomorphism: `fiberInclJ ∘ invFun ≅ Id`
  let counitHom : NatTrans (Functor.compCat invFun (fiberInclJ P.proj τ))
      (Functor.idCat (PullbackCat P.proj τ)) := {
    app := fun u =>
      { fb := PUnit.unit
        fx := coCartInv (hℓ u)
        comm := by
          change homCast (invObj u).eq u.eq (P.proj.map (coCartInv (hℓ u))) =
            τ.map (X := finZero n) (Y := u.b) PUnit.unit
          rw [coCartInv_proj (hℓ u)]
          have hlu : homCast u.eq (invObj u).eq (P.proj.map (ℓ u)) =
              τ.map (X := u.b) (Y := finZero n) PUnit.unit := by
            have h3 : homCast u.eq (invObj u).eq (P.proj.map (ℓ u)) =
                homCast u.eq rfl (homCast rfl (invObj u).eq (P.proj.map (ℓ u))) :=
              (homCast_trans rfl u.eq (invObj u).eq rfl _).symm
            rw [h3, hℓ_map u]; dsimp only [liftF]; rw [homCast_cancel]
          have h1 := congrArg S.inv hlu
          rw [homCast_inv] at h1
          rw [h1]
          have hcomp : S.comp (τ.map (X := u.b) (Y := finZero n) PUnit.unit)
              (τ.map (X := finZero n) (Y := u.b) PUnit.unit) = S.id (τ.obj u.b) :=
            (τ.map_comp (PUnit.unit : (IndiscreteGrpd n).Hom u.b (finZero n))
              (PUnit.unit : (IndiscreteGrpd n).Hom (finZero n) u.b)).symm.trans (τ.map_id u.b)
          have h2 := congrArg (fun k => S.comp (S.inv (τ.map (X := u.b) (Y := finZero n) PUnit.unit)) k) hcomp
          rw [← S.comp_assoc, S.inv_comp, S.id_comp, S.comp_id] at h2
          exact h2.symm }
    naturality := fun {u v} α => by
      dsimp only [PullbackCat, Functor.idCat, Functor.compCat, invFun, invMap, fiberInclJ]
      apply pullbackHom_ext
      · rfl
      have hc : P.E.comp (ℓ u) (invMap α).fx = P.E.comp α.fx (ℓ v) := coCartFact_comp (hℓ u) _ _ (hproj_sq α)
      have hstep : ∀ {A B C D : P.E.Obj} (a : P.E.Hom A B) (b : P.E.Hom B D) (c : P.E.Hom C D)
          (ai : P.E.Hom B A) (ci : P.E.Hom D C) (g : P.E.Hom A C),
          P.E.comp a b = P.E.comp g c →
          P.E.comp ai a = P.E.id B →
          P.E.comp c ci = P.E.id C →
          P.E.comp b ci = P.E.comp ai g := fun a b c ai ci g hab hai hci => by
        rw [← P.E.id_comp (P.E.comp b ci), ← hai, P.E.comp_assoc, ← P.E.comp_assoc a b ci,
          hab, P.E.comp_assoc g c ci, hci, P.E.comp_id]
      exact hstep (ℓ u) (invMap α).fx (ℓ v) (coCartInv (hℓ u)) (coCartInv (hℓ v)) α.fx
        hc (coCartInv_comp _) (comp_coCartInv _)
  }
  let counitInv : NatTrans (Functor.idCat (PullbackCat P.proj τ))
      (Functor.compCat invFun (fiberInclJ P.proj τ)) := {
    app := fun u =>
      { fb := PUnit.unit
        fx := ℓ u
        comm := by
          change homCast u.eq (invObj u).eq (P.proj.map (ℓ u)) =
            τ.map (X := u.b) (Y := finZero n) PUnit.unit
          have h3 : homCast u.eq (invObj u).eq (P.proj.map (ℓ u)) =
              homCast u.eq rfl (homCast rfl (invObj u).eq (P.proj.map (ℓ u))) :=
            (homCast_trans rfl u.eq (invObj u).eq rfl _).symm
          rw [h3, hℓ_map u]; dsimp only [liftF]; rw [homCast_cancel] }
    naturality := fun {u v} α => by
      dsimp only [PullbackCat, Functor.idCat, Functor.compCat, invFun, invMap, fiberInclJ]
      apply pullbackHom_ext
      · rfl
      exact (coCartFact_comp (hℓ u) _ _ _).symm
  }
  refine ⟨{
    toFun := fiberInclJ P.proj τ
    invFun := invFun
    unitIso := {
      hom := unitHom
      inv := unitInv
      hom_inv := fun u => by apply fiberHom_ext; exact comp_coCartInv (hℓ _)
      inv_hom := fun u => by apply fiberHom_ext; exact coCartInv_comp (hℓ _)
    }
    counitIso := {
      hom := counitHom
      inv := counitInv
      hom_inv := fun u => by
        dsimp only [PullbackCat, Functor.idCat, Functor.compCat, counitHom, counitInv]
        apply pullbackHom_ext; · rfl
        exact coCartInv_comp (hℓ u)
      inv_hom := fun u => by
        dsimp only [PullbackCat, Functor.idCat, Functor.compCat, counitHom, counitInv]
        apply pullbackHom_ext; · rfl
        exact comp_coCartInv (hℓ u)
    }
  }, rfl⟩

/-! ## Section 5: Pillar 3 — Global-from-Local Adjunction over a Groupoid -/

private theorem adj_unit_cancel {C D : Cat} {L : Functor C D} {R : Functor D C}
    (adj : Adjunction L R) {c : C.Obj} {d : D.Obj} {β₁ β₂ : D.Hom (L.obj c) d}
    (h : C.comp (adj.unit.app c) (R.map β₁) = C.comp (adj.unit.app c) (R.map β₂)) :
    β₁ = β₂ := by
  have h1 := congrArg (fun k => D.comp (L.map k) (adj.counit.app d)) h
  have hstep : ∀ β : D.Hom (L.obj c) d,
      D.comp (L.map (C.comp (adj.unit.app c) (R.map β))) (adj.counit.app d) = β := fun β => by
    have s1 : D.comp (L.map (C.comp (adj.unit.app c) (R.map β))) (adj.counit.app d) =
        D.comp (D.comp (L.map (adj.unit.app c)) (L.map (R.map β))) (adj.counit.app d) :=
      congrArg (fun k => D.comp k (adj.counit.app d)) (L.map_comp _ _)
    have s2 : D.comp (D.comp (L.map (adj.unit.app c)) (L.map (R.map β))) (adj.counit.app d) =
        D.comp (L.map (adj.unit.app c)) (D.comp (L.map (R.map β)) (adj.counit.app d)) :=
      D.comp_assoc _ _ _
    have s3 : D.comp (L.map (adj.unit.app c)) (D.comp (L.map (R.map β)) (adj.counit.app d)) =
        D.comp (L.map (adj.unit.app c)) (D.comp (adj.counit.app (L.obj c)) β) :=
      congrArg (D.comp (L.map (adj.unit.app c))) (adj.counit.naturality β)
    have s4 : D.comp (L.map (adj.unit.app c)) (D.comp (adj.counit.app (L.obj c)) β) =
        D.comp (D.comp (L.map (adj.unit.app c)) (adj.counit.app (L.obj c))) β :=
      (D.comp_assoc _ _ _).symm
    have s5 : D.comp (D.comp (L.map (adj.unit.app c)) (adj.counit.app (L.obj c))) β =
        D.comp (D.id (L.obj c)) β :=
      congrArg (fun k => D.comp k β) (adj.left_triangle c)
    exact ((((s1.trans s2).trans s3).trans s4).trans s5).trans (D.id_comp β)
  rw [hstep β₁, hstep β₂] at h1
  exact h1

private theorem adj_trans_eq {C D : Cat} {L : Functor C D} {R : Functor D C}
    (adj : Adjunction L R) {c : C.Obj} {d : D.Obj} (α : C.Hom c (R.obj d)) :
    C.comp (adj.unit.app c) (R.map (D.comp (L.map α) (adj.counit.app d))) = α := by
  have s1 : C.comp (adj.unit.app c) (R.map (D.comp (L.map α) (adj.counit.app d))) =
      C.comp (adj.unit.app c) (C.comp (R.map (L.map α)) (R.map (adj.counit.app d))) :=
    congrArg (C.comp (adj.unit.app c)) (R.map_comp _ _)
  have s2 : C.comp (adj.unit.app c) (C.comp (R.map (L.map α)) (R.map (adj.counit.app d))) =
      C.comp (C.comp (adj.unit.app c) (R.map (L.map α))) (R.map (adj.counit.app d)) :=
    (C.comp_assoc _ _ _).symm
  have s3 : C.comp (C.comp (adj.unit.app c) (R.map (L.map α))) (R.map (adj.counit.app d)) =
      C.comp (C.comp α (adj.unit.app (R.obj d))) (R.map (adj.counit.app d)) :=
    congrArg (fun k => C.comp k (R.map (adj.counit.app d))) (adj.unit.naturality α).symm
  have s4 : C.comp (C.comp α (adj.unit.app (R.obj d))) (R.map (adj.counit.app d)) =
      C.comp α (C.comp (adj.unit.app (R.obj d)) (R.map (adj.counit.app d))) :=
    C.comp_assoc _ _ _
  have s5 : C.comp α (C.comp (adj.unit.app (R.obj d)) (R.map (adj.counit.app d))) =
      C.comp α (C.id (R.obj d)) :=
    congrArg (C.comp α) (adj.right_triangle d)
  exact ((((s1.trans s2).trans s3).trans s4).trans s5).trans (C.comp_id α)

private theorem pillar3_global_rel_adj (S : Groupoid) (P Q : CoCartFib S.toCat)
    (U : CoCartFunctor P Q)
    (Fs : ∀ s : S.Obj, Functor (FiberCat Q.proj s) (FiberCat P.proj s))
    (adjs : ∀ s : S.Obj, Adjunction (Fs s) (fiberFunctor U s)) :
    ∃ F : CoCartFunctor Q P, Nonempty (RelAdjunction F U) := by
  -- Object assignment of F: on `d : Q.E.Obj`, apply `Fs (Q.proj.obj d)` to `⟨d, rfl⟩`
  let FobjFib : ∀ d : Q.E.Obj, FiberObj P.proj (Q.proj.obj d) :=
    fun d => (Fs (Q.proj.obj d)).obj ⟨d, rfl⟩
  let Fobj : Q.E.Obj → P.E.Obj := fun d => (FobjFib d).x
  have Fover : ∀ d : Q.E.Obj, P.proj.obj (Fobj d) = Q.proj.obj d :=
    fun d => (FobjFib d).eq
  -- Vertical unit `η d : d → U (F d)` in `Q.E`
  let η : ∀ d : Q.E.Obj, Q.E.Hom d (U.functor.obj (Fobj d)) :=
    fun d => ((adjs (Q.proj.obj d)).unit.app ⟨d, rfl⟩).fx
  have hη_vert : ∀ d : Q.E.Obj,
      homCast rfl ((U.overObj (Fobj d)).trans (Fover d)) (Q.proj.map (η d)) =
      S.id (Q.proj.obj d) :=
    fun d => ((adjs (Q.proj.obj d)).unit.app ⟨d, rfl⟩).comm
  -- Helper: fiber adjunction transpose uniqueness
  have hfib_uniq : ∀ (s : S.Obj) (d : (FiberCat Q.proj s).Obj) (e : (FiberCat P.proj s).Obj)
      (β₁ β₂ : (FiberCat P.proj s).Hom ((Fs s).obj d) e),
      (FiberCat Q.proj s).comp ((adjs s).unit.app d) ((fiberFunctor U s).map β₁) =
      (FiberCat Q.proj s).comp ((adjs s).unit.app d) ((fiberFunctor U s).map β₂) →
      β₁ = β₂ := fun s _ _ _ _ h => adj_unit_cancel (adjs s) h
  -- Global universal property: for any `d : Q.E.Obj`, `e : P.E.Obj`, `α : d → U e`,
  -- there exists a unique `β : F d → e` with `η d ∘ U β = α` (and `p(β) = q(α)`).
  have hglob : ∀ (d : Q.E.Obj) (e : P.E.Obj) (α : Q.E.Hom d (U.functor.obj e)),
      ∃ β : P.E.Hom (Fobj d) e,
        Q.E.comp (η d) (U.functor.map β) = α ∧
        homCast (Fover d) (U.overObj e).symm (P.proj.map β) = Q.proj.map α ∧
        ∀ β' : P.E.Hom (Fobj d) e, Q.E.comp (η d) (U.functor.map β') = α → β' = β := by
    intro d e α
    let s := Q.proj.obj d
    let g : S.Hom s (P.proj.obj e) := homCast rfl (U.overObj e) (Q.proj.map α)
    let ginv : S.Hom (P.proj.obj e) s := S.inv g
    let e' := P.liftObj e ginv
    let ℓ : P.E.Hom e e' := P.liftHom e ginv
    have hℓ : IsCoCart P.proj ℓ := P.liftCoCart e ginv
    have he'_eq : P.proj.obj e' = s := P.liftProj e ginv
    have hℓ_map : homCast rfl he'_eq (P.proj.map ℓ) = ginv := P.liftMap e ginv
    -- `α' := α ∘ U ℓ : d → U e'` is vertical over `s`
    have hα'_vert : homCast rfl ((U.overObj e').trans he'_eq)
        (Q.proj.map (Q.E.comp α (U.functor.map ℓ))) = S.id s := by
      rw [Q.proj.map_comp, homCast_comp rfl (U.overObj e) ((U.overObj e').trans he'_eq),
        homCast_trans (U.overObj e) rfl (U.overObj e') he'_eq, U.overMap ℓ, hℓ_map]
      exact S.comp_inv g
    let d_fib : (FiberCat Q.proj s).Obj := ⟨d, rfl⟩
    let e'_fib : (FiberCat P.proj s).Obj := ⟨e', he'_eq⟩
    let α' : (FiberCat Q.proj s).Hom d_fib ((fiberFunctor U s).obj e'_fib) :=
      { fx := Q.E.comp α (U.functor.map ℓ), comm := hα'_vert }
    -- Fiber transpose `β' : F d → e'` in `FiberCat P.proj s`
    let β'_fib : (FiberCat P.proj s).Hom ((Fs s).obj d_fib) e'_fib :=
      (FiberCat P.proj s).comp ((Fs s).map α') ((adjs s).counit.app e'_fib)
    have hβ'_tr : Q.E.comp (η d) (U.functor.map β'_fib.fx) = Q.E.comp α (U.functor.map ℓ) :=
      congrArg FiberHom.fx (adj_trans_eq (adjs s) α')
    let β : P.E.Hom (Fobj d) e := P.E.comp β'_fib.fx (coCartInv hℓ)
    have hβ_tr : Q.E.comp (η d) (U.functor.map β) = α := by
      dsimp only [β]
      rw [U.functor.map_comp, ← Q.E.comp_assoc, hβ'_tr, Q.E.comp_assoc,
        ← U.functor.map_comp, comp_coCartInv hℓ, U.functor.map_id, Q.E.comp_id]
    have hβ_proj : homCast (Fover d) (U.overObj e).symm (P.proj.map β) = Q.proj.map α := by
      have h1 := congrArg Q.proj.map hβ_tr
      rw [Q.proj.map_comp] at h1
      have h2 := congrArg (homCast rfl rfl) h1
      rw [homCast_comp rfl ((U.overObj (Fobj d)).trans (Fover d)) rfl,
        homCast_rfl, hη_vert d, S.id_comp] at h2
      rw [← h2]
      have h3 : homCast ((U.overObj (Fobj d)).trans (Fover d)) rfl (Q.proj.map (U.functor.map β)) =
          homCast (Fover d) (U.overObj e).symm (P.proj.map β) := by
        rw [← U.overMap β]
        have ht : ∀ {a b c d_o e_o : S.Obj} (h1 : a = b) (h2 : b = c) (h3 : d_o = e_o)
            (k : S.Hom a d_o),
            homCast (h1.trans h2) rfl k = homCast h2 h3.symm (homCast h1 h3 k) := by
          intro a b c d_o e_o h1 h2 h3 k; subst h1; subst h2; subst h3; rfl
        exact ht (U.overObj (Fobj d)) (Fover d) (U.overObj e) _
      exact h3.symm
    refine ⟨β, hβ_tr, hβ_proj, ?_⟩
    intro β' hβ'
    -- Show `β' ∘ ℓ` is vertical over `s`
    have hβ'ℓ_vert : homCast (Fover d) he'_eq (P.proj.map (P.E.comp β' ℓ)) = S.id s := by
      have hqβ' : homCast (Fover d) (U.overObj e).symm (P.proj.map β') = Q.proj.map α := by
        have h1 := congrArg Q.proj.map hβ'
        rw [Q.proj.map_comp] at h1
        have h2 := congrArg (homCast rfl rfl) h1
        rw [homCast_comp rfl ((U.overObj (Fobj d)).trans (Fover d)) rfl,
          homCast_rfl, hη_vert d, S.id_comp] at h2
        rw [← h2, ← U.overMap β']
        have ht : ∀ {a b c d_o e_o : S.Obj} (h1 : a = b) (h2 : b = c) (h3 : d_o = e_o)
            (k : S.Hom a d_o),
            homCast (h1.trans h2) rfl k = homCast h2 h3.symm (homCast h1 h3 k) := by
          intro a b c d_o e_o h1 h2 h3 k; subst h1; subst h2; subst h3; rfl
        exact (ht (U.overObj (Fobj d)) (Fover d) (U.overObj e) _).symm
      rw [P.proj.map_comp, homCast_comp (Fover d) rfl he'_eq, hℓ_map]
      have hβ'_g : homCast (Fover d) rfl (P.proj.map β') = g := by
        dsimp only [g]
        rw [← hqβ']
        have ht : ∀ {a b c d_o : S.Obj} (h1 : a = b) (h2 : c = d_o) (k : S.Hom a d_o),
            homCast rfl h2 (homCast h1 h2.symm k) = homCast h1 rfl k := by
          intro a b c d_o h1 h2 k; subst h1; subst h2; rfl
        exact (ht (Fover d) (U.overObj e) _).symm
      rw [hβ'_g]; exact S.comp_inv g
    let β'ℓ_fib : FiberHom (FobjFib d) e'_fib :=
      { fx := P.E.comp β' ℓ, comm := hβ'ℓ_vert }
    have hsame : (FiberCat Q.proj s).comp ((adjs s).unit.app ⟨d, rfl⟩)
        ((fiberFunctor U s).map β'ℓ_fib) =
        (FiberCat Q.proj s).comp ((adjs s).unit.app ⟨d, rfl⟩)
        ((fiberFunctor U s).map β'_fib) := by
      apply fiberHom_ext
      change Q.E.comp (η d) (U.functor.map (P.E.comp β' ℓ)) =
        Q.E.comp (η d) (U.functor.map β'_fib.fx)
      rw [U.functor.map_comp, ← Q.E.comp_assoc, hβ', hβ'_tr]
    have hfib_eq : P.E.comp β' ℓ = β'_fib.fx :=
      congrArg FiberHom.fx (hfib_uniq s ⟨d, rfl⟩ e'_fib β'ℓ_fib β'_fib hsame)
    have hcancel := congrArg (fun k => P.E.comp k (coCartInv hℓ)) hfib_eq
    rw [P.E.comp_assoc, comp_coCartInv hℓ, P.E.comp_id] at hcancel
    exact hcancel
  -- Extract canonical transpose `globTr d e α : Fobj d → e`
  let globTr : ∀ (d : Q.E.Obj) (e : P.E.Obj), Q.E.Hom d (U.functor.obj e) → P.E.Hom (Fobj d) e :=
    fun d e α => Classical.choose (hglob d e α)
  have hTr_eq : ∀ (d : Q.E.Obj) (e : P.E.Obj) (α : Q.E.Hom d (U.functor.obj e)),
      Q.E.comp (η d) (U.functor.map (globTr d e α)) = α :=
    fun d e α => (Classical.choose_spec (hglob d e α)).1
  have hTr_proj : ∀ (d : Q.E.Obj) (e : P.E.Obj) (α : Q.E.Hom d (U.functor.obj e)),
      homCast (Fover d) (U.overObj e).symm (P.proj.map (globTr d e α)) = Q.proj.map α :=
    fun d e α => (Classical.choose_spec (hglob d e α)).2.1
  have hTr_uniq : ∀ (d : Q.E.Obj) (e : P.E.Obj) (α : Q.E.Hom d (U.functor.obj e))
      (β' : P.E.Hom (Fobj d) e),
      Q.E.comp (η d) (U.functor.map β') = α → β' = globTr d e α :=
    fun d e α => (Classical.choose_spec (hglob d e α)).2.2
  -- Build global functor `F : Q.E → P.E`
  let Fmap : ∀ {d₁ d₂ : Q.E.Obj}, Q.E.Hom d₁ d₂ → P.E.Hom (Fobj d₁) (Fobj d₂) :=
    fun {d₁ d₂} f => globTr d₁ (Fobj d₂) (Q.E.comp f (η d₂))
  let Ffun : Functor Q.E P.E := {
    obj := Fobj
    map := Fmap
    map_id := fun d => by
      symm
      apply hTr_uniq d (Fobj d) (Q.E.comp (Q.E.id d) (η d))
      rw [U.functor.map_id, Q.E.comp_id, Q.E.id_comp]
    map_comp := fun {d₁ d₂ d₃} f g => by
      symm
      apply hTr_uniq d₁ (Fobj d₃) (Q.E.comp (Q.E.comp f g) (η d₃))
      rw [U.functor.map_comp, ← Q.E.comp_assoc, hTr_eq d₁ (Fobj d₂),
        Q.E.comp_assoc, hTr_eq d₂ (Fobj d₃), ← Q.E.comp_assoc]
  }
  -- `Ffun` lies strictly over `S` and preserves coCartesian morphisms (all are isomorphisms over `S`)
  let Fcc : CoCartFunctor Q P := {
    functor := Ffun
    overObj := Fover
    overMap := fun {d₁ d₂} f => by
      have h1 := hTr_proj d₁ (Fobj d₂) (Q.E.comp f (η d₂))
      rw [Q.proj.map_comp] at h1
      have h2 := congrArg (homCast rfl ((U.overObj (Fobj d₂)).trans (Fover d₂))) h1
      rw [homCast_comp rfl rfl ((U.overObj (Fobj d₂)).trans (Fover d₂)),
        homCast_rfl, hη_vert d₂, S.comp_id] at h2
      have h3 : homCast rfl ((U.overObj (Fobj d₂)).trans (Fover d₂))
          (homCast (Fover d₁) (U.overObj (Fobj d₂)).symm (P.proj.map (Fmap f))) =
          homCast (Fover d₁) (Fover d₂) (P.proj.map (Fmap f)) := by
        have ht : ∀ {a b c d_o e_o : S.Obj} (h1 : a = b) (h2 : c = d_o) (h3 : d_o = e_o)
            (k : S.Hom a d_o),
            homCast rfl (h2.trans h3) (homCast h1 h2.symm k) = homCast h1 h3 k := by
          intro a b c d_o e_o h1 h2 h3 k; subst h1; subst h2; subst h3; rfl
        exact ht (Fover d₁) (U.overObj (Fobj d₂)) (Fover d₂) _
      rw [h3] at h2
      exact h2
    presCoCart := fun {X Y} ℓ hℓ {Z} => by
      have hiso := coCart_is_iso (S := S) (P := Q) hℓ
      exact iso_isCoCart (p := P.proj) (Ffun.map ℓ) (Ffun.map (coCartInv hℓ))
        (by rw [← Ffun.map_comp, hiso.1, Ffun.map_id])
        (by rw [← Ffun.map_comp, hiso.2, Ffun.map_id])
  }
  -- Counit `ε e := globTr (U e) e (id (U e))`
  let ε : ∀ e : P.E.Obj, P.E.Hom (Fobj (U.functor.obj e)) e :=
    fun e => globTr (U.functor.obj e) e (Q.E.id (U.functor.obj e))
  let adj : Adjunction Fcc.functor U.functor := {
    unit := {
      app := η
      naturality := fun {d₁ d₂} f => (hTr_eq d₁ (Fobj d₂) (Q.E.comp f (η d₂))).symm
    }
    counit := {
      app := ε
      naturality := fun {e₁ e₂} g => by
        have hL : Q.E.comp (η (U.functor.obj e₁)) (U.functor.map (P.E.comp (Ffun.map (U.functor.map g)) (ε e₂))) =
            U.functor.map g := by
          rw [U.functor.map_comp, ← Q.E.comp_assoc, hTr_eq (U.functor.obj e₁) (Fobj (U.functor.obj e₂)),
            Q.E.comp_assoc, hTr_eq (U.functor.obj e₂) e₂, Q.E.comp_id]
        have hR : Q.E.comp (η (U.functor.obj e₁)) (U.functor.map (P.E.comp (ε e₁) g)) =
            U.functor.map g := by
          rw [U.functor.map_comp, ← Q.E.comp_assoc, hTr_eq (U.functor.obj e₁) e₁, Q.E.id_comp]
        exact (hTr_uniq _ _ _ _ hL).trans (hTr_uniq _ _ _ _ hR).symm
    }
    left_triangle := fun d => by
      have hL : Q.E.comp (η d) (U.functor.map (P.E.comp (Ffun.map (η d)) (ε (Fobj d)))) = η d := by
        rw [U.functor.map_comp, ← Q.E.comp_assoc, hTr_eq d (Fobj (U.functor.obj (Fobj d))),
          Q.E.comp_assoc, hTr_eq (U.functor.obj (Fobj d)) (Fobj d), Q.E.comp_id]
      have hR : Q.E.comp (η d) (U.functor.map (P.E.id (Fobj d))) = η d := by
        rw [U.functor.map_id, Q.E.comp_id]
      exact (hTr_uniq _ _ _ _ hL).trans (hTr_uniq _ _ _ _ hR).symm
    right_triangle := fun e => hTr_eq (U.functor.obj e) e (Q.E.id (U.functor.obj e))
  }
  refine ⟨Fcc, ⟨{
    adj := adj
    unit_vert := hη_vert
    counit_vert := fun e => by
      have h1 := hTr_proj (U.functor.obj e) e (Q.E.id (U.functor.obj e))
      rw [Q.proj.map_id] at h1
      have h2 := congrArg (homCast (U.overObj e) (U.overObj e)) h1
      rw [homCast_id] at h2
      have h3 : homCast (U.overObj e) (U.overObj e)
          (homCast (Fover (U.functor.obj e)) (U.overObj e).symm (P.proj.map (ε e))) =
          homCast ((Fover (U.functor.obj e)).trans (U.overObj e)) rfl (P.proj.map (ε e)) := by
        have ht : ∀ {a b c : S.Obj} (h1 : a = b) (h2 : b = c) (k : S.Hom a c),
            homCast h2 h2 (homCast h1 h2.symm k) = homCast (h1.trans h2) rfl k := by
          intro a b c h1 h2 k; subst h1; subst h2; rfl
        exact ht (Fover (U.functor.obj e)) (U.overObj e) _
      rw [h3] at h2
      exact h2
  }⟩⟩

private def pillar3_section_adj {S : Cat} {P Q : CoCartFib S}
    {F : CoCartFunctor Q P} {U : CoCartFunctor P Q}
    (rel : RelAdjunction F U) :
    Adjunction (sectionPostcomp F) (sectionPostcomp U) where
  unit := {
    app := fun σ =>
      { nt :=
          { app := fun s => rel.adj.unit.app (σ.sec.obj s)
            naturality := fun {s t} f => rel.adj.unit.naturality (σ.sec.map f) }
        vert := fun s => by
          have h1 := rel.unit_vert (σ.sec.obj s)
          have h2 := congrArg (homCast (σ.overObj s) (σ.overObj s)) h1
          rw [homCast_id] at h2
          have ht : ∀ {b c d : S.Obj} (h2 : c = d) (h3 : d = b) (h4 : b = s)
              (k : S.Hom b c),
              homCast h4 h4 (homCast rfl (h2.trans h3) k) =
              homCast h4 (h2.trans (h3.trans h4)) k := by
            intro b c d h2 h3 h4 k; subst h2; subst h3; subst h4; rfl
          have h3 : homCast (σ.overObj s) (σ.overObj s)
              (homCast rfl ((U.overObj (F.functor.obj (σ.sec.obj s))).trans (F.overObj (σ.sec.obj s)))
                (Q.proj.map (rel.adj.unit.app (σ.sec.obj s)))) =
              homCast (σ.overObj s)
                ((U.overObj (F.functor.obj (σ.sec.obj s))).trans
                  ((F.overObj (σ.sec.obj s)).trans (σ.overObj s)))
                (Q.proj.map (rel.adj.unit.app (σ.sec.obj s))) :=
            ht (U.overObj _) (F.overObj _) (σ.overObj s) _
          dsimp only [Functor.idCat, Functor.compCat, sectionPostcomp]
          rw [← h3]; exact h2 }
    naturality := fun {σ₁ σ₂} α => by
      apply sectionHom_ext
      intro s
      exact rel.adj.unit.naturality (α.nt.app s)
  }
  counit := {
    app := fun τ =>
      { nt :=
          { app := fun s => rel.adj.counit.app (τ.sec.obj s)
            naturality := fun {s t} f => rel.adj.counit.naturality (τ.sec.map f) }
        vert := fun s => by
          have h1 := rel.counit_vert (τ.sec.obj s)
          have h2 := congrArg (homCast (τ.overObj s) (τ.overObj s)) h1
          rw [homCast_id] at h2
          have ht : ∀ {a b c : S.Obj} (h1 : a = b) (h2 : b = c) (h3 : c = s)
              (k : S.Hom a c),
              homCast h3 h3 (homCast (h1.trans h2) rfl k) =
              homCast (h1.trans (h2.trans h3)) h3 k := by
            intro a b c h1 h2 h3 k; subst h1; subst h2; subst h3; rfl
          have h3 : homCast (τ.overObj s) (τ.overObj s)
              (homCast ((F.overObj (U.functor.obj (τ.sec.obj s))).trans (U.overObj (τ.sec.obj s))) rfl
                (P.proj.map (rel.adj.counit.app (τ.sec.obj s)))) =
              homCast ((F.overObj (U.functor.obj (τ.sec.obj s))).trans
                  ((U.overObj (τ.sec.obj s)).trans (τ.overObj s)))
                (τ.overObj s)
                (P.proj.map (rel.adj.counit.app (τ.sec.obj s))) :=
            ht (F.overObj _) (U.overObj _) (τ.overObj s) _
          dsimp only [Functor.idCat, Functor.compCat, sectionPostcomp]
          rw [← h3]; exact h2 }
    naturality := fun {τ₁ τ₂} α => by
      apply sectionHom_ext
      intro s
      exact rel.adj.counit.naturality (α.nt.app s)
  }
  left_triangle := fun σ => by
    apply sectionHom_ext
    intro s
    exact rel.adj.left_triangle (σ.sec.obj s)
  right_triangle := fun τ => by
    apply sectionHom_ext
    intro s
    exact rel.adj.right_triangle (τ.sec.obj s)

/-! ## Section 6: Pillar 4 — Counterexample over `Δ¹` (Necessity of Groupoid Hypothesis) -/

/-- Total category of the counterexample coCartesian fibration over `Δ¹`:
    - Fiber over `0`: `{false ≤ true}` (initial object `false`);
    - Fiber over `1`: `{false ≤ true}` (initial object `false`);
    - Pushforward `0 → 1`: sends both `false` and `true` to `true` (does NOT preserve initial object!). -/
private def ceTotalCat : Cat where
  Obj := Fin 2 × Bool
  Hom := fun u v =>
    PLift (u.1.val ≤ v.1.val ∧
      (u.1.val = v.1.val → u.2 = true → v.2 = true) ∧
      (u.1.val < v.1.val → v.2 = true))
  id := fun u => ⟨⟨Nat.le_refl u.1.val, fun _ h => h, fun h => absurd h (Nat.lt_irrefl _)⟩⟩
  comp := fun {u v w} f g =>
    ⟨⟨Nat.le_trans f.down.1 g.down.1,
      fun heq hb => by
        have hf := f.down.1; have hg := g.down.1
        have h1 : u.1.val = v.1.val := by omega
        have h2 : v.1.val = w.1.val := by omega
        exact g.down.2.1 h2 (f.down.2.1 h1 hb),
      fun hlt => by
        have hf := f.down.1; have hg := g.down.1
        match Nat.decEq v.1.val w.1.val with
        | isTrue heq =>
          have h1 : u.1.val < v.1.val := by omega
          exact g.down.2.1 heq (f.down.2.2 h1)
        | isFalse hne =>
          have h2 : v.1.val < w.1.val := by omega
          exact g.down.2.2 h2⟩⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

private def ceProj : Functor ceTotalCat (SimplexCat 1) where
  obj := fun u => u.1
  map := fun f => ⟨f.down.1⟩
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

private def ceFibP : CoCartFib (SimplexCat 1) where
  E := ceTotalCat
  proj := ceProj
  liftObj := fun u {t} _ => (t, if u.1.val < t.val then true else u.2)
  liftProj := fun _ {_} _ => rfl
  liftHom := fun u {t} f =>
    ⟨⟨f.down,
      fun heq hb => by
        dsimp only at heq
        have hnot : ¬ (u.1.val < t.val) := by omega
        rw [if_neg hnot]; exact hb,
      fun hlt => by rw [if_pos hlt]⟩⟩
  liftMap := fun _ {_} _ => rfl
  liftCoCart := fun u {t} f {Z} h g _ => by
    have hf : u.1.val ≤ t.val := f.down
    have hh : t.val ≤ Z.1.val := h.down
    refine ⟨⟨⟨hh, ?_, ?_⟩⟩, rfl, rfl, fun _ _ _ => rfl⟩
    · intro heq_tZ hb
      dsimp only at heq_tZ hb
      by_cases hlt : u.1.val < t.val
      · exact g.down.2.2 (by omega)
      · rw [if_neg hlt] at hb
        have heq_ut : u.1.val = t.val := by omega
        exact g.down.2.1 (heq_ut.trans heq_tZ) hb
    · intro hlt_tZ
      dsimp only at hlt_tZ
      exact g.down.2.2 (by omega)

private def ceFibQ : CoCartFib (SimplexCat 1) := trivialCoCartFib (SimplexCat 1)

private def ceU : CoCartFunctor ceFibP ceFibQ where
  functor := ceProj
  overObj := fun _ => rfl
  overMap := fun _ => rfl
  presCoCart := fun {X Y} ℓ _ {Z} h g hg =>
    ⟨h, by exact hg.symm, rfl, fun _ _ hu' => hu'⟩

private theorem pillar4_counterexample :
    ∃ (P Q : CoCartFib (SimplexCat 1)) (U : CoCartFunctor P Q),
      (∀ s : (SimplexCat 1).Obj,
         ∃ Fs : Functor (FiberCat Q.proj s) (FiberCat P.proj s),
           Nonempty (Adjunction Fs (fiberFunctor U s))) ∧
      ¬ ∃ F : CoCartFunctor Q P, Nonempty (RelAdjunction F U) := by
  refine ⟨ceFibP, ceFibQ, ceU, ?_, ?_⟩
  · -- Each fiber `s ∈ {0, 1}` has initial object `(s, false)`, giving a left adjoint to `U_s`
    intro s
    let initObj : FiberObj ceFibP.proj s := { x := (s, false), eq := rfl }
    let Fs : Functor (FiberCat ceFibQ.proj s) (FiberCat ceFibP.proj s) := {
      obj := fun _ => initObj
      map := fun _ => (FiberCat ceFibP.proj s).id initObj
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl
    }
    let adj : Adjunction Fs (fiberFunctor ceU s) := {
      unit := {
        app := fun u =>
          { fx := ⟨by
              have hu : u.x = s := u.eq
              change u.x.val ≤ s.val
              rw [hu]; exact Nat.le_refl s.val⟩
            comm := rfl }
        naturality := fun _ => rfl
      }
      counit := {
        app := fun e =>
          { fx := ⟨⟨by
              have he : e.x.1 = s := e.eq
              change s.val ≤ e.x.1.val
              rw [he]; exact Nat.le_refl s.val,
              fun _ h => Bool.noConfusion h,
              fun hlt => by
                have he : e.x.1 = s := e.eq
                change s.val < e.x.1.val at hlt
                rw [he] at hlt; exact absurd hlt (Nat.lt_irrefl _)⟩⟩
            comm := rfl }
        naturality := fun _ => rfl
      }
      left_triangle := fun _ => rfl
      right_triangle := fun _ => rfl
    }
    exact ⟨Fs, ⟨adj⟩⟩
  · -- No `F : CoCartFunctor Q P` can admit a relative adjunction `F ⊣ U` over `Δ¹`!
    rintro ⟨F, ⟨rel⟩⟩
    let s0 : Fin 2 := ⟨0, by decide⟩
    let s1 : Fin 2 := ⟨1, by decide⟩
    -- By counit at `(s1, false)`, `F(s1)` must have second component `false`
    let counit1 := rel.adj.counit.app (s1, false)
    have hF1_proj : (F.functor.obj s1).1 = s1 := F.overObj s1
    have hF1_false : (F.functor.obj s1).2 = false := by
      cases hb : (F.functor.obj s1).2 with
      | false => rfl
      | true =>
        have hfalse : false = true :=
          counit1.down.2.1 (congrArg Fin.val hF1_proj) hb
        exact Bool.noConfusion hfalse
    -- By functoriality of `F` on `0 ≤ 1`, `F(0 → 1)` goes from `(0, b0)` to `(1, b1)`, forcing `b1 = true`!
    let f01 : (SimplexCat 1).Hom s0 s1 := ⟨Nat.zero_le 1⟩
    let Ff01 := F.functor.map f01
    have hF0_proj : (F.functor.obj s0).1 = s0 := F.overObj s0
    have hlt01 : (F.functor.obj s0).1.val < (F.functor.obj s1).1.val := by
      rw [hF0_proj, hF1_proj]; exact Nat.zero_lt_one
    have hF1_true : (F.functor.obj s1).2 = true := Ff01.down.2.2 hlt01
    rw [hF1_false] at hF1_true
    exact Bool.noConfusion hF1_true

end OMA.P_mo_436458

/-! ## Section 7: Final Solution Assembly -/

theorem OMA.solution : type_of% @OMA.S_mo_436458.main :=
  ⟨⟨OMA.P_mo_436458.pillar1_refutation,
    OMA.P_mo_436458.pillar1_witness⟩,
   ⟨OMA.P_mo_436458.pillar2_extend,
    OMA.P_mo_436458.pillar2_equiv⟩,
   fun S P Q U Fs adjs =>
     let ⟨F, ⟨rel⟩⟩ := OMA.P_mo_436458.pillar3_global_rel_adj S P Q U Fs adjs
     ⟨⟨F, ⟨rel⟩⟩, ⟨OMA.S_mo_436458.sectionPostcomp F, ⟨OMA.P_mo_436458.pillar3_section_adj rel⟩⟩⟩,
   OMA.P_mo_436458.pillar4_counterexample⟩
