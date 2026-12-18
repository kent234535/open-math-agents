import OMAStatements.S_mo_83351
import Mathlib.Init

/-!
# Complete First-Principles Proof for MO-83351 (Canonical Topology for Big Infinity Topoi)

Proves all four parts of the main theorem using only `Mathlib.Init` and standard Lean axioms
(`[propext, Classical.choice, Quot.sound]`):
1. Construction and universal subcanonicity of `canTopology C` for `SimpCat.{0}` and `SimpCat.{1}`.
2. Simplicial Yoneda lemma `pshMapSSet (simpYoneda C W) F ≅ F.obj W`.
3. Big-site equivalence `Sh_{J_can}(simpPShCat G) ≃ simpPShCat G` via small-representable
   sieves `repSieve G X` and cotensor preservation.
4. Strict fineness of `CanCov` over `trivTopology` on `SSet = simpPShCat UnitCat` and
   separation of `trivTopology`-sheaves from `CanCov`-sheaves.
-/

open OMA.S_mo_83351

/-! ### 1. Basic Extensionality & Simplicial Category Lemmas -/

private theorem simplexMap_ext {m n : Nat} {f g : SimplexMap m n}
    (h : ∀ i : Fin (m + 1), f.toFun i = g.toFun i) : f = g := by
  cases f with
  | mk f hf =>
    cases g with
    | mk g hg =>
      have hfg : f = g := funext h
      subst hfg
      rfl

private theorem toZeroMap_zero : toZeroMap 0 = SimplexMap.id 0 := by
  apply simplexMap_ext
  intro i
  exact Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt)).symm

private theorem toZeroMap_comp {m n : Nat} (σ : SimplexMap m n) :
    SimplexMap.comp (toZeroMap n) σ = toZeroMap m := by
  apply simplexMap_ext
  intro _
  rfl

private theorem ssetHom_ext {A B : SSet} {f g : SSetHom A B}
    (h : ∀ q x, f.toFun q x = g.toFun q x) : f = g := by
  cases f with
  | mk f hf =>
    cases g with
    | mk g hg =>
      have hfg : f = g := funext (fun q => funext (h q))
      subst hfg
      rfl

private theorem simpPShHom_ext.{u} {C : SimpCat.{u}} {F G : SimpPSh C} {α β : SimpPShHom F G}
    (h : ∀ X q x, α.toFun X q x = β.toFun X q x) : α = β := by
  cases α with
  | mk f hf1 hf2 =>
    cases β with
    | mk g hg1 hg2 =>
      have hfg : f = g := funext (fun X => funext (fun q => funext (h X q)))
      subst hfg
      rfl

private theorem pshMapSimplex_ext.{u} {C : SimpCat.{u}} {F G : SimpPSh C} {q : Nat}
    {η₁ η₂ : PShMapSimplex F G q}
    (h : ∀ X r x σ, η₁.toFun X r x σ = η₂.toFun X r x σ) : η₁ = η₂ := by
  cases η₁ with
  | mk f hf1 hf2 =>
    cases η₂ with
    | mk g hg1 hg2 =>
      have hfg : f = g := funext (fun X => funext (fun r => funext (fun x => funext (h X r x))))
      subst hfg
      rfl

private theorem matchFam_ext.{u} {C : SimpCat.{u}} {F : SimpPSh C} {U : C.Obj} {S : Sieve C U}
    {q : Nat} {m₁ m₂ : MatchFam F S q}
    (h : ∀ {V : C.Obj} (f : (C.Hom V U).obj 0) (hf : S.mem f), m₁.val f hf = m₂.val f hf) :
    m₁ = m₂ := by
  cases m₁ with
  | mk v1 c1 =>
    cases m₂ with
    | mk v2 c2 =>
      have hv : @v1 = @v2 := funext (fun _ => funext (fun f => funext (fun hf => h f hf)))
      subst hv
      rfl

private theorem matchFam_val_eq.{u} {C : SimpCat.{u}} {F : SimpPSh C} {U V : C.Obj}
    {S : Sieve C U} {q : Nat} (m : MatchFam F S q)
    {k₁ k₂ : (C.Hom V U).obj 0} (hk : k₁ = k₂) (h1 : S.mem k₁) (h2 : S.mem k₂) :
    m.val k₁ h1 = m.val k₂ h2 := by
  subst hk
  rfl

private theorem map_comp0.{u} {C : SimpCat.{u}} {A B D : C.Obj} (q : Nat)
    (f : (C.Hom B D).obj 0) (g : (C.Hom A B).obj 0) :
    C.comp.toFun q ((C.Hom B D).map (toZeroMap q) f, (C.Hom A B).map (toZeroMap q) g) =
      (C.Hom A D).map (toZeroMap q) (C.comp0 f g) :=
  C.comp.nat (toZeroMap q) (f, g)

private theorem smallPSh_act_id (G : SmallCat) (U : SimpPSh (smallCatToSimp G))
    (g : G.Obj) (r : Nat) (u : (U.obj g).obj r) :
    U.act r (G.id g) u = u :=
  U.act_id g r u

private theorem smallPSh_act_comp (G : SmallCat) (U : SimpPSh (smallCatToSimp G))
    {g₁ g₂ g₃ : G.Obj} (r : Nat) (f : G.Hom g₂ g₃) (h : G.Hom g₁ g₂) (u : (U.obj g₃).obj r) :
    U.act r (G.comp f h) u = U.act r h (U.act r f u) :=
  U.act_comp r f h u

private theorem comp0_id.{u} {C : SimpCat.{u}} {X Y : C.Obj} (f : (C.Hom X Y).obj 0) :
    C.comp0 f (C.id X) = f := by
  have h := C.comp_id 0 f
  rw [toZeroMap_zero, (C.Hom X X).map_id] at h
  exact h

private theorem id_comp0.{u} {C : SimpCat.{u}} {X Y : C.Obj} (f : (C.Hom X Y).obj 0) :
    C.comp0 (C.id Y) f = f := by
  have h := C.id_comp 0 f
  rw [toZeroMap_zero, (C.Hom Y Y).map_id] at h
  exact h

private theorem comp0_assoc.{u} {C : SimpCat.{u}} {W X Y Z : C.Obj}
    (h : (C.Hom Y Z).obj 0) (g : (C.Hom X Y).obj 0) (f : (C.Hom W X).obj 0) :
    C.comp0 (C.comp0 h g) f = C.comp0 h (C.comp0 g f) :=
  C.comp_assoc 0 h g f

private theorem pullbackSieve_id.{u} {C : SimpCat.{u}} {U : C.Obj} (S : Sieve C U) :
    pullbackSieve S (C.id U) = S := by
  cases S with
  | mk mem closed =>
    dsimp only [pullbackSieve]
    congr
    funext V g
    exact congrArg mem (id_comp0 g)

private theorem pullbackSieve_comp.{u} {C : SimpCat.{u}} {U V W : C.Obj}
    (S : Sieve C U) (f : (C.Hom V U).obj 0) (g : (C.Hom W V).obj 0) :
    pullbackSieve (pullbackSieve S f) g = pullbackSieve S (C.comp0 f g) := by
  dsimp only [pullbackSieve]
  congr
  funext T h
  exact congrArg S.mem (comp0_assoc f g h).symm

/-! ### 2. Part 1: Canonical Grothendieck Topology & Universal Subcanonicity -/

private theorem descent_of_id_mem.{u} {C : SimpCat.{u}} (F : SimpPSh C)
    {U : C.Obj} (S : Sieve C U) (hid : S.mem (C.id U)) :
    IsSieveDescent F S := by
  intro q m
  refine ⟨m.val (C.id U) hid, ?_, ?_⟩
  · apply matchFam_ext
    intro V f hf
    dsimp only [resToMatch]
    have hc := m.compat (C.id U) hid f
    exact hc.trans (matchFam_val_eq m (id_comp0 f) _ _)
  · intro x' hx'
    have hval := congrArg (fun mf => mf.val (C.id U) hid) hx'
    dsimp only [resToMatch] at hval
    rw [F.act_id U q x'] at hval
    exact hval

private theorem canCov_max.{u} (C : SimpCat.{u}) (U : C.Obj) :
    CanCov C U (maxSieve C U) := by
  intro V f W
  exact descent_of_id_mem (simpYoneda C W) (pullbackSieve (maxSieve C U) f) trivial

private theorem canCov_stable.{u} {C : SimpCat.{u}} {U V : C.Obj}
    (S : Sieve C U) (f : (C.Hom V U).obj 0) (hS : CanCov C U S) :
    CanCov C V (pullbackSieve S f) := by
  intro W g Z
  rw [pullbackSieve_comp]
  exact hS (C.comp0 f g) Z

private def restrictMatch.{u} {C : SimpCat.{u}} {F : SimpPSh C}
    {U V : C.Obj} {S : Sieve C U} {q : Nat} (m : MatchFam F S q)
    (f : (C.Hom V U).obj 0) : MatchFam F (pullbackSieve S f) q where
  val := fun g hg => m.val (C.comp0 f g) hg
  compat := fun g hg h => by
    have hc := m.compat (C.comp0 f g) hg h
    exact hc.trans (matchFam_val_eq m (comp0_assoc f g h) _ _)

private theorem canCov_trans.{u} {C : SimpCat.{u}} {U : C.Obj} (S R : Sieve C U)
    (hS : CanCov C U S)
    (hR : ∀ {V : C.Obj} (f : (C.Hom V U).obj 0), S.mem f → CanCov C V (pullbackSieve R f)) :
    CanCov C U R := by
  intro V₀ g W q m
  let F := simpYoneda C W
  let S' := pullbackSieve S g
  let R' := pullbackSieve R g
  have hdesc_h : ∀ {T : C.Obj} (h : (C.Hom T V₀).obj 0), S'.mem h →
      IsSieveDescent F (pullbackSieve R' h) := by
    intro T h hh
    have h1 := hR (C.comp0 g h) hh (C.id T) W
    rw [pullbackSieve_id, ← pullbackSieve_comp] at h1
    exact h1
  let xh : ∀ {T : C.Obj} (h : (C.Hom T V₀).obj 0), S'.mem h → (F.obj T).obj q :=
    fun h hh => Classical.choose (hdesc_h h hh q (restrictMatch m h))
  have hxh_spec : ∀ {T : C.Obj} (h : (C.Hom T V₀).obj 0) (hh : S'.mem h),
      resToMatch F (pullbackSieve R' h) q (xh h hh) = restrictMatch m h :=
    fun h hh => (Classical.choose_spec (hdesc_h h hh q (restrictMatch m h))).1
  have hxh_uniq : ∀ {T : C.Obj} (h : (C.Hom T V₀).obj 0) (hh : S'.mem h) (z : (F.obj T).obj q),
      resToMatch F (pullbackSieve R' h) q z = restrictMatch m h → z = xh h hh :=
    fun h hh z hz => (Classical.choose_spec (hdesc_h h hh q (restrictMatch m h))).2 z hz
  let mS : MatchFam F S' q :=
    { val := fun h hh => xh h hh
      compat := fun {T₁ T₂} h hh k => by
        apply hxh_uniq (C.comp0 h k) (S'.closed h k hh)
        apply matchFam_ext
        intro T₃ l hl
        dsimp only [resToMatch, restrictMatch]
        rw [← F.act_comp, map_comp0 q k l]
        have hprev := congrArg (fun mf => mf.val (C.comp0 k l) (by
          show R'.mem (C.comp0 h (C.comp0 k l))
          rw [← comp0_assoc]
          exact hl)) (hxh_spec h hh)
        dsimp only [resToMatch, restrictMatch] at hprev
        exact hprev.trans (by
          have : ∀ (a b : (C.Hom T₃ V₀).obj 0) (hab : a = b) (ha : R'.mem a) (hb : R'.mem b),
              m.val a ha = m.val b hb := by
            intro a b hab ha hb; subst hab; rfl
          exact this _ _ (comp0_assoc h k l).symm _ _) }
  rcases hS g W q mS with ⟨x, hx_res, hx_uniq⟩
  refine ⟨x, ?_, ?_⟩
  · apply matchFam_ext
    intro T k hk
    dsimp only [resToMatch]
    have hSk : IsSieveDescent F (pullbackSieve S' k) := by
      rw [pullbackSieve_comp]
      exact hS (C.comp0 g k) W
    rcases hSk q (resToMatch F (pullbackSieve S' k) q (m.val k hk)) with ⟨y, _, hy_uniq⟩
    have h1 : F.act q ((C.Hom T V₀).map (toZeroMap q) k) x = y := by
      apply hy_uniq
      apply matchFam_ext
      intro T' l hl
      dsimp only [resToMatch]
      rw [← F.act_comp, map_comp0 q k l]
      have hxkl := congrArg (fun mf => mf.val (C.comp0 k l) hl) hx_res
      dsimp only [resToMatch, mS] at hxkl
      have hkl_id : (pullbackSieve R' (C.comp0 k l)).mem (C.id T') := by
        show R'.mem (C.comp0 (C.comp0 k l) (C.id T'))
        rw [comp0_id]
        exact R'.closed k l hk
      have hval := congrArg (fun mf => mf.val (C.id T') hkl_id) (hxh_spec (C.comp0 k l) hl)
      dsimp only [resToMatch, restrictMatch] at hval
      rw [F.act_id T' q (xh (C.comp0 k l) hl)] at hval
      have hmcomp := m.compat k hk l
      have hmeq : m.val (C.comp0 (C.comp0 k l) (C.id T')) hkl_id = m.val (C.comp0 k l) (R'.closed k l hk) := by
        have : ∀ (a b : (C.Hom T' V₀).obj 0) (hab : a = b) (ha : R'.mem a) (hb : R'.mem b),
            m.val a ha = m.val b hb := by
          intro a b hab ha hb; subst hab; rfl
        exact this _ _ (comp0_id (C.comp0 k l)) _ _
      exact hxkl.trans (hval.trans (hmeq.trans hmcomp.symm))
    have h2 : m.val k hk = y := hy_uniq (m.val k hk) rfl
    exact h1.trans h2.symm
  · intro x' hx'
    apply hx_uniq
    apply matchFam_ext
    intro T h hh
    dsimp only [resToMatch, mS]
    apply hxh_uniq h hh
    apply matchFam_ext
    intro T' l hl
    dsimp only [resToMatch, restrictMatch]
    rw [← F.act_comp, map_comp0 q h l]
    exact congrArg (fun mf => mf.val (C.comp0 h l) hl) hx'

private def canTopology.{u} (C : SimpCat.{u}) : GrothendieckTopology C where
  cov := CanCov C
  max_mem := canCov_max C
  stable := fun S f hS => canCov_stable S f hS
  trans := fun S R hS hR => canCov_trans S R hS hR

private theorem part1_canonical_topology.{u} (C : SimpCat.{u}) :
    ∃ (J_can : GrothendieckTopology C),
      (∀ U S, J_can.cov U S ↔ CanCov C U S) ∧
      (∀ W : C.Obj, IsSimpSheaf J_can (simpYoneda C W)) ∧
      (∀ (J : GrothendieckTopology C),
        (∀ W : C.Obj, IsSimpSheaf J (simpYoneda C W)) ↔
        (∀ U S, J.cov U S → J_can.cov U S)) := by
  refine ⟨canTopology C, fun _ _ => Iff.rfl, ?_, ?_⟩
  · intro W U S hS
    have h := hS (C.id U) W
    rw [pullbackSieve_id] at h
    exact h
  · intro J
    constructor
    · intro hsub U S hJS V f W
      exact hsub W V (pullbackSieve S f) (J.stable S f hJS)
    · intro hle W U S hJS
      have h := hle U S hJS (C.id U) W
      rw [pullbackSieve_id] at h
      exact h

/-! ### 3. Part 2: Simplicial Yoneda Lemma -/

private def yonedaFwd {C : SimpCat.{0}} (W : C.Obj) (F : SimpPSh C) :
    SSetHom (pshMapSSet (simpYoneda C W) F) (F.obj W) where
  toFun := fun q η =>
    η.toFun W q ((C.Hom W W).map (toZeroMap q) (C.id W)) (SimplexMap.id q)
  nat := fun {m n} σ η => by
    dsimp only [pshMapSSet]
    have h1 := η.nat_simp W σ ((C.Hom W W).map (toZeroMap n) (C.id W)) (SimplexMap.id n)
    dsimp only [simpYoneda] at h1
    rw [← (C.Hom W W).map_comp, toZeroMap_comp] at h1
    exact h1

private def yonedaBwd {C : SimpCat.{0}} (W : C.Obj) (F : SimpPSh C) :
    SSetHom (F.obj W) (pshMapSSet (simpYoneda C W) F) where
  toFun := fun q x =>
    { toFun := fun _ r f σ => F.act r f ((F.obj W).map σ x)
      nat_simp := fun _ τ f σ => by
        rw [(F.obj W).map_comp σ τ x]
        exact F.act_nat τ f ((F.obj W).map σ x)
      nat_act := fun r g f σ => F.act_comp r f g ((F.obj W).map σ x) }
  nat := fun σ x => by
    apply pshMapSimplex_ext
    intro X r f τ
    dsimp only [pshMapSSet]
    exact congrArg (fun z => F.act r f z) ((F.obj W).map_comp σ τ x).symm

private theorem part2_simplicial_yoneda (C : SimpCat.{0}) (W : C.Obj) (F : SimpPSh C) :
    SSetIso (pshMapSSet (simpYoneda C W) F) (F.obj W) := by
  refine ⟨yonedaFwd W F, yonedaBwd W F, ?_, ?_⟩
  · apply ssetHom_ext
    intro q η
    apply pshMapSimplex_ext
    intro X r f σ
    dsimp only [SSetHom.comp, SSetHom.id, yonedaFwd, yonedaBwd]
    have h1 := η.nat_simp W σ ((C.Hom W W).map (toZeroMap q) (C.id W)) (SimplexMap.id q)
    dsimp only [simpYoneda] at h1
    rw [← (C.Hom W W).map_comp, toZeroMap_comp] at h1
    exact (congrArg (F.act r f) h1.symm).trans
      ((η.nat_act r f ((C.Hom W W).map (toZeroMap r) (C.id W)) σ).symm.trans
        (congrArg (fun g => η.toFun X r g σ) (C.id_comp r f)))
  · apply ssetHom_ext
    intro q x
    dsimp only [SSetHom.comp, SSetHom.id, yonedaFwd, yonedaBwd]
    rw [(F.obj W).map_id q x, F.act_id W q x]

/-! ### 4. Part 3: Big-Site Equivalence `Sh_{J_can}(simpPShCat G) ≃ simpPShCat G` -/

private def yonedaGen (G : SmallCat) (U : (simpPShCat G).Obj) (g : G.Obj) (r : Nat)
    (u : (U.obj g).obj r) : ((simpPShCat G).Hom (genRep G g r) U).obj 0 :=
  PShMapSimplex.mk
    (fun _ k p _ => U.act k p.1 ((U.obj g).map p.2 u))
    (fun _ τ p _ => by
      dsimp only [genRep, tensorSimplex, simpYoneda, smallCatToSimp, prodSSet, stdSimplex, constSSet]
      rw [(U.obj g).map_comp p.2 τ u]
      exact U.act_nat τ p.1 ((U.obj g).map p.2 u))
    (fun k f p _ => U.act_comp k p.1 f ((U.obj g).map p.2 u))

private def yonedaGenMap (G : SmallCat) {g₁ g₂ : G.Obj} {r₁ r₂ : Nat}
    (f : G.Hom g₁ g₂) (τ : SimplexMap r₁ r₂) :
    ((simpPShCat G).Hom (genRep G g₁ r₁) (genRep G g₂ r₂)).obj 0 :=
  PShMapSimplex.mk
    (fun _ _ p _ => (G.comp f p.1, SimplexMap.comp τ p.2))
    (fun _ _ _ _ => rfl)
    (fun _ h p _ => Prod.ext (G.comp_assoc f p.1 h).symm rfl)

private theorem yonedaGen_nat (G : SmallCat) (U : (simpPShCat G).Obj)
    {g₁ g₂ : G.Obj} {r₁ r₂ : Nat} (f : G.Hom g₁ g₂) (τ : SimplexMap r₁ r₂)
    (u : (U.obj g₂).obj r₂) :
    (simpPShCat G).comp0 (yonedaGen G U g₂ r₂ u) (yonedaGenMap G f τ) =
      yonedaGen G U g₁ r₁ (U.act r₁ f ((U.obj g₂).map τ u)) := by
  apply pshMapSimplex_ext
  intro g' k p σ
  dsimp only [SimpCat.comp0, simpPShCat, pshMapSSet, yonedaGen, yonedaGenMap]
  rw [smallPSh_act_comp G U k f p.1 ((U.obj g₂).map (SimplexMap.comp τ p.2) u)]
  rw [(U.obj g₂).map_comp τ p.2 u]
  exact congrArg (U.act k p.1) (U.act_nat p.2 f ((U.obj g₂).map τ u))

private theorem yonedaGen_comp_left (G : SmallCat) {U V : (simpPShCat G).Obj}
    (h : ((simpPShCat G).Hom U V).obj 0) (g : G.Obj) (r : Nat) (u : (U.obj g).obj r) :
    (simpPShCat G).comp0 h (yonedaGen G U g r u) =
      yonedaGen G V g r (h.toFun g r u (toZeroMap r)) := by
  apply pshMapSimplex_ext
  intro g' k p σ
  dsimp only [SimpCat.comp0, simpPShCat, pshMapSSet, yonedaGen]
  rw [h.nat_act k p.1 ((U.obj g).map p.2 u) σ]
  have hs : σ = SimplexMap.comp (toZeroMap r) p.2 := by
    apply simplexMap_ext; intro i
    exact Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp (σ.toFun i).isLt))
  rw [hs, h.nat_simp g p.2 u (toZeroMap r)]

private theorem yonedaGen_mem_pullback (G : SmallCat) {U X : (simpPShCat G).Obj}
    (f : ((simpPShCat G).Hom U X).obj 0) (g : G.Obj) (r : Nat) (u : (U.obj g).obj r) :
    (pullbackSieve (repSieve G X) f).mem (yonedaGen G U g r u) :=
  ⟨g, r, (simpPShCat G).comp0 f (yonedaGen G U g r u), (simpPShCat G).id (genRep G g r),
    comp0_id _⟩

private theorem repSieve_canCov (G : SmallCat) (X : (simpPShCat G).Obj) :
    CanCov (simpPShCat G) X (repSieve G X) := by
  let E := simpPShCat G
  intro U f W q m
  let η : (E.Hom U W).obj q :=
    PShMapSimplex.mk
      (fun g r u σ =>
        (m.val (yonedaGen G U g r u) (yonedaGen_mem_pullback G f g r u)).toFun g r
          (G.id g, SimplexMap.id r) σ)
      (fun {r₁ r₂} g τ u σ => by
        have hcomp := m.compat (yonedaGen G U g r₂ u) (yonedaGen_mem_pullback G f g r₂ u)
          (yonedaGenMap G (G.id g) τ)
        have hgn : E.comp0 (yonedaGen G U g r₂ u) (yonedaGenMap G (G.id g) τ) =
            yonedaGen G U g r₁ ((U.obj g).map τ u) := by
          have h := yonedaGen_nat G U (G.id g) τ u
          rw [smallPSh_act_id G U g r₁ ((U.obj g).map τ u)] at h
          exact h
        have hval :
            m.val (E.comp0 (yonedaGen G U g r₂ u) (yonedaGenMap G (G.id g) τ))
              ((pullbackSieve (repSieve G X) f).closed _ _ (yonedaGen_mem_pullback G f g r₂ u)) =
            m.val (yonedaGen G U g r₁ ((U.obj g).map τ u))
              (yonedaGen_mem_pullback G f g r₁ ((U.obj g).map τ u)) := by
          have : ∀ (a b : (E.Hom (genRep G g r₁) U).obj 0) (hab : a = b)
              (ha : (pullbackSieve (repSieve G X) f).mem a)
              (hb : (pullbackSieve (repSieve G X) f).mem b),
              m.val a ha = m.val b hb := by
            intro a b hab ha hb; subst hab; rfl
          exact this _ _ hgn _ _
        have hstep := hcomp.trans hval
        have heval := congrArg (fun (k : PShMapSimplex (genRep G g r₁) W q) =>
          k.toFun g r₁ (G.id g, SimplexMap.id r₁) (SimplexMap.comp σ τ)) hstep
        dsimp only [simpYoneda, E, simpPShCat, pshMapSSet, yonedaGenMap] at heval
        rw [G.id_comp (G.id g)] at heval
        exact heval.symm.trans
          ((m.val (yonedaGen G U g r₂ u) (yonedaGen_mem_pullback G f g r₂ u)).nat_simp
            g τ (G.id g, SimplexMap.id r₂) σ))
      (fun {g₁ g₂} r h y σ => by
        have hcomp := m.compat (yonedaGen G U g₂ r y) (yonedaGen_mem_pullback G f g₂ r y)
          (yonedaGenMap G h (SimplexMap.id r))
        have hgn : E.comp0 (yonedaGen G U g₂ r y) (yonedaGenMap G h (SimplexMap.id r)) =
            yonedaGen G U g₁ r (U.act r h y) := by
          have h1 := yonedaGen_nat G U h (SimplexMap.id r) y
          rw [(U.obj g₂).map_id r y] at h1
          exact h1
        have hval :
            m.val (E.comp0 (yonedaGen G U g₂ r y) (yonedaGenMap G h (SimplexMap.id r)))
              ((pullbackSieve (repSieve G X) f).closed _ _ (yonedaGen_mem_pullback G f g₂ r y)) =
            m.val (yonedaGen G U g₁ r (U.act r h y))
              (yonedaGen_mem_pullback G f g₁ r (U.act r h y)) := by
          have : ∀ (a b : (E.Hom (genRep G g₁ r) U).obj 0) (hab : a = b)
              (ha : (pullbackSieve (repSieve G X) f).mem a)
              (hb : (pullbackSieve (repSieve G X) f).mem b),
              m.val a ha = m.val b hb := by
            intro a b hab ha hb; subst hab; rfl
          exact this _ _ hgn _ _
        have hstep := hcomp.trans hval
        have heval := congrArg (fun (k : PShMapSimplex (genRep G g₁ r) W q) =>
          k.toFun g₁ r (G.id g₁, SimplexMap.id r) σ) hstep
        dsimp only [simpYoneda, E, simpPShCat, pshMapSSet, yonedaGenMap] at heval
        rw [G.comp_id h] at heval
        have hact := (m.val (yonedaGen G U g₂ r y) (yonedaGen_mem_pullback G f g₂ r y)).nat_act
          r h (G.id g₂, SimplexMap.id r) σ
        dsimp only [genRep, tensorSimplex, simpYoneda, smallCatToSimp] at hact
        rw [G.id_comp h] at hact
        exact heval.symm.trans hact)
  refine ⟨η, ?_, ?_⟩
  · apply matchFam_ext
    intro T h hh
    apply pshMapSimplex_ext
    intro g r t σ
    dsimp only [resToMatch, simpYoneda, E, simpPShCat, pshMapSSet, η]
    have hcomp := m.compat h hh (yonedaGen G T g r t)
    have hgl := yonedaGen_comp_left G h g r t
    have hval :
        m.val (E.comp0 h (yonedaGen G T g r t))
          ((pullbackSieve (repSieve G X) f).closed h (yonedaGen G T g r t) hh) =
        m.val (yonedaGen G U g r (h.toFun g r t (toZeroMap r)))
          (yonedaGen_mem_pullback G f g r (h.toFun g r t (toZeroMap r))) := by
      have : ∀ (a b : (E.Hom (genRep G g r) U).obj 0) (hab : a = b)
          (ha : (pullbackSieve (repSieve G X) f).mem a)
          (hb : (pullbackSieve (repSieve G X) f).mem b),
          m.val a ha = m.val b hb := by
        intro a b hab ha hb; subst hab; rfl
      exact this _ _ hgl _ _
    have hstep := hcomp.trans hval
    have heval := congrArg (fun (k : PShMapSimplex (genRep G g r) W q) =>
      k.toFun g r (G.id g, SimplexMap.id r) σ) hstep
    dsimp only [simpYoneda, E, simpPShCat, pshMapSSet, yonedaGen] at heval
    rw [(T.obj g).map_id r t, smallPSh_act_id G T g r t] at heval
    have hs : SimplexMap.comp (toZeroMap q) σ = toZeroMap r := toZeroMap_comp σ
    rw [hs]
    exact heval.symm
  · intro η' hη'
    apply pshMapSimplex_ext
    intro g r u σ
    have hval := congrArg (fun mf =>
      (mf.val (yonedaGen G U g r u) (yonedaGen_mem_pullback G f g r u)).toFun g r
        (G.id g, SimplexMap.id r) σ) hη'
    dsimp only [resToMatch, simpYoneda, E, simpPShCat, pshMapSSet, yonedaGen] at hval
    rw [(U.obj g).map_id r u, smallPSh_act_id G U g r u] at hval
    exact hval

private theorem yoneda_isCotensorPreserving (G : SmallCat) (X : (simpPShCat G).Obj) :
    IsCotensorPreserving G (simpYoneda (simpPShCat G) X) := by
  intro U r
  let inv : SSetHom (cotensorSSet r ((simpYoneda (simpPShCat G) X).obj U))
      ((simpYoneda (simpPShCat G) X).obj (tensorSimplex G U r)) :=
    { toFun := fun q ζ =>
        PShMapSimplex.mk
          (fun g k p σ => (ζ.toFun k (p.2, σ)).toFun g k p.1 (SimplexMap.id k))
          (fun g τ p σ => by
            have h1 := congrArg (fun (η : PShMapSimplex U X _) =>
              η.toFun g _ ((U.obj g).map τ p.1) (SimplexMap.id _)) (ζ.nat τ (p.2, σ))
            dsimp only [simpYoneda, simpPShCat, pshMapSSet, prodSSet, stdSimplex] at h1
            exact h1.trans ((ζ.toFun _ (p.2, σ)).nat_simp g τ p.1 (SimplexMap.id _)))
          (fun k f p σ => (ζ.toFun k (p.2, σ)).nat_act k f p.1 (SimplexMap.id k))
      nat := fun σ ζ => by
        apply pshMapSimplex_ext
        intro g k p τ
        rfl }
  refine ⟨inv, ?_, ?_⟩
  · apply ssetHom_ext
    intro q η
    apply pshMapSimplex_ext
    intro g k p σ
    rfl
  · apply ssetHom_ext
    intro q ζ
    apply ssetHom_ext
    intro k p
    apply pshMapSimplex_ext
    intro g m u τ
    dsimp only [SSetHom.comp, SSetHom.id, cotensorComparison, inv, simpYoneda, simpPShCat,
      pshMapSSet, tensorIncl]
    have h1 := congrArg (fun (η : PShMapSimplex U X m) => η.toFun g m u (SimplexMap.id m))
      (ζ.nat τ p)
    dsimp only [simpYoneda, simpPShCat, pshMapSSet, prodSSet, stdSimplex] at h1
    exact h1

private theorem res_yoneda_iso (G : SmallCat) (X : (simpPShCat G).Obj) :
    SimpPShIso (resBigPSh G (simpYoneda (simpPShCat G) X)) X := by
  let α : SimpPShHom (resBigPSh G (simpYoneda (simpPShCat G) X)) X :=
    { toFun := fun g q η => η.toFun g q (G.id g) (SimplexMap.id q)
      nat_simp := fun g σ η => η.nat_simp g σ (G.id g) (SimplexMap.id _)
      nat_act := fun {g₁ g₂} q f η => by
        dsimp only [resBigPSh, simpYoneda, simpPShCat, pshMapSSet, repHom]
        rw [G.comp_id f]
        have h := η.nat_act q f (G.id g₂) (SimplexMap.id q)
        dsimp only [simpYoneda, smallCatToSimp] at h
        rw [G.id_comp f] at h
        exact h }
  let β : SimpPShHom X (resBigPSh G (simpYoneda (simpPShCat G) X)) :=
    { toFun := fun g q x =>
        PShMapSimplex.mk
          (fun _ r h σ => X.act r h ((X.obj g).map σ x))
          (fun _ τ h σ => by
            rw [(X.obj g).map_comp σ τ x]
            exact X.act_nat τ h ((X.obj g).map σ x))
          (fun r h k σ => X.act_comp r k h ((X.obj g).map σ x))
      nat_simp := fun g σ x => by
        apply pshMapSimplex_ext
        intro g' r h τ
        exact congrArg (fun z => X.act r h z) ((X.obj g).map_comp σ τ x).symm
      nat_act := fun {g₁ g₂} q f y => by
        apply pshMapSimplex_ext
        intro g' r h σ
        dsimp only [resBigPSh, simpYoneda, simpPShCat, pshMapSSet, repHom]
        exact (congrArg (X.act r h) (X.act_nat σ f y).symm).trans
          (smallPSh_act_comp G X r f h ((X.obj g₂).map σ y)).symm }
  refine ⟨α, β, ?_, ?_⟩
  · apply simpPShHom_ext
    intro g q η
    apply pshMapSimplex_ext
    intro g' r h σ
    dsimp only [SimpPShHom.comp, SimpPShHom.id, α, β]
    have hs := η.nat_simp g σ (G.id g) (SimplexMap.id q)
    dsimp only [simpYoneda, smallCatToSimp, constSSet] at hs
    have ha := η.nat_act r h (G.id g) σ
    dsimp only [simpYoneda, smallCatToSimp] at ha
    rw [G.id_comp h] at ha
    exact (congrArg (X.act r h) hs.symm).trans ha.symm
  · apply simpPShHom_ext
    intro g q x
    dsimp only [SimpPShHom.comp, SimpPShHom.id, α, β]
    rw [(X.obj g).map_id q x, smallPSh_act_id G X g q x]

/-- Simplex `y(g) → V` at degree `r` corresponding to `v ∈ (V.obj g).obj r`. -/
private def yonedaSimplex (G : SmallCat) (V : (simpPShCat G).Obj) (g : G.Obj) (r : Nat)
    (v : (V.obj g).obj r) :
    ((simpPShCat G).Hom (simpYoneda (smallCatToSimp G) g) V).obj r :=
  PShMapSimplex.mk
    (fun _ k h τ => V.act k h ((V.obj g).map τ v))
    (fun _ ρ h τ => by
      rw [(V.obj g).map_comp τ ρ v]
      exact V.act_nat ρ h ((V.obj g).map τ v))
    (fun k f h τ => V.act_comp k h f ((V.obj g).map τ v))

private theorem yonedaSimplex_comp_left (G : SmallCat) {U V : (simpPShCat G).Obj}
    (r : Nat) (h : ((simpPShCat G).Hom U V).obj r) (g : G.Obj) (u : (U.obj g).obj r) :
    (simpPShCat G).comp.toFun r (h, yonedaSimplex G U g r u) =
      yonedaSimplex G V g r (h.toFun g r u (SimplexMap.id r)) := by
  apply pshMapSimplex_ext
  intro g' k f τ
  dsimp only [simpPShCat, pshMapSSet, yonedaSimplex]
  exact (h.nat_act k f ((U.obj g).map τ u) τ).trans
    (congrArg (V.act k f) (h.nat_simp g τ u (SimplexMap.id r)))

private theorem yonedaSimplex_map (G : SmallCat) (V : (simpPShCat G).Obj) (g : G.Obj)
    {m n : Nat} (σ : SimplexMap m n) (v : (V.obj g).obj n) :
    ((simpPShCat G).Hom (simpYoneda (smallCatToSimp G) g) V).map σ (yonedaSimplex G V g n v) =
      yonedaSimplex G V g m ((V.obj g).map σ v) := by
  apply pshMapSimplex_ext
  intro g' k h τ
  dsimp only [simpPShCat, pshMapSSet, yonedaSimplex]
  exact congrArg (fun z => V.act k h z) ((V.obj g).map_comp σ τ v)

private theorem yonedaSimplex_repHom (G : SmallCat) (V : (simpPShCat G).Obj)
    {g₁ g₂ : G.Obj} (r : Nat) (f : G.Hom g₁ g₂) (v : (V.obj g₂).obj r) :
    (simpPShCat G).comp.toFun r (yonedaSimplex G V g₂ r v, repHom G r f) =
      yonedaSimplex G V g₁ r (V.act r f v) := by
  apply pshMapSimplex_ext
  intro g' k h τ
  dsimp only [simpPShCat, pshMapSSet, yonedaSimplex, repHom]
  exact (smallPSh_act_comp G V k f h ((V.obj g₂).map τ v)).trans
    (congrArg (V.act k h) (V.act_nat τ f v))

private theorem yoneda_res_iso (G : SmallCat) (Φ : SimpPSh (simpPShCat G))
    (hcot : IsCotensorPreserving G Φ)
    (hsh : IsSimpSheaf (canTopology (simpPShCat G)) Φ) :
    SimpPShIso (simpYoneda (simpPShCat G) (resBigPSh G Φ)) Φ := by
  let E := simpPShCat G
  let X := resBigPSh G Φ
  -- Backward map β : Φ → simpYoneda E (resBigPSh G Φ)
  let β : SimpPShHom Φ (simpYoneda E X) :=
    { toFun := fun V q x =>
        PShMapSimplex.mk
          (fun g r v σ => Φ.act r (yonedaSimplex G V g r v) ((Φ.obj V).map σ x))
          (fun g τ v σ => by
            dsimp only [X, resBigPSh]
            rw [(Φ.obj V).map_comp σ τ x]
            rw [← yonedaSimplex_map G V g τ v]
            exact Φ.act_nat τ (yonedaSimplex G V g _ v) ((Φ.obj V).map σ x))
          (fun r f v σ => by
            dsimp only [X, resBigPSh]
            rw [← yonedaSimplex_repHom G V r f v]
            exact Φ.act_comp r (yonedaSimplex G V _ r v) (repHom G r f) ((Φ.obj V).map σ x))
      nat_simp := fun V σ x => by
        apply pshMapSimplex_ext
        intro g r v τ
        exact congrArg (fun z => Φ.act r (yonedaSimplex G V g r v) z) ((Φ.obj V).map_comp σ τ x).symm
      nat_act := fun {U V} q f y => by
        apply pshMapSimplex_ext
        intro g r u σ
        dsimp only [simpYoneda, E, simpPShCat, pshMapSSet]
        exact (congrArg (Φ.act r (yonedaSimplex G U g r u)) (Φ.act_nat σ f y).symm).trans
          ((Φ.act_comp r (((simpPShCat G).Hom U V).map σ f) (yonedaSimplex G U g r u)
              ((Φ.obj V).map σ y)).symm.trans
            (congrArg (fun k => Φ.act r k ((Φ.obj V).map σ y))
              (yonedaSimplex_comp_left G r (((simpPShCat G).Hom U V).map σ f) g u))) }
  -- Helper: cotensorComparison on β.toFun (genRep G g r) q z
  have hcot_inv : ∀ (g : G.Obj) (r : Nat),
      ∃ (inv : SSetHom (cotensorSSet r (Φ.obj (simpYoneda (smallCatToSimp G) g)))
          (Φ.obj (genRep G g r))),
        SSetHom.comp inv (cotensorComparison G Φ (simpYoneda (smallCatToSimp G) g) r) =
          SSetHom.id (Φ.obj (genRep G g r)) ∧
        SSetHom.comp (cotensorComparison G Φ (simpYoneda (smallCatToSimp G) g) r) inv =
          SSetHom.id (cotensorSSet r (Φ.obj (simpYoneda (smallCatToSimp G) g))) :=
    fun g r => hcot (simpYoneda (smallCatToSimp G) g) r
  -- For any V, q, η : (E.Hom V X).obj q, build the element of Φ(genRep G g r)_q from α₀ : genRep G g r → V
  let genVal : ∀ {V : E.Obj} {q : Nat} (η : (E.Hom V X).obj q)
      (g : G.Obj) (r : Nat) (α₀ : (E.Hom (genRep G g r) V).obj 0),
      (Φ.obj (genRep G g r)).obj q := fun {V q} η g r α₀ =>
    let inv := Classical.choose (hcot_inv g r)
    inv.toFun q
      { toFun := fun k p =>
          η.toFun g k (α₀.toFun g k (G.id g, p.1) (toZeroMap k)) p.2
        nat := fun τ p => by
          dsimp only [prodSSet, stdSimplex]
          have hα := α₀.nat_simp g τ (G.id g, p.1) (toZeroMap _)
          dsimp only [genRep, tensorSimplex, simpYoneda, smallCatToSimp, prodSSet, stdSimplex, constSSet] at hα
          rw [toZeroMap_comp τ] at hα
          exact (congrArg (fun v => η.toFun g _ v (SimplexMap.comp p.2 τ)) hα).trans
            (η.nat_simp g τ (α₀.toFun g _ (G.id g, p.1) (toZeroMap _)) p.2) }
  -- Key property of genVal under cotensorComparison
  have hgenVal_cot : ∀ {V : E.Obj} {q : Nat} (η : (E.Hom V X).obj q)
      (g : G.Obj) (r : Nat) (α₀ : (E.Hom (genRep G g r) V).obj 0)
      (k : Nat) (τ : SimplexMap k r) (σ : SimplexMap k q),
      Φ.act k (tensorIncl G (simpYoneda (smallCatToSimp G) g) τ)
        ((Φ.obj (genRep G g r)).map σ (genVal η g r α₀)) =
      η.toFun g k (α₀.toFun g k (G.id g, τ) (toZeroMap k)) σ := by
    intro V q η g r α₀ k τ σ
    let ψ : (cotensorSSet r (Φ.obj (simpYoneda (smallCatToSimp G) g))).obj q :=
      { toFun := fun k' p' =>
          η.toFun g k' (α₀.toFun g k' (G.id g, p'.1) (toZeroMap k')) p'.2
        nat := fun τ' p' => by
          dsimp only [prodSSet, stdSimplex]
          have hα := α₀.nat_simp g τ' (G.id g, p'.1) (toZeroMap _)
          dsimp only [genRep, tensorSimplex, simpYoneda, smallCatToSimp, prodSSet, stdSimplex, constSSet] at hα
          rw [toZeroMap_comp τ'] at hα
          exact (congrArg (fun v => η.toFun g _ v (SimplexMap.comp p'.2 τ')) hα).trans
            (η.nat_simp g τ' (α₀.toFun g _ (G.id g, p'.1) (toZeroMap _)) p'.2) }
    have hspec := (Classical.choose_spec (hcot_inv g r)).2
    have h1 := congrArg
      (fun (f : SSetHom (cotensorSSet r (Φ.obj (simpYoneda (smallCatToSimp G) g)))
        (cotensorSSet r (Φ.obj (simpYoneda (smallCatToSimp G) g)))) =>
        (f.toFun q ψ).toFun k (τ, σ)) hspec
    exact h1
  -- Key lemma: if z₁, z₂ ∈ Φ(T)_q have the same image under β.toFun T q, then z₁ = z₂
  have hβ_inj : ∀ (T : E.Obj) (q : Nat) (z₁ z₂ : (Φ.obj T).obj q),
      β.toFun T q z₁ = β.toFun T q z₂ → z₁ = z₂ := by
    intro T q z₁ z₂ hβeq
    have hdesc : IsSieveDescent Φ (repSieve G T) := hsh T (repSieve G T) (repSieve_canCov G T)
    rcases hdesc q (resToMatch Φ (repSieve G T) q z₂) with ⟨_, _, huniq⟩
    have h1 : resToMatch Φ (repSieve G T) q z₁ = resToMatch Φ (repSieve G T) q z₂ := by
      apply matchFam_ext
      intro S h hh
      dsimp only [resToMatch]
      have hdescS : IsSieveDescent Φ (repSieve G S) := hsh S (repSieve G S) (repSieve_canCov G S)
      rcases hdescS q (resToMatch Φ (repSieve G S) q (Φ.act q ((E.Hom S T).map (toZeroMap q) h) z₂)) with
        ⟨_, _, huniqS⟩
      have hS1 : resToMatch Φ (repSieve G S) q (Φ.act q ((E.Hom S T).map (toZeroMap q) h) z₁) =
          resToMatch Φ (repSieve G S) q (Φ.act q ((E.Hom S T).map (toZeroMap q) h) z₂) := by
        apply matchFam_ext
        intro W' l hl
        rcases hl with ⟨g, r, γ, δ, hγδ⟩
        dsimp only [resToMatch]
        rw [← hγδ]
        have hcomp_l : (E.Hom W' S).map (toZeroMap q) (E.comp0 γ δ) =
            E.comp.toFun q ((E.Hom (genRep G g r) S).map (toZeroMap q) γ,
              (E.Hom W' (genRep G g r)).map (toZeroMap q) δ) :=
          E.comp.nat (toZeroMap q) (γ, δ)
        rw [hcomp_l, Φ.act_comp, Φ.act_comp]
        apply congrArg (Φ.act q ((E.Hom W' (genRep G g r)).map (toZeroMap q) δ))
        -- Now prove equality in Φ(genRep G g r)_q using cotensorComparison injectivity!
        have hleft := (Classical.choose_spec (hcot_inv g r)).1
        have hinj : ∀ (a b : (Φ.obj (genRep G g r)).obj q),
            (cotensorComparison G Φ (simpYoneda (smallCatToSimp G) g) r).toFun q a =
            (cotensorComparison G Φ (simpYoneda (smallCatToSimp G) g) r).toFun q b → a = b := by
          intro a b hab
          have ha := congrArg (fun (f : SSetHom _ _) => f.toFun q a) hleft
          have hb := congrArg (fun (f : SSetHom _ _) => f.toFun q b) hleft
          dsimp only [SSetHom.comp, SSetHom.id] at ha hb
          rw [← ha, ← hb, hab]
        apply hinj
        apply ssetHom_ext
        intro k p
        dsimp only [cotensorComparison]
        have hmap_to0 : ∀ {A B : E.Obj} (u : (E.Hom A B).obj 0),
            (E.Hom A B).map p.2 ((E.Hom A B).map (toZeroMap q) u) =
            (E.Hom A B).map (toZeroMap k) u := by
          intro A B u
          exact ((E.Hom A B).map_comp (toZeroMap q) p.2 u).symm.trans
            (congrArg (fun τ => (E.Hom A B).map τ u) (toZeroMap_comp p.2))
        have hcomp_gh : E.comp.toFun k ((E.Hom S T).map (toZeroMap k) h,
            E.comp.toFun k ((E.Hom (genRep G g r) S).map (toZeroMap k) γ,
              tensorIncl G (simpYoneda (smallCatToSimp G) g) p.1)) =
            yonedaSimplex G T g k (h.toFun g k (γ.toFun g k (G.id g, p.1) (toZeroMap k)) (toZeroMap k)) := by
          apply pshMapSimplex_ext
          intro g' m f' ρ
          dsimp only [E, simpPShCat, pshMapSSet, tensorIncl, yonedaSimplex]
          have hγ1 := γ.nat_act m f' (G.id g, SimplexMap.comp p.1 ρ) (toZeroMap m)
          dsimp only [genRep, tensorSimplex, simpYoneda, smallCatToSimp] at hγ1
          rw [G.id_comp f'] at hγ1
          have hγ2 := γ.nat_simp g ρ (G.id g, p.1) (toZeroMap k)
          dsimp only [genRep, tensorSimplex, simpYoneda, smallCatToSimp, prodSSet, stdSimplex, constSSet] at hγ2
          rw [toZeroMap_comp ρ] at hγ2
          have hh2 := h.nat_simp g ρ (γ.toFun g k (G.id g, p.1) (toZeroMap k)) (toZeroMap k)
          rw [toZeroMap_comp ρ] at hh2
          have h1 : γ.toFun g' m (f', SimplexMap.comp p.1 ρ) (toZeroMap m) =
              S.act m f' ((S.obj g).map ρ (γ.toFun g k (G.id g, p.1) (toZeroMap k))) :=
            hγ1.trans (congrArg (S.act m f') hγ2)
          exact (congrArg (fun s => h.toFun g' m s (toZeroMap m)) h1).trans
            ((h.nat_act m f' ((S.obj g).map ρ (γ.toFun g k (G.id g, p.1) (toZeroMap k))) (toZeroMap m)).trans
              (congrArg (T.act m f') hh2))
        have heval_z : ∀ (z : (Φ.obj T).obj q),
            Φ.act k (tensorIncl G (simpYoneda (smallCatToSimp G) g) p.1)
              ((Φ.obj (genRep G g r)).map p.2
                (Φ.act q ((E.Hom (genRep G g r) S).map (toZeroMap q) γ)
                  (Φ.act q ((E.Hom S T).map (toZeroMap q) h) z))) =
            (β.toFun T q z).toFun g k
              (h.toFun g k (γ.toFun g k (G.id g, p.1) (toZeroMap k)) (toZeroMap k)) p.2 := by
          intro z
          have s1 := (Φ.act_nat p.2 ((E.Hom (genRep G g r) S).map (toZeroMap q) γ)
            (Φ.act q ((E.Hom S T).map (toZeroMap q) h) z)).symm
          have s2 := (Φ.act_nat p.2 ((E.Hom S T).map (toZeroMap q) h) z).symm
          have s3 : Φ.act k (tensorIncl G (simpYoneda (smallCatToSimp G) g) p.1)
              (Φ.act k ((E.Hom (genRep G g r) S).map (toZeroMap k) γ)
                (Φ.act k ((E.Hom S T).map (toZeroMap k) h) ((Φ.obj T).map p.2 z))) =
              Φ.act k (E.comp.toFun k ((E.Hom S T).map (toZeroMap k) h,
                E.comp.toFun k ((E.Hom (genRep G g r) S).map (toZeroMap k) γ,
                  tensorIncl G (simpYoneda (smallCatToSimp G) g) p.1))) ((Φ.obj T).map p.2 z) :=
            (Φ.act_comp k ((E.Hom (genRep G g r) S).map (toZeroMap k) γ)
              (tensorIncl G (simpYoneda (smallCatToSimp G) g) p.1)
              (Φ.act k ((E.Hom S T).map (toZeroMap k) h) ((Φ.obj T).map p.2 z))).symm.trans
            (Φ.act_comp k ((E.Hom S T).map (toZeroMap k) h)
              (E.comp.toFun k ((E.Hom (genRep G g r) S).map (toZeroMap k) γ,
                tensorIncl G (simpYoneda (smallCatToSimp G) g) p.1))
              ((Φ.obj T).map p.2 z)).symm
          have s0 : (Φ.obj (genRep G g r)).map p.2
              (Φ.act q ((E.Hom (genRep G g r) S).map (toZeroMap q) γ)
                (Φ.act q ((E.Hom S T).map (toZeroMap q) h) z)) =
              Φ.act k ((E.Hom (genRep G g r) S).map (toZeroMap k) γ)
                (Φ.act k ((E.Hom S T).map (toZeroMap k) h) ((Φ.obj T).map p.2 z)) := by
            rw [s1, hmap_to0 γ, s2, hmap_to0 h]
          exact (congrArg (Φ.act k (tensorIncl G (simpYoneda (smallCatToSimp G) g) p.1)) s0).trans
            (s3.trans (congrArg (fun f' => Φ.act k f' ((Φ.obj T).map p.2 z)) hcomp_gh))
        exact (heval_z z₁).trans
          ((congrArg (fun (η : PShMapSimplex T X q) =>
            η.toFun g k (h.toFun g k (γ.toFun g k (G.id g, p.1) (toZeroMap k)) (toZeroMap k)) p.2) hβeq).trans
          (heval_z z₂).symm)
      exact (huniqS _ hS1).trans (huniqS _ rfl).symm
    exact (huniq _ h1).trans (huniq _ rfl).symm
  -- Helper: β.toFun (genRep G g r) q (genVal η g r α₀) = η ∘ α₀
  have hβ_genVal : ∀ {V : E.Obj} {q : Nat} (η : (E.Hom V X).obj q)
      (g : G.Obj) (r : Nat) (α₀ : (E.Hom (genRep G g r) V).obj 0),
      β.toFun (genRep G g r) q (genVal η g r α₀) =
        E.comp.toFun q (η, (E.Hom (genRep G g r) V).map (toZeroMap q) α₀) := by
    intro V q η g r α₀
    apply pshMapSimplex_ext
    intro g' k p σ
    dsimp only [β, E, simpPShCat, pshMapSSet]
    have hys : yonedaSimplex G (genRep G g r) g' k p =
        E.comp.toFun k (tensorIncl G (simpYoneda (smallCatToSimp G) g) p.2, repHom G k p.1) := by
      apply pshMapSimplex_ext
      intro g'' m f' ρ
      dsimp only [E, simpPShCat, pshMapSSet, yonedaSimplex, tensorIncl, repHom, genRep,
        tensorSimplex, simpYoneda, smallCatToSimp]
      rfl
    have hstep1 := (congrArg (fun u => Φ.act k u ((Φ.obj (genRep G g r)).map σ (genVal η g r α₀))) hys).trans
      ((Φ.act_comp k (tensorIncl G (simpYoneda (smallCatToSimp G) g) p.2) (repHom G k p.1)
        ((Φ.obj (genRep G g r)).map σ (genVal η g r α₀))).trans
      (congrArg (Φ.act k (repHom G k p.1)) (hgenVal_cot η g r α₀ k p.2 σ)))
    have hnat_act := η.nat_act k p.1 (α₀.toFun g k (G.id g, p.2) (toZeroMap k)) σ
    dsimp only [X, resBigPSh] at hnat_act
    have hα_act := α₀.nat_act k p.1 (G.id g, p.2) (toZeroMap k)
    dsimp only [genRep, tensorSimplex, simpYoneda, smallCatToSimp] at hα_act
    rw [G.id_comp p.1] at hα_act
    exact hstep1.trans (hnat_act.symm.trans
      (congrArg (fun v => η.toFun g' k v σ) (hα_act.symm.trans
        (congrArg (α₀.toFun g' k p) (toZeroMap_comp σ).symm))))
  -- Now prove β is surjective (and hence gives α : simpYoneda E X → Φ)!
  have hβ_surj : ∀ (V : E.Obj) (q : Nat) (η : (E.Hom V X).obj q),
      ∃ x : (Φ.obj V).obj q, β.toFun V q x = η := by
    intro V q η
    have hdesc : IsSieveDescent Φ (repSieve G V) := hsh V (repSieve G V) (repSieve_canCov G V)
    -- Build matching family m_η on repSieve G V
    have hval_indep : ∀ {T : E.Obj} (h : (E.Hom T V).obj 0)
        (g₁ : G.Obj) (r₁ : Nat) (α₁ : (E.Hom (genRep G g₁ r₁) V).obj 0)
        (δ₁ : (E.Hom T (genRep G g₁ r₁)).obj 0),
        E.comp0 α₁ δ₁ = h →
        β.toFun T q (Φ.act q ((E.Hom T (genRep G g₁ r₁)).map (toZeroMap q) δ₁) (genVal η g₁ r₁ α₁)) =
          E.comp.toFun q (η, (E.Hom T V).map (toZeroMap q) h) := by
      intro T h g₁ r₁ α₁ δ₁ hcomp
      rw [β.nat_act, hβ_genVal η g₁ r₁ α₁]
      dsimp only [simpYoneda]
      exact (E.comp_assoc q η ((E.Hom (genRep G g₁ r₁) V).map (toZeroMap q) α₁)
        ((E.Hom T (genRep G g₁ r₁)).map (toZeroMap q) δ₁)).trans
        (congrArg (fun u => E.comp.toFun q (η, u))
          ((map_comp0 q α₁ δ₁).trans (congrArg ((E.Hom T V).map (toZeroMap q)) hcomp)))
    let mη : MatchFam Φ (repSieve G V) q :=
      { val := fun {T} h hh =>
          let g := Classical.choose hh
          let r := Classical.choose (Classical.choose_spec hh)
          let α₀ := Classical.choose (Classical.choose_spec (Classical.choose_spec hh))
          let δ₀ := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hh)))
          Φ.act q ((E.Hom T (genRep G g r)).map (toZeroMap q) δ₀) (genVal η g r α₀)
        compat := fun {W' T} h hh k => by
          apply hβ_inj W' q
          rw [β.nat_act]
          have h1 : β.toFun T q (Φ.act q _ _) = E.comp.toFun q (η, (E.Hom T V).map (toZeroMap q) h) :=
            hval_indep h _ _ _ _
              (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hh))))
          have h2 : β.toFun W' q (Φ.act q _ _) = E.comp.toFun q (η, (E.Hom W' V).map (toZeroMap q) (E.comp0 h k)) :=
            hval_indep (E.comp0 h k) _ _ _ _
              (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec ((repSieve G V).closed h k hh)))))
          rw [h1, h2]
          dsimp only [simpYoneda]
          exact (E.comp_assoc q η ((E.Hom T V).map (toZeroMap q) h)
            ((E.Hom W' T).map (toZeroMap q) k)).trans
            (congrArg (fun u => E.comp.toFun q (η, u)) (map_comp0 q h k)) }
    rcases hdesc q mη with ⟨x, hx, _⟩
    refine ⟨x, ?_⟩
    apply pshMapSimplex_ext
    intro g r v σ
    have hmem : (repSieve G V).mem (yonedaGen G V g r v) :=
      ⟨g, r, yonedaGen G V g r v, E.id (genRep G g r), comp0_id _⟩
    have hxv := congrArg (fun mf => mf.val (yonedaGen G V g r v) hmem) hx
    dsimp only [resToMatch] at hxv
    have hβxv := congrArg (β.toFun (genRep G g r) q) hxv
    rw [β.nat_act] at hβxv
    have hmβ : β.toFun (genRep G g r) q (mη.val (yonedaGen G V g r v) hmem) =
        E.comp.toFun q (η, (E.Hom (genRep G g r) V).map (toZeroMap q) (yonedaGen G V g r v)) :=
      hval_indep (yonedaGen G V g r v) _ _ _ _
        (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hmem))))
    have hcomp_eq := hβxv.trans hmβ
    have heval := congrArg (fun (k : PShMapSimplex (genRep G g r) X q) =>
      k.toFun g r (G.id g, SimplexMap.id r) σ) hcomp_eq
    dsimp only [simpYoneda, E, simpPShCat, pshMapSSet, yonedaGen] at heval
    rw [(V.obj g).map_id r v, smallPSh_act_id G V g r v] at heval
    exact heval
  -- Build α : simpYoneda E X → Φ as the pointwise inverse of β
  let α : SimpPShHom (simpYoneda E X) Φ :=
    { toFun := fun V q η => Classical.choose (hβ_surj V q η)
      nat_simp := fun V σ η => by
        apply hβ_inj V _
        have h1 := Classical.choose_spec (hβ_surj V _ (((simpYoneda E X).obj V).map σ η))
        have h2 := Classical.choose_spec (hβ_surj V _ η)
        exact h1.trans ((congrArg (((simpYoneda E X).obj V).map σ) h2.symm).trans
          (β.nat_simp V σ (Classical.choose (hβ_surj V _ η))).symm)
      nat_act := fun {U V} q f η => by
        apply hβ_inj U q
        have h1 := Classical.choose_spec (hβ_surj U q ((simpYoneda E X).act q f η))
        have h2 := Classical.choose_spec (hβ_surj V q η)
        exact h1.trans ((congrArg ((simpYoneda E X).act q f) h2.symm).trans
          (β.nat_act q f (Classical.choose (hβ_surj V q η))).symm) }
  refine ⟨α, β, ?_, ?_⟩
  · apply simpPShHom_ext
    intro V q η
    exact Classical.choose_spec (hβ_surj V q η)
  · apply simpPShHom_ext
    intro V q x
    apply hβ_inj V q
    exact Classical.choose_spec (hβ_surj V q (β.toFun V q x))

private theorem part3_big_site_equivalence (G : SmallCat) :
    ∃ (J_can : GrothendieckTopology (simpPShCat G)),
      (∀ U S, J_can.cov U S ↔ CanCov (simpPShCat G) U S) ∧
      (∀ X : (simpPShCat G).Obj, J_can.cov X (repSieve G X)) ∧
      (∀ X : (simpPShCat G).Obj,
        IsCotensorPreserving G (simpYoneda (simpPShCat G) X) ∧
        IsSimpSheaf J_can (simpYoneda (simpPShCat G) X)) ∧
      (∀ X : (simpPShCat G).Obj, SimpPShIso (resBigPSh G (simpYoneda (simpPShCat G) X)) X) ∧
      (∀ Φ : SimpPSh (simpPShCat G),
        IsCotensorPreserving G Φ → IsSimpSheaf J_can Φ →
        SimpPShIso (simpYoneda (simpPShCat G) (resBigPSh G Φ)) Φ) := by
  refine ⟨canTopology (simpPShCat G), fun _ _ => Iff.rfl, repSieve_canCov G, ?_,
    res_yoneda_iso G, yoneda_res_iso G⟩
  intro X
  refine ⟨yoneda_isCotensorPreserving G X, ?_⟩
  intro U S hS
  have h := hS ((simpPShCat G).id U) X
  rw [pullbackSieve_id] at h
  exact h

/-! ### 5. Part 4: Strict Fineness & Non-Degeneracy on `SSet = simpPShCat UnitCat` -/

private theorem emptySieve_canCov :
    CanCov (simpPShCat UnitCat) (ssetObj emptySSet)
      (emptySieve (simpPShCat UnitCat) (ssetObj emptySSet)) := by
  intro V f W q m
  let η : ((simpPShCat UnitCat).Hom V W).obj q :=
    PShMapSimplex.mk
      (fun u r v _ => Empty.elim (f.toFun u r v (toZeroMap r)))
      (fun u _ v _ => Empty.elim (f.toFun u _ v (toZeroMap _)))
      (fun r _ v _ => Empty.elim (f.toFun () r v (toZeroMap r)))
  refine ⟨η, ?_, ?_⟩
  · apply matchFam_ext
    intro T g hg
    exact False.elim hg
  · intro η' _
    apply pshMapSimplex_ext
    intro u r v _
    exact Empty.elim (f.toFun u r v (toZeroMap r))

private theorem emptySieve_not_triv :
    ¬ (trivTopology (simpPShCat UnitCat)).cov (ssetObj emptySSet)
      (emptySieve (simpPShCat UnitCat) (ssetObj emptySSet)) := by
  intro h
  exact h ((simpPShCat UnitCat).id (ssetObj emptySSet))

private def leftSubObj (V : (simpPShCat UnitCat).Obj)
    (f : ((simpPShCat UnitCat).Hom V (ssetObj (coprodSSet (stdSimplex 0) (stdSimplex 0)))).obj 0) :
    (simpPShCat UnitCat).Obj where
  obj := fun _ =>
    { obj := fun r => { v : (V.obj ()).obj r // ∃ a, f.toFun () r v (toZeroMap r) = Sum.inl a }
      map := fun σ p =>
        ⟨(V.obj ()).map σ p.1, by
          rcases p.2 with ⟨a, ha⟩
          refine ⟨SimplexMap.comp a σ, ?_⟩
          have hnat := f.nat_simp () σ p.1 (toZeroMap _)
          rw [toZeroMap_comp σ] at hnat
          rw [hnat, ha]
          rfl⟩
      map_id := fun r p => Subtype.ext ((V.obj ()).map_id r p.1)
      map_comp := fun g h p => Subtype.ext ((V.obj ()).map_comp g h p.1) }
  act := fun q _ p => p
  act_nat := fun _ _ _ => rfl
  act_id := fun _ _ _ => rfl
  act_comp := fun _ _ _ _ => rfl

private def rightSubObj (V : (simpPShCat UnitCat).Obj)
    (f : ((simpPShCat UnitCat).Hom V (ssetObj (coprodSSet (stdSimplex 0) (stdSimplex 0)))).obj 0) :
    (simpPShCat UnitCat).Obj where
  obj := fun _ =>
    { obj := fun r => { v : (V.obj ()).obj r // ∃ b, f.toFun () r v (toZeroMap r) = Sum.inr b }
      map := fun σ p =>
        ⟨(V.obj ()).map σ p.1, by
          rcases p.2 with ⟨b, hb⟩
          refine ⟨SimplexMap.comp b σ, ?_⟩
          have hnat := f.nat_simp () σ p.1 (toZeroMap _)
          rw [toZeroMap_comp σ] at hnat
          rw [hnat, hb]
          rfl⟩
      map_id := fun r p => Subtype.ext ((V.obj ()).map_id r p.1)
      map_comp := fun g h p => Subtype.ext ((V.obj ()).map_comp g h p.1) }
  act := fun q _ p => p
  act_nat := fun _ _ _ => rfl
  act_id := fun _ _ _ => rfl
  act_comp := fun _ _ _ _ => rfl

private theorem binaryCoprodSieve_canCov :
    CanCov (simpPShCat UnitCat) (ssetObj (coprodSSet (stdSimplex 0) (stdSimplex 0)))
      binaryCoprodSieve := by
  let E := simpPShCat UnitCat
  intro V f W q m
  let VL := leftSubObj V f
  let VR := rightSubObj V f
  let ιL : (E.Hom VL V).obj 0 :=
    PShMapSimplex.mk
      (fun u _ p _ => by cases u; exact p.1)
      (fun u _ _ _ => by cases u; rfl)
      (fun _ _ p _ => by
        dsimp only [VL, leftSubObj]
        exact (V.act_id () _ p.1).symm)
  let ιR : (E.Hom VR V).obj 0 :=
    PShMapSimplex.mk
      (fun u _ p _ => by cases u; exact p.1)
      (fun u _ _ _ => by cases u; rfl)
      (fun _ _ p _ => by
        dsimp only [VR, rightSubObj]
        exact (V.act_id () _ p.1).symm)
  have hLmem : (pullbackSieve binaryCoprodSieve f).mem ιL := by
    apply Or.inl
    intro r p σ
    have hs : σ = toZeroMap r := by
      apply simplexMap_ext; intro i
      exact Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp (σ.toFun i).isLt))
    rw [hs]
    exact p.2
  have hRmem : (pullbackSieve binaryCoprodSieve f).mem ιR := by
    apply Or.inr
    intro r p σ
    have hs : σ = toZeroMap r := by
      apply simplexMap_ext; intro i
      exact Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp (σ.toFun i).isLt))
    rw [hs]
    exact p.2
  let mL : PShMapSimplex VL W q := m.val ιL hLmem
  let mR : PShMapSimplex VR W q := m.val ιR hRmem
  let η : (E.Hom V W).obj q :=
    PShMapSimplex.mk
      (fun u r v σ =>
        match hfv : f.toFun () r (by cases u; exact v) (toZeroMap r) with
        | Sum.inl a => mL.toFun u r ⟨by cases u; exact v, ⟨a, hfv⟩⟩ σ
        | Sum.inr b => mR.toFun u r ⟨by cases u; exact v, ⟨b, hfv⟩⟩ σ)
      (fun u τ v σ => by
        cases u
        dsimp only
        split
        · rename_i a' ha'
          split
          · rename_i a ha
            exact mL.nat_simp () τ ⟨v, ⟨a, ha⟩⟩ σ
          · rename_i b hb
            have hnat := f.nat_simp () τ v (toZeroMap _)
            rw [toZeroMap_comp τ, hb] at hnat
            dsimp only [ssetObj, coprodSSet, stdSimplex] at hnat
            rw [hnat] at ha'; cases ha'
        · rename_i b' hb'
          split
          · rename_i a ha
            have hnat := f.nat_simp () τ v (toZeroMap _)
            rw [toZeroMap_comp τ, ha] at hnat
            dsimp only [ssetObj, coprodSSet, stdSimplex] at hnat
            rw [hnat] at hb'; cases hb'
          · rename_i b hb
            exact mR.nat_simp () τ ⟨v, ⟨b, hb⟩⟩ σ)
      (fun {u₁ u₂} r g v σ => by
        cases u₁; cases u₂; cases g
        dsimp only
        have hvid : V.act r () v = v := V.act_id () r v
        have hwid : ∀ w : (W.obj ()).obj r, W.act r () w = w := fun w => W.act_id () r w
        rw [hvid]
        exact (hwid _).symm)
  refine ⟨η, ?_, ?_⟩
  · apply matchFam_ext
    intro T h hh
    apply pshMapSimplex_ext
    intro u r t σ
    cases u
    cases hh with
    | inl hl =>
      let hL : (E.Hom T VL).obj 0 :=
        PShMapSimplex.mk
          (fun u' k x τ => by
            cases u'
            refine ⟨h.toFun () k x τ, ?_⟩
            have hτ : τ = toZeroMap k := by
              apply simplexMap_ext; intro i
              exact Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp (τ.toFun i).isLt))
            rw [hτ]
            exact hl k x (toZeroMap k))
          (fun u' τ x ρ => by cases u'; exact Subtype.ext (h.nat_simp () τ x ρ))
          (fun {u₁ u₂} k g x ρ => by
            cases u₁; cases u₂; cases g
            apply Subtype.ext
            dsimp only [VL, leftSubObj]
            exact (h.nat_act k PUnit.unit x ρ).trans (smallPSh_act_id UnitCat V () k _))
      have hfac : E.comp0 ιL hL = h := by
        apply pshMapSimplex_ext; intro u' k x τ; cases u'; rfl
      have hcomp := m.compat ιL hLmem hL
      have hm_eq : m.val (E.comp0 ιL hL) ((pullbackSieve binaryCoprodSieve f).closed ιL hL hLmem) =
          m.val h (Or.inl hl) := by
        have : ∀ (a b : (E.Hom T V).obj 0) (hab : a = b)
            (ha : (pullbackSieve binaryCoprodSieve f).mem a)
            (hb : (pullbackSieve binaryCoprodSieve f).mem b),
            m.val a ha = m.val b hb := by
          intro a b hab ha hb; subst hab; rfl
        exact this _ _ hfac _ _
      have heval := congrArg (fun (k : PShMapSimplex T W q) => k.toFun () r t σ) (hcomp.trans hm_eq)
      dsimp only [resToMatch, simpYoneda, E, simpPShCat, pshMapSSet, η]
      have hσ : SimplexMap.comp (toZeroMap q) σ = toZeroMap r := toZeroMap_comp σ
      rw [hσ]
      rcases hl r t (toZeroMap r) with ⟨a, ha⟩
      dsimp only [SimpCat.comp0, simpPShCat, pshMapSSet] at ha
      split
      · rename_i a' ha'
        rw [← heval]
        dsimp only [simpYoneda, E, simpPShCat, pshMapSSet, hL, mL]
        have hσ2 : SimplexMap.comp (toZeroMap q) σ = toZeroMap r := toZeroMap_comp σ
        rw [hσ2]
      · rename_i b' hb'
        rw [ha] at hb'; cases hb'
    | inr hr =>
      let hR : (E.Hom T VR).obj 0 :=
        PShMapSimplex.mk
          (fun u' k x τ => by
            cases u'
            refine ⟨h.toFun () k x τ, ?_⟩
            have hτ : τ = toZeroMap k := by
              apply simplexMap_ext; intro i
              exact Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp (τ.toFun i).isLt))
            rw [hτ]
            exact hr k x (toZeroMap k))
          (fun u' τ x ρ => by cases u'; exact Subtype.ext (h.nat_simp () τ x ρ))
          (fun {u₁ u₂} k g x ρ => by
            cases u₁; cases u₂; cases g
            apply Subtype.ext
            dsimp only [VR, rightSubObj]
            exact (h.nat_act k PUnit.unit x ρ).trans (smallPSh_act_id UnitCat V () k _))
      have hfac : E.comp0 ιR hR = h := by
        apply pshMapSimplex_ext; intro u' k x τ; cases u'; rfl
      have hcomp := m.compat ιR hRmem hR
      have hm_eq : m.val (E.comp0 ιR hR) ((pullbackSieve binaryCoprodSieve f).closed ιR hR hRmem) =
          m.val h (Or.inr hr) := by
        have : ∀ (a b : (E.Hom T V).obj 0) (hab : a = b)
            (ha : (pullbackSieve binaryCoprodSieve f).mem a)
            (hb : (pullbackSieve binaryCoprodSieve f).mem b),
            m.val a ha = m.val b hb := by
          intro a b hab ha hb; subst hab; rfl
        exact this _ _ hfac _ _
      have heval := congrArg (fun (k : PShMapSimplex T W q) => k.toFun () r t σ) (hcomp.trans hm_eq)
      dsimp only [resToMatch, simpYoneda, E, simpPShCat, pshMapSSet, η]
      have hσ : SimplexMap.comp (toZeroMap q) σ = toZeroMap r := toZeroMap_comp σ
      rw [hσ]
      rcases hr r t (toZeroMap r) with ⟨b, hb⟩
      dsimp only [SimpCat.comp0, simpPShCat, pshMapSSet] at hb
      split
      · rename_i a' ha'
        rw [hb] at ha'; cases ha'
      · rename_i b' hb'
        rw [← heval]
        dsimp only [simpYoneda, E, simpPShCat, pshMapSSet, hR, mR]
        have hσ2 : SimplexMap.comp (toZeroMap q) σ = toZeroMap r := toZeroMap_comp σ
        rw [hσ2]
  · intro η' hη'
    apply pshMapSimplex_ext
    intro u r v σ
    cases u
    dsimp only [η]
    split
    · rename_i a hfv
      have h1 := congrArg (fun mf => (mf.val ιL hLmem).toFun () r ⟨v, ⟨a, hfv⟩⟩ σ) hη'
      exact h1
    · rename_i b hfv
      have h1 := congrArg (fun mf => (mf.val ιR hRmem).toFun () r ⟨v, ⟨b, hfv⟩⟩ σ) hη'
      exact h1

private theorem binaryCoprodSieve_not_triv :
    ¬ (trivTopology (simpPShCat UnitCat)).cov
      (ssetObj (coprodSSet (stdSimplex 0) (stdSimplex 0))) binaryCoprodSieve := by
  intro h
  have hid := h ((simpPShCat UnitCat).id (ssetObj (coprodSSet (stdSimplex 0) (stdSimplex 0))))
  cases hid with
  | inl hl =>
    rcases hl 0 (Sum.inr (SimplexMap.id 0)) (SimplexMap.id 0) with ⟨a, ha⟩
    cases ha
  | inr hr =>
    rcases hr 0 (Sum.inl (SimplexMap.id 0)) (SimplexMap.id 0) with ⟨b, hb⟩
    cases hb

private def constBoolBigPSh : SimpPSh (simpPShCat UnitCat) where
  obj := fun _ => constSSet Bool
  act := fun _ _ b => b
  act_nat := fun _ _ _ => rfl
  act_id := fun _ _ _ => rfl
  act_comp := fun _ _ _ _ => rfl

private theorem constBool_trivSheaf :
    IsSimpSheaf (trivTopology (simpPShCat UnitCat)) constBoolBigPSh := by
  intro U S hS
  exact descent_of_id_mem constBoolBigPSh S (hS ((simpPShCat UnitCat).id U))

private theorem constBool_not_canSheaf :
    ¬ (∀ U S, CanCov (simpPShCat UnitCat) U S → IsSieveDescent constBoolBigPSh S) := by
  intro h
  have hdesc := h (ssetObj emptySSet) (emptySieve (simpPShCat UnitCat) (ssetObj emptySSet)) emptySieve_canCov
  rcases hdesc 0 (resToMatch constBoolBigPSh (emptySieve (simpPShCat UnitCat) (ssetObj emptySSet)) 0 true) with
    ⟨b, _, huniq⟩
  have htrue : true = b := huniq true rfl
  have hfalse : false = b := by
    apply huniq false
    apply matchFam_ext
    intro _ _ hg
    exact False.elim hg
  have htf : true = false := htrue.trans hfalse.symm
  cases htf

/-! ### 6. Final Assembly -/

theorem OMA.solution : type_of% @OMA.S_mo_83351.main :=
  ⟨⟨part1_canonical_topology, part1_canonical_topology⟩,
   part2_simplicial_yoneda,
   part3_big_site_equivalence,
   ⟨emptySieve_canCov, emptySieve_not_triv,
    binaryCoprodSieve_canCov, binaryCoprodSieve_not_triv,
    ⟨constBoolBigPSh, constBool_trivSheaf, constBool_not_canSheaf⟩⟩⟩
