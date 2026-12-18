import OMAStatements.S_mo_233774
import Mathlib.Init

/-!
# First-Principles Proof for mo-233774:
# Groupoids representing mapping stacks

Zero-`Classical.choice` proof of `OMA.S_mo_233774.main`.
-/

open OMA.S_mo_233774

namespace OMA.P_mo_233774

/-! ## Section 1: Extensionality Helpers -/

private theorem grpdHom_eq {G H : Grpd} {F K : GrpdHom G H}
    (hObj : ∀ x, F.onObj x = K.onObj x)
    (hHom : ∀ {x y : G.Obj} (f : G.Hom x y),
      HEq (F.onHom f) (K.onHom f)) : F = K := by
  cases F with
  | mk fObj fHom fId fComp =>
    cases K with
    | mk kObj kHom kId kComp =>
      have h1 : fObj = kObj := funext hObj
      subst h1
      have h2 : @fHom = @kHom := by
        funext x y f
        exact eq_of_heq (hHom f)
      subst h2
      rfl

private theorem grpdNatIso_eq {G H : Grpd} {F K : GrpdHom G H} {α β : GrpdNatIso F K}
    (h : ∀ x, α.app x = β.app x) : α = β := by
  cases α
  cases β
  have h1 : _ = _ := funext h
  simp only [GrpdNatIso.mk.injEq]
  exact h1

private theorem simplexHom_eq {m n : Nat} {f g : SimplexHom m n}
    (h : ∀ i, f.toFun i = g.toFun i) : f = g := by
  cases f
  cases g
  simp only [SimplexHom.mk.injEq]
  exact funext h

private theorem ssetHom_eq {A B : SSet} {Φ Ψ : SSetHom A B}
    (h : ∀ n x, Φ.app n x = Ψ.app n x) : Φ = Ψ := by
  cases Φ
  cases Ψ
  simp only [SSetHom.mk.injEq]
  funext n x
  exact h n x

private theorem nerveSimplex_eq {G : Grpd} {n : Nat} {s t : NerveSimplex G n}
    (hV : ∀ i, s.verts i = t.verts i)
    (hE : ∀ (i j : Fin (n + 1)) (hij : i.val ≤ j.val),
      HEq (s.edge i j hij) (t.edge i j hij)) : s = t := by
  cases s with
  | mk sV sE sId sComp =>
    cases t with
    | mk tV tE tId tComp =>
      have h1 : sV = tV := funext hV
      subst h1
      have h2 : sE = tE := by
        funext i j hij
        exact eq_of_heq (hE i j hij)
      subst h2
      rfl

/-! ## Section 2: Groupoid Exponential Adjunction (Part 1) -/

private def grpdUncurry {T A M : Grpd} (F : GrpdHom T (mapGrpd A M)) :
    GrpdHom (prodGrpd T A) M where
  onObj p := (F.onObj p.1).onObj p.2
  onHom {p q} f := M.comp ((F.onObj p.1).onHom f.2) ((F.onHom f.1).app q.2)
  map_id p := by
    change M.comp ((F.onObj p.1).onHom (A.id p.2)) ((F.onHom (T.id p.1)).app p.2) =
      M.id ((F.onObj p.1).onObj p.2)
    rw [(F.onObj p.1).map_id, F.map_id]
    exact M.comp_id _
  map_comp {p q r} f g := by
    change M.comp ((F.onObj p.1).onHom (A.comp f.2 g.2))
        ((F.onHom (T.comp f.1 g.1)).app r.2) =
      M.comp (M.comp ((F.onObj p.1).onHom f.2) ((F.onHom f.1).app q.2))
        (M.comp ((F.onObj q.1).onHom g.2) ((F.onHom g.1).app r.2))
    rw [(F.onObj p.1).map_comp, F.map_comp]
    change M.comp (M.comp ((F.onObj p.1).onHom f.2) ((F.onObj p.1).onHom g.2))
        (M.comp ((F.onHom f.1).app r.2) ((F.onHom g.1).app r.2)) = _
    rw [M.comp_assoc ((F.onObj p.1).onHom f.2),
        ← M.comp_assoc ((F.onObj p.1).onHom g.2),
        (F.onHom f.1).nat g.2,
        M.comp_assoc ((F.onHom f.1).app q.2),
        ← M.comp_assoc ((F.onObj p.1).onHom f.2)]

private def grpdCurry {T A M : Grpd} (H : GrpdHom (prodGrpd T A) M) :
    GrpdHom T (mapGrpd A M) where
  onObj t := {
    onObj := fun a => H.onObj (t, a)
    onHom := fun f2 => H.onHom (T.id t, f2)
    map_id := fun a => H.map_id (t, a)
    map_comp := fun {a1 a2 a3} f2 g2 => by
      let u1 : (prodGrpd T A).Hom (t, a1) (t, a2) := (T.id t, f2)
      let u2 : (prodGrpd T A).Hom (t, a2) (t, a3) := (T.id t, g2)
      have h : ((T.id t, A.comp f2 g2) : (prodGrpd T A).Hom (t, a1) (t, a3)) =
          (prodGrpd T A).comp u1 u2 := by
        change (T.id t, A.comp f2 g2) = (T.comp (T.id t) (T.id t), A.comp f2 g2)
        rw [T.id_comp]
      exact (congrArg H.onHom h).trans (H.map_comp u1 u2)
  }
  onHom {t1 t2} f1 := {
    app := fun a => H.onHom (f1, A.id a)
    nat := fun {a1 a2} f2 => by
      let u1 : (prodGrpd T A).Hom (t1, a1) (t1, a2) := (T.id t1, f2)
      let u2 : (prodGrpd T A).Hom (t1, a2) (t2, a2) := (f1, A.id a2)
      let v1 : (prodGrpd T A).Hom (t1, a1) (t2, a1) := (f1, A.id a1)
      let v2 : (prodGrpd T A).Hom (t2, a1) (t2, a2) := (T.id t2, f2)
      have heq : (prodGrpd T A).comp u1 u2 = (prodGrpd T A).comp v1 v2 := by
        change (T.comp (T.id t1) f1, A.comp f2 (A.id a2)) =
          (T.comp f1 (T.id t2), A.comp (A.id a1) f2)
        rw [T.id_comp, T.comp_id, A.comp_id, A.id_comp]
      exact (H.map_comp u1 u2).symm.trans ((congrArg H.onHom heq).trans (H.map_comp v1 v2))
  }
  map_id t := by
    apply grpdNatIso_eq
    intro a
    exact H.map_id (t, a)
  map_comp {t1 t2 t3} f1 g1 := by
    apply grpdNatIso_eq
    intro a
    let u1 : (prodGrpd T A).Hom (t1, a) (t2, a) := (f1, A.id a)
    let u2 : (prodGrpd T A).Hom (t2, a) (t3, a) := (g1, A.id a)
    have heq : ((T.comp f1 g1, A.id a) : (prodGrpd T A).Hom (t1, a) (t3, a)) =
        (prodGrpd T A).comp u1 u2 := by
      change (T.comp f1 g1, A.id a) = (T.comp f1 g1, A.comp (A.id a) (A.id a))
      rw [A.id_comp]
    exact (congrArg H.onHom heq).trans (H.map_comp u1 u2)

private theorem part_grpd_adj (T A M : Grpd) :
    ∃ (toFun : GrpdHom T (mapGrpd A M) → GrpdHom (prodGrpd T A) M)
      (invFun : GrpdHom (prodGrpd T A) M → GrpdHom T (mapGrpd A M)),
      (∀ F, invFun (toFun F) = F) ∧ (∀ H, toFun (invFun H) = H) := by
  refine ⟨grpdUncurry, grpdCurry, ?_, ?_⟩
  · intro F
    have hObj : ∀ t : T.Obj, (grpdCurry (grpdUncurry F)).onObj t = F.onObj t := by
      intro t
      apply grpdHom_eq
      · intro a; rfl
      · intro a1 a2 f2
        change HEq (M.comp ((F.onObj t).onHom f2) ((F.onHom (T.id t)).app a2)) ((F.onObj t).onHom f2)
        rw [F.map_id]
        change HEq (M.comp ((F.onObj t).onHom f2) (M.id ((F.onObj t).onObj a2))) ((F.onObj t).onHom f2)
        rw [M.comp_id]
    apply grpdHom_eq hObj
    intro t1 t2 f1
    have hEq : ∀ {X1 X2 Y1 Y2 : GrpdHom A M} (e1 : X1 = Y1) (e2 : X2 = Y2)
        (α : GrpdNatIso X1 X2) (β : GrpdNatIso Y1 Y2),
        (∀ a, HEq (α.app a) (β.app a)) → HEq α β := by
      intro X1 X2 Y1 Y2 e1 e2 α β happ
      subst e1; subst e2
      exact heq_of_eq (grpdNatIso_eq (fun a => eq_of_heq (happ a)))
    apply hEq (hObj t1) (hObj t2)
    intro a
    change HEq (M.comp ((F.onObj t1).onHom (A.id a)) ((F.onHom f1).app a)) ((F.onHom f1).app a)
    rw [(F.onObj t1).map_id, M.id_comp]
  · intro H
    apply grpdHom_eq
    · intro p; rfl
    · intro p q f
      let u1 : (prodGrpd T A).Hom p (p.1, q.2) := (T.id p.1, f.2)
      let u2 : (prodGrpd T A).Hom (p.1, q.2) q := (f.1, A.id q.2)
      have heq : (prodGrpd T A).comp u1 u2 = f := by
        cases f
        change (T.comp (T.id p.1) _, A.comp _ (A.id q.2)) = _
        rw [T.id_comp, A.comp_id]
      exact heq_of_eq ((H.map_comp u1 u2).symm.trans (congrArg H.onHom heq))

/-! ## Section 3: Cover-Refinement Invariance (Part 2) -/

private def cechSection {U V N : Type} {p : U → N} {q : V → N}
    {r : V → U} (hr : ∀ v, p (r v) = q v)
    (s : U → V) (hs : ∀ u, p (r (s u)) = p u) :
    GrpdHom (cechGrpd p) (cechGrpd q) where
  onObj u := s u
  onHom {u1 u2} f :=
    ⟨(hr (s u1)).symm.trans ((hs u1).trans (f.eq.trans ((hs u2).symm.trans (hr (s u2)))))⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private def cocyclePushforward {U V N : Type} {p : U → N} {q : V → N}
    {r : V → U} (hr : ∀ v, p (r v) = q v)
    (s : U → V) (hs : ∀ u, p (r (s u)) = p u) (M : Grpd) :
    GrpdHom (cocycleGrpd q M) (cocycleGrpd p M) where
  onObj K := grpdComp (cechSection hr s hs) K
  onHom α := {
    app := fun u => α.app (s u)
    nat := fun f => α.nat ((cechSection hr s hs).onHom f)
  }
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem part_cover_refinement (U V N : Type) (p : U → N) (q : V → N)
    (r : V → U) (hr : ∀ v, p (r v) = q v) (s : U → V) (M : Grpd)
    (hs : ∀ u, p (r (s u)) = p u) :
    ∃ E : GrpdEquiv (cocycleGrpd p M) (cocycleGrpd q M),
      E.toFun = cocyclePullback r hr M := by
  let invF := cocyclePushforward hr s hs M
  refine ⟨{
    toFun := cocyclePullback r hr M
    invFun := invF
    unit := {
      app := fun F => {
        app := fun u => F.onHom ⟨(hs u).symm⟩
        nat := fun {u1 u2} f => by
          let F' : GrpdHom (cechGrpd p) M := F
          exact (F'.map_comp f ⟨(hs u2).symm⟩).symm.trans
            (F'.map_comp ⟨(hs u1).symm⟩ ((cechRefine r hr).onHom ((cechSection hr s hs).onHom f)))
      }
      nat := fun {F1 F2} α => by
        apply grpdNatIso_eq
        intro u
        exact (α.nat ⟨(hs u).symm⟩).symm
    }
    counit := {
      app := fun K => {
        app := fun v => K.onHom ⟨(hr (s (r v))).symm.trans ((hs (r v)).trans (hr v))⟩
        nat := fun {v1 v2} f => by
          let K' : GrpdHom (cechGrpd q) M := K
          exact (K'.map_comp ((cechSection hr s hs).onHom ((cechRefine r hr).onHom f))
              ⟨(hr (s (r v2))).symm.trans ((hs (r v2)).trans (hr v2))⟩).symm.trans
            (K'.map_comp ⟨(hr (s (r v1))).symm.trans ((hs (r v1)).trans (hr v1))⟩ f)
      }
      nat := fun {K1 K2} α => by
        apply grpdNatIso_eq
        intro v
        exact (α.nat ⟨(hr (s (r v))).symm.trans ((hs (r v)).trans (hr v))⟩).symm
    }
  }, rfl⟩

/-! ## Section 4: Loop-Space Mapping Stack `Map(S^1, BG) ~= [G /_ad G]` (Part 3) -/

private theorem cg_inv_one (G : ConcreteGroup) : G.inv G.one = G.one := by
  have h := G.mul_one (G.inv G.one)
  rw [G.inv_mul] at h
  exact h.symm

private theorem mv_monodromy_conj (G : ConcreteGroup)
    (c1 c2 : G.Carrier × G.Carrier) (α : MVCoboundary G c1 c2) :
    G.mul α.h1 (mvMonodromy G c1) = G.mul (mvMonodromy G c2) α.h1 := by
  dsimp only [mvMonodromy]
  have hneg : G.mul α.h0 (G.inv c1.2) = G.mul (G.inv c2.2) α.h1 := by
    have h := congrArg (fun t => G.mul (G.inv c2.2) (G.mul t (G.inv c1.2))) α.eq_neg.symm
    rw [G.mul_assoc c2.2 α.h0 (G.inv c1.2), ← G.mul_assoc (G.inv c2.2) c2.2,
        G.inv_mul, G.one_mul,
        G.mul_assoc α.h1 c1.2 (G.inv c1.2), G.mul_inv, G.mul_one] at h
    exact h
  calc
    G.mul α.h1 (G.mul c1.1 (G.inv c1.2))
      = G.mul (G.mul α.h1 c1.1) (G.inv c1.2) := (G.mul_assoc _ _ _).symm
    _ = G.mul (G.mul c2.1 α.h0) (G.inv c1.2) := by rw [α.eq_pos]
    _ = G.mul c2.1 (G.mul α.h0 (G.inv c1.2)) := G.mul_assoc _ _ _
    _ = G.mul c2.1 (G.mul (G.inv c2.2) α.h1) := by rw [hneg]
    _ = G.mul (G.mul c2.1 (G.inv c2.2)) α.h1 := (G.mul_assoc _ _ _).symm

private theorem part_mv_inertia (G : ConcreteGroup) :
    Nonempty (GrpdEquiv (mvCocycleGrpd G) (inertiaGrpd G)) ∧
    (∀ (c1 c2 : G.Carrier × G.Carrier) (α : MVCoboundary G c1 c2),
      G.mul α.h1 (mvMonodromy G c1) = G.mul (mvMonodromy G c2) α.h1) := by
  refine ⟨⟨{
    toFun := {
      onObj := fun c => mvMonodromy G c
      onHom := fun α => ⟨α.h1, mv_monodromy_conj G _ _ α⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl
    }
    invFun := {
      onObj := fun x => (x, G.one)
      onHom := fun β => {
        h0 := β.h
        h1 := β.h
        eq_pos := β.conj_eq
        eq_neg := by rw [G.mul_one, G.one_mul]
      }
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl
    }
    unit := {
      app := fun c => {
        h0 := c.2
        h1 := G.one
        eq_pos := by
          let g1 : G.Carrier := c.1
          let g2 : G.Carrier := c.2
          change G.mul G.one g1 = G.mul (G.mul g1 (G.inv g2)) g2
          rw [G.one_mul, G.mul_assoc, G.inv_mul, G.mul_one]
        eq_neg := by
          let g2 : G.Carrier := c.2
          change G.mul G.one g2 = G.mul G.one g2
          rfl
      }
      nat := fun α => by
        change MVCoboundary.mk (G.mul _ α.h0) (G.mul G.one α.h1) _ _ =
          MVCoboundary.mk (G.mul α.h1 _) (G.mul α.h1 G.one) _ _
        congr 1
        · exact α.eq_neg.symm
        · rw [G.one_mul, G.mul_one]
    }
    counit := {
      app := fun x => ⟨G.one, by
        let x' : G.Carrier := x
        change G.mul G.one (G.mul x' (G.inv G.one)) = G.mul x' G.one
        rw [cg_inv_one, G.mul_one, G.one_mul]⟩
      nat := fun β => by
        change ConjHom.mk (G.mul G.one β.h) _ = ConjHom.mk (G.mul β.h G.one) _
        congr 1
        rw [G.one_mul, G.mul_one]
    }
  }⟩, mv_monodromy_conj G⟩

private theorem part_z2_mobius :
    MVCoboundary z2Group (false, true) (false, false) → False := by
  intro α
  have h1 := α.eq_pos
  have h2 := α.eq_neg
  dsimp only [z2Group] at h1 h2
  cases h0 : α.h0 <;> cases h1' : α.h1 <;> rw [h0, h1'] at h1 h2 <;> cases h1 <;> cases h2

/-! ## Section 5: Simplicial Exponential Adjunction & Čech Nerve (Part 4a & 4b) -/

private def ssetUncurry {K A B : SSet} (Φ : SSetHom K (mapSSet A B)) :
    SSetHom (prodSSet K A) B where
  app n p := (Φ.app n p.1).app n (simplexId n, p.2)
  nat {m n} f p := by
    change (Φ.app m (K.map f p.1)).app m (simplexId m, A.map f p.2) =
      B.map f ((Φ.app n p.1).app n (simplexId n, p.2))
    rw [Φ.nat f p.1]
    change (Φ.app n p.1).app m (simplexComp f (simplexId m), A.map f p.2) = _
    have hcomp : simplexComp f (simplexId m) = simplexComp (simplexId n) f := rfl
    rw [hcomp]
    exact (Φ.app n p.1).nat f (simplexId n, p.2)

private def ssetCurry {K A B : SSet} (Ψ : SSetHom (prodSSet K A) B) :
    SSetHom K (mapSSet A B) where
  app k x := {
    app := fun n p => Ψ.app n (K.map p.1 x, p.2)
    nat := fun {m n} f p => by
      rcases p with ⟨σ, a⟩
      let σ' : SimplexHom n k := σ
      change Ψ.app m (K.map (simplexComp σ' f) x, A.map f a) =
        B.map f (Ψ.app n (K.map σ' x, a))
      rw [K.map_comp f σ' x]
      exact Ψ.nat f (K.map σ' x, a)
  }
  nat {m n} f x := by
    apply ssetHom_eq
    intro r p
    rcases p with ⟨σ, a⟩
    let σ' : SimplexHom r m := σ
    change Ψ.app r (K.map σ' (K.map f x), a) = Ψ.app r (K.map (simplexComp f σ') x, a)
    rw [K.map_comp σ' f x]

private theorem part_sset_adj (K A B : SSet) :
    ∃ (toFun : SSetHom K (mapSSet A B) → SSetHom (prodSSet K A) B)
      (invFun : SSetHom (prodSSet K A) B → SSetHom K (mapSSet A B)),
      (∀ Φ, invFun (toFun Φ) = Φ) ∧ (∀ Ψ, toFun (invFun Ψ) = Ψ) := by
  refine ⟨ssetUncurry, ssetCurry, ?_, ?_⟩
  · intro Φ
    apply ssetHom_eq
    intro k x
    apply ssetHom_eq
    intro n p
    rcases p with ⟨σ, a⟩
    change (Φ.app n (K.map σ x)).app n (simplexId n, a) = (Φ.app k x).app n (σ, a)
    rw [Φ.nat σ x]
    rfl
  · intro Ψ
    apply ssetHom_eq
    intro n p
    rcases p with ⟨x, a⟩
    change Ψ.app n (K.map (simplexId n) x, a) = Ψ.app n (x, a)
    rw [K.map_id]

private theorem part_cech_nerve_iso (U N : Type) (p : U → N) :
    Nonempty (SSetIso (cechNerve p) (nerveGrpd (cechGrpd p))) := by
  refine ⟨{
    toFun := {
      app := fun _ s => {
        verts := s.verts
        edge := fun i j _ => ⟨s.fiber i j⟩
        edge_id := fun _ => rfl
        edge_comp := fun _ _ _ _ _ => rfl
      }
      nat := fun _ _ => rfl
    }
    invFun := {
      app := fun _ s => {
        verts := s.verts
        fiber := fun i j =>
          match Nat.le_total i.val j.val with
          | Or.inl hij => (s.edge i j hij).eq
          | Or.inr hji => (s.edge j i hji).eq.symm
      }
      nat := fun _ _ => rfl
    }
    left_inv := fun _ s => by cases s; rfl
    right_inv := fun _ s => by
      apply nerveSimplex_eq (fun _ => rfl)
      intro i j hij
      exact heq_of_eq (by cases s.edge i j hij; rfl)
  }⟩

/-! ## Section 6: Full Simplicial Isomorphism `N(mapGrpd A M) ~= Map(N(A), N(M))` (Part 4c) -/

private def constSimplexHom (m : Nat) {n : Nat} (v : Fin (n + 1)) : SimplexHom m n where
  toFun _ := v
  mono _ _ _ := Nat.le_refl _

private def pairSimplexHom {n : Nat} (i j : Fin (n + 1)) (hij : i.val ≤ j.val) :
    SimplexHom 1 n where
  toFun
    | ⟨0, _⟩ => i
    | ⟨1, _⟩ => j
  mono a b hab := by
    cases a with
    | mk av ha =>
      cases b with
      | mk bv hb =>
        match av, bv with
        | 0, 0 => exact Nat.le_refl _
        | 0, 1 => exact hij
        | 1, 0 => exact False.elim (by dsimp only at *; omega)
        | 1, 1 => exact Nat.le_refl _

private def triSimplexHom {n : Nat} (i j l : Fin (n + 1))
    (hij : i.val ≤ j.val) (hjl : j.val ≤ l.val) : SimplexHom 2 n where
  toFun
    | ⟨0, _⟩ => i
    | ⟨1, _⟩ => j
    | ⟨2, _⟩ => l
  mono a b hab := by
    cases a with
    | mk av ha =>
      cases b with
      | mk bv hb =>
        match av, bv with
        | 0, 0 => exact Nat.le_refl _
        | 0, 1 => exact hij
        | 0, 2 => exact Nat.le_trans hij hjl
        | 1, 0 => exact False.elim (by dsimp only at *; omega)
        | 1, 1 => exact Nat.le_refl _
        | 1, 2 => exact hjl
        | 2, 0 => exact False.elim (by dsimp only at *; omega)
        | 2, 1 => exact False.elim (by dsimp only at *; omega)
        | 2, 2 => exact Nat.le_refl _

private def constNerve (G : Grpd) (n : Nat) (x : G.Obj) : NerveSimplex G n where
  verts _ := x
  edge _ _ _ := G.id x
  edge_id _ := rfl
  edge_comp _ _ _ _ _ := G.id_comp _

private def edgeNerve (G : Grpd) {x y : G.Obj} (f : G.Hom x y) : NerveSimplex G 1 where
  verts
    | ⟨0, _⟩ => x
    | ⟨1, _⟩ => y
  edge a b hab :=
    match a, b with
    | ⟨0, _⟩, ⟨0, _⟩ => G.id x
    | ⟨0, _⟩, ⟨1, _⟩ => f
    | ⟨1, _⟩, ⟨0, _⟩ => False.elim (by dsimp only at *; omega)
    | ⟨1, _⟩, ⟨1, _⟩ => G.id y
  edge_id a := by
    cases a with
    | mk av ha =>
      match av with
      | 0 => rfl
      | 1 => rfl
  edge_comp a b c hab hbc := by
    cases a with | mk av ha =>
    cases b with | mk bv hb =>
    cases c with | mk cv hc =>
    match av, bv, cv with
    | 0, 0, 0 => exact G.id_comp _
    | 0, 0, 1 => exact G.id_comp _
    | 0, 1, 1 => exact G.comp_id _
    | 1, 1, 1 => exact G.id_comp _
    | 0, 1, 0 => exact False.elim (by dsimp only at *; omega)
    | 1, 0, _ => exact False.elim (by dsimp only at *; omega)
    | 1, 1, 0 => exact False.elim (by dsimp only at *; omega)

private def triNerve (G : Grpd) {x y z : G.Obj} (f : G.Hom x y) (g : G.Hom y z) :
    NerveSimplex G 2 where
  verts
    | ⟨0, _⟩ => x
    | ⟨1, _⟩ => y
    | ⟨2, _⟩ => z
  edge a b hab :=
    match a, b with
    | ⟨0, _⟩, ⟨0, _⟩ => G.id x
    | ⟨0, _⟩, ⟨1, _⟩ => f
    | ⟨0, _⟩, ⟨2, _⟩ => G.comp f g
    | ⟨1, _⟩, ⟨1, _⟩ => G.id y
    | ⟨1, _⟩, ⟨2, _⟩ => g
    | ⟨2, _⟩, ⟨2, _⟩ => G.id z
    | ⟨1, _⟩, ⟨0, _⟩ => False.elim (by dsimp only at *; omega)
    | ⟨2, _⟩, ⟨0, _⟩ => False.elim (by dsimp only at *; omega)
    | ⟨2, _⟩, ⟨1, _⟩ => False.elim (by dsimp only at *; omega)
  edge_id a := by
    cases a with | mk av ha =>
    match av with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
  edge_comp a b c hab hbc := by
    cases a with | mk av ha =>
    cases b with | mk bv hb =>
    cases c with | mk cv hc =>
    match av, bv, cv with
    | 0, 0, 0 => exact G.id_comp _
    | 0, 0, 1 => exact G.id_comp _
    | 0, 0, 2 => exact G.id_comp _
    | 0, 1, 1 => exact G.comp_id _
    | 0, 1, 2 => rfl
    | 0, 2, 2 => exact G.comp_id _
    | 1, 1, 1 => exact G.id_comp _
    | 1, 1, 2 => exact G.id_comp _
    | 1, 2, 2 => exact G.comp_id _
    | 2, 2, 2 => exact G.id_comp _
    | 0, 1, 0 => exact False.elim (by dsimp only at *; omega)
    | 0, 2, 0 => exact False.elim (by dsimp only at *; omega)
    | 0, 2, 1 => exact False.elim (by dsimp only at *; omega)
    | 1, 0, _ => exact False.elim (by dsimp only at *; omega)
    | 1, 1, 0 => exact False.elim (by dsimp only at *; omega)
    | 1, 2, 0 => exact False.elim (by dsimp only at *; omega)
    | 1, 2, 1 => exact False.elim (by dsimp only at *; omega)
    | 2, 0, _ => exact False.elim (by dsimp only at *; omega)
    | 2, 1, _ => exact False.elim (by dsimp only at *; omega)
    | 2, 2, 0 => exact False.elim (by dsimp only at *; omega)
    | 2, 2, 1 => exact False.elim (by dsimp only at *; omega)

private def homCast {G : Grpd} {x x' y y' : G.Obj}
    (hx : x = x') (hy : y = y') (f : G.Hom x y) : G.Hom x' y' :=
  hx ▸ hy ▸ f

private theorem homCast_heq {G : Grpd} {x x' y y' : G.Obj}
    (hx : x = x') (hy : y = y') (f : G.Hom x y) :
    HEq (homCast hx hy f) f := by
  subst hx; subst hy; rfl

private theorem homCast_comp {G : Grpd} {x x' y y' z z' : G.Obj}
    (hx : x = x') (hy : y = y') (hz : z = z')
    (f : G.Hom x y) (g : G.Hom y z) :
    G.comp (homCast hx hy f) (homCast hy hz g) = homCast hx hz (G.comp f g) := by
  subst hx; subst hy; subst hz; rfl

private theorem homCast_id {G : Grpd} {x x' : G.Obj} (hx : x = x') :
    homCast hx hx (G.id x) = G.id x' := by
  subst hx; rfl

private theorem homCast_eq_of_heq {G : Grpd} {x1 x2 x' y1 y2 y' : G.Obj}
    (hx1 : x1 = x') (hy1 : y1 = y') (hx2 : x2 = x') (hy2 : y2 = y')
    (f1 : G.Hom x1 y1) (f2 : G.Hom x2 y2) (h : HEq f1 f2) :
    homCast hx1 hy1 f1 = homCast hx2 hy2 f2 := by
  subst hx1; subst hy1; subst hx2; subst hy2
  exact eq_of_heq h

private def nerveMapToSSetSimplex {A M : Grpd} {k n : Nat}
    (s : NerveSimplex (mapGrpd A M) k) (σ : SimplexHom n k) (t : NerveSimplex A n) :
    NerveSimplex M n where
  verts i := (s.verts (σ.toFun i)).onObj (t.verts i)
  edge i j hij :=
    M.comp ((s.verts (σ.toFun i)).onHom (t.edge i j hij))
      ((s.edge (σ.toFun i) (σ.toFun j) (σ.mono i j hij)).app (t.verts j))
  edge_id i := by
    rw [t.edge_id, (s.verts _).map_id, s.edge_id]
    exact M.comp_id _
  edge_comp i j l hij hjl := by
    let Fi : GrpdHom A M := s.verts (σ.toFun i)
    let Fj : GrpdHom A M := s.verts (σ.toFun j)
    let Fl : GrpdHom A M := s.verts (σ.toFun l)
    let αij : GrpdNatIso Fi Fj := s.edge (σ.toFun i) (σ.toFun j) (σ.mono i j hij)
    let αjl : GrpdNatIso Fj Fl := s.edge (σ.toFun j) (σ.toFun l) (σ.mono j l hjl)
    let αil : GrpdNatIso Fi Fl := s.edge (σ.toFun i) (σ.toFun l) (σ.mono i l (Nat.le_trans hij hjl))
    have hcomp : M.comp (αij.app (t.verts l)) (αjl.app (t.verts l)) = αil.app (t.verts l) :=
      congrArg (fun η => η.app (t.verts l))
        (s.edge_comp (σ.toFun i) (σ.toFun j) (σ.toFun l) (σ.mono i j hij) (σ.mono j l hjl))
    calc
      M.comp (M.comp (Fi.onHom (t.edge i j hij)) (αij.app (t.verts j)))
          (M.comp (Fj.onHom (t.edge j l hjl)) (αjl.app (t.verts l)))
        = M.comp (Fi.onHom (t.edge i j hij))
            (M.comp (M.comp (αij.app (t.verts j)) (Fj.onHom (t.edge j l hjl)))
              (αjl.app (t.verts l))) := by
          rw [M.comp_assoc (Fi.onHom _), ← M.comp_assoc (αij.app _)]
      _ = M.comp (Fi.onHom (t.edge i j hij))
            (M.comp (M.comp (Fi.onHom (t.edge j l hjl)) (αij.app (t.verts l)))
              (αjl.app (t.verts l))) := by
          rw [← αij.nat (t.edge j l hjl)]
      _ = M.comp (M.comp (Fi.onHom (t.edge i j hij)) (Fi.onHom (t.edge j l hjl)))
            (M.comp (αij.app (t.verts l)) (αjl.app (t.verts l))) := by
          rw [M.comp_assoc (Fi.onHom (t.edge j l hjl)), ← M.comp_assoc (Fi.onHom (t.edge i j hij))]
      _ = M.comp (Fi.onHom (t.edge i l (Nat.le_trans hij hjl))) (αil.app (t.verts l)) := by
          rw [← Fi.map_comp, t.edge_comp, hcomp]

private def nerveMapToSSet {A M : Grpd} :
    SSetHom (nerveGrpd (mapGrpd A M)) (mapSSet (nerveGrpd A) (nerveGrpd M)) where
  app _ s := {
    app := fun _ p => nerveMapToSSetSimplex s p.1 p.2
    nat := fun _ _ => rfl
  }
  nat _ _ := rfl

private theorem nerve_nat_vert {A M : Grpd} {k n : Nat}
    (Φ : SSetHom (prodSSet (stdSimplex k) (nerveGrpd A)) (nerveGrpd M))
    (σ : SimplexHom n k) (t : NerveSimplex A n) (r : Fin (n + 1)) :
    (Φ.app n (σ, t)).verts r =
      (Φ.app 0 (constSimplexHom 0 (σ.toFun r), constNerve A 0 (t.verts r))).verts 0 := by
  have h := congrArg (fun s => s.verts 0) (Φ.nat (constSimplexHom 0 r) (σ, t))
  have hL : (prodSSet (stdSimplex k) (nerveGrpd A)).map (constSimplexHom 0 r) (σ, t) =
      (constSimplexHom 0 (σ.toFun r), constNerve A 0 (t.verts r)) := by
    apply Prod.ext
    · rfl
    · apply nerveSimplex_eq
      · intro _; rfl
      · intro a b _
        have ha : a = 0 := Fin.ext (by omega)
        have hb : b = 0 := Fin.ext (by omega)
        subst ha; subst hb
        exact heq_of_eq (t.edge_id r)
  rw [hL] at h
  exact h.symm

private theorem nerve_nat_edge {A M : Grpd} {k n : Nat}
    (Φ : SSetHom (prodSSet (stdSimplex k) (nerveGrpd A)) (nerveGrpd M))
    (σ : SimplexHom n k) (t : NerveSimplex A n) (r s : Fin (n + 1)) (hrs : r.val ≤ s.val) :
    HEq ((Φ.app n (σ, t)).edge r s hrs)
      ((Φ.app 1 (pairSimplexHom (σ.toFun r) (σ.toFun s) (σ.mono r s hrs),
          edgeNerve A (t.edge r s hrs))).edge ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) := by
  let f := pairSimplexHom r s hrs
  have hnat := Φ.nat f (σ, t)
  have hL : (prodSSet (stdSimplex k) (nerveGrpd A)).map f (σ, t) =
      (pairSimplexHom (σ.toFun r) (σ.toFun s) (σ.mono r s hrs),
       edgeNerve A (t.edge r s hrs)) := by
    apply Prod.ext
    · apply simplexHom_eq
      intro a
      cases a with | mk av ha =>
      match av with
      | 0 => rfl
      | 1 => rfl
    · apply nerveSimplex_eq
      · intro a
        cases a with | mk av ha =>
        match av with
        | 0 => rfl
        | 1 => rfl
      · intro a b hab
        cases a with | mk av ha =>
        cases b with | mk bv hb =>
        match av, bv with
        | 0, 0 => exact heq_of_eq (t.edge_id r)
        | 0, 1 => rfl
        | 1, 0 => exact False.elim (by dsimp only at *; omega)
        | 1, 1 => exact heq_of_eq (t.edge_id s)
  rw [hL] at hnat
  have hE : ∀ {s1 s2 : NerveSimplex M 1}, s1 = s2 →
      HEq (s1.edge ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide))
          (s2.edge ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) := by
    intro s1 s2 hs; subst hs; rfl
  exact (hE hnat).symm

private def ssetToNerveMapObj {A M : Grpd} {k : Nat}
    (Φ : SSetHom (prodSSet (stdSimplex k) (nerveGrpd A)) (nerveGrpd M))
    (i : Fin (k + 1)) (a : A.Obj) : M.Obj :=
  (Φ.app 0 (constSimplexHom 0 i, constNerve A 0 a)).verts 0

private def ssetToNerveMapEdge {A M : Grpd} {k : Nat}
    (Φ : SSetHom (prodSSet (stdSimplex k) (nerveGrpd A)) (nerveGrpd M))
    {i j : Fin (k + 1)} (hij : i.val ≤ j.val) {x y : A.Obj} (f : A.Hom x y) :
    M.Hom (ssetToNerveMapObj Φ i x) (ssetToNerveMapObj Φ j y) :=
  homCast
    (nerve_nat_vert Φ (pairSimplexHom i j hij) (edgeNerve A f) ⟨0, by decide⟩)
    (nerve_nat_vert Φ (pairSimplexHom i j hij) (edgeNerve A f) ⟨1, by decide⟩)
    ((Φ.app 1 (pairSimplexHom i j hij, edgeNerve A f)).edge
      ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide))

private theorem ssetToNerveMapEdge_id {A M : Grpd} {k : Nat}
    (Φ : SSetHom (prodSSet (stdSimplex k) (nerveGrpd A)) (nerveGrpd M))
    (i : Fin (k + 1)) (x : A.Obj) :
    ssetToNerveMapEdge Φ (Nat.le_refl i.val) (A.id x) = M.id (ssetToNerveMapObj Φ i x) := by
  let p0 : SimplexHom 0 k × NerveSimplex A 0 := (constSimplexHom 0 i, constNerve A 0 x)
  let c0 : SimplexHom 1 0 := constSimplexHom 1 ⟨0, by decide⟩
  have hnat := Φ.nat c0 p0
  have hL : (prodSSet (stdSimplex k) (nerveGrpd A)).map c0 p0 =
      (pairSimplexHom i i (Nat.le_refl i.val), edgeNerve A (A.id x)) := by
    apply Prod.ext
    · apply simplexHom_eq
      intro a; cases a with | mk av ha => match av with | 0 => rfl | 1 => rfl
    · apply nerveSimplex_eq
      · intro a; cases a with | mk av ha => match av with | 0 => rfl | 1 => rfl
      · intro a b hab
        cases a with | mk av ha => cases b with | mk bv hb =>
        match av, bv with
        | 0, 0 => rfl
        | 0, 1 => rfl
        | 1, 0 => exact False.elim (by dsimp only at *; omega)
        | 1, 1 => rfl
  rw [hL] at hnat
  have hheq : HEq
      ((Φ.app 1 (pairSimplexHom i i (Nat.le_refl i.val), edgeNerve A (A.id x))).edge
        ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide))
      (M.id (ssetToNerveMapObj Φ i x)) := by
    have hE : ∀ {s1 s2 : NerveSimplex M 1}, s1 = s2 →
        HEq (s1.edge ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide))
            (s2.edge ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) := by
      intro s1 s2 hs; subst hs; rfl
    have h1 := hE hnat
    have h2 : ((nerveGrpd M).map c0 (Φ.app 0 p0)).edge
        ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) = M.id (ssetToNerveMapObj Φ i x) :=
      (Φ.app 0 p0).edge_id ⟨0, by decide⟩
    exact h1.trans (heq_of_eq h2)
  exact (homCast_eq_of_heq _ _ rfl rfl _ _ hheq).trans (homCast_id rfl)

private theorem ssetToNerveMapEdge_comp {A M : Grpd} {k : Nat}
    (Φ : SSetHom (prodSSet (stdSimplex k) (nerveGrpd A)) (nerveGrpd M))
    {i j l : Fin (k + 1)} (hij : i.val ≤ j.val) (hjl : j.val ≤ l.val)
    {x y z : A.Obj} (f : A.Hom x y) (g : A.Hom y z) :
    M.comp (ssetToNerveMapEdge Φ hij f) (ssetToNerveMapEdge Φ hjl g) =
      ssetToNerveMapEdge Φ (Nat.le_trans hij hjl) (A.comp f g) := by
  let σ := triSimplexHom i j l hij hjl
  let t := triNerve A f g
  let S := Φ.app 2 (σ, t)
  have h01 := nerve_nat_edge Φ σ t ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  have h12 := nerve_nat_edge Φ σ t ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
  have h02 := nerve_nat_edge Φ σ t ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)
  have hV0 := nerve_nat_vert Φ σ t ⟨0, by decide⟩
  have hV1 := nerve_nat_vert Φ σ t ⟨1, by decide⟩
  have hV2 := nerve_nat_vert Φ σ t ⟨2, by decide⟩
  have hc01 : ssetToNerveMapEdge Φ hij f =
      homCast hV0 hV1 (S.edge ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) :=
    homCast_eq_of_heq _ _ hV0 hV1 _ _ h01.symm
  have hc12 : ssetToNerveMapEdge Φ hjl g =
      homCast hV1 hV2 (S.edge ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)) :=
    homCast_eq_of_heq _ _ hV1 hV2 _ _ h12.symm
  have hc02 : ssetToNerveMapEdge Φ (Nat.le_trans hij hjl) (A.comp f g) =
      homCast hV0 hV2 (S.edge ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)) :=
    homCast_eq_of_heq _ _ hV0 hV2 _ _ h02.symm
  rw [hc01, hc12, hc02]
  exact (homCast_comp hV0 hV1 hV2 _ _).trans (congrArg (homCast hV0 hV2) (S.edge_comp _ _ _ _ _))

private def ssetToNerveMapSimplex {A M : Grpd} {k : Nat}
    (Φ : SSetHom (prodSSet (stdSimplex k) (nerveGrpd A)) (nerveGrpd M)) :
    NerveSimplex (mapGrpd A M) k where
  verts i := {
    onObj := fun x => ssetToNerveMapObj Φ i x
    onHom := fun f => ssetToNerveMapEdge Φ (Nat.le_refl i.val) f
    map_id := fun x => ssetToNerveMapEdge_id Φ i x
    map_comp := fun f g => (ssetToNerveMapEdge_comp Φ (Nat.le_refl i.val) (Nat.le_refl i.val) f g).symm
  }
  edge i j hij := {
    app := fun x => ssetToNerveMapEdge Φ hij (A.id x)
    nat := fun {x y} f => by
      change M.comp (ssetToNerveMapEdge Φ (Nat.le_refl i.val) f)
          (ssetToNerveMapEdge Φ hij (A.id y)) =
        M.comp (ssetToNerveMapEdge Φ hij (A.id x))
          (ssetToNerveMapEdge Φ (Nat.le_refl j.val) f)
      rw [ssetToNerveMapEdge_comp Φ, ssetToNerveMapEdge_comp Φ, A.comp_id, A.id_comp]
  }
  edge_id i := by
    apply grpdNatIso_eq
    intro x
    exact ssetToNerveMapEdge_id Φ i x
  edge_comp i j l hij hjl := by
    apply grpdNatIso_eq
    intro x
    change M.comp (ssetToNerveMapEdge Φ hij (A.id x)) (ssetToNerveMapEdge Φ hjl (A.id x)) =
      ssetToNerveMapEdge Φ (Nat.le_trans hij hjl) (A.id x)
    rw [ssetToNerveMapEdge_comp Φ, A.id_comp]

private theorem grpdNatIso_heq {A M : Grpd} {X1 X2 Y1 Y2 : GrpdHom A M}
    (e1 : X1 = Y1) (e2 : X2 = Y2)
    (α : GrpdNatIso X1 X2) (β : GrpdNatIso Y1 Y2)
    (happ : ∀ a, HEq (α.app a) (β.app a)) : HEq α β := by
  subst e1; subst e2
  exact heq_of_eq (grpdNatIso_eq (fun a => eq_of_heq (happ a)))

private def ssetToNerveMap {A M : Grpd} :
    SSetHom (mapSSet (nerveGrpd A) (nerveGrpd M)) (nerveGrpd (mapGrpd A M)) where
  app _ Φ := ssetToNerveMapSimplex Φ
  nat {m n} f Φ := by
    have hV : ∀ i : Fin (m + 1),
        (ssetToNerveMapSimplex ((mapSSet (nerveGrpd A) (nerveGrpd M)).map f Φ)).verts i =
        (ssetToNerveMapSimplex Φ).verts (f.toFun i) := by
      intro i
      apply grpdHom_eq
      · intro x; rfl
      · intro x y g
        have heq1 : pairSimplexHom (f.toFun i) (f.toFun i) (Nat.le_refl _) =
            simplexComp f (pairSimplexHom i i (Nat.le_refl _)) := by
          apply simplexHom_eq
          intro a; cases a with | mk av ha => match av with | 0 => rfl | 1 => rfl
        have h1 : HEq
            (ssetToNerveMapEdge ((mapSSet (nerveGrpd A) (nerveGrpd M)).map f Φ) (Nat.le_refl i.val) g)
            ((Φ.app 1 (simplexComp f (pairSimplexHom i i (Nat.le_refl i.val)), edgeNerve A g)).edge
              ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) := homCast_heq _ _ _
        have h2 : HEq
            (ssetToNerveMapEdge Φ (Nat.le_refl (f.toFun i).val) g)
            ((Φ.app 1 (pairSimplexHom (f.toFun i) (f.toFun i) (Nat.le_refl _), edgeNerve A g)).edge
              ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) := homCast_heq _ _ _
        exact h1.trans (by rw [← heq1]; exact h2.symm)
    apply nerveSimplex_eq hV
    intro i j hij
    apply grpdNatIso_heq (hV i) (hV j)
    intro x
    have heq1 : pairSimplexHom (f.toFun i) (f.toFun j) (f.mono i j hij) =
        simplexComp f (pairSimplexHom i j hij) := by
      apply simplexHom_eq
      intro a; cases a with | mk av ha => match av with | 0 => rfl | 1 => rfl
    have h1 : HEq
        (ssetToNerveMapEdge ((mapSSet (nerveGrpd A) (nerveGrpd M)).map f Φ) hij (A.id x))
        ((Φ.app 1 (simplexComp f (pairSimplexHom i j hij), edgeNerve A (A.id x))).edge
          ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) := homCast_heq _ _ _
    have h2 : HEq
        (ssetToNerveMapEdge Φ (f.mono i j hij) (A.id x))
        ((Φ.app 1 (pairSimplexHom (f.toFun i) (f.toFun j) (f.mono i j hij), edgeNerve A (A.id x))).edge
          ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) := homCast_heq _ _ _
    exact h1.trans (by rw [← heq1]; exact h2.symm)

private theorem part_nerve_map_iso (A M : Grpd) :
    Nonempty (SSetIso (nerveGrpd (mapGrpd A M)) (mapSSet (nerveGrpd A) (nerveGrpd M))) := by
  refine ⟨{
    toFun := nerveMapToSSet
    invFun := ssetToNerveMap
    left_inv := fun k s => by
      have hV : ∀ i : Fin (k + 1),
          (ssetToNerveMap.app k (nerveMapToSSet.app k s)).verts i = s.verts i := by
        intro i
        apply grpdHom_eq
        · intro x; rfl
        · intro x y f
          have h1 : HEq
              (ssetToNerveMapEdge (nerveMapToSSet.app k s) (Nat.le_refl i.val) f)
              (M.comp ((s.verts i).onHom f) ((s.edge i i (Nat.le_refl i.val)).app y)) :=
            homCast_heq _ _ _
          rw [s.edge_id i] at h1
          change HEq _ (M.comp ((s.verts i).onHom f) (M.id ((s.verts i).onObj y))) at h1
          rw [M.comp_id] at h1
          exact h1
      apply nerveSimplex_eq hV
      intro i j hij
      apply grpdNatIso_heq (hV i) (hV j)
      intro x
      have h1 : HEq
          (ssetToNerveMapEdge (nerveMapToSSet.app k s) hij (A.id x))
          (M.comp ((s.verts i).onHom (A.id x)) ((s.edge i j hij).app x)) :=
        homCast_heq _ _ _
      rw [(s.verts i).map_id, M.id_comp] at h1
      exact h1
    right_inv := fun k Φ => by
      apply ssetHom_eq
      intro n p
      rcases p with ⟨σ, t⟩
      apply nerveSimplex_eq
      · intro r
        exact (nerve_nat_vert Φ σ t r).symm
      · intro r s hrs
        have hcomp : M.comp (ssetToNerveMapEdge Φ (Nat.le_refl (σ.toFun r).val) (t.edge r s hrs))
            (ssetToNerveMapEdge Φ (σ.mono r s hrs) (A.id (t.verts s))) =
            ssetToNerveMapEdge Φ (σ.mono r s hrs) (t.edge r s hrs) := by
          rw [ssetToNerveMapEdge_comp (Φ := Φ), A.comp_id]
        change HEq
          (M.comp (ssetToNerveMapEdge Φ (Nat.le_refl (σ.toFun r).val) (t.edge r s hrs))
            (ssetToNerveMapEdge Φ (σ.mono r s hrs) (A.id (t.verts s))))
          ((Φ.app n (σ, t)).edge r s hrs)
        rw [hcomp]
        exact (homCast_heq _ _ _).trans (nerve_nat_edge Φ σ t r s hrs).symm
  }⟩

end OMA.P_mo_233774

theorem OMA.solution : type_of% @OMA.S_mo_233774.main :=
  ⟨OMA.P_mo_233774.part_grpd_adj,
   OMA.P_mo_233774.part_cover_refinement,
   OMA.P_mo_233774.part_mv_inertia,
   OMA.P_mo_233774.part_z2_mobius,
   OMA.P_mo_233774.part_sset_adj,
   OMA.P_mo_233774.part_cech_nerve_iso,
   OMA.P_mo_233774.part_nerve_map_iso⟩
