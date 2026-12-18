import OMAStatements.S_mo_173220

/-!
# Proof of MathOverflow 173220: When Does a Sheaf of Categories Represent a Homotopy Sheaf?

100% constructive proof (zero `Classical.choice`) of all six parts of `OMA.S_mo_173220.main`.
-/

namespace OMA.S_mo_173220

/-! ### 1. Basic Category & `castHom` Helpers -/

private theorem castHom_refl {C : SmallCat} {x : C.Obj} :
    castHom (C := C) (rfl : x = x) = C.id x := rfl

private theorem castHom_trans {C : SmallCat} {x y z : C.Obj}
    (h1 : x = y) (h2 : y = z) :
    C.comp (castHom h1) (castHom h2) = castHom (h1.trans h2) := by
  cases h1; cases h2; exact C.id_comp _

private theorem map_castHom {C D : SmallCat} (F : CatFunctor C D)
    {x y : C.Obj} (h : x = y) :
    F.map (castHom h) = castHom (congrArg F.obj h) := by
  cases h; exact F.map_id x

private theorem castHom_symm_comp {C : SmallCat} {x y : C.Obj} (h : x = y) :
    C.comp (castHom h) (castHom h.symm) = C.id x := by
  cases h; exact C.id_comp _

private theorem castHom_comp_symm {C : SmallCat} {x y : C.Obj} (h : x = y) :
    C.comp (castHom h.symm) (castHom h) = C.id y := by
  cases h; exact C.id_comp _

private theorem totalMor_eq {C : SmallCat} {x1 y1 x2 y2 : C.Obj}
    {f : C.Hom x1 y1} {g : C.Hom x2 y2} (hx : x1 = x2) (hy : y1 = y2)
    (hm : C.comp f (castHom hy) = C.comp (castHom hx) g) :
    TotalMor.mk x1 y1 f = TotalMor.mk x2 y2 g := by
  cases hx; cases hy
  simp [castHom, C.id_comp, C.comp_id] at hm
  rw [hm]

private theorem totalMor_mor_eq {C : SmallCat} {x y : C.Obj} {f g : C.Hom x y}
    (h : TotalMor.mk x y f = TotalMor.mk x y g) : f = g := by
  cases h; rfl

private abbrev catIsoRefl {C : SmallCat} (x : C.Obj) : CatIso C x x where
  hom := C.id x
  inv := C.id x
  hom_inv := C.id_comp _
  inv_hom := C.id_comp _

private abbrev catIsoSymm {C : SmallCat} {x y : C.Obj} (e : CatIso C x y) : CatIso C y x where
  hom := e.inv
  inv := e.hom
  hom_inv := e.inv_hom
  inv_hom := e.hom_inv

private abbrev catIsoTrans {C : SmallCat} {x y z : C.Obj}
    (e1 : CatIso C x y) (e2 : CatIso C y z) : CatIso C x z where
  hom := C.comp e1.hom e2.hom
  inv := C.comp e2.inv e1.inv
  hom_inv := by
    rw [C.comp_assoc, ← C.comp_assoc e2.hom, e2.hom_inv, C.id_comp, e1.hom_inv]
  inv_hom := by
    rw [C.comp_assoc, ← C.comp_assoc e1.inv, e1.inv_hom, C.id_comp, e2.inv_hom]

private abbrev catIsoEq {C : SmallCat} {x y : C.Obj} (h : x = y) : CatIso C x y where
  hom := castHom h
  inv := castHom h.symm
  hom_inv := castHom_symm_comp h
  inv_hom := castHom_comp_symm h

private theorem natIso_inv_naturality {C D : SmallCat} {F G : CatFunctor C D}
    (α : NatIso F G) {x y : C.Obj} (f : C.Hom x y) :
    D.comp (G.map f) (α.app y).inv = D.comp (α.app x).inv (F.map f) := by
  calc D.comp (G.map f) (α.app y).inv
      = D.comp (D.id _) (D.comp (G.map f) (α.app y).inv) := (D.id_comp _).symm
    _ = D.comp (D.comp (α.app x).inv (α.app x).hom) (D.comp (G.map f) (α.app y).inv) := by
        rw [(α.app x).inv_hom]
    _ = D.comp (α.app x).inv (D.comp (D.comp (α.app x).hom (G.map f)) (α.app y).inv) := by
        rw [D.comp_assoc, D.comp_assoc]
    _ = D.comp (α.app x).inv (D.comp (D.comp (F.map f) (α.app y).hom) (α.app y).inv) := by
        rw [← α.naturality f]
    _ = D.comp (α.app x).inv (D.comp (F.map f) (D.comp (α.app y).hom (α.app y).inv)) := by
        rw [D.comp_assoc]
    _ = D.comp (α.app x).inv (F.map f) := by
        rw [(α.app y).hom_inv, D.comp_id]

private theorem catFunctor_ext {C D : SmallCat} {F G : CatFunctor C D}
    (hobj : F.obj = G.obj)
    (hmap : ∀ {x y : C.Obj} (f : C.Hom x y),
      D.comp (castHom (congrFun hobj x).symm)
        (D.comp (F.map f) (castHom (congrFun hobj y))) = G.map f) :
    F = G := by
  cases F with | mk Fo Fm Fmi Fmc =>
  cases G with | mk Go Gm Gmi Gmc =>
  dsimp at hobj hmap
  subst hobj
  congr
  funext x y f
  have hf := hmap f
  rw [castHom_refl, castHom_refl, D.id_comp, D.comp_id] at hf
  exact hf

/-! ### 2. Part 1: Joyal Equivalences on Nerves ↔ Equivalences of 1-Categories -/

private abbrev natIsoToJHomotopy {C D : SmallCat} {F G : CatFunctor C D}
    (α : NatIso F G) : JHomotopy (nerveMap F) (nerveMap G) where
  homotopy :=
    { app := fun n p =>
        let s := p.1
        let t := p.2
        { vert := fun i =>
            match t.vert i with
            | false => F.obj (s.vert i)
            | true => G.obj (s.vert i)
          edge := fun i j hij =>
            match hti : t.vert i, htj : t.vert j with
            | false, false => F.map (s.edge i j hij)
            | true, true => G.map (s.edge i j hij)
            | false, true => D.comp (F.map (s.edge i j hij)) (α.app (s.vert j)).hom
            | true, false => D.comp (α.app (s.vert i)).inv (F.map (s.edge i j hij))
          edge_id := fun i => by
            cases hti : t.vert i <;> simp [s.edge_id, F.map_id, G.map_id]
          edge_comp := fun i j k hij hjk => by
            cases hti : t.vert i <;> cases htj : t.vert j <;> cases htk : t.vert k <;> simp
            · rw [← F.map_comp, s.edge_comp]
            · rw [← D.comp_assoc, ← F.map_comp, s.edge_comp]
            · rw [D.comp_assoc, ← D.comp_assoc (α.app (s.vert j)).hom,
                (α.app (s.vert j)).hom_inv, D.id_comp, ← F.map_comp, s.edge_comp]
            · rw [D.comp_assoc, ← α.naturality, ← D.comp_assoc, ← F.map_comp, s.edge_comp]
            · rw [D.comp_assoc, ← F.map_comp, s.edge_comp]
            · rw [D.comp_assoc, ← D.comp_assoc (F.map _), ← F.map_comp, s.edge_comp,
                α.naturality, ← D.comp_assoc, (α.app (s.vert i)).inv_hom, D.id_comp]
            · rw [← D.comp_assoc, natIso_inv_naturality α, D.comp_assoc,
                ← F.map_comp, s.edge_comp]
            · rw [← G.map_comp, s.edge_comp] }
      naturality := fun _ _ => rfl }
  at_false := fun _ _ => rfl
  at_true := fun _ _ => rfl

private theorem equiv_implies_joyal {C D : SmallCat} (F : CatFunctor C D) :
    IsEquivFunctor F → IsJoyalEquiv (nerveMap F) := by
  rintro ⟨e⟩
  exact ⟨{
    inv := nerveMap e.inv
    unit := natIsoToJHomotopy e.unit
    counit := natIsoToJHomotopy e.counit }⟩

private theorem nerveSimplex_ext {C : SmallCat} {n : Nat}
    {s1 s2 : NerveSimplex C n}
    (hv : ∀ i : Fin (n + 1), s1.vert i = s2.vert i)
    (he : ∀ (i j : Fin (n + 1)) (hij : i.val ≤ j.val),
      C.comp (s1.edge i j hij) (castHom (hv j)) =
      C.comp (castHom (hv i)) (s2.edge i j hij)) :
    s1 = s2 := by
  cases s1 with | mk v1 e1 ei1 ec1 =>
  cases s2 with | mk v2 e2 ei2 ec2 =>
  dsimp at hv he
  have hvf : v1 = v2 := funext hv
  subst hvf
  congr
  funext i j hij
  have hij' := he i j hij
  rw [castHom_refl, castHom_refl, C.comp_id, C.id_comp] at hij'
  exact hij'

private abbrev f0_1 : Fin 1 := ⟨0, Nat.zero_lt_succ 0⟩
private abbrev f0_2 : Fin 2 := ⟨0, Nat.zero_lt_succ 1⟩
private abbrev f1_2 : Fin 2 := ⟨1, Nat.lt_succ_self 1⟩
private abbrev f0_3 : Fin 3 := ⟨0, Nat.zero_lt_succ 2⟩
private abbrev f1_3 : Fin 3 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
private abbrev f2_3 : Fin 3 := ⟨2, Nat.lt_succ_self 2⟩

private abbrev nerve0 {C : SmallCat} (x : C.Obj) : NerveSimplex C 0 where
  vert _ := x
  edge _ _ _ := C.id x
  edge_id _ := rfl
  edge_comp _ _ _ _ _ := C.id_comp _

private abbrev nerve1 {C : SmallCat} {x y : C.Obj} (f : C.Hom x y) : NerveSimplex C 1 where
  vert
    | ⟨0, _⟩ => x
    | ⟨1, _⟩ => y
  edge
    | ⟨0, _⟩, ⟨0, _⟩, _ => C.id x
    | ⟨0, _⟩, ⟨1, _⟩, _ => f
    | ⟨1, _⟩, ⟨1, _⟩, _ => C.id y
    | ⟨1, _⟩, ⟨0, _⟩, h => False.elim (Nat.not_succ_le_zero 0 h)
  edge_id
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  edge_comp i j k h1 h2 := by
    rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩; rcases k with ⟨kv, hkv⟩
    dsimp at h1 h2
    match iv, jv, kv with
    | 0, 0, 0 => exact C.id_comp _
    | 0, 0, 1 => exact C.id_comp _
    | 0, 1, 1 => exact C.comp_id _
    | 1, 1, 1 => exact C.id_comp _
    | 0, 1, 0 | 1, 0, 0 | 1, 0, 1 | 1, 1, 0 => exact False.elim (by omega)
    | _ + 2, _, _ | _, _ + 2, _ | _, _, _ + 2 => exact False.elim (by omega)

private abbrev nerve2 {C : SmallCat} {x y z : C.Obj}
    (f : C.Hom x y) (g : C.Hom y z) : NerveSimplex C 2 where
  vert
    | ⟨0, _⟩ => x
    | ⟨1, _⟩ => y
    | ⟨2, _⟩ => z
  edge
    | ⟨0, _⟩, ⟨0, _⟩, _ => C.id x
    | ⟨0, _⟩, ⟨1, _⟩, _ => f
    | ⟨0, _⟩, ⟨2, _⟩, _ => C.comp f g
    | ⟨1, _⟩, ⟨1, _⟩, _ => C.id y
    | ⟨1, _⟩, ⟨2, _⟩, _ => g
    | ⟨2, _⟩, ⟨2, _⟩, _ => C.id z
    | ⟨1, _⟩, ⟨0, _⟩, h => False.elim (Nat.not_succ_le_zero 0 h)
    | ⟨2, _⟩, ⟨0, _⟩, h => False.elim (Nat.not_succ_le_zero 1 h)
    | ⟨2, _⟩, ⟨1, _⟩, h => False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ h))
  edge_id
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
  edge_comp i j k h1 h2 := by
    rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩; rcases k with ⟨kv, hkv⟩
    dsimp at h1 h2
    match iv, jv, kv with
    | 0, 0, 0 => exact C.id_comp _
    | 0, 0, 1 => exact C.id_comp _
    | 0, 0, 2 => exact C.id_comp _
    | 0, 1, 1 => exact C.comp_id _
    | 0, 1, 2 => rfl
    | 0, 2, 2 => exact C.comp_id _
    | 1, 1, 1 => exact C.id_comp _
    | 1, 1, 2 => exact C.id_comp _
    | 1, 2, 2 => exact C.comp_id _
    | 2, 2, 2 => exact C.id_comp _
    | 0, 1, 0 | 0, 2, 0 | 0, 2, 1 | 1, 0, 0 | 1, 0, 1 | 1, 0, 2 | 1, 2, 0 | 1, 2, 1
    | 2, 0, 0 | 2, 0, 1 | 2, 0, 2 | 2, 1, 0 | 2, 1, 1 | 2, 1, 2 | 2, 2, 0 | 2, 2, 1 =>
      exact False.elim (by omega)
    | _ + 3, _, _ | _, _ + 3, _ | _, _, _ + 3 => exact False.elim (by omega)

private abbrev simpPt0 (n : Nat) (k : Fin (n + 1)) : SimplexHom 0 n where
  toFun _ := k
  mono _ := Nat.le_refl _

private abbrev simpDeg0 : SimplexHom 1 0 where
  toFun _ := f0_1
  mono _ := Nat.le_refl _

private abbrev simpEdge2 (a b : Fin 3) (hab : a.val ≤ b.val) : SimplexHom 1 2 where
  toFun
    | ⟨0, _⟩ => a
    | ⟨1, _⟩ => b
  mono {i j} hij := by
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => exact Nat.le_refl _
    | ⟨0, _⟩, ⟨1, _⟩ => exact hab
    | ⟨1, _⟩, ⟨1, _⟩ => exact Nat.le_refl _
    | ⟨1, _⟩, ⟨0, _⟩ => exact False.elim (Nat.not_succ_le_zero 0 hij)

private theorem nerve1_pt0 {C : SmallCat} {x y : C.Obj} (f : C.Hom x y) :
    (nerve C).map (simpPt0 1 f0_2) (nerve1 f) = nerve0 x :=
  nerveSimplex_ext
    (fun _ => rfl)
    (fun _ _ _ => by dsimp [nerve]; rw [castHom_refl, C.comp_id])

private theorem nerve1_pt1 {C : SmallCat} {x y : C.Obj} (f : C.Hom x y) :
    (nerve C).map (simpPt0 1 f1_2) (nerve1 f) = nerve0 y :=
  nerveSimplex_ext
    (fun _ => rfl)
    (fun _ _ _ => by dsimp [nerve]; rw [castHom_refl, C.comp_id])

private theorem nerve1_deg {C : SmallCat} (x : C.Obj) :
    (nerve C).map simpDeg0 (nerve0 x) = nerve1 (C.id x) :=
  nerveSimplex_ext
    (fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
    (fun
      | ⟨0, _⟩, ⟨0, _⟩, _ => by dsimp [nerve]; rw [castHom_refl, C.comp_id]
      | ⟨0, _⟩, ⟨1, _⟩, _ => by dsimp [nerve]; rw [castHom_refl, C.comp_id]
      | ⟨1, _⟩, ⟨1, _⟩, _ => by dsimp [nerve]; rw [castHom_refl, C.comp_id]
      | ⟨1, _⟩, ⟨0, _⟩, h => False.elim (Nat.not_succ_le_zero 0 h))

private theorem nerve2_edge01 {C : SmallCat} {x y z : C.Obj}
    (f : C.Hom x y) (g : C.Hom y z) :
    (nerve C).map (simpEdge2 f0_3 f1_3 (Nat.zero_le 1)) (nerve2 f g) = nerve1 f :=
  nerveSimplex_ext
    (fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
    (fun
      | ⟨0, _⟩, ⟨0, _⟩, _ => by dsimp [nerve]; rw [castHom_refl, C.comp_id]
      | ⟨0, _⟩, ⟨1, _⟩, _ => by dsimp [nerve]; rw [castHom_refl, castHom_refl, C.comp_id, C.id_comp]
      | ⟨1, _⟩, ⟨1, _⟩, _ => by dsimp [nerve]; rw [castHom_refl, C.comp_id]
      | ⟨1, _⟩, ⟨0, _⟩, h => False.elim (Nat.not_succ_le_zero 0 h))

private theorem nerve2_edge12 {C : SmallCat} {x y z : C.Obj}
    (f : C.Hom x y) (g : C.Hom y z) :
    (nerve C).map (simpEdge2 f1_3 f2_3 (Nat.le_succ 1)) (nerve2 f g) = nerve1 g :=
  nerveSimplex_ext
    (fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
    (fun
      | ⟨0, _⟩, ⟨0, _⟩, _ => by dsimp [nerve]; rw [castHom_refl, C.comp_id]
      | ⟨0, _⟩, ⟨1, _⟩, _ => by dsimp [nerve]; rw [castHom_refl, castHom_refl, C.comp_id, C.id_comp]
      | ⟨1, _⟩, ⟨1, _⟩, _ => by dsimp [nerve]; rw [castHom_refl, C.comp_id]
      | ⟨1, _⟩, ⟨0, _⟩, h => False.elim (Nat.not_succ_le_zero 0 h))

private theorem nerve2_edge02 {C : SmallCat} {x y z : C.Obj}
    (f : C.Hom x y) (g : C.Hom y z) :
    (nerve C).map (simpEdge2 f0_3 f2_3 (Nat.zero_le 2)) (nerve2 f g) = nerve1 (C.comp f g) :=
  nerveSimplex_ext
    (fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
    (fun
      | ⟨0, _⟩, ⟨0, _⟩, _ => by dsimp [nerve]; rw [castHom_refl, C.comp_id]
      | ⟨0, _⟩, ⟨1, _⟩, _ => by dsimp [nerve]; rw [castHom_refl, castHom_refl, C.comp_id, C.id_comp]
      | ⟨1, _⟩, ⟨1, _⟩, _ => by dsimp [nerve]; rw [castHom_refl, C.comp_id]
      | ⟨1, _⟩, ⟨0, _⟩, h => False.elim (Nat.not_succ_le_zero 0 h))

private theorem edge_transport {C : SmallCat} {n1 n2 : Nat}
    {s1 : NerveSimplex C n1} {s2 : NerveSimplex C n2}
    (u : SimplexHom n1 n2) (h : s1 = (nerve C).map u s2)
    (i j : Fin (n1 + 1)) (hij : i.val ≤ j.val)
    {a b : C.Obj}
    (ha1 : s1.vert i = a) (hb1 : s1.vert j = b)
    (ha2 : s2.vert (u.toFun i) = a) (hb2 : s2.vert (u.toFun j) = b) :
    C.comp (castHom ha1.symm) (C.comp (s1.edge i j hij) (castHom hb1)) =
    C.comp (castHom ha2.symm)
      (C.comp (s2.edge (u.toFun i) (u.toFun j) (u.mono hij)) (castHom hb2)) := by
  dsimp [nerve] at h
  cases h
  rfl

private abbrev ssetToObj {C D : SmallCat} (g : SSetHom (nerve C) (nerve D))
    (x : C.Obj) : D.Obj :=
  (g.app 0 (nerve0 x)).vert f0_1

private theorem ssetToMap_vert0 {C D : SmallCat} (g : SSetHom (nerve C) (nerve D))
    {x y : C.Obj} (f : C.Hom x y) :
    (g.app 1 (nerve1 f)).vert f0_2 = ssetToObj g x := by
  have h := g.naturality (simpPt0 1 f0_2) (nerve1 f)
  rw [nerve1_pt0] at h
  exact (congrArg (fun s => s.vert f0_1) h).symm

private theorem ssetToMap_vert1 {C D : SmallCat} (g : SSetHom (nerve C) (nerve D))
    {x y : C.Obj} (f : C.Hom x y) :
    (g.app 1 (nerve1 f)).vert f1_2 = ssetToObj g y := by
  have h := g.naturality (simpPt0 1 f1_2) (nerve1 f)
  rw [nerve1_pt1] at h
  exact (congrArg (fun s => s.vert f0_1) h).symm

private abbrev ssetToMap {C D : SmallCat} (g : SSetHom (nerve C) (nerve D))
    {x y : C.Obj} (f : C.Hom x y) : D.Hom (ssetToObj g x) (ssetToObj g y) :=
  D.comp (castHom (ssetToMap_vert0 g f).symm)
    (D.comp ((g.app 1 (nerve1 f)).edge f0_2 f1_2 (Nat.zero_le 1))
      (castHom (ssetToMap_vert1 g f)))

private abbrev ssetToFunctor {C D : SmallCat}
    (g : SSetHom (nerve C) (nerve D)) : CatFunctor C D where
  obj := ssetToObj g
  map := ssetToMap g
  map_id x := by
    have hdeg := g.naturality simpDeg0 (nerve0 x)
    rw [nerve1_deg] at hdeg
    have ht := edge_transport simpDeg0 hdeg f0_2 f1_2 (Nat.zero_le 1)
      (ssetToMap_vert0 g (C.id x)) (ssetToMap_vert1 g (C.id x)) rfl rfl
    change D.comp (castHom (ssetToMap_vert0 g (C.id x)).symm)
        (D.comp ((g.app 1 (nerve1 (C.id x))).edge f0_2 f1_2 (Nat.zero_le 1))
          (castHom (ssetToMap_vert1 g (C.id x)))) = D.id (ssetToObj g x)
    rw [ht, castHom_refl, D.id_comp, D.comp_id]
    exact (g.app 0 (nerve0 x)).edge_id f0_1
  map_comp {x y z} f h := by
    let t : NerveSimplex D 2 := g.app 2 (nerve2 f h)
    have h01 := g.naturality (simpEdge2 f0_3 f1_3 (Nat.zero_le 1)) (nerve2 f h)
    rw [nerve2_edge01] at h01
    have h12 := g.naturality (simpEdge2 f1_3 f2_3 (Nat.le_succ 1)) (nerve2 f h)
    rw [nerve2_edge12] at h12
    have h02 := g.naturality (simpEdge2 f0_3 f2_3 (Nat.zero_le 2)) (nerve2 f h)
    rw [nerve2_edge02] at h02
    have hv0 : t.vert f0_3 = ssetToObj g x :=
      (congrArg (fun s => s.vert f0_2) h01).symm.trans (ssetToMap_vert0 g f)
    have hv1 : t.vert f1_3 = ssetToObj g y :=
      (congrArg (fun s => s.vert f1_2) h01).symm.trans (ssetToMap_vert1 g f)
    have hv2 : t.vert f2_3 = ssetToObj g z :=
      (congrArg (fun s => s.vert f1_2) h12).symm.trans (ssetToMap_vert1 g h)
    have rel01 := edge_transport (simpEdge2 f0_3 f1_3 (Nat.zero_le 1)) h01
      f0_2 f1_2 (Nat.zero_le 1) (ssetToMap_vert0 g f) (ssetToMap_vert1 g f) hv0 hv1
    have rel12 := edge_transport (simpEdge2 f1_3 f2_3 (Nat.le_succ 1)) h12
      f0_2 f1_2 (Nat.zero_le 1) (ssetToMap_vert0 g h) (ssetToMap_vert1 g h) hv1 hv2
    have rel02 := edge_transport (simpEdge2 f0_3 f2_3 (Nat.zero_le 2)) h02
      f0_2 f1_2 (Nat.zero_le 1) (ssetToMap_vert0 g (C.comp f h))
      (ssetToMap_vert1 g (C.comp f h)) hv0 hv2
    change ssetToMap g (C.comp f h) = D.comp (ssetToMap g f) (ssetToMap g h)
    have rel01' : ssetToMap g f = D.comp (castHom hv0.symm)
        (D.comp (t.edge f0_3 f1_3 (Nat.zero_le 1)) (castHom hv1)) := rel01
    have rel12' : ssetToMap g h = D.comp (castHom hv1.symm)
        (D.comp (t.edge f1_3 f2_3 (Nat.le_succ 1)) (castHom hv2)) := rel12
    have rel02' : ssetToMap g (C.comp f h) = D.comp (castHom hv0.symm)
        (D.comp (t.edge f0_3 f2_3 (Nat.zero_le 2)) (castHom hv2)) := rel02
    rw [rel02', rel01', rel12']
    rw [D.comp_assoc, D.comp_assoc, ← D.comp_assoc (castHom hv1), castHom_symm_comp, D.id_comp,
      ← D.comp_assoc (t.edge f0_3 f1_3 (Nat.zero_le 1)), t.edge_comp]

private abbrev jEdge (b0 b1 : Bool) : walkingIsoSSet.obj 1 where
  vert
    | ⟨0, _⟩ => b0
    | ⟨1, _⟩ => b1
  edge _ _ _ := ()
  edge_id _ := rfl
  edge_comp _ _ _ _ _ := rfl

private abbrev jTri (b0 b1 b2 : Bool) : walkingIsoSSet.obj 2 where
  vert
    | ⟨0, _⟩ => b0
    | ⟨1, _⟩ => b1
    | ⟨2, _⟩ => b2
  edge _ _ _ := ()
  edge_id _ := rfl
  edge_comp _ _ _ _ _ := rfl

private theorem jEdge_pt0 (b0 b1 : Bool) :
    walkingIsoSSet.map (simpPt0 1 f0_2) (jEdge b0 b1) = walkingIsoEndpoint b0 0 :=
  nerveSimplex_ext (fun _ => rfl) (fun _ _ _ => rfl)

private theorem jEdge_pt1 (b0 b1 : Bool) :
    walkingIsoSSet.map (simpPt0 1 f1_2) (jEdge b0 b1) = walkingIsoEndpoint b1 0 :=
  nerveSimplex_ext (fun _ => rfl) (fun _ _ _ => rfl)

private theorem jTri_edge01 (b0 b1 b2 : Bool) :
    walkingIsoSSet.map (simpEdge2 f0_3 f1_3 (Nat.zero_le 1)) (jTri b0 b1 b2) = jEdge b0 b1 :=
  nerveSimplex_ext (fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl) (fun _ _ _ => rfl)

private theorem jTri_edge12 (b0 b1 b2 : Bool) :
    walkingIsoSSet.map (simpEdge2 f1_3 f2_3 (Nat.le_succ 1)) (jTri b0 b1 b2) = jEdge b1 b2 :=
  nerveSimplex_ext (fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl) (fun _ _ _ => rfl)

private theorem jTri_edge02 (b0 b1 b2 : Bool) :
    walkingIsoSSet.map (simpEdge2 f0_3 f2_3 (Nat.zero_le 2)) (jTri b0 b1 b2) = jEdge b0 b2 :=
  nerveSimplex_ext (fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl) (fun _ _ _ => rfl)

private theorem jEdge_diag (b : Bool) :
    jEdge b b = walkingIsoEndpoint b 1 :=
  nerveSimplex_ext (fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl) (fun _ _ _ => rfl)

private abbrev jHomotopyToNatIso {C D : SmallCat}
    {f g : SSetHom (nerve C) (nerve D)} (H : JHomotopy f g) :
    NatIso (ssetToFunctor f) (ssetToFunctor g) := by
  let evalObj : Bool → C.Obj → D.Obj := fun b x =>
    match b with
    | false => ssetToObj f x
    | true => ssetToObj g x
  have hAt : ∀ (b : Bool) (x : C.Obj),
      (H.homotopy.app 0 (nerve0 x, walkingIsoEndpoint b 0)).vert f0_1 = evalObj b x := by
    intro b x
    cases b
    · exact congrArg (fun s => s.vert f0_1) (H.at_false 0 (nerve0 x))
    · exact congrArg (fun s => s.vert f0_1) (H.at_true 0 (nerve0 x))
  have hVert0 : ∀ {x y : C.Obj} (m : C.Hom x y) (b0 b1 : Bool),
      (H.homotopy.app 1 (nerve1 m, jEdge b0 b1)).vert f0_2 = evalObj b0 x := by
    intro x y m b0 b1
    have hn := H.homotopy.naturality (simpPt0 1 f0_2) (nerve1 m, jEdge b0 b1)
    have hprod : (sSetProd (nerve C) walkingIsoSSet).map (simpPt0 1 f0_2) (nerve1 m, jEdge b0 b1) =
        (nerve0 x, walkingIsoEndpoint b0 0) :=
      Prod.ext (nerve1_pt0 m) (jEdge_pt0 b0 b1)
    rw [hprod] at hn
    exact (congrArg (fun s => s.vert f0_1) hn).symm.trans (hAt b0 x)
  have hVert1 : ∀ {x y : C.Obj} (m : C.Hom x y) (b0 b1 : Bool),
      (H.homotopy.app 1 (nerve1 m, jEdge b0 b1)).vert f1_2 = evalObj b1 y := by
    intro x y m b0 b1
    have hn := H.homotopy.naturality (simpPt0 1 f1_2) (nerve1 m, jEdge b0 b1)
    have hprod : (sSetProd (nerve C) walkingIsoSSet).map (simpPt0 1 f1_2) (nerve1 m, jEdge b0 b1) =
        (nerve0 y, walkingIsoEndpoint b1 0) :=
      Prod.ext (nerve1_pt1 m) (jEdge_pt1 b0 b1)
    rw [hprod] at hn
    exact (congrArg (fun s => s.vert f0_1) hn).symm.trans (hAt b1 y)
  let edgeMor : ∀ {x y : C.Obj} (m : C.Hom x y) (b0 b1 : Bool),
      D.Hom (evalObj b0 x) (evalObj b1 y) := fun m b0 b1 =>
    D.comp (castHom (hVert0 m b0 b1).symm)
      (D.comp ((H.homotopy.app 1 (nerve1 m, jEdge b0 b1)).edge f0_2 f1_2 (Nat.zero_le 1))
        (castHom (hVert1 m b0 b1)))
  have hDiagFalse : ∀ {x y : C.Obj} (m : C.Hom x y),
      edgeMor m false false = ssetToMap f m := by
    intro x y m
    have hEq : H.homotopy.app 1 (nerve1 m, jEdge false false) =
        (nerve D).map (simplexId 1) (f.app 1 (nerve1 m)) := by
      rw [jEdge_diag]; exact H.at_false 1 (nerve1 m)
    exact edge_transport (simplexId 1) hEq f0_2 f1_2 (Nat.zero_le 1)
      (hVert0 m false false) (hVert1 m false false) (ssetToMap_vert0 f m) (ssetToMap_vert1 f m)
  have hDiagTrue : ∀ {x y : C.Obj} (m : C.Hom x y),
      edgeMor m true true = ssetToMap g m := by
    intro x y m
    have hEq : H.homotopy.app 1 (nerve1 m, jEdge true true) =
        (nerve D).map (simplexId 1) (g.app 1 (nerve1 m)) := by
      rw [jEdge_diag]; exact H.at_true 1 (nerve1 m)
    exact edge_transport (simplexId 1) hEq f0_2 f1_2 (Nat.zero_le 1)
      (hVert0 m true true) (hVert1 m true true) (ssetToMap_vert0 g m) (ssetToMap_vert1 g m)
  have hTriComp : ∀ {x y z : C.Obj} (m1 : C.Hom x y) (m2 : C.Hom y z) (b0 b1 b2 : Bool),
      D.comp (edgeMor m1 b0 b1) (edgeMor m2 b1 b2) = edgeMor (C.comp m1 m2) b0 b2 := by
    intro x y z m1 m2 b0 b1 b2
    let t : NerveSimplex D 2 := H.homotopy.app 2 (nerve2 m1 m2, jTri b0 b1 b2)
    have h01 := H.homotopy.naturality (simpEdge2 f0_3 f1_3 (Nat.zero_le 1))
      (nerve2 m1 m2, jTri b0 b1 b2)
    have hp01 : (sSetProd (nerve C) walkingIsoSSet).map (simpEdge2 f0_3 f1_3 (Nat.zero_le 1))
        (nerve2 m1 m2, jTri b0 b1 b2) = (nerve1 m1, jEdge b0 b1) :=
      Prod.ext (nerve2_edge01 m1 m2) (jTri_edge01 b0 b1 b2)
    rw [hp01] at h01
    have h12 := H.homotopy.naturality (simpEdge2 f1_3 f2_3 (Nat.le_succ 1))
      (nerve2 m1 m2, jTri b0 b1 b2)
    have hp12 : (sSetProd (nerve C) walkingIsoSSet).map (simpEdge2 f1_3 f2_3 (Nat.le_succ 1))
        (nerve2 m1 m2, jTri b0 b1 b2) = (nerve1 m2, jEdge b1 b2) :=
      Prod.ext (nerve2_edge12 m1 m2) (jTri_edge12 b0 b1 b2)
    rw [hp12] at h12
    have h02 := H.homotopy.naturality (simpEdge2 f0_3 f2_3 (Nat.zero_le 2))
      (nerve2 m1 m2, jTri b0 b1 b2)
    have hp02 : (sSetProd (nerve C) walkingIsoSSet).map (simpEdge2 f0_3 f2_3 (Nat.zero_le 2))
        (nerve2 m1 m2, jTri b0 b1 b2) = (nerve1 (C.comp m1 m2), jEdge b0 b2) :=
      Prod.ext (nerve2_edge02 m1 m2) (jTri_edge02 b0 b1 b2)
    rw [hp02] at h02
    have hv0 : t.vert f0_3 = evalObj b0 x :=
      (congrArg (fun s => s.vert f0_2) h01).symm.trans (hVert0 m1 b0 b1)
    have hv1 : t.vert f1_3 = evalObj b1 y :=
      (congrArg (fun s => s.vert f1_2) h01).symm.trans (hVert1 m1 b0 b1)
    have hv2 : t.vert f2_3 = evalObj b2 z :=
      (congrArg (fun s => s.vert f1_2) h12).symm.trans (hVert1 m2 b1 b2)
    have r01 := edge_transport (simpEdge2 f0_3 f1_3 (Nat.zero_le 1)) h01
      f0_2 f1_2 (Nat.zero_le 1) (hVert0 m1 b0 b1) (hVert1 m1 b0 b1) hv0 hv1
    have r12 := edge_transport (simpEdge2 f1_3 f2_3 (Nat.le_succ 1)) h12
      f0_2 f1_2 (Nat.zero_le 1) (hVert0 m2 b1 b2) (hVert1 m2 b1 b2) hv1 hv2
    have r02 := edge_transport (simpEdge2 f0_3 f2_3 (Nat.zero_le 2)) h02
      f0_2 f1_2 (Nat.zero_le 1) (hVert0 (C.comp m1 m2) b0 b2) (hVert1 (C.comp m1 m2) b0 b2) hv0 hv2
    have r01' : edgeMor m1 b0 b1 = D.comp (castHom hv0.symm)
        (D.comp (t.edge f0_3 f1_3 (Nat.zero_le 1)) (castHom hv1)) := r01
    have r12' : edgeMor m2 b1 b2 = D.comp (castHom hv1.symm)
        (D.comp (t.edge f1_3 f2_3 (Nat.le_succ 1)) (castHom hv2)) := r12
    have r02' : edgeMor (C.comp m1 m2) b0 b2 = D.comp (castHom hv0.symm)
        (D.comp (t.edge f0_3 f2_3 (Nat.zero_le 2)) (castHom hv2)) := r02
    rw [r01', r12', r02']
    rw [D.comp_assoc, D.comp_assoc, ← D.comp_assoc (castHom hv1), castHom_symm_comp, D.id_comp,
      ← D.comp_assoc (t.edge f0_3 f1_3 (Nat.zero_le 1)), t.edge_comp]
  exact
    { app := fun x =>
        { hom := edgeMor (C.id x) false true
          inv := edgeMor (C.id x) true false
          hom_inv := by
            have hc := hTriComp (C.id x) (C.id x) false true false
            rw [C.id_comp, hDiagFalse] at hc
            exact hc.trans ((ssetToFunctor f).map_id x)
          inv_hom := by
            have hc := hTriComp (C.id x) (C.id x) true false true
            rw [C.id_comp, hDiagTrue] at hc
            exact hc.trans ((ssetToFunctor g).map_id x) }
      naturality := fun {x y} m => by
        have h1 := hTriComp m (C.id y) false false true
        have h2 := hTriComp (C.id x) m false true true
        rw [hDiagFalse m, C.comp_id] at h1
        rw [hDiagTrue m, C.id_comp] at h2
        exact h1.trans h2.symm }

private theorem ssetToFunctor_nerveMap_comp {C D E : SmallCat}
    (F : CatFunctor C D) (g : SSetHom (nerve D) (nerve E)) :
    ssetToFunctor (sSetComp (nerveMap F) g) = compFunctor F (ssetToFunctor g) := by
  have h0 : ∀ x : C.Obj, (nerveMap F).app 0 (nerve0 x) = nerve0 (F.obj x) := fun x =>
    nerveSimplex_ext
      (fun _ => rfl)
      (fun _ _ _ => by dsimp [nerveMap]; rw [castHom_refl, D.comp_id, D.id_comp]; exact F.map_id x)
  have h1 : ∀ {x y : C.Obj} (m : C.Hom x y), (nerveMap F).app 1 (nerve1 m) = nerve1 (F.map m) :=
    fun {x y} m =>
      nerveSimplex_ext
        (fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
        (fun
          | ⟨0, _⟩, ⟨0, _⟩, _ => by
              dsimp [nerveMap]; rw [castHom_refl, D.comp_id, D.id_comp]; exact F.map_id x
          | ⟨0, _⟩, ⟨1, _⟩, _ => by
              dsimp [nerveMap]; rw [castHom_refl, castHom_refl, D.comp_id, D.id_comp]
          | ⟨1, _⟩, ⟨1, _⟩, _ => by
              dsimp [nerveMap]; rw [castHom_refl, D.comp_id, D.id_comp]; exact F.map_id y
          | ⟨1, _⟩, ⟨0, _⟩, h => False.elim (Nat.not_succ_le_zero 0 h))
  have hobj : (ssetToFunctor (sSetComp (nerveMap F) g)).obj = (compFunctor F (ssetToFunctor g)).obj := by
    funext x
    change (g.app 0 ((nerveMap F).app 0 (nerve0 x))).vert f0_1 = (g.app 0 (nerve0 (F.obj x))).vert f0_1
    rw [h0 x]
  apply catFunctor_ext hobj
  intro x y f
  have hEq : (sSetComp (nerveMap F) g).app 1 (nerve1 f) =
      (nerve E).map (simplexId 1) (g.app 1 (nerve1 (F.map f))) := by
    dsimp [sSetComp]; rw [h1 f]; rfl
  have hx : ssetToObj (sSetComp (nerveMap F) g) x = ssetToObj g (F.obj x) := congrFun hobj x
  have hy : ssetToObj (sSetComp (nerveMap F) g) y = ssetToObj g (F.obj y) := congrFun hobj y
  have ht := edge_transport (simplexId 1) hEq f0_2 f1_2 (Nat.zero_le 1)
    ((ssetToMap_vert0 (sSetComp (nerveMap F) g) f).trans hx)
    ((ssetToMap_vert1 (sSetComp (nerveMap F) g) f).trans hy)
    (ssetToMap_vert0 g (F.map f))
    (ssetToMap_vert1 g (F.map f))
  calc E.comp (castHom hx.symm)
        (E.comp (ssetToMap (sSetComp (nerveMap F) g) f) (castHom hy))
      = E.comp (E.comp (castHom hx.symm)
          (castHom (ssetToMap_vert0 (sSetComp (nerveMap F) g) f).symm))
          (E.comp (((sSetComp (nerveMap F) g).app 1 (nerve1 f)).edge f0_2 f1_2 (Nat.zero_le 1))
            (E.comp (castHom (ssetToMap_vert1 (sSetComp (nerveMap F) g) f)) (castHom hy))) := by
        rw [E.comp_assoc, E.comp_assoc, E.comp_assoc]
    _ = E.comp (castHom ((ssetToMap_vert0 (sSetComp (nerveMap F) g) f).trans hx).symm)
          (E.comp (((sSetComp (nerveMap F) g).app 1 (nerve1 f)).edge f0_2 f1_2 (Nat.zero_le 1))
            (castHom ((ssetToMap_vert1 (sSetComp (nerveMap F) g) f).trans hy))) := by
        rw [castHom_trans, castHom_trans]
    _ = ssetToMap g (F.map f) := ht

private theorem ssetToFunctor_comp_nerveMap {C D E : SmallCat}
    (g : SSetHom (nerve C) (nerve D)) (F : CatFunctor D E) :
    ssetToFunctor (sSetComp g (nerveMap F)) = compFunctor (ssetToFunctor g) F := by
  refine catFunctor_ext (F := ssetToFunctor (sSetComp g (nerveMap F)))
    (G := compFunctor (ssetToFunctor g) F) rfl ?_
  intro x y f
  dsimp [ssetToFunctor, ssetToMap, sSetComp, nerveMap, compFunctor]
  rw [castHom_refl, castHom_refl, E.id_comp, E.comp_id, F.map_comp, F.map_comp,
    map_castHom, map_castHom]

private theorem ssetToFunctor_id (C : SmallCat) :
    ssetToFunctor (sSetId (nerve C)) = idFunctor C := by
  refine catFunctor_ext (F := ssetToFunctor (sSetId (nerve C))) (G := idFunctor C) rfl ?_
  intro x y f
  change C.comp (castHom rfl)
    (C.comp (C.comp (castHom rfl) (C.comp f (castHom rfl))) (castHom rfl)) = f
  rw [castHom_refl, castHom_refl, C.id_comp, C.comp_id, C.id_comp, C.comp_id]

private theorem joyal_implies_equiv {C D : SmallCat} (F : CatFunctor C D) :
    IsJoyalEquiv (nerveMap F) → IsEquivFunctor F := by
  rintro ⟨je⟩
  let u1 := jHomotopyToNatIso je.unit
  let c1 := jHomotopyToNatIso je.counit
  rw [ssetToFunctor_nerveMap_comp, ssetToFunctor_id] at u1
  rw [ssetToFunctor_comp_nerveMap, ssetToFunctor_id] at c1
  exact ⟨{ inv := ssetToFunctor je.inv, unit := u1, counit := c1 }⟩

private theorem part1_joyal_iff_equiv (C D : SmallCat) (F : CatFunctor C D) :
    IsJoyalEquiv (nerveMap F) ↔ IsEquivFunctor F :=
  ⟨joyal_implies_equiv F, equiv_implies_joyal F⟩

/-! ### 3. Part 2: Automatic Full Faithfulness of Cech Descent -/

private theorem descComparison_faithful {S : MeetSite} (F : SheafOfCat S)
    (u : S.OpenSet) (c : S.Cov u) {x y : (F.cat u).Obj}
    (f g : (F.cat u).Hom x y)
    (h : (descComparison F.toPresheafOfCat u c).map f =
      (descComparison F.toPresheafOfCat u c).map g) : f = g := by
  have hm : TotalMor.mk x y f = TotalMor.mk x y g := by
    apply F.morSheaf.glue_unique c
    intro i
    dsimp [morPresheaf]
    have hi : (F.res (S.covLe c i)).map f = (F.res (S.covLe c i)).map g :=
      congrFun (congrArg DescHom.mor h) i
    rw [hi]
  exact totalMor_mor_eq hm

private abbrev descLiftMor {S : MeetSite} (F : SheafOfCat S)
    (u : S.OpenSet) (c : S.Cov u) {x y : (F.cat u).Obj}
    (h : DescHom ((descComparison F.toPresheafOfCat u c).obj x)
      ((descComparison F.toPresheafOfCat u c).obj y)) :
    (F.cat u).Hom x y :=
  let mf : MatchingFamily (morPresheaf F.toPresheafOfCat) c :=
    { fam := fun i =>
        { src := (F.res (S.covLe c i)).obj x
          tgt := (F.res (S.covLe c i)).obj y
          mor := h.mor i }
      compat := fun i j => by
        dsimp [morPresheaf]
        exact totalMor_eq
          ((F.res_comp_obj _ _ _).trans (F.res_comp_obj _ _ _).symm)
          ((F.res_comp_obj _ _ _).trans (F.res_comp_obj _ _ _).symm)
          (h.compat i j) }
  let glued := F.morSheaf.glue c mf
  have hsrc : glued.src = x := by
    apply F.objSheaf.glue_unique c
    intro i
    exact congrArg TotalMor.src (F.morSheaf.glue_res c mf i)
  have htgt : glued.tgt = y := by
    apply F.objSheaf.glue_unique c
    intro i
    exact congrArg TotalMor.tgt (F.morSheaf.glue_res c mf i)
  (F.cat u).comp (castHom hsrc.symm) ((F.cat u).comp glued.mor (castHom htgt))

private theorem descLiftMor_spec {S : MeetSite} (F : SheafOfCat S)
    (u : S.OpenSet) (c : S.Cov u) {x y : (F.cat u).Obj}
    (h : DescHom ((descComparison F.toPresheafOfCat u c).obj x)
      ((descComparison F.toPresheafOfCat u c).obj y)) :
    (descComparison F.toPresheafOfCat u c).map (descLiftMor F u c h) = h := by
  cases h with
  | mk hmor hcompat =>
    have haux : ∀ {C : SmallCat} {a b a' b' : C.Obj} (ea : a = a') (eb : b = b')
        (p : C.Hom a b) (q : C.Hom a' b'),
        TotalMor.mk a b p = TotalMor.mk a' b' q →
        C.comp (castHom ea.symm) (C.comp p (castHom eb)) = q := by
      intro C a b a' b' ea eb p q hpq
      cases ea; cases eb
      simp [castHom_refl, C.id_comp, C.comp_id]
      exact totalMor_mor_eq hpq
    change DescHom.mk _ _ = DescHom.mk hmor hcompat
    congr
    funext i
    dsimp [descComparison, descLiftMor]
    let mf : MatchingFamily (morPresheaf F.toPresheafOfCat) c :=
      { fam := fun k =>
          { src := (F.res (S.covLe c k)).obj x
            tgt := (F.res (S.covLe c k)).obj y
            mor := hmor k }
        compat := fun k l => by
          dsimp [morPresheaf]
          exact totalMor_eq
            ((F.res_comp_obj _ _ _).trans (F.res_comp_obj _ _ _).symm)
            ((F.res_comp_obj _ _ _).trans (F.res_comp_obj _ _ _).symm)
            (hcompat k l) }
    let glued := F.morSheaf.glue c mf
    have hsrc : glued.src = x := by
      apply F.objSheaf.glue_unique c
      intro k
      exact congrArg TotalMor.src (F.morSheaf.glue_res c mf k)
    have htgt : glued.tgt = y := by
      apply F.objSheaf.glue_unique c
      intro k
      exact congrArg TotalMor.tgt (F.morSheaf.glue_res c mf k)
    have hgi : (morPresheaf F.toPresheafOfCat).res (S.covLe c i) glued = mf.fam i :=
      F.morSheaf.glue_res c mf i
    have hstep1 : (F.res (S.covLe c i)).map
        ((F.cat u).comp (castHom hsrc.symm) ((F.cat u).comp glued.mor (castHom htgt))) =
        (F.cat (S.covObj c i)).comp (castHom (congrArg (F.res (S.covLe c i)).obj hsrc).symm)
          ((F.cat (S.covObj c i)).comp ((F.res (S.covLe c i)).map glued.mor)
            (castHom (congrArg (F.res (S.covLe c i)).obj htgt))) := by
      rw [(F.res (S.covLe c i)).map_comp, (F.res (S.covLe c i)).map_comp,
        map_castHom, map_castHom]
    exact hstep1.trans (haux (congrArg (F.res (S.covLe c i)).obj hsrc)
      (congrArg (F.res (S.covLe c i)).obj htgt) _ _ hgi)

private theorem part2_desc_fully_faithful (S : MeetSite) (F : SheafOfCat S)
    (u : S.OpenSet) (c : S.Cov u) :
    IsFullyFaithful (descComparison F.toPresheafOfCat u c) := by
  intro x y
  exact ⟨fun f g h => descComparison_faithful F u c f g h,
         fun h => ⟨descLiftMor F u c h, descLiftMor_spec F u c h⟩⟩

/-! ### 4. Part 3: Homotopy Descent ↔ Strictifiable Cocycles -/

private theorem equiv_to_strictification {S : MeetSite} (F : SheafOfCat S)
    (u : S.OpenSet) (c : S.Cov u) :
    IsEquivFunctor (descComparison F.toPresheafOfCat u c) → HasStrictification F u c := by
  rintro ⟨e⟩
  exact ⟨{
    strictFam := fun X =>
      { fam := fun i => (F.res (S.covLe c i)).obj (e.inv.obj X)
        compat := fun i j => (F.res_comp_obj _ _ _).trans (F.res_comp_obj _ _ _).symm }
    splitIso := fun X i =>
      { hom := (e.counit.app X).hom.mor i
        inv := (e.counit.app X).inv.mor i
        hom_inv := congrFun (congrArg DescHom.mor (e.counit.app X).hom_inv) i
        inv_hom := congrFun (congrArg DescHom.mor (e.counit.app X).inv_hom) i }
    splitCompat := fun X i j => (e.counit.app X).hom.compat i j }⟩

private theorem strictification_to_equiv {S : MeetSite} (F : SheafOfCat S)
    (u : S.OpenSet) (c : S.Cov u) :
    HasStrictification F u c → IsEquivFunctor (descComparison F.toPresheafOfCat u c) := by
  rintro ⟨sd⟩
  let invObj : DescObj F.toPresheafOfCat c → (F.cat u).Obj :=
    fun X => F.objSheaf.glue c (sd.strictFam X)
  let epsIso : ∀ X : DescObj F.toPresheafOfCat c,
      CatIso (DescCat F.toPresheafOfCat c)
        ((descComparison F.toPresheafOfCat u c).obj (invObj X)) X := fun X =>
    let resEq : ∀ i : S.covIdx c,
        (F.res (S.covLe c i)).obj (invObj X) = (sd.strictFam X).fam i :=
      fun i => F.objSheaf.glue_res c (sd.strictFam X) i
    let compIso : ∀ i : S.covIdx c,
        CatIso (F.cat (S.covObj c i)) ((F.res (S.covLe c i)).obj (invObj X)) (X.obj i) :=
      fun i => catIsoTrans (catIsoEq (resEq i)) (sd.splitIso X i)
    let hcompat : ∀ (i j : S.covIdx c),
        let Cij := F.cat (S.meet (S.covObj c i) (S.covObj c j))
        Cij.comp ((F.res (S.meet_le_left (S.covObj c i) (S.covObj c j))).map (compIso i).hom)
          (X.phi i j).hom =
        Cij.comp (((descComparison F.toPresheafOfCat u c).obj (invObj X)).phi i j).hom
          ((F.res (S.meet_le_right (S.covObj c i) (S.covObj c j))).map (compIso j).hom) := by
      intro i j
      let Cij := F.cat (S.meet (S.covObj c i) (S.covObj c j))
      let rL := F.res (S.meet_le_left (S.covObj c i) (S.covObj c j))
      let rR := F.res (S.meet_le_right (S.covObj c i) (S.covObj c j))
      have hL : rL.map (compIso i).hom =
          Cij.comp (castHom (congrArg rL.obj (resEq i))) (rL.map (sd.splitIso X i).hom) :=
        (rL.map_comp (castHom (resEq i)) (sd.splitIso X i).hom).trans
          (congrArg (fun m => Cij.comp m (rL.map (sd.splitIso X i).hom)) (map_castHom rL (resEq i)))
      have hR : rR.map (compIso j).hom =
          Cij.comp (castHom (congrArg rR.obj (resEq j))) (rR.map (sd.splitIso X j).hom) :=
        (rR.map_comp (castHom (resEq j)) (sd.splitIso X j).hom).trans
          (congrArg (fun m => Cij.comp m (rR.map (sd.splitIso X j).hom)) (map_castHom rR (resEq j)))
      calc Cij.comp (rL.map (compIso i).hom) (X.phi i j).hom
          = Cij.comp (Cij.comp (castHom (congrArg rL.obj (resEq i))) (rL.map (sd.splitIso X i).hom))
              (X.phi i j).hom := by rw [hL]
        _ = Cij.comp (castHom (congrArg rL.obj (resEq i)))
              (Cij.comp (rL.map (sd.splitIso X i).hom) (X.phi i j).hom) := Cij.comp_assoc _ _ _
        _ = Cij.comp (castHom (congrArg rL.obj (resEq i)))
              (Cij.comp (castHom ((sd.strictFam X).compat i j)) (rR.map (sd.splitIso X j).hom)) :=
            congrArg (Cij.comp (castHom (congrArg rL.obj (resEq i)))) (sd.splitCompat X i j)
        _ = Cij.comp (Cij.comp (castHom (congrArg rL.obj (resEq i)))
              (castHom ((sd.strictFam X).compat i j))) (rR.map (sd.splitIso X j).hom) :=
            (Cij.comp_assoc _ _ _).symm
        _ = Cij.comp (Cij.comp (castHom ((F.res_comp_obj _ _ _).trans (F.res_comp_obj _ _ _).symm))
              (castHom (congrArg rR.obj (resEq j)))) (rR.map (sd.splitIso X j).hom) :=
            congrArg (fun m => Cij.comp m (rR.map (sd.splitIso X j).hom))
              ((castHom_trans _ _).trans (castHom_trans _ _).symm)
        _ = Cij.comp (castHom ((F.res_comp_obj _ _ _).trans (F.res_comp_obj _ _ _).symm))
              (Cij.comp (castHom (congrArg rR.obj (resEq j))) (rR.map (sd.splitIso X j).hom)) :=
            Cij.comp_assoc _ _ _
        _ = Cij.comp (castHom ((F.res_comp_obj _ _ _).trans (F.res_comp_obj _ _ _).symm))
              (rR.map (compIso j).hom) :=
            congrArg (Cij.comp (castHom ((F.res_comp_obj _ _ _).trans (F.res_comp_obj _ _ _).symm))) hR.symm
    { hom := { mor := fun i => (compIso i).hom, compat := hcompat }
      inv :=
        { mor := fun i => (compIso i).inv
          compat := fun i j => by
            dsimp
            let Cij := F.cat (S.meet (S.covObj c i) (S.covObj c j))
            let a := (F.res (S.meet_le_left (S.covObj c i) (S.covObj c j))).map (compIso i).hom
            let a' := (F.res (S.meet_le_left (S.covObj c i) (S.covObj c j))).map (compIso i).inv
            let b := (F.res (S.meet_le_right (S.covObj c i) (S.covObj c j))).map (compIso j).hom
            let b' := (F.res (S.meet_le_right (S.covObj c i) (S.covObj c j))).map (compIso j).inv
            have ha : Cij.comp a' a = Cij.id _ := by
              rw [← (F.res _).map_comp, (compIso i).inv_hom, (F.res _).map_id]
            have hb : Cij.comp b b' = Cij.id _ := by
              rw [← (F.res _).map_comp, (compIso j).hom_inv, (F.res _).map_id]
            let p := (((descComparison F.toPresheafOfCat u c).obj (invObj X)).phi i j).hom
            have step1 : Cij.comp a' p = Cij.comp (Cij.comp a' p) (Cij.comp b b') :=
              (Cij.comp_id (Cij.comp a' p)).symm.trans (congrArg (Cij.comp (Cij.comp a' p)) hb.symm)
            have step2 : Cij.comp (Cij.comp a' p) (Cij.comp b b') =
                Cij.comp a' (Cij.comp (Cij.comp p b) b') :=
              (Cij.comp_assoc a' p (Cij.comp b b')).trans
                (congrArg (Cij.comp a') (Cij.comp_assoc p b b').symm)
            have step3 : Cij.comp a' (Cij.comp (Cij.comp p b) b') =
                Cij.comp a' (Cij.comp (Cij.comp a (X.phi i j).hom) b') :=
              congrArg (fun m => Cij.comp a' (Cij.comp m b')) (hcompat i j).symm
            have step4 : Cij.comp a' (Cij.comp (Cij.comp a (X.phi i j).hom) b') =
                Cij.comp (X.phi i j).hom b' := by
              rw [← Cij.comp_assoc, ← Cij.comp_assoc, ha, Cij.id_comp]
            exact step1.trans (step2.trans (step3.trans step4)) }
      hom_inv := by
        dsimp [DescCat]
        congr
        funext i
        exact (compIso i).hom_inv
      inv_hom := by
        dsimp [DescCat]
        congr
        funext i
        exact (compIso i).inv_hom }
  let invMap : ∀ {X Y : (DescCat F.toPresheafOfCat c).Obj},
      (DescCat F.toPresheafOfCat c).Hom X Y → (F.cat u).Hom (invObj X) (invObj Y) :=
    fun {X Y} f =>
      descLiftMor F u c
        ((DescCat F.toPresheafOfCat c).comp (epsIso X).hom
          ((DescCat F.toPresheafOfCat c).comp f (epsIso Y).inv))
  have invMap_spec : ∀ {X Y : (DescCat F.toPresheafOfCat c).Obj}
      (f : (DescCat F.toPresheafOfCat c).Hom X Y),
      (descComparison F.toPresheafOfCat u c).map (invMap f) =
      (DescCat F.toPresheafOfCat c).comp (epsIso X).hom
        ((DescCat F.toPresheafOfCat c).comp f (epsIso Y).inv) :=
    fun f => descLiftMor_spec F u c _
  let invFun : CatFunctor (DescCat F.toPresheafOfCat c) (F.cat u) :=
    { obj := invObj
      map := invMap
      map_id := fun X => by
        apply descComparison_faithful F u c
        rw [invMap_spec, (descComparison F.toPresheafOfCat u c).map_id,
          (DescCat F.toPresheafOfCat c).id_comp, (epsIso X).hom_inv]
      map_comp := fun {X Y Z} f g => by
        apply descComparison_faithful F u c
        rw [invMap_spec, (descComparison F.toPresheafOfCat u c).map_comp,
          invMap_spec, invMap_spec]
        let D := DescCat F.toPresheafOfCat c
        calc D.comp (epsIso X).hom (D.comp (D.comp f g) (epsIso Z).inv)
            = D.comp (epsIso X).hom (D.comp f (D.comp (D.id Y) (D.comp g (epsIso Z).inv))) := by
              rw [D.id_comp, D.comp_assoc]
          _ = D.comp (epsIso X).hom
                (D.comp f (D.comp (D.comp (epsIso Y).inv (epsIso Y).hom)
                  (D.comp g (epsIso Z).inv))) := by
              rw [(epsIso Y).inv_hom]
          _ = D.comp (D.comp (epsIso X).hom (D.comp f (epsIso Y).inv))
                (D.comp (epsIso Y).hom (D.comp g (epsIso Z).inv)) := by
              rw [D.comp_assoc, D.comp_assoc, D.comp_assoc] }
  let unitIso : NatIso (compFunctor (descComparison F.toPresheafOfCat u c) invFun)
      (idFunctor (F.cat u)) :=
    { app := fun x =>
        { hom := descLiftMor F u c (epsIso ((descComparison F.toPresheafOfCat u c).obj x)).hom
          inv := descLiftMor F u c (epsIso ((descComparison F.toPresheafOfCat u c).obj x)).inv
          hom_inv := by
            apply descComparison_faithful F u c
            have hhom := descLiftMor_spec F u c (epsIso ((descComparison F.toPresheafOfCat u c).obj x)).hom
            have hinv := descLiftMor_spec F u c (epsIso ((descComparison F.toPresheafOfCat u c).obj x)).inv
            have h1 := (descComparison F.toPresheafOfCat u c).map_comp
              (descLiftMor F u c (epsIso ((descComparison F.toPresheafOfCat u c).obj x)).hom)
              (descLiftMor F u c (epsIso ((descComparison F.toPresheafOfCat u c).obj x)).inv)
            exact h1.trans ((congr (congrArg (DescCat F.toPresheafOfCat c).comp hhom) hinv).trans
              ((epsIso ((descComparison F.toPresheafOfCat u c).obj x)).hom_inv.trans
                ((descComparison F.toPresheafOfCat u c).map_id _).symm))
          inv_hom := by
            apply descComparison_faithful F u c
            have hhom := descLiftMor_spec F u c (epsIso ((descComparison F.toPresheafOfCat u c).obj x)).hom
            have hinv := descLiftMor_spec F u c (epsIso ((descComparison F.toPresheafOfCat u c).obj x)).inv
            have h1 := (descComparison F.toPresheafOfCat u c).map_comp
              (descLiftMor F u c (epsIso ((descComparison F.toPresheafOfCat u c).obj x)).inv)
              (descLiftMor F u c (epsIso ((descComparison F.toPresheafOfCat u c).obj x)).hom)
            exact h1.trans ((congr (congrArg (DescCat F.toPresheafOfCat c).comp hinv) hhom).trans
              ((epsIso ((descComparison F.toPresheafOfCat u c).obj x)).inv_hom.trans
                ((descComparison F.toPresheafOfCat u c).map_id _).symm)) }
      naturality := fun {x y} f => by
        apply descComparison_faithful F u c
        have hL := (descComparison F.toPresheafOfCat u c).map_comp
          (invMap ((descComparison F.toPresheafOfCat u c).map f))
          (descLiftMor F u c (epsIso ((descComparison F.toPresheafOfCat u c).obj y)).hom)
        have hR := (descComparison F.toPresheafOfCat u c).map_comp
          (descLiftMor F u c (epsIso ((descComparison F.toPresheafOfCat u c).obj x)).hom)
          f
        have hspec1 := invMap_spec ((descComparison F.toPresheafOfCat u c).map f)
        have hspecY := descLiftMor_spec F u c (epsIso ((descComparison F.toPresheafOfCat u c).obj y)).hom
        have hspecX := descLiftMor_spec F u c (epsIso ((descComparison F.toPresheafOfCat u c).obj x)).hom
        have hmid : (DescCat F.toPresheafOfCat c).comp
              ((descComparison F.toPresheafOfCat u c).map
                (invMap ((descComparison F.toPresheafOfCat u c).map f)))
              ((descComparison F.toPresheafOfCat u c).map
                (descLiftMor F u c (epsIso ((descComparison F.toPresheafOfCat u c).obj y)).hom)) =
            (DescCat F.toPresheafOfCat c).comp
              ((descComparison F.toPresheafOfCat u c).map
                (descLiftMor F u c (epsIso ((descComparison F.toPresheafOfCat u c).obj x)).hom))
              ((descComparison F.toPresheafOfCat u c).map f) := by
          rw [hspec1, hspecY, hspecX,
            (DescCat F.toPresheafOfCat c).comp_assoc,
            (DescCat F.toPresheafOfCat c).comp_assoc,
            (epsIso ((descComparison F.toPresheafOfCat u c).obj y)).inv_hom,
            (DescCat F.toPresheafOfCat c).comp_id]
        exact hL.trans (hmid.trans hR.symm) }
  let counitIso : NatIso (compFunctor invFun (descComparison F.toPresheafOfCat u c))
      (idFunctor (DescCat F.toPresheafOfCat c)) :=
    { app := epsIso
      naturality := fun {X Y} f => by
        change (DescCat F.toPresheafOfCat c).comp
            ((descComparison F.toPresheafOfCat u c).map (invMap f)) (epsIso Y).hom =
          (DescCat F.toPresheafOfCat c).comp (epsIso X).hom f
        rw [invMap_spec, (DescCat F.toPresheafOfCat c).comp_assoc,
          (DescCat F.toPresheafOfCat c).comp_assoc, (epsIso Y).inv_hom,
          (DescCat F.toPresheafOfCat c).comp_id] }
  exact ⟨{ inv := invFun, unit := unitIso, counit := counitIso }⟩

private theorem part3_descent_iff_strict (S : MeetSite) (F : SheafOfCat S) :
    SatisfiesHomotopyDescent F ↔
    (∀ (u : S.OpenSet) (c : S.Cov u), HasStrictification F u c) := by
  constructor
  · intro hd u c
    exact equiv_to_strictification F u c ((part1_joyal_iff_equiv _ _ _).mp (hd u c))
  · intro hs u c
    exact (part1_joyal_iff_equiv _ _ _).mpr (strictification_to_equiv F u c (hs u c))

/-! ### 5. Part 4: Gaunt Sheaves Automatically Satisfy Homotopy Descent -/

private theorem part4_gaunt_implies_descent (S : MeetSite) (F : SheafOfCat S)
    (hg : ∀ u : S.OpenSet, IsGaunt (F.cat u)) :
    SatisfiesHomotopyDescent F := by
  rw [part3_descent_iff_strict]
  intro u c
  exact ⟨{
    strictFam := fun X =>
      { fam := X.obj
        compat := fun i j =>
          let ⟨h, _⟩ := hg _ (X.phi i j)
          h }
    splitIso := fun X i => catIsoRefl (X.obj i)
    splitCompat := fun X i j => by
      let Cij := F.cat (S.meet (S.covObj c i) (S.covObj c j))
      let ⟨h, he⟩ := hg _ (X.phi i j)
      change Cij.comp ((F.res _).map ((F.cat _).id _)) (X.phi i j).hom =
        Cij.comp (castHom h) ((F.res _).map ((F.cat _).id _))
      rw [(F.res _).map_id, (F.res _).map_id, Cij.id_comp, Cij.comp_id, he] }⟩

/-! ### 6. Part 5: Binary Cover with One-Leg Isofibration -/

private theorem meet_comm (S : MeetSite) (a b : S.OpenSet) :
    S.meet a b = S.meet b a :=
  S.le_antisymm
    (S.le_meet (S.meet_le_right a b) (S.meet_le_left a b))
    (S.le_meet (S.meet_le_right b a) (S.meet_le_left b a))

private theorem binary_phi_inv {S : MeetSite} (F : PresheafOfCat S)
    {u : S.OpenSet} {c : S.Cov u} (X : DescObj F c) (i j : S.covIdx c) :
    let w := tripleOverlap S c i j i
    let le_ij : S.le w (S.meet (S.covObj c i) (S.covObj c j)) := S.meet_le_left _ _
    let le_ji : S.le w (S.meet (S.covObj c j) (S.covObj c i)) :=
      S.le_meet (S.le_trans (S.meet_le_left _ _) (S.meet_le_right _ _)) (S.meet_le_right _ _)
    let Cw := F.cat w
    let cj : (F.res le_ij).obj
        ((F.res (S.meet_le_right (S.covObj c i) (S.covObj c j))).obj (X.obj j)) =
      (F.res le_ji).obj
        ((F.res (S.meet_le_left (S.covObj c j) (S.covObj c i))).obj (X.obj j)) :=
      (F.res_comp_obj _ _ _).trans (F.res_comp_obj _ _ _).symm
    let ci : (F.res le_ji).obj
        ((F.res (S.meet_le_right (S.covObj c j) (S.covObj c i))).obj (X.obj i)) =
      (F.res le_ij).obj
        ((F.res (S.meet_le_left (S.covObj c i) (S.covObj c j))).obj (X.obj i)) :=
      (F.res_comp_obj _ _ _).trans (F.res_comp_obj _ _ _).symm
    Cw.comp (Cw.comp ((F.res le_ij).map (X.phi i j).hom) (castHom cj))
      (Cw.comp ((F.res le_ji).map (X.phi j i).hom) (castHom ci)) = Cw.id _ := by
  have hcoc := X.phi_cocycle i j i
  dsimp at hcoc ⊢
  rw [X.phi_diag i, (F.res _).map_id, (F.cat _).comp_id] at hcoc
  let w := tripleOverlap S c i j i
  let le_ij : S.le w (S.meet (S.covObj c i) (S.covObj c j)) := S.meet_le_left _ _
  let le_ji : S.le w (S.meet (S.covObj c j) (S.covObj c i)) :=
    S.le_meet (S.le_trans (S.meet_le_left _ _) (S.meet_le_right _ _)) (S.meet_le_right _ _)
  let le_ii : S.le w (S.meet (S.covObj c i) (S.covObj c i)) :=
    S.le_meet (S.le_trans (S.meet_le_left _ _) (S.meet_le_left _ _)) (S.meet_le_right _ _)
  let Cw := F.cat w
  have ha : (F.res le_ij).obj
      ((F.res (S.meet_le_left (S.covObj c i) (S.covObj c j))).obj (X.obj i)) =
    (F.res le_ii).obj
      ((F.res (S.meet_le_left (S.covObj c i) (S.covObj c i))).obj (X.obj i)) :=
    (F.res_comp_obj _ _ _).trans (F.res_comp_obj _ _ _).symm
  have hb : (F.res le_ji).obj
      ((F.res (S.meet_le_right (S.covObj c j) (S.covObj c i))).obj (X.obj i)) =
    (F.res le_ii).obj
      ((F.res (S.meet_le_right (S.covObj c i) (S.covObj c i))).obj (X.obj i)) :=
    (F.res_comp_obj _ _ _).trans (F.res_comp_obj _ _ _).symm
  have hba : Cw.comp (castHom hb) (castHom ha.symm) =
      castHom ((F.res_comp_obj _ _ _).trans (F.res_comp_obj _ _ _).symm) :=
    castHom_trans hb ha.symm
  calc Cw.comp (Cw.comp ((F.res le_ij).map (X.phi i j).hom)
          (castHom ((F.res_comp_obj _ _ _).trans (F.res_comp_obj _ _ _).symm)))
        (Cw.comp ((F.res le_ji).map (X.phi j i).hom)
          (castHom ((F.res_comp_obj _ _ _).trans (F.res_comp_obj _ _ _).symm)))
      = Cw.comp (Cw.comp ((F.res le_ij).map (X.phi i j).hom)
          (castHom ((F.res_comp_obj _ _ _).trans (F.res_comp_obj _ _ _).symm)))
        (Cw.comp ((F.res le_ji).map (X.phi j i).hom) (Cw.comp (castHom hb) (castHom ha.symm))) := by
        rw [hba]
    _ = Cw.comp
          (Cw.comp (Cw.comp ((F.res le_ij).map (X.phi i j).hom)
            (castHom ((F.res_comp_obj _ _ _).trans (F.res_comp_obj _ _ _).symm)))
            (Cw.comp ((F.res le_ji).map (X.phi j i).hom) (castHom hb)))
          (castHom ha.symm) := by
        rw [← Cw.comp_assoc ((F.res le_ji).map (X.phi j i).hom), ← Cw.comp_assoc]
    _ = Cw.comp (castHom ha) (castHom ha.symm) := by rw [hcoc]
    _ = Cw.id _ := castHom_symm_comp ha

private abbrev transportIsoFib {S : MeetSite} (F : PresheafOfCat S)
    {a1 b1 a2 b2 : S.OpenSet} (ha : a1 = a2) (hb : b1 = b2)
    (h1 : S.le b1 a1) (h2 : S.le b2 a2)
    (fib : IsoFibrationData (F.res h1)) : IsoFibrationData (F.res h2) := by
  cases ha; cases hb; exact fib

private structure LiftData {S : MeetSite} (F : PresheafOfCat S)
    {u : S.OpenSet} {c : S.Cov u} (X : DescObj F c) (i0 i1 : S.covIdx c) where
  y0 : (F.cat (S.covObj c i0)).Obj
  e0 : CatIso (F.cat (S.covObj c i0)) (X.obj i0) y0
  hy : (F.res (S.meet_le_left (S.covObj c i0) (S.covObj c i1))).obj y0 =
       (F.res (S.meet_le_right (S.covObj c i0) (S.covObj c i1))).obj (X.obj i1)
  hlift : (F.cat (S.meet (S.covObj c i0) (S.covObj c i1))).comp
      ((F.res (S.meet_le_left (S.covObj c i0) (S.covObj c i1))).map e0.hom) (castHom hy) =
      (X.phi i0 i1).hom

private theorem binary_left_isofib_strict {S : MeetSite} (F : SheafOfCat S)
    (u v0 v1 : S.OpenSet) (c : S.Cov u)
    (bc : BinaryCoverData S c v0 v1)
    (fib : IsoFibrationData (F.res (S.meet_le_left v0 v1))) :
    HasStrictification F u c := by
  let i0 := bc.ofBool false
  let i1 := bc.ofBool true
  have hcov : ∀ i : S.covIdx c, (bc.toBool i = false → i = i0) ∧ (bc.toBool i = true → i = i1) := by
    intro i
    exact ⟨fun hb => by rw [← bc.left_inv i, hb], fun hb => by rw [← bc.left_inv i, hb]⟩
  have hmeet_eq : S.meet v0 v1 = S.meet (S.covObj c i0) (S.covObj c i1) := by
    rw [bc.obj_false, bc.obj_true]
  let hleft_fib : IsoFibrationData (F.res (S.meet_le_left (S.covObj c i0) (S.covObj c i1))) :=
    transportIsoFib F.toPresheafOfCat bc.obj_false.symm hmeet_eq _ _ fib
  let liftFor : ∀ X : DescObj F.toPresheafOfCat c, LiftData F.toPresheafOfCat X i0 i1 := fun X =>
    { y0 := hleft_fib.liftObj (X.obj i0) _ (X.phi i0 i1)
      e0 := hleft_fib.liftIso (X.obj i0) _ (X.phi i0 i1)
      hy := hleft_fib.liftObj_eq (X.obj i0) _ (X.phi i0 i1)
      hlift := hleft_fib.liftIso_eq (X.obj i0) _ (X.phi i0 i1) }
  let famObj : ∀ (X : DescObj F.toPresheafOfCat c) (i : S.covIdx c),
      (F.cat (S.covObj c i)).Obj := fun X i =>
    match hb : bc.toBool i with
    | false => (congrArg (S.covObj c) ((hcov i).1 hb)).symm ▸ (liftFor X).y0
    | true => X.obj i
  have famObj_i0 : ∀ X, famObj X i0 = (liftFor X).y0 := by
    intro X
    dsimp [famObj]
    split
    · rfl
    · rename_i h; rw [bc.right_inv false] at h; exact Bool.noConfusion h
  have famObj_i1 : ∀ X, famObj X i1 = X.obj i1 := by
    intro X
    dsimp [famObj]
    split
    · rename_i h; rw [bc.right_inv true] at h; exact Bool.noConfusion h
    · rfl
  let famIso : ∀ (X : DescObj F.toPresheafOfCat c) (i : S.covIdx c),
      CatIso (F.cat (S.covObj c i)) (famObj X i) (X.obj i) := fun X i =>
    match hb : bc.toBool i with
    | false =>
      let hi : i = i0 := (hcov i).1 hb
      let e : CatIso (F.cat (S.covObj c i0)) (famObj X i0) (X.obj i0) :=
        catIsoTrans (catIsoEq (famObj_i0 X)) (catIsoSymm (liftFor X).e0)
      hi.symm ▸ e
    | true =>
      let hi : i = i1 := (hcov i).2 hb
      let e : CatIso (F.cat (S.covObj c i1)) (famObj X i1) (X.obj i1) :=
        catIsoEq (famObj_i1 X)
      hi.symm ▸ e
  have famIso_i0_eq : ∀ X,
      (famIso X i0).hom =
      (F.cat (S.covObj c i0)).comp (castHom (famObj_i0 X)) (liftFor X).e0.inv := by
    intro X
    dsimp [famIso]
    split
    · rfl
    · rename_i h; rw [bc.right_inv false] at h; exact Bool.noConfusion h
  have famIso_i1_eq : ∀ X,
      (famIso X i1).hom = castHom (famObj_i1 X) := by
    intro X
    dsimp [famIso]
    split
    · rename_i h; rw [bc.right_inv true] at h; exact Bool.noConfusion h
    · rfl
  have hcompat_obj : ∀ (X : DescObj F.toPresheafOfCat c) (i j : S.covIdx c),
      (F.res (S.meet_le_left (S.covObj c i) (S.covObj c j))).obj (famObj X i) =
      (F.res (S.meet_le_right (S.covObj c i) (S.covObj c j))).obj (famObj X j) := by
    intro X i j
    cases hbi : bc.toBool i <;> cases hbj : bc.toBool j
    · have hi := (hcov i).1 hbi; have hj := (hcov j).1 hbj; subst hi; subst hj; rfl
    · have hi := (hcov i).1 hbi; have hj := (hcov j).2 hbj; subst hi; subst hj
      rw [famObj_i0, famObj_i1]
      exact (liftFor X).hy
    · have hi := (hcov i).2 hbi; have hj := (hcov j).1 hbj; subst hi; subst hj
      rw [famObj_i1, famObj_i0]
      have hcomm : S.meet (S.covObj c i1) (S.covObj c i0) =
          S.meet (S.covObj c i0) (S.covObj c i1) := meet_comm S _ _
      have heq := (liftFor X).hy.symm
      have htr : ∀ {w1 w2 : S.OpenSet} (hw : w1 = w2)
          (p1 : S.le w1 (S.covObj c i1)) (p2 : S.le w1 (S.covObj c i0))
          (q1 : S.le w2 (S.covObj c i1)) (q2 : S.le w2 (S.covObj c i0)),
          (F.res q1).obj (X.obj i1) = (F.res q2).obj (liftFor X).y0 →
          (F.res p1).obj (X.obj i1) = (F.res p2).obj (liftFor X).y0 := by
        intro w1 w2 hw; cases hw; intro _ _ _ _ h; exact h
      exact htr hcomm _ _ _ _ heq
    · have hi := (hcov i).2 hbi; have hj := (hcov j).2 hbj; subst hi; subst hj; rfl
  have hcompat_mor : ∀ (X : DescObj F.toPresheafOfCat c) (i j : S.covIdx c),
      let Cij := F.cat (S.meet (S.covObj c i) (S.covObj c j))
      Cij.comp ((F.res (S.meet_le_left (S.covObj c i) (S.covObj c j))).map (famIso X i).hom)
        (X.phi i j).hom =
      Cij.comp (castHom (hcompat_obj X i j))
        ((F.res (S.meet_le_right (S.covObj c i) (S.covObj c j))).map (famIso X j).hom) := by
    intro X i j
    cases hbi : bc.toBool i <;> cases hbj : bc.toBool j
    · have hi := (hcov i).1 hbi; have hj := (hcov j).1 hbj; subst hi; subst hj
      dsimp
      rw [X.phi_diag i0, castHom_refl, (F.cat _).comp_id, (F.cat _).id_comp]
    · have hi := (hcov i).1 hbi; have hj := (hcov j).2 hbj; subst hi; subst hj
      dsimp
      rw [famIso_i0_eq, famIso_i1_eq, (F.res _).map_comp, map_castHom, map_castHom]
      let C01 := F.cat (S.meet (S.covObj c i0) (S.covObj c i1))
      have hlift := (liftFor X).hlift
      have hinv : C01.comp
          ((F.res (S.meet_le_left (S.covObj c i0) (S.covObj c i1))).map (liftFor X).e0.inv)
          (X.phi i0 i1).hom = castHom (liftFor X).hy := by
        rw [← hlift, ← C01.comp_assoc, ← (F.res _).map_comp, (liftFor X).e0.inv_hom,
          (F.res _).map_id, C01.id_comp]
      rw [C01.comp_assoc, hinv, castHom_trans, castHom_trans]
    · have hi := (hcov i).2 hbi; have hj := (hcov j).1 hbj; subst hi; subst hj
      dsimp
      rw [famIso_i1_eq, famIso_i0_eq, (F.res _).map_comp, map_castHom, map_castHom]
      have hcomm : S.meet (S.covObj c i1) (S.covObj c i0) =
          S.meet (S.covObj c i0) (S.covObj c i1) := meet_comm S _ _
      have hw : tripleOverlap S c i0 i1 i0 = S.meet (S.covObj c i0) (S.covObj c i1) :=
        S.le_antisymm (S.meet_le_left _ _)
          (S.le_meet (S.le_refl _) (S.meet_le_left _ _))
      have hbin := binary_phi_inv F.toPresheafOfCat X i0 i1
      dsimp at hbin
      let m10 := S.meet (S.covObj c i1) (S.covObj c i0)
      let C10 := F.cat m10
      let le_m : S.le m10 (S.meet (S.covObj c i0) (S.covObj c i1)) :=
        S.le_meet (S.meet_le_right _ _) (S.meet_le_left _ _)
      have heq_w : tripleOverlap S c i0 i1 i0 = m10 := hw.trans hcomm.symm
      have hbin' : C10.comp
          (C10.comp ((F.res le_m).map (X.phi i0 i1).hom)
            (castHom ((F.res_comp_obj _ _ _).trans (F.res_comp_obj _ _ _).symm)))
          (C10.comp ((F.res (S.le_refl m10)).map (X.phi i1 i0).hom)
            (castHom ((F.res_comp_obj _ _ _).trans (F.res_comp_obj _ _ _).symm))) =
          C10.id _ := by
        have htr : ∀ {w1 w2 : S.OpenSet} (heq : w1 = w2)
            (p1 : S.le w1 (S.meet (S.covObj c i0) (S.covObj c i1)))
            (p2 : S.le w1 m10)
            (q1 : S.le w2 (S.meet (S.covObj c i0) (S.covObj c i1)))
            (q2 : S.le w2 m10),
            (F.cat w1).comp
              ((F.cat w1).comp ((F.res p1).map (X.phi i0 i1).hom)
                (castHom ((F.res_comp_obj _ _ _).trans (F.res_comp_obj _ _ _).symm)))
              ((F.cat w1).comp ((F.res p2).map (X.phi i1 i0).hom)
                (castHom ((F.res_comp_obj _ _ _).trans (F.res_comp_obj _ _ _).symm))) =
              (F.cat w1).id _ →
            (F.cat w2).comp
              ((F.cat w2).comp ((F.res q1).map (X.phi i0 i1).hom)
                (castHom ((F.res_comp_obj _ _ _).trans (F.res_comp_obj _ _ _).symm)))
              ((F.cat w2).comp ((F.res q2).map (X.phi i1 i0).hom)
                (castHom ((F.res_comp_obj _ _ _).trans (F.res_comp_obj _ _ _).symm))) =
              (F.cat w2).id _ := by
          intro w1 w2 heq; cases heq; intro _ _ _ _ h; exact h
        exact htr heq_w _ _ _ _ hbin
      have hres10 := F.res_id_map m10 (X.phi i1 i0).hom
      have hlift_m := congrArg (F.res le_m).map (liftFor X).hlift
      rw [(F.res le_m).map_comp, map_castHom] at hlift_m
      have hres_comp_e0 := F.res_comp_map (S.meet_le_left (S.covObj c i0) (S.covObj c i1))
        le_m (liftFor X).e0.hom
      have hy10 : (F.res (S.meet_le_right (S.covObj c i1) (S.covObj c i0))).obj (liftFor X).y0 =
          (F.res (S.meet_le_left (S.covObj c i1) (S.covObj c i0))).obj (X.obj i1) := by
        have htr : ∀ {w1 w2 : S.OpenSet} (hw : w1 = w2)
            (p1 : S.le w1 (S.covObj c i0)) (p2 : S.le w1 (S.covObj c i1))
            (q1 : S.le w2 (S.covObj c i0)) (q2 : S.le w2 (S.covObj c i1)),
            (F.res q1).obj (liftFor X).y0 = (F.res q2).obj (X.obj i1) →
            (F.res p1).obj (liftFor X).y0 = (F.res p2).obj (X.obj i1) := by
          intro w1 w2 hw; cases hw; intro _ _ _ _ h; exact h
        exact htr hcomm _ _ _ _ (liftFor X).hy
      have hlift_c : C10.comp
          ((F.res (S.meet_le_right (S.covObj c i1) (S.covObj c i0))).map (liftFor X).e0.hom)
          (castHom hy10) =
          C10.comp (castHom (F.res_comp_obj (S.meet_le_left (S.covObj c i0) (S.covObj c i1)) le_m _).symm)
            (C10.comp ((F.res le_m).map (X.phi i0 i1).hom)
              (castHom (F.res_comp_obj (S.meet_le_right (S.covObj c i0) (S.covObj c i1)) le_m _))) := by
        calc C10.comp
              ((F.res (S.meet_le_right (S.covObj c i1) (S.covObj c i0))).map (liftFor X).e0.hom)
              (castHom hy10)
            = C10.comp (castHom (F.res_comp_obj _ le_m _).symm)
                (C10.comp (castHom (F.res_comp_obj _ le_m _))
                  (C10.comp ((F.res (S.meet_le_right (S.covObj c i1) (S.covObj c i0))).map (liftFor X).e0.hom)
                    (castHom hy10))) := by
              rw [← C10.comp_assoc, castHom_comp_symm, C10.id_comp]
          _ = C10.comp (castHom (F.res_comp_obj _ le_m _).symm)
                (C10.comp (C10.comp (castHom (F.res_comp_obj _ le_m _))
                  ((F.res (S.meet_le_right (S.covObj c i1) (S.covObj c i0))).map (liftFor X).e0.hom))
                  (castHom hy10)) := by rw [C10.comp_assoc]
          _ = C10.comp (castHom (F.res_comp_obj _ le_m _).symm)
                (C10.comp (C10.comp ((F.res le_m).map ((F.res (S.meet_le_left (S.covObj c i0) (S.covObj c i1))).map (liftFor X).e0.hom))
                  (castHom (F.res_comp_obj _ le_m _)))
                  (castHom hy10)) := by rw [← hres_comp_e0]
          _ = C10.comp (castHom (F.res_comp_obj _ le_m _).symm)
                (C10.comp ((F.res le_m).map ((F.res (S.meet_le_left (S.covObj c i0) (S.covObj c i1))).map (liftFor X).e0.hom))
                  (C10.comp (castHom (congrArg (F.res le_m).obj (liftFor X).hy))
                    (castHom (F.res_comp_obj (S.meet_le_right (S.covObj c i0) (S.covObj c i1)) le_m _)))) := by
              rw [C10.comp_assoc, castHom_trans, castHom_trans]
          _ = C10.comp (castHom (F.res_comp_obj _ le_m _).symm)
                (C10.comp (C10.comp ((F.res le_m).map ((F.res (S.meet_le_left (S.covObj c i0) (S.covObj c i1))).map (liftFor X).e0.hom))
                  (castHom (congrArg (F.res le_m).obj (liftFor X).hy)))
                  (castHom (F.res_comp_obj (S.meet_le_right (S.covObj c i0) (S.covObj c i1)) le_m _))) := by
              rw [C10.comp_assoc]
          _ = _ := by rw [hlift_m]
      have hpair : C10.comp
          (C10.comp (castHom (F.res_comp_obj (S.meet_le_left (S.covObj c i0) (S.covObj c i1)) le_m _).symm)
            (C10.comp ((F.res le_m).map (X.phi i0 i1).hom)
              (castHom (F.res_comp_obj (S.meet_le_right (S.covObj c i0) (S.covObj c i1)) le_m _))))
          (X.phi i1 i0).hom = C10.id _ := by
        have h1 : C10.comp ((F.res le_m).map (X.phi i0 i1).hom)
            (C10.comp (castHom (F.res_comp_obj (S.meet_le_right (S.covObj c i0) (S.covObj c i1)) le_m _))
              (X.phi i1 i0).hom) =
            castHom (F.res_comp_obj (S.meet_le_left (S.covObj c i0) (S.covObj c i1)) le_m _) := by
          have hc1 : C10.comp
              (castHom ((F.res_comp_obj (S.meet_le_right (S.covObj c i0) (S.covObj c i1)) le_m (X.obj i1)).trans
                (F.res_id_obj m10 ((F.res (S.le_trans le_m (S.meet_le_right (S.covObj c i0) (S.covObj c i1)))).obj (X.obj i1))).symm))
              (castHom (F.res_id_obj m10 ((F.res (S.le_trans le_m (S.meet_le_right (S.covObj c i0) (S.covObj c i1)))).obj (X.obj i1)))) =
              castHom (F.res_comp_obj (S.meet_le_right (S.covObj c i0) (S.covObj c i1)) le_m (X.obj i1)) :=
            castHom_trans _ _
          have hc2 : C10.comp
              (castHom ((F.res_comp_obj (S.meet_le_right (S.covObj c i1) (S.covObj c i0)) (S.le_refl m10) (X.obj i0)).trans
                (F.res_comp_obj (S.meet_le_left (S.covObj c i0) (S.covObj c i1)) le_m (X.obj i0)).symm))
              (castHom (F.res_comp_obj (S.meet_le_left (S.covObj c i0) (S.covObj c i1)) le_m (X.obj i0))) =
              castHom (F.res_id_obj m10 ((F.res (S.meet_le_right (S.covObj c i1) (S.covObj c i0))).obj (X.obj i0))) :=
            castHom_trans _ _
          calc C10.comp ((F.res le_m).map (X.phi i0 i1).hom)
                (C10.comp (castHom (F.res_comp_obj (S.meet_le_right (S.covObj c i0) (S.covObj c i1)) le_m _))
                  (X.phi i1 i0).hom)
              = C10.comp ((F.res le_m).map (X.phi i0 i1).hom)
                  (C10.comp (C10.comp
                    (castHom ((F.res_comp_obj (S.meet_le_right (S.covObj c i0) (S.covObj c i1)) le_m _).trans
                      (F.res_id_obj m10 _).symm))
                    (castHom (F.res_id_obj m10 _)))
                    (X.phi i1 i0).hom) := by rw [hc1]
            _ = C10.comp ((F.res le_m).map (X.phi i0 i1).hom)
                  (C10.comp
                    (castHom ((F.res_comp_obj (S.meet_le_right (S.covObj c i0) (S.covObj c i1)) le_m _).trans
                      (F.res_id_obj m10 _).symm))
                    (C10.comp (castHom (F.res_id_obj m10 _)) (X.phi i1 i0).hom)) := by
                rw [C10.comp_assoc]
            _ = C10.comp ((F.res le_m).map (X.phi i0 i1).hom)
                  (C10.comp
                    (castHom ((F.res_comp_obj (S.meet_le_right (S.covObj c i0) (S.covObj c i1)) le_m _).trans
                      (F.res_id_obj m10 _).symm))
                    (C10.comp ((F.res (S.le_refl m10)).map (X.phi i1 i0).hom)
                      (castHom (F.res_id_obj m10 _)))) := by rw [← hres10]
            _ = C10.comp ((F.res le_m).map (X.phi i0 i1).hom)
                  (C10.comp
                    (castHom ((F.res_comp_obj (S.meet_le_right (S.covObj c i0) (S.covObj c i1)) le_m _).trans
                      (F.res_id_obj m10 _).symm))
                    (C10.comp ((F.res (S.le_refl m10)).map (X.phi i1 i0).hom)
                      (C10.comp
                        (castHom ((F.res_comp_obj _ (S.le_refl m10) _).trans (F.res_comp_obj _ le_m _).symm))
                        (castHom (F.res_comp_obj (S.meet_le_left (S.covObj c i0) (S.covObj c i1)) le_m _))))) := by
                rw [hc2]
            _ = C10.comp
                  (C10.comp (C10.comp ((F.res le_m).map (X.phi i0 i1).hom)
                    (castHom ((F.res_comp_obj _ le_m _).trans (F.res_comp_obj _ (S.le_refl m10) _).symm)))
                    (C10.comp ((F.res (S.le_refl m10)).map (X.phi i1 i0).hom)
                      (castHom ((F.res_comp_obj _ (S.le_refl m10) _).trans (F.res_comp_obj _ le_m _).symm))))
                  (castHom (F.res_comp_obj (S.meet_le_left (S.covObj c i0) (S.covObj c i1)) le_m _)) := by
                rw [← C10.comp_assoc ((F.res (S.le_refl m10)).map (X.phi i1 i0).hom),
                  ← C10.comp_assoc (castHom _), ← C10.comp_assoc ((F.res le_m).map (X.phi i0 i1).hom),
                  ← C10.comp_assoc ((F.res le_m).map (X.phi i0 i1).hom)]
            _ = C10.comp (C10.id _)
                  (castHom (F.res_comp_obj (S.meet_le_left (S.covObj c i0) (S.covObj c i1)) le_m _)) := by
                rw [hbin']
            _ = _ := C10.id_comp _
        rw [C10.comp_assoc, C10.comp_assoc, h1, castHom_comp_symm]
      have hmain : C10.comp
          ((F.res (S.meet_le_right (S.covObj c i1) (S.covObj c i0))).map (liftFor X).e0.hom)
          (C10.comp (castHom hy10) (X.phi i1 i0).hom) = C10.id _ := by
        rw [← C10.comp_assoc, hlift_c, hpair]
      have hsol : C10.comp (castHom hy10) (X.phi i1 i0).hom =
          (F.res (S.meet_le_right (S.covObj c i1) (S.covObj c i0))).map (liftFor X).e0.inv := by
        calc _ = C10.comp (C10.id _) _ := (C10.id_comp _).symm
          _ = C10.comp ((F.res (S.meet_le_right (S.covObj c i1) (S.covObj c i0))).map
                ((F.cat (S.covObj c i0)).comp (liftFor X).e0.inv (liftFor X).e0.hom)) _ := by
              rw [(liftFor X).e0.inv_hom, (F.res _).map_id]
          _ = C10.comp ((F.res (S.meet_le_right (S.covObj c i1) (S.covObj c i0))).map (liftFor X).e0.inv)
                (C10.comp ((F.res (S.meet_le_right (S.covObj c i1) (S.covObj c i0))).map (liftFor X).e0.hom) _) := by
              rw [(F.res _).map_comp, C10.comp_assoc]
          _ = C10.comp ((F.res (S.meet_le_right (S.covObj c i1) (S.covObj c i0))).map (liftFor X).e0.inv)
                (C10.id _) := by rw [hmain]
          _ = _ := C10.comp_id _
      rw [← C10.comp_assoc, castHom_trans, ← hsol, ← C10.comp_assoc, castHom_trans]
    · have hi := (hcov i).2 hbi; have hj := (hcov j).2 hbj; subst hi; subst hj
      dsimp
      rw [X.phi_diag i1, castHom_refl, (F.cat _).comp_id, (F.cat _).id_comp]
  exact ⟨{
    strictFam := fun X => { fam := famObj X, compat := hcompat_obj X }
    splitIso := famIso
    splitCompat := hcompat_mor }⟩

private abbrev swapBinaryCover {S : MeetSite} {u v0 v1 : S.OpenSet} {c : S.Cov u}
    (bc : BinaryCoverData S c v0 v1) : BinaryCoverData S c v1 v0 where
  toBool i := !(bc.toBool i)
  ofBool b := bc.ofBool (!b)
  left_inv i := by simp [bc.left_inv]
  right_inv b := by cases b <;> simp [bc.right_inv]
  obj_false := bc.obj_true
  obj_true := bc.obj_false

private theorem part5_binary_isofib (S : MeetSite) (F : SheafOfCat S)
    (u v0 v1 : S.OpenSet) (c : S.Cov u)
    (hbc : IsBinaryCover S c v0 v1)
    (hfib : IsIsoFibration (F.res (S.meet_le_left v0 v1)) ∨
      IsIsoFibration (F.res (S.meet_le_right v0 v1))) :
    IsJoyalEquiv (nerveMap (descComparison F.toPresheafOfCat u c)) := by
  rcases hbc with ⟨bc⟩
  have hstrict : HasStrictification F u c := by
    rcases hfib with hL | hR
    · rcases hL with ⟨fibL⟩
      exact binary_left_isofib_strict F u v0 v1 c bc fibL
    · rcases hR with ⟨fibR⟩
      let fibR' : IsoFibrationData (F.res (S.meet_le_left v1 v0)) :=
        transportIsoFib F.toPresheafOfCat rfl (meet_comm S v0 v1) _ _ fibR
      exact binary_left_isofib_strict F u v1 v0 c (swapBinaryCover bc) fibR'
  exact (part1_joyal_iff_equiv _ _ _).mpr (strictification_to_equiv F u c hstrict)

/-! ### 7. Part 6a: Counterexample — Constant Sheaf of Groupoids B(Z/2Z) on S^1_4 -/

private inductive PseudoOpen where
  | empty | ptA | ptB | ab | u0 | u1 | top
  deriving DecidableEq

private def pseudoMem (p : Fin 4) (u : PseudoOpen) : Bool :=
  match p.val, u with
  | _, .empty => false
  | 0, .ptA => true | _, .ptA => false
  | 1, .ptB => true | _, .ptB => false
  | 0, .ab => true | 1, .ab => true | _, .ab => false
  | 0, .u0 => true | 1, .u0 => true | 2, .u0 => true | _, .u0 => false
  | 0, .u1 => true | 1, .u1 => true | 3, .u1 => true | _, .u1 => false
  | _, .top => true

private def pseudoLe (u v : PseudoOpen) : Prop :=
  ∀ p : Fin 4, pseudoMem p u = true → pseudoMem p v = true

private def pseudoMeet (u v : PseudoOpen) : PseudoOpen :=
  match u, v with
  | .empty, _ => .empty
  | _, .empty => .empty
  | .top, x => x
  | x, .top => x
  | .ptA, .ptB => .empty
  | .ptB, .ptA => .empty
  | .ptA, _ => .ptA
  | _, .ptA => .ptA
  | .ptB, _ => .ptB
  | _, .ptB => .ptB
  | .ab, _ => .ab
  | _, .ab => .ab
  | .u0, .u0 => .u0
  | .u1, .u1 => .u1
  | .u0, .u1 => .ab
  | .u1, .u0 => .ab

private structure PseudoCov (u : PseudoOpen) where
  mem : PseudoOpen → Bool
  le_mem : ∀ v, mem v = true → pseudoLe v u
  cover : ∀ p : Fin 4, pseudoMem p u = true → ∃ v, mem v = true ∧ pseudoMem p v = true

private abbrev pseudocircleSite : MeetSite where
  OpenSet := PseudoOpen
  le := pseudoLe
  meet := pseudoMeet
  le_refl _ _ h := h
  le_trans h1 h2 p hp := h2 p (h1 p hp)
  le_antisymm {u v} h1 h2 := by
    cases u <;> cases v <;> try rfl
    all_goals first
      | (have := h1 ⟨0, by omega⟩ rfl; contradiction)
      | (have := h1 ⟨1, by omega⟩ rfl; contradiction)
      | (have := h1 ⟨2, by omega⟩ rfl; contradiction)
      | (have := h1 ⟨3, by omega⟩ rfl; contradiction)
      | (have := h2 ⟨0, by omega⟩ rfl; contradiction)
      | (have := h2 ⟨1, by omega⟩ rfl; contradiction)
      | (have := h2 ⟨2, by omega⟩ rfl; contradiction)
      | (have := h2 ⟨3, by omega⟩ rfl; contradiction)
  meet_le_left u v p hp := by
    cases u <;> cases v <;> cases p with | mk pv hpv =>
    match pv with | 0 | 1 | 2 | 3 => simp [pseudoMeet, pseudoMem] at hp ⊢
  meet_le_right u v p hp := by
    cases u <;> cases v <;> cases p with | mk pv hpv =>
    match pv with | 0 | 1 | 2 | 3 => simp [pseudoMeet, pseudoMem] at hp ⊢
  le_meet {w u v} h1 h2 p hp := by
    have hu := h1 p hp
    have hv := h2 p hp
    cases u <;> cases v <;> cases p with | mk pv hpv =>
    match pv with | 0 | 1 | 2 | 3 => simp [pseudoMeet, pseudoMem] at hu hv ⊢
  Cov := PseudoCov
  covIdx c := { v : PseudoOpen // c.mem v = true }
  covObj _ i := i.1
  covLe c i := c.le_mem i.1 i.2

private abbrev bz2Hom : PseudoOpen → Type
  | .empty => Unit
  | .ab => Bool × Bool
  | _ => Bool

private abbrev bz2Id : (u : PseudoOpen) → bz2Hom u
  | .empty => ()
  | .ab => (false, false)
  | .ptA | .ptB | .u0 | .u1 | .top => false

private abbrev bz2Comp : {u : PseudoOpen} → bz2Hom u → bz2Hom u → bz2Hom u
  | .empty, _, _ => ()
  | .ab, a, b => (xor a.1 b.1, xor a.2 b.2)
  | .ptA, a, b | .ptB, a, b | .u0, a, b | .u1, a, b | .top, a, b => xor a b

private abbrev bz2CatOf (u : PseudoOpen) : SmallCat where
  Obj := Unit
  Hom _ _ := bz2Hom u
  id _ := bz2Id u
  comp a b := bz2Comp a b
  id_comp a := by
    cases u
    · cases a; rfl
    · cases a <;> rfl
    · cases a <;> rfl
    · cases a with | mk a1 a2 => cases a1 <;> cases a2 <;> rfl
    · cases a <;> rfl
    · cases a <;> rfl
    · cases a <;> rfl
  comp_id a := by
    cases u
    · cases a; rfl
    · cases a <;> rfl
    · cases a <;> rfl
    · cases a with | mk a1 a2 => cases a1 <;> cases a2 <;> rfl
    · cases a <;> rfl
    · cases a <;> rfl
    · cases a <;> rfl
  comp_assoc a b c := by
    cases u
    · rfl
    · cases a <;> cases b <;> cases c <;> rfl
    · cases a <;> cases b <;> cases c <;> rfl
    · cases a with | mk a1 a2 =>
      cases b with | mk b1 b2 =>
      cases c with | mk c1 c2 =>
      cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
    · cases a <;> cases b <;> cases c <;> rfl
    · cases a <;> cases b <;> cases c <;> rfl
    · cases a <;> cases b <;> cases c <;> rfl

private abbrev bz2MorMap {u v : PseudoOpen} (h : pseudoLe v u) : bz2Hom u → bz2Hom v :=
  match u, v with
  | _, .empty => fun _ => ()
  | .empty, .ptA => fun _ => False.elim (Bool.noConfusion (h ⟨0, by omega⟩ rfl))
  | .empty, .ptB => fun _ => False.elim (Bool.noConfusion (h ⟨1, by omega⟩ rfl))
  | .empty, .ab => fun _ => False.elim (Bool.noConfusion (h ⟨0, by omega⟩ rfl))
  | .empty, .u0 => fun _ => False.elim (Bool.noConfusion (h ⟨0, by omega⟩ rfl))
  | .empty, .u1 => fun _ => False.elim (Bool.noConfusion (h ⟨0, by omega⟩ rfl))
  | .empty, .top => fun _ => False.elim (Bool.noConfusion (h ⟨0, by omega⟩ rfl))
  | .ab, .ptA => fun p => p.1
  | .ab, .ptB => fun p => p.2
  | .ab, .ab => fun p => p
  | .ab, .u0 => fun _ => False.elim (Bool.noConfusion (h ⟨2, by omega⟩ rfl))
  | .ab, .u1 => fun _ => False.elim (Bool.noConfusion (h ⟨3, by omega⟩ rfl))
  | .ab, .top => fun _ => False.elim (Bool.noConfusion (h ⟨2, by omega⟩ rfl))
  | .ptA, .ab => fun _ => False.elim (Bool.noConfusion (h ⟨1, by omega⟩ rfl))
  | .ptB, .ab => fun _ => False.elim (Bool.noConfusion (h ⟨0, by omega⟩ rfl))
  | .u0, .ab => fun b => (b, b)
  | .u1, .ab => fun b => (b, b)
  | .top, .ab => fun b => (b, b)
  | .ptA, .ptA | .ptA, .ptB | .ptA, .u0 | .ptA, .u1 | .ptA, .top
  | .ptB, .ptA | .ptB, .ptB | .ptB, .u0 | .ptB, .u1 | .ptB, .top
  | .u0, .ptA | .u0, .ptB | .u0, .u0 | .u0, .u1 | .u0, .top
  | .u1, .ptA | .u1, .ptB | .u1, .u0 | .u1, .u1 | .u1, .top
  | .top, .ptA | .top, .ptB | .top, .u0 | .top, .u1 | .top, .top => fun b => b

private abbrev bz2Presheaf : PresheafOfCat pseudocircleSite where
  cat := bz2CatOf
  res {u v} h :=
    { obj := fun _ => ()
      map := fun f => bz2MorMap h f
      map_id := fun _ => by
        cases u <;> cases v <;>
          (first
            | rfl
            | exact False.elim (Bool.noConfusion (h ⟨0, by omega⟩ rfl))
            | exact False.elim (Bool.noConfusion (h ⟨1, by omega⟩ rfl))
            | exact False.elim (Bool.noConfusion (h ⟨2, by omega⟩ rfl))
            | exact False.elim (Bool.noConfusion (h ⟨3, by omega⟩ rfl)))
      map_comp := fun _ _ => by
        cases u <;> cases v <;>
          (first
            | rfl
            | exact False.elim (Bool.noConfusion (h ⟨0, by omega⟩ rfl))
            | exact False.elim (Bool.noConfusion (h ⟨1, by omega⟩ rfl))
            | exact False.elim (Bool.noConfusion (h ⟨2, by omega⟩ rfl))
            | exact False.elim (Bool.noConfusion (h ⟨3, by omega⟩ rfl))) }
  res_id_obj _ x := by cases x; rfl
  res_id_map := fun u {_ _} f => by
    have hid : bz2MorMap (pseudocircleSite.le_refl u) f = f := by cases u <;> rfl
    rw [castHom_refl, (bz2CatOf u).comp_id, (bz2CatOf u).id_comp]
    exact hid
  res_comp_obj _ _ _ := rfl
  res_comp_map := fun {u v w} h1 h2 {_ _} f => by
    have hcomp : bz2MorMap h2 (bz2MorMap h1 f) = bz2MorMap (pseudocircleSite.le_trans h2 h1) f := by
      cases u <;> cases v <;> cases w <;>
        (first
          | rfl
          | exact False.elim (Bool.noConfusion (h1 ⟨0, by omega⟩ rfl))
          | exact False.elim (Bool.noConfusion (h1 ⟨1, by omega⟩ rfl))
          | exact False.elim (Bool.noConfusion (h1 ⟨2, by omega⟩ rfl))
          | exact False.elim (Bool.noConfusion (h1 ⟨3, by omega⟩ rfl))
          | exact False.elim (Bool.noConfusion (h2 ⟨0, by omega⟩ rfl))
          | exact False.elim (Bool.noConfusion (h2 ⟨1, by omega⟩ rfl))
          | exact False.elim (Bool.noConfusion (h2 ⟨2, by omega⟩ rfl))
          | exact False.elim (Bool.noConfusion (h2 ⟨3, by omega⟩ rfl)))
    rw [castHom_refl, (bz2CatOf w).comp_id, (bz2CatOf w).id_comp]
    exact hcomp

private def bz2ValAtPt {v : PseudoOpen} (p : Fin 4) (hp : pseudoMem p v = true)
    (m : TotalMor (bz2CatOf v)) : Bool :=
  match v with
  | .empty => False.elim (Bool.noConfusion hp)
  | .ab => match p.val with
    | 0 => m.mor.1
    | _ => m.mor.2
  | .ptA | .ptB | .u0 | .u1 | .top => m.mor

private theorem bz2ValAtPt_res {u v : PseudoOpen} (h : pseudoLe v u)
    (p : Fin 4) (hp : pseudoMem p v = true) (m : TotalMor (bz2CatOf u)) :
    bz2ValAtPt p hp ((morPresheaf bz2Presheaf).res h m) =
    bz2ValAtPt p (h p hp) m := by
  cases m with | mk s t f =>
  cases s; cases t
  cases u <;> cases v <;> cases p with | mk pv hpv =>
  match pv with
  | 0 | 1 | 2 | 3 =>
    first
    | rfl
    | exact False.elim (Bool.noConfusion hp)
    | exact False.elim (Bool.noConfusion (h ⟨0, by omega⟩ rfl))
    | exact False.elim (Bool.noConfusion (h ⟨1, by omega⟩ rfl))
    | exact False.elim (Bool.noConfusion (h ⟨2, by omega⟩ rfl))
    | exact False.elim (Bool.noConfusion (h ⟨3, by omega⟩ rfl))

private def bz2_cov_find {u : PseudoOpen} (c : PseudoCov u)
    (p : Fin 4) (hp : pseudoMem p u = true) :
    { i : pseudocircleSite.covIdx c // pseudoMem p i.1 = true } := by
  by_cases h0 : c.mem .ptA = true ∧ pseudoMem p .ptA = true
  · exact ⟨⟨.ptA, h0.1⟩, h0.2⟩
  by_cases h1 : c.mem .ptB = true ∧ pseudoMem p .ptB = true
  · exact ⟨⟨.ptB, h1.1⟩, h1.2⟩
  by_cases h2 : c.mem .ab = true ∧ pseudoMem p .ab = true
  · exact ⟨⟨.ab, h2.1⟩, h2.2⟩
  by_cases h3 : c.mem .u0 = true ∧ pseudoMem p .u0 = true
  · exact ⟨⟨.u0, h3.1⟩, h3.2⟩
  by_cases h4 : c.mem .u1 = true ∧ pseudoMem p .u1 = true
  · exact ⟨⟨.u1, h4.1⟩, h4.2⟩
  by_cases h5 : c.mem .top = true ∧ pseudoMem p .top = true
  · exact ⟨⟨.top, h5.1⟩, h5.2⟩
  exfalso
  obtain ⟨v, hv1, hv2⟩ := c.cover p hp
  cases v
  · exact Bool.noConfusion hv2
  · exact h0 ⟨hv1, hv2⟩
  · exact h1 ⟨hv1, hv2⟩
  · exact h2 ⟨hv1, hv2⟩
  · exact h3 ⟨hv1, hv2⟩
  · exact h4 ⟨hv1, hv2⟩
  · exact h5 ⟨hv1, hv2⟩

private theorem bz2_matching_pt_agree {u : PseudoOpen} (c : PseudoCov u)
    (m : MatchingFamily (morPresheaf bz2Presheaf) c)
    (i j : pseudocircleSite.covIdx c) (p : Fin 4)
    (hi : pseudoMem p i.1 = true) (hj : pseudoMem p j.1 = true) :
    bz2ValAtPt p hi (m.fam i) = bz2ValAtPt p hj (m.fam j) := by
  have hij : pseudoMem p (pseudoMeet i.1 j.1) = true := by
    cases hi1 : i.1 <;> cases hj1 : j.1 <;> rw [hi1] at hi <;> rw [hj1] at hj <;>
    cases p with | mk pv hpv =>
    match pv with | 0 | 1 | 2 | 3 => simp [pseudoMeet, pseudoMem] at hi hj ⊢
  have hL := bz2ValAtPt_res (pseudocircleSite.meet_le_left i.1 j.1) p hij (m.fam i)
  have hR := bz2ValAtPt_res (pseudocircleSite.meet_le_right i.1 j.1) p hij (m.fam j)
  have hcompat := congrArg (bz2ValAtPt p hij) (m.compat i j)
  exact hL.symm.trans (hcompat.trans hR)

private theorem bz2_connected_const {v : PseudoOpen} (m : TotalMor (bz2CatOf v))
    (p q : Fin 4) (hp : pseudoMem p v = true) (hq : pseudoMem q v = true)
    (hconn : v ≠ .ab) :
    bz2ValAtPt p hp m = bz2ValAtPt q hq m := by
  cases v
  · exact False.elim (Bool.noConfusion hp)
  · rfl
  · rfl
  · exact False.elim (hconn rfl)
  · rfl
  · rfl
  · rfl

private theorem bz2_totalMor_ext {v : PseudoOpen} (x y : TotalMor (bz2CatOf v))
    (h : ∀ (p : Fin 4) (hp : pseudoMem p v = true), bz2ValAtPt p hp x = bz2ValAtPt p hp y) :
    x = y := by
  cases x with | mk sx tx fx =>
  cases y with | mk sy ty fy =>
  cases sx; cases tx; cases sy; cases ty
  cases v
  · cases fx; cases fy; rfl
  · have := h ⟨0, by omega⟩ rfl; dsimp [bz2ValAtPt] at this; rw [this]
  · have := h ⟨1, by omega⟩ rfl; dsimp [bz2ValAtPt] at this; rw [this]
  · have h0 := h ⟨0, by omega⟩ rfl
    have h1 := h ⟨1, by omega⟩ rfl
    dsimp [bz2ValAtPt] at h0 h1
    cases fx; cases fy; simp at h0 h1; rw [h0, h1]
  · have := h ⟨0, by omega⟩ rfl; dsimp [bz2ValAtPt] at this; rw [this]
  · have := h ⟨0, by omega⟩ rfl; dsimp [bz2ValAtPt] at this; rw [this]
  · have := h ⟨0, by omega⟩ rfl; dsimp [bz2ValAtPt] at this; rw [this]

private theorem bz2_cover_conn_same {u : PseudoOpen} (c : PseudoCov u)
    (m : MatchingFamily (morPresheaf bz2Presheaf) c)
    (hconn : u ≠ .ab) (p q : Fin 4)
    (hp : pseudoMem p u = true) (hq : pseudoMem q u = true)
    (i j : pseudocircleSite.covIdx c)
    (hi : pseudoMem p i.1 = true) (hj : pseudoMem q j.1 = true) :
    bz2ValAtPt p hi (m.fam i) = bz2ValAtPt q hj (m.fam j) := by
  cases u
  · exact False.elim (Bool.noConfusion hp)
  · have hp0 : p = ⟨0, by omega⟩ := by
      cases p with | mk pv hpv => match pv with | 0 => rfl | 1 | 2 | 3 => simp [pseudoMem] at hp
    have hq0 : q = ⟨0, by omega⟩ := by
      cases q with | mk qv hqv => match qv with | 0 => rfl | 1 | 2 | 3 => simp [pseudoMem] at hq
    subst hp0; subst hq0
    exact bz2_matching_pt_agree c m i j ⟨0, by omega⟩ hi hj
  · have hp1 : p = ⟨1, by omega⟩ := by
      cases p with | mk pv hpv => match pv with | 1 => rfl | 0 | 2 | 3 => simp [pseudoMem] at hp
    have hq1 : q = ⟨1, by omega⟩ := by
      cases q with | mk qv hqv => match qv with | 1 => rfl | 0 | 2 | 3 => simp [pseudoMem] at hq
    subst hp1; subst hq1
    exact bz2_matching_pt_agree c m i j ⟨1, by omega⟩ hi hj
  · exact False.elim (hconn rfl)
  · let k := bz2_cov_find c ⟨2, by omega⟩ rfl
    have hk_u0 : k.1.1 = .u0 := by
      have hle := c.le_mem k.1.1 k.1.2
      have hk2 := k.2
      cases hv : k.1.1 with
      | empty => rw [hv] at hk2; exact Bool.noConfusion hk2
      | ptA => rw [hv] at hk2; exact Bool.noConfusion hk2
      | ptB => rw [hv] at hk2; exact Bool.noConfusion hk2
      | ab => rw [hv] at hk2; exact Bool.noConfusion hk2
      | u0 => rfl
      | u1 => rw [hv] at hk2; exact Bool.noConfusion hk2
      | top => rw [hv] at hle; exact False.elim (Bool.noConfusion (hle ⟨3, by omega⟩ rfl))
    have hkp : pseudoMem p k.1.1 = true := by rw [hk_u0]; exact hp
    have hkq : pseudoMem q k.1.1 = true := by rw [hk_u0]; exact hq
    have hk_ne : k.1.1 ≠ .ab := by rw [hk_u0]; decide
    calc bz2ValAtPt p hi (m.fam i)
        = bz2ValAtPt p hkp (m.fam k.1) := bz2_matching_pt_agree c m i k.1 p hi hkp
      _ = bz2ValAtPt q hkq (m.fam k.1) := bz2_connected_const (m.fam k.1) p q hkp hkq hk_ne
      _ = bz2ValAtPt q hj (m.fam j) := bz2_matching_pt_agree c m k.1 j q hkq hj
  · let k := bz2_cov_find c ⟨3, by omega⟩ rfl
    have hk_u1 : k.1.1 = .u1 := by
      have hle := c.le_mem k.1.1 k.1.2
      have hk3 := k.2
      cases hv : k.1.1 with
      | empty => rw [hv] at hk3; exact Bool.noConfusion hk3
      | ptA => rw [hv] at hk3; exact Bool.noConfusion hk3
      | ptB => rw [hv] at hk3; exact Bool.noConfusion hk3
      | ab => rw [hv] at hk3; exact Bool.noConfusion hk3
      | u0 => rw [hv] at hk3; exact Bool.noConfusion hk3
      | u1 => rfl
      | top => rw [hv] at hle; exact False.elim (Bool.noConfusion (hle ⟨2, by omega⟩ rfl))
    have hkp : pseudoMem p k.1.1 = true := by rw [hk_u1]; exact hp
    have hkq : pseudoMem q k.1.1 = true := by rw [hk_u1]; exact hq
    have hk_ne : k.1.1 ≠ .ab := by rw [hk_u1]; decide
    calc bz2ValAtPt p hi (m.fam i)
        = bz2ValAtPt p hkp (m.fam k.1) := bz2_matching_pt_agree c m i k.1 p hi hkp
      _ = bz2ValAtPt q hkq (m.fam k.1) := bz2_connected_const (m.fam k.1) p q hkp hkq hk_ne
      _ = bz2ValAtPt q hj (m.fam j) := bz2_matching_pt_agree c m k.1 j q hkq hj
  · let k2 := bz2_cov_find c ⟨2, by omega⟩ rfl
    let k3 := bz2_cov_find c ⟨3, by omega⟩ rfl
    have hk2_ne : k2.1.1 ≠ .ab := by
      have hk2 := k2.2; intro h; rw [h] at hk2; exact Bool.noConfusion hk2
    have hk3_ne : k3.1.1 ≠ .ab := by
      have hk3 := k3.2; intro h; rw [h] at hk3; exact Bool.noConfusion hk3
    have hk2_0 : pseudoMem ⟨0, by omega⟩ k2.1.1 = true := by
      have hk2 := k2.2; cases hv : k2.1.1 <;> rw [hv] at hk2 <;> simp [pseudoMem] at hk2 ⊢
    have hk2_1 : pseudoMem ⟨1, by omega⟩ k2.1.1 = true := by
      have hk2 := k2.2; cases hv : k2.1.1 <;> rw [hv] at hk2 <;> simp [pseudoMem] at hk2 ⊢
    have hk3_0 : pseudoMem ⟨0, by omega⟩ k3.1.1 = true := by
      have hk3 := k3.2; cases hv : k3.1.1 <;> rw [hv] at hk3 <;> simp [pseudoMem] at hk3 ⊢
    have h23 : bz2ValAtPt ⟨0, by omega⟩ hk2_0 (m.fam k2.1) =
        bz2ValAtPt ⟨0, by omega⟩ hk3_0 (m.fam k3.1) :=
      bz2_matching_pt_agree c m k2.1 k3.1 ⟨0, by omega⟩ hk2_0 hk3_0
    have hval : ∀ (r : Fin 4) (hr : pseudoMem r .top = true) (l : pseudocircleSite.covIdx c)
        (hl : pseudoMem r l.1 = true),
        bz2ValAtPt r hl (m.fam l) = bz2ValAtPt ⟨0, by omega⟩ hk2_0 (m.fam k2.1) := by
      intro r _ l hl
      cases r with | mk rv hrv =>
      match rv with
      | 0 => exact bz2_matching_pt_agree c m l k2.1 ⟨0, by omega⟩ hl hk2_0
      | 1 =>
        exact (bz2_matching_pt_agree c m l k2.1 ⟨1, by omega⟩ hl hk2_1).trans
          (bz2_connected_const (m.fam k2.1) ⟨1, by omega⟩ ⟨0, by omega⟩ hk2_1 hk2_0 hk2_ne)
      | 2 =>
        exact (bz2_matching_pt_agree c m l k2.1 ⟨2, by omega⟩ hl k2.2).trans
          (bz2_connected_const (m.fam k2.1) ⟨2, by omega⟩ ⟨0, by omega⟩ k2.2 hk2_0 hk2_ne)
      | 3 =>
        exact (bz2_matching_pt_agree c m l k3.1 ⟨3, by omega⟩ hl k3.2).trans
          ((bz2_connected_const (m.fam k3.1) ⟨3, by omega⟩ ⟨0, by omega⟩ k3.2 hk3_0 hk3_ne).trans
            h23.symm)
    exact (hval p hp i hi).trans (hval q hq j hj).symm

private def bz2MorGlue {u : PseudoOpen} (c : PseudoCov u)
    (m : MatchingFamily (morPresheaf bz2Presheaf) c) : TotalMor (bz2CatOf u) :=
  match u with
  | .empty => TotalMor.mk () () ()
  | .ptA =>
    let k := bz2_cov_find c ⟨0, by omega⟩ rfl
    TotalMor.mk () () (bz2ValAtPt ⟨0, by omega⟩ k.2 (m.fam k.1))
  | .ptB =>
    let k := bz2_cov_find c ⟨1, by omega⟩ rfl
    TotalMor.mk () () (bz2ValAtPt ⟨1, by omega⟩ k.2 (m.fam k.1))
  | .ab =>
    let k0 := bz2_cov_find c ⟨0, by omega⟩ rfl
    let k1 := bz2_cov_find c ⟨1, by omega⟩ rfl
    TotalMor.mk () () (bz2ValAtPt ⟨0, by omega⟩ k0.2 (m.fam k0.1),
      bz2ValAtPt ⟨1, by omega⟩ k1.2 (m.fam k1.1))
  | .u0 =>
    let k := bz2_cov_find c ⟨0, by omega⟩ rfl
    TotalMor.mk () () (bz2ValAtPt ⟨0, by omega⟩ k.2 (m.fam k.1))
  | .u1 =>
    let k := bz2_cov_find c ⟨0, by omega⟩ rfl
    TotalMor.mk () () (bz2ValAtPt ⟨0, by omega⟩ k.2 (m.fam k.1))
  | .top =>
    let k := bz2_cov_find c ⟨0, by omega⟩ rfl
    TotalMor.mk () () (bz2ValAtPt ⟨0, by omega⟩ k.2 (m.fam k.1))

private abbrev constBZ2Sheaf : SheafOfCat pseudocircleSite where
  toPresheafOfCat := bz2Presheaf
  objSheaf :=
    { glue := fun _ _ => ()
      glue_res := fun _ m i => by cases m.fam i; rfl
      glue_unique := fun _ x y _ => by cases x; cases y; rfl }
  morSheaf :=
    { glue := fun {u} c m => bz2MorGlue c m
      glue_res := fun {u} c m i => by
        apply bz2_totalMor_ext
        intro p hp
        have hres := bz2ValAtPt_res (c.le_mem i.1 i.2) p hp (bz2MorGlue c m)
        refine hres.trans ?_
        cases u
        · exact False.elim (Bool.noConfusion (c.le_mem i.1 i.2 p hp))
        · exact bz2_cover_conn_same c m (by decide) ⟨0, by omega⟩ p rfl (c.le_mem i.1 i.2 p hp)
            (bz2_cov_find c ⟨0, by omega⟩ rfl).1 i (bz2_cov_find c ⟨0, by omega⟩ rfl).2 hp
        · exact bz2_cover_conn_same c m (by decide) ⟨1, by omega⟩ p rfl (c.le_mem i.1 i.2 p hp)
            (bz2_cov_find c ⟨1, by omega⟩ rfl).1 i (bz2_cov_find c ⟨1, by omega⟩ rfl).2 hp
        · have hpab := c.le_mem i.1 i.2 p hp
          cases p with | mk pv hpv =>
          match pv with
          | 0 => exact bz2_matching_pt_agree c m (bz2_cov_find c ⟨0, by omega⟩ rfl).1 i
                  ⟨0, by omega⟩ (bz2_cov_find c ⟨0, by omega⟩ rfl).2 hp
          | 1 => exact bz2_matching_pt_agree c m (bz2_cov_find c ⟨1, by omega⟩ rfl).1 i
                  ⟨1, by omega⟩ (bz2_cov_find c ⟨1, by omega⟩ rfl).2 hp
          | 2 | 3 => exact False.elim (Bool.noConfusion hpab)
        · exact bz2_cover_conn_same c m (by decide) ⟨0, by omega⟩ p rfl (c.le_mem i.1 i.2 p hp)
            (bz2_cov_find c ⟨0, by omega⟩ rfl).1 i (bz2_cov_find c ⟨0, by omega⟩ rfl).2 hp
        · exact bz2_cover_conn_same c m (by decide) ⟨0, by omega⟩ p rfl (c.le_mem i.1 i.2 p hp)
            (bz2_cov_find c ⟨0, by omega⟩ rfl).1 i (bz2_cov_find c ⟨0, by omega⟩ rfl).2 hp
        · exact bz2_cover_conn_same c m (by decide) ⟨0, by omega⟩ p rfl (c.le_mem i.1 i.2 p hp)
            (bz2_cov_find c ⟨0, by omega⟩ rfl).1 i (bz2_cov_find c ⟨0, by omega⟩ rfl).2 hp
      glue_unique := fun {u} c x y h => by
        apply bz2_totalMor_ext
        intro p hp
        let k := bz2_cov_find c p hp
        have hx := bz2ValAtPt_res (c.le_mem k.1.1 k.1.2) p k.2 x
        have hy := bz2ValAtPt_res (c.le_mem k.1.1 k.1.2) p k.2 y
        have hxy := congrArg (bz2ValAtPt p k.2) (h k.1)
        exact hx.symm.trans (hxy.trans hy) }

private def pseudoTwoArcCov : PseudoCov .top where
  mem v := (v == .u0) || (v == .u1)
  le_mem _ _ p _ := by cases p with | mk pv hpv => match pv with | 0 | 1 | 2 | 3 => rfl
  cover p _ := by
    cases p with | mk pv hpv =>
    match pv with
    | 0 => exact ⟨.u0, rfl, rfl⟩
    | 1 => exact ⟨.u0, rfl, rfl⟩
    | 2 => exact ⟨.u0, rfl, rfl⟩
    | 3 => exact ⟨.u1, rfl, rfl⟩

private abbrev twistedBZ2Desc : DescObj constBZ2Sheaf.toPresheafOfCat pseudoTwoArcCov where
  obj _ := ()
  phi
    | ⟨.u0, _⟩, ⟨.u0, _⟩ => { hom := false, inv := false, hom_inv := rfl, inv_hom := rfl }
    | ⟨.u1, _⟩, ⟨.u1, _⟩ => { hom := false, inv := false, hom_inv := rfl, inv_hom := rfl }
    | ⟨.u0, _⟩, ⟨.u1, _⟩ => { hom := (false, true), inv := (false, true), hom_inv := rfl, inv_hom := rfl }
    | ⟨.u1, _⟩, ⟨.u0, _⟩ => { hom := (false, true), inv := (false, true), hom_inv := rfl, inv_hom := rfl }
    | ⟨.empty, h⟩, _ => False.elim (Bool.noConfusion h)
    | ⟨.ptA, h⟩, _ => False.elim (Bool.noConfusion h)
    | ⟨.ptB, h⟩, _ => False.elim (Bool.noConfusion h)
    | ⟨.ab, h⟩, _ => False.elim (Bool.noConfusion h)
    | ⟨.top, h⟩, _ => False.elim (Bool.noConfusion h)
    | _, ⟨.empty, h⟩ => False.elim (Bool.noConfusion h)
    | _, ⟨.ptA, h⟩ => False.elim (Bool.noConfusion h)
    | _, ⟨.ptB, h⟩ => False.elim (Bool.noConfusion h)
    | _, ⟨.ab, h⟩ => False.elim (Bool.noConfusion h)
    | _, ⟨.top, h⟩ => False.elim (Bool.noConfusion h)
  phi_diag
    | ⟨.u0, _⟩ => rfl
    | ⟨.u1, _⟩ => rfl
    | ⟨.empty, h⟩ => False.elim (Bool.noConfusion h)
    | ⟨.ptA, h⟩ => False.elim (Bool.noConfusion h)
    | ⟨.ptB, h⟩ => False.elim (Bool.noConfusion h)
    | ⟨.ab, h⟩ => False.elim (Bool.noConfusion h)
    | ⟨.top, h⟩ => False.elim (Bool.noConfusion h)
  phi_cocycle i j k := by
    cases i with | mk iv hiv =>
    cases j with | mk jv hjv =>
    cases k with | mk kv hkv =>
    cases iv <;> try exact False.elim (Bool.noConfusion hiv)
    all_goals cases jv <;> try exact False.elim (Bool.noConfusion hjv)
    all_goals cases kv <;> try exact False.elim (Bool.noConfusion hkv)
    all_goals rfl

private theorem part6a_groupoid_counterexample :
    ∃ (S : MeetSite) (F : SheafOfCat S),
      (∀ u : S.OpenSet, IsGroupoid (F.cat u)) ∧ ¬ SatisfiesHomotopyDescent F := by
  refine ⟨pseudocircleSite, constBZ2Sheaf, ?_, ?_⟩
  · intro u x y f
    cases u
    · cases f; exact ⟨(), rfl, rfl⟩
    · exact ⟨f, by cases f <;> rfl, by cases f <;> rfl⟩
    · exact ⟨f, by cases f <;> rfl, by cases f <;> rfl⟩
    · cases f with | mk a b =>
      exact ⟨(a, b), by cases a <;> cases b <;> rfl, by cases a <;> cases b <;> rfl⟩
    · exact ⟨f, by cases f <;> rfl, by cases f <;> rfl⟩
    · exact ⟨f, by cases f <;> rfl, by cases f <;> rfl⟩
    · exact ⟨f, by cases f <;> rfl, by cases f <;> rfl⟩
  · intro hd
    have hstrict := (part3_descent_iff_strict pseudocircleSite constBZ2Sheaf).mp hd
      .top pseudoTwoArcCov
    rcases hstrict with ⟨sd⟩
    let i0 : pseudocircleSite.covIdx pseudoTwoArcCov := ⟨.u0, rfl⟩
    let i1 : pseudocircleSite.covIdx pseudoTwoArcCov := ⟨.u1, rfl⟩
    have hc := sd.splitCompat twistedBZ2Desc i0 i1
    dsimp [twistedBZ2Desc, constBZ2Sheaf, bz2Presheaf, bz2MorMap, bz2CatOf, bz2Comp,
      pseudocircleSite, pseudoMeet] at hc
    let a0 : Bool := (sd.splitIso twistedBZ2Desc i0).hom
    let a1 : Bool := (sd.splitIso twistedBZ2Desc i1).hom
    have heq : (xor a0 false, xor a0 true) = (xor false a1, xor false a1) := hc
    have hfst := congrArg Prod.fst heq
    have hsnd := congrArg Prod.snd heq
    simp at hfst hsnd
    have hcontra : a1 = !a1 := hfst.symm.trans hsnd
    cases ha1 : a1 <;> rw [ha1] at hcontra <;> exact Bool.noConfusion hcontra

/-! ### 8. Part 6b: Non-Gaunt, Non-Isofibration Sheaf Satisfying Homotopy Descent on I_3 -/

private inductive IntervalOpen where
  | empty | mid | left | right | top
  deriving DecidableEq

private def intervalMem (p : Fin 3) (u : IntervalOpen) : Bool :=
  match p.val, u with
  | _, .empty => false
  | 1, .mid => true | _, .mid => false
  | 0, .left => true | 1, .left => true | _, .left => false
  | 1, .right => true | 2, .right => true | _, .right => false
  | _, .top => true

private def intervalLe (u v : IntervalOpen) : Prop :=
  ∀ p : Fin 3, intervalMem p u = true → intervalMem p v = true

private def intervalMeet (u v : IntervalOpen) : IntervalOpen :=
  match u, v with
  | .empty, _ => .empty
  | _, .empty => .empty
  | .top, x => x
  | x, .top => x
  | .mid, _ => .mid
  | _, .mid => .mid
  | .left, .left => .left
  | .right, .right => .right
  | .left, .right => .mid
  | .right, .left => .mid

private structure IntervalCov (u : IntervalOpen) where
  mem : IntervalOpen → Bool
  le_mem : ∀ v, mem v = true → intervalLe v u
  cover : ∀ p : Fin 3, intervalMem p u = true → ∃ v, mem v = true ∧ intervalMem p v = true

private abbrev intervalSite : MeetSite where
  OpenSet := IntervalOpen
  le := intervalLe
  meet := intervalMeet
  le_refl _ _ h := h
  le_trans h1 h2 p hp := h2 p (h1 p hp)
  le_antisymm {u v} h1 h2 := by
    cases u <;> cases v <;> try rfl
    all_goals first
      | (have := h1 ⟨0, by omega⟩ rfl; contradiction)
      | (have := h1 ⟨1, by omega⟩ rfl; contradiction)
      | (have := h1 ⟨2, by omega⟩ rfl; contradiction)
      | (have := h2 ⟨0, by omega⟩ rfl; contradiction)
      | (have := h2 ⟨1, by omega⟩ rfl; contradiction)
      | (have := h2 ⟨2, by omega⟩ rfl; contradiction)
  meet_le_left u v p hp := by
    cases u <;> cases v <;> cases p with | mk pv hpv =>
    match pv with | 0 | 1 | 2 => simp [intervalMeet, intervalMem] at hp ⊢
  meet_le_right u v p hp := by
    cases u <;> cases v <;> cases p with | mk pv hpv =>
    match pv with | 0 | 1 | 2 => simp [intervalMeet, intervalMem] at hp ⊢
  le_meet {w u v} h1 h2 p hp := by
    have hu := h1 p hp
    have hv := h2 p hp
    cases u <;> cases v <;> cases p with | mk pv hpv =>
    match pv with | 0 | 1 | 2 => simp [intervalMeet, intervalMem] at hu hv ⊢
  Cov := IntervalCov
  covIdx c := { v : IntervalOpen // c.mem v = true }
  covObj _ i := i.1
  covLe c i := c.le_mem i.1 i.2

private abbrev unitCat : SmallCat where
  Obj := Unit
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

private abbrev intCatOf : IntervalOpen → SmallCat
  | .mid => walkingIsoCat
  | _ => unitCat

private abbrev intObjMap {u v : IntervalOpen} (h : intervalLe v u) :
    (intCatOf u).Obj → (intCatOf v).Obj :=
  match u, v with
  | .mid, .mid => fun b => b
  | .mid, .empty => fun _ => ()
  | .mid, .left => fun _ => False.elim (Bool.noConfusion (h ⟨0, by omega⟩ rfl))
  | .mid, .right => fun _ => False.elim (Bool.noConfusion (h ⟨2, by omega⟩ rfl))
  | .mid, .top => fun _ => False.elim (Bool.noConfusion (h ⟨0, by omega⟩ rfl))
  | .empty, .mid => fun _ => False.elim (Bool.noConfusion (h ⟨1, by omega⟩ rfl))
  | .left, .mid => fun _ => false
  | .right, .mid => fun _ => false
  | .top, .mid => fun _ => false
  | .empty, .empty | .empty, .left | .empty, .right | .empty, .top
  | .left, .empty | .left, .left | .left, .right | .left, .top
  | .right, .empty | .right, .left | .right, .right | .right, .top
  | .top, .empty | .top, .left | .top, .right | .top, .top => fun _ => ()

private theorem intHom_eq {v : IntervalOpen} {x y : (intCatOf v).Obj}
    (f g : (intCatOf v).Hom x y) : f = g := by
  cases v <;> cases f <;> cases g <;> rfl

private abbrev intPresheaf : PresheafOfCat intervalSite where
  cat := intCatOf
  res {u v} h :=
    { obj := intObjMap h
      map := fun _ => by cases v <;> exact ()
      map_id := fun _ => by cases v <;> rfl
      map_comp := fun _ _ => by cases v <;> rfl }
  res_id_obj u x := by cases u <;> cases x <;> rfl
  res_id_map := fun _ {_ _} _ => intHom_eq _ _
  res_comp_obj {u v w} h1 h2 _ := by
    cases u <;> cases v <;> cases w <;>
      (first
        | rfl
        | exact False.elim (Bool.noConfusion (h1 ⟨0, by omega⟩ rfl))
        | exact False.elim (Bool.noConfusion (h1 ⟨1, by omega⟩ rfl))
        | exact False.elim (Bool.noConfusion (h1 ⟨2, by omega⟩ rfl))
        | exact False.elim (Bool.noConfusion (h2 ⟨0, by omega⟩ rfl))
        | exact False.elim (Bool.noConfusion (h2 ⟨1, by omega⟩ rfl)))
  res_comp_map := fun {_ _ _} _ _ {_ _} _ => intHom_eq _ _

private theorem int_cov_mid_has_mid (c : IntervalCov .mid) : c.mem .mid = true := by
  obtain ⟨v, hv1, hv2⟩ := c.cover ⟨1, by omega⟩ rfl
  have hle := c.le_mem v hv1
  cases v
  · exact Bool.noConfusion hv2
  · exact hv1
  · exact False.elim (Bool.noConfusion (hle ⟨0, by omega⟩ rfl))
  · exact False.elim (Bool.noConfusion (hle ⟨2, by omega⟩ rfl))
  · exact False.elim (Bool.noConfusion (hle ⟨0, by omega⟩ rfl))

private abbrev nonFibIntervalSheaf : SheafOfCat intervalSite where
  toPresheafOfCat := intPresheaf
  objSheaf :=
    { glue := fun {u} c m =>
        match u with
        | .mid => m.fam ⟨.mid, int_cov_mid_has_mid c⟩
        | .empty | .left | .right | .top => ()
      glue_res := fun {u} c m i => by
        cases i with | mk iv hiv =>
        cases u
        · cases iv
          · rfl
          · exact False.elim (Bool.noConfusion (c.le_mem .mid hiv ⟨1, by omega⟩ rfl))
          · exact False.elim (Bool.noConfusion (c.le_mem .left hiv ⟨0, by omega⟩ rfl))
          · exact False.elim (Bool.noConfusion (c.le_mem .right hiv ⟨2, by omega⟩ rfl))
          · exact False.elim (Bool.noConfusion (c.le_mem .top hiv ⟨0, by omega⟩ rfl))
        · cases iv
          · rfl
          · rfl
          · exact False.elim (Bool.noConfusion (c.le_mem .left hiv ⟨0, by omega⟩ rfl))
          · exact False.elim (Bool.noConfusion (c.le_mem .right hiv ⟨2, by omega⟩ rfl))
          · exact False.elim (Bool.noConfusion (c.le_mem .top hiv ⟨0, by omega⟩ rfl))
        · cases iv
          · rfl
          · obtain ⟨v, hv1, hv2⟩ := c.cover ⟨0, by omega⟩ rfl
            have hcomp := m.compat ⟨v, hv1⟩ ⟨.mid, hiv⟩
            cases v
            · exact Bool.noConfusion hv2
            · exact Bool.noConfusion hv2
            · exact hcomp
            · exact Bool.noConfusion hv2
            · exact False.elim (Bool.noConfusion (c.le_mem .top hv1 ⟨2, by omega⟩ rfl))
          · rfl
          · exact False.elim (Bool.noConfusion (c.le_mem .right hiv ⟨2, by omega⟩ rfl))
          · exact False.elim (Bool.noConfusion (c.le_mem .top hiv ⟨2, by omega⟩ rfl))
        · cases iv
          · rfl
          · obtain ⟨v, hv1, hv2⟩ := c.cover ⟨2, by omega⟩ rfl
            have hcomp := m.compat ⟨v, hv1⟩ ⟨.mid, hiv⟩
            cases v
            · exact Bool.noConfusion hv2
            · exact Bool.noConfusion hv2
            · exact Bool.noConfusion hv2
            · exact hcomp
            · exact False.elim (Bool.noConfusion (c.le_mem .top hv1 ⟨0, by omega⟩ rfl))
          · exact False.elim (Bool.noConfusion (c.le_mem .left hiv ⟨0, by omega⟩ rfl))
          · rfl
          · exact False.elim (Bool.noConfusion (c.le_mem .top hiv ⟨0, by omega⟩ rfl))
        · cases iv
          · rfl
          · obtain ⟨v, hv1, hv2⟩ := c.cover ⟨0, by omega⟩ rfl
            have hcomp := m.compat ⟨v, hv1⟩ ⟨.mid, hiv⟩
            cases v
            · exact Bool.noConfusion hv2
            · exact Bool.noConfusion hv2
            · exact hcomp
            · exact Bool.noConfusion hv2
            · exact hcomp
          · rfl
          · rfl
          · rfl
      glue_unique := fun {u} c x y h => by
        cases u
        · cases x; cases y; rfl
        · exact h ⟨.mid, int_cov_mid_has_mid c⟩
        · cases x; cases y; rfl
        · cases x; cases y; rfl
        · cases x; cases y; rfl }
  morSheaf :=
    { glue := fun {u} c m =>
        match u with
        | .mid => m.fam ⟨.mid, int_cov_mid_has_mid c⟩
        | .empty | .left | .right | .top => TotalMor.mk () () ()
      glue_res := fun {u} c m i => by
        have hobj_eq : ∀ {w : IntervalOpen} (a b : TotalMor (intCatOf w)),
            a.src = b.src → a.tgt = b.tgt → a = b := by
          intro w a b hs ht
          cases a with | mk sa ta fa =>
          cases b with | mk sb tb fb =>
          dsimp at hs ht; subst hs; subst ht
          rw [intHom_eq fa fb]
        cases i with | mk iv hiv =>
        apply hobj_eq
        · cases u
          · cases iv
            · rfl
            · exact False.elim (Bool.noConfusion (c.le_mem .mid hiv ⟨1, by omega⟩ rfl))
            · exact False.elim (Bool.noConfusion (c.le_mem .left hiv ⟨0, by omega⟩ rfl))
            · exact False.elim (Bool.noConfusion (c.le_mem .right hiv ⟨2, by omega⟩ rfl))
            · exact False.elim (Bool.noConfusion (c.le_mem .top hiv ⟨0, by omega⟩ rfl))
          · cases iv
            · rfl
            · rfl
            · exact False.elim (Bool.noConfusion (c.le_mem .left hiv ⟨0, by omega⟩ rfl))
            · exact False.elim (Bool.noConfusion (c.le_mem .right hiv ⟨2, by omega⟩ rfl))
            · exact False.elim (Bool.noConfusion (c.le_mem .top hiv ⟨0, by omega⟩ rfl))
          · cases iv
            · rfl
            · obtain ⟨v, hv1, hv2⟩ := c.cover ⟨0, by omega⟩ rfl
              have hcomp := congrArg TotalMor.src (m.compat ⟨v, hv1⟩ ⟨.mid, hiv⟩)
              cases v
              · exact Bool.noConfusion hv2
              · exact Bool.noConfusion hv2
              · exact hcomp
              · exact Bool.noConfusion hv2
              · exact False.elim (Bool.noConfusion (c.le_mem .top hv1 ⟨2, by omega⟩ rfl))
            · rfl
            · exact False.elim (Bool.noConfusion (c.le_mem .right hiv ⟨2, by omega⟩ rfl))
            · exact False.elim (Bool.noConfusion (c.le_mem .top hiv ⟨2, by omega⟩ rfl))
          · cases iv
            · rfl
            · obtain ⟨v, hv1, hv2⟩ := c.cover ⟨2, by omega⟩ rfl
              have hcomp := congrArg TotalMor.src (m.compat ⟨v, hv1⟩ ⟨.mid, hiv⟩)
              cases v
              · exact Bool.noConfusion hv2
              · exact Bool.noConfusion hv2
              · exact Bool.noConfusion hv2
              · exact hcomp
              · exact False.elim (Bool.noConfusion (c.le_mem .top hv1 ⟨0, by omega⟩ rfl))
            · exact False.elim (Bool.noConfusion (c.le_mem .left hiv ⟨0, by omega⟩ rfl))
            · rfl
            · exact False.elim (Bool.noConfusion (c.le_mem .top hiv ⟨0, by omega⟩ rfl))
          · cases iv
            · rfl
            · obtain ⟨v, hv1, hv2⟩ := c.cover ⟨0, by omega⟩ rfl
              have hcomp := congrArg TotalMor.src (m.compat ⟨v, hv1⟩ ⟨.mid, hiv⟩)
              cases v
              · exact Bool.noConfusion hv2
              · exact Bool.noConfusion hv2
              · exact hcomp
              · exact Bool.noConfusion hv2
              · exact hcomp
            · rfl
            · rfl
            · rfl
        · cases u
          · cases iv
            · rfl
            · exact False.elim (Bool.noConfusion (c.le_mem .mid hiv ⟨1, by omega⟩ rfl))
            · exact False.elim (Bool.noConfusion (c.le_mem .left hiv ⟨0, by omega⟩ rfl))
            · exact False.elim (Bool.noConfusion (c.le_mem .right hiv ⟨2, by omega⟩ rfl))
            · exact False.elim (Bool.noConfusion (c.le_mem .top hiv ⟨0, by omega⟩ rfl))
          · cases iv
            · rfl
            · rfl
            · exact False.elim (Bool.noConfusion (c.le_mem .left hiv ⟨0, by omega⟩ rfl))
            · exact False.elim (Bool.noConfusion (c.le_mem .right hiv ⟨2, by omega⟩ rfl))
            · exact False.elim (Bool.noConfusion (c.le_mem .top hiv ⟨0, by omega⟩ rfl))
          · cases iv
            · rfl
            · obtain ⟨v, hv1, hv2⟩ := c.cover ⟨0, by omega⟩ rfl
              have hcomp := congrArg TotalMor.tgt (m.compat ⟨v, hv1⟩ ⟨.mid, hiv⟩)
              cases v
              · exact Bool.noConfusion hv2
              · exact Bool.noConfusion hv2
              · exact hcomp
              · exact Bool.noConfusion hv2
              · exact False.elim (Bool.noConfusion (c.le_mem .top hv1 ⟨2, by omega⟩ rfl))
            · rfl
            · exact False.elim (Bool.noConfusion (c.le_mem .right hiv ⟨2, by omega⟩ rfl))
            · exact False.elim (Bool.noConfusion (c.le_mem .top hiv ⟨2, by omega⟩ rfl))
          · cases iv
            · rfl
            · obtain ⟨v, hv1, hv2⟩ := c.cover ⟨2, by omega⟩ rfl
              have hcomp := congrArg TotalMor.tgt (m.compat ⟨v, hv1⟩ ⟨.mid, hiv⟩)
              cases v
              · exact Bool.noConfusion hv2
              · exact Bool.noConfusion hv2
              · exact Bool.noConfusion hv2
              · exact hcomp
              · exact False.elim (Bool.noConfusion (c.le_mem .top hv1 ⟨0, by omega⟩ rfl))
            · exact False.elim (Bool.noConfusion (c.le_mem .left hiv ⟨0, by omega⟩ rfl))
            · rfl
            · exact False.elim (Bool.noConfusion (c.le_mem .top hiv ⟨0, by omega⟩ rfl))
          · cases iv
            · rfl
            · obtain ⟨v, hv1, hv2⟩ := c.cover ⟨0, by omega⟩ rfl
              have hcomp := congrArg TotalMor.tgt (m.compat ⟨v, hv1⟩ ⟨.mid, hiv⟩)
              cases v
              · exact Bool.noConfusion hv2
              · exact Bool.noConfusion hv2
              · exact hcomp
              · exact Bool.noConfusion hv2
              · exact hcomp
            · rfl
            · rfl
            · rfl
      glue_unique := fun {u} c x y h => by
        cases u
        · cases x with | mk sx tx fx => cases y with | mk sy ty fy =>
          cases sx; cases tx; cases fx; cases sy; cases ty; cases fy; rfl
        · exact h ⟨.mid, int_cov_mid_has_mid c⟩
        · cases x with | mk sx tx fx => cases y with | mk sy ty fy =>
          cases sx; cases tx; cases fx; cases sy; cases ty; cases fy; rfl
        · cases x with | mk sx tx fx => cases y with | mk sy ty fy =>
          cases sx; cases tx; cases fx; cases sy; cases ty; cases fy; rfl
        · cases x with | mk sx tx fx => cases y with | mk sy ty fy =>
          cases sx; cases tx; cases fx; cases sy; cases ty; cases fy; rfl }

private def intervalTwoArcCov : IntervalCov .top where
  mem v := (v == .left) || (v == .right)
  le_mem _ _ p _ := by cases p with | mk pv hpv => match pv with | 0 | 1 | 2 => rfl
  cover p _ := by
    cases p with | mk pv hpv =>
    match pv with
    | 0 => exact ⟨.left, rfl, rfl⟩
    | 1 => exact ⟨.left, rfl, rfl⟩
    | 2 => exact ⟨.right, rfl, rfl⟩

private theorem part6b_nonfib_positive_witness :
    ∃ (S : MeetSite) (F : SheafOfCat S) (u v0 v1 : S.OpenSet) (c : S.Cov u),
      IsBinaryCover S c v0 v1 ∧
      SatisfiesHomotopyDescent F ∧
      ¬ IsGaunt (F.cat (S.meet v0 v1)) ∧
      ¬ IsIsoFibration (F.res (S.meet_le_left v0 v1)) ∧
      ¬ IsIsoFibration (F.res (S.meet_le_right v0 v1)) := by
  refine ⟨intervalSite, nonFibIntervalSheaf, .top, .left, .right, intervalTwoArcCov, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨{
      toBool := fun i => match i.1 with
        | .left => false
        | _ => true
      ofBool := fun b => match b with
        | false => ⟨.left, rfl⟩
        | true => ⟨.right, rfl⟩
      left_inv := fun i => by
        cases i with | mk iv hiv =>
        cases iv <;> (first | rfl | exact False.elim (Bool.noConfusion hiv))
      right_inv := fun b => by cases b <;> rfl
      obj_false := rfl
      obj_true := rfl }⟩
  · rw [part3_descent_iff_strict]
    intro u c
    let baseObj : (u : IntervalOpen) → (nonFibIntervalSheaf.cat u).Obj := fun
      | .mid => false
      | .empty | .left | .right | .top => ()
    exact ⟨{
      strictFam := fun _ =>
        { fam := fun i => (nonFibIntervalSheaf.res (intervalSite.covLe c i)).obj (baseObj u)
          compat := fun i j =>
            (nonFibIntervalSheaf.res_comp_obj _ _ _).trans
              (nonFibIntervalSheaf.res_comp_obj _ _ _).symm }
      splitIso := fun _ i => by
        cases i with | mk iv hiv =>
        exact
          { hom := by cases iv <;> exact ()
            inv := by cases iv <;> exact ()
            hom_inv := intHom_eq _ _
            inv_hom := intHom_eq _ _ }
      splitCompat := fun _ _ _ => intHom_eq _ _ }⟩
  · intro hg
    have e : CatIso walkingIsoCat false true :=
      { hom := (), inv := (), hom_inv := rfl, inv_hom := rfl }
    obtain ⟨h, _⟩ := hg e
    exact Bool.noConfusion h
  · rintro ⟨fib⟩
    have e : CatIso walkingIsoCat false true :=
      { hom := (), inv := (), hom_inv := rfl, inv_hom := rfl }
    have h := fib.liftObj_eq () true e
    exact Bool.noConfusion h
  · rintro ⟨fib⟩
    have e : CatIso walkingIsoCat false true :=
      { hom := (), inv := (), hom_inv := rfl, inv_hom := rfl }
    have h := fib.liftObj_eq () true e
    exact Bool.noConfusion h

end OMA.S_mo_173220

/-- Official solution theorem matching `OMA.S_mo_173220.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_173220.main :=
  ⟨OMA.S_mo_173220.part1_joyal_iff_equiv,
   OMA.S_mo_173220.part2_desc_fully_faithful,
   OMA.S_mo_173220.part3_descent_iff_strict,
   OMA.S_mo_173220.part4_gaunt_implies_descent,
   OMA.S_mo_173220.part5_binary_isofib,
   ⟨OMA.S_mo_173220.part6a_groupoid_counterexample,
    OMA.S_mo_173220.part6b_nonfib_positive_witness⟩⟩
