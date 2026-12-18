import OMAStatements.S_mo_256639

/-!
# Proof of MO 256639: In Which Sense Is Barwick–Kan's Relativization Functor Preferred?

Completely constructive proof (zero `Classical.choice`, axioms `[propext, Quot.sound]` / `[propext]`)
of `OMA.S_mo_256639.main`.
-/

namespace OMA.S_mo_256639

/-! ## Private Extensionality & Simplex Helpers -/

private theorem simplexMap_ext {m n : Nat} {f g : SimplexMap m n}
    (h : ∀ i : Fin (m + 1), f.toFun i = g.toFun i) : f = g := by
  cases f; cases g
  congr 1; funext i; exact h i

private def toZero (n : Nat) : SimplexMap n 0 where
  toFun := fun _ => ⟨0, Nat.zero_lt_one⟩
  mono := fun _ _ _ => Nat.le_refl 0

private def zeroTo (n : Nat) : SimplexMap 0 n where
  toFun := fun _ => ⟨0, Nat.zero_lt_succ n⟩
  mono := fun _ _ _ => Nat.le_refl 0

private theorem minOne_constZero {n : Nat} (s : SimplexMap n 1) :
    SimplexMap.minOne s (SimplexMap.constZero n) = SimplexMap.constZero n := by
  apply simplexMap_ext
  intro i
  change (if (s.toFun i).val ≤ 0 then s.toFun i else ⟨0, Nat.zero_lt_succ 1⟩) =
         ⟨0, Nat.zero_lt_succ 1⟩
  by_cases h : (s.toFun i).val ≤ 0
  · simp only [h, ↓reduceIte]
    exact Fin.ext (Nat.eq_zero_of_le_zero h)
  · simp only [h, ↓reduceIte]

private theorem minOne_constOne {n : Nat} (s : SimplexMap n 1) :
    SimplexMap.minOne s (SimplexMap.constOne n) = s := by
  apply simplexMap_ext
  intro i
  have hle : (s.toFun i).val ≤ 1 := Nat.lt_succ_iff.mp (s.toFun i).isLt
  change (if (s.toFun i).val ≤ 1 then s.toFun i else ⟨1, Nat.lt_succ_self 1⟩) = s.toFun i
  simp only [hle, ↓reduceIte]

private theorem minOne_comp {m n : Nat} (α : SimplexMap m n) (s t : SimplexMap n 1) :
    SimplexMap.minOne (SimplexMap.comp s α) (SimplexMap.comp t α) =
      SimplexMap.comp (SimplexMap.minOne s t) α := by
  apply simplexMap_ext
  intro i
  rfl

private theorem catFunctor_ext {C D : SmallCat} {F G : CatFunctor C D}
    (hobj : F.obj = G.obj)
    (hmap : ∀ (x y : C.Obj) (f : C.Hom x y), HEq (F.map f) (G.map f)) :
    F = G := by
  cases F with
  | mk objF mapF _ _ =>
    cases G with
    | mk objG mapG _ _ =>
      dsimp only at hobj hmap
      subst hobj
      have hm : @mapF = @mapG := by
        funext x y f
        exact eq_of_heq (hmap x y f)
      subst hm
      rfl

private theorem relFunctor_ext {A B : RelCat} {F G : RelFunctor A B}
    (h : F.toFunctor = G.toFunctor) : F = G := by
  cases F; cases G
  dsimp only at h
  subst h
  rfl

private theorem simpFunctor_ext {X Y : SimpCat} {F G : SimpFunctor X Y}
    (hobj : F.obj = G.obj)
    (hmap : ∀ (n : Nat) (x y : X.Obj) (f : X.Hom n x y), HEq (F.map f) (G.map f)) :
    F = G := by
  cases F with
  | mk objF mapF _ _ _ =>
    cases G with
    | mk objG mapG _ _ _ =>
      dsimp only at hobj hmap
      subst hobj
      have hm : @mapF = @mapG := by
        funext n x y f
        exact eq_of_heq (hmap n x y f)
      subst hm
      rfl

private theorem rObj_ext {A : RelCat} {a b : RObj A}
    (hobj : a.obj = b.obj)
    (hmap : ∀ (m n : Nat) (α : SimplexMap n m), HEq (a.map α) (b.map α)) :
    a = b := by
  cases a with
  | mk objA mapA _ _ _ =>
    cases b with
    | mk objB mapB _ _ _ =>
      dsimp only at hobj hmap
      subst hobj
      have hm : @mapA = @mapB := by
        funext m n α
        exact eq_of_heq (hmap m n α)
      subst hm
      rfl

private theorem rHom_ext {A : RelCat} {n : Nat} {a b : RObj A} {f g : RHom A n a b}
    (h : ∀ {k : Nat} (σ : SimplexMap k n), f.app σ = g.app σ) : f = g := by
  cases f; cases g
  congr 1; funext k σ; exact h σ

/-! ## Part 1: Strict Functoriality of Barwick–Kan Relativization -/

private theorem part1_relMap_id (X : SimpCat) :
    relMapOfSimp (SimpFunctor.id X) = RelFunctor.id (relCatOfSimp X) := by
  apply relFunctor_ext
  apply catFunctor_ext
  · rfl
  · intro x y f
    rfl

private theorem part1_relMap_comp {X Y Z : SimpCat} (G : SimpFunctor Y Z) (F : SimpFunctor X Y) :
    relMapOfSimp (SimpFunctor.comp G F) =
      RelFunctor.comp (relMapOfSimp G) (relMapOfSimp F) := by
  apply relFunctor_ext
  apply catFunctor_ext
  · rfl
  · intro x y f
    rfl

/-! ## Part 2: Strict Left-Adjoint Universal Property (`Rel ⊣ R`) & Uniqueness -/

private def adjToRightObj {X : SimpCat} {A : RelCat}
    (F : RelFunctor (relCatOfSimp X) A) (x : X.Obj) : RObj A where
  obj := fun k => F.toFunctor.obj (k, x)
  map := fun {m n} α => F.toFunctor.map (x := (m, x)) (y := (n, x)) (α, X.id n x)
  map_W := fun {m n} α => F.map_W (RelW.cart m n x α)
  map_id := fun n => F.toFunctor.map_id (n, x)
  map_comp := fun {k m n} α β => by
    have hcomp :
        (relCatOfSimp X).cat.comp (x := (m, x)) (y := (n, x)) (z := (k, x))
          (β, X.id k x) (α, X.id n x) =
        (SimplexMap.comp α β, X.id k x) := by
      show (SimplexMap.comp α β, X.comp (X.id k x) (X.reindex β (X.id n x))) =
           (SimplexMap.comp α β, X.id k x)
      rw [X.reindex_map_id, X.id_comp]
    have hfm := F.toFunctor.map_comp (x := (m, x)) (y := (n, x)) (z := (k, x))
                  (β, X.id k x) (α, X.id n x)
    exact (congrArg (F.toFunctor.map (x := (m, x)) (y := (k, x))) hcomp.symm).trans hfm

private def adjToRight {X : SimpCat} {A : RelCat}
    (F : RelFunctor (relCatOfSimp X) A) : SimpFunctor X (rightAdjOfRel A) where
  obj := adjToRightObj F
  map := fun {_ x y} f =>
    { app := fun {k} σ =>
        F.toFunctor.map (x := (k, x)) (y := (k, y)) (SimplexMap.id k, X.reindex σ f)
      nat := fun {j k} σ β => by
        have hl := (F.toFunctor.map_comp (x := (k, x)) (y := (j, x)) (z := (j, y))
                      (SimplexMap.id j, X.reindex (SimplexMap.comp σ β) f) (β, X.id j x)).symm
        have hr := (F.toFunctor.map_comp (x := (k, x)) (y := (k, y)) (z := (j, y))
                      (β, X.id j y) (SimplexMap.id k, X.reindex σ f)).symm
        have hmid :
            (relCatOfSimp X).cat.comp (x := (k, x)) (y := (j, x)) (z := (j, y))
              (SimplexMap.id j, X.reindex (SimplexMap.comp σ β) f) (β, X.id j x) =
            (relCatOfSimp X).cat.comp (x := (k, x)) (y := (k, y)) (z := (j, y))
              (β, X.id j y) (SimplexMap.id k, X.reindex σ f) := by
          show (SimplexMap.comp β (SimplexMap.id j),
                X.comp (X.reindex (SimplexMap.comp σ β) f) (X.reindex (SimplexMap.id j) (X.id j x))) =
               (SimplexMap.comp (SimplexMap.id k) β,
                X.comp (X.id j y) (X.reindex β (X.reindex σ f)))
          rw [X.reindex_map_id, X.comp_id, X.id_comp, X.reindex_comp]
          rfl
        exact hl.trans ((congrArg (F.toFunctor.map (x := (k, x)) (y := (j, y))) hmid).trans hr.symm) }
  map_id := fun n x => by
    apply rHom_ext
    intro k σ
    change F.toFunctor.map (x := (k, x)) (y := (k, x)) (SimplexMap.id k, X.reindex σ (X.id n x)) =
           A.cat.id (F.toFunctor.obj (k, x))
    rw [X.reindex_map_id]
    exact F.toFunctor.map_id (k, x)
  map_comp := fun {n x y z} g f => by
    apply rHom_ext
    intro k σ
    change F.toFunctor.map (x := (k, x)) (y := (k, z)) (SimplexMap.id k, X.reindex σ (X.comp g f)) =
           A.cat.comp
             (F.toFunctor.map (x := (k, y)) (y := (k, z)) (SimplexMap.id k, X.reindex σ g))
             (F.toFunctor.map (x := (k, x)) (y := (k, y)) (SimplexMap.id k, X.reindex σ f))
    have hr := (F.toFunctor.map_comp (x := (k, x)) (y := (k, y)) (z := (k, z))
                  (SimplexMap.id k, X.reindex σ g) (SimplexMap.id k, X.reindex σ f)).symm
    have hmid :
        ((SimplexMap.id k, X.reindex σ (X.comp g f)) : (relCatOfSimp X).cat.Hom (k, x) (k, z)) =
        (relCatOfSimp X).cat.comp (x := (k, x)) (y := (k, y)) (z := (k, z))
          (SimplexMap.id k, X.reindex σ g) (SimplexMap.id k, X.reindex σ f) := by
      show (SimplexMap.id k, X.reindex σ (X.comp g f)) =
           (SimplexMap.comp (SimplexMap.id k) (SimplexMap.id k),
            X.comp (X.reindex σ g) (X.reindex (SimplexMap.id k) (X.reindex σ f)))
      rw [X.reindex_id, X.reindex_map_comp]
      rfl
    exact (congrArg (F.toFunctor.map (x := (k, x)) (y := (k, z))) hmid).trans hr.symm
  map_reindex := fun {m n x y} α f => by
    apply rHom_ext
    intro k ρ
    change F.toFunctor.map (x := (k, x)) (y := (k, y)) (SimplexMap.id k, X.reindex ρ (X.reindex α f)) =
           F.toFunctor.map (x := (k, x)) (y := (k, y)) (SimplexMap.id k, X.reindex (SimplexMap.comp α ρ) f)
    rw [X.reindex_comp]

private def adjToLeft {X : SimpCat} {A : RelCat}
    (G : SimpFunctor X (rightAdjOfRel A)) : RelFunctor (relCatOfSimp X) A where
  toFunctor :=
    { obj := fun a => (G.obj a.2).obj a.1
      map := fun {a b} af =>
        A.cat.comp ((G.map af.2).app (SimplexMap.id b.1)) ((G.obj a.2).map af.1)
      map_id := fun a => by
        show A.cat.comp ((G.map (X.id a.1 a.2)).app (SimplexMap.id a.1))
                        ((G.obj a.2).map (SimplexMap.id a.1)) =
             A.cat.id ((G.obj a.2).obj a.1)
        rw [G.map_id, (G.obj a.2).map_id, A.cat.comp_id]
        rfl
      map_comp := fun {a b c} bg af => by
        cases af with
        | mk α f =>
          cases bg with
          | mk β g =>
            show A.cat.comp ((G.map (X.comp g (X.reindex β f))).app (SimplexMap.id c.1))
                            ((G.obj a.2).map (SimplexMap.comp α β)) =
                 A.cat.comp
                   (A.cat.comp ((G.map g).app (SimplexMap.id c.1)) ((G.obj b.2).map β))
                   (A.cat.comp ((G.map f).app (SimplexMap.id b.1)) ((G.obj a.2).map α))
            rw [G.map_comp, G.map_reindex, (G.obj a.2).map_comp]
            change A.cat.comp
                     (A.cat.comp ((G.map g).app (SimplexMap.id c.1))
                                 ((G.map f).app (SimplexMap.comp β (SimplexMap.id c.1))))
                     (A.cat.comp ((G.obj a.2).map β) ((G.obj a.2).map α)) = _
            have hnat := (G.map f).nat (SimplexMap.id b.1) β
            have hσ : SimplexMap.comp (SimplexMap.id b.1) β =
                      SimplexMap.comp β (SimplexMap.id c.1) := rfl
            rw [hσ] at hnat
            rw [A.cat.assoc, ← A.cat.assoc ((G.map f).app _) ((G.obj a.2).map β), hnat,
                A.cat.assoc, ← A.cat.assoc] }
  map_W := fun {_ _ _} hf => by
    cases hf with
    | cart m n x α =>
      show A.W (A.cat.comp ((G.map (X.id n x)).app (SimplexMap.id n)) ((G.obj x).map α))
      rw [G.map_id]
      change A.W (A.cat.comp (A.cat.id ((G.obj x).obj n)) ((G.obj x).map α))
      rw [A.cat.id_comp]
      exact (G.obj x).map_W α

private theorem adj_left_inv {X : SimpCat} {A : RelCat}
    (F : RelFunctor (relCatOfSimp X) A) :
    adjToLeft (adjToRight F) = F := by
  apply relFunctor_ext
  apply catFunctor_ext
  · rfl
  · intro a b af
    cases af with
    | mk α f =>
      apply heq_of_eq
      show A.cat.comp
             (F.toFunctor.map (x := (b.1, a.2)) (y := b) (SimplexMap.id b.1, X.reindex (SimplexMap.id b.1) f))
             (F.toFunctor.map (x := a) (y := (b.1, a.2)) (α, X.id b.1 a.2)) =
           F.toFunctor.map (x := a) (y := b) (α, f)
      have hl := (F.toFunctor.map_comp (x := a) (y := (b.1, a.2)) (z := b)
                    (SimplexMap.id b.1, X.reindex (SimplexMap.id b.1) f) (α, X.id b.1 a.2)).symm
      have hmid :
          (relCatOfSimp X).cat.comp (x := a) (y := (b.1, a.2)) (z := b)
            (SimplexMap.id b.1, X.reindex (SimplexMap.id b.1) f) (α, X.id b.1 a.2) =
          (α, f) := by
        show (SimplexMap.comp α (SimplexMap.id b.1),
              X.comp (X.reindex (SimplexMap.id b.1) f) (X.reindex (SimplexMap.id b.1) (X.id b.1 a.2))) =
             (α, f)
        rw [X.reindex_id, X.reindex_map_id, X.comp_id]
        rfl
      exact hl.trans (congrArg (F.toFunctor.map (x := a) (y := b)) hmid)

private theorem adj_right_inv {X : SimpCat} {A : RelCat}
    (G : SimpFunctor X (rightAdjOfRel A)) :
    adjToRight (adjToLeft G) = G := by
  have hobj : (adjToRight (adjToLeft G)).obj = G.obj := by
    funext x
    apply rObj_ext
    · rfl
    · intro m n α
      apply heq_of_eq
      show A.cat.comp ((G.map (X.id n x)).app (SimplexMap.id n)) ((G.obj x).map α) =
           (G.obj x).map α
      rw [G.map_id]
      exact A.cat.id_comp ((G.obj x).map α)
  apply simpFunctor_ext hobj
  intro n x y f
  cases G with
  | mk objG mapG map_idG map_compG map_reindexG =>
    dsimp only [adjToRight, adjToLeft, adjToRightObj] at hobj ⊢
    -- Compare via rHom_ext after rewriting the object endpoints
    have hobj_x : adjToRightObj (adjToLeft ⟨objG, mapG, map_idG, map_compG, map_reindexG⟩) x = objG x :=
      congrFun hobj x
    have hobj_y : adjToRightObj (adjToLeft ⟨objG, mapG, map_idG, map_compG, map_reindexG⟩) y = objG y :=
      congrFun hobj y
    have h_app : ∀ {k : Nat} (σ : SimplexMap k n),
        A.cat.comp ((mapG (X.reindex σ f)).app (SimplexMap.id k))
                   ((objG x).map (SimplexMap.id k)) =
        (mapG f).app σ := by
      intro k σ
      rw [map_reindexG, (objG x).map_id, A.cat.comp_id]
      rfl
    have heq_hom :
        ∀ {a₁ a₂ b₁ b₂ : RObj A} (ha : a₁ = a₂) (hb : b₁ = b₂)
          (u : RHom A n a₁ b₁) (v : RHom A n a₂ b₂),
          (∀ {k} (σ : SimplexMap k n), HEq (u.app σ) (v.app σ)) → HEq u v := by
      intro a₁ a₂ b₁ b₂ ha hb u v huv
      subst ha; subst hb
      apply heq_of_eq
      apply rHom_ext
      intro k σ
      exact eq_of_heq (huv σ)
    exact heq_hom hobj_x hobj_y _ _ (fun σ => heq_of_eq (h_app σ))

private theorem adj_nat_left {X Y : SimpCat} {A : RelCat}
    (H : SimpFunctor X Y) (F : RelFunctor (relCatOfSimp Y) A) :
    adjToRight (RelFunctor.comp F (relMapOfSimp H)) =
      SimpFunctor.comp (adjToRight F) H := by
  have hobj : (adjToRight (RelFunctor.comp F (relMapOfSimp H))).obj =
              (SimpFunctor.comp (adjToRight F) H).obj := by
    funext x
    apply rObj_ext
    · rfl
    · intro m n α
      apply heq_of_eq
      show F.toFunctor.map (x := (m, H.obj x)) (y := (n, H.obj x)) (α, H.map (X.id n x)) =
           F.toFunctor.map (x := (m, H.obj x)) (y := (n, H.obj x)) (α, Y.id n (H.obj x))
      rw [H.map_id]
  apply simpFunctor_ext hobj
  intro n x y f
  have hobj_x := congrFun hobj x
  have hobj_y := congrFun hobj y
  have heq_hom :
      ∀ {a₁ a₂ b₁ b₂ : RObj A} (ha : a₁ = a₂) (hb : b₁ = b₂)
        (u : RHom A n a₁ b₁) (v : RHom A n a₂ b₂),
        (∀ {k} (σ : SimplexMap k n), HEq (u.app σ) (v.app σ)) → HEq u v := by
    intro a₁ a₂ b₁ b₂ ha hb u v huv
    subst ha; subst hb
    apply heq_of_eq
    apply rHom_ext
    intro k σ
    exact eq_of_heq (huv σ)
  refine heq_hom hobj_x hobj_y _ _ (fun σ => heq_of_eq ?_)
  show F.toFunctor.map (x := (_, H.obj x)) (y := (_, H.obj y)) (SimplexMap.id _, H.map (X.reindex σ f)) =
       F.toFunctor.map (x := (_, H.obj x)) (y := (_, H.obj y)) (SimplexMap.id _, Y.reindex σ (H.map f))
  rw [H.map_reindex]

private theorem adj_nat_right {X : SimpCat} {A B : RelCat}
    (F : RelFunctor (relCatOfSimp X) A) (K : RelFunctor A B) :
    adjToRight (RelFunctor.comp K F) =
      SimpFunctor.comp (rightAdjMap K) (adjToRight F) := by
  have hobj : (adjToRight (RelFunctor.comp K F)).obj =
              (SimpFunctor.comp (rightAdjMap K) (adjToRight F)).obj := by
    funext x
    apply rObj_ext
    · rfl
    · intro m n α
      rfl
  apply simpFunctor_ext hobj
  intro n x y f
  rfl

private def relLeftAdjoint : LeftAdjointToR where
  obj := relCatOfSimp
  map := fun F => relMapOfSimp F
  map_id := part1_relMap_id
  map_comp := fun G F => part1_relMap_comp G F
  toRight := fun F => adjToRight F
  toLeft := fun G => adjToLeft G
  left_inv := fun F => adj_left_inv F
  right_inv := fun G => adj_right_inv G
  nat_left := fun H F => adj_nat_left H F
  nat_right := fun F K => adj_nat_right F K

private theorem leftAdjoint_toRight_inj (L : LeftAdjointToR) {X : SimpCat} {A : RelCat}
    {F G : RelFunctor (L.obj X) A} (h : L.toRight F = L.toRight G) : F = G := by
  have h' := congrArg L.toLeft h
  rw [L.left_inv, L.left_inv] at h'
  exact h'

private theorem relFunctor_comp_id {A B : RelCat} (F : RelFunctor A B) :
    RelFunctor.comp F (RelFunctor.id A) = F := by
  apply relFunctor_ext
  apply catFunctor_ext
  · rfl
  · intro x y f; rfl

private theorem relFunctor_id_comp {A B : RelCat} (F : RelFunctor A B) :
    RelFunctor.comp (RelFunctor.id B) F = F := by
  apply relFunctor_ext
  apply catFunctor_ext
  · rfl
  · intro x y f; rfl

private theorem adjToRight_inj {X : SimpCat} {A : RelCat}
    {F G : RelFunctor (relCatOfSimp X) A} (h : adjToRight F = adjToRight G) : F = G := by
  have h' := congrArg adjToLeft h
  rw [adj_left_inv, adj_left_inv] at h'
  exact h'

private def leftAdjointIso (L : LeftAdjointToR) (X : SimpCat) :
    RelIso (L.obj X) (relCatOfSimp X) where
  toFun := L.toLeft (adjToRight (RelFunctor.id (relCatOfSimp X)))
  invFun := adjToLeft (L.toRight (RelFunctor.id (L.obj X)))
  left_inv := by
    apply leftAdjoint_toRight_inj L
    rw [L.nat_right, L.right_inv, ← adj_nat_right, relFunctor_comp_id, adj_right_inv]
  right_inv := by
    apply adjToRight_inj
    rw [adj_nat_right, adj_right_inv, ← L.nat_right, relFunctor_comp_id, L.right_inv]

private theorem leftAdjointIso_nat (L : LeftAdjointToR) {X Y : SimpCat} (F : SimpFunctor X Y) :
    RelFunctor.comp (leftAdjointIso L Y).toFun (L.map F) =
      RelFunctor.comp (relMapOfSimp F) (leftAdjointIso L X).toFun := by
  apply leftAdjoint_toRight_inj L
  dsimp only [leftAdjointIso]
  rw [L.nat_left, L.right_inv, L.nat_right, L.right_inv, ← adj_nat_right, relFunctor_comp_id,
      ← relFunctor_id_comp (relMapOfSimp F)]
  exact (adj_nat_left F (RelFunctor.id (relCatOfSimp Y))).symm

/-! ## Part 3: Canonical Compatibility with Discrete Categories -/

private theorem isIdHom_eq_obj {C : SmallCat} {x y : C.Obj} {f : C.Hom x y}
    (h : IsIdHom C f) : x = y := by
  cases h with
  | refl => rfl

private theorem isIdHom_heq_id {C : SmallCat} {x y : C.Obj} {f : C.Hom x y}
    (h : IsIdHom C f) : HEq f (C.id x) := by
  cases h with
  | refl => exact HEq.rfl

private def rMinToConstClean (C : SmallCat) :
    SimpFunctor (rightAdjOfRel (minRelCat C)) (constSimpCat C) where
  obj := fun a => a.obj 0
  map := fun {n a b} f => f.app (zeroTo n)
  map_id := fun _ _ => rfl
  map_comp := fun _ _ => rfl
  map_reindex := fun {m n a b} α f => by
    show f.app (SimplexMap.comp α (zeroTo m)) = f.app (zeroTo n)
    have h1 := f.nat (SimplexMap.id n) (SimplexMap.comp α (zeroTo m))
    have h2 := f.nat (SimplexMap.id n) (zeroTo n)
    have ha1 := a.map_W (SimplexMap.comp α (zeroTo m))
    have hb1 := b.map_W (SimplexMap.comp α (zeroTo m))
    have ha2 := a.map_W (zeroTo n)
    have hb2 := b.map_W (zeroTo n)
    have h_eq : ∀ {x y : C.Obj} {u v : C.Hom x y} {e1 : C.Hom x x} {e2 : C.Hom y y},
        IsIdHom C e1 → IsIdHom C e2 →
        C.comp u e1 = C.comp e2 v → u = v := by
      intro x y u v e1 e2 he1 he2 hcomp
      cases he1 with
      | refl =>
        cases he2 with
        | refl =>
          rw [C.comp_id, C.id_comp] at hcomp
          exact hcomp
    -- Use that a.obj 0 = a.obj n and b.obj 0 = b.obj n
    have ha_obj : a.obj n = a.obj 0 := isIdHom_eq_obj ha2
    have hb_obj : b.obj n = b.obj 0 := isIdHom_eq_obj hb2
    have h_gen : ∀ {x₁ x₂ y₁ y₂ : C.Obj} {w : C.Hom x₁ y₁}
        {u₁ : C.Hom x₂ y₂} {u₂ : C.Hom x₂ y₂}
        {ea₁ : C.Hom x₁ x₂} {eb₁ : C.Hom y₁ y₂}
        {ea₂ : C.Hom x₁ x₂} {eb₂ : C.Hom y₁ y₂},
        IsIdHom C ea₁ → IsIdHom C eb₁ → IsIdHom C ea₂ → IsIdHom C eb₂ →
        C.comp u₁ ea₁ = C.comp eb₁ w →
        C.comp u₂ ea₂ = C.comp eb₂ w →
        u₁ = u₂ := by
      intro x₁ x₂ y₁ y₂ w u₁ u₂ ea₁ eb₁ ea₂ eb₂ hea₁ heb₁ hea₂ heb₂ hc1 hc2
      cases hea₁ with
      | refl =>
        cases heb₁ with
        | refl =>
          cases hea₂ with
          | refl =>
            cases heb₂ with
            | refl =>
              rw [C.comp_id, C.id_comp] at hc1 hc2
              exact hc1.trans hc2.symm
    exact h_gen ha1 hb1 ha2 hb2 h1 h2

private def constToRMin (C : SmallCat) :
    SimpFunctor (constSimpCat C) (rightAdjOfRel (minRelCat C)) where
  obj := fun x =>
    { obj := fun _ => x
      map := fun _ => C.id x
      map_W := fun _ => IsIdHom.refl x
      map_id := fun _ => rfl
      map_comp := fun _ _ => (C.id_comp (C.id x)).symm }
  map := fun {_ _ _} f =>
    { app := fun _ => f
      nat := fun _ _ => (C.comp_id f).trans (C.id_comp f).symm }
  map_id := fun _ _ => rfl
  map_comp := fun _ _ => rfl
  map_reindex := fun _ _ => rfl

private def rMinIsoConst (C : SmallCat) :
    SimpIso (rightAdjOfRel (minRelCat C)) (constSimpCat C) where
  toFun := rMinToConstClean C
  invFun := constToRMin C
  left_inv := by
    have hobj : (SimpFunctor.comp (constToRMin C) (rMinToConstClean C)).obj =
                (SimpFunctor.id (rightAdjOfRel (minRelCat C))).obj := by
      funext a
      apply rObj_ext
      · funext k
        exact (isIdHom_eq_obj (a.map_W (zeroTo k))).symm
      · intro m n α
        have hm : a.obj m = a.obj 0 := isIdHom_eq_obj (a.map_W (zeroTo m))
        have hwa : HEq (a.map α) (C.id (a.obj m)) := isIdHom_heq_id (a.map_W α)
        have hid : HEq (C.id (a.obj 0)) (C.id (a.obj m)) := by
          rw [hm]
        exact hid.trans hwa.symm
    apply simpFunctor_ext hobj
    intro n a b f
    have ha := congrFun hobj a
    have hb := congrFun hobj b
    have heq_hom :
        ∀ {a₁ a₂ b₁ b₂ : RObj (minRelCat C)} (ha : a₁ = a₂) (hb : b₁ = b₂)
          (u : RHom (minRelCat C) n a₁ b₁) (v : RHom (minRelCat C) n a₂ b₂),
          (∀ {k} (σ : SimplexMap k n), HEq (u.app σ) (v.app σ)) → HEq u v := by
      intro a₁ a₂ b₁ b₂ ha hb u v huv
      subst ha; subst hb
      apply heq_of_eq
      apply rHom_ext
      intro k σ
      exact eq_of_heq (huv σ)
    refine heq_hom ha hb _ _ (fun {k} σ => ?_)
    have h1 := f.nat (SimplexMap.id n) (zeroTo n)
    have h2 := f.nat (SimplexMap.id n) σ
    have ha1 := a.map_W (zeroTo n)
    have hb1 := b.map_W (zeroTo n)
    have ha2 := a.map_W σ
    have hb2 := b.map_W σ
    have h_heq : ∀ {x₁ x₂ x₃ y₁ y₂ y₃ : C.Obj} {w : C.Hom x₁ y₁}
        {u₁ : C.Hom x₂ y₂} {u₂ : C.Hom x₃ y₃}
        {ea₁ : C.Hom x₁ x₂} {eb₁ : C.Hom y₁ y₂}
        {ea₂ : C.Hom x₁ x₃} {eb₂ : C.Hom y₁ y₃},
        IsIdHom C ea₁ → IsIdHom C eb₁ → IsIdHom C ea₂ → IsIdHom C eb₂ →
        C.comp u₁ ea₁ = C.comp eb₁ w →
        C.comp u₂ ea₂ = C.comp eb₂ w →
        HEq u₁ u₂ := by
      intro x₁ x₂ x₃ y₁ y₂ y₃ w u₁ u₂ ea₁ eb₁ ea₂ eb₂ hea₁ heb₁ hea₂ heb₂ hc1 hc2
      cases hea₁ with
      | refl =>
        cases heb₁ with
        | refl =>
          cases hea₂ with
          | refl =>
            cases heb₂ with
            | refl =>
              rw [C.comp_id, C.id_comp] at hc1 hc2
              exact heq_of_eq (hc1.trans hc2.symm)
    exact h_heq ha1 hb1 ha2 hb2 h1 h2
  right_inv := by
    apply simpFunctor_ext
    · rfl
    · intro n x y f
      rfl

private theorem rMinIsoConst_nat {C D : SmallCat} (F : CatFunctor C D) :
    SimpFunctor.comp (rMinIsoConst D).toFun (rightAdjMap (minRelFunctor F)) =
      SimpFunctor.comp (constSimpFunctor F) (rMinIsoConst C).toFun := by
  apply simpFunctor_ext
  · rfl
  · intro n x y f
    rfl

private def relConstProj (C : SmallCat) :
    RelFunctor (relCatOfSimp (constSimpCat C)) (minRelCat C) where
  toFunctor :=
    { obj := fun a => a.2
      map := fun af => af.2
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  map_W := fun {_ _ _} hf => by
    cases hf with
    | cart m n x α =>
      exact IsIdHom.refl x

private def relConstIncl (C : SmallCat) :
    RelFunctor (minRelCat C) (relCatOfSimp (constSimpCat C)) where
  toFunctor :=
    { obj := fun x => (0, x)
      map := fun f => (SimplexMap.id 0, f)
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  map_W := fun {_ _ _} hf => by
    cases hf with
    | refl =>
      exact RelW.cart 0 0 _ (SimplexMap.id 0)

private def relConstSDR (C : SmallCat) :
    RelNatTransW (RelFunctor.comp (relConstIncl C) (relConstProj C))
                 (RelFunctor.id (relCatOfSimp (constSimpCat C))) where
  app := fun a => (toZero a.1, C.id a.2)
  app_W := fun a => RelW.cart 0 a.1 a.2 (toZero a.1)
  naturality := fun {a b} af => by
    cases af with
    | mk α f =>
      show (SimplexMap.comp (SimplexMap.id 0) (toZero b.1), C.comp (C.id b.2) f) =
           (SimplexMap.comp (toZero a.1) α, C.comp f (C.id a.2))
      apply Prod.ext
      · apply simplexMap_ext
        intro i
        exact Fin.ext rfl
      · exact (C.id_comp f).trans (C.comp_id f).symm

/-! ## Part 4: Non-Uniqueness of Localization Functors up to Strict Isomorphism -/

private def perturbHomEquiv (X : SimpCat) (x y : X.Obj) :
    SimpHomotopyEquiv (homSimpSet (perturbSimpCat X) x y) (homSimpSet X x y) where
  toFun := homSimpSetMap (perturbProj X) x y
  invFun :=
    { app := fun n u => (u, SimplexMap.constZero n)
      nat := fun α u => by
        apply Prod.ext
        · rfl
        · apply simplexMap_ext
          intro i; rfl }
  left_homotopy :=
    { homotopy := fun _ us t => (us.1, SimplexMap.minOne us.2 t)
      nat := fun α us t => by
        apply Prod.ext
        · rfl
        · exact minOne_comp α us.2 t
      at_zero := fun n us => by
        apply Prod.ext
        · rfl
        · exact minOne_constZero us.2
      at_one := fun n us => by
        apply Prod.ext
        · rfl
        · exact minOne_constOne us.2 }
  right_homotopy :=
    { homotopy := fun _ u _ => u
      nat := fun _ _ _ => rfl
      at_zero := fun _ _ => rfl
      at_one := fun _ _ => rfl }

private def perturbProjStrongDK (X : SimpCat) : StrongDKEquiv (perturbProj X) where
  obj_inv := fun x => x
  obj_left_inv := fun _ => rfl
  obj_right_inv := fun _ => rfl
  hom_equiv := fun x y => ⟨perturbHomEquiv X x y, rfl⟩

private theorem perturbProj_nat {X Y : SimpCat} (F : SimpFunctor X Y) :
    SimpFunctor.comp (perturbProj Y) (perturbSimpFunctor F) =
      SimpFunctor.comp F (perturbProj X) := by
  apply simpFunctor_ext
  · rfl
  · intro n x y f; rfl

private theorem perturb_terminal_not_iso :
    ¬ Nonempty (SimpIso (perturbSimpCat (constSimpCat terminalCat))
                        (constSimpCat terminalCat)) := by
  rintro ⟨iso⟩
  let u0 : (perturbSimpCat (constSimpCat terminalCat)).Hom 0 () () :=
    ((), SimplexMap.constZero 0)
  let u1 : (perturbSimpCat (constSimpCat terminalCat)).Hom 0 () () :=
    ((), SimplexMap.constOne 0)
  have hmap : iso.toFun.map u0 = iso.toFun.map u1 := rfl
  have hinv := congrArg iso.invFun.map hmap
  have hl : ∀ u : (perturbSimpCat (constSimpCat terminalCat)).Hom 0 () (),
      iso.invFun.map (iso.toFun.map u) = u := by
    intro u
    have hcomp : ∀ (F G : SimpFunctor (perturbSimpCat (constSimpCat terminalCat))
                                      (perturbSimpCat (constSimpCat terminalCat))),
        F = G → F.map (n := 0) (x := ()) (y := ()) u = G.map (n := 0) (x := ()) (y := ()) u := by
      intro F G hFG
      subst hFG
      rfl
    exact hcomp _ _ iso.left_inv
  rw [hl u0, hl u1] at hinv
  have h2 := congrArg (fun p => ((p.2).toFun ⟨0, Nat.zero_lt_one⟩).val) hinv
  exact Nat.zero_ne_one h2

private def simpIsoComp {X Y Z : SimpCat} (e₂ : SimpIso Y Z) (e₁ : SimpIso X Y) :
    SimpIso X Z where
  toFun := SimpFunctor.comp e₂.toFun e₁.toFun
  invFun := SimpFunctor.comp e₁.invFun e₂.invFun
  left_inv := by
    have h1 : SimpFunctor.comp (SimpFunctor.comp e₁.invFun e₂.invFun)
                               (SimpFunctor.comp e₂.toFun e₁.toFun) =
              SimpFunctor.comp e₁.invFun (SimpFunctor.comp (SimpFunctor.comp e₂.invFun e₂.toFun) e₁.toFun) := by
      apply simpFunctor_ext
      · rfl
      · intro n x y f; rfl
    rw [h1, e₂.left_inv]
    have h2 : SimpFunctor.comp e₁.invFun (SimpFunctor.comp (SimpFunctor.id Y) e₁.toFun) =
              SimpFunctor.comp e₁.invFun e₁.toFun := by
      apply simpFunctor_ext
      · rfl
      · intro n x y f; rfl
    rw [h2, e₁.left_inv]
  right_inv := by
    have h1 : SimpFunctor.comp (SimpFunctor.comp e₂.toFun e₁.toFun)
                               (SimpFunctor.comp e₁.invFun e₂.invFun) =
              SimpFunctor.comp e₂.toFun (SimpFunctor.comp (SimpFunctor.comp e₁.toFun e₁.invFun) e₂.invFun) := by
      apply simpFunctor_ext
      · rfl
      · intro n x y f; rfl
    rw [h1, e₁.right_inv]
    have h2 : SimpFunctor.comp e₂.toFun (SimpFunctor.comp (SimpFunctor.id Y) e₂.invFun) =
              SimpFunctor.comp e₂.toFun e₂.invFun := by
      apply simpFunctor_ext
      · rfl
      · intro n x y f; rfl
    rw [h2, e₂.right_inv]

private def perturbSimpIso {X Y : SimpCat} (e : SimpIso X Y) :
    SimpIso (perturbSimpCat X) (perturbSimpCat Y) where
  toFun := perturbSimpFunctor e.toFun
  invFun := perturbSimpFunctor e.invFun
  left_inv := by
    have h1 : SimpFunctor.comp (perturbSimpFunctor e.invFun) (perturbSimpFunctor e.toFun) =
              perturbSimpFunctor (SimpFunctor.comp e.invFun e.toFun) := by
      apply simpFunctor_ext
      · rfl
      · intro n x y f; rfl
    rw [h1, e.left_inv]
    apply simpFunctor_ext
    · rfl
    · intro n x y f; rfl
  right_inv := by
    have h1 : SimpFunctor.comp (perturbSimpFunctor e.toFun) (perturbSimpFunctor e.invFun) =
              perturbSimpFunctor (SimpFunctor.comp e.toFun e.invFun) := by
      apply simpFunctor_ext
      · rfl
      · intro n x y f; rfl
    rw [h1, e.right_inv]
    apply simpFunctor_ext
    · rfl
    · intro n x y f; rfl

private def simpIsoSymm {X Y : SimpCat} (e : SimpIso X Y) : SimpIso Y X where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv

end OMA.S_mo_256639

open OMA.S_mo_256639 in
theorem OMA.solution : type_of% @OMA.S_mo_256639.main := by
  refine ⟨⟨part1_relMap_id, fun G F => part1_relMap_comp G F⟩,
          ⟨⟨relLeftAdjoint, rfl, fun _ => HEq.rfl⟩,
           fun L => ⟨leftAdjointIso L, fun F => leftAdjointIso_nat L F⟩⟩,
          ⟨⟨rMinIsoConst, fun F => rMinIsoConst_nat F⟩,
           fun C => ⟨relConstProj C, relConstIncl C, rfl, ⟨relConstSDR C⟩⟩⟩,
          ⟨fun X => ⟨perturbProjStrongDK X⟩,
           fun F => perturbProj_nat F,
           perturb_terminal_not_iso,
           fun L hL => ⟨fun A => ⟨perturbProjStrongDK (L A)⟩, ?_⟩⟩⟩
  rcases hL with ⟨e⟩
  rintro ⟨iso⟩
  exact perturb_terminal_not_iso
    ⟨simpIsoComp e (simpIsoComp iso (perturbSimpIso (simpIsoSymm e)))⟩
