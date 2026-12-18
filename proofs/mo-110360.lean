import OMAStatements.S_mo_110360

namespace OMA.S_mo_110360

/-! ### Basic Abelian Group & Degree-Cast Helpers -/

private lemma ab_add_right_neg (A : AbGroup) (x : A.Carrier) :
    A.add x (A.neg x) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private lemma ab_neg_neg (A : AbGroup) (x : A.Carrier) :
    A.neg (A.neg x) = x := by
  have h := congrArg (A.add (A.neg (A.neg x))) (A.add_left_neg x)
  rw [← A.add_assoc, A.add_left_neg, A.zero_add, A.add_zero] at h
  exact h.symm

private lemma ab_neg_zero (A : AbGroup) : A.neg A.zero = A.zero := by
  have h := A.add_left_neg A.zero
  rw [A.add_zero] at h
  exact h

private lemma ab_neg_add (A : AbGroup) (x y : A.Carrier) :
    A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := by
  have hc : A.add (A.add x y) (A.add (A.neg x) (A.neg y)) = A.zero := by
    rw [A.add_assoc, ← A.add_assoc y (A.neg x), A.add_comm y (A.neg x),
        A.add_assoc (A.neg x) y, ab_add_right_neg, A.add_zero, ab_add_right_neg]
  have h := congrArg (A.add (A.neg (A.add x y))) hc
  rw [← A.add_assoc, A.add_left_neg, A.zero_add, A.add_zero] at h
  exact h.symm

private lemma ab_map_zero {A B : AbGroup} (f : AbHom A B) :
    f.toFun A.zero = B.zero := by
  have h := congrArg (B.add (B.neg (f.toFun A.zero)))
    ((f.map_add A.zero A.zero).symm.trans (congrArg f.toFun (A.zero_add A.zero)))
  rw [← B.add_assoc, B.add_left_neg, B.zero_add] at h
  exact h

private lemma ab_map_neg {A B : AbGroup} (f : AbHom A B) (x : A.Carrier) :
    f.toFun (A.neg x) = B.neg (f.toFun x) := by
  have h0 : B.add (f.toFun (A.neg x)) (f.toFun x) = B.zero := by
    rw [← f.map_add, A.add_left_neg, ab_map_zero]
  have h1 := congrArg (fun z => B.add z (B.neg (f.toFun x))) h0
  rw [B.add_assoc, ab_add_right_neg, B.add_zero, B.zero_add] at h1
  exact h1

private lemma ab_add_four (A : AbGroup) (a b c d : A.Carrier) :
    A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
  rw [A.add_assoc, ← A.add_assoc b c d, A.add_comm b c, A.add_assoc c b d, ← A.add_assoc]

private lemma castDeg_zero (X : ChainComplex) {k₁ k₂ : Int} (h : k₁ = k₂) :
    castDeg X h (X.obj k₁).zero = (X.obj k₂).zero := by
  cases h; rfl

private lemma castDeg_add (X : ChainComplex) {k₁ k₂ : Int} (h : k₁ = k₂)
    (u v : (X.obj k₁).Carrier) :
    castDeg X h ((X.obj k₁).add u v) = (X.obj k₂).add (castDeg X h u) (castDeg X h v) := by
  cases h; rfl

private lemma castDeg_neg (X : ChainComplex) {k₁ k₂ : Int} (h : k₁ = k₂)
    (u : (X.obj k₁).Carrier) :
    castDeg X h ((X.obj k₁).neg u) = (X.obj k₂).neg (castDeg X h u) := by
  cases h; rfl

private lemma castDeg_trans (X : ChainComplex) {k₁ k₂ k₃ : Int} (h1 : k₁ = k₂) (h2 : k₂ = k₃)
    (u : (X.obj k₁).Carrier) :
    castDeg X h2 (castDeg X h1 u) = castDeg X (h1.trans h2) u := by
  cases h1; cases h2; rfl

private lemma castDeg_map {X Y : ChainComplex} (f : ChainMap X Y) {k₁ k₂ : Int} (h : k₁ = k₂)
    (u : (X.obj k₁).Carrier) :
    (f.f k₂).toFun (castDeg X h u) = castDeg Y h ((f.f k₁).toFun u) := by
  cases h; rfl

private lemma castDeg_d (X : ChainComplex) {k₁ k₂ : Int} (h : k₁ = k₂)
    (u : (X.obj k₁).Carrier) :
    (X.d k₂).toFun (castDeg X h u) = castDeg X (congrArg (· + 1) h) ((X.d k₁).toFun u) := by
  cases h; rfl

private lemma castDeg_cone {X Y : ChainComplex} (f : ChainMap X Y)
    {k₁ k₂ : Int} (h : k₁ = k₂) (p : ((cone f).obj k₁).Carrier) :
    castDeg (cone f) h p =
      (castDeg X (congrArg (· + 1) h) p.1, castDeg Y h p.2) := by
  cases h; rfl

private lemma castDeg_prodComplex (F : Nat → ChainComplex) {k₁ k₂ : Int} (h : k₁ = k₂)
    (x : ((prodComplex F).obj k₁).Carrier) (n : Nat) :
    castDeg (prodComplex F) h x n = castDeg (F n) h (x n) := by
  cases h; rfl

private def chainIsoId (X : ChainComplex) : ChainIso X X where
  toMap := ChainMap.id X
  invMap := ChainMap.id X
  left_inv := fun _ _ => rfl
  right_inv := fun _ _ => rfl

private def chainIsoComp {X Y Z : ChainComplex} (e₁ : ChainIso X Y) (e₂ : ChainIso Y Z) :
    ChainIso X Z where
  toMap := ChainMap.comp e₂.toMap e₁.toMap
  invMap := ChainMap.comp e₁.invMap e₂.invMap
  left_inv := fun k x => by
    dsimp only [ChainMap.comp]
    rw [e₂.left_inv, e₁.left_inv]
  right_inv := fun k z => by
    dsimp only [ChainMap.comp]
    rw [e₁.right_inv, e₂.right_inv]

private def chainIsoSymm {X Y : ChainComplex} (e : ChainIso X Y) : ChainIso Y X where
  toMap := e.invMap
  invMap := e.toMap
  left_inv := e.right_inv
  right_inv := e.left_inv

private def chainHomotopyOfEq {X Y : ChainComplex} {f g : ChainMap X Y}
    (heq : ∀ (k : Int) (x : (X.obj k).Carrier), (f.f k).toFun x = (g.f k).toFun x) :
    ChainHomotopy f g where
  h := fun k => ⟨fun _ => (Y.obj (k - 1)).zero, fun _ _ => ((Y.obj (k - 1)).zero_add _).symm⟩
  homotopy_eq := fun k x => by
    rw [heq k x, ab_add_right_neg, ab_map_zero, castDeg_zero, castDeg_zero, (Y.obj k).zero_add]

/-! ### Part 1: Double Mapping Cone & Cone-Fiber Fubini Isomorphisms -/

private def doubleConeIso {A B C D : ChainComplex}
    (f : ChainMap A B) (g : ChainMap C D)
    (α : ChainMap A C) (β : ChainMap B D)
    (hsq : ∀ (k : Int) (a : (A.obj k).Carrier),
      (g.f k).toFun ((α.f k).toFun a) = (β.f k).toFun ((f.f k).toFun a)) :
    ChainIso (cone (coneMap f g α β hsq))
             (cone (coneMap α β f g (fun k a => (hsq k a).symm))) where
  toMap :=
    { f := fun k =>
        ⟨fun p => (((A.obj (k + 1 + 1)).neg p.1.1, p.2.1), (p.1.2, p.2.2)),
         fun p q => by
           apply Prod.ext
           · exact Prod.ext (ab_neg_add (A.obj (k + 1 + 1)) p.1.1 q.1.1) rfl
           · rfl⟩
      comm := fun k p => by
        rcases p with ⟨⟨a, b⟩, ⟨c, d⟩⟩
        apply Prod.ext
        · apply Prod.ext
          · dsimp only [cone, coneMap, prodAb2]
            rw [ab_neg_neg, ab_map_neg, ab_neg_neg]
          · dsimp only [cone, coneMap, prodAb2]
            rw [ab_map_neg, ab_neg_add, ab_neg_neg]
        · apply Prod.ext
          · dsimp only [cone, coneMap, prodAb2]
            rw [ab_map_neg, ab_neg_add]
          · dsimp only [cone, coneMap, prodAb2]
            let G := D.obj (k + 1)
            rw [← G.add_assoc, G.add_comm ((g.f (k + 1)).toFun c) ((β.f (k + 1)).toFun b), G.add_assoc] }
  invMap :=
    { f := fun k =>
        ⟨fun p => (((A.obj (k + 1 + 1)).neg p.1.1, p.2.1), (p.1.2, p.2.2)),
         fun p q => by
           apply Prod.ext
           · exact Prod.ext (ab_neg_add (A.obj (k + 1 + 1)) p.1.1 q.1.1) rfl
           · rfl⟩
      comm := fun k p => by
        rcases p with ⟨⟨a, c⟩, ⟨b, d⟩⟩
        apply Prod.ext
        · apply Prod.ext
          · dsimp only [cone, coneMap, prodAb2]
            rw [ab_neg_neg, ab_map_neg, ab_neg_neg]
          · dsimp only [cone, coneMap, prodAb2]
            rw [ab_map_neg, ab_neg_add, ab_neg_neg]
        · apply Prod.ext
          · dsimp only [cone, coneMap, prodAb2]
            rw [ab_map_neg, ab_neg_add]
          · dsimp only [cone, coneMap, prodAb2]
            let G := D.obj (k + 1)
            rw [← G.add_assoc, G.add_comm ((β.f (k + 1)).toFun b) ((g.f (k + 1)).toFun c), G.add_assoc] }
  left_inv := fun k p => by
    rcases p with ⟨⟨a, b⟩, ⟨c, d⟩⟩
    exact Prod.ext (Prod.ext (ab_neg_neg (A.obj (k + 1 + 1)) a) rfl) rfl
  right_inv := fun k p => by
    rcases p with ⟨⟨a, c⟩, ⟨b, d⟩⟩
    exact Prod.ext (Prod.ext (ab_neg_neg (A.obj (k + 1 + 1)) a) rfl) rfl

private def coneFibIso {A B C D : ChainComplex}
    (f : ChainMap A B) (g : ChainMap C D)
    (α : ChainMap A C) (β : ChainMap B D)
    (hsq : ∀ (k : Int) (a : (A.obj k).Carrier),
      (g.f k).toFun ((α.f k).toFun a) = (β.f k).toFun ((f.f k).toFun a)) :
    ChainIso (cone (fibMap f g α β hsq))
             (fib (coneMap α β f g (fun k a => (hsq k a).symm))) where
  toMap :=
    { f := fun k =>
        ⟨fun p => ((p.1.1, p.2.1),
                   (castDeg B (show k + 1 - 1 = k - 1 + 1 by omega)
                     ((B.obj (k + 1 - 1)).neg p.1.2), p.2.2)),
         fun p q => by
           rcases p with ⟨⟨a1, b1⟩, ⟨c1, d1⟩⟩
           rcases q with ⟨⟨a2, b2⟩, ⟨c2, d2⟩⟩
           apply Prod.ext
           · rfl
           · apply Prod.ext
             · change castDeg B (show k + 1 - 1 = k - 1 + 1 by omega)
                   ((B.obj (k + 1 - 1)).neg ((B.obj (k + 1 - 1)).add b1 b2)) =
                 (B.obj (k - 1 + 1)).add
                   (castDeg B (show k + 1 - 1 = k - 1 + 1 by omega) ((B.obj (k + 1 - 1)).neg b1))
                   (castDeg B (show k + 1 - 1 = k - 1 + 1 by omega) ((B.obj (k + 1 - 1)).neg b2))
               rw [ab_neg_add, castDeg_add]
             · rfl⟩
      comm := fun k p => by
        rcases p with ⟨⟨a, b⟩, ⟨c, d⟩⟩
        apply Prod.ext
        · rfl
        · change castDeg (cone β) (Int.add_sub_cancel k 1).symm
            (((cone β).obj k).neg (((cone β).obj k).add
              (((coneMap α β f g (fun k a => (hsq k a).symm)).f k).toFun (a, c))
              (castDeg (cone β) (Int.sub_add_cancel k 1)
                (((cone β).d (k - 1)).toFun
                  (castDeg B (show k + 1 - 1 = k - 1 + 1 by omega) ((B.obj (k + 1 - 1)).neg b), d))))) = _
          rw [castDeg_cone, castDeg_cone]
          apply Prod.ext
          · dsimp only [cone, fib, coneMap, fibMap, prodAb2]
            simp only [castDeg_neg, castDeg_add, castDeg_d, castDeg_trans, ab_map_neg, ab_neg_neg]
          · dsimp only [cone, fib, coneMap, fibMap, prodAb2]
            simp only [castDeg_neg, castDeg_add, castDeg_map, castDeg_trans,
                       ab_map_neg, ab_neg_add, ab_neg_neg]
            let G := D.obj (k + 1 - 1)
            change G.add (G.neg (castDeg D (show k = k + 1 - 1 by omega) ((g.f k).toFun c)))
                (G.add ((β.f (k + 1 - 1)).toFun b)
                  (G.neg (castDeg D (show k - 1 + 1 = k + 1 - 1 by omega) ((D.d (k - 1)).toFun d)))) =
              G.add ((β.f (k + 1 - 1)).toFun b)
                (G.add (G.neg (castDeg D (show k = k + 1 - 1 by omega) ((g.f k).toFun c)))
                  (G.neg (castDeg D (show k - 1 + 1 = k + 1 - 1 by omega) ((D.d (k - 1)).toFun d))))
            rw [← G.add_assoc, G.add_comm (G.neg (castDeg D (show k = k + 1 - 1 by omega) ((g.f k).toFun c))),
                G.add_assoc] }
  invMap :=
    { f := fun k =>
        ⟨fun p => ((p.1.1,
                    castDeg B (show k - 1 + 1 = k + 1 - 1 by omega)
                      ((B.obj (k - 1 + 1)).neg p.2.1)),
                   (p.1.2, p.2.2)),
         fun p q => by
           rcases p with ⟨⟨a1, c1⟩, ⟨b1, d1⟩⟩
           rcases q with ⟨⟨a2, c2⟩, ⟨b2, d2⟩⟩
           apply Prod.ext
           · apply Prod.ext
             · rfl
             · change castDeg B (show k - 1 + 1 = k + 1 - 1 by omega)
                   ((B.obj (k - 1 + 1)).neg ((B.obj (k - 1 + 1)).add b1 b2)) =
                 (B.obj (k + 1 - 1)).add
                   (castDeg B (show k - 1 + 1 = k + 1 - 1 by omega) ((B.obj (k - 1 + 1)).neg b1))
                   (castDeg B (show k - 1 + 1 = k + 1 - 1 by omega) ((B.obj (k - 1 + 1)).neg b2))
               rw [ab_neg_add, castDeg_add]
           · rfl⟩
      comm := fun k p => by
        rcases p with ⟨⟨a, c⟩, ⟨b, d⟩⟩
        apply Prod.ext
        · apply Prod.ext
          · rfl
          · change ((B.obj (k + 1 + 1 - 1)).neg
              (castDeg B (Int.add_sub_cancel (k + 1) 1).symm
                ((B.obj (k + 1)).neg
                  ((B.obj (k + 1)).add ((f.f (k + 1)).toFun a)
                    (castDeg B (Int.sub_add_cancel (k + 1) 1)
                      ((B.d (k + 1 - 1)).toFun
                        (castDeg B (show k - 1 + 1 = k + 1 - 1 by omega)
                          ((B.obj (k - 1 + 1)).neg b)))))))) =
              castDeg B (show k + 1 - 1 + 1 = k + 1 + 1 - 1 by omega)
                ((B.obj (k + 1 - 1 + 1)).neg
                  (castDeg (cone β) (Int.add_sub_cancel k 1).symm
                    (((cone β).obj k).neg (((cone β).obj k).add
                      (((coneMap α β f g (fun k a => (hsq k a).symm)).f k).toFun (a, c))
                      (castDeg (cone β) (Int.sub_add_cancel k 1)
                        (((cone β).d (k - 1)).toFun (b, d)))))).1)
            rw [castDeg_cone, castDeg_cone]
            dsimp only [cone, coneMap, prodAb2]
            simp only [castDeg_neg, castDeg_add, castDeg_d, castDeg_trans, ab_map_neg, ab_neg_neg]
        · apply Prod.ext
          · rfl
          · change (D.obj (k + 1 - 1)).add
                ((β.f (k + 1 - 1)).toFun (castDeg B (show k - 1 + 1 = k + 1 - 1 by omega)
                  ((B.obj (k - 1 + 1)).neg b)))
                (castDeg D (Int.add_sub_cancel k 1).symm
                  ((D.obj k).neg ((D.obj k).add ((g.f k).toFun c)
                    (castDeg D (Int.sub_add_cancel k 1) ((D.d (k - 1)).toFun d))))) =
              (castDeg (cone β) (Int.add_sub_cancel k 1).symm
                (((cone β).obj k).neg (((cone β).obj k).add
                  (((coneMap α β f g (fun k a => (hsq k a).symm)).f k).toFun (a, c))
                  (castDeg (cone β) (Int.sub_add_cancel k 1)
                    (((cone β).d (k - 1)).toFun (b, d)))))).2
            rw [castDeg_cone, castDeg_cone]
            dsimp only [cone, coneMap, prodAb2]
            simp only [castDeg_neg, castDeg_add, castDeg_map, castDeg_trans,
                       ab_map_neg, ab_neg_add]
            let G := D.obj (k + 1 - 1)
            rw [← G.add_assoc,
                G.add_comm (G.neg (castDeg D (show k - 1 + 1 = k + 1 - 1 by omega) ((β.f (k - 1 + 1)).toFun b))),
                G.add_assoc] }
  left_inv := fun k p => by
    rcases p with ⟨⟨a, b⟩, ⟨c, d⟩⟩
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · dsimp only
        rw [castDeg_neg, castDeg_trans]
        exact ab_neg_neg (B.obj (k + 1 - 1)) b
    · rfl
  right_inv := fun k p => by
    rcases p with ⟨⟨a, c⟩, ⟨b, d⟩⟩
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · dsimp only
        rw [castDeg_neg, castDeg_trans]
        exact ab_neg_neg (B.obj (k - 1 + 1)) b
      · rfl

/-! ### Part 2: Homotopy Colimit of a Direct Tower of Triangles & Constant Tower -/

private noncomputable def suppBound {F : Nat → AbGroup} (s : (coprodAb F).Carrier) : Nat :=
  Classical.choose s.property

private lemma suppBound_spec {F : Nat → AbGroup} (s : (coprodAb F).Carrier) :
    ∀ n : Nat, suppBound s ≤ n → s.val n = (F n).zero :=
  Classical.choose_spec s.property

private def coprodConeIso {X Y : DirectTower} (U : DirectTowerMap X Y) :
    ChainIso (coprodComplex (coneDirectTower U).obj) (cone (coprodChainMap U.u)) where
  toMap :=
    { f := fun k =>
        ⟨fun s =>
          (⟨fun n => (s.val n).1,
            let ⟨N, hN⟩ := s.property
            ⟨N, fun n hn => congrArg Prod.fst (hN n hn)⟩⟩,
           ⟨fun n => (s.val n).2,
            let ⟨N, hN⟩ := s.property
            ⟨N, fun n hn => congrArg Prod.snd (hN n hn)⟩⟩),
         fun _ _ => rfl⟩
      comm := fun _ _ => rfl }
  invMap :=
    { f := fun k =>
        ⟨fun p =>
          ⟨fun n => (p.1.val n, p.2.val n),
           let ⟨N1, hN1⟩ := p.1.property
           let ⟨N2, hN2⟩ := p.2.property
           ⟨max N1 N2, fun n hn =>
             Prod.ext (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn))
                      (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn))⟩⟩,
         fun _ _ => rfl⟩
      comm := fun _ _ => rfl }
  left_inv := fun _ _ => by
    apply Subtype.ext; funext n; rfl
  right_inv := fun _ _ => by
    apply Prod.ext <;> (apply Subtype.ext; funext n; rfl)

private def hocolimConeToDoubleCone {X Y : DirectTower} (U : DirectTowerMap X Y) :
    ChainIso (hocolim (coneDirectTower U))
             (cone (coneMap (coprodChainMap U.u) (coprodChainMap U.u)
                            (hocolimShiftMap X) (hocolimShiftMap Y)
                            (fun k a => by
                              apply Subtype.ext; funext n
                              cases n with
                              | zero => rfl
                              | succ m =>
                                dsimp only [coprodChainMap, hocolimShiftMap, coprodComplex, coprodAb]
                                rw [((U.u (m + 1)).f k).map_add, ab_map_neg, U.comm m k (a.val m)]))) where
  toMap :=
    { f := fun k =>
        ⟨fun p => (((coprodConeIso U).toMap.f (k + 1)).toFun p.1,
                   ((coprodConeIso U).toMap.f k).toFun p.2),
         fun p q => Prod.ext (((coprodConeIso U).toMap.f (k + 1)).map_add p.1 q.1)
                             (((coprodConeIso U).toMap.f k).map_add p.2 q.2)⟩
      comm := fun k p => by
        apply Prod.ext
        · apply Prod.ext <;> (apply Subtype.ext; funext n; rfl)
        · apply Prod.ext <;> (apply Subtype.ext; funext n; cases n <;> rfl) }
  invMap :=
    { f := fun k =>
        ⟨fun p => (((coprodConeIso U).invMap.f (k + 1)).toFun p.1,
                   ((coprodConeIso U).invMap.f k).toFun p.2),
         fun p q => Prod.ext (((coprodConeIso U).invMap.f (k + 1)).map_add p.1 q.1)
                             (((coprodConeIso U).invMap.f k).map_add p.2 q.2)⟩
      comm := fun k p => by
        apply Prod.ext
        · apply Subtype.ext; funext n; rfl
        · apply Subtype.ext; funext n; cases n <;> rfl }
  left_inv := fun k p =>
    Prod.ext ((coprodConeIso U).left_inv (k + 1) p.1) ((coprodConeIso U).left_inv k p.2)
  right_inv := fun k p =>
    Prod.ext ((coprodConeIso U).right_inv (k + 1) p.1) ((coprodConeIso U).right_inv k p.2)

private def hocolimTowerTriangleIso {X Y : DirectTower} (U : DirectTowerMap X Y) :
    TriangleIso (hocolimTowerTriangle U) (standardTriangle (hocolimMap U)) where
  eX := chainIsoId (hocolim X)
  eY := chainIsoId (hocolim Y)
  eZ := chainIsoComp (hocolimConeToDoubleCone U)
    (doubleConeIso (coprodChainMap U.u) (coprodChainMap U.u)
                   (hocolimShiftMap X) (hocolimShiftMap Y)
                   (fun k a => by
                     apply Subtype.ext; funext n
                     cases n with
                     | zero => rfl
                     | succ m =>
                       dsimp only [coprodChainMap, hocolimShiftMap, coprodComplex, coprodAb]
                       rw [((U.u (m + 1)).f k).map_add, ab_map_neg, U.comm m k (a.val m)]))
  comm_u := fun _ _ => rfl
  comm_v := fun k y => by
    apply Prod.ext
    · apply Prod.ext
      · apply Subtype.ext; funext n
        exact (ab_neg_zero ((X.obj n).obj (k + 1 + 1))).symm
      · rfl
    · rfl
  comm_w := fun _ _ => rfl

/-- Finite sum `∑_{i = 0}^{n - 1} f i` in an `AbGroup`. -/
private def abSum (A : AbGroup) (f : Nat → A.Carrier) : Nat → A.Carrier
  | 0 => A.zero
  | n + 1 => A.add (abSum A f n) (f n)

private lemma abSum_add (A : AbGroup) (f g : Nat → A.Carrier) (n : Nat) :
    abSum A (fun i => A.add (f i) (g i)) n = A.add (abSum A f n) (abSum A g n) := by
  induction n with
  | zero => exact (A.zero_add A.zero).symm
  | succ m ih =>
    dsimp only [abSum]
    rw [ih, ab_add_four]

private lemma abSum_map {A B : AbGroup} (φ : AbHom A B) (f : Nat → A.Carrier) (n : Nat) :
    φ.toFun (abSum A f n) = abSum B (fun i => φ.toFun (f i)) n := by
  induction n with
  | zero => exact ab_map_zero φ
  | succ m ih =>
    dsimp only [abSum]
    rw [φ.map_add, ih]

private lemma abSum_congr (A : AbGroup) (f g : Nat → A.Carrier) (n : Nat)
    (h : ∀ i, i < n → f i = g i) : abSum A f n = abSum A g n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp only [abSum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

private lemma abSum_shift (A : AbGroup) (f : Nat → A.Carrier) (len : Nat) :
    abSum A f (len + 1) = A.add (f 0) (abSum A (fun j => f (j + 1)) len) := by
  induction len with
  | zero =>
    dsimp only [abSum]; rw [A.zero_add, A.add_zero]
  | succ l ih =>
    change A.add (abSum A f (l + 1)) (f (l + 1)) =
      A.add (f 0) (A.add (abSum A (fun j => f (j + 1)) l) (f (l + 1)))
    rw [ih, A.add_assoc]

private lemma abSum_ge (A : AbGroup) (f : Nat → A.Carrier) (N M : Nat)
    (hNM : N ≤ M) (hsupp : ∀ i, N ≤ i → f i = A.zero) :
    abSum A f M = abSum A f N := by
  induction M with
  | zero =>
    have hN : N = 0 := Nat.eq_zero_of_le_zero hNM
    subst hN; rfl
  | succ m ih =>
    by_cases h : N ≤ m
    · dsimp only [abSum]
      rw [ih h, hsupp m h, A.add_zero]
    · have hEq : N = m + 1 := by omega
      subst hEq; rfl

private lemma abSum_telescope (A : AbGroup) (x : Nat → A.Carrier) (n : Nat) :
    abSum A (fun i => match i with | 0 => x 0 | j + 1 => A.add (x (j + 1)) (A.neg (x j))) (n + 1) =
      x n := by
  induction n with
  | zero =>
    dsimp only [abSum]
    exact A.zero_add (x 0)
  | succ m ih =>
    change A.add (abSum A (fun i => match i with | 0 => x 0 | j + 1 => A.add (x (j + 1)) (A.neg (x j))) (m + 1))
      (A.add (x (m + 1)) (A.neg (x m))) = x (m + 1)
    rw [ih, A.add_comm (x (m + 1)), ← A.add_assoc, ab_add_right_neg, A.zero_add]

private lemma abSum_tail_shift (A : AbGroup) (x : Nat → A.Carrier) (n len : Nat) :
    abSum A (fun j => A.add (x (n + 1 + j)) (A.neg (x (n + j)))) len =
      A.add (x (n + len)) (A.neg (x n)) := by
  induction len with
  | zero =>
    dsimp only [abSum]
    exact (ab_add_right_neg A (x n)).symm
  | succ m ih =>
    dsimp only [abSum]
    rw [ih]
    have h1 : n + 1 + m = n + (m + 1) := by omega
    rw [h1, A.add_comm (x (n + (m + 1))), ← A.add_assoc, A.add_comm (x (n + m)) (A.neg (x n)),
        A.add_assoc (A.neg (x n)), ab_add_right_neg, A.add_zero, A.add_comm]

/-- Tail sum `∑_{j = n + 1}^{suppBound y - 1} y j`, independent of any bound `≥ suppBound y`. -/
private noncomputable def tailSum (A : AbGroup) (y : (coprodAb (fun _ => A)).Carrier) (n : Nat) :
    A.Carrier :=
  abSum A (fun j => y.val (n + 1 + j)) (suppBound y - (n + 1))

private lemma tailSum_eq_any_bound (A : AbGroup) (y : (coprodAb (fun _ => A)).Carrier)
    (n M : Nat) (hM : ∀ i, M ≤ i → y.val i = A.zero) :
    tailSum A y n = abSum A (fun j => y.val (n + 1 + j)) (M - (n + 1)) := by
  let K := max (suppBound y) M
  dsimp only [tailSum]
  have h1 : abSum A (fun j => y.val (n + 1 + j)) (K - (n + 1)) =
      abSum A (fun j => y.val (n + 1 + j)) (suppBound y - (n + 1)) :=
    abSum_ge A _ _ _ (by omega) (fun j hj => suppBound_spec y (n + 1 + j) (by omega))
  have h2 : abSum A (fun j => y.val (n + 1 + j)) (K - (n + 1)) =
      abSum A (fun j => y.val (n + 1 + j)) (M - (n + 1)) :=
    abSum_ge A _ _ _ (by omega) (fun j hj => hM (n + 1 + j) (by omega))
  exact h1.symm.trans h2

private lemma tailSum_zero_ge (A : AbGroup) (y : (coprodAb (fun _ => A)).Carrier)
    (n : Nat) (hn : suppBound y ≤ n) : tailSum A y n = A.zero := by
  dsimp only [tailSum]
  have h0 : suppBound y - (n + 1) = 0 := by omega
  rw [h0]; rfl

private lemma tailSum_add (A : AbGroup) (y₁ y₂ : (coprodAb (fun _ => A)).Carrier) (n : Nat) :
    tailSum A ((coprodAb (fun _ => A)).add y₁ y₂) n =
      A.add (tailSum A y₁ n) (tailSum A y₂ n) := by
  let M := max (suppBound y₁) (suppBound y₂)
  have hM1 : ∀ i, M ≤ i → y₁.val i = A.zero :=
    fun i hi => suppBound_spec y₁ i (Nat.le_trans (Nat.le_max_left _ _) hi)
  have hM2 : ∀ i, M ≤ i → y₂.val i = A.zero :=
    fun i hi => suppBound_spec y₂ i (Nat.le_trans (Nat.le_max_right _ _) hi)
  have hM12 : ∀ i, M ≤ i → ((coprodAb (fun _ => A)).add y₁ y₂).val i = A.zero := fun i hi => by
    dsimp only [coprodAb]
    rw [hM1 i hi, hM2 i hi, A.zero_add]
  rw [tailSum_eq_any_bound A ((coprodAb (fun _ => A)).add y₁ y₂) n M hM12,
      tailSum_eq_any_bound A y₁ n M hM1,
      tailSum_eq_any_bound A y₂ n M hM2]
  exact abSum_add A (fun j => y₁.val (n + 1 + j)) (fun j => y₂.val (n + 1 + j)) (M - (n + 1))

private lemma tailSum_succ_sub (A : AbGroup) (y : (coprodAb (fun _ => A)).Carrier) (n : Nat) :
    A.add (tailSum A y (n + 1)) (A.neg (tailSum A y n)) = A.neg (y.val (n + 1)) := by
  let M := max (suppBound y) (n + 2)
  have hM : ∀ i, M ≤ i → y.val i = A.zero :=
    fun i hi => suppBound_spec y i (Nat.le_trans (Nat.le_max_left _ _) hi)
  rw [tailSum_eq_any_bound A y (n + 1) M hM,
      tailSum_eq_any_bound A y n M hM]
  have hsplit : M - (n + 1) = (M - (n + 2)) + 1 := by omega
  rw [hsplit, abSum_shift A (fun j => y.val (n + 1 + j)) (M - (n + 2))]
  have hcongr : abSum A (fun j => y.val (n + 1 + (j + 1))) (M - (n + 2)) =
      abSum A (fun j => y.val (n + 1 + 1 + j)) (M - (n + 2)) := by
    refine abSum_congr A _ _ _ (fun j _ => ?_)
    have : n + 1 + (j + 1) = n + 1 + 1 + j := by omega
    rw [this]
  rw [hcongr, ab_neg_add, A.add_comm (A.neg (y.val (n + 1 + 0))), ← A.add_assoc,
      ab_add_right_neg, A.zero_add]

private lemma tailSum_zero_eq (A : AbGroup) (y : (coprodAb (fun _ => A)).Carrier) :
    tailSum A y 0 = A.add (abSum A y.val (suppBound y)) (A.neg (y.val 0)) := by
  let M := max (suppBound y) 1
  have hM : ∀ i, M ≤ i → y.val i = A.zero :=
    fun i hi => suppBound_spec y i (Nat.le_trans (Nat.le_max_left _ _) hi)
  rw [tailSum_eq_any_bound A y 0 M hM,
      ← abSum_ge A y.val (suppBound y) M (Nat.le_max_left _ _) (suppBound_spec y)]
  have hsplit : M = (M - 1) + 1 := by omega
  have hshiftM : abSum A y.val M = A.add (y.val 0) (abSum A (fun j => y.val (j + 1)) (M - 1)) := by
    have h := abSum_shift A y.val (M - 1)
    rw [← hsplit] at h
    exact h
  rw [hshiftM, A.add_comm (y.val 0), A.add_assoc, ab_add_right_neg, A.add_zero]
  refine abSum_congr A _ _ _ (fun j _ => ?_)
  have : 0 + 1 + j = j + 1 := by omega
  rw [this]

private noncomputable def hocolimConstEquiv (X : ChainComplex) :
    ChainHomotopyEquiv (hocolim (constDirectTower X)) X where
  toMap :=
    { f := fun k =>
        ⟨fun p => abSum (X.obj k) p.2.val (suppBound p.2),
         fun p q => by
           rcases p with ⟨_, y1⟩
           rcases q with ⟨_, y2⟩
           let A := X.obj k
           let y12 : (coprodAb (fun _ => A)).Carrier := (coprodAb (fun _ => A)).add y1 y2
           let M := max (max (suppBound y1) (suppBound y2)) (suppBound y12)
           have hM1 : suppBound y1 ≤ M := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
           have hM2 : suppBound y2 ≤ M := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
           have hM12 : suppBound y12 ≤ M := Nat.le_max_right _ _
           change abSum A y12.val (suppBound y12) =
             A.add (abSum A y1.val (suppBound y1)) (abSum A y2.val (suppBound y2))
           rw [← abSum_ge A y12.val (suppBound y12) M hM12 (suppBound_spec y12),
               ← abSum_ge A y1.val (suppBound y1) M hM1 (suppBound_spec y1),
               ← abSum_ge A y2.val (suppBound y2) M hM2 (suppBound_spec y2)]
           exact abSum_add A y1.val y2.val M⟩
      comm := fun k p => by
        rcases p with ⟨x, y⟩
        let A := X.obj (k + 1)
        let s : (coprodAb (fun _ => A)).Carrier :=
          ((coprodAb (fun _ => A)).add
            (((hocolimShiftMap (constDirectTower X)).f (k + 1)).toFun x)
            (((coprodComplex (constDirectTower X).obj).d k).toFun y))
        let M := max (max (suppBound x + 1) (suppBound y)) (suppBound s)
        have hM1 : suppBound x + 1 ≤ M := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
        have hM2 : suppBound y ≤ M := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
        have hMs : suppBound s ≤ M := Nat.le_max_right _ _
        change (X.d k).toFun (abSum (X.obj k) y.val (suppBound y)) = abSum A s.val (suppBound s)
        symm
        rw [← abSum_ge A s.val (suppBound s) M hMs (suppBound_spec s)]
        let f1 : Nat → A.Carrier := (((hocolimShiftMap (constDirectTower X)).f (k + 1)).toFun x).val
        let f2 : Nat → A.Carrier := (((coprodComplex (constDirectTower X).obj).d k).toFun y).val
        change abSum A (fun n => A.add (f1 n) (f2 n)) M = _
        rw [abSum_add A f1 f2 M]
        have htel : abSum A (fun n => (((hocolimShiftMap (constDirectTower X)).f (k + 1)).toFun x).val n) M = A.zero := by
          have hMpos : M = (M - 1) + 1 := by omega
          rw [hMpos]
          have hcongr : abSum A (fun n => (((hocolimShiftMap (constDirectTower X)).f (k + 1)).toFun x).val n) ((M - 1) + 1) =
              abSum A (fun n => match n with | 0 => x.val 0 | m + 1 => A.add (x.val (m + 1)) (A.neg (x.val m))) ((M - 1) + 1) := by
            refine abSum_congr A _ _ _ (fun i _ => ?_)
            cases i <;> rfl
          rw [hcongr, abSum_telescope A x.val (M - 1)]
          exact suppBound_spec x (M - 1) (by omega)
        rw [htel, A.zero_add]
        change abSum (X.obj (k + 1)) (fun i => (X.d k).toFun (y.val i)) M = _
        rw [← abSum_map (X.d k) y.val M,
            abSum_ge (X.obj k) y.val (suppBound y) M hM2 (suppBound_spec y)] }
  invMap :=
    { f := fun k =>
        ⟨fun z =>
          (((coprodComplex (constDirectTower X).obj).obj (k + 1)).zero,
           ⟨fun n => match n with | 0 => z | _ + 1 => (X.obj k).zero,
            ⟨1, fun n hn => by cases n with | zero => omega | succ _ => rfl⟩⟩),
         fun z₁ z₂ => by
           apply Prod.ext
           · apply Subtype.ext; funext n; exact ((X.obj (k + 1)).zero_add _).symm
           · apply Subtype.ext; funext n; cases n with
             | zero => rfl
             | succ _ => exact ((X.obj k).zero_add _).symm⟩
      comm := fun k z => by
        apply Prod.ext
        · apply Subtype.ext; funext n
          dsimp only [hocolim, cone, coprodComplex, coprodAb, constDirectTower]
          rw [ab_map_zero, ab_neg_zero]
        · apply Subtype.ext; funext n
          dsimp only [hocolim, cone, coprodComplex, coprodAb, hocolimShiftMap, constDirectTower, ChainMap.id]
          cases n with
          | zero => rw [(X.obj (k + 1)).zero_add]
          | succ _ =>
            dsimp only
            rw [ab_neg_zero, (X.obj (k + 1)).zero_add, ab_map_zero, (X.obj (k + 1)).zero_add] }
  left_homotopy :=
    { h := fun k =>
        ⟨fun ⟨_, y⟩ =>
          (⟨fun n => castDeg X (Int.sub_add_cancel k 1).symm (tailSum (X.obj k) y n),
            ⟨suppBound y, fun n hn => by
              change castDeg X (Int.sub_add_cancel k 1).symm (tailSum (X.obj k) y n) = (X.obj (k - 1 + 1)).zero
              rw [tailSum_zero_ge (X.obj k) y n hn, castDeg_zero]⟩⟩,
           ((coprodComplex (constDirectTower X).obj).obj (k - 1)).zero),
         fun ⟨_, y1⟩ ⟨_, y2⟩ => by
           let y1' : (coprodAb (fun _ => X.obj k)).Carrier := y1
           let y2' : (coprodAb (fun _ => X.obj k)).Carrier := y2
           apply Prod.ext
           · apply Subtype.ext; funext n
             change castDeg X (Int.sub_add_cancel k 1).symm (tailSum (X.obj k) ((coprodAb (fun _ => X.obj k)).add y1' y2') n) =
               (X.obj (k - 1 + 1)).add (castDeg X (Int.sub_add_cancel k 1).symm (tailSum (X.obj k) y1' n))
                 (castDeg X (Int.sub_add_cancel k 1).symm (tailSum (X.obj k) y2' n))
             rw [tailSum_add, castDeg_add]
           · apply Subtype.ext; funext n
             exact ((X.obj (k - 1)).zero_add _).symm⟩
      homotopy_eq := fun k ⟨x, y⟩ => by
        apply Prod.ext
        · apply Subtype.ext; funext n
          dsimp only [ChainMap.comp, ChainMap.id]
          have h1 : ∀ {k₁ k₂ : Int} (h : k₁ = k₂)
              (q : ((hocolim (constDirectTower X)).obj k₁).Carrier),
              ((castDeg (hocolim (constDirectTower X)) h q).1).val n =
                castDeg X (congrArg (· + 1) h) (q.1.val n) := by
            intro k₁ k₂ h q; cases h; rfl
          change ((X.obj (k + 1)).add (X.obj (k + 1)).zero ((X.obj (k + 1)).neg (x.val n))) =
            (X.obj (k + 1)).add
              (((castDeg (hocolim (constDirectTower X)) (Int.sub_add_cancel k 1) _).1).val n)
              (((castDeg (hocolim (constDirectTower X)) (Int.add_sub_cancel k 1) _).1).val n)
          rw [(X.obj (k + 1)).zero_add, h1, h1]
          dsimp only
          let A := X.obj (k + 1)
          have hcast_neg_d :
              castDeg X (congrArg (· + 1) (Int.sub_add_cancel k 1))
                ((X.obj (k - 1 + 1 + 1)).neg ((X.d (k - 1 + 1)).toFun
                  (castDeg X (Int.sub_add_cancel k 1).symm (tailSum (X.obj k) y n)))) =
              A.neg ((X.d k).toFun (tailSum (X.obj k) y n)) := by
            rw [castDeg_neg, castDeg_d, castDeg_trans]; rfl
          change A.neg (x.val n) =
            A.add (castDeg X (congrArg (· + 1) (Int.sub_add_cancel k 1))
                    ((X.obj (k - 1 + 1 + 1)).neg ((X.d (k - 1 + 1)).toFun
                      (castDeg X (Int.sub_add_cancel k 1).symm (tailSum (X.obj k) y n)))))
                  (castDeg X (congrArg (· + 1) (Int.add_sub_cancel k 1))
                    (castDeg X (Int.sub_add_cancel (k + 1) 1).symm
                      (tailSum A
                        ((coprodAb (fun _ => A)).add
                          (((hocolimShiftMap (constDirectTower X)).f (k + 1)).toFun x)
                          (((coprodComplex (constDirectTower X).obj).d k).toFun y)) n)))
          rw [hcast_neg_d]
          have hcast_tail :
              castDeg X (congrArg (· + 1) (Int.add_sub_cancel k 1))
                (castDeg X (Int.sub_add_cancel (k + 1) 1).symm
                  (tailSum A
                    ((coprodAb (fun _ => A)).add
                      (((hocolimShiftMap (constDirectTower X)).f (k + 1)).toFun x)
                      (((coprodComplex (constDirectTower X).obj).d k).toFun y)) n)) =
              A.add (tailSum A (((hocolimShiftMap (constDirectTower X)).f (k + 1)).toFun x) n)
                    (tailSum A (((coprodComplex (constDirectTower X).obj).d k).toFun y) n) := by
            rw [castDeg_trans]; exact tailSum_add A _ _ n
          rw [hcast_tail]
          have htail_d :
              tailSum A (((coprodComplex (constDirectTower X).obj).d k).toFun y) n =
                (X.d k).toFun (tailSum (X.obj k) y n) := by
            have hM : ∀ i, suppBound y ≤ i → (((coprodComplex (constDirectTower X).obj).d k).toFun y).val i = A.zero := by
              intro i hi
              dsimp only [coprodComplex, constDirectTower]
              rw [suppBound_spec y i hi]
              exact ab_map_zero (X.d k)
            rw [tailSum_eq_any_bound A _ n (suppBound y) hM]
            dsimp only [tailSum]
            exact (abSum_map (X.d k) (fun j => y.val (n + 1 + j)) (suppBound y - (n + 1))).symm
          have htail_shift :
              tailSum A (((hocolimShiftMap (constDirectTower X)).f (k + 1)).toFun x) n =
                A.neg (x.val n) := by
            let M := max (suppBound x + 1) (n + 1)
            have hM : ∀ i, M ≤ i → (((hocolimShiftMap (constDirectTower X)).f (k + 1)).toFun x).val i = A.zero := by
              intro i hi
              cases i with
              | zero => omega
              | succ m =>
                dsimp only [hocolimShiftMap, constDirectTower, ChainMap.id]
                rw [suppBound_spec x (m + 1) (by omega), suppBound_spec x m (by omega)]
                change A.add A.zero (A.neg A.zero) = A.zero
                rw [ab_neg_zero, A.zero_add]
            rw [tailSum_eq_any_bound A _ n M hM]
            have hcongr : abSum A (fun j => (((hocolimShiftMap (constDirectTower X)).f (k + 1)).toFun x).val (n + 1 + j)) (M - (n + 1)) =
                abSum A (fun j => A.add (x.val (n + 1 + j)) (A.neg (x.val (n + j)))) (M - (n + 1)) := by
              refine abSum_congr A _ _ _ (fun j _ => ?_)
              have hsucc : n + 1 + j = (n + j) + 1 := by omega
              rw [hsucc]; rfl
            rw [hcongr, abSum_tail_shift A x.val n (M - (n + 1))]
            have hge : suppBound x ≤ n + (M - (n + 1)) := by omega
            rw [suppBound_spec x _ hge]
            exact A.zero_add (A.neg (x.val n))
          rw [htail_d, htail_shift, A.add_comm (A.neg (x.val n)), ← A.add_assoc,
              A.add_left_neg, A.zero_add]
        · apply Subtype.ext; funext n
          dsimp only [ChainMap.comp, ChainMap.id]
          have h2 : ∀ {k₁ k₂ : Int} (h : k₁ = k₂)
              (q : ((hocolim (constDirectTower X)).obj k₁).Carrier),
              ((castDeg (hocolim (constDirectTower X)) h q).2).val n =
                castDeg X h (q.2.val n) := by
            intro k₁ k₂ h q; cases h; rfl
          have h2a := h2 (Int.sub_add_cancel k 1) (((hocolim (constDirectTower X)).d (k - 1)).toFun
            (⟨fun m => castDeg X (Int.sub_add_cancel k 1).symm (tailSum (X.obj k) y m),
              ⟨suppBound y, fun m hm => by
                change castDeg X (Int.sub_add_cancel k 1).symm (tailSum (X.obj k) y m) = (X.obj (k - 1 + 1)).zero
                rw [tailSum_zero_ge (X.obj k) y m hm, castDeg_zero]⟩⟩,
             ((coprodComplex (constDirectTower X).obj).obj (k - 1)).zero))
          have h2b := h2 (Int.add_sub_cancel k 1)
            (⟨fun m => castDeg X (Int.sub_add_cancel (k + 1) 1).symm
                (tailSum (X.obj (k + 1)) ((((hocolim (constDirectTower X)).d k).toFun (x, y)).2) m),
              ⟨suppBound ((((hocolim (constDirectTower X)).d k).toFun (x, y)).2), fun m hm => by
                change castDeg X (Int.sub_add_cancel (k + 1) 1).symm (tailSum (X.obj (k + 1)) _ m) = (X.obj (k + 1 - 1 + 1)).zero
                rw [tailSum_zero_ge (X.obj (k + 1)) _ m hm, castDeg_zero]⟩⟩,
             ((coprodComplex (constDirectTower X).obj).obj (k + 1 - 1)).zero)
          have h2b' := Eq.trans h2b (castDeg_zero X (Int.add_sub_cancel k 1))
          refine Eq.trans ?_ (Eq.trans (congrArg₂ (X.obj k).add h2a h2b') ((X.obj k).add_zero _)).symm
          cases n with
          | zero =>
            change (X.obj k).add (abSum (X.obj k) y.val (suppBound y)) ((X.obj k).neg (y.val 0)) =
              castDeg X (Int.sub_add_cancel k 1)
                ((X.obj (k - 1 + 1)).add (castDeg X (Int.sub_add_cancel k 1).symm (tailSum (X.obj k) y 0))
                  ((X.d (k - 1)).toFun (X.obj (k - 1)).zero))
            rw [ab_map_zero, (X.obj (k - 1 + 1)).add_zero, castDeg_trans]
            exact (tailSum_zero_eq (X.obj k) y).symm
          | succ m =>
            change (X.obj k).add (X.obj k).zero ((X.obj k).neg (y.val (m + 1))) =
              castDeg X (Int.sub_add_cancel k 1)
                ((X.obj (k - 1 + 1)).add
                  ((X.obj (k - 1 + 1)).add (castDeg X (Int.sub_add_cancel k 1).symm (tailSum (X.obj k) y (m + 1)))
                    ((X.obj (k - 1 + 1)).neg (castDeg X (Int.sub_add_cancel k 1).symm (tailSum (X.obj k) y m))))
                  ((X.d (k - 1)).toFun (X.obj (k - 1)).zero))
            rw [ab_map_zero, (X.obj (k - 1 + 1)).add_zero, castDeg_add, castDeg_neg,
                castDeg_trans, castDeg_trans, (X.obj k).zero_add]
            exact (tailSum_succ_sub (X.obj k) y m).symm }
  right_homotopy := chainHomotopyOfEq (fun k z => by
    dsimp only [ChainMap.comp, ChainMap.id]
    let s : (coprodAb (fun _ => X.obj k)).Carrier :=
      ⟨fun n => match n with | 0 => z | _ + 1 => (X.obj k).zero,
       ⟨1, fun n hn => by cases n with | zero => omega | succ _ => rfl⟩⟩
    let M := max (suppBound s) 1
    change abSum (X.obj k) s.val (suppBound s) = z
    rw [← abSum_ge (X.obj k) s.val (suppBound s) M (Nat.le_max_left _ _) (suppBound_spec s),
        abSum_ge (X.obj k) s.val 1 M (Nat.le_max_right _ _) (fun i hi => by
          cases i with | zero => omega | succ _ => rfl)]
    dsimp only [abSum, s]
    exact (X.obj k).zero_add z)

/-! ### Part 3: Homotopy Limit of an Inverse Tower of Triangles, Constant Tower & lim¹ -/

private def prodConeIso {X Y : InverseTower} (U : InverseTowerMap X Y) :
    ChainIso (prodComplex (coneInverseTower U).obj) (cone (prodChainMap U.u)) where
  toMap :=
    { f := fun _ => ⟨fun s => (fun n => (s n).1, fun n => (s n).2), fun _ _ => rfl⟩
      comm := fun _ _ => rfl }
  invMap :=
    { f := fun _ => ⟨fun p n => (p.1 n, p.2 n), fun _ _ => rfl⟩
      comm := fun _ _ => rfl }
  left_inv := fun _ _ => rfl
  right_inv := fun _ _ => rfl

private def holimConeToFibCone {X Y : InverseTower} (U : InverseTowerMap X Y) :
    ChainIso (holim (coneInverseTower U))
             (fib (coneMap (prodChainMap U.u) (prodChainMap U.u)
                           (holimShiftMap X) (holimShiftMap Y)
                           (fun k a => by
                             funext n
                             dsimp only [prodChainMap, holimShiftMap, prodComplex, prodAb]
                             rw [((U.u n).f k).map_add, ab_map_neg, U.comm n k (a (n + 1))]))) where
  toMap :=
    { f := fun k =>
        ⟨fun p => (((prodConeIso U).toMap.f k).toFun p.1,
                   ((prodConeIso U).toMap.f (k - 1)).toFun p.2),
         fun p q => Prod.ext (((prodConeIso U).toMap.f k).map_add p.1 q.1)
                             (((prodConeIso U).toMap.f (k - 1)).map_add p.2 q.2)⟩
      comm := fun k p => by
        apply Prod.ext
        · rfl
        · have hc : ∀ {k₁ k₂ : Int} (h : k₁ = k₂)
              (q : ((prodComplex (coneInverseTower U).obj).obj k₁).Carrier) (n : Nat),
              (castDeg (prodComplex (coneInverseTower U).obj) h q n).1 =
                castDeg (X.obj n) (congrArg (· + 1) h) (q n).1 ∧
              (castDeg (prodComplex (coneInverseTower U).obj) h q n).2 =
                castDeg (Y.obj n) h (q n).2 := by
            intro k₁ k₂ h q n; cases h; exact ⟨rfl, rfl⟩
          change castDeg (cone (prodChainMap U.u)) (Int.add_sub_cancel k 1).symm _ = _
          rw [castDeg_cone]
          apply Prod.ext
          · funext n
            change castDeg (prodComplex X.obj) (congrArg (· + 1) (Int.add_sub_cancel k 1).symm) _ n =
              (castDeg (prodComplex (coneInverseTower U).obj) (Int.add_sub_cancel k 1).symm _ n).1
            rw [castDeg_prodComplex, (hc _ _ n).1]
            apply congrArg (castDeg (X.obj n) (congrArg (· + 1) (Int.add_sub_cancel k 1).symm))
            apply congrArg ((X.obj n).obj (k + 1)).neg
            change ((X.obj n).obj (k + 1)).add _ _ = ((X.obj n).obj (k + 1)).add _ _
            apply congrArg (((X.obj n).obj (k + 1)).add _)
            change (castDeg (cone (prodChainMap U.u)) (Int.sub_add_cancel k 1) _).1 n =
              (castDeg (prodComplex (coneInverseTower U).obj) (Int.sub_add_cancel k 1) _ n).1
            rw [castDeg_cone]
            dsimp only
            rw [castDeg_prodComplex, (hc _ _ n).1]
            rfl
          · funext n
            change castDeg (prodComplex Y.obj) (Int.add_sub_cancel k 1).symm _ n =
              (castDeg (prodComplex (coneInverseTower U).obj) (Int.add_sub_cancel k 1).symm _ n).2
            rw [castDeg_prodComplex, (hc _ _ n).2]
            apply congrArg (castDeg (Y.obj n) (Int.add_sub_cancel k 1).symm)
            apply congrArg ((Y.obj n).obj k).neg
            change ((Y.obj n).obj k).add _ _ = ((Y.obj n).obj k).add _ _
            apply congrArg (((Y.obj n).obj k).add _)
            change (castDeg (cone (prodChainMap U.u)) (Int.sub_add_cancel k 1) _).2 n =
              (castDeg (prodComplex (coneInverseTower U).obj) (Int.sub_add_cancel k 1) _ n).2
            rw [castDeg_cone]
            dsimp only
            rw [castDeg_prodComplex, (hc _ _ n).2]
            rfl }
  invMap :=
    { f := fun k =>
        ⟨fun p => (((prodConeIso U).invMap.f k).toFun p.1,
                   ((prodConeIso U).invMap.f (k - 1)).toFun p.2),
         fun p q => Prod.ext (((prodConeIso U).invMap.f k).map_add p.1 q.1)
                             (((prodConeIso U).invMap.f (k - 1)).map_add p.2 q.2)⟩
      comm := fun k p => by
        apply Prod.ext
        · rfl
        · funext n
          have hc : ∀ {k₁ k₂ : Int} (h : k₁ = k₂)
              (q : ((prodComplex (coneInverseTower U).obj).obj k₁).Carrier),
              castDeg (prodComplex (coneInverseTower U).obj) h q n =
                (castDeg (X.obj n) (congrArg (· + 1) h) (q n).1,
                 castDeg (Y.obj n) h (q n).2) := by
            intro k₁ k₂ h q; cases h; rfl
          change castDeg (prodComplex (coneInverseTower U).obj) (Int.add_sub_cancel k 1).symm _ n =
            (((prodConeIso U).invMap.f (k + 1 - 1)).toFun
              (castDeg (cone (prodChainMap U.u)) (Int.add_sub_cancel k 1).symm _)) n
          rw [hc, castDeg_cone]
          apply Prod.ext
          · change castDeg (X.obj n) (congrArg (· + 1) (Int.add_sub_cancel k 1).symm) _ =
              castDeg (prodComplex X.obj) (congrArg (· + 1) (Int.add_sub_cancel k 1).symm) _ n
            rw [castDeg_prodComplex]
            apply congrArg (castDeg (X.obj n) (congrArg (· + 1) (Int.add_sub_cancel k 1).symm))
            apply congrArg ((X.obj n).obj (k + 1)).neg
            change ((X.obj n).obj (k + 1)).add _ _ = ((X.obj n).obj (k + 1)).add _ _
            apply congrArg (((X.obj n).obj (k + 1)).add _)
            change (castDeg (prodComplex (coneInverseTower U).obj) (Int.sub_add_cancel k 1) _ n).1 =
              (castDeg (cone (prodChainMap U.u)) (Int.sub_add_cancel k 1) _).1 n
            rw [hc, castDeg_cone]
            dsimp only
            rw [castDeg_prodComplex]
            rfl
          · change castDeg (Y.obj n) (Int.add_sub_cancel k 1).symm _ =
              castDeg (prodComplex Y.obj) (Int.add_sub_cancel k 1).symm _ n
            rw [castDeg_prodComplex]
            apply congrArg (castDeg (Y.obj n) (Int.add_sub_cancel k 1).symm)
            apply congrArg ((Y.obj n).obj k).neg
            change ((Y.obj n).obj k).add _ _ = ((Y.obj n).obj k).add _ _
            apply congrArg (((Y.obj n).obj k).add _)
            change (castDeg (prodComplex (coneInverseTower U).obj) (Int.sub_add_cancel k 1) _ n).2 =
              (castDeg (cone (prodChainMap U.u)) (Int.sub_add_cancel k 1) _).2 n
            rw [hc, castDeg_cone]
            dsimp only
            rw [castDeg_prodComplex]
            rfl }
  left_inv := fun _ _ => rfl
  right_inv := fun _ _ => rfl

private def holimTowerTriangleIso {X Y : InverseTower} (U : InverseTowerMap X Y) :
    TriangleIso (holimTowerTriangle U) (standardTriangle (holimMap U)) where
  eX := chainIsoId (holim X)
  eY := chainIsoId (holim Y)
  eZ := chainIsoComp (holimConeToFibCone U)
    (chainIsoSymm (coneFibIso (holimShiftMap X) (holimShiftMap Y)
                              (prodChainMap U.u) (prodChainMap U.u)
                              (fun k a => by
                                funext n
                                dsimp only [prodChainMap, holimShiftMap, prodComplex, prodAb]
                                rw [((U.u n).f k).map_add, ab_map_neg, U.comm n k (a (n + 1))])))
  comm_u := fun _ _ => rfl
  comm_v := fun k y => by
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · funext n
        change ((X.obj n).obj (k + 1 - 1)).zero =
          castDeg (prodComplex X.obj) (show k - 1 + 1 = k + 1 - 1 by omega)
            (((prodComplex X.obj).obj (k - 1 + 1)).neg (fun m => ((X.obj m).obj (k - 1 + 1)).zero)) n
        rw [castDeg_prodComplex]
        exact (ab_neg_zero ((X.obj n).obj (k - 1 + 1)) ▸ castDeg_zero (X.obj n) (show k - 1 + 1 = k + 1 - 1 by omega)).symm
    · rfl
  comm_w := fun k p => by
    apply Prod.ext
    · rfl
    · funext n
      exact castDeg_prodComplex X.obj (show k - 1 + 1 = k + 1 - 1 by omega)
        (fun m => ((X.obj m).obj (k - 1 + 1)).neg (p.2 m).1) n

private lemma abSum_prefix_telescope (A : AbGroup) (x : Nat → A.Carrier) (n : Nat) :
    abSum A (fun j => A.add (x j) (A.neg (x (j + 1)))) n =
      A.add (x 0) (A.neg (x n)) := by
  induction n with
  | zero =>
    dsimp only [abSum]
    exact (ab_add_right_neg A (x 0)).symm
  | succ m ih =>
    dsimp only [abSum]
    rw [ih, A.add_assoc, ← A.add_assoc (A.neg (x m)), A.add_left_neg, A.zero_add]

private def holimConstEquiv (X : ChainComplex) :
    ChainHomotopyEquiv (holim (constInverseTower X)) X where
  toMap :=
    { f := fun k => ⟨fun p => p.1 0, fun _ _ => rfl⟩
      comm := fun _ _ => rfl }
  invMap :=
    { f := fun k =>
        ⟨fun z => (fun _ => z, fun _ => (X.obj (k - 1)).zero),
         fun _ _ => Prod.ext rfl (funext fun _ => ((X.obj (k - 1)).zero_add _).symm)⟩
      comm := fun k z => by
        apply Prod.ext
        · rfl
        · funext n
          change castDeg (prodComplex (constInverseTower X).obj) (Int.add_sub_cancel k 1).symm
            (((prodComplex (constInverseTower X).obj).obj k).neg
              (((prodComplex (constInverseTower X).obj).obj k).add
                (fun _ => (X.obj k).add z ((X.obj k).neg z))
                (castDeg (prodComplex (constInverseTower X).obj) (Int.sub_add_cancel k 1)
                  (fun _ => (X.d (k - 1)).toFun (X.obj (k - 1)).zero)))) n = (X.obj (k + 1 - 1)).zero
          rw [castDeg_prodComplex]
          have hinner : castDeg (prodComplex (constInverseTower X).obj) (Int.sub_add_cancel k 1)
              (((prodComplex (constInverseTower X).obj).d (k - 1)).toFun
                (fun _ => (X.obj (k - 1)).zero)) n =
              castDeg X (Int.sub_add_cancel k 1) ((X.d (k - 1)).toFun (X.obj (k - 1)).zero) :=
            castDeg_prodComplex (constInverseTower X).obj (Int.sub_add_cancel k 1) _ n
          change castDeg X (Int.add_sub_cancel k 1).symm
            ((X.obj k).neg ((X.obj k).add ((X.obj k).add z ((X.obj k).neg z))
              (castDeg (prodComplex (constInverseTower X).obj) (Int.sub_add_cancel k 1)
                (((prodComplex (constInverseTower X).obj).d (k - 1)).toFun
                  (fun _ => (X.obj (k - 1)).zero)) n))) = _
          rw [hinner, ab_map_zero, castDeg_zero,
              (X.obj k).add_zero, ab_add_right_neg, ab_neg_zero, castDeg_zero] }
  left_homotopy :=
    { h := fun k =>
        ⟨fun ⟨_, y⟩ => (fun n => (X.obj (k - 1)).neg (abSum (X.obj (k - 1)) y n),
                        fun _ => (X.obj (k - 1 - 1)).zero),
         fun ⟨_, y1⟩ ⟨_, y2⟩ => by
           let y1' : Nat → (X.obj (k - 1)).Carrier := y1
           let y2' : Nat → (X.obj (k - 1)).Carrier := y2
           apply Prod.ext
           · funext n
             change (X.obj (k - 1)).neg (abSum (X.obj (k - 1)) (fun j => (X.obj (k - 1)).add (y1' j) (y2' j)) n) =
               (X.obj (k - 1)).add ((X.obj (k - 1)).neg (abSum (X.obj (k - 1)) y1' n))
                                   ((X.obj (k - 1)).neg (abSum (X.obj (k - 1)) y2' n))
             rw [abSum_add (X.obj (k - 1)) y1' y2' n, ab_neg_add]
           · funext _
             exact ((X.obj (k - 1 - 1)).zero_add _).symm⟩
      homotopy_eq := fun k ⟨x, y⟩ => by
        apply Prod.ext
        · funext n
          have h1 : ∀ {k₁ k₂ : Int} (h : k₁ = k₂)
              (q : ((holim (constInverseTower X)).obj k₁).Carrier),
              (castDeg (holim (constInverseTower X)) h q).1 n = castDeg X h (q.1 n) := by
            intro k₁ k₂ h q; cases h; rfl
          change (X.obj k).add (x 0) ((X.obj k).neg (x n)) =
            (X.obj k).add
              ((castDeg (holim (constInverseTower X)) (Int.sub_add_cancel k 1) _).1 n)
              ((castDeg (holim (constInverseTower X)) (Int.add_sub_cancel k 1) _).1 n)
          rw [h1, h1]
          dsimp only
          let A := X.obj k
          have hterm1 :
              castDeg X (Int.sub_add_cancel k 1)
                ((X.d (k - 1)).toFun ((X.obj (k - 1)).neg (abSum (X.obj (k - 1)) y n))) =
              A.neg (abSum A (fun j => castDeg X (Int.sub_add_cancel k 1) ((X.d (k - 1)).toFun (y j))) n) := by
            rw [ab_map_neg, castDeg_neg, abSum_map (X.d (k - 1)) y n]
            have hcast_sum : ∀ {k₁ k₂ : Int} (h : k₁ = k₂) (f : Nat → (X.obj k₁).Carrier) (m : Nat),
                castDeg X h (abSum (X.obj k₁) f m) = abSum (X.obj k₂) (fun j => castDeg X h (f j)) m := by
              intro k₁ k₂ h f m; cases h; rfl
            rw [hcast_sum]
          have hterm2 :
              castDeg X (Int.add_sub_cancel k 1)
                ((X.obj (k + 1 - 1)).neg
                  (abSum (X.obj (k + 1 - 1))
                    ((((holim (constInverseTower X)).d k).toFun (x, y)).2) n)) =
              A.add (A.add (x 0) (A.neg (x n)))
                    (abSum A (fun j => castDeg X (Int.sub_add_cancel k 1) ((X.d (k - 1)).toFun (y j))) n) := by
            rw [castDeg_neg]
            have hcast_sum : ∀ {k₁ k₂ : Int} (h : k₁ = k₂) (f : Nat → (X.obj k₁).Carrier) (m : Nat),
                castDeg X h (abSum (X.obj k₁) f m) = abSum (X.obj k₂) (fun j => castDeg X h (f j)) m := by
              intro k₁ k₂ h f m; cases h; rfl
            let w : Nat → (X.obj (k + 1 - 1)).Carrier := (((holim (constInverseTower X)).d k).toFun (x, y)).2
            change A.neg (castDeg X (Int.add_sub_cancel k 1) (abSum (X.obj (k + 1 - 1)) w n)) = _
            rw [hcast_sum (Int.add_sub_cancel k 1) w n]
            have hcongr : abSum A (fun j => castDeg X (Int.add_sub_cancel k 1) (w j)) n =
                abSum A (fun j => A.neg (A.add (A.add (x j) (A.neg (x (j + 1))))
                  (castDeg X (Int.sub_add_cancel k 1) ((X.d (k - 1)).toFun (y j))))) n := by
              refine abSum_congr A _ _ _ (fun j _ => ?_)
              change castDeg X (Int.add_sub_cancel k 1)
                (castDeg (prodComplex (constInverseTower X).obj) (Int.add_sub_cancel k 1).symm _ j) = _
              rw [castDeg_prodComplex]
              let u : A.Carrier :=
                (((prodComplex (constInverseTower X).obj).obj k).neg
                  (((prodComplex (constInverseTower X).obj).obj k).add
                    (((holimShiftMap (constInverseTower X)).f k).toFun x)
                    (castDeg (prodComplex (constInverseTower X).obj) (Int.sub_add_cancel k 1)
                      (((prodComplex (constInverseTower X).obj).d (k - 1)).toFun y)))) j
              refine (castDeg_trans X (Int.add_sub_cancel k 1).symm (Int.add_sub_cancel k 1) u).trans ?_
              change A.neg (A.add (A.add (x j) (A.neg (x (j + 1))))
                (castDeg (prodComplex (constInverseTower X).obj) (Int.sub_add_cancel k 1) _ j)) = _
              rw [castDeg_prodComplex]; rfl
            rw [hcongr]
            have hneg_sum : ∀ (f : Nat → A.Carrier) (m : Nat),
                A.neg (abSum A (fun j => A.neg (f j)) m) = abSum A f m := by
              intro f m
              induction m with
              | zero => exact ab_neg_zero A
              | succ l ih =>
                dsimp only [abSum]
                rw [ab_neg_add, ih, ab_neg_neg]
            let x' : Nat → A.Carrier := x
            change A.neg (abSum A (fun j => A.neg (A.add (A.add (x' j) (A.neg (x' (j + 1))))
              (castDeg X (Int.sub_add_cancel k 1) ((X.d (k - 1)).toFun (y j))))) n) = _
            rw [hneg_sum, abSum_add, abSum_prefix_telescope A x' n]
          change A.add (x 0) (A.neg (x n)) =
            A.add (castDeg X (Int.sub_add_cancel k 1)
                    ((X.d (k - 1)).toFun ((X.obj (k - 1)).neg (abSum (X.obj (k - 1)) y n))))
                  (castDeg X (Int.add_sub_cancel k 1)
                    ((X.obj (k + 1 - 1)).neg
                      (abSum (X.obj (k + 1 - 1))
                        ((((holim (constInverseTower X)).d k).toFun (x, y)).2) n)))
          rw [hterm1, hterm2, A.add_comm (A.add (x 0) (A.neg (x n))),
              ← A.add_assoc, A.add_left_neg, A.zero_add]
        · funext n
          have h2 : ∀ {k₁ k₂ : Int} (h : k₁ = k₂)
              (q : ((holim (constInverseTower X)).obj k₁).Carrier),
              (castDeg (holim (constInverseTower X)) h q).2 n =
                castDeg X (congrArg (· - 1) h) (q.2 n) := by
            intro k₁ k₂ h q; cases h; rfl
          let B := X.obj (k - 1)
          change B.add B.zero (B.neg (y n)) =
            B.add
              ((castDeg (holim (constInverseTower X)) (Int.sub_add_cancel k 1) _).2 n)
              ((castDeg (holim (constInverseTower X)) (Int.add_sub_cancel k 1) _).2 n)
          rw [h2, h2]
          change B.add B.zero (B.neg (y n)) =
            B.add (castDeg X (congrArg (· - 1) (Int.sub_add_cancel k 1))
                    (castDeg (prodComplex (constInverseTower X).obj) (Int.add_sub_cancel (k - 1) 1).symm _ n))
                  (castDeg X (congrArg (· - 1) (Int.add_sub_cancel k 1)) (X.obj (k + 1 - 1 - 1)).zero)
          rw [castDeg_zero, B.zero_add, B.add_zero, castDeg_prodComplex]
          let v : B.Carrier :=
            (((prodComplex (constInverseTower X).obj).obj (k - 1)).neg
              (((prodComplex (constInverseTower X).obj).obj (k - 1)).add
                (((holimShiftMap (constInverseTower X)).f (k - 1)).toFun
                  (fun m => B.neg (abSum B y m)))
                (castDeg (prodComplex (constInverseTower X).obj) (Int.sub_add_cancel (k - 1) 1)
                  (((prodComplex (constInverseTower X).obj).d (k - 1 - 1)).toFun
                    (fun _ => (X.obj (k - 1 - 1)).zero))))) n
          refine Eq.trans ?_ (castDeg_trans X (Int.add_sub_cancel (k - 1) 1).symm (congrArg (· - 1) (Int.sub_add_cancel k 1)) v).symm
          have hcz : castDeg (prodComplex (constInverseTower X).obj) (Int.sub_add_cancel (k - 1) 1)
              (((prodComplex (constInverseTower X).obj).d (k - 1 - 1)).toFun
                (fun _ => (X.obj (k - 1 - 1)).zero)) n = B.zero := by
            rw [castDeg_prodComplex]
            change castDeg X (Int.sub_add_cancel (k - 1) 1) ((X.d (k - 1 - 1)).toFun (X.obj (k - 1 - 1)).zero) = B.zero
            rw [ab_map_zero, castDeg_zero]
          change B.neg (y n) =
            B.neg (B.add (B.add (B.neg (abSum B y n)) (B.neg (B.neg (abSum B y (n + 1)))))
              (castDeg (prodComplex (constInverseTower X).obj) (Int.sub_add_cancel (k - 1) 1)
                (((prodComplex (constInverseTower X).obj).d (k - 1 - 1)).toFun
                  (fun _ => (X.obj (k - 1 - 1)).zero)) n))
          rw [hcz, B.add_zero]
          dsimp only [abSum]
          rw [ab_neg_neg]; exact congrArg B.neg ((B.zero_add (y n)).symm.trans ((congrArg (fun t => B.add t (y n)) (B.add_left_neg (abSum B y n)).symm).trans (B.add_assoc (B.neg (abSum B y n)) (abSum B y n) (y n)))) }
  right_homotopy := chainHomotopyOfEq (fun _ _ => rfl)

/-- If `a n = c * a (n + 1)` for all `n` with `c ≥ 2`, then `a 0 = 0`. -/
private lemma int_infinite_div_zero (c : Int) (hc : 2 ≤ c) (a : Nat → Int)
    (hstep : ∀ n : Nat, a n = c * a (n + 1)) : a 0 = 0 := by
  have hpow : ∀ k : Nat, a 0 = c ^ k * a k := by
    intro k
    induction k with
    | zero =>
      rw [Int.pow_zero, Int.one_mul]
    | succ m ih =>
      rw [ih, hstep m, Int.pow_succ, Int.mul_assoc]
  exact Classical.byContradiction fun hne => by
    have hpos : 0 < (a 0).natAbs := Int.natAbs_pos.mpr hne
    have hpow_ge : ∀ k : Nat, k < c.natAbs ^ k := by
      intro k
      have hc2 : 2 ≤ c.natAbs := by omega
      induction k with
      | zero => rw [Nat.pow_zero]; omega
      | succ m ih =>
        have hmul : c.natAbs ^ (m + 1) = c.natAbs ^ m * c.natAbs := rfl
        rw [hmul]
        have h1 : (m + 1) * 2 ≤ c.natAbs ^ m * c.natAbs := by
          have hle1 : m + 1 ≤ c.natAbs ^ m := ih
          exact Nat.mul_le_mul hle1 hc2
        omega
    let k := (a 0).natAbs
    have heq := congrArg Int.natAbs (hpow k)
    rw [Int.natAbs_mul, Int.natAbs_pow] at heq
    have hnonzero_ak : (a k).natAbs ≠ 0 := by
      intro h0
      rw [h0, Nat.mul_zero] at heq
      omega
    have hge1 : 1 ≤ (a k).natAbs := Nat.pos_of_ne_zero hnonzero_ak
    have hle : c.natAbs ^ k ≤ c.natAbs ^ k * (a k).natAbs :=
      Nat.le_mul_of_pos_right _ hge1
    have hlt := hpow_ge k
    omega

private lemma timesTwo_d0_snd (x : ((prodComplex timesTwoTower.obj).obj 0).Carrier)
    (y : ((prodComplex timesTwoTower.obj).obj (0 - 1)).Carrier) (m : Nat) :
    let xi : Nat → Int := x
    ((((holim timesTwoTower).d 0).toFun (x, y)).2 m : Int) = 2 * xi (m + 1) - xi m := by
  intro xi
  have hcast1 :
      ((((holim timesTwoTower).d 0).toFun (x, y)).2 m : Int) =
      castDeg intDeg0 (Int.add_sub_cancel 0 1).symm
        ((intDeg0.obj 0).neg
          ((intDeg0.obj 0).add
            ((intDeg0.obj 0).add (x m) ((intDeg0.obj 0).neg ((intDeg0.obj 0).add (x (m + 1)) (x (m + 1)))))
            (castDeg intDeg0 (Int.sub_add_cancel 0 1) ((intDeg0.d (0 - 1)).toFun (y m))))) := by
    change castDeg (prodComplex timesTwoTower.obj) (Int.add_sub_cancel 0 1).symm _ m = _
    rw [castDeg_prodComplex]
    apply congrArg (castDeg intDeg0 (Int.add_sub_cancel 0 1).symm)
    apply congrArg (intDeg0.obj 0).neg
    apply congrArg ((intDeg0.obj 0).add _)
    change castDeg (prodComplex timesTwoTower.obj) (Int.sub_add_cancel 0 1) _ m = _
    rw [castDeg_prodComplex]
    rfl
  rw [hcast1]
  have h0 : castDeg intDeg0 (Int.sub_add_cancel 0 1) ((intDeg0.d (0 - 1)).toFun (y m)) =
      (intDeg0.obj 0).zero := by
    exact castDeg_zero intDeg0 (Int.sub_add_cancel 0 1)
  rw [h0]
  have hcast_id : ∀ (u : (intDeg0.obj 0).Carrier),
      castDeg intDeg0 (Int.add_sub_cancel 0 1).symm u = u := fun _ => rfl
  rw [hcast_id]
  change -((xi m + -(xi (m + 1) + xi (m + 1))) + 0) = 2 * xi (m + 1) - xi m
  omega

private lemma timesTwo_hasZeroH0 : HasZeroH0 (holim timesTwoTower) := by
  intro z hz
  refine ⟨((holim timesTwoTower).obj (-1)).zero, ?_⟩
  have h0 : castDeg (holim timesTwoTower) (by omega : (-1 : Int) + 1 = 0)
      (((holim timesTwoTower).d (-1)).toFun ((holim timesTwoTower).obj (-1)).zero) =
      ((holim timesTwoTower).obj 0).zero := by
    rw [ab_map_zero, castDeg_zero]
  rw [h0]
  rcases z with ⟨x, y⟩
  apply Prod.ext
  · funext n
    let xi : Nat → Int := x
    have hstep : ∀ m : Nat, xi m = 2 * xi (m + 1) := by
      intro m
      have h2 := congrFun (congrArg Prod.snd hz) m
      have h2' : ((((holim timesTwoTower).d 0).toFun (x, y)).2 m : Int) = (0 : Int) := h2
      rw [timesTwo_d0_snd x y m] at h2'
      change 2 * xi (m + 1) - xi m = 0 at h2'
      omega
    have hzero := int_infinite_div_zero 2 (by omega) (fun k => xi (n + k)) (fun k => by
      have h := hstep (n + k)
      have h1 : n + (k + 1) = n + k + 1 := by omega
      rw [h1]; exact h)
    exact hzero.symm
  · funext _
    rfl

private lemma timesTwo_hasNonzeroH1 : HasNonzeroH1 (holim timesTwoTower) := by
  let z2 : ((prodComplex timesTwoTower.obj).obj (1 - 1)).Carrier :=
    fun n => if n % 2 = 0 then (1 : Int) else (0 : Int)
  let z : ((holim timesTwoTower).obj 1).Carrier := (fun _ => (), z2)
  refine ⟨z, ?_, ?_⟩
  · apply Prod.ext <;> (funext _; rfl)
  · intro y hy
    rcases y with ⟨x, u⟩
    let xi : Nat → Int := x
    have hrec : ∀ m : Nat, 2 * xi (m + 1) - xi m = if m % 2 = 0 then (1 : Int) else (0 : Int) := by
      intro m
      have h2 := congrFun (congrArg Prod.snd hy) m
      have h2' : ((((holim timesTwoTower).d 0).toFun (x, u)).2 m : Int) =
          (if m % 2 = 0 then (1 : Int) else (0 : Int)) := h2
      rw [timesTwo_d0_snd x u m] at h2'
      exact h2'
    have hstep : ∀ m : Nat, (3 * xi (2 * m) - 1) = 4 * (3 * xi (2 * (m + 1)) - 1) := by
      intro m
      have heven := hrec (2 * m)
      have hodd := hrec (2 * m + 1)
      have hme : (2 * m) % 2 = 0 := by omega
      have hmo : (2 * m + 1) % 2 ≠ 0 := by omega
      rw [if_pos hme] at heven
      rw [if_neg hmo] at hodd
      have h2m2 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
      rw [h2m2]
      omega
    have hzero := int_infinite_div_zero 4 (by omega) (fun m => 3 * xi (2 * m) - 1) hstep
    omega

end OMA.S_mo_110360

theorem OMA.solution : type_of% @OMA.S_mo_110360.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro A B C D f g α β hsq
    exact ⟨⟨OMA.S_mo_110360.doubleConeIso f g α β hsq⟩,
           ⟨OMA.S_mo_110360.coneFibIso f g α β hsq⟩⟩
  · intro X Y U
    exact ⟨⟨OMA.S_mo_110360.hocolimTowerTriangleIso U⟩,
           ⟨_, _, OMA.S_mo_110360.hocolimMap U, ⟨OMA.S_mo_110360.hocolimTowerTriangleIso U⟩⟩⟩
  · intro X
    exact ⟨OMA.S_mo_110360.hocolimConstEquiv X⟩
  · intro X Y U
    exact ⟨⟨OMA.S_mo_110360.holimTowerTriangleIso U⟩,
           ⟨_, _, OMA.S_mo_110360.holimMap U, ⟨OMA.S_mo_110360.holimTowerTriangleIso U⟩⟩⟩
  · intro X
    exact ⟨OMA.S_mo_110360.holimConstEquiv X⟩
  · exact OMA.S_mo_110360.timesTwo_hasZeroH0
  · exact OMA.S_mo_110360.timesTwo_hasNonzeroH1
