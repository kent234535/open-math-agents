import OMAStatements.S_mo_402528

namespace OMA

open S_mo_402528

/-! ## Section 1: Universal Comonadic Bar Resolution & Extra Degeneracy -/

private def eqHom {C : Cat} {X Y : C.Obj} (h : X = Y) : C.Hom X Y :=
  h ▸ C.id X

private theorem eqHom_rfl {C : Cat} (X : C.Obj) : eqHom (rfl : X = X) = C.id X := rfl

private theorem eqHom_map {C D : Cat} (F : S_mo_402528.Functor C D) {X Y : C.Obj} (h : X = Y) :
    F.map (eqHom h) = eqHom (congrArg F.obj h) := by
  cases h; exact F.map_id _

private def comonadFaceRaw {C D : Cat} {L : S_mo_402528.Functor C D}
    {R : S_mo_402528.Functor D C} (A : Adjunction L R) (k : Nat) :
    (i : Nat) → (X : D.Obj) →
      D.Hom ((iterFunctor (compFunctor R L) (k + 1 + i)).obj X)
            ((iterFunctor (compFunctor R L) (k + i)).obj X)
  | 0, X => A.counit.app ((iterFunctor (compFunctor R L) k).obj X)
  | i + 1, X => (compFunctor R L).map (comonadFaceRaw A k i X)

private def comonadDegenRaw {C D : Cat} {L : S_mo_402528.Functor C D}
    {R : S_mo_402528.Functor D C} (A : Adjunction L R) (k : Nat) :
    (i : Nat) → (X : D.Obj) →
      D.Hom ((iterFunctor (compFunctor R L) (k + 1 + i)).obj X)
            ((iterFunctor (compFunctor R L) (k + 2 + i)).obj X)
  | 0, X => L.map (A.unit.app (R.obj ((iterFunctor (compFunctor R L) k).obj X)))
  | i + 1, X => (compFunctor R L).map (comonadDegenRaw A k i X)

private theorem comonad_counit_left {C D : Cat} {L : S_mo_402528.Functor C D}
    {R : S_mo_402528.Functor D C} (A : Adjunction L R) (Y : D.Obj) :
    D.comp (L.map (A.unit.app (R.obj Y))) (A.counit.app ((compFunctor R L).obj Y)) =
    D.id ((compFunctor R L).obj Y) :=
  A.left_triangle (R.obj Y)

private theorem comonad_counit_right {C D : Cat} {L : S_mo_402528.Functor C D}
    {R : S_mo_402528.Functor D C} (A : Adjunction L R) (Y : D.Obj) :
    D.comp (L.map (A.unit.app (R.obj Y))) ((compFunctor R L).map (A.counit.app Y)) =
    D.id ((compFunctor R L).obj Y) := by
  exact (L.map_comp (A.unit.app (R.obj Y)) (R.map (A.counit.app Y))).symm.trans
    ((congrArg L.map (A.right_triangle Y)).trans (L.map_id (R.obj Y)))

private theorem comonad_coassoc {C D : Cat} {L : S_mo_402528.Functor C D}
    {R : S_mo_402528.Functor D C} (A : Adjunction L R) (Y : D.Obj) :
    D.comp (L.map (A.unit.app (R.obj Y)))
      (L.map (A.unit.app (R.obj ((compFunctor R L).obj Y)))) =
    D.comp (L.map (A.unit.app (R.obj Y)))
      ((compFunctor R L).map (L.map (A.unit.app (R.obj Y)))) := by
  exact (L.map_comp (A.unit.app (R.obj Y)) (A.unit.app ((compFunctor L R).obj (R.obj Y)))).symm.trans
    ((congrArg L.map (A.unit.natural (A.unit.app (R.obj Y)))).trans
      (L.map_comp (A.unit.app (R.obj Y)) ((compFunctor L R).map (A.unit.app (R.obj Y)))))

private def barFace {C D : Cat} {L : S_mo_402528.Functor C D}
    {R : S_mo_402528.Functor D C} (A : Adjunction L R) (X : D.Obj)
    (n : Nat) (i : Fin (n + 2)) :
    D.Hom ((iterFunctor (compFunctor R L) (n + 2)).obj X)
          ((iterFunctor (compFunctor R L) (n + 1)).obj X) :=
  let k := n + 1 - i.1
  have hk1 : k + 1 + i.1 = n + 2 := by omega
  have hk2 : k + i.1 = n + 1 := by omega
  D.comp (eqHom (congrArg (fun m => (iterFunctor (compFunctor R L) m).obj X) hk1.symm))
    (D.comp (comonadFaceRaw A k i.1 X)
      (eqHom (congrArg (fun m => (iterFunctor (compFunctor R L) m).obj X) hk2)))

private def barDegen {C D : Cat} {L : S_mo_402528.Functor C D}
    {R : S_mo_402528.Functor D C} (A : Adjunction L R) (X : D.Obj)
    (n : Nat) (i : Fin (n + 1)) :
    D.Hom ((iterFunctor (compFunctor R L) (n + 1)).obj X)
          ((iterFunctor (compFunctor R L) (n + 2)).obj X) :=
  let k := n - i.1
  have hk1 : k + 1 + i.1 = n + 1 := by omega
  have hk2 : k + 2 + i.1 = n + 2 := by omega
  D.comp (eqHom (congrArg (fun m => (iterFunctor (compFunctor R L) m).obj X) hk1.symm))
    (D.comp (comonadDegenRaw A k i.1 X)
      (eqHom (congrArg (fun m => (iterFunctor (compFunctor R L) m).obj X) hk2)))

private theorem barFace_eq_raw {C D : Cat} {L : S_mo_402528.Functor C D}
    {R : S_mo_402528.Functor D C} (A : Adjunction L R) (X : D.Obj)
    (n : Nat) (i : Fin (n + 2)) (k : Nat) (hk : k + i.1 = n + 1) :
    barFace A X n i =
    D.comp (eqHom (congrArg (fun m => (iterFunctor (compFunctor R L) m).obj X) (by omega : n + 2 = k + 1 + i.1)))
      (D.comp (comonadFaceRaw A k i.1 X)
        (eqHom (congrArg (fun m => (iterFunctor (compFunctor R L) m).obj X) hk))) := by
  have heq : n + 1 - i.1 = k := by omega
  unfold barFace
  cases heq
  rfl

private theorem barDegen_eq_raw {C D : Cat} {L : S_mo_402528.Functor C D}
    {R : S_mo_402528.Functor D C} (A : Adjunction L R) (X : D.Obj)
    (n : Nat) (i : Fin (n + 1)) (k : Nat) (hk : k + i.1 = n) :
    barDegen A X n i =
    D.comp (eqHom (congrArg (fun m => (iterFunctor (compFunctor R L) m).obj X) (by omega : n + 1 = k + 1 + i.1)))
      (D.comp (comonadDegenRaw A k i.1 X)
        (eqHom (congrArg (fun m => (iterFunctor (compFunctor R L) m).obj X) (by omega : k + 2 + i.1 = n + 2)))) := by
  have heq : n - i.1 = k := by omega
  unfold barDegen
  cases heq
  rfl

private theorem barFace_succ {C D : Cat} {L : S_mo_402528.Functor C D}
    {R : S_mo_402528.Functor D C} (A : Adjunction L R) (X : D.Obj)
    (n : Nat) (i : Fin (n + 2)) :
    barFace A X (n + 1) i.succ = (compFunctor R L).map (barFace A X n i) := by
  let k := n + 1 - i.1
  have hk : k + i.1 = n + 1 := by omega
  have hk' : k + i.succ.1 = n + 2 := by change k + (i.1 + 1) = n + 2; omega
  rw [barFace_eq_raw A X (n + 1) i.succ k hk', barFace_eq_raw A X n i k hk]
  rw [(compFunctor R L).map_comp, (compFunctor R L).map_comp, eqHom_map, eqHom_map]
  rfl

private theorem barDegen_succ {C D : Cat} {L : S_mo_402528.Functor C D}
    {R : S_mo_402528.Functor D C} (A : Adjunction L R) (X : D.Obj)
    (n : Nat) (i : Fin (n + 1)) :
    barDegen A X (n + 1) i.succ = (compFunctor R L).map (barDegen A X n i) := by
  let k := n - i.1
  have hk : k + i.1 = n := by omega
  have hk' : k + i.succ.1 = n + 1 := by change k + (i.1 + 1) = n + 1; omega
  rw [barDegen_eq_raw A X (n + 1) i.succ k hk', barDegen_eq_raw A X n i k hk]
  rw [(compFunctor R L).map_comp, (compFunctor R L).map_comp, eqHom_map, eqHom_map]
  rfl

private theorem barFace_zero {C D : Cat} {L : S_mo_402528.Functor C D}
    {R : S_mo_402528.Functor D C} (A : Adjunction L R) (X : D.Obj) (n : Nat) :
    barFace A X n ⟨0, Nat.zero_lt_succ _⟩ =
    A.counit.app ((iterFunctor (compFunctor R L) (n + 1)).obj X) := by
  rw [barFace_eq_raw A X n ⟨0, Nat.zero_lt_succ _⟩ (n + 1) (Nat.add_zero _)]
  rw [eqHom_rfl, eqHom_rfl, D.comp_id, D.id_comp]
  rfl

private theorem barDegen_zero {C D : Cat} {L : S_mo_402528.Functor C D}
    {R : S_mo_402528.Functor D C} (A : Adjunction L R) (X : D.Obj) (n : Nat) :
    barDegen A X n ⟨0, Nat.zero_lt_succ _⟩ =
    L.map (A.unit.app (R.obj ((iterFunctor (compFunctor R L) n).obj X))) := by
  rw [barDegen_eq_raw A X n ⟨0, Nat.zero_lt_succ _⟩ n (Nat.add_zero _)]
  rw [eqHom_rfl, eqHom_rfl, D.comp_id, D.id_comp]
  rfl

private theorem barFace_zero_one {C D : Cat} {L : S_mo_402528.Functor C D}
    {R : S_mo_402528.Functor D C} (A : Adjunction L R) (X : D.Obj) :
    barFace A X 0 ⟨1, Nat.lt_succ_self 1⟩ = (compFunctor R L).map (A.counit.app X) := by
  rw [barFace_eq_raw A X 0 ⟨1, Nat.lt_succ_self 1⟩ 0 rfl, eqHom_rfl, eqHom_rfl, D.comp_id, D.id_comp]
  rfl

private theorem bar_face_face {C D : Cat} {L : S_mo_402528.Functor C D}
    {R : S_mo_402528.Functor D C} (A : Adjunction L R) (X : D.Obj) :
    ∀ (n : Nat) (i j : Fin (n + 2)), i.1 ≤ j.1 →
      D.comp (barFace A X (n + 1) j.succ) (barFace A X n i) =
      D.comp (barFace A X (n + 1) i.castSucc) (barFace A X n j) := by
  intro n
  induction n with
  | zero =>
    intro i j hij
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ =>
      have h0 : (⟨0, Nat.zero_lt_two⟩ : Fin 2).castSucc = ⟨0, Nat.zero_lt_succ 2⟩ := rfl
      rw [barFace_succ, h0, barFace_zero, barFace_zero]
      exact A.counit.natural (A.counit.app ((iterFunctor (compFunctor R L) 1).obj X))
    | ⟨0, _⟩, ⟨1, _⟩ =>
      have h0 : (⟨0, Nat.zero_lt_two⟩ : Fin 2).castSucc = ⟨0, Nat.zero_lt_succ 2⟩ := rfl
      rw [barFace_succ, h0, barFace_zero, barFace_zero]
      exact A.counit.natural (barFace A X 0 ⟨1, Nat.lt_succ_self 1⟩)
    | ⟨1, _⟩, ⟨0, _⟩ => exact absurd hij (Nat.not_succ_le_zero 0)
    | ⟨1, _⟩, ⟨1, _⟩ =>
      have h1 : (⟨1, Nat.lt_succ_self 1⟩ : Fin 2).castSucc = (⟨0, Nat.zero_lt_two⟩ : Fin 2).succ := rfl
      rw [h1, barFace_succ, barFace_succ, barFace_zero_one, barFace_zero]
      exact ((compFunctor R L).map_comp _ _).symm.trans
        ((congrArg (compFunctor R L).map (A.counit.natural (A.counit.app X))).trans
          ((compFunctor R L).map_comp _ _))
  | succ n ih =>
    intro i j hij
    match i with
    | ⟨0, _⟩ =>
      have h0 : (⟨0, Nat.zero_lt_succ _⟩ : Fin (n + 3)).castSucc = ⟨0, Nat.zero_lt_succ _⟩ := rfl
      rw [barFace_succ, h0, barFace_zero, barFace_zero]
      exact A.counit.natural (barFace A X (n + 1) j)
    | ⟨i' + 1, hi'⟩ =>
      match j with
      | ⟨0, _⟩ => exact absurd hij (Nat.not_succ_le_zero _)
      | ⟨j' + 1, hj'⟩ =>
        have hi_eq : (⟨i' + 1, hi'⟩ : Fin (n + 3)) = (⟨i', Nat.lt_of_succ_lt_succ hi'⟩ : Fin (n + 2)).succ := rfl
        have hj_eq : (⟨j' + 1, hj'⟩ : Fin (n + 3)) = (⟨j', Nat.lt_of_succ_lt_succ hj'⟩ : Fin (n + 2)).succ := rfl
        have hic_eq : (⟨i' + 1, hi'⟩ : Fin (n + 3)).castSucc = (⟨i', Nat.lt_of_succ_lt_succ hi'⟩ : Fin (n + 2)).castSucc.succ := rfl
        have hjs_eq : (⟨j' + 1, hj'⟩ : Fin (n + 3)).succ = (⟨j', Nat.lt_of_succ_lt_succ hj'⟩ : Fin (n + 2)).succ.succ := rfl
        rw [hjs_eq, hic_eq, hi_eq, hj_eq]
        have h1 := barFace_succ A X (n + 1) (⟨j', Nat.lt_of_succ_lt_succ hj'⟩ : Fin (n + 2)).succ
        have h2 := barFace_succ A X n ⟨i', Nat.lt_of_succ_lt_succ hi'⟩
        have h3 := barFace_succ A X (n + 1) (⟨i', Nat.lt_of_succ_lt_succ hi'⟩ : Fin (n + 2)).castSucc
        have h4 := barFace_succ A X n ⟨j', Nat.lt_of_succ_lt_succ hj'⟩
        rw [h2, h4, h1, h3]
        have hL := (compFunctor R L).map_comp (barFace A X (n + 1) (⟨j', Nat.lt_of_succ_lt_succ hj'⟩ : Fin (n + 2)).succ) (barFace A X n ⟨i', Nat.lt_of_succ_lt_succ hi'⟩)
        have hR := (compFunctor R L).map_comp (barFace A X (n + 1) (⟨i', Nat.lt_of_succ_lt_succ hi'⟩ : Fin (n + 2)).castSucc) (barFace A X n ⟨j', Nat.lt_of_succ_lt_succ hj'⟩)
        exact hL.symm.trans ((congrArg (compFunctor R L).map (ih ⟨i', Nat.lt_of_succ_lt_succ hi'⟩ ⟨j', Nat.lt_of_succ_lt_succ hj'⟩ (Nat.le_of_succ_le_succ hij))).trans hR)

private theorem bar_degen_degen {C D : Cat} {L : S_mo_402528.Functor C D}
    {R : S_mo_402528.Functor D C} (A : Adjunction L R) (X : D.Obj) :
    ∀ (n : Nat) (i j : Fin (n + 1)), i.1 ≤ j.1 →
      D.comp (barDegen A X n i) (barDegen A X (n + 1) j.succ) =
      D.comp (barDegen A X n j) (barDegen A X (n + 1) i.castSucc) := by
  intro n
  induction n with
  | zero =>
    intro i j _
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ =>
      have h0 : (⟨0, Nat.zero_lt_one⟩ : Fin 1).castSucc = ⟨0, Nat.zero_lt_two⟩ := rfl
      rw [barDegen_succ, barDegen_zero, h0, barDegen_zero]
      exact (comonad_coassoc A X).symm
  | succ n ih =>
    intro i j hij
    match i with
    | ⟨0, _⟩ =>
      have h0 : (⟨0, Nat.zero_lt_succ _⟩ : Fin (n + 2)).castSucc = ⟨0, Nat.zero_lt_succ _⟩ := rfl
      rw [barDegen_succ, barDegen_zero, h0, barDegen_zero]
      match j with
      | ⟨0, _⟩ =>
        rw [barDegen_zero]
        exact (comonad_coassoc A ((iterFunctor (compFunctor R L) (n + 1)).obj X)).symm
      | ⟨j' + 1, hj'⟩ =>
        have hj_eq : (⟨j' + 1, hj'⟩ : Fin (n + 2)) = (⟨j', Nat.lt_of_succ_lt_succ hj'⟩ : Fin (n + 1)).succ := rfl
        rw [hj_eq, barDegen_succ]
        exact (L.map_comp _ _).symm.trans
          ((congrArg L.map (A.unit.natural (R.map (barDegen A X n ⟨j', Nat.lt_of_succ_lt_succ hj'⟩))).symm).trans
            (L.map_comp _ _))
    | ⟨i' + 1, hi'⟩ =>
      match j with
      | ⟨0, _⟩ => exact absurd hij (Nat.not_succ_le_zero _)
      | ⟨j' + 1, hj'⟩ =>
        have hi_eq : (⟨i' + 1, hi'⟩ : Fin (n + 2)) = (⟨i', Nat.lt_of_succ_lt_succ hi'⟩ : Fin (n + 1)).succ := rfl
        have hj_eq : (⟨j' + 1, hj'⟩ : Fin (n + 2)) = (⟨j', Nat.lt_of_succ_lt_succ hj'⟩ : Fin (n + 1)).succ := rfl
        have hic_eq : (⟨i' + 1, hi'⟩ : Fin (n + 2)).castSucc = (⟨i', Nat.lt_of_succ_lt_succ hi'⟩ : Fin (n + 1)).castSucc.succ := rfl
        have hjs_eq : (⟨j' + 1, hj'⟩ : Fin (n + 2)).succ = (⟨j', Nat.lt_of_succ_lt_succ hj'⟩ : Fin (n + 1)).succ.succ := rfl
        rw [hjs_eq, hic_eq, hi_eq, hj_eq]
        have h1 := barDegen_succ A X n ⟨i', Nat.lt_of_succ_lt_succ hi'⟩
        have h2 := barDegen_succ A X (n + 1) (⟨j', Nat.lt_of_succ_lt_succ hj'⟩ : Fin (n + 1)).succ
        have h3 := barDegen_succ A X n ⟨j', Nat.lt_of_succ_lt_succ hj'⟩
        have h4 := barDegen_succ A X (n + 1) (⟨i', Nat.lt_of_succ_lt_succ hi'⟩ : Fin (n + 1)).castSucc
        rw [h1, h3, h2, h4]
        have hL := (compFunctor R L).map_comp (barDegen A X n ⟨i', Nat.lt_of_succ_lt_succ hi'⟩) (barDegen A X (n + 1) (⟨j', Nat.lt_of_succ_lt_succ hj'⟩ : Fin (n + 1)).succ)
        have hR := (compFunctor R L).map_comp (barDegen A X n ⟨j', Nat.lt_of_succ_lt_succ hj'⟩) (barDegen A X (n + 1) (⟨i', Nat.lt_of_succ_lt_succ hi'⟩ : Fin (n + 1)).castSucc)
        exact hL.symm.trans ((congrArg (compFunctor R L).map (ih ⟨i', Nat.lt_of_succ_lt_succ hi'⟩ ⟨j', Nat.lt_of_succ_lt_succ hj'⟩ (Nat.le_of_succ_le_succ hij))).trans hR)

private theorem bar_face_degen_lt {C D : Cat} {L : S_mo_402528.Functor C D}
    {R : S_mo_402528.Functor D C} (A : Adjunction L R) (X : D.Obj) :
    ∀ (n : Nat) (i : Fin (n + 2)) (j : Fin (n + 1)), i.1 ≤ j.1 →
      D.comp (barDegen A X (n + 1) j.succ) (barFace A X (n + 1) i.castSucc) =
      D.comp (barFace A X n i) (barDegen A X n j) := by
  intro n
  induction n with
  | zero =>
    intro i j hij
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ =>
      have h0 : (⟨0, Nat.zero_lt_two⟩ : Fin 2).castSucc = ⟨0, Nat.zero_lt_succ 2⟩ := rfl
      rw [barDegen_succ, h0, barFace_zero, barFace_zero]
      exact A.counit.natural (barDegen A X 0 ⟨0, Nat.zero_lt_one⟩)
    | ⟨1, _⟩, ⟨0, _⟩ => exact absurd hij (Nat.not_succ_le_zero 0)
  | succ n ih =>
    intro i j hij
    match i with
    | ⟨0, _⟩ =>
      have h0 : (⟨0, Nat.zero_lt_succ _⟩ : Fin (n + 3)).castSucc = ⟨0, Nat.zero_lt_succ _⟩ := rfl
      rw [barDegen_succ, h0, barFace_zero, barFace_zero]
      exact A.counit.natural (barDegen A X (n + 1) j)
    | ⟨i' + 1, hi'⟩ =>
      match j with
      | ⟨0, _⟩ => exact absurd hij (Nat.not_succ_le_zero _)
      | ⟨j' + 1, hj'⟩ =>
        have hi_eq : (⟨i' + 1, hi'⟩ : Fin (n + 3)) = (⟨i', Nat.lt_of_succ_lt_succ hi'⟩ : Fin (n + 2)).succ := rfl
        have hj_eq : (⟨j' + 1, hj'⟩ : Fin (n + 2)) = (⟨j', Nat.lt_of_succ_lt_succ hj'⟩ : Fin (n + 1)).succ := rfl
        have hic_eq : (⟨i' + 1, hi'⟩ : Fin (n + 3)).castSucc = (⟨i', Nat.lt_of_succ_lt_succ hi'⟩ : Fin (n + 2)).castSucc.succ := rfl
        have hjs_eq : (⟨j' + 1, hj'⟩ : Fin (n + 2)).succ = (⟨j', Nat.lt_of_succ_lt_succ hj'⟩ : Fin (n + 1)).succ.succ := rfl
        rw [hjs_eq, hic_eq, hi_eq, hj_eq]
        have h1 := barDegen_succ A X (n + 1) (⟨j', Nat.lt_of_succ_lt_succ hj'⟩ : Fin (n + 1)).succ
        have h2 := barFace_succ A X (n + 1) (⟨i', Nat.lt_of_succ_lt_succ hi'⟩ : Fin (n + 2)).castSucc
        have h3 := barFace_succ A X n ⟨i', Nat.lt_of_succ_lt_succ hi'⟩
        have h4 := barDegen_succ A X n ⟨j', Nat.lt_of_succ_lt_succ hj'⟩
        rw [h2, h4, h1, h3]
        have hL := (compFunctor R L).map_comp (barDegen A X (n + 1) (⟨j', Nat.lt_of_succ_lt_succ hj'⟩ : Fin (n + 1)).succ) (barFace A X (n + 1) (⟨i', Nat.lt_of_succ_lt_succ hi'⟩ : Fin (n + 2)).castSucc)
        have hR := (compFunctor R L).map_comp (barFace A X n ⟨i', Nat.lt_of_succ_lt_succ hi'⟩) (barDegen A X n ⟨j', Nat.lt_of_succ_lt_succ hj'⟩)
        exact hL.symm.trans ((congrArg (compFunctor R L).map (ih ⟨i', Nat.lt_of_succ_lt_succ hi'⟩ ⟨j', Nat.lt_of_succ_lt_succ hj'⟩ (Nat.le_of_succ_le_succ hij))).trans hR)

private theorem bar_face_degen_eq1 {C D : Cat} {L : S_mo_402528.Functor C D}
    {R : S_mo_402528.Functor D C} (A : Adjunction L R) (X : D.Obj) :
    ∀ (n : Nat) (i : Fin (n + 1)),
      D.comp (barDegen A X n i) (barFace A X n i.castSucc) =
      D.id ((iterFunctor (compFunctor R L) (n + 1)).obj X) := by
  intro n
  induction n with
  | zero =>
    intro i
    match i with
    | ⟨0, _⟩ =>
      have h0 : (⟨0, Nat.zero_lt_one⟩ : Fin 1).castSucc = ⟨0, Nat.zero_lt_two⟩ := rfl
      rw [barDegen_zero, h0, barFace_zero]
      exact comonad_counit_left A X
  | succ n ih =>
    intro i
    match i with
    | ⟨0, _⟩ =>
      have h0 : (⟨0, Nat.zero_lt_succ _⟩ : Fin (n + 2)).castSucc = ⟨0, Nat.zero_lt_succ _⟩ := rfl
      rw [barDegen_zero, h0, barFace_zero]
      exact comonad_counit_left A ((iterFunctor (compFunctor R L) (n + 1)).obj X)
    | ⟨i' + 1, hi'⟩ =>
      have hi_eq : (⟨i' + 1, hi'⟩ : Fin (n + 2)) = (⟨i', Nat.lt_of_succ_lt_succ hi'⟩ : Fin (n + 1)).succ := rfl
      have hic_eq : (⟨i' + 1, hi'⟩ : Fin (n + 2)).castSucc = (⟨i', Nat.lt_of_succ_lt_succ hi'⟩ : Fin (n + 1)).castSucc.succ := rfl
      rw [hic_eq, hi_eq, barDegen_succ, barFace_succ]
      exact ((compFunctor R L).map_comp _ _).symm.trans
        ((congrArg (compFunctor R L).map (ih ⟨i', Nat.lt_of_succ_lt_succ hi'⟩)).trans
          ((compFunctor R L).map_id _))

private theorem bar_face_degen_eq2 {C D : Cat} {L : S_mo_402528.Functor C D}
    {R : S_mo_402528.Functor D C} (A : Adjunction L R) (X : D.Obj) :
    ∀ (n : Nat) (i : Fin (n + 1)),
      D.comp (barDegen A X n i) (barFace A X n i.succ) =
      D.id ((iterFunctor (compFunctor R L) (n + 1)).obj X) := by
  intro n
  induction n with
  | zero =>
    intro i
    match i with
    | ⟨0, _⟩ =>
      rw [barDegen_zero]
      change D.comp (L.map (A.unit.app (R.obj X))) (barFace A X 0 ⟨1, Nat.lt_succ_self 1⟩) =
        D.id ((compFunctor R L).obj X)
      rw [barFace_zero_one]
      exact comonad_counit_right A X
  | succ n ih =>
    intro i
    match i with
    | ⟨0, _⟩ =>
      have hs : (⟨0, Nat.zero_lt_succ _⟩ : Fin (n + 2)).succ = (⟨0, Nat.zero_lt_succ _⟩ : Fin (n + 2)).succ := rfl
      rw [barDegen_zero, barFace_succ, barFace_zero]
      exact comonad_counit_right A ((iterFunctor (compFunctor R L) (n + 1)).obj X)
    | ⟨i' + 1, hi'⟩ =>
      have hi_eq : (⟨i' + 1, hi'⟩ : Fin (n + 2)) = (⟨i', Nat.lt_of_succ_lt_succ hi'⟩ : Fin (n + 1)).succ := rfl
      have his_eq : (⟨i' + 1, hi'⟩ : Fin (n + 2)).succ = (⟨i', Nat.lt_of_succ_lt_succ hi'⟩ : Fin (n + 1)).succ.succ := rfl
      rw [his_eq, hi_eq, barDegen_succ, barFace_succ]
      exact ((compFunctor R L).map_comp _ _).symm.trans
        ((congrArg (compFunctor R L).map (ih ⟨i', Nat.lt_of_succ_lt_succ hi'⟩)).trans
          ((compFunctor R L).map_id _))

private theorem bar_face_degen_gt {C D : Cat} {L : S_mo_402528.Functor C D}
    {R : S_mo_402528.Functor D C} (A : Adjunction L R) (X : D.Obj) :
    ∀ (n : Nat) (i : Fin (n + 2)) (j : Fin (n + 1)), j.1 < i.1 →
      D.comp (barDegen A X (n + 1) j.castSucc) (barFace A X (n + 1) i.succ) =
      D.comp (barFace A X n i) (barDegen A X n j) := by
  intro n
  induction n with
  | zero =>
    intro i j hji
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => exact absurd hji (by omega)
    | ⟨1, _⟩, ⟨0, _⟩ =>
      have h0 : (⟨0, Nat.zero_lt_one⟩ : Fin 1).castSucc = ⟨0, Nat.zero_lt_two⟩ := rfl
      rw [h0, barDegen_zero, barDegen_zero, barFace_succ, barFace_zero_one]
      exact (L.map_comp _ _).symm.trans
        ((congrArg L.map (A.unit.natural (R.map (A.counit.app X))).symm).trans
          (L.map_comp _ _))
  | succ n ih =>
    intro i j hji
    match j with
    | ⟨0, _⟩ =>
      have h0 : (⟨0, Nat.zero_lt_succ _⟩ : Fin (n + 2)).castSucc = ⟨0, Nat.zero_lt_succ _⟩ := rfl
      rw [h0, barDegen_zero, barDegen_zero, barFace_succ]
      match i with
      | ⟨0, _⟩ => exact absurd hji (Nat.not_lt_zero _)
      | ⟨i' + 1, hi'⟩ =>
        have hi_eq : (⟨i' + 1, hi'⟩ : Fin (n + 3)) = (⟨i', Nat.lt_of_succ_lt_succ hi'⟩ : Fin (n + 2)).succ := rfl
        rw [hi_eq, barFace_succ]
        exact (L.map_comp _ _).symm.trans
          ((congrArg L.map (A.unit.natural (R.map (barFace A X n ⟨i', Nat.lt_of_succ_lt_succ hi'⟩))).symm).trans
            (L.map_comp _ _))
    | ⟨j' + 1, hj'⟩ =>
      match i with
      | ⟨0, _⟩ => exact absurd hji (Nat.not_lt_zero _)
      | ⟨i' + 1, hi'⟩ =>
        have hi_eq : (⟨i' + 1, hi'⟩ : Fin (n + 3)) = (⟨i', Nat.lt_of_succ_lt_succ hi'⟩ : Fin (n + 2)).succ := rfl
        have hj_eq : (⟨j' + 1, hj'⟩ : Fin (n + 2)) = (⟨j', Nat.lt_of_succ_lt_succ hj'⟩ : Fin (n + 1)).succ := rfl
        have his_eq : (⟨i' + 1, hi'⟩ : Fin (n + 3)).succ = (⟨i', Nat.lt_of_succ_lt_succ hi'⟩ : Fin (n + 2)).succ.succ := rfl
        have hjc_eq : (⟨j' + 1, hj'⟩ : Fin (n + 2)).castSucc = (⟨j', Nat.lt_of_succ_lt_succ hj'⟩ : Fin (n + 1)).castSucc.succ := rfl
        rw [his_eq, hjc_eq, hi_eq, hj_eq]
        have h1 := barDegen_succ A X (n + 1) (⟨j', Nat.lt_of_succ_lt_succ hj'⟩ : Fin (n + 1)).castSucc
        have h2 := barFace_succ A X (n + 1) (⟨i', Nat.lt_of_succ_lt_succ hi'⟩ : Fin (n + 2)).succ
        have h3 := barFace_succ A X n ⟨i', Nat.lt_of_succ_lt_succ hi'⟩
        have h4 := barDegen_succ A X n ⟨j', Nat.lt_of_succ_lt_succ hj'⟩
        rw [h3, h4, h1, h2]
        have hL := (compFunctor R L).map_comp (barDegen A X (n + 1) (⟨j', Nat.lt_of_succ_lt_succ hj'⟩ : Fin (n + 1)).castSucc) (barFace A X (n + 1) (⟨i', Nat.lt_of_succ_lt_succ hi'⟩ : Fin (n + 2)).succ)
        have hR := (compFunctor R L).map_comp (barFace A X n ⟨i', Nat.lt_of_succ_lt_succ hi'⟩) (barDegen A X n ⟨j', Nat.lt_of_succ_lt_succ hj'⟩)
        exact hL.symm.trans ((congrArg (compFunctor R L).map (ih ⟨i', Nat.lt_of_succ_lt_succ hi'⟩ ⟨j', Nat.lt_of_succ_lt_succ hj'⟩ (Nat.lt_of_succ_lt_succ hji))).trans hR)

private def barResolution {C D : Cat} {L : S_mo_402528.Functor C D}
    {R : S_mo_402528.Functor D C} (A : Adjunction L R) (X : D.Obj) :
    AugSimplicialObj D where
  obj n := (iterFunctor (compFunctor R L) (n + 1)).obj X
  face n i := barFace A X n i
  degen n i := barDegen A X n i
  face_face := bar_face_face A X
  degen_degen := bar_degen_degen A X
  face_degen_lt := bar_face_degen_lt A X
  face_degen_eq1 := bar_face_degen_eq1 A X
  face_degen_eq2 := bar_face_degen_eq2 A X
  face_degen_gt := bar_face_degen_gt A X
  augObj := X
  aug := A.counit.app X
  aug_face := by
    rw [barFace_zero, barFace_zero_one]
    exact (A.counit.natural (A.counit.app X)).symm

private def barExtraDegen {C D : Cat} {L : S_mo_402528.Functor C D}
    {R : S_mo_402528.Functor D C} (A : Adjunction L R) (X : D.Obj) :
    ExtraDegen (mapAugSimplicial R (barResolution A X)) where
  s_neg1 := A.unit.app (R.obj X)
  s_extra n := A.unit.app (R.obj ((iterFunctor (compFunctor R L) (n + 1)).obj X))
  aug_s_neg1 := A.right_triangle X
  face0_s_extra n := by
    change C.comp (A.unit.app (R.obj ((iterFunctor (compFunctor R L) (n + 1)).obj X)))
        (R.map (barFace A X n ⟨0, Nat.zero_lt_succ _⟩)) =
      C.id (R.obj ((iterFunctor (compFunctor R L) (n + 1)).obj X))
    rw [barFace_zero]
    exact A.right_triangle ((iterFunctor (compFunctor R L) (n + 1)).obj X)
  face1_s_extra0 := by
    change C.comp (A.unit.app (R.obj ((compFunctor R L).obj X)))
        (R.map (barFace A X 0 ⟨1, Nat.lt_succ_self 1⟩)) =
      C.comp (R.map (A.counit.app X)) (A.unit.app (R.obj X))
    rw [barFace_zero_one]
    exact (A.unit.natural (R.map (A.counit.app X))).symm
  face_succ_s_extra n i := by
    change C.comp (A.unit.app (R.obj ((iterFunctor (compFunctor R L) (n + 2)).obj X)))
        (R.map (barFace A X (n + 1) i.succ)) =
      C.comp (R.map (barFace A X n i))
        (A.unit.app (R.obj ((iterFunctor (compFunctor R L) (n + 1)).obj X)))
    rw [barFace_succ]
    exact (A.unit.natural (R.map (barFace A X n i))).symm
  degen_s_extra n i := by
    change C.comp (A.unit.app (R.obj ((iterFunctor (compFunctor R L) (n + 1)).obj X)))
        (R.map (barDegen A X (n + 1) i.succ)) =
      C.comp (R.map (barDegen A X n i))
        (A.unit.app (R.obj ((iterFunctor (compFunctor R L) (n + 2)).obj X)))
    rw [barDegen_succ]
    exact (A.unit.natural (R.map (barDegen A X n i))).symm

private theorem part1_bar_resolution :
    ∀ (C D : Cat) (L : S_mo_402528.Functor C D) (R : S_mo_402528.Functor D C)
      (_ : Adjunction L R) (X : D.Obj),
      ∃ (B : AugSimplicialObj D),
        B.augObj = X ∧
        (∀ k : Nat, B.obj k = (iterFunctor (compFunctor R L) (k + 1)).obj X) ∧
        Nonempty (ExtraDegen (mapAugSimplicial R B)) := by
  intro C D L R A X
  exact ⟨barResolution A X, rfl, fun _ => rfl, ⟨barExtraDegen A X⟩⟩

/-! ## Section 2: Combinatorial (n+1)-Spheres & Bisimplicial Diagonal Wedges -/

private def coface (n : Nat) (i : Fin (n + 2)) (k : Fin (n + 1)) : Fin (n + 2) :=
  if k.1 < i.1 then ⟨k.1, Nat.lt_trans k.2 (Nat.lt_succ_self _)⟩
  else ⟨k.1 + 1, Nat.add_lt_add_right k.2 1⟩

private def codegen (n : Nat) (i : Fin (n + 1)) (k : Fin (n + 2)) : Fin (n + 1) :=
  if h : k.1 ≤ i.1 then ⟨k.1, Nat.lt_of_le_of_lt h i.2⟩
  else ⟨k.1 - 1, by omega⟩

private theorem coface_mono (n : Nat) (i : Fin (n + 2)) : IsMonoFin (coface n i) := by
  intro a b hab; unfold coface; split <;> split <;> simp <;> omega

private theorem codegen_mono (n : Nat) (i : Fin (n + 1)) : IsMonoFin (codegen n i) := by
  intro a b hab; unfold codegen; split <;> split <;> simp <;> omega

private theorem comp_mono {a b c : Nat} {f : Fin a → Fin b} {g : Fin b → Fin c}
    (hf : IsMonoFin f) (hg : IsMonoFin g) : IsMonoFin (fun x => g (f x)) :=
  fun x y h => hg (f x) (f y) (hf x y h)

private theorem coface_val (n : Nat) (i : Fin (n + 2)) (k : Fin (n + 1)) :
    (coface n i k).1 = if k.1 < i.1 then k.1 else k.1 + 1 := by
  unfold coface; split <;> rfl

private theorem codegen_val (n : Nat) (i : Fin (n + 1)) (k : Fin (n + 2)) :
    (codegen n i k).1 = if k.1 ≤ i.1 then k.1 else k.1 - 1 := by
  unfold codegen; split <;> rfl

private theorem coface_coface (n : Nat) (i j : Fin (n + 2)) (hij : i.1 ≤ j.1) (k : Fin (n + 1)) :
    coface (n + 1) j.succ (coface n i k) = coface (n + 1) i.castSucc (coface n j k) := by
  apply Fin.ext
  rw [coface_val, coface_val, coface_val, coface_val, Fin.val_succ, Fin.val_castSucc]
  by_cases hki : k.1 < i.1 <;> by_cases hkj : k.1 < j.1 <;> simp only [hki, hkj, ↓reduceIte] <;>
    (try split) <;> (try split) <;> omega

private theorem codegen_codegen (n : Nat) (i j : Fin (n + 1)) (hij : i.1 ≤ j.1) (k : Fin (n + 3)) :
    codegen n i (codegen (n + 1) j.succ k) = codegen n j (codegen (n + 1) i.castSucc k) := by
  apply Fin.ext
  rw [codegen_val, codegen_val, codegen_val, codegen_val, Fin.val_succ, Fin.val_castSucc]
  by_cases hkj : k.1 ≤ j.1 + 1 <;> by_cases hki : k.1 ≤ i.1 <;> simp only [hkj, hki, ↓reduceIte] <;>
    (try split) <;> (try split) <;> omega

private theorem coface_codegen_lt (n : Nat) (i : Fin (n + 2)) (j : Fin (n + 1)) (hij : i.1 ≤ j.1)
    (k : Fin (n + 2)) :
    codegen (n + 1) j.succ (coface (n + 1) i.castSucc k) = coface n i (codegen n j k) := by
  apply Fin.ext
  rw [codegen_val, coface_val, coface_val, codegen_val, Fin.val_succ, Fin.val_castSucc]
  by_cases hki : k.1 < i.1 <;> by_cases hkj : k.1 ≤ j.1 <;> simp only [hki, hkj, ↓reduceIte] <;>
    (try split) <;> (try split) <;> omega

private theorem coface_codegen_eq1 (n : Nat) (i : Fin (n + 1)) (k : Fin (n + 1)) :
    codegen n i (coface n i.castSucc k) = k := by
  apply Fin.ext
  rw [codegen_val, coface_val, Fin.val_castSucc]
  split <;> split <;> omega

private theorem coface_codegen_eq2 (n : Nat) (i : Fin (n + 1)) (k : Fin (n + 1)) :
    codegen n i (coface n i.succ k) = k := by
  apply Fin.ext
  rw [codegen_val, coface_val, Fin.val_succ]
  split <;> split <;> omega

private theorem coface_codegen_gt (n : Nat) (i : Fin (n + 2)) (j : Fin (n + 1)) (hji : j.1 < i.1)
    (k : Fin (n + 2)) :
    codegen (n + 1) j.castSucc (coface (n + 1) i.succ k) = coface n i (codegen n j k) := by
  apply Fin.ext
  rw [codegen_val, coface_val, coface_val, codegen_val, Fin.val_succ, Fin.val_castSucc]
  by_cases hki : k.1 < i.1 + 1 <;> by_cases hkj : k.1 ≤ j.1 <;> simp only [hki, hkj, ↓reduceIte] <;>
    (try split) <;> (try split) <;> omega

private theorem hasPreimage_iff {m k : Nat} (α : Fin m → Fin k) (y : Fin k) (r : Nat) :
    hasPreimage α y r = true ↔ ∃ x : Fin m, x.1 < r ∧ α x = y := by
  induction r with
  | zero =>
    constructor
    · intro h; cases h
    · rintro ⟨x, hx, _⟩; omega
  | succ r ih =>
    unfold hasPreimage
    split
    · next hrm =>
      split
      · next hα =>
        constructor
        · intro _; exact ⟨⟨r, hrm⟩, Nat.lt_succ_self r, hα⟩
        · intro _; rfl
      · next hα =>
        rw [ih]
        constructor
        · rintro ⟨x, hx, hxy⟩; exact ⟨x, Nat.lt_trans hx (Nat.lt_succ_self r), hxy⟩
        · rintro ⟨x, hx, hxy⟩
          by_cases hxr : x.1 = r
          · exfalso; apply hα; have hx_eq : (⟨r, hrm⟩ : Fin m) = x := Fin.ext hxr.symm; rw [hx_eq, hxy]
          · exact ⟨x, by omega, hxy⟩
    · next hrm =>
      rw [ih]
      constructor
      · rintro ⟨x, hx, hxy⟩; exact ⟨x, Nat.lt_trans hx (Nat.lt_succ_self r), hxy⟩
      · rintro ⟨x, _, hxy⟩; exact ⟨x, by omega, hxy⟩

private theorem isSurjBoolAux_iff {m k : Nat} (α : Fin m → Fin k) (r : Nat) :
    isSurjBoolAux α r = true ↔ ∀ y : Fin k, y.1 < r → ∃ x : Fin m, α x = y := by
  induction r with
  | zero =>
    constructor
    · intro _ y hy; omega
    · intro _; rfl
  | succ r ih =>
    unfold isSurjBoolAux
    split
    · next hrk =>
      simp only [Bool.and_eq_true]
      rw [hasPreimage_iff, ih]
      constructor
      · rintro ⟨⟨x, _, hxr⟩, hrest⟩ y hy
        by_cases hyr : y.1 = r
        · exact ⟨x, hxr.trans (Fin.ext hyr.symm)⟩
        · exact hrest y (by omega)
      · intro hall
        refine ⟨?_, fun y hy => hall y (Nat.lt_trans hy (Nat.lt_succ_self r))⟩
        rcases hall ⟨r, hrk⟩ (Nat.lt_succ_self r) with ⟨x, hx⟩
        exact ⟨x, x.2, hx⟩
    · next hrk =>
      rw [ih]
      constructor
      · intro h y _; exact h y (by omega)
      · intro h y hy; exact h y (Nat.lt_trans hy (Nat.lt_succ_self r))

private theorem isSurjBool_iff {m k : Nat} (α : Fin m → Fin k) :
    isSurjBool α = true ↔ ∀ y : Fin k, ∃ x : Fin m, α x = y := by
  unfold isSurjBool
  rw [isSurjBoolAux_iff]
  constructor
  · intro h y; exact h y y.2
  · intro h y _; exact h y

private theorem codegen_surj (n : Nat) (i : Fin (n + 1)) (y : Fin (n + 1)) :
    ∃ x : Fin (n + 2), codegen n i x = y := by
  by_cases hy : y.1 ≤ i.1
  · refine ⟨⟨y.1, Nat.lt_trans y.2 (Nat.lt_succ_self _)⟩, ?_⟩
    apply Fin.ext; unfold codegen; simp [hy]
  · refine ⟨⟨y.1 + 1, Nat.add_lt_add_right y.2 1⟩, ?_⟩
    apply Fin.ext; unfold codegen
    have hnot : ¬ (y.1 + 1 ≤ i.1) := by omega
    simp [hnot]

private theorem isSurjBool_comp_codegen {n m : Nat} (i : Fin (m + 1))
    (α : Fin (m + 1) → Fin (n + 2)) (hα : isSurjBool α = true) :
    isSurjBool (fun k => α (codegen m i k)) = true := by
  rw [isSurjBool_iff] at hα ⊢
  intro y
  rcases hα y with ⟨x, hx⟩
  rcases codegen_surj m i x with ⟨z, hz⟩
  exact ⟨z, by rw [hz, hx]⟩

private def sphereFace (n m : Nat) (i : Fin (m + 2)) :
    Option (SphereCell n (m + 1)) → Option (SphereCell n m)
  | none => none
  | some ⟨α, hmono, _⟩ =>
    let β := fun k => α (coface m i k)
    if h : isSurjBool β = true then
      some ⟨β, comp_mono (coface_mono m i) hmono, h⟩
    else none

private def sphereDegen (n m : Nat) (i : Fin (m + 1)) :
    Option (SphereCell n m) → Option (SphereCell n (m + 1))
  | none => none
  | some ⟨α, hmono, hsurj⟩ =>
    some ⟨fun k => α (codegen m i k),
          comp_mono (codegen_mono m i) hmono,
          isSurjBool_comp_codegen i α hsurj⟩

private theorem sphereCell_ext {n m : Nat} {a b : SphereCell n m} (h : a.1 = b.1) : a = b := by
  cases a; cases b; cases h; rfl

private theorem sphereFace_eq_of_fun {n m : Nat} (f g : Fin (m + 1) → Fin (n + 2))
    (hf : IsMonoFin f) (hg : IsMonoFin g) (hfg : f = g) :
    (if h : isSurjBool f = true then some (⟨f, hf, h⟩ : SphereCell n m) else none) =
    (if h : isSurjBool g = true then some (⟨g, hg, h⟩ : SphereCell n m) else none) := by
  cases hfg; rfl

private theorem sphereFace_none (n m : Nat) (i : Fin (m + 2)) : sphereFace n m i none = none := rfl

private theorem sphereFace_some (n m : Nat) (i : Fin (m + 2)) (c : SphereCell n (m + 1)) :
    sphereFace n m i (some c) =
    if h : isSurjBool (fun k => c.1 (coface m i k)) = true then
      some (⟨fun k => c.1 (coface m i k), comp_mono (coface_mono m i) c.2.1, h⟩ : SphereCell n m)
    else none := by
  rcases c with ⟨α, hmono, hsurj⟩; rfl

private theorem sphereDegen_none (n m : Nat) (i : Fin (m + 1)) : sphereDegen n m i none = none := rfl

private theorem sphereDegen_some (n m : Nat) (i : Fin (m + 1)) (c : SphereCell n m) :
    sphereDegen n m i (some c) =
    some (⟨fun k => c.1 (codegen m i k), comp_mono (codegen_mono m i) c.2.1,
      isSurjBool_comp_codegen i c.1 c.2.2⟩ : SphereCell n (m + 1)) := by
  rcases c with ⟨α, hmono, hsurj⟩; rfl

private def spherePtdSSet (n : Nat) : PtdSSet where
  level m := Option (SphereCell n m)
  base _ := none
  face := sphereFace n
  degen := sphereDegen n
  face_base _ _ := rfl
  degen_base _ _ := rfl
  face_face m i j hij x := by
    cases x with
    | none => rfl
    | some c =>
      rcases c with ⟨α, hmono, hsurj⟩
      erw [sphereFace_some, sphereFace_some]
      by_cases h1 : isSurjBool (fun k => α (coface (m + 1) j.succ k)) = true
      · by_cases h2 : isSurjBool (fun k => α (coface (m + 1) i.castSucc k)) = true
        · rw [dif_pos h1, dif_pos h2]; erw [sphereFace_some, sphereFace_some]
          have hfun : (fun k => α (coface (m + 1) j.succ (coface m i k))) =
              (fun k => α (coface (m + 1) i.castSucc (coface m j k))) := by
            funext k; rw [coface_coface m i j hij k]
          dsimp only; exact sphereFace_eq_of_fun _ _ (fun a b h => hmono _ _ (coface_mono _ _ _ _ (coface_mono _ _ _ _ h))) (fun a b h => hmono _ _ (coface_mono _ _ _ _ (coface_mono _ _ _ _ h))) hfun
        · rw [dif_pos h1, dif_neg h2]; erw [sphereFace_some, sphereFace_none]
          by_cases h3 : isSurjBool (fun k => α (coface (m + 1) j.succ (coface m i k))) = true
          · exfalso; apply h2
            rw [isSurjBool_iff] at h3 ⊢
            intro y; rcases h3 y with ⟨k, hk⟩
            rw [coface_coface m i j hij k] at hk
            exact ⟨coface m j k, hk⟩
          · rw [dif_neg h3]; rfl
      · by_cases h2 : isSurjBool (fun k => α (coface (m + 1) i.castSucc k)) = true
        · rw [dif_neg h1, dif_pos h2]; erw [sphereFace_none, sphereFace_some]
          by_cases h3 : isSurjBool (fun k => α (coface (m + 1) i.castSucc (coface m j k))) = true
          · exfalso; apply h1
            rw [isSurjBool_iff] at h3 ⊢
            intro y; rcases h3 y with ⟨k, hk⟩
            rw [← coface_coface m i j hij k] at hk
            exact ⟨coface m i k, hk⟩
          · rw [dif_neg h3]; rfl
        · rw [dif_neg h1, dif_neg h2]; erw [sphereFace_none]
  degen_degen m i j hij x := by
    cases x with
    | none => rfl
    | some c =>
      rcases c with ⟨α, hmono, hsurj⟩
      erw [sphereDegen_some, sphereDegen_some]
      apply congrArg some
      apply sphereCell_ext
      funext k
      dsimp only; rw [codegen_codegen m i j hij k]
  face_degen_lt m i j hij x := by
    cases x with
    | none => rfl
    | some c =>
      rcases c with ⟨α, hmono, hsurj⟩
      erw [sphereDegen_some, sphereFace_some, sphereFace_some]
      have hfun : (fun k => α (codegen (m + 1) j.succ (coface (m + 1) i.castSucc k))) =
          (fun k => α (coface m i (codegen m j k))) := by
        funext k; rw [coface_codegen_lt m i j hij k]
      by_cases h1 : isSurjBool (fun k => α (codegen (m + 1) j.succ (coface (m + 1) i.castSucc k))) = true
      · by_cases h2 : isSurjBool (fun k => α (coface m i k)) = true
        · rw [dif_pos h1, dif_pos h2]; erw [sphereDegen_some]
          apply congrArg some; apply sphereCell_ext; exact hfun
        · exfalso; apply h2; rw [hfun] at h1; rw [isSurjBool_iff] at h1 ⊢
          intro y; rcases h1 y with ⟨k, hk⟩; exact ⟨codegen m j k, hk⟩
      · by_cases h2 : isSurjBool (fun k => α (coface m i k)) = true
        · exfalso; apply h1; rw [hfun]
          exact isSurjBool_comp_codegen j (fun k => α (coface m i k)) h2
        · rw [dif_neg h1, dif_neg h2]; erw [sphereDegen_none]; rfl
  face_degen_eq1 m i x := by
    cases x with
    | none => rfl
    | some c =>
      rcases c with ⟨α, hmono, hsurj⟩
      erw [sphereDegen_some, sphereFace_some]
      have hfun : (fun k => α (codegen m i (coface m i.castSucc k))) = α := by
        funext k; rw [coface_codegen_eq1 m i k]
      have h1 : isSurjBool (fun k => α (codegen m i (coface m i.castSucc k))) = true := by
        rw [hfun]; exact hsurj
      rw [dif_pos h1]
      apply congrArg some; apply sphereCell_ext; exact hfun
  face_degen_eq2 m i x := by
    cases x with
    | none => rfl
    | some c =>
      rcases c with ⟨α, hmono, hsurj⟩
      erw [sphereDegen_some, sphereFace_some]
      have hfun : (fun k => α (codegen m i (coface m i.succ k))) = α := by
        funext k; rw [coface_codegen_eq2 m i k]
      have h1 : isSurjBool (fun k => α (codegen m i (coface m i.succ k))) = true := by
        rw [hfun]; exact hsurj
      rw [dif_pos h1]
      apply congrArg some; apply sphereCell_ext; exact hfun
  face_degen_gt m i j hji x := by
    cases x with
    | none => rfl
    | some c =>
      rcases c with ⟨α, hmono, hsurj⟩
      erw [sphereDegen_some, sphereFace_some, sphereFace_some]
      have hfun : (fun k => α (codegen (m + 1) j.castSucc (coface (m + 1) i.succ k))) =
          (fun k => α (coface m i (codegen m j k))) := by
        funext k; rw [coface_codegen_gt m i j hji k]
      by_cases h1 : isSurjBool (fun k => α (codegen (m + 1) j.castSucc (coface (m + 1) i.succ k))) = true
      · by_cases h2 : isSurjBool (fun k => α (coface m i k)) = true
        · rw [dif_pos h1, dif_pos h2]; erw [sphereDegen_some]
          apply congrArg some; apply sphereCell_ext; exact hfun
        · exfalso; apply h2; rw [hfun] at h1; rw [isSurjBool_iff] at h1 ⊢
          intro y; rcases h1 y with ⟨k, hk⟩; exact ⟨codegen m j k, hk⟩
      · by_cases h2 : isSurjBool (fun k => α (coface m i k)) = true
        · exfalso; apply h1; rw [hfun]
          exact isSurjBool_comp_codegen j (fun k => α (coface m i k)) h2
        · rw [dif_neg h1, dif_neg h2]; erw [sphereDegen_none]; rfl

private theorem mono_surj_le {m k : Nat} (α : Fin (m + 1) → Fin (k + 1))
    (hmono : IsMonoFin α) (hsurj : ∀ y : Fin (k + 1), ∃ x : Fin (m + 1), α x = y) :
    ∀ (i : Nat) (hi : i < m + 1), (α ⟨i, hi⟩).1 ≤ i := by
  intro i
  induction i with
  | zero =>
    intro hi
    rcases hsurj ⟨0, Nat.zero_lt_succ k⟩ with ⟨x, hx⟩
    have hle := hmono ⟨0, hi⟩ x (Nat.zero_le _)
    rw [hx] at hle; exact hle
  | succ i ih =>
    intro hi
    have hi' : i < m + 1 := Nat.lt_trans (Nat.lt_succ_self i) hi
    have hprev := ih hi'
    by_cases hstep : (α ⟨i + 1, hi⟩).1 ≤ (α ⟨i, hi'⟩).1 + 1
    · omega
    · exfalso
      have hlt : (α ⟨i, hi'⟩).1 + 1 < k + 1 := Nat.lt_trans (by omega) (α ⟨i + 1, hi⟩).2
      rcases hsurj ⟨(α ⟨i, hi'⟩).1 + 1, hlt⟩ with ⟨x, hx⟩
      by_cases hxi : x.1 ≤ i
      · have h1 := hmono x ⟨i, hi'⟩ hxi; rw [hx] at h1; dsimp only at h1; omega
      · have h2 := hmono ⟨i + 1, hi⟩ x (Nat.lt_of_not_le hxi); rw [hx] at h2; dsimp only at h2; omega

private theorem spherePtdSSet_reduced (n : Nat) : IsNReduced n (spherePtdSSet n) := by
  intro m hm x
  cases x with
  | none => rfl
  | some c =>
    exfalso
    rcases c with ⟨α, hmono, hsurj⟩
    rw [isSurjBool_iff] at hsurj
    rcases hsurj ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ with ⟨x, hx⟩
    have hle := mono_surj_le α hmono hsurj x.1 x.2
    rw [hx] at hle
    dsimp only at hle
    have := x.2
    omega

private theorem spherePtdSSet_unique_top (n : Nat) :
    ∃ c : (spherePtdSSet n).level (n + 1), c ≠ (spherePtdSSet n).base (n + 1) ∧
      ∀ c' : (spherePtdSSet n).level (n + 1), c' ≠ (spherePtdSSet n).base (n + 1) → c' = c := by
  have hid_mono : IsMonoFin (fun x : Fin (n + 2) => x) := fun _ _ h => h
  have hid_surj : isSurjBool (fun x : Fin (n + 2) => x) = true := by
    rw [isSurjBool_iff]; intro y; exact ⟨y, rfl⟩
  let c0 : (spherePtdSSet n).level (n + 1) := some ⟨fun x => x, hid_mono, hid_surj⟩
  refine ⟨c0, (by intro h; change some _ = none at h; cases h), ?_⟩
  intro c' hc'
  cases c' with
  | none => exact absurd rfl hc'
  | some c =>
    rcases c with ⟨α, hmono, hsurj⟩
    apply congrArg some; apply sphereCell_ext; funext x; apply Fin.ext; dsimp only
    rw [isSurjBool_iff] at hsurj
    have hle : (α x).1 ≤ x.1 := mono_surj_le α hmono hsurj x.1 x.2
    suffices hge : x.1 ≤ (α x).1 by omega
    by_cases hlt : (α x).1 < x.1
    · exfalso
      have hstrict : ∀ (j : Nat) (hj : j < n + 2), x.1 ≤ j → (α ⟨j, hj⟩).1 < j := by
        intro j
        induction j with
        | zero => intro _ h0; omega
        | succ j ih =>
          intro hj hxj
          by_cases hxj' : x.1 = j + 1
          · have heq : (⟨j + 1, hj⟩ : Fin (n + 2)) = x := Fin.ext hxj'.symm
            rw [heq]; omega
          · have hj' : j < n + 2 := Nat.lt_trans (Nat.lt_succ_self j) hj
            have hprev := ih hj' (by omega)
            by_cases hstep : (α ⟨j + 1, hj⟩).1 ≤ (α ⟨j, hj'⟩).1 + 1
            · omega
            · exfalso
              have hlt2 : (α ⟨j, hj'⟩).1 + 1 < n + 2 := Nat.lt_trans (by omega) (α ⟨j + 1, hj⟩).2
              rcases hsurj ⟨(α ⟨j, hj'⟩).1 + 1, hlt2⟩ with ⟨z, hz⟩
              by_cases hzj : z.1 ≤ j
              · have h1 := hmono z ⟨j, hj'⟩ hzj; rw [hz] at h1; dsimp only at h1; omega
              · have h2 := hmono ⟨j + 1, hj⟩ z (Nat.lt_of_not_le hzj); rw [hz] at h2; dsimp only at h2; omega
      rcases hsurj ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ with ⟨z, hz⟩
      have htop := hstrict (n + 1) (Nat.lt_succ_self (n + 1)) (Nat.le_of_lt_succ x.2)
      have hz_le := hmono z ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ (Nat.le_of_lt_succ z.2)
      rw [hz] at hz_le; dsimp only at hz_le; omega
    · omega

private def wedgeLift {n m : Nat} {I : Type 0} (idx : I) :
    Option (SphereCell n m) → WedgeSpheresLevel n I m
  | none => none
  | some c => some (idx, c)

private def wedgeFace (n : Nat) (I : Type 0) (m : Nat) (i : Fin (m + 2)) :
    WedgeSpheresLevel n I (m + 1) → WedgeSpheresLevel n I m
  | none => none
  | some (idx, c) => wedgeLift idx (sphereFace n m i (some c))

private def wedgeDegen (n : Nat) (I : Type 0) (m : Nat) (i : Fin (m + 1)) :
    WedgeSpheresLevel n I m → WedgeSpheresLevel n I (m + 1)
  | none => none
  | some (idx, c) => wedgeLift idx (sphereDegen n m i (some c))

private theorem wedgeFace_lift {n m : Nat} {I : Type 0} (idx : I) (i : Fin (m + 2))
    (x : Option (SphereCell n (m + 1))) :
    wedgeFace n I m i (wedgeLift idx x) = wedgeLift idx (sphereFace n m i x) := by
  cases x <;> rfl

private theorem wedgeDegen_lift {n m : Nat} {I : Type 0} (idx : I) (i : Fin (m + 1))
    (x : Option (SphereCell n m)) :
    wedgeDegen n I m i (wedgeLift idx x) = wedgeLift idx (sphereDegen n m i x) := by
  cases x <;> rfl

private def wedgePtdSSet (n : Nat) (I : Type 0) : PtdSSet where
  level m := WedgeSpheresLevel n I m
  base _ := none
  face := wedgeFace n I
  degen := wedgeDegen n I
  face_base _ _ := rfl
  degen_base _ _ := rfl
  face_face m i j hij x := by
    cases x with
    | none => rfl
    | some p =>
      change wedgeFace n I m i (wedgeFace n I (m + 1) j.succ (wedgeLift p.1 (some p.2))) =
        wedgeFace n I m j (wedgeFace n I (m + 1) i.castSucc (wedgeLift p.1 (some p.2)))
      rw [wedgeFace_lift, wedgeFace_lift, wedgeFace_lift, wedgeFace_lift]
      exact congrArg (wedgeLift p.1) ((spherePtdSSet n).face_face m i j hij (some p.2))
  degen_degen m i j hij x := by
    cases x with
    | none => rfl
    | some p =>
      change wedgeDegen n I (m + 1) j.succ (wedgeDegen n I m i (wedgeLift p.1 (some p.2))) =
        wedgeDegen n I (m + 1) i.castSucc (wedgeDegen n I m j (wedgeLift p.1 (some p.2)))
      rw [wedgeDegen_lift, wedgeDegen_lift, wedgeDegen_lift, wedgeDegen_lift]
      exact congrArg (wedgeLift p.1) ((spherePtdSSet n).degen_degen m i j hij (some p.2))
  face_degen_lt m i j hij x := by
    cases x with
    | none => rfl
    | some p =>
      change wedgeFace n I (m + 1) i.castSucc (wedgeDegen n I (m + 1) j.succ (wedgeLift p.1 (some p.2))) =
        wedgeDegen n I m j (wedgeFace n I m i (wedgeLift p.1 (some p.2)))
      rw [wedgeDegen_lift, wedgeFace_lift, wedgeFace_lift, wedgeDegen_lift]
      exact congrArg (wedgeLift p.1) ((spherePtdSSet n).face_degen_lt m i j hij (some p.2))
  face_degen_eq1 m i x := by
    cases x with
    | none => rfl
    | some p =>
      change wedgeFace n I m i.castSucc (wedgeDegen n I m i (wedgeLift p.1 (some p.2))) =
        wedgeLift p.1 (some p.2)
      rw [wedgeDegen_lift, wedgeFace_lift]
      exact congrArg (wedgeLift p.1) ((spherePtdSSet n).face_degen_eq1 m i (some p.2))
  face_degen_eq2 m i x := by
    cases x with
    | none => rfl
    | some p =>
      change wedgeFace n I m i.succ (wedgeDegen n I m i (wedgeLift p.1 (some p.2))) =
        wedgeLift p.1 (some p.2)
      rw [wedgeDegen_lift, wedgeFace_lift]
      exact congrArg (wedgeLift p.1) ((spherePtdSSet n).face_degen_eq2 m i (some p.2))
  face_degen_gt m i j hji x := by
    cases x with
    | none => rfl
    | some p =>
      change wedgeFace n I (m + 1) i.succ (wedgeDegen n I (m + 1) j.castSucc (wedgeLift p.1 (some p.2))) =
        wedgeDegen n I m j (wedgeFace n I m i (wedgeLift p.1 (some p.2)))
      rw [wedgeDegen_lift, wedgeFace_lift, wedgeFace_lift, wedgeDegen_lift]
      exact congrArg (wedgeLift p.1) ((spherePtdSSet n).face_degen_gt m i j hji (some p.2))

private theorem wedgePtdSSet_reduced (n : Nat) (I : Type 0) : IsNReduced n (wedgePtdSSet n I) := by
  intro m hm x
  cases x with
  | none => rfl
  | some p =>
    exfalso
    have h := spherePtdSSet_reduced n m hm (some p.2)
    cases h

private def wedgeMap (n : Nat) {I J : Type 0} (f : I → J) :
    PtdSSetHom (wedgePtdSSet n I) (wedgePtdSSet n J) where
  map _ x :=
    match x with
    | none => none
    | some (i, c) => some (f i, c)
  map_base _ := rfl
  map_face m i x := by
    cases x with
    | none => rfl
    | some p =>
      dsimp only [wedgePtdSSet, wedgeFace]
      cases sphereFace n m i (some p.2) <;> rfl
  map_degen m i x := by
    cases x with
    | none => rfl
    | some p =>
      dsimp only [wedgePtdSSet, wedgeDegen]
      cases sphereDegen n m i (some p.2) <;> rfl

private theorem ptdSSetHom_ext {X Y : PtdSSet} {f g : PtdSSetHom X Y}
    (h : ∀ m x, f.map m x = g.map m x) : f = g := by
  cases f; cases g
  congr
  funext m x; exact h m x

private theorem wedgeMap_id (n : Nat) (I : Type 0) :
    wedgeMap n (fun x : I => x) = PtdSSetCat.id (wedgePtdSSet n I) := by
  apply ptdSSetHom_ext
  intro m x; cases x <;> rfl

private theorem wedgeMap_comp (n : Nat) {I J K : Type 0} (f : I → J) (g : J → K) :
    PtdSSetCat.comp (wedgeMap n f) (wedgeMap n g) = wedgeMap n (fun x => g (f x)) := by
  apply ptdSSetHom_ext
  intro m x; cases x <;> rfl

private def diagWedgeSpheres (n : Nat) (Z : SimplicialObj PtdSSetCat) :
    SimplicialObj PtdSSetCat where
  obj m := wedgePtdSSet n ((Z.obj m).level m)
  face m i := wedgeMap n (fun x => (Z.face m i).map m ((Z.obj (m + 1)).face m i x))
  degen m i := wedgeMap n (fun x => (Z.degen m i).map (m + 1) ((Z.obj m).degen m i x))
  face_face m i j hij := by
    rw [wedgeMap_comp, wedgeMap_comp]
    apply congrArg (wedgeMap n); funext x
    rw [← (Z.face (m + 1) j.succ).map_face m i]
    have hZ := congrFun (congrArg (fun h => h.map m) (Z.face_face m i j hij))
      ((Z.obj (m + 2)).face m i ((Z.obj (m + 2)).face (m + 1) j.succ x))
    dsimp only [PtdSSetCat] at hZ
    rw [hZ, (Z.obj (m + 2)).face_face m i j hij x, ← (Z.face (m + 1) i.castSucc).map_face m j]
  degen_degen m i j hij := by
    rw [wedgeMap_comp, wedgeMap_comp]
    apply congrArg (wedgeMap n); funext x
    rw [← (Z.degen m i).map_degen (m + 1) j.succ]
    have hZ := congrFun (congrArg (fun h => h.map (m + 2)) (Z.degen_degen m i j hij))
      ((Z.obj m).degen (m + 1) j.succ ((Z.obj m).degen m i x))
    dsimp only [PtdSSetCat] at hZ
    rw [hZ, (Z.obj m).degen_degen m i j hij x, (Z.degen m j).map_degen (m + 1) i.castSucc]
  face_degen_lt m i j hij := by
    rw [wedgeMap_comp, wedgeMap_comp]
    apply congrArg (wedgeMap n); funext x
    rw [← (Z.degen (m + 1) j.succ).map_face (m + 1) i.castSucc]
    have hZ := congrFun (congrArg (fun h => h.map (m + 1)) (Z.face_degen_lt m i j hij))
      ((Z.obj (m + 1)).face (m + 1) i.castSucc ((Z.obj (m + 1)).degen (m + 1) j.succ x))
    dsimp only [PtdSSetCat] at hZ
    rw [hZ, (Z.obj (m + 1)).face_degen_lt m i j hij x, (Z.face m i).map_degen m j]
  face_degen_eq1 m i := by
    rw [wedgeMap_comp]
    have hfun : (fun x => (Z.face m i.castSucc).map m
        ((Z.obj (m + 1)).face m i.castSucc ((Z.degen m i).map (m + 1) ((Z.obj m).degen m i x)))) =
        fun x => x := by
      funext x
      rw [← (Z.degen m i).map_face m i.castSucc]
      have hZ := congrFun (congrArg (fun h => h.map m) (Z.face_degen_eq1 m i))
        ((Z.obj m).face m i.castSucc ((Z.obj m).degen m i x))
      dsimp only [PtdSSetCat] at hZ
      rw [hZ, (Z.obj m).face_degen_eq1 m i x]
    rw [hfun, wedgeMap_id]
  face_degen_eq2 m i := by
    rw [wedgeMap_comp]
    have hfun : (fun x => (Z.face m i.succ).map m
        ((Z.obj (m + 1)).face m i.succ ((Z.degen m i).map (m + 1) ((Z.obj m).degen m i x)))) =
        fun x => x := by
      funext x
      rw [← (Z.degen m i).map_face m i.succ]
      have hZ := congrFun (congrArg (fun h => h.map m) (Z.face_degen_eq2 m i))
        ((Z.obj m).face m i.succ ((Z.obj m).degen m i x))
      dsimp only [PtdSSetCat] at hZ
      rw [hZ, (Z.obj m).face_degen_eq2 m i x]
    rw [hfun, wedgeMap_id]
  face_degen_gt m i j hji := by
    rw [wedgeMap_comp, wedgeMap_comp]
    apply congrArg (wedgeMap n); funext x
    rw [← (Z.degen (m + 1) j.castSucc).map_face (m + 1) i.succ]
    have hZ := congrFun (congrArg (fun h => h.map (m + 1)) (Z.face_degen_gt m i j hji))
      ((Z.obj (m + 1)).face (m + 1) i.succ ((Z.obj (m + 1)).degen (m + 1) j.castSucc x))
    dsimp only [PtdSSetCat] at hZ
    rw [hZ, (Z.obj (m + 1)).face_degen_gt m i j hji x, (Z.face m i).map_degen m j]

private theorem part2_spheres_and_diagonal :
    ∀ (n : Nat),
      ∃ (S : PtdSSet),
        (∀ m : Nat, S.level m = Option (SphereCell n m)) ∧
        IsNReduced n S ∧
        (∃ c : S.level (n + 1), c ≠ S.base (n + 1) ∧
          ∀ c' : S.level (n + 1), c' ≠ S.base (n + 1) → c' = c) ∧
        (∀ Z : SimplicialObj PtdSSetCat,
          ∃ D : SimplicialObj PtdSSetCat,
            (∀ m : Nat, (D.obj m).level = WedgeSpheresLevel n ((Z.obj m).level m)) ∧
            (∀ m : Nat, IsNReduced n (D.obj m))) := by
  intro n
  exact ⟨spherePtdSSet n, fun _ => rfl, spherePtdSSet_reduced n, spherePtdSSet_unique_top n,
    fun Z => ⟨diagWedgeSpheres n Z, fun _ => rfl, fun m => wedgePtdSSet_reduced n _⟩⟩

/-! ## Section 3: General n-Connected Homotopy Resolution Theorem -/

private def idAdj (C : Cat) : Adjunction (idFunctor C) (idFunctor C) where
  unit := { app := fun X => C.id X, natural := fun f => by dsimp only [idFunctor, compFunctor]; rw [C.comp_id, C.id_comp] }
  counit := { app := fun X => C.id X, natural := fun f => by dsimp only [idFunctor, compFunctor]; rw [C.comp_id, C.id_comp] }
  left_triangle X := C.id_comp (C.id X)
  right_triangle X := C.id_comp (C.id X)

private def compAdj {C D E : Cat}
    {L1 : S_mo_402528.Functor C D} {R1 : S_mo_402528.Functor D C} (A1 : Adjunction L1 R1)
    {L2 : S_mo_402528.Functor D E} {R2 : S_mo_402528.Functor E D} (A2 : Adjunction L2 R2) :
    Adjunction (compFunctor L1 L2) (compFunctor R2 R1) where
  unit :=
    { app := fun X => C.comp (A1.unit.app X) (R1.map (A2.unit.app (L1.obj X)))
      natural := fun f => by
        have h1 := A1.unit.natural f
        have h2 := A2.unit.natural (L1.map f)
        erw [← C.comp_assoc, h1, C.comp_assoc, C.comp_assoc, ← R1.map_comp, ← R1.map_comp, h2]; rfl }
  counit :=
    { app := fun Z => E.comp (L2.map (A1.counit.app (R2.obj Z))) (A2.counit.app Z)
      natural := fun f => by
        have h1 := A1.counit.natural (R2.map f)
        have h2 := A2.counit.natural f
        erw [← E.comp_assoc, ← L2.map_comp, h1, L2.map_comp, E.comp_assoc, h2, ← E.comp_assoc] }
  left_triangle X := by
    have hnat1 := A1.counit.natural (A2.unit.app (L1.obj X))
    dsimp only [idFunctor, compFunctor] at hnat1
    have htri1 := A1.left_triangle X
    have htri2 := A2.left_triangle (L1.obj X)
    change E.comp (L2.map (L1.map (C.comp (A1.unit.app X) (R1.map (A2.unit.app (L1.obj X))))))
        (E.comp (L2.map (A1.counit.app (R2.obj (L2.obj (L1.obj X))))) (A2.counit.app (L2.obj (L1.obj X)))) =
      E.id (L2.obj (L1.obj X))
    erw [L1.map_comp, L2.map_comp, E.comp_assoc,
      ← E.comp_assoc (L2.map (L1.map (R1.map (A2.unit.app (L1.obj X))))),
      ← L2.map_comp, hnat1, L2.map_comp, ← E.comp_assoc, ← E.comp_assoc, ← L2.map_comp,
      htri1, L2.map_id, E.id_comp, htri2]
  right_triangle Z := by
    have hnat2 := A2.unit.natural (A1.counit.app (R2.obj Z))
    dsimp only [idFunctor, compFunctor] at hnat2
    have htri1 := A1.right_triangle (R2.obj Z)
    have htri2 := A2.right_triangle Z
    change C.comp (C.comp (A1.unit.app (R1.obj (R2.obj Z))) (R1.map (A2.unit.app (L1.obj (R1.obj (R2.obj Z))))))
        (R1.map (R2.map (E.comp (L2.map (A1.counit.app (R2.obj Z))) (A2.counit.app Z)))) =
      C.id (R1.obj (R2.obj Z))
    erw [R2.map_comp, R1.map_comp, C.comp_assoc,
      ← C.comp_assoc (R1.map (A2.unit.app (L1.obj (R1.obj (R2.obj Z))))),
      ← R1.map_comp, ← hnat2, R1.map_comp, ← C.comp_assoc, ← C.comp_assoc, htri1, C.id_comp,
      ← R1.map_comp, htri2, R1.map_id]

private theorem iterFunctor_succ_left {C : Cat} (F : S_mo_402528.Functor C C) (n : Nat) :
    iterFunctor F (n + 1) = compFunctor F (iterFunctor F n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change compFunctor (iterFunctor F (n + 1)) F = compFunctor F (compFunctor (iterFunctor F n) F)
    rw [ih]; rfl

private def iterAdj {C : Cat} {L R : S_mo_402528.Functor C C} (A : Adjunction L R) :
    (n : Nat) → Adjunction (iterFunctor L n) (iterFunctor R n)
  | 0 => idAdj C
  | n + 1 =>
    let A' := compAdj (iterAdj A n) A
    (iterFunctor_succ_left R n).symm ▸ A'

private theorem conn_zero_of_n {C : Cat} (H : PointedHomotopyCat C) (n : Nat) (X : C.Obj)
    (h : H.isConn n X) : H.isConn 0 X := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih (H.conn_mono n X h)

private theorem iter_susp_conn {C : Cat} (H : PointedHomotopyCat C) (n : Nat) (Z : C.Obj) :
    H.isConn n ((iterFunctor H.susp (n + 1)).obj Z) := by
  induction n generalizing Z with
  | zero => exact H.susp_zero_conn Z
  | succ n ih => exact H.susp_conn n _ (ih Z)

private theorem mapAugSimplicial_comp {C D E : Cat}
    (F : S_mo_402528.Functor C D) (G : S_mo_402528.Functor D E)
    (A : AugSimplicialObj C) :
    mapAugSimplicial (compFunctor F G) A = mapAugSimplicial G (mapAugSimplicial F A) := rfl

private theorem iter_loop_realize_weq {C : Cat} (H : PointedHomotopyCat C) (n : Nat) :
    ∀ (A : AugSimplicialObj C),
      (∀ k : Nat, H.isConn n (A.obj k)) →
      H.isConn n A.augObj →
      H.W (H.realizeAug (mapAugSimplicial (iterFunctor H.loop (n + 1)) A)) →
      H.W (H.realizeAug A) := by
  induction n with
  | zero =>
    intro A hA haug hW
    have hloop : H.W (H.loop.map (H.realizeAug A)) := H.loop_realize_zero A hA hW
    exact H.loop_reflects_weq (H.realizeAug A) (H.realize_conn 0 A.toSimplicialObj hA) haug hloop
  | succ n ih =>
    intro A hA haug hW
    have hcomm := iterFunctor_succ_left H.loop (n + 1)
    have hW1 : H.W (H.realizeAug (mapAugSimplicial (iterFunctor H.loop (n + 1))
        (mapAugSimplicial H.loop A))) := by
      rw [← mapAugSimplicial_comp, ← hcomm]; exact hW
    have hA_loop : ∀ k : Nat, H.isConn n ((mapAugSimplicial H.loop A).obj k) :=
      fun k => H.loop_conn n (A.obj k) (hA k)
    have haug_loop : H.isConn n (mapAugSimplicial H.loop A).augObj :=
      H.loop_conn n A.augObj haug
    have hW_loop : H.W (H.realizeAug (mapAugSimplicial H.loop A)) :=
      ih (mapAugSimplicial H.loop A) hA_loop haug_loop hW1
    have hA0 : ∀ k : Nat, H.isConn 0 (A.obj k) :=
      fun k => conn_zero_of_n H (n + 1) (A.obj k) (hA k)
    have hloop : H.W (H.loop.map (H.realizeAug A)) :=
      H.loop_realize_zero A hA0 hW_loop
    exact H.loop_reflects_weq (H.realizeAug A)
      (H.realize_conn 0 A.toSimplicialObj hA0)
      (conn_zero_of_n H (n + 1) A.augObj haug)
      hloop

private theorem part3_general_resolution :
    ∀ (C : Cat) (H : PointedHomotopyCat C) (n : Nat) (X : C.Obj),
      H.isConn n X →
      ∃ (B : AugSimplicialObj C),
        B.augObj = X ∧
        (∀ k : Nat, ∃ Z : C.Obj, B.obj k = (iterFunctor H.susp (n + 1)).obj Z) ∧
        (∀ k : Nat, H.isConn n (B.obj k)) ∧
        H.W (H.realizeAug B) := by
  intro C H n X hX
  let An := iterAdj H.adj (n + 1)
  let B := barResolution An X
  have hZ : ∀ k : Nat, ∃ Z : C.Obj, B.obj k = (iterFunctor H.susp (n + 1)).obj Z := by
    intro k
    exact ⟨(iterFunctor H.loop (n + 1)).obj ((iterFunctor (compFunctor (iterFunctor H.loop (n + 1)) (iterFunctor H.susp (n + 1))) k).obj X), rfl⟩
  have hBconn : ∀ k : Nat, H.isConn n (B.obj k) := by
    intro k
    rcases hZ k with ⟨Z, hZk⟩
    rw [hZk]
    exact iter_susp_conn H n Z
  have hED := barExtraDegen An X
  have hW_loop : H.W (H.realizeAug (mapAugSimplicial (iterFunctor H.loop (n + 1)) B)) :=
    H.realize_extra_degen _ hED
  have hW : H.W (H.realizeAug B) :=
    iter_loop_realize_weq H n B hBconn hX hW_loop
  exact ⟨B, rfl, hZ, hBconn, hW⟩

/-! ## Section 4: Concrete Instantiation on Non-Negatively Graded Chain Complexes -/

private theorem ab_add_right_neg (G : AbGroup) (a : G.Carrier) : G.add a (G.neg a) = G.zero := by
  rw [G.add_comm, G.add_left_neg]

private theorem ab_neg_unique (G : AbGroup) (a b : G.Carrier) (h : G.add a b = G.zero) :
    b = G.neg a := by
  have h1 : G.add (G.neg a) (G.add a b) = G.add (G.neg a) G.zero := congrArg (G.add (G.neg a)) h
  rw [← G.add_assoc, G.add_left_neg, G.zero_add, G.add_zero] at h1
  exact h1

private theorem ab_neg_zero (G : AbGroup) : G.neg G.zero = G.zero :=
  (ab_neg_unique G G.zero G.zero (G.zero_add G.zero)).symm

private theorem ab_neg_neg (G : AbGroup) (a : G.Carrier) : G.neg (G.neg a) = a :=
  (ab_neg_unique G (G.neg a) a (G.add_left_neg a)).symm

private theorem ab_neg_add (G : AbGroup) (a b : G.Carrier) :
    G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  apply (ab_neg_unique G (G.add a b) (G.add (G.neg a) (G.neg b)) _).symm
  rw [G.add_assoc, ← G.add_assoc b (G.neg a) (G.neg b), G.add_comm b (G.neg a),
    G.add_assoc (G.neg a) b (G.neg b), ab_add_right_neg, G.add_zero, ab_add_right_neg]

private theorem ab_add_sub_cancel (G : AbGroup) (a b : G.Carrier) :
    G.add (G.add a (G.neg b)) b = a := by
  rw [G.add_assoc, G.add_left_neg, G.add_zero]

private theorem abHom_neg {A B : AbGroup} (f : AbHom A B) (a : A.Carrier) :
    f.fn (A.neg a) = B.neg (f.fn a) := by
  apply ab_neg_unique B (f.fn a) (f.fn (A.neg a))
  rw [← f.map_add, ab_add_right_neg, f.map_zero]

private def abSign (G : AbGroup) (n : Nat) (a : G.Carrier) : G.Carrier :=
  if n % 2 = 0 then a else G.neg a

private theorem abSign_zero (G : AbGroup) (a : G.Carrier) : abSign G 0 a = a := rfl

private theorem abSign_succ (G : AbGroup) (n : Nat) (a : G.Carrier) :
    abSign G (n + 1) a = G.neg (abSign G n a) := by
  unfold abSign
  by_cases h : n % 2 = 0
  · have h1 : (n + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (n + 1) % 2 = 0 := by omega
    simp [h, h1, ab_neg_neg]

private theorem abSign_add_succ (G : AbGroup) (n : Nat) (a : G.Carrier) :
    G.add (abSign G n a) (abSign G (n + 1) a) = G.zero := by
  rw [abSign_succ, ab_add_right_neg]

private theorem abSign_zero_elem (G : AbGroup) (n : Nat) : abSign G n G.zero = G.zero := by
  unfold abSign; split
  · rfl
  · exact ab_neg_zero G

private theorem abSign_add (G : AbGroup) (n : Nat) (a b : G.Carrier) :
    abSign G n (G.add a b) = G.add (abSign G n a) (abSign G n b) := by
  unfold abSign; split
  · rfl
  · exact ab_neg_add G a b

private theorem abSign_neg (G : AbGroup) (n : Nat) (a : G.Carrier) :
    abSign G n (G.neg a) = G.neg (abSign G n a) := by
  unfold abSign; split
  · rfl
  · rfl

private theorem abSign_hom {A B : AbGroup} (f : AbHom A B) (n : Nat) (a : A.Carrier) :
    f.fn (abSign A n a) = abSign B n (f.fn a) := by
  unfold abSign; split
  · rfl
  · exact abHom_neg f a

private def abSum (G : AbGroup) : {m : Nat} → (Fin m → G.Carrier) → G.Carrier
  | 0, _ => G.zero
  | m + 1, f => G.add (abSum G (fun i : Fin m => f i.castSucc)) (f ⟨m, Nat.lt_succ_self m⟩)

private theorem abSum_zero (G : AbGroup) (m : Nat) : abSum G (fun _ : Fin m => G.zero) = G.zero := by
  induction m with
  | zero => rfl
  | succ m ih => unfold abSum; rw [ih, G.zero_add]

private theorem abSum_add (G : AbGroup) {m : Nat} (f g : Fin m → G.Carrier) :
    abSum G (fun i => G.add (f i) (g i)) = G.add (abSum G f) (abSum G g) := by
  induction m with
  | zero => exact (G.zero_add G.zero).symm
  | succ m ih =>
    unfold abSum
    rw [ih]
    rw [G.add_assoc, ← G.add_assoc (abSum G (fun i : Fin m => g i.castSucc)),
      G.add_comm (abSum G (fun i : Fin m => g i.castSucc)) (f ⟨m, Nat.lt_succ_self m⟩),
      G.add_assoc (f ⟨m, Nat.lt_succ_self m⟩), ← G.add_assoc]

private theorem abSum_neg (G : AbGroup) {m : Nat} (f : Fin m → G.Carrier) :
    abSum G (fun i => G.neg (f i)) = G.neg (abSum G f) := by
  induction m with
  | zero => exact (ab_neg_zero G).symm
  | succ m ih =>
    unfold abSum
    rw [ih, ab_neg_add]

private theorem abSum_hom {A B : AbGroup} (h : AbHom A B) {m : Nat} (f : Fin m → A.Carrier) :
    h.fn (abSum A f) = abSum B (fun i => h.fn (f i)) := by
  induction m with
  | zero => exact h.map_zero
  | succ m ih =>
    unfold abSum
    rw [h.map_add, ih]

private theorem abSum_sign (G : AbGroup) (k : Nat) {m : Nat} (f : Fin m → G.Carrier) :
    abSign G k (abSum G f) = abSum G (fun i => abSign G k (f i)) := by
  unfold abSign; split
  · rfl
  · exact (abSum_neg G f).symm

private theorem abSum_congr (G : AbGroup) {m : Nat} {f g : Fin m → G.Carrier}
    (h : ∀ i, f i = g i) : abSum G f = abSum G g := by
  have hfun : f = g := funext h
  cases hfun; rfl

private theorem abSum_succ_head (G : AbGroup) {m : Nat} (f : Fin (m + 1) → G.Carrier) :
    abSum G f = G.add (f ⟨0, Nat.zero_lt_succ m⟩) (abSum G (fun i : Fin m => f i.succ)) := by
  induction m with
  | zero =>
    change G.add G.zero (f ⟨0, Nat.zero_lt_one⟩) = G.add (f ⟨0, Nat.zero_lt_one⟩) G.zero
    rw [G.zero_add, G.add_zero]
  | succ m ih =>
    change G.add (abSum G (fun i : Fin (m + 1) => f i.castSucc)) (f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩) =
      G.add (f ⟨0, Nat.zero_lt_succ (m + 1)⟩)
        (G.add (abSum G (fun i : Fin m => f i.succ.castSucc)) (f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩))
    rw [ih (fun i : Fin (m + 1) => f i.castSucc), G.add_assoc]
    rfl

private theorem abSum_pair_cancel (G : AbGroup) :
    ∀ (n : Nat) (F : Fin (n + 1) → Fin (n + 2) → G.Carrier),
      (∀ (i j : Fin (n + 1)), i.1 ≤ j.1 → F i j.succ = F j i.castSucc) →
      abSum G (fun i => abSign G i.1 (abSum G (fun j => abSign G j.1 (F i j)))) = G.zero := by
  intro n
  induction n with
  | zero =>
    intro F hF
    rw [abSum_succ_head]
    change G.add (abSign G 0 (abSum G (fun j => abSign G j.1 (F ⟨0, Nat.zero_lt_one⟩ j)))) G.zero = G.zero
    rw [G.add_zero, abSign_zero, abSum_succ_head, abSum_succ_head]
    have h00 := hF ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ (Nat.le_refl 0)
    change G.add (abSign G 0 (F ⟨0, Nat.zero_lt_one⟩ (⟨0, Nat.zero_lt_one⟩ : Fin 1).castSucc))
      (G.add (abSign G 1 (F ⟨0, Nat.zero_lt_one⟩ (⟨0, Nat.zero_lt_one⟩ : Fin 1).succ)) G.zero) = G.zero
    rw [G.add_zero, h00, abSign_add_succ]
  | succ n ih =>
    intro F hF
    rw [abSum_succ_head]
    -- Head i = 0:
    have hhead : abSign G 0 (abSum G (fun j : Fin (n + 3) => abSign G j.1 (F ⟨0, Nat.zero_lt_succ _⟩ j))) =
        abSum G (fun j' : Fin (n + 1) => abSign G (j'.1 + 2) (F ⟨0, Nat.zero_lt_succ _⟩ j'.succ.succ)) := by
      rw [abSign_zero, abSum_succ_head, abSum_succ_head]
      have h00 := hF ⟨0, Nat.zero_lt_succ _⟩ ⟨0, Nat.zero_lt_succ _⟩ (Nat.le_refl 0)
      change G.add (abSign G 0 (F ⟨0, Nat.zero_lt_succ _⟩ (⟨0, Nat.zero_lt_succ _⟩ : Fin (n + 2)).castSucc))
        (G.add (abSign G 1 (F ⟨0, Nat.zero_lt_succ _⟩ (⟨0, Nat.zero_lt_succ _⟩ : Fin (n + 2)).succ))
          (abSum G (fun j' : Fin (n + 1) => abSign G (j'.1 + 2) (F ⟨0, Nat.zero_lt_succ _⟩ j'.succ.succ)))) = _
      rw [← G.add_assoc, h00, abSign_add_succ, G.zero_add]
    rw [hhead]
    -- Tail i = i'.succ: split inner sum into j = 0 and j = j'.succ
    have htail : abSum G (fun i' : Fin (n + 1) =>
        abSign G i'.succ.1 (abSum G (fun j : Fin (n + 3) => abSign G j.1 (F i'.succ j)))) =
      G.add
        (abSum G (fun i' : Fin (n + 1) => abSign G (i'.1 + 1) (F i'.succ ⟨0, Nat.zero_lt_succ _⟩)))
        (abSum G (fun i' : Fin (n + 1) =>
          abSign G (i'.1 + 1) (abSum G (fun j' : Fin (n + 2) => abSign G (j'.1 + 1) (F i'.succ j'.succ))))) := by
      rw [← abSum_add]
      apply abSum_congr; intro i'
      rw [abSum_succ_head, abSign_add, abSign_zero]
      rfl
    rw [htail, ← G.add_assoc]
    -- Cancel head with j=0 part of tail
    have hcancel : G.add
        (abSum G (fun j' : Fin (n + 1) => abSign G (j'.1 + 2) (F ⟨0, Nat.zero_lt_succ _⟩ j'.succ.succ)))
        (abSum G (fun i' : Fin (n + 1) => abSign G (i'.1 + 1) (F i'.succ ⟨0, Nat.zero_lt_succ _⟩))) =
        G.zero := by
      rw [← abSum_add]
      have h0 : (fun i' : Fin (n + 1) =>
          G.add (abSign G (i'.1 + 2) (F ⟨0, Nat.zero_lt_succ _⟩ i'.succ.succ))
            (abSign G (i'.1 + 1) (F i'.succ ⟨0, Nat.zero_lt_succ _⟩))) =
          fun _ => G.zero := by
        funext i'
        have h0i := hF ⟨0, Nat.zero_lt_succ _⟩ i'.succ (Nat.zero_le _)
        change G.add (abSign G (i'.1 + 2) (F ⟨0, Nat.zero_lt_succ _⟩ i'.succ.succ))
          (abSign G (i'.1 + 1) (F i'.succ (⟨0, Nat.zero_lt_succ _⟩ : Fin (n + 2)).castSucc)) = G.zero
        rw [h0i, G.add_comm]
        exact abSign_add_succ G (i'.1 + 1) _
      rw [h0, abSum_zero]
    rw [hcancel, G.zero_add]
    -- Remaining term: both i and j shifted by +1, so (-1)^{i+1} (-1)^{j+1} = (-1)^i (-1)^j
    have hshift : abSum G (fun i' : Fin (n + 1) =>
        abSign G (i'.1 + 1) (abSum G (fun j' : Fin (n + 2) => abSign G (j'.1 + 1) (F i'.succ j'.succ)))) =
      abSum G (fun i' : Fin (n + 1) =>
        abSign G i'.1 (abSum G (fun j' : Fin (n + 2) => abSign G j'.1 (F i'.succ j'.succ)))) := by
      apply abSum_congr; intro i'
      have h1 : abSum G (fun j' : Fin (n + 2) => abSign G (j'.1 + 1) (F i'.succ j'.succ)) =
          G.neg (abSum G (fun j' : Fin (n + 2) => abSign G j'.1 (F i'.succ j'.succ))) := by
        rw [← abSum_neg]
        apply abSum_congr; intro j'; exact abSign_succ G j'.1 _
      rw [h1, abSign_succ, abSign_neg, ab_neg_neg]
    rw [hshift]
    exact ih (fun i' j' => F i'.succ j'.succ) (fun i' j' hij => hF i'.succ j'.succ (Nat.succ_le_succ hij))

private def zeroAb : AbGroup where
  Carrier := PUnit
  zero := PUnit.unit
  add _ _ := PUnit.unit
  neg _ := PUnit.unit
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_zero _ := rfl
  add_left_neg _ := rfl
  add_comm _ _ := rfl

private def kerAb {A B : AbGroup} (f : AbHom A B) : AbGroup where
  Carrier := { a : A.Carrier // f.fn a = B.zero }
  zero := ⟨A.zero, f.map_zero⟩
  add x y := ⟨A.add x.1 y.1, by rw [f.map_add, x.2, y.2, B.zero_add]⟩
  neg x := ⟨A.neg x.1, by rw [abHom_neg, x.2, ab_neg_zero]⟩
  add_assoc x y z := Subtype.ext (A.add_assoc x.1 y.1 z.1)
  zero_add x := Subtype.ext (A.zero_add x.1)
  add_zero x := Subtype.ext (A.add_zero x.1)
  add_left_neg x := Subtype.ext (A.add_left_neg x.1)
  add_comm x y := Subtype.ext (A.add_comm x.1 y.1)

private def chSuspObj (C : ChainComplex) : ChainComplex where
  deg
    | 0 => zeroAb
    | k + 1 => C.deg k
  d
    | 0 => ⟨fun _ => PUnit.unit, rfl, fun _ _ => rfl⟩
    | k + 1 => C.d k
  d_sq
    | 0, _ => rfl
    | k + 1, x => C.d_sq k x

private def chSuspMap {A B : ChainComplex} (f : ChainHom A B) :
    ChainHom (chSuspObj A) (chSuspObj B) where
  fn
    | 0 => ⟨fun _ => PUnit.unit, rfl, fun _ _ => rfl⟩
    | k + 1 => f.fn k
  comm
    | 0, _ => rfl
    | k + 1, x => f.comm k x

private def chSusp : S_mo_402528.Functor ChCat ChCat where
  obj := chSuspObj
  map := chSuspMap
  map_id A := by
    cases A
    dsimp only [chSuspMap, ChCat]
    congr; funext k; cases k <;> rfl
  map_comp f g := by
    dsimp only [chSuspMap, ChCat]
    congr; funext k; cases k <;> rfl

private def chLoopObj (C : ChainComplex) : ChainComplex where
  deg
    | 0 => kerAb (C.d 0)
    | k + 1 => C.deg (k + 2)
  d
    | 0 =>
      ⟨fun x => ⟨(C.d 1).fn x, C.d_sq 0 x⟩,
       Subtype.ext (C.d 1).map_zero,
       fun a b => Subtype.ext ((C.d 1).map_add a b)⟩
    | k + 1 => C.d (k + 2)
  d_sq
    | 0, x => Subtype.ext (C.d_sq 1 x)
    | k + 1, x => C.d_sq (k + 2) x

private def chLoopMap {A B : ChainComplex} (f : ChainHom A B) :
    ChainHom (chLoopObj A) (chLoopObj B) where
  fn
    | 0 =>
      ⟨fun x => ⟨(f.fn 1).fn x.1, by rw [f.comm 0, x.2, (f.fn 0).map_zero]⟩,
       Subtype.ext (f.fn 1).map_zero,
       fun a b => Subtype.ext ((f.fn 1).map_add a.1 b.1)⟩
    | k + 1 => f.fn (k + 2)
  comm
    | 0, x => Subtype.ext (f.comm 1 x)
    | k + 1, x => f.comm (k + 2) x

private def chLoop : S_mo_402528.Functor ChCat ChCat where
  obj := chLoopObj
  map := chLoopMap
  map_id A := by
    dsimp only [chLoopMap, ChCat]
    congr; funext k; cases k
    · rfl
    · rfl
  map_comp f g := by
    dsimp only [chLoopMap, ChCat]
    congr; funext k; cases k
    · rfl
    · rfl

private theorem abHom_ext {A B : AbGroup} {f g : AbHom A B} (h : ∀ x, f.fn x = g.fn x) : f = g := by
  cases f; cases g; congr; funext x; exact h x

private theorem chainHom_ext {A B : ChainComplex} {f g : ChainHom A B}
    (h : ∀ k x, (f.fn k).fn x = (g.fn k).fn x) : f = g := by
  cases f; cases g; congr; funext k; exact abHom_ext (h k)

private def chAdj : Adjunction chSusp chLoop where
  unit :=
    { app := fun A =>
        { fn := fun k =>
            match k with
            | 0 => ⟨fun x => ⟨x, rfl⟩, rfl, fun _ _ => rfl⟩
            | k + 1 => ⟨fun x => x, rfl, fun _ _ => rfl⟩
          comm := fun k x => by cases k <;> rfl }
      natural := fun f => by
        cases f; dsimp only [ChCat, idFunctor, compFunctor, chSusp, chLoop, chSuspMap, chLoopMap]
        congr; funext k; cases k <;> rfl }
  counit :=
    { app := fun B =>
        { fn := fun k =>
            match k with
            | 0 => ⟨fun _ => (B.deg 0).zero, rfl, fun _ _ => ((B.deg 0).zero_add _).symm⟩
            | 1 => ⟨fun x => x.1, rfl, fun _ _ => rfl⟩
            | k + 2 => ⟨fun x => x, rfl, fun _ _ => rfl⟩
          comm := fun k x => by
            cases k with
            | zero => exact x.2
            | succ k => cases k <;> rfl }
      natural := fun f => by
        dsimp only [ChCat, idFunctor, compFunctor, chSusp, chLoop, chSuspMap, chLoopMap]
        congr; funext k
        cases k with
        | zero =>
          exact abHom_ext (fun _ => (f.fn 0).map_zero.symm)
        | succ k =>
          cases k <;> rfl }
  left_triangle A := by
    dsimp only [ChCat, chSusp, chSuspMap]
    congr; funext k
    cases k with
    | zero => rfl
    | succ k => cases k <;> rfl
  right_triangle B := by
    dsimp only [ChCat, chLoop, chLoopMap]
    congr; funext k
    cases k <;> rfl

private theorem isBoundary_add {C : ChainComplex} {k : Nat} {x y : (C.deg k).Carrier}
    (hx : IsBoundary C k x) (hy : IsBoundary C k y) : IsBoundary C k ((C.deg k).add x y) := by
  rcases hx with ⟨u, hu⟩; rcases hy with ⟨v, hv⟩
  exact ⟨(C.deg (k + 1)).add u v, by rw [(C.d k).map_add, hu, hv]⟩

private theorem isBoundary_neg {C : ChainComplex} {k : Nat} {x : (C.deg k).Carrier}
    (hx : IsBoundary C k x) : IsBoundary C k ((C.deg k).neg x) := by
  rcases hx with ⟨u, hu⟩
  exact ⟨(C.deg (k + 1)).neg u, by rw [abHom_neg, hu]⟩

private theorem isBoundary_zero (C : ChainComplex) (k : Nat) : IsBoundary C k (C.deg k).zero :=
  ⟨(C.deg (k + 1)).zero, (C.d k).map_zero⟩

private theorem isCycle_of_isBoundary {C : ChainComplex} {k : Nat} {x : (C.deg k).Carrier}
    (hx : IsBoundary C k x) : IsCycle C k x := by
  cases k with
  | zero => trivial
  | succ k => rcases hx with ⟨u, hu⟩; rw [← hu]; exact C.d_sq k u

private theorem isCycle_map {A B : ChainComplex} (f : ChainHom A B) {k : Nat}
    {x : (A.deg k).Carrier} (hx : IsCycle A k x) : IsCycle B k ((f.fn k).fn x) := by
  cases k with
  | zero => trivial
  | succ k => change (B.d k).fn ((f.fn (k + 1)).fn x) = (B.deg k).zero
              rw [f.comm k, hx, (f.fn k).map_zero]

private theorem isBoundary_map {A B : ChainComplex} (f : ChainHom A B) {k : Nat}
    {x : (A.deg k).Carrier} (hx : IsBoundary A k x) : IsBoundary B k ((f.fn k).fn x) := by
  rcases hx with ⟨u, hu⟩
  exact ⟨(f.fn (k + 1)).fn u, by rw [f.comm k, hu]⟩

private theorem isCycle_add {C : ChainComplex} {k : Nat} {x y : (C.deg k).Carrier}
    (hx : IsCycle C k x) (hy : IsCycle C k y) : IsCycle C k ((C.deg k).add x y) := by
  cases k with
  | zero => trivial
  | succ k =>
    change (C.d k).fn ((C.deg (k + 1)).add x y) = (C.deg k).zero
    rw [(C.d k).map_add, hx, hy, (C.deg k).zero_add]

private theorem isCycle_neg {C : ChainComplex} {k : Nat} {x : (C.deg k).Carrier}
    (hx : IsCycle C k x) : IsCycle C k ((C.deg k).neg x) := by
  cases k with
  | zero => trivial
  | succ k =>
    change (C.d k).fn ((C.deg (k + 1)).neg x) = (C.deg k).zero
    rw [abHom_neg, hx, ab_neg_zero]

private theorem ch_qiso_id (A : ChainComplex) : IsQuasiIso (ChCat.id A) := by
  constructor
  · intro k y hy
    refine ⟨y, hy, ?_⟩
    change IsBoundary A k ((A.deg k).add y ((A.deg k).neg y))
    rw [ab_add_right_neg]; exact isBoundary_zero A k
  · intro _ _ _ hx; exact hx

private theorem ch_qiso_comp {A B C : ChainComplex} {f : ChainHom A B} {g : ChainHom B C}
    (hf : IsQuasiIso f) (hg : IsQuasiIso g) : IsQuasiIso (ChCat.comp f g) := by
  constructor
  · intro k z hz
    rcases hg.1 k z hz with ⟨y, hy, hzy⟩
    rcases hf.1 k y hy with ⟨x, hx, hyx⟩
    refine ⟨x, hx, ?_⟩
    have h1 := isBoundary_map g hyx
    rw [(g.fn k).map_add, abHom_neg] at h1
    have hsum := isBoundary_add hzy h1
    have heq : (C.deg k).add ((C.deg k).add z ((C.deg k).neg ((g.fn k).fn y)))
        ((C.deg k).add ((g.fn k).fn y) ((C.deg k).neg ((g.fn k).fn ((f.fn k).fn x)))) =
        (C.deg k).add z ((C.deg k).neg ((g.fn k).fn ((f.fn k).fn x))) := by
      rw [(C.deg k).add_assoc, ← (C.deg k).add_assoc ((C.deg k).neg ((g.fn k).fn y)),
        (C.deg k).add_left_neg, (C.deg k).zero_add]
    rw [heq] at hsum
    exact hsum
  · intro k x hx hgf
    exact hf.2 k x hx (hg.2 k ((f.fn k).fn x) (isCycle_map f hx) hgf)

private theorem ch_qiso_two_of_three_left {A B C : ChainComplex} {f : ChainHom A B} {g : ChainHom B C}
    (hg : IsQuasiIso g) (hgf : IsQuasiIso (ChCat.comp f g)) : IsQuasiIso f := by
  constructor
  · intro k y hy
    rcases hgf.1 k ((g.fn k).fn y) (isCycle_map g hy) with ⟨x, hx, hbd⟩
    refine ⟨x, hx, ?_⟩
    have hcyc : IsCycle B k ((B.deg k).add y ((B.deg k).neg ((f.fn k).fn x))) :=
      isCycle_add hy (isCycle_neg (isCycle_map f hx))
    apply hg.2 k _ hcyc
    rw [(g.fn k).map_add, abHom_neg]
    exact hbd
  · intro k x hx hfx
    exact hgf.2 k x hx (isBoundary_map g hfx)

private theorem ch_qiso_two_of_three_right {A B C : ChainComplex} {f : ChainHom A B} {g : ChainHom B C}
    (hf : IsQuasiIso f) (hgf : IsQuasiIso (ChCat.comp f g)) : IsQuasiIso g := by
  constructor
  · intro k z hz
    rcases hgf.1 k z hz with ⟨x, hx, hbd⟩
    exact ⟨(f.fn k).fn x, isCycle_map f hx, hbd⟩
  · intro k y hy hgy
    rcases hf.1 k y hy with ⟨x, hx, hyx⟩
    have hgyx := isBoundary_map g hyx
    rw [(g.fn k).map_add, abHom_neg] at hgyx
    have hgx : IsBoundary C k ((g.fn k).fn ((f.fn k).fn x)) := by
      have h1 := isBoundary_add hgy (isBoundary_neg hgyx)
      rw [ab_neg_add, ab_neg_neg, ← (C.deg k).add_assoc, ab_add_right_neg, (C.deg k).zero_add] at h1
      exact h1
    have hxbd : IsBoundary A k x := hgf.2 k x hx hgx
    have hfxbd : IsBoundary B k ((f.fn k).fn x) := isBoundary_map f hxbd
    have hsum := isBoundary_add hyx hfxbd
    rw [ab_add_sub_cancel] at hsum
    exact hsum

private theorem ch_conn_mono (n : Nat) (A : ChainComplex) (h : ChNConnected (n + 1) A) :
    ChNConnected n A :=
  fun k hk x hx => h k (Nat.le_trans hk (Nat.le_succ n)) x hx

private theorem ch_susp_zero_conn (A : ChainComplex) : ChNConnected 0 (chSuspObj A) := by
  intro k hk x _
  have hk0 : k = 0 := by omega
  cases hk0
  exact ⟨(A.deg 0).zero, rfl⟩

private theorem ch_susp_conn (n : Nat) (A : ChainComplex) (h : ChNConnected n A) :
    ChNConnected (n + 1) (chSuspObj A) := by
  intro k hk x hx
  cases k with
  | zero => exact ⟨(A.deg 0).zero, rfl⟩
  | succ k =>
    cases k with
    | zero => exact h 0 (Nat.zero_le n) x trivial
    | succ k => exact h (k + 1) (Nat.le_of_succ_le_succ hk) x hx

private theorem ch_loop_conn (n : Nat) (A : ChainComplex) (h : ChNConnected (n + 1) A) :
    ChNConnected n (chLoopObj A) := by
  intro k hk x hx
  cases k with
  | zero =>
    rcases h 1 (Nat.succ_le_succ (Nat.zero_le n)) x.1 x.2 with ⟨y, hy⟩
    exact ⟨y, Subtype.ext hy⟩
  | succ k =>
    cases k with
    | zero => exact h 2 (Nat.succ_le_succ hk) x (congrArg Subtype.val hx)
    | succ k => exact h (k + 3) (Nat.succ_le_succ hk) x hx

private theorem ch_loop_weq {A B : ChainComplex} {f : ChainHom A B} (hf : IsQuasiIso f) :
    IsQuasiIso (chLoopMap f) := by
  constructor
  · intro k y hy
    cases k with
    | zero =>
      rcases hf.1 1 y.1 y.2 with ⟨x, hx, ⟨w, hw⟩⟩
      exact ⟨⟨x, hx⟩, trivial, ⟨w, Subtype.ext hw⟩⟩
    | succ k =>
      cases k with
      | zero =>
        rcases hf.1 2 y (congrArg Subtype.val hy) with ⟨x, hx, hbd⟩
        exact ⟨x, Subtype.ext hx, hbd⟩
      | succ k => exact hf.1 (k + 3) y hy
  · intro k x hx hfx
    cases k with
    | zero =>
      rcases hfx with ⟨w, hw⟩
      have hbd : IsBoundary B 1 ((f.fn 1).fn x.1) := ⟨w, congrArg Subtype.val hw⟩
      rcases hf.2 1 x.1 x.2 hbd with ⟨u, hu⟩
      exact ⟨u, Subtype.ext hu⟩
    | succ k =>
      cases k with
      | zero => exact hf.2 2 x (congrArg Subtype.val hx) hfx
      | succ k => exact hf.2 (k + 3) x hx hfx

private theorem ch_loop_reflects_weq {A B : ChainComplex} (f : ChainHom A B)
    (hA : ChNConnected 0 A) (hB : ChNConnected 0 B) (hf : IsQuasiIso (chLoopMap f)) :
    IsQuasiIso f := by
  constructor
  · intro k y hy
    cases k with
    | zero =>
      refine ⟨(A.deg 0).zero, trivial, ?_⟩
      rw [(f.fn 0).map_zero, ab_neg_zero, (B.deg 0).add_zero]
      exact hB 0 (Nat.le_refl 0) y trivial
    | succ k =>
      cases k with
      | zero =>
        rcases hf.1 0 ⟨y, hy⟩ trivial with ⟨x, _, ⟨w, hw⟩⟩
        exact ⟨x.1, x.2, ⟨w, congrArg Subtype.val hw⟩⟩
      | succ k =>
        cases k with
        | zero =>
          rcases hf.1 1 y (Subtype.ext hy) with ⟨x, hx, hbd⟩
          exact ⟨x, congrArg Subtype.val hx, hbd⟩
        | succ k => exact hf.1 (k + 2) y hy
  · intro k x hx hfx
    cases k with
    | zero => exact hA 0 (Nat.le_refl 0) x trivial
    | succ k =>
      cases k with
      | zero =>
        rcases hfx with ⟨w, hw⟩
        rcases hf.2 0 ⟨x, hx⟩ trivial ⟨w, Subtype.ext hw⟩ with ⟨u, hu⟩
        exact ⟨u, congrArg Subtype.val hu⟩
      | succ k =>
        cases k with
        | zero => exact hf.2 1 x (Subtype.ext hx) hfx
        | succ k => exact hf.2 (k + 2) x hx hfx

/-! ### Moore Alternating Totalization of Simplicial Chain Complexes -/

private def degCast {C : ChainComplex} {a b : Nat} (h : a = b) (x : (C.deg a).Carrier) :
    (C.deg b).Carrier :=
  h ▸ x

private theorem degCast_zero {C : ChainComplex} {a b : Nat} (h : a = b) :
    degCast h (C.deg a).zero = (C.deg b).zero := by
  cases h; rfl

private theorem degCast_add {C : ChainComplex} {a b : Nat} (h : a = b)
    (x y : (C.deg a).Carrier) :
    degCast h ((C.deg a).add x y) = (C.deg b).add (degCast h x) (degCast h y) := by
  cases h; rfl

private theorem degCast_sign {C : ChainComplex} {a b : Nat} (h : a = b) (n : Nat)
    (x : (C.deg a).Carrier) :
    degCast h (abSign (C.deg a) n x) = abSign (C.deg b) n (degCast h x) := by
  cases h; rfl

private theorem degCast_hom {A B : ChainComplex} (f : ChainHom A B) {a b : Nat} (h : a = b)
    (x : (A.deg a).Carrier) :
    (f.fn b).fn (degCast h x) = degCast h ((f.fn a).fn x) := by
  cases h; rfl

private theorem degCast_d {C : ChainComplex} {a b : Nat} (h : a = b)
    (x : (C.deg (a + 1)).Carrier) :
    (C.d b).fn (degCast (congrArg Nat.succ h) x) = degCast h ((C.d a).fn x) := by
  cases h; rfl

private def totAb (Y : SimplicialObj ChCat) (m : Nat) : AbGroup where
  Carrier := ∀ p : Fin (m + 1), ((Y.obj p.1).deg (m - p.1)).Carrier
  zero _ := ((Y.obj _).deg _).zero
  add x y p := ((Y.obj p.1).deg (m - p.1)).add (x p) (y p)
  neg x p := ((Y.obj p.1).deg (m - p.1)).neg (x p)
  add_assoc x y z := funext fun p => ((Y.obj p.1).deg (m - p.1)).add_assoc (x p) (y p) (z p)
  zero_add x := funext fun p => ((Y.obj p.1).deg (m - p.1)).zero_add (x p)
  add_zero x := funext fun p => ((Y.obj p.1).deg (m - p.1)).add_zero (x p)
  add_left_neg x := funext fun p => ((Y.obj p.1).deg (m - p.1)).add_left_neg (x p)
  add_comm x y := funext fun p => ((Y.obj p.1).deg (m - p.1)).add_comm (x p) (y p)

private def horizD (Y : SimplicialObj ChCat) (p q : Nat)
    (z : ((Y.obj (p + 1)).deg q).Carrier) : ((Y.obj p).deg q).Carrier :=
  abSum ((Y.obj p).deg q) (fun i : Fin (p + 2) => abSign ((Y.obj p).deg q) i.1 (((Y.face p i).fn q).fn z))

private theorem horizD_zero (Y : SimplicialObj ChCat) (p q : Nat) :
    horizD Y p q ((Y.obj (p + 1)).deg q).zero = ((Y.obj p).deg q).zero := by
  unfold horizD
  have h : (fun i : Fin (p + 2) => abSign ((Y.obj p).deg q) i.1 (((Y.face p i).fn q).fn ((Y.obj (p + 1)).deg q).zero)) =
      fun _ => ((Y.obj p).deg q).zero := by
    funext i; rw [((Y.face p i).fn q).map_zero, abSign_zero_elem]
  rw [h, abSum_zero]

private theorem horizD_add (Y : SimplicialObj ChCat) (p q : Nat)
    (a b : ((Y.obj (p + 1)).deg q).Carrier) :
    horizD Y p q (((Y.obj (p + 1)).deg q).add a b) =
    ((Y.obj p).deg q).add (horizD Y p q a) (horizD Y p q b) := by
  unfold horizD
  rw [← abSum_add]
  apply abSum_congr; intro i
  rw [((Y.face p i).fn q).map_add, abSign_add]

private theorem horizD_sq (Y : SimplicialObj ChCat) (p q : Nat)
    (z : ((Y.obj (p + 2)).deg q).Carrier) :
    horizD Y p q (horizD Y (p + 1) q z) = ((Y.obj p).deg q).zero := by
  unfold horizD
  have h1 : abSum ((Y.obj p).deg q) (fun i : Fin (p + 2) =>
      abSign ((Y.obj p).deg q) i.1 (((Y.face p i).fn q).fn
        (abSum ((Y.obj (p + 1)).deg q) (fun j : Fin (p + 3) =>
          abSign ((Y.obj (p + 1)).deg q) j.1 (((Y.face (p + 1) j).fn q).fn z))))) =
    abSum ((Y.obj p).deg q) (fun i : Fin (p + 2) =>
      abSign ((Y.obj p).deg q) i.1 (abSum ((Y.obj p).deg q) (fun j : Fin (p + 3) =>
        abSign ((Y.obj p).deg q) j.1 (((Y.face p i).fn q).fn (((Y.face (p + 1) j).fn q).fn z))))) := by
    apply abSum_congr; intro i
    rw [abSum_hom ((Y.face p i).fn q)]
    apply congrArg (abSign _ i.1)
    apply abSum_congr; intro j
    rw [abSign_hom ((Y.face p i).fn q)]
  rw [h1]
  apply abSum_pair_cancel ((Y.obj p).deg q) (p + 1)
    (fun i j => ((Y.face p i).fn q).fn (((Y.face (p + 1) j).fn q).fn z))
  intro i j hij
  have hff := Y.face_face p i j hij
  have happ := congrFun (congrArg (fun (h : ChainHom _ _) => (h.fn q).fn) hff) z
  exact happ

private theorem horizD_comm_d (Y : SimplicialObj ChCat) (p q : Nat)
    (z : ((Y.obj (p + 1)).deg (q + 1)).Carrier) :
    ((Y.obj p).d q).fn (horizD Y p (q + 1) z) = horizD Y p q (((Y.obj (p + 1)).d q).fn z) := by
  unfold horizD
  rw [abSum_hom ((Y.obj p).d q)]
  apply abSum_congr; intro i
  rw [abSign_hom ((Y.obj p).d q), (Y.face p i).comm q z]

private theorem degCast_rfl {C : ChainComplex} {a : Nat} (x : (C.deg a).Carrier) :
    degCast (rfl : a = a) x = x := rfl

private theorem degCast_trans {C : ChainComplex} {a b c : Nat} (h1 : a = b) (h2 : b = c)
    (x : (C.deg a).Carrier) :
    degCast h2 (degCast h1 x) = degCast (h1.trans h2) x := by
  cases h1; cases h2; rfl

private theorem degCast_inj {C : ChainComplex} {a b : Nat} (h : a = b) {x y : (C.deg a).Carrier}
    (hxy : degCast h x = degCast h y) : x = y := by
  cases h; exact hxy

private theorem degCast_horizD (Y : SimplicialObj ChCat) (p : Nat) {a b : Nat} (h : a = b)
    (x : ((Y.obj (p + 1)).deg a).Carrier) :
    degCast h (horizD Y p a x) = horizD Y p b (degCast h x) := by
  cases h; rfl

private def vertD (Y : SimplicialObj ChCat) (m : Nat) (p : Fin (m + 1))
    (z : ((Y.obj p.1).deg (m + 1 - p.1)).Carrier) : ((Y.obj p.1).deg (m - p.1)).Carrier :=
  abSign ((Y.obj p.1).deg (m - p.1)) p.1
    (((Y.obj p.1).d (m - p.1)).fn (degCast (by omega : m + 1 - p.1 = (m - p.1) + 1) z))

private theorem vertD_zero (Y : SimplicialObj ChCat) (m : Nat) (p : Fin (m + 1)) :
    vertD Y m p ((Y.obj p.1).deg (m + 1 - p.1)).zero = ((Y.obj p.1).deg (m - p.1)).zero := by
  unfold vertD
  erw [degCast_zero, ((Y.obj p.1).d (m - p.1)).map_zero, abSign_zero_elem]

private theorem vertD_add (Y : SimplicialObj ChCat) (m : Nat) (p : Fin (m + 1))
    (a b : ((Y.obj p.1).deg (m + 1 - p.1)).Carrier) :
    vertD Y m p (((Y.obj p.1).deg (m + 1 - p.1)).add a b) =
    ((Y.obj p.1).deg (m - p.1)).add (vertD Y m p a) (vertD Y m p b) := by
  unfold vertD
  erw [degCast_add, ((Y.obj p.1).d (m - p.1)).map_add, abSign_add]

private def totD (Y : SimplicialObj ChCat) (m : Nat) (x : (totAb Y (m + 1)).Carrier) :
    (totAb Y m).Carrier :=
  fun p =>
    ((Y.obj p.1).deg (m - p.1)).add
      (horizD Y p.1 (m - p.1) (degCast (Nat.succ_sub_succ m p.1) (x p.succ)))
      (vertD Y m p (x p.castSucc))

private def chTot (Y : SimplicialObj ChCat) : ChainComplex where
  deg := totAb Y
  d m :=
    { fn := totD Y m
      map_zero := funext fun p => by
        dsimp only [totD, totAb]
        erw [degCast_zero, horizD_zero, vertD_zero, ((Y.obj p.1).deg (m - p.1)).zero_add]
      map_add := fun a b => funext fun p => by
        dsimp only [totD, totAb]
        erw [degCast_add, horizD_add, vertD_add]
        let G := (Y.obj p.1).deg (m - p.1)
        change G.add (G.add _ _) (G.add _ _) = G.add (G.add _ _) (G.add _ _)
        rw [G.add_assoc, ← G.add_assoc (horizD Y p.1 (m - p.1) (degCast (Nat.succ_sub_succ m p.1) (b p.succ))),
          G.add_comm (horizD Y p.1 (m - p.1) (degCast (Nat.succ_sub_succ m p.1) (b p.succ))),
          G.add_assoc (vertD Y m p (a p.castSucc)), ← G.add_assoc] }
  d_sq m x := funext fun p => by
    dsimp only [totD, totAb]
    erw [degCast_add, horizD_add, vertD_add, degCast_horizD, horizD_sq, ((Y.obj p.1).deg (m - p.1)).zero_add]
    have hvv : vertD Y m p (vertD Y (m + 1) p.castSucc (x p.castSucc.castSucc)) =
        ((Y.obj p.1).deg (m - p.1)).zero := by
      unfold vertD
      simp only [Fin.val_castSucc]
      erw [degCast_sign, abSign_hom ((Y.obj p.1).d (m - p.1))]
      have hcast : degCast (by omega : m + 1 - p.1 = (m - p.1) + 1)
          (((Y.obj p.1).d (m + 1 - p.1)).fn
            (degCast (by omega : m + 2 - p.1 = (m + 1 - p.1) + 1) (x p.castSucc.castSucc))) =
          ((Y.obj p.1).d ((m - p.1) + 1)).fn
            (degCast (by omega : m + 2 - p.1 = (m - p.1) + 2) (x p.castSucc.castSucc)) := by
        erw [← degCast_d (by omega : m + 1 - p.1 = (m - p.1) + 1), degCast_trans]
      rw [hcast, (Y.obj p.1).d_sq (m - p.1), abSign_zero_elem, abSign_zero_elem]
    rw [hvv, ((Y.obj p.1).deg (m - p.1)).add_zero]
    have hhv : horizD Y p.1 (m - p.1)
          (degCast (Nat.succ_sub_succ m p.1) (vertD Y (m + 1) p.succ (x p.succ.castSucc))) =
        abSign ((Y.obj p.1).deg (m - p.1)) (p.1 + 1)
          (horizD Y p.1 (m - p.1) (((Y.obj (p.1 + 1)).d (m - p.1)).fn
            (degCast (by omega : m + 2 - (p.1 + 1) = (m - p.1) + 1) (x p.succ.castSucc)))) := by
      unfold vertD
      simp only [Fin.val_succ]
      erw [degCast_sign, ← degCast_d (Nat.succ_sub_succ m p.1), degCast_trans]
      unfold horizD
      rw [abSum_sign]
      apply abSum_congr; intro i
      rw [abSign_hom ((Y.face p.1 i).fn (m - p.1))]
      unfold abSign
      split
      · split <;> rfl
      · split <;> rfl
    have hvh : vertD Y m p
          (horizD Y p.1 (m + 1 - p.1) (degCast (Nat.succ_sub_succ (m + 1) p.1) (x p.castSucc.succ))) =
        abSign ((Y.obj p.1).deg (m - p.1)) p.1
          (horizD Y p.1 (m - p.1) (((Y.obj (p.1 + 1)).d (m - p.1)).fn
            (degCast (by omega : m + 2 - (p.1 + 1) = (m - p.1) + 1) (x p.castSucc.succ)))) := by
      unfold vertD
      erw [degCast_horizD, degCast_trans, horizD_comm_d]
    have hidx : p.succ.castSucc = p.castSucc.succ :=
      Fin.ext (by rw [Fin.val_castSucc, Fin.val_succ, Fin.val_succ, Fin.val_castSucc])
    erw [hhv, hvh]
    have hsame : degCast (by omega : m + 2 - (p.1 + 1) = (m - p.1) + 1) (x p.succ.castSucc) =
        degCast (by omega : m + 2 - (p.1 + 1) = (m - p.1) + 1) (x p.castSucc.succ) := by
      cases hidx; rfl
    rw [hsame, ((Y.obj p.1).deg (m - p.1)).add_comm]
    exact abSign_add_succ ((Y.obj p.1).deg (m - p.1)) p.1 _

private def chTotAug (A : AugSimplicialObj ChCat) : ChainHom (chTot A.toSimplicialObj) A.augObj where
  fn m :=
    { fn := fun x => (A.aug.fn m).fn (x ⟨0, Nat.zero_lt_succ m⟩)
      map_zero := (A.aug.fn m).map_zero
      map_add := fun a b => (A.aug.fn m).map_add _ _ }
  comm m x := by
    dsimp only [chTot, totD]
    erw [(A.aug.fn m).map_add]
    have hhoriz : (A.aug.fn m).fn
        (horizD A.toSimplicialObj 0 m (degCast (Nat.succ_sub_succ m 0) (x ⟨1, by omega⟩))) =
        (A.augObj.deg m).zero := by
      unfold horizD
      rw [abSum_succ_head, abSum_succ_head]
      change (A.aug.fn m).fn (((A.obj 0).deg m).add _ (((A.obj 0).deg m).add _ ((A.obj 0).deg m).zero)) = _
      rw [((A.obj 0).deg m).add_zero, (A.aug.fn m).map_add, abSign_zero, Fin.val_succ, abSign_succ, abSign_zero, abHom_neg]
      have haugf := congrFun (congrArg (fun (h : ChainHom _ _) => (h.fn m).fn) A.aug_face)
        (degCast (Nat.succ_sub_succ m 0) (x ⟨1, by omega⟩))
      change (A.aug.fn m).fn (((A.face 0 ⟨0, Nat.zero_lt_two⟩).fn m).fn _) =
        (A.aug.fn m).fn (((A.face 0 ⟨1, Nat.lt_succ_self 1⟩).fn m).fn _) at haugf
      erw [haugf, ab_add_right_neg]
    erw [hhoriz, (A.augObj.deg m).zero_add]
    unfold vertD
    rw [abSign_zero]
    exact (A.aug.comm m (x ⟨0, Nat.zero_lt_succ (m + 1)⟩))

/-! ### Extra Degeneracy ⇒ Quasi-Isomorphism on `chTot` -/

private def chTotExtraSection {A : AugSimplicialObj ChCat} (E : ExtraDegen A) :
    ChainHom A.augObj (chTot A.toSimplicialObj) where
  fn m :=
    { fn := fun y p =>
        match p with
        | ⟨0, _⟩ => (E.s_neg1.fn m).fn y
        | ⟨_ + 1, _⟩ => ((A.obj _).deg _).zero
      map_zero := funext fun p => by
        cases p with
        | mk p hp => cases p with
          | zero => exact (E.s_neg1.fn m).map_zero
          | succ _ => rfl
      map_add := fun a b => funext fun p => by
        cases p with
        | mk p hp => cases p with
          | zero => exact (E.s_neg1.fn m).map_add a b
          | succ _ => exact (((A.obj _).deg _).zero_add _).symm }
  comm m x := funext fun p => by
    cases p with
    | mk p hp =>
      cases p with
      | zero =>
        dsimp only [chTot, totD]
        erw [degCast_zero, horizD_zero, ((A.obj 0).deg m).zero_add]
        unfold vertD; rw [abSign_zero]
        exact E.s_neg1.comm m x
      | succ p' =>
        dsimp only [chTot, totD]
        erw [degCast_zero, horizD_zero, vertD_zero, ((A.obj (p' + 1)).deg (m - (p' + 1))).zero_add]

private def chTotHomotopy {A : AugSimplicialObj ChCat} (E : ExtraDegen A)
    (m : Nat) (x : (totAb A.toSimplicialObj m).Carrier) :
    (totAb A.toSimplicialObj (m + 1)).Carrier :=
  fun p =>
    match p with
    | ⟨0, _⟩ => ((A.obj 0).deg (m + 1)).zero
    | ⟨p' + 1, _⟩ =>
      degCast (Nat.succ_sub_succ m p').symm
        (((E.s_extra p').fn (m - p')).fn (x ⟨p', by omega⟩))

private def chTotHomotopyD {A : AugSimplicialObj ChCat} (E : ExtraDegen A) :
    (m : Nat) → (totAb A.toSimplicialObj m).Carrier → (totAb A.toSimplicialObj m).Carrier
  | 0, _ => (totAb A.toSimplicialObj 0).zero
  | k + 1, x => chTotHomotopy E k (totD A.toSimplicialObj k x)

private theorem chTot_extra_homotopy {A : AugSimplicialObj ChCat} (E : ExtraDegen A)
    (m : Nat) (x : (totAb A.toSimplicialObj m).Carrier) :
    (totAb A.toSimplicialObj m).add
      (totD A.toSimplicialObj m (chTotHomotopy E m x))
      (chTotHomotopyD E m x) =
    (totAb A.toSimplicialObj m).add x
      ((totAb A.toSimplicialObj m).neg
        (((chTotExtraSection E).fn m).fn (((chTotAug A).fn m).fn x))) := by
  funext p
  cases p with
  | mk p hp =>
    cases p with
    | zero =>
      have h2 : chTotHomotopyD E m x ⟨0, hp⟩ = ((A.obj 0).deg m).zero := by
        cases m <;> rfl
      change ((A.obj 0).deg m).add (totD A.toSimplicialObj m (chTotHomotopy E m x) ⟨0, hp⟩) _ = _
      rw [h2, ((A.obj 0).deg m).add_zero]
      dsimp only [totD, chTotHomotopy]
      erw [degCast_trans, degCast_rfl, vertD_zero, ((A.obj 0).deg m).add_zero]
      unfold horizD
      rw [abSum_succ_head, abSum_succ_head]
      change ((A.obj 0).deg m).add _ (((A.obj 0).deg m).add _ ((A.obj 0).deg m).zero) = _
      rw [((A.obj 0).deg m).add_zero, abSign_zero, Fin.val_succ, abSign_succ, abSign_zero]
      have hf0 := congrFun (congrArg (fun (h : ChainHom _ _) => (h.fn m).fn) (E.face0_s_extra 0)) (x ⟨0, Nat.zero_lt_succ m⟩)
      have hf1 := congrFun (congrArg (fun (h : ChainHom _ _) => (h.fn m).fn) E.face1_s_extra0) (x ⟨0, Nat.zero_lt_succ m⟩)
      change ((A.obj 0).deg m).add
          (((A.face 0 ⟨0, Nat.zero_lt_two⟩).fn m).fn (((E.s_extra 0).fn m).fn (x ⟨0, Nat.zero_lt_succ m⟩)))
          (((A.obj 0).deg m).neg (((A.face 0 ⟨1, Nat.lt_succ_self 1⟩).fn m).fn (((E.s_extra 0).fn m).fn (x ⟨0, Nat.zero_lt_succ m⟩)))) = _
      erw [hf0, hf1]; rfl
    | succ p' =>
      cases m with
      | zero => omega
      | succ k =>
        apply degCast_inj (Nat.succ_sub_succ k p')
        dsimp only [totAb, chTotExtraSection, chTotHomotopyD]
        erw [ab_neg_zero ((A.obj (p' + 1)).deg (k + 1 - (p' + 1))), ((A.obj (p' + 1)).deg (k + 1 - (p' + 1))).add_zero]
        erw [degCast_add]
        dsimp only [totD, chTotHomotopy]
        erw [degCast_add]
        have hH : degCast (Nat.succ_sub_succ k p')
            (horizD A.toSimplicialObj (p' + 1) (k + 1 - (p' + 1))
              (degCast (Nat.succ_sub_succ (k + 1) (p' + 1))
                (degCast (Nat.succ_sub_succ (k + 1) (p' + 1)).symm
                  (((E.s_extra (p' + 1)).fn (k + 1 - (p' + 1))).fn (x ⟨p' + 1, hp⟩))))) =
            ((A.obj (p' + 1)).deg (k - p')).add (degCast (Nat.succ_sub_succ k p') (x ⟨p' + 1, hp⟩))
              (((A.obj (p' + 1)).deg (k - p')).neg
                (((E.s_extra p').fn (k - p')).fn
                  (horizD A.toSimplicialObj p' (k - p') (degCast (Nat.succ_sub_succ k p') (x ⟨p' + 1, hp⟩))))) := by
          have hcancel : degCast (Nat.succ_sub_succ (k + 1) (p' + 1))
              (degCast (Nat.succ_sub_succ (k + 1) (p' + 1)).symm
                (((E.s_extra (p' + 1)).fn (k + 1 - (p' + 1))).fn (x ⟨p' + 1, hp⟩))) =
              ((E.s_extra (p' + 1)).fn (k + 1 - (p' + 1))).fn (x ⟨p' + 1, hp⟩) := by
            erw [degCast_trans, degCast_rfl]
          rw [hcancel]; erw [degCast_horizD, ← degCast_hom (E.s_extra (p' + 1))]
          unfold horizD
          rw [abSum_succ_head, abSign_zero]
          have hf0 := congrFun (congrArg (fun (h : ChainHom _ _) => (h.fn (k - p')).fn)
            (E.face0_s_extra (p' + 1))) (degCast (Nat.succ_sub_succ k p') (x ⟨p' + 1, hp⟩))
          change ((A.obj (p' + 1)).deg (k - p')).add
              (((A.face (p' + 1) ⟨0, Nat.zero_lt_succ _⟩).fn (k - p')).fn
                (((E.s_extra (p' + 1)).fn (k - p')).fn (degCast (Nat.succ_sub_succ k p') (x ⟨p' + 1, hp⟩)))) _ = _
          erw [hf0]
          apply congrArg (((A.obj (p' + 1)).deg (k - p')).add (degCast (Nat.succ_sub_succ k p') (x ⟨p' + 1, hp⟩)))
          rw [abSum_hom ((E.s_extra p').fn (k - p')), ← abSum_neg]
          apply abSum_congr; intro i
          rw [abSign_hom ((E.s_extra p').fn (k - p')), Fin.val_succ, abSign_succ]
          have hfs := congrFun (congrArg (fun (h : ChainHom _ _) => (h.fn (k - p')).fn)
            (E.face_succ_s_extra p' i)) (degCast (Nat.succ_sub_succ k p') (x ⟨p' + 1, hp⟩))
          exact congrArg (fun v => ((A.obj (p' + 1)).deg (k - p')).neg (abSign _ i.1 v)) hfs
        have hV : degCast (Nat.succ_sub_succ k p')
            (vertD A.toSimplicialObj (k + 1) ⟨p' + 1, hp⟩
              (degCast (Nat.succ_sub_succ (k + 1) p').symm
                (((E.s_extra p').fn (k + 1 - p')).fn (x ⟨p', by omega⟩)))) =
            ((A.obj (p' + 1)).deg (k - p')).neg
              (((E.s_extra p').fn (k - p')).fn
                (vertD A.toSimplicialObj k ⟨p', by omega⟩ (x ⟨p', by omega⟩))) := by
          unfold vertD
          erw [degCast_sign, ← degCast_d (Nat.succ_sub_succ k p'), degCast_trans, degCast_trans,
            ← degCast_hom (E.s_extra p'), (E.s_extra p').comm (k - p'),
            abSign_hom ((E.s_extra p').fn (k - p')), abSign_succ]
        have hT : degCast (Nat.succ_sub_succ k p')
            (degCast (Nat.succ_sub_succ k p').symm
              (((E.s_extra p').fn (k - p')).fn
                (((A.obj p').deg (k - p')).add
                  (horizD A.toSimplicialObj p' (k - p') (degCast (Nat.succ_sub_succ k p') (x ⟨p' + 1, hp⟩)))
                  (vertD A.toSimplicialObj k ⟨p', by omega⟩ (x ⟨p', by omega⟩))))) =
            ((A.obj (p' + 1)).deg (k - p')).add
              (((E.s_extra p').fn (k - p')).fn
                (horizD A.toSimplicialObj p' (k - p') (degCast (Nat.succ_sub_succ k p') (x ⟨p' + 1, hp⟩))))
              (((E.s_extra p').fn (k - p')).fn
                (vertD A.toSimplicialObj k ⟨p', by omega⟩ (x ⟨p', by omega⟩))) := by
          erw [degCast_trans, degCast_rfl, ((E.s_extra p').fn (k - p')).map_add]
        erw [hH, hV, hT]
        let G := (A.obj (p' + 1)).deg (k - p')
        let a := degCast (Nat.succ_sub_succ k p') (x ⟨p' + 1, hp⟩)
        let b := ((E.s_extra p').fn (k - p')).fn
          (horizD A.toSimplicialObj p' (k - p') (degCast (Nat.succ_sub_succ k p') (x ⟨p' + 1, hp⟩)))
        let c := ((E.s_extra p').fn (k - p')).fn
          (vertD A.toSimplicialObj k ⟨p', by omega⟩ (x ⟨p', by omega⟩))
        change G.add (G.add (G.add a (G.neg b)) (G.neg c)) (G.add b c) = a
        rw [G.add_assoc (G.add a (G.neg b)), G.add_comm (G.neg c) (G.add b c),
          G.add_assoc b c (G.neg c), ab_add_right_neg, G.add_zero, ab_add_sub_cancel]

private theorem chTot_extra_degen (A : AugSimplicialObj ChCat) (E : ExtraDegen A) :
    IsQuasiIso (chTotAug A) := by
  let s := chTotExtraSection E
  have haug_s : ∀ k y, ((chTotAug A).fn k).fn ((s.fn k).fn y) = y := by
    intro k y
    exact congrFun (congrArg (fun (h : ChainHom _ _) => (h.fn k).fn) E.aug_s_neg1) y
  constructor
  · intro k y hy
    refine ⟨(s.fn k).fn y, isCycle_map s hy, ?_⟩
    rw [haug_s k y, ab_add_right_neg]
    exact isBoundary_zero A.augObj k
  · intro k x hx ⟨w, hw⟩
    have hhom := chTot_extra_homotopy E k x
    have hzero_term : chTotHomotopyD E k x = (totAb A.toSimplicialObj k).zero := by
      cases k with
      | zero => rfl
      | succ j =>
        dsimp only [chTotHomotopyD]
        have hdx : totD A.toSimplicialObj j x = (totAb A.toSimplicialObj j).zero := hx
        rw [hdx]
        funext p; cases p with
        | mk p hp => cases p with
          | zero => rfl
          | succ p' =>
            dsimp only [chTotHomotopy, totAb]
            erw [((E.s_extra p').fn (j - p')).map_zero, degCast_zero]
    rw [hzero_term, (totAb A.toSimplicialObj k).add_zero] at hhom
    have hbd1 : IsBoundary (chTot A.toSimplicialObj) k
        ((totAb A.toSimplicialObj k).add x
          ((totAb A.toSimplicialObj k).neg ((s.fn k).fn (((chTotAug A).fn k).fn x)))) :=
      ⟨chTotHomotopy E k x, hhom⟩
    have hbd2 : IsBoundary (chTot A.toSimplicialObj) k ((s.fn k).fn (((chTotAug A).fn k).fn x)) :=
      ⟨(s.fn (k + 1)).fn w, by rw [s.comm k, hw]⟩
    have hsum := isBoundary_add hbd1 hbd2
    erw [ab_add_sub_cancel] at hsum
    exact hsum

/-! ### Connectedness & 1-Step `Ω`-Realization on `chTot` -/

private def embedTot (Y : SimplicialObj ChCat) (m : Nat) (p : Fin (m + 1))
    (v : ((Y.obj p.1).deg (m - p.1)).Carrier) : (totAb Y m).Carrier :=
  fun q =>
    if h : p = q then
      h ▸ v
    else
      ((Y.obj q.1).deg (m - q.1)).zero

private theorem embedTot_self (Y : SimplicialObj ChCat) (m : Nat) (p : Fin (m + 1))
    (v : ((Y.obj p.1).deg (m - p.1)).Carrier) :
    embedTot Y m p v p = v := by
  unfold embedTot; rw [dif_pos rfl]

private theorem embedTot_ne (Y : SimplicialObj ChCat) (m : Nat) (p q : Fin (m + 1))
    (hne : p ≠ q) (v : ((Y.obj p.1).deg (m - p.1)).Carrier) :
    embedTot Y m p v q = ((Y.obj q.1).deg (m - q.1)).zero := by
  unfold embedTot; rw [dif_neg hne]

private theorem totD_embedTot_at (Y : SimplicialObj ChCat) (m : Nat) (p : Fin (m + 1))
    (v : ((Y.obj p.1).deg (m + 1 - p.1)).Carrier) :
    totD Y m (embedTot Y (m + 1) p.castSucc v) p = vertD Y m p v := by
  unfold totD
  have hne : p.castSucc ≠ p.succ := by intro h; have h1 := congrArg Fin.val h; simp at h1
  erw [embedTot_ne Y (m + 1) p.castSucc p.succ hne, degCast_zero, horizD_zero,
    ((Y.obj p.1).deg (m - p.1)).zero_add, embedTot_self]

private theorem totD_embedTot_gt (Y : SimplicialObj ChCat) (m : Nat) (p q : Fin (m + 1))
    (hgt : p.1 < q.1) (v : ((Y.obj p.1).deg (m + 1 - p.1)).Carrier) :
    totD Y m (embedTot Y (m + 1) p.castSucc v) q = ((Y.obj q.1).deg (m - q.1)).zero := by
  unfold totD
  have hne1 : p.castSucc ≠ q.succ := by intro h; have h1 := congrArg Fin.val h; simp at h1; omega
  have hne2 : p.castSucc ≠ q.castSucc := by intro h; have h1 := congrArg Fin.val h; simp at h1; omega
  erw [embedTot_ne Y (m + 1) p.castSucc q.succ hne1,
    embedTot_ne Y (m + 1) p.castSucc q.castSucc hne2,
    degCast_zero, horizD_zero, vertD_zero, ((Y.obj q.1).deg (m - q.1)).zero_add]

private theorem chTot_conn (n : Nat) (Y : SimplicialObj ChCat)
    (hY : ∀ p : Nat, ChNConnected n (Y.obj p)) :
    ChNConnected n (chTot Y) := by
  intro m hm x hx
  suffices hkill : ∀ (r : Nat),
      ∃ x' : (totAb Y m).Carrier,
        IsCycle (chTot Y) m x' ∧
        IsBoundary (chTot Y) m ((totAb Y m).add x ((totAb Y m).neg x')) ∧
        (∀ q : Fin (m + 1), r ≤ q.1 → x' q = ((Y.obj q.1).deg (m - q.1)).zero) by
    rcases hkill 0 with ⟨x', _, hbd, hzero⟩
    have hx'0 : x' = (totAb Y m).zero := funext fun q => hzero q (Nat.zero_le _)
    erw [hx'0, ab_neg_zero (totAb Y m), (totAb Y m).add_zero] at hbd
    exact hbd
  suffices hdown : ∀ (d : Nat),
      ∃ x' : (totAb Y m).Carrier,
        IsCycle (chTot Y) m x' ∧
        IsBoundary (chTot Y) m ((totAb Y m).add x ((totAb Y m).neg x')) ∧
        (∀ q : Fin (m + 1), m + 1 - d ≤ q.1 → x' q = ((Y.obj q.1).deg (m - q.1)).zero) by
    intro r
    rcases hdown (m + 1 - r) with ⟨x', hc, hb, hz⟩
    exact ⟨x', hc, hb, fun q hq => hz q (by omega)⟩
  intro d
  induction d with
  | zero =>
    refine ⟨x, hx, ?_, fun q hq => by omega⟩
    erw [ab_add_right_neg (totAb Y m)]; exact isBoundary_zero (chTot Y) m
  | succ d ih =>
    rcases ih with ⟨x', hx'c, hx'b, hx'z⟩
    by_cases hle : m + 1 ≤ d
    · exact ⟨x', hx'c, hx'b, fun q hq => hx'z q (by omega)⟩
    · let p0 : Fin (m + 1) := ⟨m - d, by omega⟩
      have isCycle_zero_of_eq : ∀ {C : ChainComplex} {k : Nat} (_ : k = 0) (v : (C.deg k).Carrier),
          IsCycle C k v := fun hk _ => by cases hk; trivial
      have hcyc_p0 : IsCycle (Y.obj p0.1) (m - p0.1) (x' p0) := by
        cases m with
        | zero => exact isCycle_zero_of_eq (Nat.zero_sub _) (x' p0)
        | succ m' =>
          by_cases htop : p0.1 = m' + 1
          · exact isCycle_zero_of_eq (by omega) (x' p0)
          · have hlt : p0.1 < m' + 1 := by omega
            have hdx0 : totD Y m' x' ⟨p0.1, hlt⟩ = ((Y.obj p0.1).deg (m' - p0.1)).zero :=
              congrFun hx'c ⟨p0.1, hlt⟩
            unfold totD at hdx0
            have hsucc0 : x' (⟨p0.1, hlt⟩ : Fin (m' + 1)).succ =
                ((Y.obj (p0.1 + 1)).deg (m' + 1 - (p0.1 + 1))).zero :=
              hx'z (⟨p0.1, hlt⟩ : Fin (m' + 1)).succ (by rw [Fin.val_succ]; dsimp only [p0]; omega)
            erw [hsucc0, degCast_zero, horizD_zero, ((Y.obj p0.1).deg (m' - p0.1)).zero_add] at hdx0
            unfold vertD at hdx0
            have hsign0 : ((Y.obj p0.1).d (m' - p0.1)).fn
                (degCast (by omega : m' + 1 - p0.1 = (m' - p0.1) + 1) (x' p0)) =
                ((Y.obj p0.1).deg (m' - p0.1)).zero := by
              have h1 := congrArg (abSign ((Y.obj p0.1).deg (m' - p0.1)) p0.1) hdx0
              rw [abSign_zero_elem] at h1
              unfold abSign at h1; split at h1
              · exact h1
              · rw [ab_neg_neg] at h1; exact h1
            have hdeg_eq : m' + 1 - p0.1 = (m' - p0.1) + 1 := by omega
            have hgoal : ∀ (r k : Nat) (hk : r = k + 1) (u : ((Y.obj p0.1).deg r).Carrier),
                ((Y.obj p0.1).d k).fn (degCast hk u) = ((Y.obj p0.1).deg k).zero →
                IsCycle (Y.obj p0.1) r u := by
              intro r k hk u hdk; cases hk; exact hdk
            exact hgoal (m' + 1 - p0.1) (m' - p0.1) hdeg_eq (x' p0) hsign0
      rcases hY p0.1 (m - p0.1) (by omega) (x' p0) hcyc_p0 with ⟨w, hw⟩
      let w' : ((Y.obj p0.1).deg (m + 1 - p0.1)).Carrier :=
        degCast (by omega : (m - p0.1) + 1 = m + 1 - p0.1) (abSign ((Y.obj p0.1).deg ((m - p0.1) + 1)) p0.1 w)
      let e := embedTot Y (m + 1) p0.castSucc w'
      let x'' := (totAb Y m).add x' ((totAb Y m).neg (totD Y m e))
      refine ⟨x'', ?_, ?_, ?_⟩
      · exact isCycle_add hx'c (isCycle_neg (isCycle_of_isBoundary ⟨e, rfl⟩))
      · have hstep : IsBoundary (chTot Y) m ((totAb Y m).add x' ((totAb Y m).neg x'')) := by
          refine ⟨e, ?_⟩
          show totD Y m e = (totAb Y m).add x' ((totAb Y m).neg ((totAb Y m).add x' ((totAb Y m).neg (totD Y m e))))
          rw [ab_neg_add, ab_neg_neg, ← (totAb Y m).add_assoc, ab_add_right_neg, (totAb Y m).zero_add]
        have hsum := isBoundary_add hx'b hstep
        erw [(totAb Y m).add_assoc, ← (totAb Y m).add_assoc ((totAb Y m).neg x'),
          (totAb Y m).add_left_neg, (totAb Y m).zero_add] at hsum
        exact hsum
      · intro q hq
        by_cases hqp : q.1 = p0.1
        · have hq_eq : q = p0 := Fin.ext hqp
          rw [hq_eq]
          change ((Y.obj p0.1).deg (m - p0.1)).add (x' p0)
            (((Y.obj p0.1).deg (m - p0.1)).neg (totD Y m e p0)) = _
          rw [totD_embedTot_at]
          unfold vertD
          have hround : degCast (by omega : m + 1 - p0.1 = (m - p0.1) + 1) w' =
              abSign ((Y.obj p0.1).deg ((m - p0.1) + 1)) p0.1 w := by
            dsimp only [w']; erw [degCast_trans, degCast_rfl]
          rw [hround, abSign_hom ((Y.obj p0.1).d (m - p0.1)), hw]
          have hsign2 : abSign ((Y.obj p0.1).deg (m - p0.1)) p0.1
              (abSign ((Y.obj p0.1).deg (m - p0.1)) p0.1 (x' p0)) = x' p0 := by
            unfold abSign; split
            · rfl
            · exact ab_neg_neg _ _
          rw [hsign2, ab_add_right_neg]
        · have hgt : p0.1 < q.1 := by dsimp only [p0] at *; omega
          change ((Y.obj q.1).deg (m - q.1)).add (x' q)
            (((Y.obj q.1).deg (m - q.1)).neg (totD Y m e q)) = _
          rw [totD_embedTot_gt Y m p0 q hgt w', ab_neg_zero, ((Y.obj q.1).deg (m - q.1)).add_zero]
          exact hx'z q (by dsimp only [p0] at *; omega)

/-! ### May's 1-Step `Ω`-Realization Theorem for Levelwise `0`-Connected Simplicial Chain Complexes -/

private def chLoopToObj (C : ChainComplex) :
    (k : Nat) → ((chLoopObj C).deg k).Carrier → (C.deg (k + 1)).Carrier
  | 0, x => x.1
  | _ + 1, x => x

private theorem chLoopToObj_zero (C : ChainComplex) (k : Nat) :
    chLoopToObj C k ((chLoopObj C).deg k).zero = (C.deg (k + 1)).zero := by
  cases k <;> rfl

private theorem chLoopToObj_add (C : ChainComplex) (k : Nat)
    (a b : ((chLoopObj C).deg k).Carrier) :
    chLoopToObj C k (((chLoopObj C).deg k).add a b) =
    (C.deg (k + 1)).add (chLoopToObj C k a) (chLoopToObj C k b) := by
  cases k <;> rfl

private theorem chLoopToObj_neg (C : ChainComplex) (k : Nat)
    (a : ((chLoopObj C).deg k).Carrier) :
    chLoopToObj C k (((chLoopObj C).deg k).neg a) =
    (C.deg (k + 1)).neg (chLoopToObj C k a) := by
  cases k <;> rfl

private theorem chLoopToObj_sign (C : ChainComplex) (k n : Nat)
    (a : ((chLoopObj C).deg k).Carrier) :
    chLoopToObj C k (abSign ((chLoopObj C).deg k) n a) =
    abSign (C.deg (k + 1)) n (chLoopToObj C k a) := by
  unfold abSign; split
  · rfl
  · exact chLoopToObj_neg C k a

private theorem chLoopToObj_sum (C : ChainComplex) (k : Nat) {r : Nat}
    (f : Fin r → ((chLoopObj C).deg k).Carrier) :
    chLoopToObj C k (abSum ((chLoopObj C).deg k) f) =
    abSum (C.deg (k + 1)) (fun i => chLoopToObj C k (f i)) := by
  induction r with
  | zero => exact chLoopToObj_zero C k
  | succ r ih =>
    unfold abSum
    rw [chLoopToObj_add, ih]

private theorem chLoopToObj_map {A B : ChainComplex} (f : ChainHom A B) (k : Nat)
    (x : ((chLoopObj A).deg k).Carrier) :
    chLoopToObj B k (((chLoopMap f).fn k).fn x) = (f.fn (k + 1)).fn (chLoopToObj A k x) := by
  cases k <;> rfl

private theorem chLoopToObj_d (C : ChainComplex) (k : Nat)
    (x : ((chLoopObj C).deg (k + 1)).Carrier) :
    chLoopToObj C k (((chLoopObj C).d k).fn x) = (C.d (k + 1)).fn (chLoopToObj C (k + 1) x) := by
  cases k <;> rfl

private theorem chLoopToObj_inj (C : ChainComplex) (k : Nat)
    {x y : ((chLoopObj C).deg k).Carrier} (h : chLoopToObj C k x = chLoopToObj C k y) :
    x = y := by
  cases k with
  | zero => exact Subtype.ext h
  | succ k => exact h

private theorem chLoopToObj_degCast (C : ChainComplex) {a b : Nat} (h : a = b)
    (x : ((chLoopObj C).deg a).Carrier) :
    chLoopToObj C b (degCast h x) = degCast (congrArg Nat.succ h) (chLoopToObj C a x) := by
  cases h; rfl

private theorem chLoopToObj_horizD (Y : SimplicialObj ChCat) (p q : Nat)
    (z : (((mapSimplicial chLoop Y).obj (p + 1)).deg q).Carrier) :
    chLoopToObj (Y.obj p) q (horizD (mapSimplicial chLoop Y) p q z) =
    horizD Y p (q + 1) (chLoopToObj (Y.obj (p + 1)) q z) := by
  unfold horizD
  erw [chLoopToObj_sum]
  apply abSum_congr; intro i
  erw [chLoopToObj_sign, chLoopToObj_map]

private def chLoopFromObj (C : ChainComplex) :
    (k : Nat) → (y : (C.deg (k + 1)).Carrier) →
    ((hk : k = 0) → (C.d 0).fn (degCast (by omega : k + 1 = 1) y) = (C.deg 0).zero) →
    ((chLoopObj C).deg k).Carrier
  | 0, y, h => ⟨y, h rfl⟩
  | _ + 1, y, _ => y

private theorem chLoopToObj_fromObj (C : ChainComplex) (k : Nat) (y : (C.deg (k + 1)).Carrier)
    (h : (hk : k = 0) → (C.d 0).fn (degCast (by omega : k + 1 = 1) y) = (C.deg 0).zero) :
    chLoopToObj C k (chLoopFromObj C k y h) = y := by
  cases k <;> rfl

private def totLoopIncl (Y : SimplicialObj ChCat) :
    ChainHom (chSuspObj (chTot (mapSimplicial chLoop Y))) (chTot Y) where
  fn
    | 0 => ⟨fun _ => (totAb Y 0).zero, rfl, fun _ _ => ((totAb Y 0).zero_add _).symm⟩
    | m + 1 =>
      { fn := fun x p =>
          if h : p.1 < m + 1 then
            degCast (by omega : (m - p.1) + 1 = m + 1 - p.1)
              (chLoopToObj (Y.obj p.1) (m - p.1) (x ⟨p.1, h⟩))
          else
            ((Y.obj p.1).deg (m + 1 - p.1)).zero
        map_zero := funext fun p => by
          dsimp only [chTot, totAb]
          split
          · next h => erw [chLoopToObj_zero, degCast_zero]
          · rfl
        map_add := fun a b => funext fun p => by
          dsimp only [chTot, totAb]
          by_cases h : p.1 < m + 1
          · rw [dif_pos h, dif_pos h, dif_pos h]
            erw [chLoopToObj_add, degCast_add]
          · rw [dif_neg h, dif_neg h, dif_neg h]
            exact (((Y.obj p.1).deg (m + 1 - p.1)).zero_add _).symm }
  comm m x := by
    cases m with
    | zero =>
      funext p
      cases p with
      | mk p hp =>
        have hp0 : p = 0 := by omega
        cases hp0
        dsimp only [chTot, totD]
        erw [degCast_zero, horizD_zero, ((Y.obj 0).deg 0).zero_add]
        unfold vertD; rw [abSign_zero]
        exact (x ⟨0, Nat.zero_lt_one⟩).2
    | succ m =>
      funext p
      dsimp only [chTot, totD]
      by_cases hp_lt : p.1 < m + 1
      · have hlt2 : p.castSucc.1 < m + 2 := by rw [Fin.val_castSucc]; omega
        have hlt_s : p.succ.1 < m + 2 := by rw [Fin.val_succ]; omega
        rw [dif_pos hp_lt, dif_pos hlt_s, dif_pos hlt2]
        have hH : horizD Y p.1 (m + 1 - p.1)
              (degCast (Nat.succ_sub_succ (m + 1) p.1)
                (degCast (by omega : (m + 1 - (p.1 + 1)) + 1 = m + 2 - (p.1 + 1))
                  (chLoopToObj (Y.obj (p.1 + 1)) (m + 1 - (p.1 + 1)) (x ⟨p.1 + 1, hlt_s⟩)))) =
            degCast (by omega : (m - p.1) + 1 = m + 1 - p.1)
              (chLoopToObj (Y.obj p.1) (m - p.1)
                (horizD (mapSimplicial chLoop Y) p.1 (m - p.1)
                  (degCast (Nat.succ_sub_succ m p.1) (x (⟨p.1, hp_lt⟩ : Fin (m + 1)).succ)))) := by
          erw [chLoopToObj_horizD, chLoopToObj_degCast, degCast_horizD, degCast_trans, degCast_trans]; rfl
        have hV : vertD Y (m + 1) p
              (degCast (by omega : (m + 1 - p.1) + 1 = m + 2 - p.1)
                (chLoopToObj (Y.obj p.1) (m + 1 - p.1) (x ⟨p.1, hlt2⟩))) =
            degCast (by omega : (m - p.1) + 1 = m + 1 - p.1)
              (chLoopToObj (Y.obj p.1) (m - p.1)
                (vertD (mapSimplicial chLoop Y) m ⟨p.1, hp_lt⟩ (x (⟨p.1, hp_lt⟩ : Fin (m + 1)).castSucc))) := by
          unfold vertD
          erw [degCast_trans, chLoopToObj_sign, degCast_sign, chLoopToObj_d,
            chLoopToObj_degCast, ← degCast_d (by omega : (m - p.1) + 1 = m + 1 - p.1), degCast_trans]; rfl
        erw [chLoopToObj_add, degCast_add, hH, hV]
      · have hpm : p.1 = m + 1 := by omega
        have hlt2 : p.castSucc.1 < m + 2 := by rw [Fin.val_castSucc]; omega
        have hnot_s : ¬ (p.succ.1 < m + 2) := by rw [Fin.val_succ]; omega
        rw [dif_neg hp_lt, dif_neg hnot_s, dif_pos hlt2]
        erw [degCast_zero, horizD_zero, ((Y.obj p.1).deg (m + 1 - p.1)).zero_add]
        unfold vertD
        erw [degCast_trans]
        have h0 : m + 1 - p.1 = 0 := by omega
        have hker : ((Y.obj p.1).d (m + 1 - p.1)).fn
            (degCast (by omega : (m + 1 - p.1) + 1 = (m + 1 - p.1) + 1)
              (chLoopToObj (Y.obj p.1) (m + 1 - p.1) (x ⟨p.1, hlt2⟩))) =
            ((Y.obj p.1).deg (m + 1 - p.1)).zero := by
          have haux : ∀ (r : Nat) (hr : r = 0) (u : ((chLoopObj (Y.obj p.1)).deg r).Carrier),
              ((Y.obj p.1).d r).fn (degCast rfl (chLoopToObj (Y.obj p.1) r u)) = ((Y.obj p.1).deg r).zero := by
            intro r hr u; cases hr; exact u.2
          exact haux (m + 1 - p.1) h0 (x ⟨p.1, hlt2⟩)
        erw [hker, abSign_zero_elem]

private theorem totLoopIncl_qiso (Y : SimplicialObj ChCat)
    (hY : ∀ p : Nat, ChNConnected 0 (Y.obj p)) :
    IsQuasiIso (totLoopIncl Y) := by
  have hlift : ∀ (m : Nat) (z : (totAb Y (m + 1)).Carrier),
      z ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ = ((Y.obj (m + 1)).deg (m + 1 - (m + 1))).zero →
      ((Y.obj m).d 0).fn (degCast (by omega : m + 1 - m = 1) (z ⟨m, by omega⟩)) = ((Y.obj m).deg 0).zero →
      ∃ x : (totAb (mapSimplicial chLoop Y) m).Carrier,
        ((totLoopIncl Y).fn (m + 1)).fn x = z := by
    intro m z hz0 hker
    let x : (totAb (mapSimplicial chLoop Y) m).Carrier := fun p =>
      chLoopFromObj (Y.obj p.1) (m - p.1)
        (degCast (by omega : m + 1 - p.1 = (m - p.1) + 1) (z p.castSucc))
        (fun hm0 => by
          have hpm : p.1 = m := by omega
          cases p with
          | mk pv hpv =>
            dsimp only at hpm; cases hpm
            erw [degCast_trans]; exact hker)
    refine ⟨x, funext fun q => ?_⟩
    dsimp only [totLoopIncl]
    by_cases hq : q.1 < m + 1
    · rw [dif_pos hq]
      dsimp only [x]
      erw [chLoopToObj_fromObj, degCast_trans]
      have hq_eq : (⟨q.1, hq⟩ : Fin (m + 1)).castSucc = q := Fin.ext rfl
      cases hq_eq; rfl
    · rw [dif_neg hq]
      have hq_eq : q = ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := Fin.ext (by dsimp only; omega)
      rw [hq_eq, hz0]
  have hinj : ∀ (m : Nat) (x1 x2 : (totAb (mapSimplicial chLoop Y) m).Carrier),
      ((totLoopIncl Y).fn (m + 1)).fn x1 = ((totLoopIncl Y).fn (m + 1)).fn x2 → x1 = x2 := by
    intro m x1 x2 heq
    funext p
    have hp := congrFun heq p.castSucc
    dsimp only [totLoopIncl] at hp
    erw [dif_pos p.2, dif_pos p.2] at hp
    exact chLoopToObj_inj (Y.obj p.1) (m - p.1) (degCast_inj _ hp)
  have degCast_d_zero : ∀ {C : ChainComplex} {a b : Nat} (ha : a = 0) (hb : b = a + 1)
      (v : (C.deg b).Carrier),
      (C.d a).fn (degCast hb v) = (C.deg a).zero →
      (C.d 0).fn (degCast (by omega : b = 1) v) = (C.deg 0).zero := by
    intro C a b ha hb v hv; cases ha; exact hv
  constructor
  · intro k y hy
    cases k with
    | zero =>
      refine ⟨PUnit.unit, trivial, ?_⟩
      change IsBoundary (chTot Y) 0 ((totAb Y 0).add y ((totAb Y 0).neg (totAb Y 0).zero))
      erw [ab_neg_zero (totAb Y 0), (totAb Y 0).add_zero]
      exact chTot_conn 0 Y hY 0 (Nat.le_refl 0) y trivial
    | succ m =>
      let ytop : ((Y.obj (m + 1)).deg 0).Carrier :=
        degCast (Nat.sub_self (m + 1)) (y ⟨m + 1, Nat.lt_succ_self (m + 1)⟩)
      rcases hY (m + 1) 0 (Nat.le_refl 0) ytop trivial with ⟨w, hw⟩
      let w' : ((Y.obj (m + 1)).deg (m + 2 - (m + 1))).Carrier :=
        degCast (by omega : 1 = m + 2 - (m + 1)) (abSign ((Y.obj (m + 1)).deg 1) (m + 1) w)
      let e := embedTot Y (m + 2) (⟨m + 1, Nat.lt_succ_self (m + 1)⟩ : Fin (m + 2)).castSucc w'
      let y' := (totAb Y (m + 1)).add y ((totAb Y (m + 1)).neg (totD Y (m + 1) e))
      have hy'c : IsCycle (chTot Y) (m + 1) y' :=
        isCycle_add hy (isCycle_neg (isCycle_of_isBoundary ⟨e, rfl⟩))
      have hy'top : y' ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ = ((Y.obj (m + 1)).deg (m + 1 - (m + 1))).zero := by
        change ((Y.obj (m + 1)).deg (m + 1 - (m + 1))).add (y ⟨m + 1, Nat.lt_succ_self (m + 1)⟩)
          (((Y.obj (m + 1)).deg (m + 1 - (m + 1))).neg (totD Y (m + 1) e ⟨m + 1, Nat.lt_succ_self (m + 1)⟩)) = _
        rw [totD_embedTot_at]
        unfold vertD
        have hval : abSign ((Y.obj (m + 1)).deg (m + 1 - (m + 1))) (m + 1)
            (((Y.obj (m + 1)).d (m + 1 - (m + 1))).fn
              (degCast (by omega : m + 2 - (m + 1) = (m + 1 - (m + 1)) + 1) w')) =
            y ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := by
          dsimp only [w']
          erw [degCast_trans]
          have h0 : 0 = m + 1 - (m + 1) := (Nat.sub_self (m + 1)).symm
          apply degCast_inj h0.symm
          erw [degCast_sign, ← degCast_d h0.symm, degCast_trans, degCast_rfl,
            abSign_hom ((Y.obj (m + 1)).d 0), hw]
          unfold abSign; split
          · rfl
          · exact ab_neg_neg _ _
        rw [hval, ab_add_right_neg]
      have hy'ker : ((Y.obj m).d 0).fn (degCast (by omega : m + 1 - m = 1) (y' ⟨m, by omega⟩)) =
          ((Y.obj m).deg 0).zero := by
        have hdm := congrFun hy'c ⟨m, Nat.lt_succ_self m⟩
        dsimp only [chTot] at hdm
        unfold totD at hdm
        have hy'top_cast : degCast (Nat.succ_sub_succ m m) (y' (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).succ) =
            ((Y.obj (m + 1)).deg (m - m)).zero := by
          erw [hy'top, degCast_zero]; rfl
        rw [hy'top_cast, horizD_zero, ((Y.obj m).deg (m - m)).zero_add] at hdm
        unfold vertD at hdm
        have h1 := congrArg (abSign ((Y.obj m).deg (m - m)) m) hdm
        erw [abSign_zero_elem] at h1
        have h2 : ((Y.obj m).d (m - m)).fn (degCast (by omega : m + 1 - m = (m - m) + 1) (y' ⟨m, by omega⟩)) =
            ((Y.obj m).deg (m - m)).zero := by
          unfold abSign at h1; split at h1
          · exact h1
          · rw [ab_neg_neg] at h1; exact h1
        exact degCast_d_zero (Nat.sub_self m) (by omega : m + 1 - m = (m - m) + 1) (y' ⟨m, by omega⟩) h2
      rcases hlift m y' hy'top hy'ker with ⟨x, hx⟩
      refine ⟨x, ?_, ?_⟩
      · cases m with
        | zero => trivial
        | succ m' =>
          apply hinj m'
          rw [← (totLoopIncl Y).comm (m' + 1) x, hx, ((totLoopIncl Y).fn (m' + 1)).map_zero]
          exact hy'c
      · rw [hx]
        refine ⟨e, ?_⟩
        show totD Y (m + 1) e = (totAb Y (m + 1)).add y ((totAb Y (m + 1)).neg y')
        dsimp only [y']
        erw [ab_neg_add (totAb Y (m + 1)), ab_neg_neg (totAb Y (m + 1)),
          ← (totAb Y (m + 1)).add_assoc, ab_add_right_neg (totAb Y (m + 1)), (totAb Y (m + 1)).zero_add]
  · intro k x _ ⟨u, hu⟩
    cases k with
    | zero => exact ⟨(totAb (mapSimplicial chLoop Y) 0).zero, rfl⟩
    | succ m =>
      let utop : ((Y.obj (m + 2)).deg 0).Carrier :=
        degCast (Nat.sub_self (m + 2)) (u ⟨m + 2, Nat.lt_succ_self (m + 2)⟩)
      rcases hY (m + 2) 0 (Nat.le_refl 0) utop trivial with ⟨v, hv⟩
      let v' : ((Y.obj (m + 2)).deg (m + 3 - (m + 2))).Carrier :=
        degCast (by omega : 1 = m + 3 - (m + 2)) (abSign ((Y.obj (m + 2)).deg 1) (m + 2) v)
      let e := embedTot Y (m + 3) (⟨m + 2, Nat.lt_succ_self (m + 2)⟩ : Fin (m + 3)).castSucc v'
      let u' := (totAb Y (m + 2)).add u ((totAb Y (m + 2)).neg (totD Y (m + 2) e))
      have hdu' : totD Y (m + 1) u' = ((totLoopIncl Y).fn (m + 1)).fn x := by
        change ((chTot Y).d (m + 1)).fn ((totAb Y (m + 2)).add u ((totAb Y (m + 2)).neg (((chTot Y).d (m + 2)).fn e))) = _
        erw [((chTot Y).d (m + 1)).map_add, abHom_neg ((chTot Y).d (m + 1)), (chTot Y).d_sq (m + 1) e,
          ab_neg_zero (totAb Y (m + 1)), (totAb Y (m + 1)).add_zero]
        exact hu
      have hu'top : u' ⟨m + 2, Nat.lt_succ_self (m + 2)⟩ = ((Y.obj (m + 2)).deg (m + 2 - (m + 2))).zero := by
        change ((Y.obj (m + 2)).deg (m + 2 - (m + 2))).add (u ⟨m + 2, Nat.lt_succ_self (m + 2)⟩)
          (((Y.obj (m + 2)).deg (m + 2 - (m + 2))).neg (totD Y (m + 2) e ⟨m + 2, Nat.lt_succ_self (m + 2)⟩)) = _
        rw [totD_embedTot_at]
        unfold vertD
        have hval : abSign ((Y.obj (m + 2)).deg (m + 2 - (m + 2))) (m + 2)
            (((Y.obj (m + 2)).d (m + 2 - (m + 2))).fn
              (degCast (by omega : m + 3 - (m + 2) = (m + 2 - (m + 2)) + 1) v')) =
            u ⟨m + 2, Nat.lt_succ_self (m + 2)⟩ := by
          dsimp only [v']
          erw [degCast_trans]
          have h0 : 0 = m + 2 - (m + 2) := (Nat.sub_self (m + 2)).symm
          apply degCast_inj h0.symm
          erw [degCast_sign, ← degCast_d h0.symm, degCast_trans, degCast_rfl,
            abSign_hom ((Y.obj (m + 2)).d 0), hv]
          unfold abSign; split
          · rfl
          · exact ab_neg_neg _ _
        rw [hval, ab_add_right_neg]
      have hu'ker : ((Y.obj (m + 1)).d 0).fn (degCast (by omega : m + 2 - (m + 1) = 1) (u' ⟨m + 1, by omega⟩)) =
          ((Y.obj (m + 1)).deg 0).zero := by
        have hdm := congrFun hdu' ⟨m + 1, Nat.lt_succ_self (m + 1)⟩
        have hrhs0 : ((totLoopIncl Y).fn (m + 1)).fn x ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ =
            ((Y.obj (m + 1)).deg (m + 1 - (m + 1))).zero := by
          dsimp only [totLoopIncl]; rw [dif_neg (Nat.lt_irrefl _)]
        rw [hrhs0] at hdm
        unfold totD at hdm
        have hu'top_cast : degCast (Nat.succ_sub_succ (m + 1) (m + 1))
            (u' (⟨m + 1, Nat.lt_succ_self (m + 1)⟩ : Fin (m + 2)).succ) =
            ((Y.obj (m + 2)).deg (m + 1 - (m + 1))).zero := by
          erw [hu'top, degCast_zero]; rfl
        rw [hu'top_cast, horizD_zero, ((Y.obj (m + 1)).deg (m + 1 - (m + 1))).zero_add] at hdm
        unfold vertD at hdm
        have h1 := congrArg (abSign ((Y.obj (m + 1)).deg (m + 1 - (m + 1))) (m + 1)) hdm
        rw [abSign_zero_elem] at h1
        have h2 : ((Y.obj (m + 1)).d (m + 1 - (m + 1))).fn
            (degCast (by omega : m + 2 - (m + 1) = (m + 1 - (m + 1)) + 1) (u' ⟨m + 1, by omega⟩)) =
            ((Y.obj (m + 1)).deg (m + 1 - (m + 1))).zero := by
          unfold abSign at h1; split at h1
          · exact h1
          · rw [ab_neg_neg] at h1; exact h1
        exact degCast_d_zero (Nat.sub_self (m + 1)) (by omega : m + 2 - (m + 1) = (m + 1 - (m + 1)) + 1) (u' ⟨m + 1, by omega⟩) h2
      rcases hlift (m + 1) u' hu'top hu'ker with ⟨z, hz⟩
      refine ⟨z, ?_⟩
      apply hinj m
      have hcomm := (totLoopIncl Y).comm (m + 1) z
      dsimp only [chSuspObj, chTot] at hcomm
      erw [← hcomm, hz, hdu']

private theorem chTot_loop_realize_zero (A : AugSimplicialObj ChCat)
    (hA : ∀ k : Nat, ChNConnected 0 (A.obj k))
    (hW : IsQuasiIso (chTotAug (mapAugSimplicial chLoop A))) :
    IsQuasiIso (chLoopMap (chTotAug A)) := by
  let incl := totLoopIncl A.toSimplicialObj
  have hincl_qiso : IsQuasiIso incl := totLoopIncl_qiso A.toSimplicialObj hA
  have hloop_incl : IsQuasiIso (chLoopMap incl) := ch_loop_weq hincl_qiso
  let u := chAdj.unit.app (chTot (mapSimplicial chLoop A.toSimplicialObj))
  have hu_qiso : IsQuasiIso u := by
    let T := chTot (mapSimplicial chLoop A.toSimplicialObj)
    constructor
    · intro k y hy
      cases k with
      | zero =>
        refine ⟨y.1, trivial, ?_⟩
        refine ⟨(T.deg 1).zero, Subtype.ext ?_⟩
        change (T.d 0).fn (T.deg 1).zero = (T.deg 0).add y.1 ((T.deg 0).neg y.1)
        rw [(T.d 0).map_zero, ab_add_right_neg (T.deg 0) y.1]
      | succ k =>
        refine ⟨y, ?_, ?_⟩
        · cases k with
          | zero => exact congrArg Subtype.val hy
          | succ k => exact hy
        · change IsBoundary (chLoopObj (chSuspObj T)) (k + 1) ((T.deg (k + 1)).add y ((T.deg (k + 1)).neg y))
          rw [ab_add_right_neg (T.deg (k + 1)) y]; exact isBoundary_zero (chLoopObj (chSuspObj T)) (k + 1)
    · intro k x _ hx
      cases k with
      | zero =>
        rcases hx with ⟨w, hw⟩
        exact ⟨w, congrArg Subtype.val hw⟩
      | succ k => exact hx
  have hcomp_eq : ChCat.comp (ChCat.comp u (chLoopMap incl)) (chLoopMap (chTotAug A)) =
      chTotAug (mapAugSimplicial chLoop A) := by
    apply chainHom_ext
    intro k x
    cases k with
    | zero =>
      apply Subtype.ext
      dsimp only [ChCat, u, incl, chAdj, chLoopMap, chTotAug, totLoopIncl]
      rw [dif_pos (Nat.zero_lt_one)]
      rfl
    | succ k =>
      dsimp only [ChCat, u, incl, chAdj, chLoopMap, chTotAug, totLoopIncl]
      rw [dif_pos (Nat.zero_lt_succ (k + 1))]
      rfl
  have hq1 : IsQuasiIso (ChCat.comp u (chLoopMap incl)) := ch_qiso_comp hu_qiso hloop_incl
  rw [← hcomp_eq] at hW
  exact ch_qiso_two_of_three_right hq1 hW

private def chPointedHomotopyCat : PointedHomotopyCat ChCat where
  W := @IsQuasiIso
  w_id := ch_qiso_id
  w_comp := ch_qiso_comp
  w_two_of_three_left := ch_qiso_two_of_three_left
  w_two_of_three_right := ch_qiso_two_of_three_right
  susp := chSusp
  loop := chLoop
  adj := chAdj
  isConn := ChNConnected
  conn_mono := ch_conn_mono
  susp_zero_conn := ch_susp_zero_conn
  susp_conn := ch_susp_conn
  loop_conn := ch_loop_conn
  loop_weq := ch_loop_weq
  loop_reflects_weq := ch_loop_reflects_weq
  realize := chTot
  realizeAug := chTotAug
  realize_extra_degen := chTot_extra_degen
  realize_conn := chTot_conn
  loop_realize_zero := chTot_loop_realize_zero

private theorem part4_chain_complex_model :
    ∃ H : PointedHomotopyCat ChCat,
      (∀ (A B : ChainComplex) (f : ChainHom A B), H.W f ↔ IsQuasiIso f) ∧
      (∀ (n : Nat) (A : ChainComplex), H.isConn n A ↔ ChNConnected n A) :=
  ⟨chPointedHomotopyCat, fun _ _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_402528.main :=
  ⟨OMA.part1_bar_resolution, OMA.part2_spheres_and_diagonal, OMA.part3_general_resolution, OMA.part4_chain_complex_model⟩
