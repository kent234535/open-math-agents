import OMAStatements.S_mo_109147

namespace OMA.P_mo_109147

open OMA.S_mo_109147

/-!
# Proof of MO 109147: Symmetric Monoidal $n$-Fold Complete Segal Spaces

Purely constructive proof (zero extra imports beyond `OMAStatements.S_mo_109147`)
of all four parts of `OMA.S_mo_109147.main`.
-/

/-! ## Section 1: Extensionality Helpers and Part 1 (`Fin_*` Coherence & Fiber Subtlety) -/

private theorem finStarHom_ext {m n : Nat} {f g : FinStarHom m n}
    (h : ∀ x : Option (Fin m), f.toFun x = g.toFun x) : f = g := by
  cases f; cases g
  dsimp only at h
  congr 1
  exact funext h

private theorem nFoldHom_ext {n : Nat} {X Y : NFoldSimp n} {f g : NFoldHom X Y}
    (h : ∀ (α : Fin n → Nat) (x : X.obj α), f.app α x = g.app α x) : f = g := by
  cases f; cases g
  dsimp only at h
  congr 1
  funext α x
  exact h α x

private def nFoldIso_comp {n : Nat} {X Y Z : NFoldSimp n}
    (e2 : NFoldIso Y Z) (e1 : NFoldIso X Y) : NFoldIso X Z where
  toHom := NFoldHom.comp e2.toHom e1.toHom
  invHom := NFoldHom.comp e1.invHom e2.invHom
  left_inv := by
    apply nFoldHom_ext
    intro α x
    dsimp only [NFoldHom.comp, NFoldHom.id]
    have h2 := congrFun (congrFun (congrArg NFoldHom.app e2.left_inv) α) (e1.toHom.app α x)
    have h1 := congrFun (congrFun (congrArg NFoldHom.app e1.left_inv) α) x
    dsimp only [NFoldHom.comp, NFoldHom.id] at h1 h2
    rw [h2, h1]
  right_inv := by
    apply nFoldHom_ext
    intro α z
    dsimp only [NFoldHom.comp, NFoldHom.id]
    have h1 := congrFun (congrFun (congrArg NFoldHom.app e1.right_inv) α) (e2.invHom.app α z)
    have h2 := congrFun (congrFun (congrArg NFoldHom.app e2.right_inv) α) z
    dsimp only [NFoldHom.comp, NFoldHom.id] at h1 h2
    rw [h1, h2]

private def nFoldIso_symm {n : Nat} {X Y : NFoldSimp n} (e : NFoldIso X Y) : NFoldIso Y X where
  toHom := e.invHom
  invHom := e.toHom
  left_inv := e.right_inv
  right_inv := e.left_inv

private def nFoldPow_iso {n : Nat} (m : Nat) {X Y : NFoldSimp n} (e : NFoldIso X Y) :
    NFoldIso (nFoldPow m X) (nFoldPow m Y) where
  toHom := {
    app := fun α xs i => e.toHom.app α (xs i)
    comm_d := fun r α k j xs => by funext i; exact e.toHom.comm_d r α k j (xs i)
    comm_s := fun r α k j xs => by funext i; exact e.toHom.comm_s r α k j (xs i)
  }
  invHom := {
    app := fun α ys i => e.invHom.app α (ys i)
    comm_d := fun r α k j ys => by funext i; exact e.invHom.comm_d r α k j (ys i)
    comm_s := fun r α k j ys => by funext i; exact e.invHom.comm_s r α k j (ys i)
  }
  left_inv := by
    apply nFoldHom_ext
    intro α xs
    funext i
    exact congrFun (congrFun (congrArg NFoldHom.app e.left_inv) α) (xs i)
  right_inv := by
    apply nFoldHom_ext
    intro α ys
    funext i
    exact congrFun (congrFun (congrArg NFoldHom.app e.right_inv) α) (ys i)

private theorem activeMul_comp_swap :
    FinStarHom.comp activeMul swapMap = activeMul := by
  apply finStarHom_ext
  intro x
  cases x with
  | none => rfl
  | some i =>
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl

private theorem activeMul_comp_mulLeft3_eq_mulRight3 :
    FinStarHom.comp activeMul mulLeft3 = FinStarHom.comp activeMul mulRight3 := by
  apply finStarHom_ext
  intro x
  cases x with
  | none => rfl
  | some i =>
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl

private theorem activeMul_comp_unitLeft :
    FinStarHom.comp activeMul unitLeftMap = FinStarHom.id 1 := by
  apply finStarHom_ext
  intro x
  cases x with
  | none => rfl
  | some i =>
    match i with
    | ⟨0, _⟩ => rfl

private theorem activeMul_comp_unitRight :
    FinStarHom.comp activeMul unitRightMap = FinStarHom.id 1 := by
  apply finStarHom_ext
  intro x
  cases x with
  | none => rfl
  | some i =>
    match i with
    | ⟨0, _⟩ => rfl

private theorem edgeSimplex_id_ne_zero :
    edgeSimplex (FinStarHom.id 1) ≠ edgeSimplex (zeroMap 1 1) := by
  intro h
  have hheq : HEq ((edgeSimplex (FinStarHom.id 1)).step ⟨0, Nat.zero_lt_one⟩)
      ((edgeSimplex (zeroMap 1 1)).step ⟨0, Nat.zero_lt_one⟩) := by
    rw [h]
  have heq : FinStarHom.id 1 = zeroMap 1 1 := eq_of_heq hheq
  have h0 := congrArg (fun f : FinStarHom 1 1 => f.toFun (some ⟨0, Nat.zero_lt_one⟩)) heq
  dsimp only [FinStarHom.id, zeroMap] at h0
  cases h0

private theorem part1_finstar_coherence :
    (FinStarHom.comp activeMul swapMap = activeMul) ∧
    (FinStarHom.comp activeMul mulLeft3 = FinStarHom.comp activeMul mulRight3) ∧
    (FinStarHom.comp activeMul unitLeftMap = FinStarHom.id 1) ∧
    (FinStarHom.comp activeMul unitRightMap = FinStarHom.id 1) ∧
    (edgeSimplex (FinStarHom.id 1) ≠ edgeSimplex (zeroMap 1 1)) :=
  ⟨activeMul_comp_swap,
   activeMul_comp_mulLeft3_eq_mulRight3,
   activeMul_comp_unitLeft,
   activeMul_comp_unitRight,
   edgeSimplex_id_ne_zero⟩

/-! ## Section 2: Part 2 — Extracted Tensor Product, Unit, and Coherence Laws -/

/-- Auxiliary projection `⟨3⟩ → ⟨2⟩` keeping the first two entries `(1 ↦ 1, 2 ↦ 2, 3 ↦ *)`. -/
private def proj01 : FinStarHom 3 2 where
  toFun := fun
    | none => none
    | some ⟨0, _⟩ => some ⟨0, by omega⟩
    | some ⟨1, _⟩ => some ⟨1, by omega⟩
    | some ⟨2, _⟩ => none
  map_none := rfl

/-- Auxiliary projection `⟨3⟩ → ⟨2⟩` keeping the last two entries `(1 ↦ *, 2 ↦ 1, 3 ↦ 2)`. -/
private def proj12 : FinStarHom 3 2 where
  toFun := fun
    | none => none
    | some ⟨0, _⟩ => none
    | some ⟨1, _⟩ => some ⟨0, by omega⟩
    | some ⟨2, _⟩ => some ⟨1, by omega⟩
  map_none := rfl

/-- Triple constructor `Fin 3 → α`. -/
private def tripleFin3 {α : Type} (x y z : α) : Fin 3 → α
  | ⟨0, _⟩ => x
  | ⟨1, _⟩ => y
  | ⟨2, _⟩ => z

private theorem symMon_map_comp_app {n : Nat} (M : SymMonNFold n)
    {l m k : Nat} (g : FinStarHom m k) (f : FinStarHom l m)
    (α : Fin n → Nat) (x : (M.obj l).obj α) :
    (M.map (FinStarHom.comp g f)).app α x = (M.map g).app α ((M.map f).app α x) :=
  congrFun (congrFun (congrArg NFoldHom.app (M.map_comp g f)) α) x

private theorem symMon_map_id_app {n : Nat} (M : SymMonNFold n)
    (m : Nat) (α : Fin n → Nat) (x : (M.obj m).obj α) :
    (M.map (FinStarHom.id m)).app α x = x :=
  congrFun (congrFun (congrArg NFoldHom.app (M.map_id m)) α) x

private theorem symMon_eq_segInv {n : Nat} (M : SymMonNFold n) (m : Nat)
    (α : Fin n → Nat) (x : (M.obj m).obj α) (xs : Fin m → (M.obj 1).obj α)
    (h : ∀ i : Fin m, (M.map (inertRho m i)).app α x = xs i) :
    x = (M.segInv m).app α xs := by
  have hfun : (fun i : Fin m => (M.map (inertRho m i)).app α x) = xs := funext h
  rw [← hfun, M.seg_left_inv m α x]

private theorem inertRho2_0_comp_proj01 :
    FinStarHom.comp (inertRho 2 ⟨0, by omega⟩) proj01 = inertRho 3 ⟨0, by omega⟩ := by
  apply finStarHom_ext; intro x; cases x with
  | none => rfl
  | some i => match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl

private theorem inertRho2_1_comp_proj01 :
    FinStarHom.comp (inertRho 2 ⟨1, by omega⟩) proj01 = inertRho 3 ⟨1, by omega⟩ := by
  apply finStarHom_ext; intro x; cases x with
  | none => rfl
  | some i => match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl

private theorem inertRho2_0_comp_proj12 :
    FinStarHom.comp (inertRho 2 ⟨0, by omega⟩) proj12 = inertRho 3 ⟨1, by omega⟩ := by
  apply finStarHom_ext; intro x; cases x with
  | none => rfl
  | some i => match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl

private theorem inertRho2_1_comp_proj12 :
    FinStarHom.comp (inertRho 2 ⟨1, by omega⟩) proj12 = inertRho 3 ⟨2, by omega⟩ := by
  apply finStarHom_ext; intro x; cases x with
  | none => rfl
  | some i => match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl

private theorem inertRho2_0_comp_mulLeft3 :
    FinStarHom.comp (inertRho 2 ⟨0, by omega⟩) mulLeft3 = FinStarHom.comp activeMul proj01 := by
  apply finStarHom_ext; intro x; cases x with
  | none => rfl
  | some i => match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl

private theorem inertRho2_1_comp_mulLeft3 :
    FinStarHom.comp (inertRho 2 ⟨1, by omega⟩) mulLeft3 = inertRho 3 ⟨2, by omega⟩ := by
  apply finStarHom_ext; intro x; cases x with
  | none => rfl
  | some i => match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl

private theorem inertRho2_0_comp_mulRight3 :
    FinStarHom.comp (inertRho 2 ⟨0, by omega⟩) mulRight3 = inertRho 3 ⟨0, by omega⟩ := by
  apply finStarHom_ext; intro x; cases x with
  | none => rfl
  | some i => match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl

private theorem inertRho2_1_comp_mulRight3 :
    FinStarHom.comp (inertRho 2 ⟨1, by omega⟩) mulRight3 = FinStarHom.comp activeMul proj12 := by
  apply finStarHom_ext; intro x; cases x with
  | none => rfl
  | some i => match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl

private theorem inertRho2_0_comp_unitLeft :
    FinStarHom.comp (inertRho 2 ⟨0, by omega⟩) unitLeftMap = FinStarHom.comp unitMap (zeroMap 1 0) := by
  apply finStarHom_ext; intro x; cases x with
  | none => rfl
  | some i => match i with | ⟨0, _⟩ => rfl

private theorem inertRho2_1_comp_unitLeft :
    FinStarHom.comp (inertRho 2 ⟨1, by omega⟩) unitLeftMap = FinStarHom.id 1 := by
  apply finStarHom_ext; intro x; cases x with
  | none => rfl
  | some i => match i with | ⟨0, _⟩ => rfl

private theorem inertRho2_0_comp_unitRight :
    FinStarHom.comp (inertRho 2 ⟨0, by omega⟩) unitRightMap = FinStarHom.id 1 := by
  apply finStarHom_ext; intro x; cases x with
  | none => rfl
  | some i => match i with | ⟨0, _⟩ => rfl

private theorem inertRho2_1_comp_unitRight :
    FinStarHom.comp (inertRho 2 ⟨1, by omega⟩) unitRightMap = FinStarHom.comp unitMap (zeroMap 1 0) := by
  apply finStarHom_ext; intro x; cases x with
  | none => rfl
  | some i => match i with | ⟨0, _⟩ => rfl

private theorem inertRho2_0_comp_swap :
    FinStarHom.comp (inertRho 2 ⟨0, by omega⟩) swapMap = inertRho 2 ⟨1, by omega⟩ := by
  apply finStarHom_ext; intro x; cases x with
  | none => rfl
  | some i => match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl

private theorem inertRho2_1_comp_swap :
    FinStarHom.comp (inertRho 2 ⟨1, by omega⟩) swapMap = inertRho 2 ⟨0, by omega⟩ := by
  apply finStarHom_ext; intro x; cases x with
  | none => rfl
  | some i => match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl

private def symMon_inertIso {n : Nat} (M : SymMonNFold n) (m : Nat) :
    NFoldIso (M.obj m) (nFoldPow m (M.obj 1)) where
  toHom := inertTuple M m
  invHom := M.segInv m
  left_inv := by
    apply nFoldHom_ext
    intro α x
    exact M.seg_left_inv m α x
  right_inv := by
    apply nFoldHom_ext
    intro α xs
    funext i
    exact M.seg_right_inv m α xs i

private theorem part2_symmon_operations :
    ∀ (n : Nat) (M : SymMonNFold n),
      (∀ m : Nat, ∃ iso : NFoldIso (M.obj m) (nFoldPow m (M.obj 1)),
        iso.toHom = inertTuple M m) ∧
      ∀ (α : Fin n → Nat),
        let t := (extractTensor M).app α
        let u := (extractUnit M).app α emptyFin0
        (∀ x y z : (M.obj 1).obj α, t (pairFin2 (t (pairFin2 x y)) z) = t (pairFin2 x (t (pairFin2 y z)))) ∧
        (∀ x : (M.obj 1).obj α, t (pairFin2 u x) = x) ∧
        (∀ x : (M.obj 1).obj α, t (pairFin2 x u) = x) ∧
        (∀ x y : (M.obj 1).obj α, t (pairFin2 x y) = t (pairFin2 y x)) := by
  intro n M
  refine ⟨fun m => ⟨symMon_inertIso M m, rfl⟩, ?_⟩
  intro α
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Associativity
    intro x y z
    let w := (M.segInv 3).app α (tripleFin3 x y z)
    have hp01 : (M.map proj01).app α w = (M.segInv 2).app α (pairFin2 x y) := by
      apply symMon_eq_segInv M 2 α
      intro i
      match i with
      | ⟨0, _⟩ =>
        rw [← symMon_map_comp_app, inertRho2_0_comp_proj01]
        exact M.seg_right_inv 3 α (tripleFin3 x y z) ⟨0, by omega⟩
      | ⟨1, _⟩ =>
        rw [← symMon_map_comp_app, inertRho2_1_comp_proj01]
        exact M.seg_right_inv 3 α (tripleFin3 x y z) ⟨1, by omega⟩
    have hp12 : (M.map proj12).app α w = (M.segInv 2).app α (pairFin2 y z) := by
      apply symMon_eq_segInv M 2 α
      intro i
      match i with
      | ⟨0, _⟩ =>
        rw [← symMon_map_comp_app, inertRho2_0_comp_proj12]
        exact M.seg_right_inv 3 α (tripleFin3 x y z) ⟨1, by omega⟩
      | ⟨1, _⟩ =>
        rw [← symMon_map_comp_app, inertRho2_1_comp_proj12]
        exact M.seg_right_inv 3 α (tripleFin3 x y z) ⟨2, by omega⟩
    have hL : (M.map mulLeft3).app α w =
        (M.segInv 2).app α (pairFin2 ((extractTensor M).app α (pairFin2 x y)) z) := by
      apply symMon_eq_segInv M 2 α
      intro i
      match i with
      | ⟨0, _⟩ =>
        rw [← symMon_map_comp_app, inertRho2_0_comp_mulLeft3, symMon_map_comp_app, hp01]
        rfl
      | ⟨1, _⟩ =>
        rw [← symMon_map_comp_app, inertRho2_1_comp_mulLeft3]
        exact M.seg_right_inv 3 α (tripleFin3 x y z) ⟨2, by omega⟩
    have hR : (M.map mulRight3).app α w =
        (M.segInv 2).app α (pairFin2 x ((extractTensor M).app α (pairFin2 y z))) := by
      apply symMon_eq_segInv M 2 α
      intro i
      match i with
      | ⟨0, _⟩ =>
        rw [← symMon_map_comp_app, inertRho2_0_comp_mulRight3]
        exact M.seg_right_inv 3 α (tripleFin3 x y z) ⟨0, by omega⟩
      | ⟨1, _⟩ =>
        rw [← symMon_map_comp_app, inertRho2_1_comp_mulRight3, symMon_map_comp_app, hp12]
        rfl
    change (M.map activeMul).app α ((M.segInv 2).app α (pairFin2 ((extractTensor M).app α (pairFin2 x y)) z)) =
      (M.map activeMul).app α ((M.segInv 2).app α (pairFin2 x ((extractTensor M).app α (pairFin2 y z))))
    rw [← hL, ← hR, ← symMon_map_comp_app, ← symMon_map_comp_app, activeMul_comp_mulLeft3_eq_mulRight3]
  · -- Left unitality
    intro x
    have h0eq : (M.map (zeroMap 1 0)).app α x = (M.segInv 0).app α emptyFin0 := by
      apply symMon_eq_segInv M 0 α
      intro i; exact absurd i.isLt (Nat.not_lt_zero _)
    have hUL : (M.map unitLeftMap).app α x =
        (M.segInv 2).app α (pairFin2 ((extractUnit M).app α emptyFin0) x) := by
      apply symMon_eq_segInv M 2 α
      intro i
      match i with
      | ⟨0, _⟩ =>
        rw [← symMon_map_comp_app, inertRho2_0_comp_unitLeft, symMon_map_comp_app, h0eq]
        rfl
      | ⟨1, _⟩ =>
        rw [← symMon_map_comp_app, inertRho2_1_comp_unitLeft, symMon_map_id_app]
        rfl
    change (M.map activeMul).app α ((M.segInv 2).app α (pairFin2 ((extractUnit M).app α emptyFin0) x)) = x
    rw [← hUL, ← symMon_map_comp_app, activeMul_comp_unitLeft, symMon_map_id_app]
  · -- Right unitality
    intro x
    have h0eq : (M.map (zeroMap 1 0)).app α x = (M.segInv 0).app α emptyFin0 := by
      apply symMon_eq_segInv M 0 α
      intro i; exact absurd i.isLt (Nat.not_lt_zero _)
    have hUR : (M.map unitRightMap).app α x =
        (M.segInv 2).app α (pairFin2 x ((extractUnit M).app α emptyFin0)) := by
      apply symMon_eq_segInv M 2 α
      intro i
      match i with
      | ⟨0, _⟩ =>
        rw [← symMon_map_comp_app, inertRho2_0_comp_unitRight, symMon_map_id_app]
        rfl
      | ⟨1, _⟩ =>
        rw [← symMon_map_comp_app, inertRho2_1_comp_unitRight, symMon_map_comp_app, h0eq]
        rfl
    change (M.map activeMul).app α ((M.segInv 2).app α (pairFin2 x ((extractUnit M).app α emptyFin0))) = x
    rw [← hUR, ← symMon_map_comp_app, activeMul_comp_unitRight, symMon_map_id_app]
  · -- Symmetry
    intro x y
    have hsw : (M.map swapMap).app α ((M.segInv 2).app α (pairFin2 x y)) =
        (M.segInv 2).app α (pairFin2 y x) := by
      apply symMon_eq_segInv M 2 α
      intro i
      match i with
      | ⟨0, _⟩ =>
        rw [← symMon_map_comp_app, inertRho2_0_comp_swap]
        exact M.seg_right_inv 2 α (pairFin2 x y) ⟨1, by omega⟩
      | ⟨1, _⟩ =>
        rw [← symMon_map_comp_app, inertRho2_1_comp_swap]
        exact M.seg_right_inv 2 α (pairFin2 x y) ⟨0, by omega⟩
    dsimp only [extractTensor, NFoldHom.comp]
    rw [← hsw, ← symMon_map_comp_app, activeMul_comp_swap]

/-! ## Section 3: Part 3 — Grothendieck Unstraightening, CoCartesian Lifts & Fiber Equivalence -/

private theorem base_obj0_eq {m k : Nat} {b : NerveFinStar k} (hb : b = constSimplex m k) :
    b.objs ⟨0, Nat.zero_lt_succ k⟩ = m := by
  subst hb; rfl

private theorem fiberOver_transport_d {n : Nat} (M : SymMonNFold n) (m k : Nat)
    (r : Fin n) (α : Fin n → Nat) (j : Nat) (i : Fin (j + 2))
    (b : NerveFinStar k) (hb : b = constSimplex m k)
    (v : (M.obj (b.objs ⟨0, Nat.zero_lt_succ k⟩)).obj (updateIdx α r (j + 1))) :
    (base_obj0_eq hb ▸
      ((M.obj (b.objs ⟨0, Nat.zero_lt_succ k⟩)).d r α j i v) : (M.obj m).obj (updateIdx α r j)) =
      (M.obj m).d r α j i (base_obj0_eq hb ▸ v) := by
  subst hb; rfl

private theorem fiberOver_transport_s {n : Nat} (M : SymMonNFold n) (m k : Nat)
    (r : Fin n) (α : Fin n → Nat) (j : Nat) (i : Fin (j + 1))
    (b : NerveFinStar k) (hb : b = constSimplex m k)
    (v : (M.obj (b.objs ⟨0, Nat.zero_lt_succ k⟩)).obj (updateIdx α r j)) :
    (base_obj0_eq hb ▸
      ((M.obj (b.objs ⟨0, Nat.zero_lt_succ k⟩)).s r α j i v) : (M.obj m).obj (updateIdx α r (j + 1))) =
      (M.obj m).s r α j i (base_obj0_eq hb ▸ v) := by
  subst hb; rfl

private def fiberOver_iso_obj {n : Nat} (M : SymMonNFold n) (m k : Nat) :
    NFoldIso (fiberOver M m k) (M.obj m) where
  toHom := {
    app := fun _ p => base_obj0_eq p.2 ▸ p.1.val
    comm_d := fun r α j i p => fiberOver_transport_d M m k r α j i p.1.base p.2 p.1.val
    comm_s := fun r α j i p => fiberOver_transport_s M m k r α j i p.1.base p.2 p.1.val
  }
  invHom := {
    app := fun _ x => ⟨{ base := constSimplex m k, val := x }, rfl⟩
    comm_d := fun _ _ _ _ _ => rfl
    comm_s := fun _ _ _ _ _ => rfl
  }
  left_inv := by
    apply nFoldHom_ext
    intro α p
    cases p with
    | mk u hu =>
      cases u with
      | mk b v =>
        dsimp only at hu
        subst hu
        rfl
  right_inv := by
    apply nFoldHom_ext
    intro α x
    rfl

private theorem part3_unstraighten :
    ∀ (n : Nat) (M : SymMonNFold n),
      (∀ (m k : Nat) (f : FinStarHom m k) (α : Fin n → Nat) (x : (M.obj m).obj α),
        ∃ e : UnstraightSimplex M 1 α, IsCoCartesianLift M f x e) ∧
      (∀ (m k : Nat), Nonempty (NFoldIso (fiberOver M m k) (M.obj m))) ∧
      (∀ (m k : Nat), Nonempty (NFoldIso (fiberOver M m k) (nFoldPow m (fiberOver M 1 k)))) := by
  intro n M
  refine ⟨?_, ?_, ?_⟩
  · intro m k f α x
    let e : UnstraightSimplex M 1 α := { base := edgeSimplex f, val := x }
    refine ⟨e, rfl, HEq.rfl, ?_⟩
    intro l g e' he'Base he'Val
    let e'' : UnstraightSimplex M 1 α := { base := edgeSimplex g, val := (M.map f).app α x }
    refine ⟨e'', ⟨rfl, HEq.rfl, ?_⟩, ?_⟩
    · cases e' with
      | mk b' v' =>
        dsimp only at he'Base he'Val
        subst he'Base
        cases eq_of_heq he'Val
        apply heq_of_eq
        exact (symMon_map_comp_app M g f α x).symm
    · intro e''' ⟨hBase''', hVal''', _⟩
      cases e''' with
      | mk b''' v''' =>
        dsimp only at hBase''' hVal'''
        subst hBase'''
        cases eq_of_heq hVal'''
        rfl
  · intro m k
    exact ⟨fiberOver_iso_obj M m k⟩
  · intro m k
    exact ⟨nFoldIso_comp
      (nFoldPow_iso m (nFoldIso_symm (fiberOver_iso_obj M 1 k)))
      (nFoldIso_comp (symMon_inertIso M m) (fiberOver_iso_obj M m k))⟩

/-! ## Section 4: Part 4 — Concrete Realization of Any Commutative Monoid -/

/-- The discrete (constant) `n`-fold simplicial set on a type `T`. -/
private def discreteNFold (n : Nat) (T : Type) : NFoldSimp n where
  obj := fun _ => T
  d := fun _ _ _ _ x => x
  s := fun _ _ _ _ x => x

private theorem edgeAt_discrete (T : Type) :
    ∀ (k j : Nat) (h : j < k) (x : T),
      edgeAt { obj := fun _ => T, d := fun _ _ y => y, s := fun _ _ y => y } k j h x = x
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | 1, 0, _, _ => rfl
  | k + 2, 0, _, x => edgeAt_discrete T (k + 1) 0 (Nat.zero_lt_succ k) x
  | k + 2, j + 1, h, x => edgeAt_discrete T (k + 1) j (Nat.lt_of_succ_lt_succ h) x

private theorem spine_discrete_const (T : Type) (k : Nat)
    (sp : Spine { obj := fun _ => T, d := fun _ _ y => y, s := fun _ _ y => y } k) :
    ∀ (j : Nat) (hj : j < k) (h0 : 0 < k), sp.edges ⟨0, h0⟩ = sp.edges ⟨j, hj⟩
  | 0, _, _ => rfl
  | j + 1, hj, h0 =>
    (spine_discrete_const T k sp j (Nat.lt_trans (Nat.lt_succ_self j) hj) h0).trans
      (sp.match_vert j hj)

private theorem discreteNFold_isSegal (n : Nat) (T : Type) : IsNFoldSegal (discreteNFold n T) := by
  intro r α k hk
  refine ⟨fun sp => sp.edges ⟨0, hk⟩, ?_, ?_⟩
  · intro sp j
    dsimp only [nFoldSlice, discreteNFold]
    rw [edgeAt_discrete T k j.val j.isLt]
    exact spine_discrete_const T k sp j.val j.isLt hk
  · intro x y hxy
    exact (edgeAt_discrete T k 0 hk x).symm.trans ((hxy ⟨0, hk⟩).trans (edgeAt_discrete T k 0 hk y))

private theorem discreteNFold_isComplete (n : Nat) (T : Type) :
    IsNFoldComplete (discreteNFold n T) := by
  intro r α f _
  exact ⟨f, rfl⟩

/-- Product of `xs j` over all `j < bound` (with `bound ≤ m`) such that `f (some j) = some i`. -/
private def fiberProd (A : CommMonoidData) {m k : Nat} (f : FinStarHom m k) (i : Fin k) :
    ∀ (bound : Nat), bound ≤ m → (Fin m → A.carrier) → A.carrier
  | 0, _, _ => A.one
  | b + 1, hb, xs =>
    let rest := fiberProd A f i b (Nat.le_of_succ_le hb) xs
    match f.toFun (some ⟨b, hb⟩) with
    | none => rest
    | some j => if j.val = i.val then A.mul rest (xs ⟨b, hb⟩) else rest

/-- Pushforward of a tuple `xs : Fin m → A.carrier` along `f : FinStarHom m k`. -/
private def finStarAction (A : CommMonoidData) {m k : Nat} (f : FinStarHom m k)
    (xs : Fin m → A.carrier) : Fin k → A.carrier :=
  fun i => fiberProd A f i m (Nat.le_refl m) xs

private theorem fiberProd_congr_val (A : CommMonoidData) {m k : Nat} (f : FinStarHom m k) (i : Fin k)
    (b : Nat) (hb : b ≤ m) (xs ys : Fin m → A.carrier)
    (h : ∀ (j : Nat) (hj : j < b), xs ⟨j, Nat.lt_of_lt_of_le hj hb⟩ = ys ⟨j, Nat.lt_of_lt_of_le hj hb⟩) :
    fiberProd A f i b hb xs = fiberProd A f i b hb ys := by
  induction b with
  | zero => rfl
  | succ b' ih =>
    dsimp only [fiberProd]
    rw [ih (Nat.le_of_succ_le hb) (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self b'))),
        h b' (Nat.lt_succ_self b')]

/-- Updating a single coordinate `idx` of a tuple `xs` by multiplying with `a`. -/
private def mulAt (A : CommMonoidData) {m : Nat} (idx : Fin m) (a : A.carrier)
    (xs : Fin m → A.carrier) : Fin m → A.carrier :=
  fun j => if j.val = idx.val then A.mul (xs j) a else xs j

private theorem fiberProd_mulAt_above (A : CommMonoidData) {m k : Nat} (f : FinStarHom m k) (i : Fin k)
    (idx : Fin m) (a : A.carrier) (xs : Fin m → A.carrier)
    (b : Nat) (hb : b ≤ m) (hidx : b ≤ idx.val) :
    fiberProd A f i b hb (mulAt A idx a xs) = fiberProd A f i b hb xs := by
  apply fiberProd_congr_val
  intro j hj
  dsimp only [mulAt]
  have hne : j ≠ idx.val := Nat.ne_of_lt (Nat.lt_of_lt_of_le hj hidx)
  rw [if_neg hne]

private theorem fiberProd_mulAt (A : CommMonoidData) {m k : Nat} (f : FinStarHom m k) (i : Fin k)
    (idx : Fin m) (a : A.carrier) (xs : Fin m → A.carrier)
    (b : Nat) (hb : b ≤ m) (hidx : idx.val < b) :
    fiberProd A f i b hb (mulAt A idx a xs) =
      match f.toFun (some idx) with
      | none => fiberProd A f i b hb xs
      | some j => if j.val = i.val then A.mul (fiberProd A f i b hb xs) a else fiberProd A f i b hb xs := by
  induction b with
  | zero => exact absurd hidx (Nat.not_lt_zero _)
  | succ b' ih =>
    cases Nat.lt_or_eq_of_le (Nat.le_of_succ_le_succ hidx) with
    | inl hlt =>
      have hne : b' ≠ idx.val := Nat.ne_of_gt hlt
      dsimp only [fiberProd]
      rw [ih (Nat.le_of_succ_le hb) hlt]
      have hxb : mulAt A idx a xs ⟨b', hb⟩ = xs ⟨b', hb⟩ := by
        dsimp only [mulAt]; exact if_neg hne
      rw [hxb]
      cases hf : f.toFun (some idx) with
      | none => rfl
      | some j =>
        dsimp only
        cases Nat.decEq j.val i.val with
        | isFalse hjne =>
          rw [if_neg hjne, if_neg hjne]
        | isTrue hjeq =>
          rw [if_pos hjeq, if_pos hjeq]
          cases hfb : f.toFun (some ⟨b', hb⟩) with
          | none => rfl
          | some j' =>
            dsimp only
            cases Nat.decEq j'.val i.val with
            | isFalse hj'ne => rw [if_neg hj'ne, if_neg hj'ne]
            | isTrue hj'eq =>
              rw [if_pos hj'eq, if_pos hj'eq]
              rw [A.mul_assoc, A.mul_comm a (xs ⟨b', hb⟩), ← A.mul_assoc]
    | inr heq =>
      have hidxEq : (⟨b', hb⟩ : Fin m) = idx := Fin.ext heq.symm
      dsimp only [fiberProd]
      rw [fiberProd_mulAt_above A f i idx a xs b' (Nat.le_of_succ_le hb) (Nat.le_of_eq heq.symm)]
      rw [hidxEq]
      have hxi : mulAt A idx a xs idx = A.mul (xs idx) a := by
        dsimp only [mulAt]; exact if_pos rfl
      rw [hxi]
      cases hf : f.toFun (some idx) with
      | none => rfl
      | some j =>
        dsimp only
        cases Nat.decEq j.val i.val with
        | isFalse hjne => rw [if_neg hjne, if_neg hjne, if_neg hjne]
        | isTrue hjeq =>
          rw [if_pos hjeq, if_pos hjeq, if_pos hjeq]
          exact (A.mul_assoc _ _ _).symm

private theorem fiberProd_one (A : CommMonoidData) {m k : Nat} (f : FinStarHom m k) (i : Fin k)
    (b : Nat) (hb : b ≤ m) :
    fiberProd A f i b hb (fun _ => A.one) = A.one := by
  induction b with
  | zero => rfl
  | succ b' ih =>
    dsimp only [fiberProd]
    rw [ih (Nat.le_of_succ_le hb)]
    cases f.toFun (some ⟨b', hb⟩) with
    | none => rfl
    | some j =>
      dsimp only
      cases Nat.decEq j.val i.val with
      | isFalse hne => rw [if_neg hne]
      | isTrue heq => rw [if_pos heq, A.one_mul]

/-- Partial pushforward along `f : FinStarHom m k` using only indices `< b`. -/
private def partialAction (A : CommMonoidData) {m k : Nat} (f : FinStarHom m k)
    (b : Nat) (hb : b ≤ m) (xs : Fin m → A.carrier) : Fin k → A.carrier :=
  fun j => fiberProd A f j b hb xs

private theorem fiberProd_comp_partial (A : CommMonoidData) {l m k : Nat}
    (g : FinStarHom m k) (f : FinStarHom l m) (i : Fin k) (xs : Fin l → A.carrier) :
    ∀ (b : Nat) (hb : b ≤ l),
      fiberProd A (FinStarHom.comp g f) i b hb xs =
        fiberProd A g i m (Nat.le_refl m) (partialAction A f b hb xs)
  | 0, hb => (fiberProd_one A g i m (Nat.le_refl m)).symm
  | b' + 1, hb => by
    have ih := fiberProd_comp_partial A g f i xs b' (Nat.le_of_succ_le hb)
    have hstep :
        partialAction A f (b' + 1) hb xs =
          match f.toFun (some ⟨b', hb⟩) with
          | none => partialAction A f b' (Nat.le_of_succ_le hb) xs
          | some j => mulAt A j (xs ⟨b', hb⟩) (partialAction A f b' (Nat.le_of_succ_le hb) xs) := by
      cases hf : f.toFun (some ⟨b', hb⟩) with
      | none =>
        funext r
        dsimp only [partialAction, fiberProd]
        rw [hf]
      | some j =>
        funext r
        dsimp only [partialAction, fiberProd, mulAt]
        rw [hf]
        dsimp only
        cases Nat.decEq r.val j.val with
        | isFalse hne =>
          rw [if_neg hne, if_neg (fun h => hne h.symm)]
        | isTrue heq =>
          rw [if_pos heq, if_pos heq.symm]
    rw [hstep]
    dsimp only [fiberProd]
    rw [ih]
    dsimp only [FinStarHom.comp]
    cases hf : f.toFun (some ⟨b', hb⟩) with
    | none => rw [g.map_none]
    | some j =>
      rw [fiberProd_mulAt A g i j (xs ⟨b', hb⟩) (partialAction A f b' (Nat.le_of_succ_le hb) xs) m (Nat.le_refl m) j.isLt]

private theorem finStarAction_comp (A : CommMonoidData) {l m k : Nat}
    (g : FinStarHom m k) (f : FinStarHom l m) (xs : Fin l → A.carrier) :
    finStarAction A (FinStarHom.comp g f) xs = finStarAction A g (finStarAction A f xs) := by
  funext i
  exact fiberProd_comp_partial A g f i xs l (Nat.le_refl l)

private theorem fiberProd_id_below (A : CommMonoidData) (m : Nat) (i : Fin m)
    (xs : Fin m → A.carrier) (b : Nat) (hb : b ≤ m) (hbi : b ≤ i.val) :
    fiberProd A (FinStarHom.id m) i b hb xs = A.one := by
  induction b with
  | zero => rfl
  | succ b' ih =>
    dsimp only [fiberProd]
    rw [ih (Nat.le_of_succ_le hb) (Nat.le_of_succ_le hbi)]
    dsimp only [FinStarHom.id]
    rw [if_neg (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self b') hbi))]

private theorem fiberProd_id_ge (A : CommMonoidData) (m : Nat) (i : Fin m)
    (xs : Fin m → A.carrier) (b : Nat) (hb : b ≤ m) (hib : i.val < b) :
    fiberProd A (FinStarHom.id m) i b hb xs = xs i := by
  induction b with
  | zero => exact absurd hib (Nat.not_lt_zero _)
  | succ b' ih =>
    dsimp only [fiberProd]
    cases Nat.lt_or_eq_of_le (Nat.le_of_succ_le_succ hib) with
    | inl hlt =>
      rw [ih (Nat.le_of_succ_le hb) hlt]
      dsimp only [FinStarHom.id]
      rw [if_neg (Nat.ne_of_gt hlt)]
    | inr heq =>
      rw [fiberProd_id_below A m i xs b' (Nat.le_of_succ_le hb) (Nat.le_of_eq heq.symm)]
      dsimp only [FinStarHom.id]
      rw [if_pos heq.symm, A.one_mul]
      have hfin : (⟨b', hb⟩ : Fin m) = i := Fin.ext heq.symm
      rw [hfin]

private theorem finStarAction_id (A : CommMonoidData) (m : Nat) (xs : Fin m → A.carrier) :
    finStarAction A (FinStarHom.id m) xs = xs := by
  funext i
  exact fiberProd_id_ge A m i xs m (Nat.le_refl m) i.isLt

private theorem fiberProd_inertRho_below (A : CommMonoidData) (m : Nat) (i : Fin m)
    (xs : Fin m → A.carrier) (b : Nat) (hb : b ≤ m) (hbi : b ≤ i.val) :
    fiberProd A (inertRho m i) ⟨0, Nat.zero_lt_one⟩ b hb xs = A.one := by
  induction b with
  | zero => rfl
  | succ b' ih =>
    dsimp only [fiberProd]
    rw [ih (Nat.le_of_succ_le hb) (Nat.le_of_succ_le hbi)]
    dsimp only [inertRho]
    rw [if_neg (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self b') hbi))]

private theorem fiberProd_inertRho_ge (A : CommMonoidData) (m : Nat) (i : Fin m)
    (xs : Fin m → A.carrier) (b : Nat) (hb : b ≤ m) (hib : i.val < b) :
    fiberProd A (inertRho m i) ⟨0, Nat.zero_lt_one⟩ b hb xs = xs i := by
  induction b with
  | zero => exact absurd hib (Nat.not_lt_zero _)
  | succ b' ih =>
    dsimp only [fiberProd]
    cases Nat.lt_or_eq_of_le (Nat.le_of_succ_le_succ hib) with
    | inl hlt =>
      rw [ih (Nat.le_of_succ_le hb) hlt]
      dsimp only [inertRho]
      rw [if_neg (Nat.ne_of_gt hlt)]
    | inr heq =>
      rw [fiberProd_inertRho_below A m i xs b' (Nat.le_of_succ_le hb) (Nat.le_of_eq heq.symm)]
      dsimp only [inertRho]
      rw [if_pos heq.symm]
      dsimp only
      rw [if_pos rfl, A.one_mul]
      have hfin : (⟨b', hb⟩ : Fin m) = i := Fin.ext heq.symm
      rw [hfin]

private theorem finStarAction_inertRho (A : CommMonoidData) (m : Nat) (i : Fin m)
    (xs : Fin m → A.carrier) :
    finStarAction A (inertRho m i) xs ⟨0, Nat.zero_lt_one⟩ = xs i :=
  fiberProd_inertRho_ge A m i xs m (Nat.le_refl m) i.isLt

private def commMonSymMon (n : Nat) (A : CommMonoidData) : SymMonNFold n where
  obj := fun m => discreteNFold n (Fin m → A.carrier)
  map := fun f => {
    app := fun _ xs => finStarAction A f xs
    comm_d := fun _ _ _ _ _ => rfl
    comm_s := fun _ _ _ _ _ => rfl
  }
  map_id := fun m => by
    apply nFoldHom_ext
    intro _ xs
    exact finStarAction_id A m xs
  map_comp := fun g f => by
    apply nFoldHom_ext
    intro _ xs
    exact finStarAction_comp A g f xs
  isSegal := fun m => discreteNFold_isSegal n (Fin m → A.carrier)
  segInv := fun m => {
    app := fun _ xs i => xs i ⟨0, Nat.zero_lt_one⟩
    comm_d := fun _ _ _ _ _ => rfl
    comm_s := fun _ _ _ _ _ => rfl
  }
  seg_left_inv := fun m _ xs => by
    funext i
    exact finStarAction_inertRho A m i xs
  seg_right_inv := fun m _ xs i => by
    funext j
    match j with
    | ⟨0, _⟩ => exact finStarAction_inertRho A m i (fun k => xs k ⟨0, Nat.zero_lt_one⟩)

private theorem part4_comm_monoid_realization :
    ∀ (n : Nat) (A : CommMonoidData),
      ∃ (M : SymMonNFold n) (φ : TypeIso ((M.obj 1).obj (fun _ => 0)) A.carrier),
        (∀ m : Nat, IsNFoldComplete (M.obj m)) ∧
        (∀ x y : (M.obj 1).obj (fun _ => 0),
          φ.toFun ((extractTensor M).app (fun _ => 0) (pairFin2 x y)) =
            A.mul (φ.toFun x) (φ.toFun y)) ∧
        (φ.toFun ((extractUnit M).app (fun _ => 0) emptyFin0) = A.one) := by
  intro n A
  let M := commMonSymMon n A
  let φ : TypeIso ((M.obj 1).obj (fun _ => 0)) A.carrier := {
    toFun := fun f => f ⟨0, Nat.zero_lt_one⟩
    invFun := fun a _ => a
    left_inv := fun f => by
      funext j
      match j with
      | ⟨0, _⟩ => rfl
    right_inv := fun _ => rfl
  }
  refine ⟨M, φ, fun m => discreteNFold_isComplete n (Fin m → A.carrier), ?_, ?_⟩
  · intro x y
    dsimp only [φ, M, commMonSymMon, extractTensor, NFoldHom.comp, finStarAction, fiberProd,
      activeMul, pairFin2]
    rw [if_pos rfl, if_pos rfl, A.one_mul]
  · rfl

end OMA.P_mo_109147

/-- Main solution theorem proving `OMA.S_mo_109147.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_109147.main :=
  ⟨OMA.P_mo_109147.part1_finstar_coherence,
   OMA.P_mo_109147.part2_symmon_operations,
   OMA.P_mo_109147.part3_unstraighten,
   OMA.P_mo_109147.part4_comm_monoid_realization⟩
