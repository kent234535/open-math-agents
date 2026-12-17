/-
Copyright 2026 Open Math Agents Authors. All rights reserved.
Licensed under the Apache License, Version 2.0.
-/

import OMAStatements.S_mo_263852

open OMA.S_mo_263852

namespace OMA.S_mo_263852.Proof

/-! ### Reusable Additive Bijection Combinators -/

private def addBijectionComp {A B C : Type}
    {addA : A → A → A} {addB : B → B → B} {addC : C → C → C}
    (f : AddBijection A B addA addB) (g : AddBijection B C addB addC) :
    AddBijection A C addA addC where
  toFun a := g.toFun (f.toFun a)
  invFun c := f.invFun (g.invFun c)
  left_inv a := by rw [g.left_inv, f.left_inv]
  right_inv c := by rw [f.right_inv, g.right_inv]
  map_add x y := by rw [f.map_add, g.map_add]

private def addBijectionTuple {e0 : Nat} {A B : Type}
    {addA : A → A → A} {addB : B → B → B}
    (f : AddBijection A B addA addB) :
    AddBijection (Fin e0 → A) (Fin e0 → B)
      (fun u v ν => addA (u ν) (v ν))
      (fun u v ν => addB (u ν) (v ν)) where
  toFun u ν := f.toFun (u ν)
  invFun v ν := f.invFun (v ν)
  left_inv u := by funext ν; exact f.left_inv (u ν)
  right_inv v := by funext ν; exact f.right_inv (v ν)
  map_add x y := by funext ν; exact f.map_add (x ν) (y ν)

private def finAppendBijection {a b : Nat} {G : Type} [AddCommGroup G] :
    AddBijection ((Fin a → G) × (Fin b → G)) (Fin (a + b) → G)
      (fun p q => (vecFunAdd p.1 q.1, vecFunAdd p.2 q.2)) vecFunAdd where
  toFun p k :=
    if hk : k.1 < a then p.1 ⟨k.1, hk⟩ else p.2 ⟨k.1 - a, by omega⟩
  invFun w :=
    (fun i => w ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right a b)⟩,
     fun j => w ⟨a + j.1, Nat.add_lt_add_left j.2 a⟩)
  left_inv p := by
    apply Prod.ext
    · funext i
      dsimp only
      rw [dif_pos i.2]
    · funext j
      dsimp only
      rw [dif_neg (by omega)]
      exact congrArg p.2 (Fin.ext (by dsimp only; omega))
  right_inv w := by
    funext k
    dsimp only
    by_cases hk : k.1 < a
    · rw [dif_pos hk]
    · rw [dif_neg hk]
      congr 1
      apply Fin.ext
      dsimp only
      omega
  map_add p q := by
    funext k
    dsimp only [vecFunAdd]
    split <;> rfl

private def finProdBijection (a : Nat) : ∀ (b : Nat) (G : Type) [AddCommGroup G],
    AddBijection (Fin a → Fin b → G) (Fin (a * b) → G)
      (fun f g i j => f i j + g i j) vecFunAdd
  | 0, G, _ =>
    { toFun := fun _ k => Fin.elim0 (k.cast (Nat.mul_zero a))
      invFun := fun _ _ j => Fin.elim0 j
      left_inv := fun f => by funext i j; exact Fin.elim0 j
      right_inv := fun w => by funext k; exact Fin.elim0 (k.cast (Nat.mul_zero a))
      map_add := fun _ _ => by funext k; exact Fin.elim0 (k.cast (Nat.mul_zero a)) }
  | b + 1, G, _ =>
    { toFun := fun f k =>
        f ⟨k.1 / (b + 1), Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (Nat.mul_comm a (b + 1)))⟩
          ⟨k.1 % (b + 1), Nat.mod_lt k.1 (Nat.succ_pos b)⟩
      invFun := fun w i j =>
        w ⟨i.1 * (b + 1) + j.1, by
          have h1 : i.1 + 1 ≤ a := i.2
          have h2 : (i.1 + 1) * (b + 1) ≤ a * (b + 1) := Nat.mul_le_mul_right (b + 1) h1
          have h3 : i.1 * (b + 1) + (b + 1) = (i.1 + 1) * (b + 1) := by
            rw [Nat.add_mul, Nat.one_mul]
          have hj : j.1 < b + 1 := j.2
          omega⟩
      left_inv := fun f => by
        funext i j
        dsimp only
        have hdiv : (i.1 * (b + 1) + j.1) / (b + 1) = i.1 := by
          rw [Nat.mul_comm i.1 (b + 1), Nat.mul_add_div (Nat.succ_pos b),
              Nat.div_eq_of_lt j.2, Nat.add_zero]
        have hmod : (i.1 * (b + 1) + j.1) % (b + 1) = j.1 := by
          rw [Nat.mul_comm i.1 (b + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
        congr 1
        · exact Fin.ext hdiv
        · exact Fin.ext hmod
      right_inv := fun w => by
        funext k
        dsimp only
        congr 1
        apply Fin.ext
        dsimp only
        rw [Nat.mul_comm (k.1 / (b + 1)) (b + 1)]
        exact Nat.div_add_mod k.1 (b + 1)
      map_add := fun _ _ => by funext k; rfl }

private def finCastBijection {m n : Nat} (h : m = n) {G : Type} [AddCommGroup G] :
    AddBijection (Fin m → G) (Fin n → G) vecFunAdd vecFunAdd where
  toFun u k := u (k.cast h.symm)
  invFun v k := v (k.cast h)
  left_inv u := by funext k; rfl
  right_inv v := by funext k; rfl
  map_add _ _ := by funext k; rfl

/-! ### Part 1: Type I & Type II Tangent Space (`SymTuple`) -/

private abbrev SymMat (m : Nat) (G : Type) : Type :=
  { A : Fin m → Fin m → G // ∀ i j, A i j = A j i }

private def symMatAdd {m : Nat} {G : Type} [AddCommGroup G]
    (A B : SymMat m G) : SymMat m G :=
  ⟨fun i j => A.1 i j + B.1 i j, fun i j => by dsimp only; rw [A.2 i j, B.2 i j]⟩

private theorem tri_succ (m : Nat) :
    (m + 1) * (m + 2) / 2 = m * (m + 1) / 2 + (m + 1) := by
  have h : (m + 1) * (m + 2) = m * (m + 1) + (m + 1) * 2 := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
  rw [h, Nat.add_mul_div_right _ _ (by omega)]

private def symMatBijection : ∀ (m : Nat) (G : Type) [AddCommGroup G],
    AddBijection (SymMat m G) (Fin (m * (m + 1) / 2) → G) symMatAdd vecFunAdd
  | 0, G, _ =>
    { toFun := fun _ k => Fin.elim0 k
      invFun := fun _ => ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
      left_inv := fun A => by apply Subtype.ext; funext i; exact Fin.elim0 i
      right_inv := fun w => by funext k; exact Fin.elim0 k
      map_add := fun _ _ => by funext k; exact Fin.elim0 k }
  | m + 1, G, _ =>
    let ih := symMatBijection m G
    let step : AddBijection (SymMat (m + 1) G)
        ((Fin (m * (m + 1) / 2) → G) × (Fin (m + 1) → G))
        symMatAdd (fun p q => (vecFunAdd p.1 q.1, vecFunAdd p.2 q.2)) :=
      { toFun := fun A =>
          (ih.toFun ⟨fun i j => A.1 ⟨i.1, Nat.lt_succ_of_lt i.2⟩ ⟨j.1, Nat.lt_succ_of_lt j.2⟩,
            fun i j => A.2 _ _⟩,
           fun i => A.1 i ⟨m, Nat.lt_succ_self m⟩)
        invFun := fun p =>
          let B := ih.invFun p.1
          ⟨fun i j =>
            if hi : i.1 < m then
              if hj : j.1 < m then B.1 ⟨i.1, hi⟩ ⟨j.1, hj⟩ else p.2 i
            else p.2 j,
           fun i j => by
            dsimp only
            by_cases hi : i.1 < m
            · by_cases hj : j.1 < m
              · rw [dif_pos hi, dif_pos hj, dif_pos hj, dif_pos hi]
                exact B.2 ⟨i.1, hi⟩ ⟨j.1, hj⟩
              · rw [dif_pos hi, dif_neg hj, dif_neg hj]
            · by_cases hj : j.1 < m
              · rw [dif_neg hi, dif_pos hj, dif_neg hi]
              · rw [dif_neg hi, dif_neg hj]
                have hij : i = j := Fin.ext (by omega)
                rw [hij]⟩
        left_inv := fun A => by
          apply Subtype.ext
          funext i j
          dsimp only
          rw [ih.left_inv]
          by_cases hi : i.1 < m
          · by_cases hj : j.1 < m
            · rw [dif_pos hi, dif_pos hj]
            · rw [dif_pos hi, dif_neg hj]
              have hjeq : j = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp only; omega)
              rw [hjeq]
          · rw [dif_neg hi]
            have hieq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp only; omega)
            rw [hieq, A.2]
        right_inv := fun p => by
          apply Prod.ext
          · have hsub : (⟨fun i j =>
                if hi : i.1 < m then
                  if hj : j.1 < m then (ih.invFun p.1).1 ⟨i.1, hi⟩ ⟨j.1, hj⟩ else p.2 ⟨i.1, Nat.lt_succ_of_lt i.2⟩
                else p.2 ⟨j.1, Nat.lt_succ_of_lt j.2⟩,
                fun i j => by
                  dsimp only
                  rw [dif_pos i.2, dif_pos j.2, dif_pos j.2, dif_pos i.2]
                  exact (ih.invFun p.1).2 i j⟩ : SymMat m G) = ih.invFun p.1 := by
              apply Subtype.ext
              funext i j
              dsimp only
              rw [dif_pos i.2, dif_pos j.2]
            dsimp only
            rw [hsub, ih.right_inv]
          · funext i
            dsimp only
            by_cases hi : i.1 < m
            · rw [dif_pos hi, dif_neg (Nat.lt_irrefl m)]
            · rw [dif_neg hi]
              have hieq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp only; omega)
              rw [hieq]
        map_add := fun A B => by
          apply Prod.ext
          · exact ih.map_add
              ⟨fun i j => A.1 ⟨i.1, Nat.lt_succ_of_lt i.2⟩ ⟨j.1, Nat.lt_succ_of_lt j.2⟩,
               fun i j => A.2 _ _⟩
              ⟨fun i j => B.1 ⟨i.1, Nat.lt_succ_of_lt i.2⟩ ⟨j.1, Nat.lt_succ_of_lt j.2⟩,
               fun i j => B.2 _ _⟩
          · funext i; rfl }
    addBijectionComp (addBijectionComp step finAppendBijection)
      (finCastBijection (tri_succ m).symm)

private def symTupleToFinFun (e0 m : Nat) (G : Type) [AddCommGroup G] :
    AddBijection (SymTuple e0 m G) (Fin e0 → SymMat m G)
      symTupleAdd (fun u v ν => symMatAdd (u ν) (v ν)) where
  toFun A ν := ⟨A.1 ν, A.2 ν⟩
  invFun f := ⟨fun ν => (f ν).1, fun ν => (f ν).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add _ _ := rfl

private theorem part1_sym_bijection (e0 m : Nat) (G : Type) [AddCommGroup G] :
    Nonempty (AddBijection (SymTuple e0 m G) (Fin (e0 * (m * (m + 1) / 2)) → G)
      symTupleAdd vecFunAdd) :=
  ⟨addBijectionComp
    (addBijectionComp (symTupleToFinFun e0 m G) (addBijectionTuple (symMatBijection m G)))
    (finProdBijection e0 (m * (m + 1) / 2) G)⟩

/-! ### Part 2: Type III Tangent Space (`SkewTuple`) -/

private abbrev SkewMat (m : Nat) (G : Type) [AddCommGroup G] : Type :=
  { A : Fin m → Fin m → G // (∀ i j, A i j = -(A j i)) ∧ (∀ i, A i i = 0) }

private def skewMatAdd {m : Nat} {G : Type} [AddCommGroup G]
    (A B : SkewMat m G) : SkewMat m G :=
  ⟨fun i j => A.1 i j + B.1 i j,
   ⟨fun i j => by dsimp only; rw [A.2.1 i j, B.2.1 i j, neg_add_rev, add_comm],
    fun i => by dsimp only; rw [A.2.2 i, B.2.2 i, add_zero]⟩⟩

private theorem strict_tri_succ (m : Nat) :
    (m + 1) * m / 2 = m * (m - 1) / 2 + m := by
  cases m with
  | zero => rfl
  | succ k =>
    have h : (k + 2) * (k + 1) = (k + 1) * k + (k + 1) * 2 := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    simpa [Nat.succ_sub_one] using
      (by rw [h, Nat.add_mul_div_right _ _ (by omega)] : (k + 2) * (k + 1) / 2 = (k + 1) * k / 2 + (k + 1))

private def skewMatBijection : ∀ (m : Nat) (G : Type) [AddCommGroup G],
    AddBijection (SkewMat m G) (Fin (m * (m - 1) / 2) → G) skewMatAdd vecFunAdd
  | 0, G, _ =>
    { toFun := fun _ k => Fin.elim0 k
      invFun := fun _ => ⟨fun i => Fin.elim0 i, ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩
      left_inv := fun A => by apply Subtype.ext; funext i; exact Fin.elim0 i
      right_inv := fun w => by funext k; exact Fin.elim0 k
      map_add := fun _ _ => by funext k; exact Fin.elim0 k }
  | m + 1, G, _ =>
    let ih := skewMatBijection m G
    let step : AddBijection (SkewMat (m + 1) G)
        ((Fin (m * (m - 1) / 2) → G) × (Fin m → G))
        skewMatAdd (fun p q => (vecFunAdd p.1 q.1, vecFunAdd p.2 q.2)) :=
      { toFun := fun A =>
          (ih.toFun ⟨fun i j => A.1 ⟨i.1, Nat.lt_succ_of_lt i.2⟩ ⟨j.1, Nat.lt_succ_of_lt j.2⟩,
            ⟨fun i j => A.2.1 _ _, fun i => A.2.2 _⟩⟩,
           fun i => A.1 ⟨i.1, Nat.lt_succ_of_lt i.2⟩ ⟨m, Nat.lt_succ_self m⟩)
        invFun := fun p =>
          let B := ih.invFun p.1
          ⟨fun i j =>
            if hi : i.1 < m then
              if hj : j.1 < m then B.1 ⟨i.1, hi⟩ ⟨j.1, hj⟩ else p.2 ⟨i.1, hi⟩
            else
              if hj : j.1 < m then -(p.2 ⟨j.1, hj⟩) else 0,
           ⟨fun i j => by
              dsimp only
              by_cases hi : i.1 < m
              · by_cases hj : j.1 < m
                · rw [dif_pos hi, dif_pos hj, dif_pos hj, dif_pos hi]
                  exact B.2.1 ⟨i.1, hi⟩ ⟨j.1, hj⟩
                · rw [dif_pos hi, dif_neg hj, dif_neg hj, dif_pos hi, neg_neg]
              · by_cases hj : j.1 < m
                · rw [dif_neg hi, dif_pos hj, dif_pos hj, dif_neg hi]
                · rw [dif_neg hi, dif_neg hj, dif_neg hj, dif_neg hi]
                  have h0 : -(0 : G) = 0 := by
                    have h := neg_add_cancel (0 : G)
                    rwa [add_zero] at h
                  exact h0.symm,
            fun i => by
              dsimp only
              by_cases hi : i.1 < m
              · rw [dif_pos hi, dif_pos hi]
                exact B.2.2 ⟨i.1, hi⟩
              · rw [dif_neg hi, dif_neg hi]⟩⟩
        left_inv := fun A => by
          apply Subtype.ext
          funext i j
          dsimp only
          rw [ih.left_inv]
          by_cases hi : i.1 < m
          · by_cases hj : j.1 < m
            · rw [dif_pos hi, dif_pos hj]
            · rw [dif_pos hi, dif_neg hj]
              have hjeq : j = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp only; omega)
              rw [hjeq]
          · by_cases hj : j.1 < m
            · rw [dif_neg hi, dif_pos hj]
              have hieq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp only; omega)
              have hjeq : (⟨j.1, Nat.lt_succ_of_lt hj⟩ : Fin (m + 1)) = j := Fin.ext rfl
              rw [hjeq, hieq, A.2.1, neg_neg]
            · rw [dif_neg hi, dif_neg hj]
              have hieq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp only; omega)
              have hjeq : j = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp only; omega)
              rw [hieq, hjeq, A.2.2]
        right_inv := fun p => by
          apply Prod.ext
          · have hsub : (⟨fun i j =>
                if hi : i.1 < m then
                  if hj : j.1 < m then (ih.invFun p.1).1 ⟨i.1, hi⟩ ⟨j.1, hj⟩ else p.2 ⟨i.1, hi⟩
                else
                  if hj : j.1 < m then -(p.2 ⟨j.1, hj⟩) else 0,
                ⟨fun i j => by
                  dsimp only
                  rw [dif_pos i.2, dif_pos j.2, dif_pos j.2, dif_pos i.2]
                  exact (ih.invFun p.1).2.1 i j,
                 fun i => by
                  dsimp only
                  rw [dif_pos i.2, dif_pos i.2]
                  exact (ih.invFun p.1).2.2 i⟩⟩ : SkewMat m G) = ih.invFun p.1 := by
              apply Subtype.ext
              funext i j
              dsimp only
              rw [dif_pos i.2, dif_pos j.2]
            dsimp only
            rw [hsub, ih.right_inv]
          · funext i
            dsimp only
            rw [dif_pos i.2, dif_neg (Nat.lt_irrefl m)]
        map_add := fun A B => by
          apply Prod.ext
          · exact ih.map_add
              ⟨fun i j => A.1 ⟨i.1, Nat.lt_succ_of_lt i.2⟩ ⟨j.1, Nat.lt_succ_of_lt j.2⟩,
               ⟨fun i j => A.2.1 _ _, fun i => A.2.2 _⟩⟩
              ⟨fun i j => B.1 ⟨i.1, Nat.lt_succ_of_lt i.2⟩ ⟨j.1, Nat.lt_succ_of_lt j.2⟩,
               ⟨fun i j => B.2.1 _ _, fun i => B.2.2 _⟩⟩
          · funext i; rfl }
    addBijectionComp (addBijectionComp step finAppendBijection)
      (finCastBijection (strict_tri_succ m).symm)

private def skewTupleToFinFun (e0 m : Nat) (G : Type) [AddCommGroup G] :
    AddBijection (SkewTuple e0 m G) (Fin e0 → SkewMat m G)
      skewTupleAdd (fun u v ν => skewMatAdd (u ν) (v ν)) where
  toFun A ν := ⟨A.1 ν, ⟨A.2.1 ν, A.2.2 ν⟩⟩
  invFun f := ⟨fun ν => (f ν).1, ⟨fun ν => (f ν).2.1, fun ν => (f ν).2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add _ _ := rfl

private theorem part2_skew_bijection (e0 m : Nat) (G : Type) [AddCommGroup G] :
    Nonempty (AddBijection (SkewTuple e0 m G) (Fin (e0 * (m * (m - 1) / 2)) → G)
      skewTupleAdd vecFunAdd) :=
  ⟨addBijectionComp
    (addBijectionComp (skewTupleToFinFun e0 m G) (addBijectionTuple (skewMatBijection m G)))
    (finProdBijection e0 (m * (m - 1) / 2) G)⟩

/-! ### Part 3: Type IV Tangent Space (`RectTuple`) -/

private def rectTupleBijection : ∀ (e0 : Nat) (r s : Fin e0 → Nat) (G : Type) [AddCommGroup G],
    AddBijection (RectTuple e0 r s G) (Fin (sumFin e0 (fun ν => r ν * s ν)) → G)
      rectTupleAdd vecFunAdd
  | 0, _, _, G, _ =>
    { toFun := fun _ k => Fin.elim0 k
      invFun := fun _ ν => Fin.elim0 ν
      left_inv := fun A => by funext ν; exact Fin.elim0 ν
      right_inv := fun w => by funext k; exact Fin.elim0 k
      map_add := fun _ _ => by funext k; exact Fin.elim0 k }
  | e0 + 1, r, s, G, _ =>
    let rInit : Fin e0 → Nat := fun ν => r ⟨ν.1, Nat.lt_succ_of_lt ν.2⟩
    let sInit : Fin e0 → Nat := fun ν => s ⟨ν.1, Nat.lt_succ_of_lt ν.2⟩
    let ih := rectTupleBijection e0 rInit sInit G
    let lastProd := finProdBijection (r ⟨e0, Nat.lt_succ_self e0⟩) (s ⟨e0, Nat.lt_succ_self e0⟩) G
    let splitRect : AddBijection (RectTuple (e0 + 1) r s G)
        ((Fin (sumFin e0 (fun ν => rInit ν * sInit ν)) → G) ×
         (Fin (r ⟨e0, Nat.lt_succ_self e0⟩ * s ⟨e0, Nat.lt_succ_self e0⟩) → G))
        rectTupleAdd (fun p q => (vecFunAdd p.1 q.1, vecFunAdd p.2 q.2)) :=
      { toFun := fun A =>
          (ih.toFun (fun ν => A ⟨ν.1, Nat.lt_succ_of_lt ν.2⟩),
           lastProd.toFun (A ⟨e0, Nat.lt_succ_self e0⟩))
        invFun := fun p ν =>
          if hν : ν.1 < e0 then
            (ih.invFun p.1) ⟨ν.1, hν⟩
          else
            cast (congrArg (fun x : Fin (e0 + 1) => Fin (r x) → Fin (s x) → G)
              (Fin.ext (by dsimp only; omega) : (⟨e0, Nat.lt_succ_self e0⟩ : Fin (e0 + 1)) = ν))
              (lastProd.invFun p.2)
        left_inv := fun A => by
          funext ν
          dsimp only
          by_cases hν : ν.1 < e0
          · rw [dif_pos hν, ih.left_inv]
          · rw [dif_neg hν, lastProd.left_inv]
            have heq : (⟨e0, Nat.lt_succ_self e0⟩ : Fin (e0 + 1)) = ν := Fin.ext (by dsimp only; omega)
            cases heq
            rfl
        right_inv := fun p => by
          apply Prod.ext
          · dsimp only
            have h1 : (fun ν : Fin e0 =>
                if hν : ν.1 < e0 then (ih.invFun p.1) ⟨ν.1, hν⟩
                else cast (congrArg (fun x : Fin (e0 + 1) => Fin (r x) → Fin (s x) → G)
                  (Fin.ext (by dsimp only; omega) : (⟨e0, Nat.lt_succ_self e0⟩ : Fin (e0 + 1)) = ⟨ν.1, Nat.lt_succ_of_lt ν.2⟩))
                  (lastProd.invFun p.2)) = ih.invFun p.1 := by
              funext ν
              rw [dif_pos ν.2]
            rw [h1, ih.right_inv]
          · dsimp only
            rw [dif_neg (Nat.lt_irrefl e0)]
            exact lastProd.right_inv p.2
        map_add := fun A B => by
          apply Prod.ext
          · exact ih.map_add _ _
          · exact lastProd.map_add _ _ }
    addBijectionComp splitRect finAppendBijection

private theorem part3_rect_bijection (e0 : Nat) (r s : Fin e0 → Nat) (G : Type) [AddCommGroup G] :
    Nonempty (AddBijection (RectTuple e0 r s G) (Fin (sumFin e0 (fun ν => r ν * s ν)) → G)
      rectTupleAdd vecFunAdd) :=
  ⟨rectTupleBijection e0 r s G⟩

/-! ### Part 4: Sharp Type IV Dimension Bound -/

private theorem mul_le_sq_div4 (a b : Nat) : a * b ≤ (a + b) * (a + b) / 4 := by
  have h4 : 4 * (a * b) ≤ (a + b) * (a + b) := by
    by_cases h : a ≤ b
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      have h1 : (a + (a + k)) * (a + (a + k)) = 4 * (a * (a + k)) + k * k := by
        simp only [Nat.add_mul, Nat.mul_add]
        have hka : k * a = a * k := Nat.mul_comm k a
        omega
      omega
    · have hba : b ≤ a := by omega
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hba
      have h1 : (b + k + b) * (b + k + b) = 4 * ((b + k) * b) + k * k := by
        simp only [Nat.add_mul, Nat.mul_add]
        have hkb : k * b = b * k := Nat.mul_comm k b
        omega
      omega
  exact (Nat.le_div_iff_mul_le (by omega)).2 (by omega)

private theorem balanced_mul_eq_sq_div4 (n : Nat) :
    (n / 2) * (n - n / 2) = n * n / 4 := by
  let q := n / 2
  have hn : n = 2 * q ∨ n = 2 * q + 1 := by omega
  rcases hn with h | h
  · have hsub : n - q = q := by omega
    rw [hsub]
    have hsq : n * n = 4 * (q * q) := by
      rw [h, Nat.mul_assoc, Nat.mul_left_comm q 2 q, ← Nat.mul_assoc]
    rw [hsq, Nat.mul_div_cancel_left _ (by omega)]
  · have hsub : n - q = q + 1 := by omega
    rw [hsub]
    have hsq : n * n = 4 * (q * (q + 1)) + 1 := by
      rw [h, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      have h1 : 2 * q * (2 * q) = 4 * (q * q) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm q 2 q, ← Nat.mul_assoc]
      have h2 : 4 * (q * (q + 1)) = 4 * (q * q) + 4 * q := by
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_add]
      omega
    rw [hsq]
    change q * (q + 1) = (4 * (q * (q + 1)) + 1) / 4
    omega

private theorem sumFin_le_const : ∀ (n : Nat) (f : Fin n → Nat) (c : Nat),
    (∀ i, f i ≤ c) → sumFin n f ≤ n * c
  | 0, _, _, _ => by simp [sumFin]
  | n + 1, f, c, hf => by
    simp only [sumFin]
    have ih := sumFin_le_const n (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) c
      (fun i => hf ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
    have hlast := hf ⟨n, Nat.lt_succ_self n⟩
    rw [Nat.add_mul, Nat.one_mul]
    omega

private theorem sumFin_const : ∀ (n : Nat) (c : Nat),
    sumFin n (fun _ => c) = n * c
  | 0, _ => by simp [sumFin]
  | n + 1, c => by
    simp only [sumFin, sumFin_const, Nat.add_mul, Nat.one_mul]

private theorem part4_typeIV_bound (e0 d m : Nat) (_he : 1 ≤ e0) (_hd : 1 ≤ d) (_hm : 1 ≤ m) :
    let g := e0 * d * d * m
    (∀ (r s : Fin e0 → Nat), (∀ ν, r ν + s ν = m * d) →
      pelDim (.typeIV e0 d r s) g ≤ e0 * ((m * d) * (m * d) / 4)) ∧
    (∃ (r s : Fin e0 → Nat), (∀ ν, r ν + s ν = m * d) ∧
      pelDim (.typeIV e0 d r s) g = e0 * ((m * d) * (m * d) / 4)) := by
  dsimp only [pelDim]
  constructor
  · intro r s hrs
    apply sumFin_le_const
    intro ν
    have h := mul_le_sq_div4 (r ν) (s ν)
    rwa [hrs ν] at h
  · refine ⟨fun _ => (m * d) / 2, fun _ => m * d - (m * d) / 2, fun _ => by dsimp only; omega, ?_⟩
    have hbal : (fun _ : Fin e0 => (m * d) / 2 * (m * d - (m * d) / 2)) =
        (fun _ : Fin e0 => (m * d) * (m * d) / 4) := by
      funext _
      exact balanced_mul_eq_sq_div4 (m * d)
    rw [hbal, sumFin_const]

/-! ### Part 5: Universal Siegel Bound & Rigid Classification -/

private theorem sumFin_eq_zero_iff : ∀ (n : Nat) (f : Fin n → Nat),
    sumFin n f = 0 ↔ ∀ i : Fin n, f i = 0
  | 0, _ => ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | n + 1, f => by
    simp only [sumFin, Nat.add_eq_zero_iff, sumFin_eq_zero_iff]
    constructor
    · rintro ⟨hinit, hlast⟩ ⟨k, hk⟩
      by_cases hkn : k < n
      · exact hinit ⟨k, hkn⟩
      · have hkeq : (⟨k, hk⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp only; omega)
        rw [hkeq]
        exact hlast
    · intro hall
      exact ⟨fun i => hall ⟨i.1, Nat.lt_succ_of_lt i.2⟩, hall ⟨n, Nat.lt_succ_self n⟩⟩

private theorem tri_even (n : Nat) : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
  have heven : 2 ∣ n * (n + 1) := by
    by_cases h : n % 2 = 0
    · refine ⟨(n / 2) * (n + 1), ?_⟩
      have hn : n = 2 * (n / 2) := by omega
      calc
        n * (n + 1) = (2 * (n / 2)) * (n + 1) := by rw [← hn]
        _ = 2 * ((n / 2) * (n + 1)) := Nat.mul_assoc 2 (n / 2) (n + 1)
    · refine ⟨n * ((n + 1) / 2), ?_⟩
      have hn : n + 1 = 2 * ((n + 1) / 2) := by omega
      calc
        n * (n + 1) = n * (2 * ((n + 1) / 2)) := by rw [← hn]
        _ = 2 * (n * ((n + 1) / 2)) := Nat.mul_left_comm n 2 ((n + 1) / 2)
  rcases heven with ⟨q, hq⟩
  rw [hq, Nat.mul_div_cancel_left _ (by omega)]

private theorem strict_tri_even (n : Nat) : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
  cases n with
  | zero => rfl
  | succ k =>
    simpa [Nat.succ_sub_one, Nat.mul_comm] using tri_even k

private theorem part5_siegel_and_rigid (P : AlbertDatum) (g : Nat) (hval : pelValid P g) :
    pelDim P g ≤ g * (g + 1) / 2 ∧
    (pelDim P g = g * (g + 1) / 2 ↔ P = .typeI 1) ∧
    (pelDim P g = 0 ↔ isRigidDatum P g) := by
  rcases hval with ⟨hg, hP⟩
  cases P with
  | typeI e0 =>
    rcases hP with ⟨he0, ⟨m, hm⟩⟩
    have hm1 : 1 ≤ m := by
      cases m with
      | zero => simp at hm; omega
      | succ _ => omega
    have hdiv : g / e0 = m := by
      rw [hm, Nat.mul_div_cancel_left m (by omega)]
    dsimp only [pelDim, isRigidDatum]
    rw [hdiv]
    have h2dim : 2 * (e0 * (m * (m + 1) / 2)) = e0 * (m * (m + 1)) := by
      rw [Nat.mul_left_comm, tri_even]
    have h2sieg : 2 * (g * (g + 1) / 2) = g * (g + 1) := tri_even g
    have hdiff : g * (g + 1) = e0 * (m * (m + 1)) + e0 * (e0 - 1) * (m * m) := by
      rw [hm]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le he0
      simp only [Nat.add_sub_cancel_left, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      have hkm : k * m * (k * m) = k * k * (m * m) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm m k m, ← Nat.mul_assoc, ← Nat.mul_assoc]
      have hkm2 : k * m * m = k * (m * m) := Nat.mul_assoc k m m
      have hmk : m * (k * m) = k * (m * m) := Nat.mul_left_comm m k m
      omega
    refine ⟨by omega, ?_, ?_⟩
    · constructor
      · intro heq
        have hz : e0 * (e0 - 1) * (m * m) = 0 := by omega
        have hpos : 0 < m * m := Nat.mul_pos (by omega) (by omega)
        have he0z : e0 * (e0 - 1) = 0 := by
          cases Nat.mul_eq_zero.1 hz with
          | inl h => exact h
          | inr h => omega
        have hsub : e0 - 1 = 0 := by
          cases Nat.mul_eq_zero.1 he0z with
          | inl h => omega
          | inr h => exact h
        have he1 : e0 = 1 := by omega
        rw [he1]
      · intro heq
        injection heq with he1
        subst he1
        have hsub : 1 - 1 = 0 := rfl
        rw [hsub, Nat.mul_zero, Nat.zero_mul, Nat.add_zero] at hdiff
        omega
    · constructor
      · intro hz
        have hpos : 0 < e0 * (m * (m + 1)) :=
          Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
        omega
      · intro hf; exact False.elim hf
  | typeII e0 =>
    rcases hP with ⟨he0, ⟨m, hm⟩⟩
    have hm1 : 1 ≤ m := by
      cases m with
      | zero => simp at hm; omega
      | succ _ => omega
    have hdiv : g / (2 * e0) = m := by
      rw [hm, Nat.mul_div_cancel_left m (by omega)]
    dsimp only [pelDim, isRigidDatum]
    rw [hdiv]
    have h2dim : 2 * (e0 * (m * (m + 1) / 2)) = e0 * (m * (m + 1)) := by
      rw [Nat.mul_left_comm, tri_even]
    have h2sieg : 2 * (g * (g + 1) / 2) = g * (g + 1) := tri_even g
    have hlt : e0 * (m * (m + 1)) < g * (g + 1) := by
      rw [hm]
      have h1 : e0 * m < 2 * e0 * m := by
        have : 0 < e0 * m := Nat.mul_pos (by omega) (by omega)
        rw [Nat.mul_assoc]
        omega
      have h2 : m + 1 ≤ 2 * e0 * m + 1 := by
        have : m ≤ 2 * e0 * m := Nat.le_mul_of_pos_left m (by omega)
        omega
      have h3 : e0 * (m * (m + 1)) = (e0 * m) * (m + 1) := (Nat.mul_assoc e0 m (m + 1)).symm
      rw [h3]
      calc
        (e0 * m) * (m + 1) < (2 * e0 * m) * (m + 1) := Nat.mul_lt_mul_of_pos_right h1 (by omega)
        _ ≤ (2 * e0 * m) * (2 * e0 * m + 1) := Nat.mul_le_mul_left _ h2
    refine ⟨by omega, ?_, ?_⟩
    · exact ⟨fun heq => by omega, fun h => by cases h⟩
    · constructor
      · intro hz
        have hpos : 0 < e0 * (m * (m + 1)) :=
          Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
        omega
      · intro hf; exact False.elim hf
  | typeIII e0 =>
    rcases hP with ⟨he0, ⟨m, hm⟩⟩
    have hm1 : 1 ≤ m := by
      cases m with
      | zero => simp at hm; omega
      | succ _ => omega
    have hdiv : g / (2 * e0) = m := by
      rw [hm, Nat.mul_div_cancel_left m (by omega)]
    dsimp only [pelDim, isRigidDatum]
    rw [hdiv]
    have h2dim : 2 * (e0 * (m * (m - 1) / 2)) = e0 * (m * (m - 1)) := by
      rw [Nat.mul_left_comm, strict_tri_even]
    have h2sieg : 2 * (g * (g + 1) / 2) = g * (g + 1) := tri_even g
    have hlt : e0 * (m * (m - 1)) < g * (g + 1) := by
      rw [hm]
      have h1 : e0 * m < 2 * e0 * m := by
        have : 0 < e0 * m := Nat.mul_pos (by omega) (by omega)
        rw [Nat.mul_assoc]
        omega
      have h2 : m - 1 ≤ 2 * e0 * m + 1 := by
        have : m ≤ 2 * e0 * m := Nat.le_mul_of_pos_left m (by omega)
        omega
      have h3 : e0 * (m * (m - 1)) = (e0 * m) * (m - 1) := (Nat.mul_assoc e0 m (m - 1)).symm
      rw [h3]
      calc
        (e0 * m) * (m - 1) ≤ (e0 * m) * (m + 1) := Nat.mul_le_mul_left _ (by omega)
        _ < (2 * e0 * m) * (m + 1) := Nat.mul_lt_mul_of_pos_right h1 (by omega)
        _ ≤ (2 * e0 * m) * (2 * e0 * m + 1) := Nat.mul_le_mul_left _ (by
            have : m ≤ 2 * e0 * m := Nat.le_mul_of_pos_left m (by omega)
            omega)
    refine ⟨by omega, ?_, ?_⟩
    · exact ⟨fun heq => by omega, fun h => by cases h⟩
    · constructor
      · intro hz
        have hz2 : e0 * (m * (m - 1)) = 0 := by omega
        have hm0 : m * (m - 1) = 0 := by
          cases Nat.mul_eq_zero.1 hz2 with
          | inl h => omega
          | inr h => exact h
        have hsub : m - 1 = 0 := by
          cases Nat.mul_eq_zero.1 hm0 with
          | inl h => omega
          | inr h => exact h
        have hm_eq : m = 1 := by omega
        rw [hm, hm_eq, Nat.mul_one]
      · intro hg2
        have hm_eq : m = 1 := by
          have h1 : 2 * e0 * m = 2 * e0 * 1 := by rw [← hm, hg2, Nat.mul_one]
          exact Nat.eq_of_mul_eq_mul_left (by omega) h1
        rw [hm_eq]
        simp
  | typeIV e0 d r s =>
    rcases hP with ⟨he0, hd, ⟨m, hm⟩, hrs⟩
    have hpos_ed : 0 < e0 * d * d := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    have hm1 : 1 ≤ m := by
      cases m with
      | zero => simp at hm; omega
      | succ _ => omega
    have hdiv : g / (e0 * d * d) = m := by
      rw [hm, Nat.mul_div_cancel_left m hpos_ed]
    have hrs' : ∀ ν, r ν + s ν = m * d := fun ν => by rw [hrs ν, hdiv]
    dsimp only [pelDim, isRigidDatum]
    have hbound := (part4_typeIV_bound e0 d m he0 hd hm1).1 r s hrs'
    dsimp only [pelDim] at hbound
    have h4dim : 4 * sumFin e0 (fun ν => r ν * s ν) ≤ e0 * ((m * d) * (m * d)) := by
      calc
        4 * sumFin e0 (fun ν => r ν * s ν)
            ≤ 4 * (e0 * ((m * d) * (m * d) / 4)) := Nat.mul_le_mul_left 4 hbound
        _ = e0 * (4 * ((m * d) * (m * d) / 4)) := Nat.mul_left_comm 4 e0 _
        _ ≤ e0 * ((m * d) * (m * d)) := Nat.mul_le_mul_left e0 (Nat.mul_div_le _ 4)
    have hsq_le : e0 * ((m * d) * (m * d)) ≤ g * g := by
      rw [hm]
      have hgg : (e0 * d * d * m) * (e0 * d * d * m) =
          (e0 * (d * d)) * (e0 * ((m * d) * (m * d))) := by
        have h1 : e0 * d * d * m = (e0 * d) * (m * d) := by
          rw [Nat.mul_assoc (e0 * d) d m, Nat.mul_comm d m]
        have h2 : (e0 * d) * (m * d) * ((e0 * d) * (m * d)) =
            (e0 * d * (e0 * d)) * ((m * d) * (m * d)) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm (m * d) (e0 * d) (m * d), ← Nat.mul_assoc]
        have h3 : e0 * d * (e0 * d) = (e0 * (d * d)) * e0 := by
          calc
            e0 * d * (e0 * d) = e0 * (d * (e0 * d)) := Nat.mul_assoc e0 d (e0 * d)
            _ = e0 * (e0 * (d * d)) := by rw [Nat.mul_left_comm d e0 d]
            _ = (e0 * e0) * (d * d) := (Nat.mul_assoc e0 e0 (d * d)).symm
            _ = e0 * ((d * d) * e0) := by rw [Nat.mul_assoc, Nat.mul_comm e0 (d * d)]
            _ = (e0 * (d * d)) * e0 := (Nat.mul_assoc e0 (d * d) e0).symm
        rw [h1, h2, h3, Nat.mul_assoc]
      rw [hgg]
      exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega)))
    have h2sieg : 2 * (g * (g + 1) / 2) = g * (g + 1) := tri_even g
    have hgg_lt : g * g < 2 * (g * (g + 1)) := by
      have h1 : g * (g + 1) = g * g + g := by rw [Nat.mul_add, Nat.mul_one]
      have hpos : 0 < g * g := Nat.mul_pos (by omega) (by omega)
      omega
    refine ⟨by omega, ?_, ?_⟩
    · exact ⟨fun heq => by omega, fun h => by cases h⟩
    · rw [sumFin_eq_zero_iff]
      constructor
      · intro hall ν
        exact Nat.mul_eq_zero.1 (hall ν)
      · intro hall ν
        rcases hall ν with h | h <;> simp [h]

end OMA.S_mo_263852.Proof

theorem OMA.solution : type_of% @OMA.S_mo_263852.main :=
  ⟨OMA.S_mo_263852.Proof.part1_sym_bijection,
   OMA.S_mo_263852.Proof.part2_skew_bijection,
   OMA.S_mo_263852.Proof.part3_rect_bijection,
   OMA.S_mo_263852.Proof.part4_typeIV_bound,
   OMA.S_mo_263852.Proof.part5_siegel_and_rigid⟩
