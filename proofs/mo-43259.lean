import OMAStatements.S_mo_43259

open OMA.S_mo_43259

/-!
# Proof of MathOverflow 43259: Comonad Cohomology Without Enough Abelian Objects

All helper definitions and theorems are `private` and proved constructively without
`Classical.choice`.
-/

namespace OMA.P_mo_43259

/-! ### Part 1: Barr–Beck Simplicial Identities for an Arbitrary Comonad -/

private theorem faceMap_zero {C : Cat} (T : Comonad C) (m : Nat) (X : C.Obj) :
    faceMap T m ⟨0, Nat.zero_lt_succ m⟩ X = T.eps (iterObj T.G m X) := by
  cases m <;> rfl

private theorem degenMap_zero {C : Cat} (T : Comonad C) (m : Nat) (X : C.Obj) :
    degenMap T m ⟨0, Nat.zero_lt_succ m⟩ X = T.delta (iterObj T.G m X) := by
  cases m <;> rfl

private theorem face_face {C : Cat} (T : Comonad C) (X : C.Obj) :
    ∀ (m : Nat) (i j : Fin (m + 1)), i.val ≤ j.val →
      C.comp (faceMap T m i X) (faceMap T (m + 1) j.succ X) =
        C.comp (faceMap T m j X) (faceMap T (m + 1) i.castSucc X)
  | m, ⟨0, _⟩, j, _ => by
      cases m <;> exact (T.eps_nat (faceMap T _ j X)).symm
  | 0, ⟨i + 1, hi⟩, _, _ => absurd hi (by omega)
  | m + 1, ⟨i + 1, _⟩, ⟨0, _⟩, hle => absurd hle (Nat.not_succ_le_zero i)
  | m + 1, ⟨i + 1, hi⟩, ⟨j + 1, hj⟩, hle => by
      have hi' : i < m + 1 := Nat.lt_of_succ_lt_succ hi
      have hj' : j < m + 1 := Nat.lt_of_succ_lt_succ hj
      have hle' : i ≤ j := Nat.le_of_succ_le_succ hle
      change C.comp (T.G.map (faceMap T m ⟨i, hi'⟩ X))
          (T.G.map (faceMap T (m + 1) (⟨j, hj'⟩ : Fin (m + 1)).succ X)) =
        C.comp (T.G.map (faceMap T m ⟨j, hj'⟩ X))
          (T.G.map (faceMap T (m + 1) (⟨i, hi'⟩ : Fin (m + 1)).castSucc X))
      rw [← T.G.map_comp, ← T.G.map_comp]
      exact congrArg T.G.map (face_face T X m ⟨i, hi'⟩ ⟨j, hj'⟩ hle')

private theorem degen_degen {C : Cat} (T : Comonad C) (X : C.Obj) :
    ∀ (m : Nat) (i j : Fin (m + 1)), i.val ≤ j.val →
      C.comp (degenMap T (m + 1) j.succ X) (degenMap T m i X) =
        C.comp (degenMap T (m + 1) i.castSucc X) (degenMap T m j X)
  | m, ⟨0, _⟩, ⟨0, _⟩, _ => by
      change C.comp (T.G.map (degenMap T m ⟨0, Nat.zero_lt_succ m⟩ X))
          (degenMap T m ⟨0, Nat.zero_lt_succ m⟩ X) =
        C.comp (degenMap T (m + 1) ⟨0, Nat.zero_lt_succ (m + 1)⟩ X)
          (degenMap T m ⟨0, Nat.zero_lt_succ m⟩ X)
      rw [degenMap_zero T m X, degenMap_zero T (m + 1) X]
      exact (T.coassoc (iterObj T.G m X)).symm
  | 0, ⟨0, _⟩, ⟨j + 1, hj⟩, _ => absurd hj (by omega)
  | m + 1, ⟨0, _⟩, ⟨j + 1, hj⟩, _ => by
      have hj' : j < m + 1 := Nat.lt_of_succ_lt_succ hj
      exact T.delta_nat (degenMap T m ⟨j, hj'⟩ X)
  | 0, ⟨i + 1, hi⟩, _, _ => absurd hi (by omega)
  | m + 1, ⟨i + 1, _⟩, ⟨0, _⟩, hle => absurd hle (Nat.not_succ_le_zero i)
  | m + 1, ⟨i + 1, hi⟩, ⟨j + 1, hj⟩, hle => by
      have hi' : i < m + 1 := Nat.lt_of_succ_lt_succ hi
      have hj' : j < m + 1 := Nat.lt_of_succ_lt_succ hj
      have hle' : i ≤ j := Nat.le_of_succ_le_succ hle
      change C.comp (T.G.map (degenMap T (m + 1) (⟨j, hj'⟩ : Fin (m + 1)).succ X))
          (T.G.map (degenMap T m ⟨i, hi'⟩ X)) =
        C.comp (T.G.map (degenMap T (m + 1) (⟨i, hi'⟩ : Fin (m + 1)).castSucc X))
          (T.G.map (degenMap T m ⟨j, hj'⟩ X))
      rw [← T.G.map_comp, ← T.G.map_comp]
      exact congrArg T.G.map (degen_degen T X m ⟨i, hi'⟩ ⟨j, hj'⟩ hle')

private theorem face_degen_id {C : Cat} (T : Comonad C) (X : C.Obj) :
    ∀ (m : Nat) (j : Fin (m + 1)),
      C.comp (faceMap T (m + 1) j.castSucc X) (degenMap T m j X) = C.id (iterObj T.G (m + 1) X) ∧
      C.comp (faceMap T (m + 1) j.succ X) (degenMap T m j X) = C.id (iterObj T.G (m + 1) X)
  | m, ⟨0, _⟩ => by
      constructor
      · cases m <;> exact T.left_counit _
      · change C.comp (T.G.map (faceMap T m ⟨0, Nat.zero_lt_succ m⟩ X))
            (degenMap T m ⟨0, Nat.zero_lt_succ m⟩ X) = C.id (iterObj T.G (m + 1) X)
        rw [faceMap_zero T m X, degenMap_zero T m X]
        exact T.right_counit (iterObj T.G m X)
  | 0, ⟨j + 1, hj⟩ => absurd hj (by omega)
  | m + 1, ⟨j + 1, hj⟩ => by
      have hj' : j < m + 1 := Nat.lt_of_succ_lt_succ hj
      have ih := face_degen_id T X m ⟨j, hj'⟩
      constructor
      · change C.comp (T.G.map (faceMap T (m + 1) (⟨j, hj'⟩ : Fin (m + 1)).castSucc X))
            (T.G.map (degenMap T m ⟨j, hj'⟩ X)) = C.id (T.G.obj (iterObj T.G (m + 1) X))
        rw [← T.G.map_comp, ih.1, T.G.map_id]
      · change C.comp (T.G.map (faceMap T (m + 1) (⟨j, hj'⟩ : Fin (m + 1)).succ X))
            (T.G.map (degenMap T m ⟨j, hj'⟩ X)) = C.id (T.G.obj (iterObj T.G (m + 1) X))
        rw [← T.G.map_comp, ih.2, T.G.map_id]

private theorem face_degen_lt {C : Cat} (T : Comonad C) (X : C.Obj) :
    ∀ (m : Nat) (i j : Fin (m + 1)), i.val ≤ j.val →
      C.comp (faceMap T (m + 2) i.castSucc.castSucc X) (degenMap T (m + 1) j.succ X) =
        C.comp (degenMap T m j X) (faceMap T (m + 1) i.castSucc X)
  | m, ⟨0, _⟩, j, _ =>
      (T.eps_nat (degenMap T m j X)).symm
  | 0, ⟨i + 1, hi⟩, _, _ => absurd hi (by omega)
  | m + 1, ⟨i + 1, _⟩, ⟨0, _⟩, hle => absurd hle (Nat.not_succ_le_zero i)
  | m + 1, ⟨i + 1, hi⟩, ⟨j + 1, hj⟩, hle => by
      have hi' : i < m + 1 := Nat.lt_of_succ_lt_succ hi
      have hj' : j < m + 1 := Nat.lt_of_succ_lt_succ hj
      have hle' : i ≤ j := Nat.le_of_succ_le_succ hle
      change C.comp (T.G.map (faceMap T (m + 2) (⟨i, hi'⟩ : Fin (m + 1)).castSucc.castSucc X))
          (T.G.map (degenMap T (m + 1) (⟨j, hj'⟩ : Fin (m + 1)).succ X)) =
        C.comp (T.G.map (degenMap T m ⟨j, hj'⟩ X))
          (T.G.map (faceMap T (m + 1) (⟨i, hi'⟩ : Fin (m + 1)).castSucc X))
      rw [← T.G.map_comp, ← T.G.map_comp]
      exact congrArg T.G.map (face_degen_lt T X m ⟨i, hi'⟩ ⟨j, hj'⟩ hle')

private theorem face_degen_gt {C : Cat} (T : Comonad C) (X : C.Obj) :
    ∀ (m : Nat) (i j : Fin (m + 1)), j.val ≤ i.val →
      C.comp (faceMap T (m + 2) i.succ.succ X) (degenMap T (m + 1) j.castSucc X) =
        C.comp (degenMap T m j X) (faceMap T (m + 1) i.succ X)
  | m, i, ⟨0, _⟩, _ => by
      cases m <;> exact T.delta_nat (faceMap T _ i X)
  | 0, _, ⟨j + 1, hj⟩, _ => absurd hj (by omega)
  | m + 1, ⟨0, _⟩, ⟨j + 1, _⟩, hle => absurd hle (Nat.not_succ_le_zero j)
  | m + 1, ⟨i + 1, hi⟩, ⟨j + 1, hj⟩, hle => by
      have hi' : i < m + 1 := Nat.lt_of_succ_lt_succ hi
      have hj' : j < m + 1 := Nat.lt_of_succ_lt_succ hj
      have hle' : j ≤ i := Nat.le_of_succ_le_succ hle
      change C.comp (T.G.map (faceMap T (m + 2) (⟨i, hi'⟩ : Fin (m + 1)).succ.succ X))
          (T.G.map (degenMap T (m + 1) (⟨j, hj'⟩ : Fin (m + 1)).castSucc X)) =
        C.comp (T.G.map (degenMap T m ⟨j, hj'⟩ X))
          (T.G.map (faceMap T (m + 1) (⟨i, hi'⟩ : Fin (m + 1)).succ X))
      rw [← T.G.map_comp, ← T.G.map_comp]
      exact congrArg T.G.map (face_degen_gt T X m ⟨i, hi'⟩ ⟨j, hj'⟩ hle')

/-! ### Part 2: Abelian Group Sums, Cochain Complex `∂^{n+1} ∘ ∂^n = 0`, and Functoriality -/

private theorem ab_add_right_neg (A : AbGrp) (x : A.Carrier) :
    A.add x (A.neg x) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private theorem ab_neg_neg (A : AbGrp) (x : A.Carrier) :
    A.neg (A.neg x) = x := by
  calc
    A.neg (A.neg x) = A.add (A.neg (A.neg x)) A.zero := (A.add_zero _).symm
    _ = A.add (A.neg (A.neg x)) (A.add (A.neg x) x) := by rw [A.add_left_neg]
    _ = A.add (A.add (A.neg (A.neg x)) (A.neg x)) x := (A.add_assoc _ _ _).symm
    _ = A.add A.zero x := by rw [A.add_left_neg]
    _ = x := A.zero_add x

private theorem ab_neg_zero (A : AbGrp) : A.neg A.zero = A.zero := by
  calc
    A.neg A.zero = A.add (A.neg A.zero) A.zero := (A.add_zero _).symm
    _ = A.zero := A.add_left_neg A.zero

private theorem ab_neg_add (A : AbGrp) (x y : A.Carrier) :
    A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := by
  have h1 : A.add (A.add x y) (A.add (A.neg x) (A.neg y)) = A.zero := by
    calc
      A.add (A.add x y) (A.add (A.neg x) (A.neg y))
          = A.add (A.add (A.add x y) (A.neg x)) (A.neg y) := (A.add_assoc _ _ _).symm
      _ = A.add (A.add x (A.add y (A.neg x))) (A.neg y) := congrArg (fun t => A.add t (A.neg y)) (A.add_assoc x y (A.neg x))
      _ = A.add (A.add x (A.add (A.neg x) y)) (A.neg y) := by rw [A.add_comm y (A.neg x)]
      _ = A.add (A.add (A.add x (A.neg x)) y) (A.neg y) := by rw [← A.add_assoc x (A.neg x) y]
      _ = A.add (A.add A.zero y) (A.neg y) := by rw [ab_add_right_neg]
      _ = A.add y (A.neg y) := by rw [A.zero_add]
      _ = A.zero := ab_add_right_neg A y
  calc
    A.neg (A.add x y) = A.add (A.neg (A.add x y)) A.zero := (A.add_zero _).symm
    _ = A.add (A.neg (A.add x y)) (A.add (A.add x y) (A.add (A.neg x) (A.neg y))) := by rw [h1]
    _ = A.add (A.add (A.neg (A.add x y)) (A.add x y)) (A.add (A.neg x) (A.neg y)) :=
        (A.add_assoc _ _ _).symm
    _ = A.add A.zero (A.add (A.neg x) (A.neg y)) := by rw [A.add_left_neg]
    _ = A.add (A.neg x) (A.neg y) := A.zero_add _

private theorem altSign_succ (A : AbGrp) (k : Nat) (x : A.Carrier) :
    altSign (k + 1) x = A.neg (altSign k x) := by
  dsimp only [altSign]
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · have hk1 : (k + 1) % 2 = 1 := by omega
    simp [hk, hk1]
  · have hk1 : (k + 1) % 2 = 0 := by omega
    simp [hk, hk1, ab_neg_neg]

private theorem altSign_add_idx (A : AbGrp) (a b : Nat) (x : A.Carrier) :
    altSign a (altSign b x) = altSign (a + b) x := by
  dsimp only [altSign]
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
  rcases Nat.mod_two_eq_zero_or_one b with hb | hb
  · have hab : (a + b) % 2 = 0 := by omega
    simp [ha, hb, hab]
  · have hab : (a + b) % 2 = 1 := by omega
    simp [ha, hb, hab]
  · have hab : (a + b) % 2 = 1 := by omega
    simp [ha, hb, hab]
  · have hab : (a + b) % 2 = 0 := by omega
    simp [ha, hb, hab, ab_neg_neg]

private theorem altSign_add (A : AbGrp) (k : Nat) (x y : A.Carrier) :
    altSign k (A.add x y) = A.add (altSign k x) (altSign k y) := by
  dsimp only [altSign]
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · simp [hk]
  · simp [hk, ab_neg_add]

private theorem altSign_zero (A : AbGrp) (k : Nat) :
    altSign k A.zero = A.zero := by
  dsimp only [altSign]
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · simp [hk]
  · simp [hk, ab_neg_zero]

private theorem abHom_altSign {A B : AbGrp} (h : AbHom A B) (k : Nat) (x : A.Carrier) :
    h.toFun (altSign k x) = altSign k (h.toFun x) := by
  dsimp only [altSign]
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · simp [hk]
  · simp [hk, h.map_neg]

private theorem abSum_congr {A : AbGrp} {k : Nat} {f g : Fin k → A.Carrier}
    (h : ∀ i : Fin k, f i = g i) : abSum f = abSum g := by
  induction k with
  | zero => rfl
  | succ m ih =>
    dsimp only [abSum]
    rw [ih (fun i => h i.castSucc), h ⟨m, Nat.lt_succ_self m⟩]

private theorem abSum_zero {A : AbGrp} {k : Nat} :
    abSum (fun _ : Fin k => A.zero) = A.zero := by
  induction k with
  | zero => rfl
  | succ m ih =>
    dsimp only [abSum]
    rw [ih, A.zero_add]

private theorem abSum_add {A : AbGrp} {k : Nat} (f g : Fin k → A.Carrier) :
    abSum (fun i => A.add (f i) (g i)) = A.add (abSum f) (abSum g) := by
  induction k with
  | zero =>
    dsimp only [abSum]
    exact (A.zero_add A.zero).symm
  | succ m ih =>
    dsimp only [abSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    let s1 := abSum (fun i : Fin m => f i.castSucc)
    let s2 := abSum (fun i : Fin m => g i.castSucc)
    let a1 := f ⟨m, Nat.lt_succ_self m⟩
    let a2 := g ⟨m, Nat.lt_succ_self m⟩
    calc
      A.add (A.add s1 s2) (A.add a1 a2)
          = A.add s1 (A.add s2 (A.add a1 a2)) := A.add_assoc _ _ _
      _ = A.add s1 (A.add (A.add s2 a1) a2) := by rw [← A.add_assoc s2 a1 a2]
      _ = A.add s1 (A.add (A.add a1 s2) a2) := by rw [A.add_comm s2 a1]
      _ = A.add s1 (A.add a1 (A.add s2 a2)) := by rw [A.add_assoc a1 s2 a2]
      _ = A.add (A.add s1 a1) (A.add s2 a2) := (A.add_assoc _ _ _).symm

private theorem abSum_altSign {A : AbGrp} {k : Nat} (r : Nat) (f : Fin k → A.Carrier) :
    altSign r (abSum f) = abSum (fun i => altSign r (f i)) := by
  induction k with
  | zero => exact altSign_zero A r
  | succ m ih =>
    dsimp only [abSum]
    rw [altSign_add, ih (fun i => f i.castSucc)]

private theorem abHom_abSum {A B : AbGrp} (h : AbHom A B) {k : Nat} (f : Fin k → A.Carrier) :
    h.toFun (abSum f) = abSum (fun i => h.toFun (f i)) := by
  induction k with
  | zero => exact h.map_zero
  | succ m ih =>
    dsimp only [abSum]
    rw [h.map_add, ih (fun i => f i.castSucc)]

private theorem abSum_triangle_cancel {A : AbGrp} :
    ∀ (m : Nat) (M : Fin (m + 1) → Fin (m + 2) → A.Carrier),
      (∀ (i j : Fin (m + 1)), i.val ≤ j.val → M i j.succ = M j i.castSucc) →
      abSum (fun j : Fin (m + 2) => abSum (fun i : Fin (m + 1) => altSign (j.val + i.val) (M i j))) =
        A.zero
  | 0, M, hsym => by
      dsimp only [abSum]
      have h0 : M ⟨0, Nat.zero_lt_one⟩ ⟨1, by omega⟩ = M ⟨0, Nat.zero_lt_one⟩ ⟨0, by omega⟩ :=
        hsym ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ (Nat.le_refl 0)
      rw [A.zero_add, A.zero_add, A.zero_add, h0]
      change A.add (altSign 0 (M ⟨0, _⟩ ⟨0, _⟩)) (altSign 1 (M ⟨0, _⟩ ⟨0, _⟩)) = A.zero
      dsimp only [altSign]
      simp [ab_add_right_neg]
  | m + 1, M, hsym => by
      have hOuter : abSum (fun j : Fin (m + 3) =>
            abSum (fun i : Fin (m + 2) => altSign (j.val + i.val) (M i j))) =
          A.add
            (abSum (fun j : Fin (m + 2) =>
              A.add
                (abSum (fun i : Fin (m + 1) => altSign (j.val + i.val) (M i.castSucc j.castSucc)))
                (altSign (j.val + (m + 1)) (M ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ j.castSucc))))
            (abSum (fun i : Fin (m + 2) =>
              altSign ((m + 2) + i.val) (M i ⟨m + 2, Nat.lt_succ_self (m + 2)⟩))) := rfl
      rw [hOuter, abSum_add]
      have hIH : abSum (fun j : Fin (m + 2) =>
            abSum (fun i : Fin (m + 1) => altSign (j.val + i.val) (M i.castSucc j.castSucc))) =
          A.zero := by
        apply abSum_triangle_cancel m (fun i j => M i.castSucc j.castSucc)
        intro i j hle
        exact hsym i.castSucc j.castSucc hle
      rw [hIH, A.zero_add, ← abSum_add]
      refine (abSum_congr (fun i : Fin (m + 2) => ?_)).trans abSum_zero
      have hEq : M i ⟨m + 2, Nat.lt_succ_self (m + 2)⟩ =
          M ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ i.castSucc := by
        have hle : i.val ≤ m + 1 := Nat.le_of_lt_succ i.isLt
        exact hsym i ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ hle
      rw [hEq]
      have hIdx : (m + 2) + i.val = (i.val + (m + 1)) + 1 := by omega
      rw [hIdx, altSign_succ]
      exact ab_add_right_neg A _

private theorem cochainDiff_sq_zero {C : Cat} (T : Comonad C) (E : ContraAbFunctor C)
    (X : C.Obj) (n : Nat) (x : (E.obj (iterObj T.G (n + 1) X)).Carrier) :
    cochainDiff T E X (n + 1) (cochainDiff T E X n x) =
      (E.obj (iterObj T.G (n + 3) X)).zero := by
  dsimp only [cochainDiff]
  have hExpand : abSum (fun j : Fin (n + 3) =>
        altSign j.val ((E.map (faceMap T (n + 2) j X)).toFun
          (abSum (fun i : Fin (n + 2) => altSign i.val ((E.map (faceMap T (n + 1) i X)).toFun x))))) =
      abSum (fun j : Fin (n + 3) =>
        abSum (fun i : Fin (n + 2) =>
          altSign (j.val + i.val)
            ((E.map (C.comp (faceMap T (n + 1) i X) (faceMap T (n + 2) j X))).toFun x))) := by
    refine abSum_congr (fun j => ?_)
    rw [abHom_abSum, abSum_altSign]
    refine abSum_congr (fun i => ?_)
    rw [abHom_altSign, altSign_add_idx, E.map_comp]
  rw [hExpand]
  apply abSum_triangle_cancel (n + 1)
    (fun i j => (E.map (C.comp (faceMap T (n + 1) i X) (faceMap T (n + 2) j X))).toFun x)
  intro i j hle
  exact congrArg (fun mor => (E.map mor).toFun x) (face_face T X (n + 1) i j hle)

private theorem faceMap_nat {C : Cat} (T : Comonad C) {X Y : C.Obj} (f : C.Hom X Y) :
    ∀ (m : Nat) (i : Fin (m + 1)),
      C.comp (iterMap T.G m f) (faceMap T m i X) =
        C.comp (faceMap T m i Y) (iterMap T.G (m + 1) f)
  | m, ⟨0, _⟩ => by
      rw [faceMap_zero T m X, faceMap_zero T m Y]
      exact T.eps_nat (iterMap T.G m f)
  | 0, ⟨i + 1, hi⟩ => absurd hi (by omega)
  | m + 1, ⟨i + 1, hi⟩ => by
      have hi' : i < m + 1 := Nat.lt_of_succ_lt_succ hi
      change C.comp (T.G.map (iterMap T.G m f)) (T.G.map (faceMap T m ⟨i, hi'⟩ X)) =
        C.comp (T.G.map (faceMap T m ⟨i, hi'⟩ Y)) (T.G.map (iterMap T.G (m + 1) f))
      rw [← T.G.map_comp, ← T.G.map_comp]
      exact congrArg T.G.map (faceMap_nat T f m ⟨i, hi'⟩)

private theorem cochainDiff_nat {C : Cat} (T : Comonad C) (E : ContraAbFunctor C)
    {X Y : C.Obj} (f : C.Hom X Y) (n : Nat)
    (y : (E.obj (iterObj T.G (n + 1) Y)).Carrier) :
    (E.map (iterMap T.G (n + 2) f)).toFun (cochainDiff T E Y n y) =
      cochainDiff T E X n ((E.map (iterMap T.G (n + 1) f)).toFun y) := by
  dsimp only [cochainDiff]
  rw [abHom_abSum]
  refine abSum_congr (fun i => ?_)
  rw [abHom_altSign]
  apply congrArg (altSign i.val)
  rw [← E.map_comp, ← E.map_comp, faceMap_nat T f (n + 1) i]

/-! ### Part 3: Contracting Homotopy and Acyclicity on `G X` -/

private theorem faceMap_extraDegen_last {C : Cat} (T : Comonad C) (X : C.Obj) :
    ∀ (m : Nat),
      C.comp (faceMap T (m + 1) ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ (T.G.obj X))
        (extraDegen T (m + 1) X) = C.id (iterObj T.G (m + 1) (T.G.obj X))
  | 0 => by
      change C.comp (T.G.map (T.eps (T.G.obj X))) (T.G.map (T.delta X)) =
        C.id (T.G.obj (T.G.obj X))
      rw [← T.G.map_comp, T.left_counit X, T.G.map_id]
  | m + 1 => by
      change C.comp (T.G.map (faceMap T (m + 1) ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ (T.G.obj X)))
          (T.G.map (extraDegen T (m + 1) X)) = C.id (T.G.obj (iterObj T.G (m + 1) (T.G.obj X)))
      rw [← T.G.map_comp, faceMap_extraDegen_last T X m, T.G.map_id]

private theorem faceMap_extraDegen_lt {C : Cat} (T : Comonad C) (X : C.Obj) :
    ∀ (m : Nat) (i : Fin (m + 1)),
      C.comp (faceMap T (m + 1) i.castSucc (T.G.obj X)) (extraDegen T (m + 1) X) =
        C.comp (extraDegen T m X) (faceMap T m i (T.G.obj X))
  | m, ⟨0, _⟩ => by
      cases m <;> exact (T.eps_nat (extraDegen T _ X)).symm
  | 0, ⟨i + 1, hi⟩ => absurd hi (by omega)
  | m + 1, ⟨i + 1, hi⟩ => by
      have hi' : i < m + 1 := Nat.lt_of_succ_lt_succ hi
      change C.comp (T.G.map (faceMap T (m + 1) (⟨i, hi'⟩ : Fin (m + 1)).castSucc (T.G.obj X)))
          (T.G.map (extraDegen T (m + 1) X)) =
        C.comp (T.G.map (extraDegen T m X)) (T.G.map (faceMap T m ⟨i, hi'⟩ (T.G.obj X)))
      rw [← T.G.map_comp, ← T.G.map_comp]
      exact congrArg T.G.map (faceMap_extraDegen_lt T X m ⟨i, hi'⟩)

private theorem contracting_homotopy_eq {C : Cat} (T : Comonad C) (E : ContraAbFunctor C)
    (X : C.Obj) (n : Nat) (x : (E.obj (iterObj T.G (n + 2) (T.G.obj X))).Carrier) :
    (E.obj (iterObj T.G (n + 2) (T.G.obj X))).add
      (contractingHomotopy T E X (n + 1) (cochainDiff T E (T.G.obj X) (n + 1) x))
      (cochainDiff T E (T.G.obj X) n (contractingHomotopy T E X n x)) = x := by
  let A := E.obj (iterObj T.G (n + 2) (T.G.obj X))
  have h1 : contractingHomotopy T E X (n + 1) (cochainDiff T E (T.G.obj X) (n + 1) x) =
      A.add
        (abSum (fun i : Fin (n + 2) =>
          altSign (n + 2) (altSign i.val
            ((E.map (C.comp (faceMap T (n + 2) i.castSucc (T.G.obj X)) (extraDegen T (n + 2) X))).toFun x))))
        (altSign (n + 2) (altSign (n + 2)
          ((E.map (C.comp (faceMap T (n + 2) ⟨n + 2, Nat.lt_succ_self (n + 2)⟩ (T.G.obj X))
            (extraDegen T (n + 2) X))).toFun x))) := by
    have hStep : cochainDiff T E (T.G.obj X) (n + 1) x =
        (E.obj (iterObj T.G (n + 3) (T.G.obj X))).add
          (abSum (fun i : Fin (n + 2) =>
            altSign i.val ((E.map (faceMap T (n + 2) i.castSucc (T.G.obj X))).toFun x)))
          (altSign (n + 2) ((E.map (faceMap T (n + 2) ⟨n + 2, Nat.lt_succ_self (n + 2)⟩ (T.G.obj X))).toFun x)) := rfl
    dsimp only [contractingHomotopy]
    rw [hStep, (E.map (extraDegen T (n + 2) X)).map_add, altSign_add, abHom_abSum, abSum_altSign,
        abHom_altSign, E.map_comp]
    apply congrArg (fun t => A.add t _)
    refine abSum_congr (fun i => ?_)
    rw [abHom_altSign, E.map_comp]
  have hLast : altSign (n + 2) (altSign (n + 2)
      ((E.map (C.comp (faceMap T (n + 2) ⟨n + 2, Nat.lt_succ_self (n + 2)⟩ (T.G.obj X))
        (extraDegen T (n + 2) X))).toFun x)) = x := by
    rw [faceMap_extraDegen_last T X (n + 1), E.map_id, altSign_add_idx]
    dsimp only [altSign]
    have heven : (n + 2 + (n + 2)) % 2 = 0 := by omega
    simp [heven]
  have hFirst : abSum (fun i : Fin (n + 2) =>
        altSign (n + 2) (altSign i.val
          ((E.map (C.comp (faceMap T (n + 2) i.castSucc (T.G.obj X)) (extraDegen T (n + 2) X))).toFun x))) =
      A.neg (cochainDiff T E (T.G.obj X) n (contractingHomotopy T E X n x)) := by
    have hRHS : cochainDiff T E (T.G.obj X) n (contractingHomotopy T E X n x) =
        abSum (fun i : Fin (n + 2) =>
          altSign (i.val + (n + 1))
            ((E.map (C.comp (extraDegen T (n + 1) X) (faceMap T (n + 1) i (T.G.obj X)))).toFun x)) := by
      dsimp only [cochainDiff, contractingHomotopy]
      refine abSum_congr (fun i => ?_)
      rw [abHom_altSign, altSign_add_idx, E.map_comp]
    rw [hRHS]
    have hNeg : A.neg (abSum (fun i : Fin (n + 2) =>
          altSign (i.val + (n + 1))
            ((E.map (C.comp (extraDegen T (n + 1) X) (faceMap T (n + 1) i (T.G.obj X)))).toFun x))) =
        abSum (fun i : Fin (n + 2) =>
          A.neg (altSign (i.val + (n + 1))
            ((E.map (C.comp (extraDegen T (n + 1) X) (faceMap T (n + 1) i (T.G.obj X)))).toFun x))) := by
      have h1' : altSign 1 (abSum (fun i : Fin (n + 2) =>
            altSign (i.val + (n + 1))
              ((E.map (C.comp (extraDegen T (n + 1) X) (faceMap T (n + 1) i (T.G.obj X)))).toFun x))) =
          abSum (fun i : Fin (n + 2) =>
            altSign 1 (altSign (i.val + (n + 1))
              ((E.map (C.comp (extraDegen T (n + 1) X) (faceMap T (n + 1) i (T.G.obj X)))).toFun x))) :=
        abSum_altSign 1 _
      exact h1'
    rw [hNeg]
    refine abSum_congr (fun i => ?_)
    rw [faceMap_extraDegen_lt T X (n + 1) i, altSign_add_idx, ← altSign_succ]
    have hIdx : n + 2 + i.val = i.val + (n + 1) + 1 := by omega
    rw [hIdx]
  rw [h1, hLast, hFirst]
  calc
    A.add (A.add (A.neg (cochainDiff T E (T.G.obj X) n (contractingHomotopy T E X n x))) x)
        (cochainDiff T E (T.G.obj X) n (contractingHomotopy T E X n x))
        = A.add (A.add x (A.neg (cochainDiff T E (T.G.obj X) n (contractingHomotopy T E X n x))))
            (cochainDiff T E (T.G.obj X) n (contractingHomotopy T E X n x)) := by
          rw [A.add_comm _ x]
    _ = A.add x (A.add (A.neg (cochainDiff T E (T.G.obj X) n (contractingHomotopy T E X n x)))
          (cochainDiff T E (T.G.obj X) n (contractingHomotopy T E X n x))) := A.add_assoc _ _ _
    _ = A.add x A.zero := by rw [A.add_left_neg]
    _ = x := A.add_zero x

private theorem zero_cocycle_proj {C : Cat} (T : Comonad C) (E : ContraAbFunctor C)
    (X : C.Obj) (x : (E.obj (iterObj T.G 1 (T.G.obj X))).Carrier)
    (hcoc : cochainDiff T E (T.G.obj X) 0 x = (E.obj (iterObj T.G 2 (T.G.obj X))).zero) :
    x = (E.map (T.eps (T.G.obj X))).toFun ((E.map (T.delta X)).toFun x) := by
  have hApp : (E.map (extraDegen T 1 X)).toFun (cochainDiff T E (T.G.obj X) 0 x) =
      (E.obj (iterObj T.G 1 (T.G.obj X))).zero := by
    rw [hcoc]
    exact (E.map (extraDegen T 1 X)).map_zero
  have hDiff : cochainDiff T E (T.G.obj X) 0 x =
      (E.obj (iterObj T.G 2 (T.G.obj X))).add
        ((E.map (faceMap T 1 ⟨0, by omega⟩ (T.G.obj X))).toFun x)
        ((E.obj (iterObj T.G 2 (T.G.obj X))).neg
          ((E.map (faceMap T 1 ⟨1, by omega⟩ (T.G.obj X))).toFun x)) := by
    dsimp only [cochainDiff, abSum, altSign, Fin.castSucc]
    rw [(E.obj (iterObj T.G 2 (T.G.obj X))).zero_add]
    rfl
  have h0 : C.comp (faceMap T 1 ⟨0, by omega⟩ (T.G.obj X)) (extraDegen T 1 X) =
      C.comp (T.delta X) (T.eps (T.G.obj X)) :=
    faceMap_extraDegen_lt T X 0 ⟨0, Nat.zero_lt_one⟩
  have h1 : C.comp (faceMap T 1 ⟨1, by omega⟩ (T.G.obj X)) (extraDegen T 1 X) =
      C.id (iterObj T.G 1 (T.G.obj X)) :=
    faceMap_extraDegen_last T X 0
  have hLHS : (E.map (extraDegen T 1 X)).toFun (cochainDiff T E (T.G.obj X) 0 x) =
      (E.obj (iterObj T.G 1 (T.G.obj X))).add
        ((E.map (T.eps (T.G.obj X))).toFun ((E.map (T.delta X)).toFun x))
        ((E.obj (iterObj T.G 1 (T.G.obj X))).neg x) := by
    rw [hDiff, (E.map (extraDegen T 1 X)).map_add, (E.map (extraDegen T 1 X)).map_neg,
        ← E.map_comp, ← E.map_comp, h0, h1, E.map_id]
    have hComp : (E.map (C.comp (T.delta X) (T.eps (T.G.obj X)))).toFun x =
        (E.map (T.eps (T.G.obj X))).toFun ((E.map (T.delta X)).toFun x) :=
      E.map_comp (T.delta X) (T.eps (T.G.obj X)) x
    exact congrArg (fun t => (E.obj (iterObj T.G 1 (T.G.obj X))).add t
      ((E.obj (iterObj T.G 1 (T.G.obj X))).neg x)) hComp
  have hSumZero : (E.obj (iterObj T.G 1 (T.G.obj X))).add
        ((E.map (T.eps (T.G.obj X))).toFun ((E.map (T.delta X)).toFun x))
        ((E.obj (iterObj T.G 1 (T.G.obj X))).neg x) =
      (E.obj (iterObj T.G 1 (T.G.obj X))).zero :=
    hLHS.symm.trans hApp
  let u : (E.obj (iterObj T.G 1 (T.G.obj X))).Carrier :=
    (E.map (T.eps (T.G.obj X))).toFun ((E.map (T.delta X)).toFun x)
  calc
    x = (E.obj (iterObj T.G 1 (T.G.obj X))).add (E.obj (iterObj T.G 1 (T.G.obj X))).zero x :=
        ((E.obj (iterObj T.G 1 (T.G.obj X))).zero_add x).symm
    _ = (E.obj (iterObj T.G 1 (T.G.obj X))).add
          ((E.obj (iterObj T.G 1 (T.G.obj X))).add u ((E.obj (iterObj T.G 1 (T.G.obj X))).neg x)) x :=
        congrArg (fun t => (E.obj (iterObj T.G 1 (T.G.obj X))).add t x) hSumZero.symm
    _ = (E.obj (iterObj T.G 1 (T.G.obj X))).add u
          ((E.obj (iterObj T.G 1 (T.G.obj X))).add ((E.obj (iterObj T.G 1 (T.G.obj X))).neg x) x) :=
        (E.obj (iterObj T.G 1 (T.G.obj X))).add_assoc u _ x
    _ = (E.obj (iterObj T.G 1 (T.G.obj X))).add u (E.obj (iterObj T.G 1 (T.G.obj X))).zero :=
        congrArg ((E.obj (iterObj T.G 1 (T.G.obj X))).add u) ((E.obj (iterObj T.G 1 (T.G.obj X))).add_left_neg x)
    _ = u := (E.obj (iterObj T.G 1 (T.G.obj X))).add_zero u

/-! ### Part 4: Beck Modules Embed into Presheaf-Abelian Coefficients -/

private def beckCoeff {C : Cat} {A : C.Obj} (M : BeckMod C A) :
    ContraAbFunctor (SliceCat C A) where
  obj := M.homGrp
  map {X Y} f :=
    { toFun := fun u => cast (M.homCarrier_eq X).symm ((SliceCat C A).comp (cast (M.homCarrier_eq Y) u) f)
      map_zero := M.precomp_zero f
      map_add := M.precomp_add f
      map_neg := M.precomp_neg f }
  map_id X u := by
    have h1 : (SliceCat C A).comp (cast (M.homCarrier_eq X) u) ((SliceCat C A).id X) =
        cast (M.homCarrier_eq X) u := (SliceCat C A).comp_id _
    exact (congrArg (cast (M.homCarrier_eq X).symm) h1).trans (cast_cast _ _ u)
  map_comp {X Y Z} g f z := by
    have h1 : cast (M.homCarrier_eq Y)
          (cast (M.homCarrier_eq Y).symm ((SliceCat C A).comp (cast (M.homCarrier_eq Z) z) g)) =
        (SliceCat C A).comp (cast (M.homCarrier_eq Z) z) g := cast_cast _ _ _
    have h2 : (SliceCat C A).comp (cast (M.homCarrier_eq Z) z) ((SliceCat C A).comp g f) =
        (SliceCat C A).comp ((SliceCat C A).comp (cast (M.homCarrier_eq Z) z) g) f :=
      ((SliceCat C A).assoc (cast (M.homCarrier_eq Z) z) g f).symm
    exact congrArg (cast (M.homCarrier_eq X).symm) (h2.trans (congrArg (fun t => (SliceCat C A).comp t f) h1.symm))

/-! ### Part 5: Non-Abelian Witness (`VeeCat`) -/

private theorem no_internal_abGrp_veeCat (A : InternalAbGrp VeeCat) : False := by
  rcases A with ⟨⟨t, ht⟩, hterm, _, _, _, _⟩
  match t with
  | 0 =>
    rcases hterm (1 : Fin 3) with ⟨u, _⟩
    cases u.down with
    | inl h => exact Nat.noConfusion (congrArg Fin.val h)
    | inr h => exact Nat.noConfusion (congrArg Fin.val h)
  | 1 =>
    rcases hterm (2 : Fin 3) with ⟨u, _⟩
    cases u.down with
    | inl h => exact Nat.noConfusion (Nat.succ.inj (congrArg Fin.val h))
    | inr h => exact Nat.noConfusion (congrArg Fin.val h)
  | 2 =>
    rcases hterm (1 : Fin 3) with ⟨u, _⟩
    cases u.down with
    | inl h => exact Nat.noConfusion (Nat.succ.inj (congrArg Fin.val h))
    | inr h => exact Nat.noConfusion (congrArg Fin.val h)
  | n + 3 => omega

end OMA.P_mo_43259

theorem OMA.solution : type_of% @OMA.S_mo_43259.main :=
  ⟨fun _ T X =>
    ⟨OMA.P_mo_43259.face_face T X,
     OMA.P_mo_43259.degen_degen T X,
     OMA.P_mo_43259.face_degen_id T X,
     OMA.P_mo_43259.face_degen_lt T X,
     OMA.P_mo_43259.face_degen_gt T X⟩,
   fun _ T E =>
    ⟨OMA.P_mo_43259.cochainDiff_sq_zero T E,
     fun f n y => OMA.P_mo_43259.cochainDiff_nat T E f n y⟩,
   fun _ T E X =>
    ⟨OMA.P_mo_43259.contracting_homotopy_eq T E X,
     OMA.P_mo_43259.zero_cocycle_proj T E X⟩,
   fun _ _ M => ⟨OMA.P_mo_43259.beckCoeff M, fun _ => rfl⟩,
   ⟨OMA.P_mo_43259.no_internal_abGrp_veeCat,
    (fun h => absurd (congrArg Fin.val h) (by decide)),
    (by decide),
    rfl⟩⟩
