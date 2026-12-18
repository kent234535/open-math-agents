import OMAStatements.S_mo_166295

/-!
# Complete Constructive Proof of MathOverflow 166295

Proves all four pillars of `OMA.S_mo_166295.main` from first principles:
1. Well-definedness of `permAct`, `slideAct` (`i ≠ j`), `summandAct`, and `orientRevAct` on `π₂(M)`.
2. Exact classification `π₂(M) // Γ⁺ ≅ ℤ / gℤ` via `totalAug x mod g` for `g ≥ 2`.
3. Exact classification `π₂(M) // Γ^± ≅ ℤ / gcd(g, 2)ℤ` (order `2` for even `g`, trivial for odd `g`).
4. Concrete `T³` (`z3Group = ℤ³`) instantiations at `g = 3` and `g = 4`.
-/

open OMA.S_mo_166295

namespace OMA.P_mo_166295

/-! ## Section 1: Basic `evalCoord` and `totalAug` Algebra -/

private theorem foldl_add_shift {α : Type} (f : α → Int) (xs : List α) (a : Int) :
    xs.foldl (fun acc t => acc + f t) a = a + xs.foldl (fun acc t => acc + f t) 0 := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (a + f x), ih (0 + f x)]
    omega

private theorem foldl_cond_shift {α : Type} (P : α → Bool) (f : α → Int) (xs : List α) (a : Int) :
    xs.foldl (fun acc t => if P t then acc + f t else acc) a =
      a + xs.foldl (fun acc t => if P t then acc + f t else acc) 0 := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    cases hP : P x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih a
    · simp only [↓reduceIte]
      rw [ih (a + f x), ih (0 + f x)]
      omega

private theorem evalCoord_eq_foldl_bool {G : GroupData} {g : Nat} (x : FreePi2 G g)
    (ρ : G.Carrier) (i : Fin g) :
    evalCoord x ρ i =
      let _ := G.decEq
      x.foldl (fun acc t => if decide (t.2.1 = ρ ∧ t.2.2 = i) then acc + t.1 else acc) 0 := by
  let _ := G.decEq
  unfold evalCoord
  congr 1; funext acc t
  by_cases h : t.2.1 = ρ ∧ t.2.2 = i
  · simp [h]
  · simp [h]

private theorem evalCoord_nil {G : GroupData} {g : Nat} (ρ : G.Carrier) (i : Fin g) :
    evalCoord ([] : FreePi2 G g) ρ i = 0 := rfl

private theorem evalCoord_cons {G : GroupData} {g : Nat} (t : Int × G.Carrier × Fin g)
    (xs : FreePi2 G g) (ρ : G.Carrier) (i : Fin g) :
    let _ := G.decEq
    evalCoord (t :: xs) ρ i =
      (if t.2.1 = ρ ∧ t.2.2 = i then t.1 else 0) + evalCoord xs ρ i := by
  let _ := G.decEq
  rw [evalCoord_eq_foldl_bool, evalCoord_eq_foldl_bool]
  simp only [List.foldl_cons]
  by_cases h : t.2.1 = ρ ∧ t.2.2 = i
  · rw [if_pos h, if_pos (decide_eq_true h), Int.zero_add]
    exact foldl_cond_shift (fun s : Int × G.Carrier × Fin g => decide (s.2.1 = ρ ∧ s.2.2 = i))
      (fun s => s.1) xs t.1
  · rw [if_neg h, if_neg (by simp [h]), Int.zero_add]

private theorem evalCoord_append {G : GroupData} {g : Nat} (x y : FreePi2 G g)
    (ρ : G.Carrier) (i : Fin g) :
    evalCoord (x ++ y) ρ i = evalCoord x ρ i + evalCoord y ρ i := by
  induction x with
  | nil => simp [evalCoord_nil]
  | cons t xs ih =>
    let _ := G.decEq
    simp only [List.cons_append]
    rw [evalCoord_cons, evalCoord_cons, ih]
    omega

private theorem evalCoord_freeNeg {G : GroupData} {g : Nat} (x : FreePi2 G g)
    (ρ : G.Carrier) (i : Fin g) :
    evalCoord (freeNeg x) ρ i = -evalCoord x ρ i := by
  induction x with
  | nil => rfl
  | cons t xs ih =>
    let _ := G.decEq
    unfold freeNeg
    simp only [List.map_cons]
    change evalCoord ((-t.1, t.2.1, t.2.2) :: freeNeg xs) ρ i = -evalCoord (t :: xs) ρ i
    rw [evalCoord_cons, evalCoord_cons, ih]
    by_cases h : t.2.1 = ρ ∧ t.2.2 = i
    · rw [if_pos h, if_pos h]; dsimp only; omega
    · rw [if_neg h, if_neg h]; omega

private theorem evalCoord_freeSub {G : GroupData} {g : Nat} (x y : FreePi2 G g)
    (ρ : G.Carrier) (i : Fin g) :
    evalCoord (freeSub x y) ρ i = evalCoord x ρ i - evalCoord y ρ i := by
  unfold freeSub
  rw [evalCoord_append, evalCoord_freeNeg]
  omega

private theorem totalAug_nil {G : GroupData} {g : Nat} :
    totalAug ([] : FreePi2 G g) = 0 := rfl

private theorem totalAug_cons {G : GroupData} {g : Nat} (t : Int × G.Carrier × Fin g)
    (xs : FreePi2 G g) :
    totalAug (t :: xs) = t.1 + totalAug xs := by
  unfold totalAug
  simp only [List.foldl_cons, Int.zero_add]
  exact foldl_add_shift (fun s : Int × G.Carrier × Fin g => s.1) xs t.1

private theorem totalAug_append {G : GroupData} {g : Nat} (x y : FreePi2 G g) :
    totalAug (x ++ y) = totalAug x + totalAug y := by
  induction x with
  | nil => simp [totalAug_nil]
  | cons t xs ih =>
    simp only [List.cons_append]
    rw [totalAug_cons, totalAug_cons, ih]
    omega

private theorem totalAug_freeNeg {G : GroupData} {g : Nat} (x : FreePi2 G g) :
    totalAug (freeNeg x) = -totalAug x := by
  induction x with
  | nil => rfl
  | cons t xs ih =>
    unfold freeNeg
    simp only [List.map_cons]
    change totalAug ((-t.1, t.2.1, t.2.2) :: freeNeg xs) = -totalAug (t :: xs)
    rw [totalAug_cons, totalAug_cons, ih]
    omega

private theorem totalAug_freeSub {G : GroupData} {g : Nat} (x y : FreePi2 G g) :
    totalAug (freeSub x y) = totalAug x - totalAug y := by
  unfold freeSub
  rw [totalAug_append, totalAug_freeNeg]
  omega

private theorem totalAug_sphereGen (G : GroupData) {g : Nat} (k : Int) (i : Fin g) :
    totalAug (sphereGen G k i) = k := by
  unfold sphereGen
  rw [totalAug_cons, totalAug_nil]
  omega

private theorem mul_right_inv_eq (G : GroupData) (a : G.Carrier) :
    G.mul a (G.inv a) = G.one := by
  have h1 : G.mul (G.inv (G.inv a)) (G.inv a) = G.one := G.mul_left_inv (G.inv a)
  have h2 : G.inv (G.inv a) = a := by
    calc G.inv (G.inv a)
        = G.mul (G.inv (G.inv a)) G.one := (G.mul_one _).symm
      _ = G.mul (G.inv (G.inv a)) (G.mul (G.inv a) a) := by rw [← G.mul_left_inv a]
      _ = G.mul (G.mul (G.inv (G.inv a)) (G.inv a)) a := (G.mul_assoc _ _ _).symm
      _ = G.mul G.one a := by rw [h1]
      _ = a := G.one_mul a
  calc G.mul a (G.inv a) = G.mul (G.inv (G.inv a)) (G.inv a) := by rw [h2]
    _ = G.one := h1

private theorem mul_eq_iff_eq_mul_inv (G : GroupData) (a ρ γ : G.Carrier) :
    G.mul a ρ = γ ↔ a = G.mul γ (G.inv ρ) := by
  constructor
  · intro h
    calc a = G.mul a G.one := (G.mul_one a).symm
      _ = G.mul a (G.mul ρ (G.inv ρ)) := by rw [← mul_right_inv_eq G ρ]
      _ = G.mul (G.mul a ρ) (G.inv ρ) := (G.mul_assoc a ρ (G.inv ρ)).symm
      _ = G.mul γ (G.inv ρ) := by rw [h]
  · intro h
    rw [h, G.mul_assoc, G.mul_left_inv, G.mul_one]

private theorem groupAut_eq_iff {G : GroupData} (φ : GroupAut G) (a b : G.Carrier) :
    φ.toFun a = b ↔ a = φ.invFun b := by
  constructor
  · intro h; rw [← h, φ.left_inv]
  · intro h; rw [h, φ.right_inv]

private theorem finPerm_eq_iff {g : Nat} (σ : FinPerm g) (a b : Fin g) :
    σ.toFun a = b ↔ a = σ.invFun b := by
  constructor
  · intro h; rw [← h, σ.left_inv]
  · intro h; rw [h, σ.right_inv]

/-! ## Section 2: Pillar 1 — Well-Definedness of All Four Generator Families on `π₂(M)` -/

private theorem evalCoord_permAct {G : GroupData} {g : Nat} (σ : FinPerm g) (φ : GroupAut G)
    (x : FreePi2 G g) (ρ : G.Carrier) (k : Fin g) :
    evalCoord (permAct σ φ x) ρ k = evalCoord x (φ.invFun ρ) (σ.invFun k) := by
  induction x with
  | nil => rfl
  | cons t xs ih =>
    let _ := G.decEq
    unfold permAct
    simp only [List.map_cons]
    change evalCoord ((t.1, φ.toFun t.2.1, σ.toFun t.2.2) :: permAct σ φ xs) ρ k =
      evalCoord (t :: xs) (φ.invFun ρ) (σ.invFun k)
    rw [evalCoord_cons, evalCoord_cons, ih]
    have hiff : (φ.toFun t.2.1 = ρ ∧ σ.toFun t.2.2 = k) ↔
        (t.2.1 = φ.invFun ρ ∧ t.2.2 = σ.invFun k) :=
      ⟨fun ⟨h1, h2⟩ => ⟨(groupAut_eq_iff φ _ _).mp h1, (finPerm_eq_iff σ _ _).mp h2⟩,
       fun ⟨h1, h2⟩ => ⟨(groupAut_eq_iff φ _ _).mpr h1, (finPerm_eq_iff σ _ _).mpr h2⟩⟩
    by_cases h : t.2.1 = φ.invFun ρ ∧ t.2.2 = σ.invFun k
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]

private theorem evalCoord_summandAct {G : GroupData} {g : Nat} (φ : GroupAut G)
    (x : FreePi2 G g) (ρ : G.Carrier) (k : Fin g) :
    evalCoord (summandAct φ x) ρ k = evalCoord x (φ.invFun ρ) k := by
  induction x with
  | nil => rfl
  | cons t xs ih =>
    let _ := G.decEq
    unfold summandAct
    simp only [List.map_cons]
    change evalCoord ((t.1, φ.toFun t.2.1, t.2.2) :: summandAct φ xs) ρ k =
      evalCoord (t :: xs) (φ.invFun ρ) k
    rw [evalCoord_cons, evalCoord_cons, ih]
    have hiff : (φ.toFun t.2.1 = ρ ∧ t.2.2 = k) ↔ (t.2.1 = φ.invFun ρ ∧ t.2.2 = k) :=
      ⟨fun ⟨h1, h2⟩ => ⟨(groupAut_eq_iff φ _ _).mp h1, h2⟩,
       fun ⟨h1, h2⟩ => ⟨(groupAut_eq_iff φ _ _).mpr h1, h2⟩⟩
    by_cases h : t.2.1 = φ.invFun ρ ∧ t.2.2 = k
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]

private theorem evalCoord_orientRevAct {G : GroupData} {g : Nat} (φ : GroupAut G)
    (x : FreePi2 G g) (ρ : G.Carrier) (k : Fin g) :
    evalCoord (orientRevAct φ x) ρ k = -evalCoord x (φ.invFun ρ) k := by
  induction x with
  | nil => rfl
  | cons t xs ih =>
    let _ := G.decEq
    unfold orientRevAct
    simp only [List.map_cons]
    change evalCoord ((-t.1, φ.toFun t.2.1, t.2.2) :: orientRevAct φ xs) ρ k =
      -evalCoord (t :: xs) (φ.invFun ρ) k
    rw [evalCoord_cons, evalCoord_cons, ih]
    have hiff : (φ.toFun t.2.1 = ρ ∧ t.2.2 = k) ↔ (t.2.1 = φ.invFun ρ ∧ t.2.2 = k) :=
      ⟨fun ⟨h1, h2⟩ => ⟨(groupAut_eq_iff φ _ _).mp h1, h2⟩,
       fun ⟨h1, h2⟩ => ⟨(groupAut_eq_iff φ _ _).mpr h1, h2⟩⟩
    by_cases h : t.2.1 = φ.invFun ρ ∧ t.2.2 = k
    · rw [if_pos (hiff.mpr h), if_pos h]; dsimp only; omega
    · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]; omega

private theorem evalCoord_slideAct_ne {G : GroupData} {g : Nat} (i j : Fin g)
    (ρ : G.Carrier) (φ : GroupAut G) (x : FreePi2 G g) (γ : G.Carrier) (k : Fin g) (hki : k ≠ i) :
    evalCoord (slideAct i j ρ φ x) γ k = evalCoord x (φ.invFun γ) k := by
  induction x with
  | nil => rfl
  | cons t xs ih =>
    let _ := G.decEq
    unfold slideAct
    simp only [List.flatMap_cons]
    change evalCoord ((if t.2.2 = i then [(t.1, G.mul (φ.toFun t.2.1) ρ, i)]
      else if t.2.2 = j then
        [(t.1, φ.toFun t.2.1, j), (t.1, φ.toFun t.2.1, i), (-t.1, G.mul (φ.toFun t.2.1) ρ, i)]
      else [(t.1, φ.toFun t.2.1, t.2.2)]) ++ slideAct i j ρ φ xs) γ k =
      evalCoord (t :: xs) (φ.invFun γ) k
    rw [evalCoord_append, ih, evalCoord_cons]
    by_cases hti : t.2.2 = i
    · rw [if_pos hti, evalCoord_cons, evalCoord_nil]
      have h1 : ¬ (G.mul (φ.toFun t.2.1) ρ = γ ∧ i = k) := fun ⟨_, h⟩ => hki h.symm
      have h2 : ¬ (t.2.1 = φ.invFun γ ∧ t.2.2 = k) := fun ⟨_, h⟩ => hki (h.symm.trans hti)
      rw [if_neg h1, if_neg h2]; omega
    · rw [if_neg hti]
      by_cases htj : t.2.2 = j
      · rw [if_pos htj, evalCoord_cons, evalCoord_cons, evalCoord_cons, evalCoord_nil]
        have hno1 : ¬ (φ.toFun t.2.1 = γ ∧ i = k) := fun ⟨_, h⟩ => hki h.symm
        have hno2 : ¬ (G.mul (φ.toFun t.2.1) ρ = γ ∧ i = k) := fun ⟨_, h⟩ => hki h.symm
        rw [if_neg hno1, if_neg hno2]
        have hiff : (φ.toFun t.2.1 = γ ∧ j = k) ↔ (t.2.1 = φ.invFun γ ∧ t.2.2 = k) := by
          rw [htj]
          exact ⟨fun ⟨h1, h2⟩ => ⟨(groupAut_eq_iff φ _ _).mp h1, h2⟩,
                 fun ⟨h1, h2⟩ => ⟨(groupAut_eq_iff φ _ _).mpr h1, h2⟩⟩
        by_cases h : t.2.1 = φ.invFun γ ∧ t.2.2 = k
        · rw [if_pos (hiff.mpr h), if_pos h]; omega
        · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]; omega
      · rw [if_neg htj, evalCoord_cons, evalCoord_nil]
        have hiff : (φ.toFun t.2.1 = γ ∧ t.2.2 = k) ↔ (t.2.1 = φ.invFun γ ∧ t.2.2 = k) :=
          ⟨fun ⟨h1, h2⟩ => ⟨(groupAut_eq_iff φ _ _).mp h1, h2⟩,
           fun ⟨h1, h2⟩ => ⟨(groupAut_eq_iff φ _ _).mpr h1, h2⟩⟩
        by_cases h : t.2.1 = φ.invFun γ ∧ t.2.2 = k
        · rw [if_pos (hiff.mpr h), if_pos h]; omega
        · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]; omega

private theorem evalCoord_slideAct_eq {G : GroupData} {g : Nat} (i j : Fin g) (hij : i ≠ j)
    (ρ : G.Carrier) (φ : GroupAut G) (x : FreePi2 G g) (γ : G.Carrier) :
    let γ' := φ.invFun (G.mul γ (G.inv ρ))
    evalCoord (slideAct i j ρ φ x) γ i =
      evalCoord x (φ.invFun γ) j + (evalCoord x γ' i - evalCoord x γ' j) := by
  intro γ'
  induction x with
  | nil => simp [slideAct, evalCoord_nil]
  | cons t xs ih =>
    let _ := G.decEq
    unfold slideAct
    simp only [List.flatMap_cons]
    change evalCoord ((if t.2.2 = i then [(t.1, G.mul (φ.toFun t.2.1) ρ, i)]
      else if t.2.2 = j then
        [(t.1, φ.toFun t.2.1, j), (t.1, φ.toFun t.2.1, i), (-t.1, G.mul (φ.toFun t.2.1) ρ, i)]
      else [(t.1, φ.toFun t.2.1, t.2.2)]) ++ slideAct i j ρ φ xs) γ i =
      evalCoord (t :: xs) (φ.invFun γ) j +
        (evalCoord (t :: xs) γ' i - evalCoord (t :: xs) γ' j)
    rw [evalCoord_append, ih, evalCoord_cons, evalCoord_cons, evalCoord_cons]
    have hmul_iff : G.mul (φ.toFun t.2.1) ρ = γ ↔ t.2.1 = γ' := by
      rw [mul_eq_iff_eq_mul_inv, groupAut_eq_iff]
    by_cases hti : t.2.2 = i
    · rw [if_pos hti, evalCoord_cons, evalCoord_nil]
      have hnej : t.2.2 ≠ j := fun h => hij (hti.symm.trans h)
      have h1 : ¬ (t.2.1 = φ.invFun γ ∧ t.2.2 = j) := fun ⟨_, h⟩ => hnej h
      have h2 : ¬ (t.2.1 = γ' ∧ t.2.2 = j) := fun ⟨_, h⟩ => hnej h
      rw [if_neg h1, if_neg h2]
      by_cases hg' : t.2.1 = γ'
      · rw [if_pos ⟨hmul_iff.mpr hg', rfl⟩, if_pos ⟨hg', hti⟩]; omega
      · rw [if_neg (fun h => hg' (hmul_iff.mp h.1)), if_neg (fun h => hg' h.1)]; omega
    · rw [if_neg hti]
      by_cases htj : t.2.2 = j
      · rw [if_pos htj, evalCoord_cons, evalCoord_cons, evalCoord_cons, evalCoord_nil]
        have hno_j : ¬ (φ.toFun t.2.1 = γ ∧ j = i) := fun ⟨_, h⟩ => hij h.symm
        have hno_i : ¬ (t.2.1 = γ' ∧ t.2.2 = i) := fun ⟨_, h⟩ => hti h
        rw [if_neg hno_j, if_neg hno_i]
        have hphi_iff : φ.toFun t.2.1 = γ ↔ t.2.1 = φ.invFun γ := groupAut_eq_iff φ _ _
        by_cases hg1 : t.2.1 = φ.invFun γ <;> by_cases hg2 : t.2.1 = γ'
        · rw [if_pos ⟨hphi_iff.mpr hg1, rfl⟩, if_pos ⟨hmul_iff.mpr hg2, rfl⟩,
              if_pos ⟨hg1, htj⟩, if_pos ⟨hg2, htj⟩]; dsimp only; omega
        · rw [if_pos ⟨hphi_iff.mpr hg1, rfl⟩, if_neg (fun h => hg2 (hmul_iff.mp h.1)),
              if_pos ⟨hg1, htj⟩, if_neg (fun h => hg2 h.1)]; dsimp only; omega
        · rw [if_neg (fun h => hg1 (hphi_iff.mp h.1)), if_pos ⟨hmul_iff.mpr hg2, rfl⟩,
              if_neg (fun h => hg1 h.1), if_pos ⟨hg2, htj⟩]; dsimp only; omega
        · rw [if_neg (fun h => hg1 (hphi_iff.mp h.1)), if_neg (fun h => hg2 (hmul_iff.mp h.1)),
              if_neg (fun h => hg1 h.1), if_neg (fun h => hg2 h.1)]; omega
      · rw [if_neg htj, evalCoord_cons, evalCoord_nil]
        have h1 : ¬ (φ.toFun t.2.1 = γ ∧ t.2.2 = i) := fun ⟨_, h⟩ => hti h
        have h2 : ¬ (t.2.1 = φ.invFun γ ∧ t.2.2 = j) := fun ⟨_, h⟩ => htj h
        have h3 : ¬ (t.2.1 = γ' ∧ t.2.2 = i) := fun ⟨_, h⟩ => hti h
        have h4 : ¬ (t.2.1 = γ' ∧ t.2.2 = j) := fun ⟨_, h⟩ => htj h
        rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]; omega

private theorem pillar1_well_defined (G : GroupData) (g : Nat) (x y : FreePi2 G g)
    (hxy : Pi2Eq x y) :
    (∀ (σ : FinPerm g) (φ : GroupAut G), Pi2Eq (permAct σ φ x) (permAct σ φ y)) ∧
    (∀ (i j : Fin g), i ≠ j → ∀ (ρ : G.Carrier) (φ : GroupAut G),
      Pi2Eq (slideAct i j ρ φ x) (slideAct i j ρ φ y)) ∧
    (∀ (φ : GroupAut G), Pi2Eq (summandAct φ x) (summandAct φ y)) ∧
    (∀ (φ : GroupAut G), Pi2Eq (orientRevAct φ x) (orientRevAct φ y)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro σ φ ρ a b
    rw [evalCoord_permAct, evalCoord_permAct, evalCoord_permAct, evalCoord_permAct]
    exact hxy (φ.invFun ρ) (σ.invFun a) (σ.invFun b)
  · intro i j hij ρ φ γ a b
    have hval : ∀ k : Fin g,
        evalCoord (slideAct i j ρ φ x) γ k - evalCoord (slideAct i j ρ φ y) γ k =
          evalCoord x (φ.invFun γ) j - evalCoord y (φ.invFun γ) j := fun k => by
      by_cases hki : k = i
      · rw [hki, evalCoord_slideAct_eq i j hij ρ φ x γ, evalCoord_slideAct_eq i j hij ρ φ y γ]
        have hcancel := hxy (φ.invFun (G.mul γ (G.inv ρ))) i j
        omega
      · rw [evalCoord_slideAct_ne i j ρ φ x γ k hki,
            evalCoord_slideAct_ne i j ρ φ y γ k hki]
        exact hxy (φ.invFun γ) k j
    rw [hval a, hval b]
  · intro φ ρ a b
    rw [evalCoord_summandAct, evalCoord_summandAct, evalCoord_summandAct, evalCoord_summandAct]
    exact hxy (φ.invFun ρ) a b
  · intro φ ρ a b
    rw [evalCoord_orientRevAct, evalCoord_orientRevAct, evalCoord_orientRevAct,
        evalCoord_orientRevAct]
    have h := hxy (φ.invFun ρ) a b
    omega

/-! ## Section 3: Augmentation Invariant & Divisibility (Forward Direction) -/

private theorem totalAug_permAct {G : GroupData} {g : Nat} (σ : FinPerm g) (φ : GroupAut G)
    (x : FreePi2 G g) : totalAug (permAct σ φ x) = totalAug x := by
  induction x with
  | nil => rfl
  | cons t xs ih =>
    unfold permAct
    simp only [List.map_cons]
    change totalAug ((t.1, φ.toFun t.2.1, σ.toFun t.2.2) :: permAct σ φ xs) = totalAug (t :: xs)
    rw [totalAug_cons, totalAug_cons, ih]

private theorem totalAug_summandAct {G : GroupData} {g : Nat} (φ : GroupAut G)
    (x : FreePi2 G g) : totalAug (summandAct φ x) = totalAug x := by
  induction x with
  | nil => rfl
  | cons t xs ih =>
    unfold summandAct
    simp only [List.map_cons]
    change totalAug ((t.1, φ.toFun t.2.1, t.2.2) :: summandAct φ xs) = totalAug (t :: xs)
    rw [totalAug_cons, totalAug_cons, ih]

private theorem totalAug_orientRevAct {G : GroupData} {g : Nat} (φ : GroupAut G)
    (x : FreePi2 G g) : totalAug (orientRevAct φ x) = -totalAug x := by
  induction x with
  | nil => rfl
  | cons t xs ih =>
    unfold orientRevAct
    simp only [List.map_cons]
    change totalAug ((-t.1, φ.toFun t.2.1, t.2.2) :: orientRevAct φ xs) = -totalAug (t :: xs)
    rw [totalAug_cons, totalAug_cons, ih]
    omega

private theorem totalAug_slideAct {G : GroupData} {g : Nat} (i j : Fin g)
    (ρ : G.Carrier) (φ : GroupAut G) (x : FreePi2 G g) :
    totalAug (slideAct i j ρ φ x) = totalAug x := by
  induction x with
  | nil => rfl
  | cons t xs ih =>
    unfold slideAct
    simp only [List.flatMap_cons]
    change totalAug ((if t.2.2 = i then [(t.1, G.mul (φ.toFun t.2.1) ρ, i)]
      else if t.2.2 = j then
        [(t.1, φ.toFun t.2.1, j), (t.1, φ.toFun t.2.1, i), (-t.1, G.mul (φ.toFun t.2.1) ρ, i)]
      else [(t.1, φ.toFun t.2.1, t.2.2)]) ++ slideAct i j ρ φ xs) = totalAug (t :: xs)
    rw [totalAug_append, ih, totalAug_cons]
    by_cases hti : t.2.2 = i
    · rw [if_pos hti, totalAug_cons, totalAug_nil]; omega
    · rw [if_neg hti]
      by_cases htj : t.2.2 = j
      · rw [if_pos htj, totalAug_cons, totalAug_cons, totalAug_cons, totalAug_nil]; omega
      · rw [if_neg htj, totalAug_cons, totalAug_nil]; omega

private def finIntSum : ∀ {n : Nat}, (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => f ⟨0, Nat.zero_lt_succ n⟩ + finIntSum (fun i : Fin n => f i.succ)

private theorem finIntSum_const (n : Nat) (c : Int) :
    finIntSum (fun (_ : Fin n) => c) = (n : Int) * c := by
  induction n with
  | zero => simp [finIntSum]
  | succ n ih =>
    change c + finIntSum (fun (_ : Fin n) => c) = ((n + 1 : Nat) : Int) * c
    rw [ih]
    have hcast : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    rw [hcast, Int.add_mul, Int.one_mul]
    omega

private theorem finIntSum_add {n : Nat} (f h : Fin n → Int) :
    finIntSum (fun i => f i + h i) = finIntSum f + finIntSum h := by
  induction n with
  | zero => simp [finIntSum]
  | succ n ih =>
    change (f 0 + h 0) + finIntSum (fun i : Fin n => f i.succ + h i.succ) =
      (f 0 + finIntSum (fun i : Fin n => f i.succ)) +
      (h 0 + finIntSum (fun i : Fin n => h i.succ))
    rw [ih]; omega

private theorem finIntSum_delta {n : Nat} (k : Fin n) (c : Int) :
    finIntSum (fun i : Fin n => if i = k then c else 0) = c := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    cases k using Fin.cases with
    | zero =>
      change (if (0 : Fin (n + 1)) = 0 then c else 0) +
        finIntSum (fun i : Fin n => if i.succ = (0 : Fin (n + 1)) then c else 0) = c
      rw [if_pos rfl]
      have hrest : (fun i : Fin n => if i.succ = (0 : Fin (n + 1)) then c else 0) =
          (fun _ => 0) := funext fun i => if_neg (Fin.succ_ne_zero i)
      rw [hrest, finIntSum_const]; omega
    | succ k' =>
      change (if (0 : Fin (n + 1)) = k'.succ then c else 0) +
        finIntSum (fun i : Fin n => if i.succ = k'.succ then c else 0) = c
      rw [if_neg (Fin.succ_ne_zero k').symm]
      have hrest : (fun i : Fin n => if i.succ = k'.succ then c else 0) =
          (fun i : Fin n => if i = k' then c else 0) := funext fun i => by
        by_cases h : i = k'
        · rw [h, if_pos rfl, if_pos rfl]
        · rw [if_neg (fun heq => h (Fin.succ_inj.mp heq)), if_neg h]
      rw [hrest, ih k']; omega

private def augAt {G : GroupData} {g : Nat} (x : FreePi2 G g) (ρ : G.Carrier) : Int :=
  finIntSum (fun i : Fin g => evalCoord x ρ i)

private theorem augAt_cons {G : GroupData} {g : Nat} (t : Int × G.Carrier × Fin g)
    (xs : FreePi2 G g) (ρ : G.Carrier) :
    let _ := G.decEq
    augAt (t :: xs) ρ = (if t.2.1 = ρ then t.1 else 0) + augAt xs ρ := by
  let _ := G.decEq
  unfold augAt
  have hfn : (fun i : Fin g => evalCoord (t :: xs) ρ i) =
      (fun i : Fin g => (if t.2.1 = ρ ∧ t.2.2 = i then t.1 else 0) + evalCoord xs ρ i) :=
    funext fun i => evalCoord_cons t xs ρ i
  rw [hfn, finIntSum_add]
  congr 1
  by_cases hρ : t.2.1 = ρ
  · rw [if_pos hρ]
    have hfn2 : (fun i : Fin g => if t.2.1 = ρ ∧ t.2.2 = i then t.1 else 0) =
        (fun i : Fin g => if i = t.2.2 then t.1 else 0) := funext fun i => by
      by_cases hi : i = t.2.2
      · rw [if_pos ⟨hρ, hi.symm⟩, if_pos hi]
      · rw [if_neg (fun h => hi h.2.symm), if_neg hi]
    rw [hfn2, finIntSum_delta]
  · rw [if_neg hρ]
    have hfn2 : (fun i : Fin g => if t.2.1 = ρ ∧ t.2.2 = i then t.1 else 0) =
        (fun _ => 0) := funext fun _ => if_neg (fun h => hρ h.1)
    rw [hfn2, finIntSum_const]; omega

private def dedupList {α : Type} (dec : DecidableEq α) : List α → List α
  | [] => []
  | a :: xs =>
    letI := dec
    let rest := dedupList dec xs
    if a ∈ rest then rest else a :: rest

private theorem mem_dedupList {α : Type} (dec : DecidableEq α) (xs : List α) (a : α) :
    a ∈ dedupList dec xs ↔ a ∈ xs := by
  let _ := dec
  induction xs generalizing a with
  | nil => simp [dedupList]
  | cons x xs ih =>
    simp only [dedupList]
    by_cases h : x ∈ dedupList dec xs
    · rw [if_pos h]
      have hx : x ∈ xs := (ih x).mp h
      constructor
      · intro ha; exact List.mem_cons_of_mem x ((ih a).mp ha)
      · intro ha; rcases List.mem_cons.mp ha with rfl | h'
        · exact h
        · exact (ih a).mpr h'
    · rw [if_neg h]
      constructor
      · intro ha; rcases List.mem_cons.mp ha with rfl | h'
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem x ((ih a).mp h')
      · intro ha; rcases List.mem_cons.mp ha with rfl | h'
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem x ((ih a).mpr h')

private theorem nodup_dedupList {α : Type} (dec : DecidableEq α) (xs : List α) :
    (dedupList dec xs).Nodup := by
  let _ := dec
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [dedupList]
    by_cases h : x ∈ dedupList dec xs
    · rw [if_pos h]; exact ih
    · rw [if_neg h]; exact List.nodup_cons.mpr ⟨h, ih⟩

private def listIntSum {α : Type} (f : α → Int) : List α → Int
  | [] => 0
  | a :: xs => f a + listIntSum f xs

private theorem listIntSum_add {α : Type} (f h : α → Int) (xs : List α) :
    listIntSum (fun a => f a + h a) xs = listIntSum f xs + listIntSum h xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [listIntSum]
    rw [ih]; omega

private theorem listIntSum_delta {α : Type} (dec : DecidableEq α) (xs : List α) (hnodup : xs.Nodup)
    (b : α) (c : Int) :
    let _ := dec
    listIntSum (fun a => if b = a then c else 0) xs = if b ∈ xs then c else 0 := by
  let _ := dec
  induction xs with
  | nil => simp [listIntSum]
  | cons a xs ih =>
    rcases List.nodup_cons.mp hnodup with ⟨ha_not, hnd⟩
    simp only [listIntSum]
    rw [ih hnd]
    by_cases hba : b = a
    · subst hba
      rw [if_pos rfl, if_neg ha_not, if_pos (List.mem_cons_self ..)]; omega
    · rw [if_neg hba, Int.zero_add]
      by_cases hmem : b ∈ xs
      · rw [if_pos hmem, if_pos (List.mem_cons_of_mem a hmem)]
      · rw [if_neg hmem, if_neg (by simp [hba, hmem])]

private theorem listIntSum_augAt_eq_totalAug {G : GroupData} {g : Nat}
    (x : FreePi2 G g) (L : List G.Carrier) (hnd : L.Nodup)
    (hcov : ∀ t, t ∈ x → t.2.1 ∈ L) :
    listIntSum (fun ρ => augAt x ρ) L = totalAug x := by
  let _ := G.decEq
  induction x with
  | nil =>
    rw [totalAug_nil]
    induction L with
    | nil => rfl
    | cons a ls ih =>
      simp only [listIntSum]
      have h0 : augAt ([] : FreePi2 G g) a = 0 := by
        unfold augAt
        have : (fun i : Fin g => evalCoord ([] : FreePi2 G g) a i) = fun _ => 0 := rfl
        rw [this, finIntSum_const]; omega
      rw [h0, ih (List.nodup_cons.mp hnd).2 (fun _ ht => nomatch ht)]; omega
  | cons t xs ih =>
    rw [totalAug_cons]
    have hfn : (fun ρ => augAt (t :: xs) ρ) =
        (fun ρ => (if t.2.1 = ρ then t.1 else 0) + augAt xs ρ) :=
      funext fun ρ => augAt_cons t xs ρ
    rw [hfn, listIntSum_add, listIntSum_delta G.decEq L hnd t.2.1 t.1]
    have hmem : t.2.1 ∈ L := hcov t (List.mem_cons_self ..)
    rw [if_pos hmem, ih (fun s hs => hcov s (List.mem_cons_of_mem t hs))]

private theorem totalAug_pi2_zero {G : GroupData} {g : Nat} (hg : 0 < g)
    (x : FreePi2 G g) (hx : Pi2Eq x []) : (g : Int) ∣ totalAug x := by
  let s0 : Fin g := ⟨0, hg⟩
  let L := dedupList G.decEq (x.map fun t => t.2.1)
  have hnd : L.Nodup := nodup_dedupList G.decEq _
  have hcov : ∀ t, t ∈ x → t.2.1 ∈ L := fun t ht =>
    (mem_dedupList G.decEq _ _).mpr (List.mem_map.mpr ⟨t, ht, rfl⟩)
  have hsum : listIntSum (fun ρ => augAt x ρ) L = totalAug x :=
    listIntSum_augAt_eq_totalAug x L hnd hcov
  have hconst : ∀ ρ : G.Carrier, augAt x ρ = (g : Int) * evalCoord x ρ s0 := fun ρ => by
    unfold augAt
    have hfn : (fun i : Fin g => evalCoord x ρ i) = (fun _ => evalCoord x ρ s0) := funext fun i => by
      have h := hx ρ i s0
      rw [evalCoord_nil, evalCoord_nil] at h
      omega
    rw [hfn, finIntSum_const]
  have hmul : ∀ ls : List G.Carrier,
      listIntSum (fun ρ => augAt x ρ) ls = (g : Int) * listIntSum (fun ρ => evalCoord x ρ s0) ls := by
    intro ls; induction ls with
    | nil => simp [listIntSum]
    | cons a ls ih =>
      simp only [listIntSum]
      rw [hconst a, ih, Int.mul_add]
  refine ⟨listIntSum (fun ρ => evalCoord x ρ s0) L, ?_⟩
  rw [← hsum, hmul L]

private theorem dvd_of_pi2_eq {G : GroupData} {g : Nat} (hg : 0 < g)
    {x y : FreePi2 G g} (hxy : Pi2Eq x y) : (g : Int) ∣ (totalAug y - totalAug x) := by
  have hzero : Pi2Eq (freeSub y x) [] := fun ρ i j => by
    rw [evalCoord_freeSub, evalCoord_freeSub, evalCoord_nil, evalCoord_nil]
    have h := hxy ρ i j
    omega
  have hdvd := totalAug_pi2_zero hg (freeSub y x) hzero
  rwa [totalAug_freeSub] at hdvd

private theorem inCoinv_dvd_forward (G : GroupData) (g : Nat) (hg : 0 < g) (allowRev : Bool)
    (x : FreePi2 G g) (hx : InCoinvSubgroup G g allowRev x) :
    (if allowRev then (Nat.gcd g 2 : Int) else (g : Int)) ∣ totalAug x := by
  induction hx with
  | of_pi2_zero y hy =>
    rcases totalAug_pi2_zero hg y hy with ⟨q, hq⟩
    cases allowRev with
    | false => exact ⟨q, hq⟩
    | true =>
      simp only [↓reduceIte]
      rcases Nat.gcd_dvd_left g 2 with ⟨k, hk⟩
      refine ⟨(k : Int) * q, ?_⟩
      have hgmul : (g : Int) = (Nat.gcd g 2 : Int) * (k : Int) := by
        have hcast : ((Nat.gcd g 2 * k : Nat) : Int) = (Nat.gcd g 2 : Int) * (k : Int) :=
          Int.natCast_mul _ _
        rw [← hcast, ← hk]
      rw [hq, hgmul, Int.mul_assoc]
  | of_pi2_eq hxy _ ih =>
    rcases dvd_of_pi2_eq hg hxy with ⟨q, hq⟩
    cases allowRev with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at ih ⊢
      rcases ih with ⟨p, hp⟩
      refine ⟨p + q, ?_⟩
      rw [Int.mul_add, ← hp, ← hq]; omega
    | true =>
      simp only [↓reduceIte] at ih ⊢
      rcases ih with ⟨p, hp⟩
      rcases Nat.gcd_dvd_left g 2 with ⟨k, hk⟩
      have hgmul : (g : Int) = (Nat.gcd g 2 : Int) * (k : Int) := by
        have hcast : ((Nat.gcd g 2 * k : Nat) : Int) = (Nat.gcd g 2 : Int) * (k : Int) :=
          Int.natCast_mul _ _
        rw [← hcast, ← hk]
      refine ⟨p + (k : Int) * q, ?_⟩
      rw [Int.mul_add, ← hp, ← Int.mul_assoc, ← hgmul, ← hq]; omega
  | of_perm σ φ a =>
    rw [totalAug_freeSub, totalAug_permAct, Int.sub_self]
    exact ⟨0, by simp⟩
  | of_slide i j _ ρ φ a =>
    rw [totalAug_freeSub, totalAug_slideAct, Int.sub_self]
    exact ⟨0, by simp⟩
  | of_summand φ a =>
    rw [totalAug_freeSub, totalAug_summandAct, Int.sub_self]
    exact ⟨0, by simp⟩
  | of_orientRev hrev φ a =>
    rw [hrev]
    simp only [↓reduceIte]
    rw [totalAug_freeSub, totalAug_orientRevAct]
    rcases Nat.gcd_dvd_right g 2 with ⟨k, hk⟩
    refine ⟨(k : Int) * totalAug a, ?_⟩
    have h2 : (2 : Int) = (Nat.gcd g 2 : Int) * (k : Int) := by
      have hcast : ((Nat.gcd g 2 * k : Nat) : Int) = (Nat.gcd g 2 : Int) * (k : Int) :=
        Int.natCast_mul _ _
      rw [← hcast, ← hk]
      rfl
    have hsub : totalAug a - -totalAug a = 2 * totalAug a := by omega
    rw [hsub, h2, Int.mul_assoc]
  | add _ _ ih1 ih2 =>
    rw [totalAug_append]
    rcases ih1 with ⟨q1, h1⟩; rcases ih2 with ⟨q2, h2⟩
    exact ⟨q1 + q2, by rw [h1, h2, Int.mul_add]⟩
  | neg _ ih =>
    rw [totalAug_freeNeg]
    rcases ih with ⟨q, hq⟩
    exact ⟨-q, by rw [hq, Int.mul_neg]⟩

/-! ## Section 4: Reduction to `[S₀]` & Exactness (Backward Direction) -/

private def idAut (G : GroupData) : GroupAut G where
  toFun := fun a => a
  invFun := fun a => a
  map_one := rfl
  map_mul := fun _ _ => rfl
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private def swapPerm (g : Nat) (a b : Fin g) : FinPerm g where
  toFun := fun k => if k = a then b else if k = b then a else k
  invFun := fun k => if k = a then b else if k = b then a else k
  left_inv := fun k => by
    by_cases hka : k = a
    · subst hka
      by_cases hab : k = b
      · subst hab; simp
      · rw [if_pos rfl, if_neg (Ne.symm hab), if_pos rfl]
    · rw [if_neg hka]
      by_cases hkb : k = b
      · subst hkb; rw [if_pos rfl, if_pos rfl]
      · rw [if_neg hkb, if_neg hka, if_neg hkb]
  right_inv := fun k => by
    by_cases hka : k = a
    · subst hka
      by_cases hab : k = b
      · subst hab; simp
      · rw [if_pos rfl, if_neg (Ne.symm hab), if_pos rfl]
    · rw [if_neg hka]
      by_cases hkb : k = b
      · subst hkb; rw [if_pos rfl, if_pos rfl]
      · rw [if_neg hkb, if_neg hka, if_neg hkb]

private theorem coinvEq_of_pi2Eq {G : GroupData} {g : Nat} {allowRev : Bool}
    {x y : FreePi2 G g} (hxy : Pi2Eq x y) : CoinvEq G g allowRev x y := by
  apply InCoinvSubgroup.of_pi2_zero
  intro ρ i j
  rw [evalCoord_freeSub, evalCoord_freeSub, evalCoord_nil, evalCoord_nil]
  have h := hxy ρ i j
  omega

private theorem coinvEq_symm {G : GroupData} {g : Nat} {allowRev : Bool}
    {x y : FreePi2 G g} (h : CoinvEq G g allowRev x y) : CoinvEq G g allowRev y x := by
  apply InCoinvSubgroup.of_pi2_eq _ (InCoinvSubgroup.neg h)
  intro ρ i j
  rw [evalCoord_freeNeg, evalCoord_freeNeg, evalCoord_freeSub, evalCoord_freeSub,
      evalCoord_freeSub, evalCoord_freeSub]
  omega

private theorem coinvEq_trans {G : GroupData} {g : Nat} {allowRev : Bool}
    {x y z : FreePi2 G g} (h1 : CoinvEq G g allowRev x y) (h2 : CoinvEq G g allowRev y z) :
    CoinvEq G g allowRev x z := by
  apply InCoinvSubgroup.of_pi2_eq _ (InCoinvSubgroup.add h1 h2)
  intro ρ i j
  rw [evalCoord_append, evalCoord_append, evalCoord_freeSub, evalCoord_freeSub,
      evalCoord_freeSub, evalCoord_freeSub, evalCoord_freeSub, evalCoord_freeSub]
  omega

private theorem coinvEq_append {G : GroupData} {g : Nat} {allowRev : Bool}
    {x₁ y₁ x₂ y₂ : FreePi2 G g} (h1 : CoinvEq G g allowRev x₁ y₁)
    (h2 : CoinvEq G g allowRev x₂ y₂) : CoinvEq G g allowRev (x₁ ++ x₂) (y₁ ++ y₂) := by
  apply InCoinvSubgroup.of_pi2_eq _ (InCoinvSubgroup.add h1 h2)
  intro ρ i j
  rw [evalCoord_append, evalCoord_append, evalCoord_freeSub, evalCoord_freeSub,
      evalCoord_freeSub, evalCoord_freeSub, evalCoord_freeSub, evalCoord_freeSub,
      evalCoord_append, evalCoord_append, evalCoord_append, evalCoord_append]
  omega

private theorem inCoinv_of_coinvEq_inCoinv {G : GroupData} {g : Nat} {allowRev : Bool}
    {x y : FreePi2 G g} (hxy : CoinvEq G g allowRev x y) (hy : InCoinvSubgroup G g allowRev y) :
    InCoinvSubgroup G g allowRev x := by
  apply InCoinvSubgroup.of_pi2_eq _ (InCoinvSubgroup.add hxy hy)
  intro ρ i j
  rw [evalCoord_append, evalCoord_append, evalCoord_freeSub, evalCoord_freeSub]
  omega

private theorem inCoinv_iff_coinvEq_nil {G : GroupData} {g : Nat} {allowRev : Bool}
    (x : FreePi2 G g) : InCoinvSubgroup G g allowRev x ↔ CoinvEq G g allowRev x [] := by
  constructor
  · intro hx
    apply InCoinvSubgroup.of_pi2_eq _ hx
    intro ρ i j
    rw [evalCoord_freeSub, evalCoord_freeSub, evalCoord_nil, evalCoord_nil]
    omega
  · intro hx
    apply InCoinvSubgroup.of_pi2_eq _ hx
    intro ρ i j
    rw [evalCoord_freeSub, evalCoord_freeSub, evalCoord_nil, evalCoord_nil]
    omega

private theorem sphereGen_add_pi2Eq (G : GroupData) {g : Nat} (a b : Int) (i : Fin g) :
    Pi2Eq (sphereGen G a i ++ sphereGen G b i) (sphereGen G (a + b) i) := by
  intro ρ k l
  let _ := G.decEq
  unfold sphereGen
  simp only [evalCoord_append, evalCoord_cons, evalCoord_nil]
  by_cases h1 : G.one = ρ ∧ i = k <;> by_cases h2 : G.one = ρ ∧ i = l
  · simp only [if_pos h1, if_pos h2]
  · simp only [if_pos h1, if_neg h2]; omega
  · simp only [if_neg h1, if_pos h2]; omega
  · simp only [if_neg h1, if_neg h2]

private theorem reduce_term_to_s0 (G : GroupData) (g : Nat) (hg : 2 ≤ g) (allowRev : Bool)
    (t : Int × G.Carrier × Fin g) :
    let s0 : Fin g := ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hg⟩
    CoinvEq G g allowRev [t] (sphereGen G t.1 s0) := by
  intro s0
  rcases t with ⟨c, ρ, i⟩
  let s1 : Fin g := ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 2) hg⟩
  have hj_ex : ∃ j : Fin g, i ≠ j := by
    by_cases h : i = s0
    · refine ⟨s1, ?_⟩
      subst h
      intro heq
      have hv := congrArg Fin.val heq
      change (0 : Nat) = 1 at hv
      omega
    · exact ⟨s0, h⟩
  rcases hj_ex with ⟨j, hij⟩
  have hslide : CoinvEq G g allowRev [(c, G.one, i)] [(c, ρ, i)] := by
    have hs := InCoinvSubgroup.of_slide (allowRev := allowRev) i j hij ρ (idAut G) [(c, G.one, i)]
    apply InCoinvSubgroup.of_pi2_eq _ hs
    intro γ a b
    have hact : slideAct i j ρ (idAut G) [(c, G.one, i)] = [(c, ρ, i)] := by
      unfold slideAct idAut
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, ↓reduceIte, G.one_mul]
    rw [hact]; omega
  have hperm : CoinvEq G g allowRev [(c, G.one, i)] (sphereGen G c s0) := by
    have hp := InCoinvSubgroup.of_perm (allowRev := allowRev) (swapPerm g i s0) (idAut G) [(c, G.one, i)]
    apply InCoinvSubgroup.of_pi2_eq _ hp
    intro γ a b
    have hact : permAct (swapPerm g i s0) (idAut G) [(c, G.one, i)] = sphereGen G c s0 := by
      unfold permAct swapPerm idAut sphereGen
      simp only [List.map_cons, List.map_nil, ↓reduceIte]
    rw [hact]; omega
  exact coinvEq_trans (coinvEq_symm hslide) hperm

private theorem reduce_list_to_s0 (G : GroupData) (g : Nat) (hg : 2 ≤ g) (allowRev : Bool)
    (x : FreePi2 G g) :
    let s0 : Fin g := ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hg⟩
    CoinvEq G g allowRev x (sphereGen G (totalAug x) s0) := by
  intro s0
  induction x with
  | nil =>
    rw [totalAug_nil]
    apply coinvEq_of_pi2Eq
    intro ρ i j
    let _ := G.decEq
    unfold sphereGen
    simp only [evalCoord_cons, evalCoord_nil]
    by_cases h1 : G.one = ρ ∧ s0 = i <;> by_cases h2 : G.one = ρ ∧ s0 = j
    · simp only [if_pos h1, if_pos h2]
    · simp only [if_pos h1, if_neg h2]
    · simp only [if_neg h1, if_pos h2]
    · simp only [if_neg h1, if_neg h2]
  | cons t xs ih =>
    rw [totalAug_cons]
    have ht : CoinvEq G g allowRev [t] (sphereGen G t.1 s0) := reduce_term_to_s0 G g hg allowRev t
    have hcons : [t] ++ xs = t :: xs := rfl
    have h1 : CoinvEq G g allowRev (t :: xs) (sphereGen G t.1 s0 ++ sphereGen G (totalAug xs) s0) := by
      rw [← hcons]
      exact coinvEq_append ht ih
    have h2 : CoinvEq G g allowRev (sphereGen G t.1 s0 ++ sphereGen G (totalAug xs) s0)
        (sphereGen G (t.1 + totalAug xs) s0) :=
      coinvEq_of_pi2Eq (sphereGen_add_pi2Eq G t.1 (totalAug xs) s0)
    exact coinvEq_trans h1 h2

private def allSpheres (G : GroupData) (g : Nat) : FreePi2 G g :=
  (List.finRange g).map fun i => (1, G.one, i)

private theorem evalCoord_map_fin (G : GroupData) {g : Nat} (ls : List (Fin g)) (hnd : ls.Nodup)
    (ρ : G.Carrier) (k : Fin g) :
    let _ := G.decEq
    evalCoord (ls.map fun i => (1, G.one, i)) ρ k = if G.one = ρ ∧ k ∈ ls then 1 else 0 := by
  let _ := G.decEq
  induction ls with
  | nil => simp [evalCoord_nil]
  | cons a ls ih =>
    rcases List.nodup_cons.mp hnd with ⟨ha_not, hnd'⟩
    simp only [List.map_cons]
    rw [evalCoord_cons, ih hnd']
    by_cases hρ : G.one = ρ
    · by_cases hka : a = k
      · subst hka
        rw [if_pos ⟨hρ, rfl⟩, if_neg (fun h => ha_not h.2), if_pos ⟨hρ, List.mem_cons_self ..⟩]
        omega
      · rw [if_neg (fun h => hka h.2), Int.zero_add]
        by_cases hmem : k ∈ ls
        · rw [if_pos ⟨hρ, hmem⟩, if_pos ⟨hρ, List.mem_cons_of_mem a hmem⟩]
        · rw [if_neg (fun h => hmem h.2), if_neg (by simp [Ne.symm hka, hmem])]
    · rw [if_neg (fun h => hρ h.1), if_neg (fun h => hρ h.1), if_neg (fun h => hρ h.1)]
      omega

private theorem totalAug_map_ones (G : GroupData) {g : Nat} (ls : List (Fin g)) :
    totalAug (ls.map fun i => (1, G.one, i)) = (ls.length : Int) := by
  induction ls with
  | nil => rfl
  | cons a ls ih =>
    simp only [List.map_cons, List.length_cons]
    rw [totalAug_cons, ih]
    omega

private theorem allSpheres_pi2_zero (G : GroupData) (g : Nat) :
    Pi2Eq (allSpheres G g) [] := by
  intro ρ i j
  unfold allSpheres
  rw [evalCoord_map_fin G (List.finRange g) (List.nodup_finRange g) ρ i,
      evalCoord_map_fin G (List.finRange g) (List.nodup_finRange g) ρ j,
      evalCoord_nil, evalCoord_nil]
  have hi : i ∈ List.finRange g := List.mem_finRange i
  have hj : j ∈ List.finRange g := List.mem_finRange j
  by_cases hρ : G.one = ρ
  · rw [if_pos ⟨hρ, hi⟩, if_pos ⟨hρ, hj⟩]
  · rw [if_neg (fun h => hρ h.1), if_neg (fun h => hρ h.1)]

private theorem sphereGen_g_inCoinv (G : GroupData) (g : Nat) (hg : 2 ≤ g) (allowRev : Bool) :
    let s0 : Fin g := ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hg⟩
    InCoinvSubgroup G g allowRev (sphereGen G (g : Int) s0) := by
  intro s0
  have hall : InCoinvSubgroup G g allowRev (allSpheres G g) :=
    InCoinvSubgroup.of_pi2_zero _ (allSpheres_pi2_zero G g)
  have hred := reduce_list_to_s0 G g hg allowRev (allSpheres G g)
  have haug : totalAug (allSpheres G g) = (g : Int) := by
    unfold allSpheres
    rw [totalAug_map_ones, List.length_finRange]
  rw [haug] at hred
  exact inCoinv_of_coinvEq_inCoinv (coinvEq_symm hred) hall

private theorem sphereGen_zero_inCoinv (G : GroupData) {g : Nat} (allowRev : Bool) (i : Fin g) :
    InCoinvSubgroup G g allowRev (sphereGen G 0 i) := by
  apply InCoinvSubgroup.of_pi2_zero
  intro ρ a b
  let _ := G.decEq
  unfold sphereGen
  simp only [evalCoord_cons, evalCoord_nil]
  by_cases h1 : G.one = ρ ∧ i = a <;> by_cases h2 : G.one = ρ ∧ i = b
  · rw [if_pos h1, if_pos h2]
  · rw [if_pos h1, if_neg h2]
  · rw [if_neg h1, if_pos h2]
  · rw [if_neg h1, if_neg h2]

private theorem sphereGen_add_inCoinv {G : GroupData} {g : Nat} {allowRev : Bool}
    {a b : Int} {i : Fin g}
    (ha : InCoinvSubgroup G g allowRev (sphereGen G a i))
    (hb : InCoinvSubgroup G g allowRev (sphereGen G b i)) :
    InCoinvSubgroup G g allowRev (sphereGen G (a + b) i) :=
  InCoinvSubgroup.of_pi2_eq (sphereGen_add_pi2Eq G a b i) (InCoinvSubgroup.add ha hb)

private theorem sphereGen_neg_inCoinv {G : GroupData} {g : Nat} {allowRev : Bool}
    {a : Int} {i : Fin g} (ha : InCoinvSubgroup G g allowRev (sphereGen G a i)) :
    InCoinvSubgroup G g allowRev (sphereGen G (-a) i) := by
  apply InCoinvSubgroup.of_pi2_eq _ (InCoinvSubgroup.neg ha)
  intro ρ k l
  unfold freeNeg sphereGen
  simp only [List.map_cons, List.map_nil]
  omega

private theorem sphereGen_mul_nat_inCoinv {G : GroupData} {g : Nat} {allowRev : Bool}
    {m : Int} {i : Fin g} (hm : InCoinvSubgroup G g allowRev (sphereGen G m i)) :
    ∀ n : Nat, InCoinvSubgroup G g allowRev (sphereGen G (m * (n : Int)) i)
  | 0 => by
    change InCoinvSubgroup G g allowRev (sphereGen G (m * 0) i)
    rw [Int.mul_zero]; exact sphereGen_zero_inCoinv G allowRev i
  | n + 1 => by
    have hcast : m * ((n + 1 : Nat) : Int) = m * (n : Int) + m := by
      have : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
      rw [this, Int.mul_add, Int.mul_one]
    rw [hcast]
    exact sphereGen_add_inCoinv (sphereGen_mul_nat_inCoinv hm n) hm

private theorem sphereGen_mul_int_inCoinv {G : GroupData} {g : Nat} {allowRev : Bool}
    {m : Int} {i : Fin g} (hm : InCoinvSubgroup G g allowRev (sphereGen G m i)) (q : Int) :
    InCoinvSubgroup G g allowRev (sphereGen G (m * q) i) := by
  cases q with
  | ofNat n => exact sphereGen_mul_nat_inCoinv hm n
  | negSucc n =>
    have hcast : m * Int.negSucc n = -(m * ((n + 1 : Nat) : Int)) := by
      change m * (-((n + 1 : Nat) : Int)) = -(m * ((n + 1 : Nat) : Int))
      exact Int.mul_neg m ((n + 1 : Nat) : Int)
    rw [hcast]
    exact sphereGen_neg_inCoinv (sphereGen_mul_nat_inCoinv hm (n + 1))

private theorem sphereGen_two_inCoinv (G : GroupData) {g : Nat} (i : Fin g) :
    InCoinvSubgroup G g true (sphereGen G 2 i) := by
  have hrev := InCoinvSubgroup.of_orientRev (G := G) (g := g) rfl (idAut G) (sphereGen G 1 i)
  apply InCoinvSubgroup.of_pi2_eq _ hrev
  intro ρ a b
  let _ := G.decEq
  unfold freeSub freeNeg orientRevAct idAut sphereGen
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
             evalCoord_cons, evalCoord_nil]
  by_cases h1 : G.one = ρ ∧ i = a <;> by_cases h2 : G.one = ρ ∧ i = b
  · simp only [if_pos h1, if_pos h2]
  · simp only [if_pos h1, if_neg h2]; omega
  · simp only [if_neg h1, if_pos h2]; omega
  · simp only [if_neg h1, if_neg h2]

private theorem sphereGen_gcd_inCoinv (G : GroupData) (g : Nat) (hg : 2 ≤ g) :
    let s0 : Fin g := ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hg⟩
    InCoinvSubgroup G g true (sphereGen G (Nat.gcd g 2 : Int) s0) := by
  intro s0
  have h2 : InCoinvSubgroup G g true (sphereGen G 2 s0) := sphereGen_two_inCoinv G s0
  have hg_in : InCoinvSubgroup G g true (sphereGen G (g : Int) s0) := sphereGen_g_inCoinv G g hg true
  have hmod : g % 2 = 0 ∨ g % 2 = 1 := by omega
  rcases hmod with heven | hodd
  · have hgcd : Nat.gcd g 2 = 2 := by
      have hdvd : 2 ∣ g := Nat.dvd_of_mod_eq_zero heven
      exact Nat.gcd_eq_right hdvd
    rw [hgcd]; exact h2
  · have hgcd : Nat.gcd g 2 = 1 := by
      have hdvd1 := Nat.gcd_dvd_left g 2
      have hdvd2 := Nat.gcd_dvd_right g 2
      have hle : Nat.gcd g 2 ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
      have hpos : 0 < Nat.gcd g 2 := Nat.gcd_pos_of_pos_right g (by decide)
      have hne2 : Nat.gcd g 2 ≠ 2 := fun h => by
        rw [h] at hdvd1
        have := Nat.mod_eq_zero_of_dvd hdvd1
        omega
      omega
    rw [hgcd]
    have hq : (g : Int) + -(2 * ((g / 2 : Nat) : Int)) = 1 := by omega
    have h2q : InCoinvSubgroup G g true (sphereGen G (-(2 * ((g / 2 : Nat) : Int))) s0) :=
      sphereGen_neg_inCoinv (sphereGen_mul_nat_inCoinv h2 (g / 2))
    have hsum := sphereGen_add_inCoinv hg_in h2q
    rw [hq] at hsum
    exact hsum

/-! ## Section 5: Pillars 2, 3, and 4 -/

private theorem pillar2_chiral (G : GroupData) (g : Nat) (hg : 2 ≤ g) :
    let s0 : Fin g := ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hg⟩
    (∀ x : FreePi2 G g, InCoinvSubgroup G g false x ↔ (g : Int) ∣ totalAug x) ∧
    (∀ x : FreePi2 G g, CoinvEq G g false x (sphereGen G (totalAug x) s0)) ∧
    (∀ k : Int, CoinvEq G g false (sphereGen G k s0) [] ↔ (g : Int) ∣ k) := by
  intro s0
  have hg0 : 0 < g := Nat.lt_of_lt_of_le (by decide : 0 < 2) hg
  have hiff : ∀ x : FreePi2 G g, InCoinvSubgroup G g false x ↔ (g : Int) ∣ totalAug x := fun x => by
    constructor
    · intro hx
      exact inCoinv_dvd_forward G g hg0 false x hx
    · rintro ⟨q, hq⟩
      have hred := reduce_list_to_s0 G g hg false x
      have hmul : InCoinvSubgroup G g false (sphereGen G ((g : Int) * q) s0) :=
        sphereGen_mul_int_inCoinv (sphereGen_g_inCoinv G g hg false) q
      rw [← hq] at hmul
      exact inCoinv_of_coinvEq_inCoinv hred hmul
  refine ⟨hiff, fun x => reduce_list_to_s0 G g hg false x, fun k => ?_⟩
  rw [← inCoinv_iff_coinvEq_nil, hiff, totalAug_sphereGen]

private theorem pillar3_amphichiral (G : GroupData) (g : Nat) (hg : 2 ≤ g) :
    let s0 : Fin g := ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hg⟩
    (∀ x : FreePi2 G g, InCoinvSubgroup G g true x ↔ (Nat.gcd g 2 : Int) ∣ totalAug x) ∧
    (g % 2 = 0 → ∀ k : Int, CoinvEq G g true (sphereGen G k s0) [] ↔ (2 : Int) ∣ k) ∧
    (g % 2 = 1 → ∀ x : FreePi2 G g, InCoinvSubgroup G g true x) := by
  intro s0
  have hg0 : 0 < g := Nat.lt_of_lt_of_le (by decide : 0 < 2) hg
  have hiff : ∀ x : FreePi2 G g, InCoinvSubgroup G g true x ↔ (Nat.gcd g 2 : Int) ∣ totalAug x :=
    fun x => by
      constructor
      · intro hx
        exact inCoinv_dvd_forward G g hg0 true x hx
      · rintro ⟨q, hq⟩
        have hred := reduce_list_to_s0 G g hg true x
        have hmul : InCoinvSubgroup G g true (sphereGen G ((Nat.gcd g 2 : Int) * q) s0) :=
          sphereGen_mul_int_inCoinv (sphereGen_gcd_inCoinv G g hg) q
        rw [← hq] at hmul
        exact inCoinv_of_coinvEq_inCoinv hred hmul
  refine ⟨hiff, ?_, ?_⟩
  · intro heven k
    have hgcd : Nat.gcd g 2 = 2 := Nat.gcd_eq_right (Nat.dvd_of_mod_eq_zero heven)
    rw [← inCoinv_iff_coinvEq_nil, hiff, totalAug_sphereGen, hgcd]
    rfl
  · intro hodd x
    have hgcd : Nat.gcd g 2 = 1 := by
      have hdvd1 := Nat.gcd_dvd_left g 2
      have hdvd2 := Nat.gcd_dvd_right g 2
      have hle : Nat.gcd g 2 ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
      have hpos : 0 < Nat.gcd g 2 := Nat.gcd_pos_of_pos_right g (by decide)
      have hne2 : Nat.gcd g 2 ≠ 2 := fun h => by
        rw [h] at hdvd1
        have := Nat.mod_eq_zero_of_dvd hdvd1
        omega
      omega
    rw [hiff, hgcd]
    exact ⟨totalAug x, (Int.one_mul _).symm⟩

private theorem pillar4_t3_witnesses :
    (¬ CoinvEq z3Group 3 false (sphereGen z3Group 1 ⟨0, by decide⟩) [] ∧
     CoinvEq z3Group 3 false (sphereGen z3Group 3 ⟨0, by decide⟩) [] ∧
     CoinvEq z3Group 3 true (sphereGen z3Group 1 ⟨0, by decide⟩) []) ∧
    (¬ CoinvEq z3Group 4 false (sphereGen z3Group 2 ⟨0, by decide⟩) [] ∧
     CoinvEq z3Group 4 false (sphereGen z3Group 4 ⟨0, by decide⟩) [] ∧
     ¬ CoinvEq z3Group 4 true (sphereGen z3Group 1 ⟨0, by decide⟩) [] ∧
     CoinvEq z3Group 4 true (sphereGen z3Group 2 ⟨0, by decide⟩) []) := by
  have h3c := (pillar2_chiral z3Group 3 (by decide)).2.2
  have h3a := (pillar3_amphichiral z3Group 3 (by decide)).2.2 (by decide)
  have h4c := (pillar2_chiral z3Group 4 (by decide)).2.2
  have h4a := (pillar3_amphichiral z3Group 4 (by decide)).2.1 (by decide)
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro h; rcases (h3c 1).mp h with ⟨q, hq⟩; omega
  · exact (h3c 3).mpr ⟨1, by omega⟩
  · exact (inCoinv_iff_coinvEq_nil _).mp (h3a _)
  · intro h; rcases (h4c 2).mp h with ⟨q, hq⟩; omega
  · exact (h4c 4).mpr ⟨1, by omega⟩
  · intro h; rcases (h4a 1).mp h with ⟨q, hq⟩; omega
  · exact (h4a 2).mpr ⟨1, by omega⟩

end OMA.P_mo_166295

theorem OMA.solution : type_of% @OMA.S_mo_166295.main :=
  ⟨OMA.P_mo_166295.pillar1_well_defined,
   OMA.P_mo_166295.pillar2_chiral,
   OMA.P_mo_166295.pillar3_amphichiral,
   OMA.P_mo_166295.pillar4_t3_witnesses⟩
