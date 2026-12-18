import OMAStatements.S_mo_370828

/-!
# Proof of MathOverflow 370828: Quiver algebras of Dynkin type

First-principles constructive proof (zero `Classical.choice`, axioms `[propext, Quot.sound]`)
of all four parts of `OMA.S_mo_370828.main`.
-/

namespace OMA.S_mo_370828

/-! ## 1. Finite Sum and Matrix Algebra Preliminaries -/

private theorem finSum_congr {n : Nat} {f g : Fin n → Int}
    (h : ∀ i : Fin n, f i = g i) : finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp only [finSum]
    rw [ih (fun i => h i.castSucc), h ⟨m, Nat.lt_succ_self m⟩]

private theorem finSum_zero {n : Nat} : finSum (fun _ : Fin n => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp only [finSum]
    rw [ih]
    rfl

private theorem finSum_add {n : Nat} (f g : Fin n → Int) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

private theorem finSum_sub {n : Nat} (f g : Fin n → Int) :
    finSum (fun i => f i - g i) = finSum f - finSum g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

private theorem finSum_neg {n : Nat} (f : Fin n → Int) :
    finSum (fun i => -f i) = -finSum f := by
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp only [finSum]
    rw [ih (fun i => f i.castSucc)]
    omega

private theorem finSum_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero =>
    dsimp only [finSum]
    exact (Int.mul_zero c).symm
  | succ m ih =>
    dsimp only [finSum]
    rw [ih (fun i => f i.castSucc), Int.mul_add]

private theorem finSum_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction n with
  | zero =>
    dsimp only [finSum]
    exact (Int.zero_mul c).symm
  | succ m ih =>
    dsimp only [finSum]
    rw [ih (fun i => f i.castSucc), Int.add_mul]

private theorem finSum_comm {n m : Nat} (F : Fin n → Fin m → Int) :
    finSum (fun i => finSum (fun j => F i j)) = finSum (fun j => finSum (fun i => F i j)) := by
  induction n with
  | zero =>
    dsimp only [finSum]
    exact finSum_zero.symm
  | succ k ih =>
    dsimp only [finSum]
    rw [ih (fun i j => F i.castSucc j)]
    exact (finSum_add (fun j => finSum (fun i => F i.castSucc j))
      (fun j => F ⟨k, Nat.lt_succ_self k⟩ j)).symm

private theorem finSum_ite_eq {n : Nat} (j : Fin n) (f : Fin n → Int) :
    finSum (fun i : Fin n => if i = j then f i else 0) = f j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    dsimp only [finSum]
    rcases j with ⟨jv, hjv⟩
    rcases Decidable.em (jv = m) with hjm | hjm
    · subst hjm
      have h1 : finSum (fun i : Fin jv =>
          if i.castSucc = (⟨jv, hjv⟩ : Fin (jv + 1)) then f i.castSucc else 0) = 0 := by
        refine (finSum_congr (fun i => ?_)).trans finSum_zero
        have hne : i.castSucc ≠ (⟨jv, hjv⟩ : Fin (jv + 1)) := by
          intro hEq
          have hVal : i.val = jv := congrArg Fin.val hEq
          exact Nat.ne_of_lt i.isLt hVal
        simp [hne]
      rw [h1]
      simp
    · have hjlt : jv < m := by omega
      have hne_last : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ ⟨jv, hjv⟩ := by
        intro hEq
        have hVal : m = jv := congrArg Fin.val hEq
        exact hjm hVal.symm
      have hrec : finSum (fun i : Fin m =>
          if i.castSucc = (⟨jv, hjv⟩ : Fin (m + 1)) then f i.castSucc else 0) =
          finSum (fun i : Fin m => if i = (⟨jv, hjlt⟩ : Fin m) then f i.castSucc else 0) := by
        refine finSum_congr (fun i => ?_)
        rcases Decidable.em (i.val = jv) with hi | hi
        · have h1 : i.castSucc = (⟨jv, hjv⟩ : Fin (m + 1)) := Fin.ext hi
          have h2 : i = (⟨jv, hjlt⟩ : Fin m) := Fin.ext hi
          rw [if_pos h1, if_pos h2]
        · have h1 : i.castSucc ≠ (⟨jv, hjv⟩ : Fin (m + 1)) := fun h => hi (congrArg Fin.val h)
          have h2 : i ≠ (⟨jv, hjlt⟩ : Fin m) := fun h => hi (congrArg Fin.val h)
          rw [if_neg h1, if_neg h2]
      rw [hrec, ih ⟨jv, hjlt⟩ (fun i => f i.castSucc)]
      simp [hne_last]

private theorem finSum_ite_eq' {n : Nat} (j : Fin n) (f : Fin n → Int) :
    finSum (fun i : Fin n => if j = i then f i else 0) = f j := by
  refine (finSum_congr (fun i => ?_)).trans (finSum_ite_eq j f)
  rcases Decidable.em (i = j) with h | h
  · subst h; simp
  · have h' : j ≠ i := fun hEq => h hEq.symm
    simp [h, h']

private theorem finSum_split_at {n : Nat} (v : Fin n) (f : Fin n → Int) :
    finSum f = f v + finSum (fun i => if i = v then 0 else f i) := by
  have h1 : finSum f = finSum (fun i => (if i = v then f i else 0) + (if i = v then 0 else f i)) := by
    refine finSum_congr (fun i => ?_)
    rcases Decidable.em (i = v) with hi | hi
    · simp [hi]
    · simp [hi]
  rw [h1, finSum_add, finSum_ite_eq]

private theorem finSumNat3 (f : Fin 3 → Nat) : finSumNat f = f 0 + f 1 + f 2 := by
  change 0 + f 0 + f 1 + f 2 = f 0 + f 1 + f 2
  omega

private theorem finSum3 (f : Fin 3 → Int) : finSum f = f 0 + f 1 + f 2 := by
  change 0 + f 0 + f 1 + f 2 = f 0 + f 1 + f 2
  omega

private theorem finSum2 (f : Fin 2 → Int) : finSum f = f 0 + f 1 := by
  change 0 + f 0 + f 1 = f 0 + f 1
  omega

private theorem matMul_assoc {n : Nat} (A B C : Mat n) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  dsimp only [matMul]
  have hL : finSum (fun k => finSum (fun r => A i r * B r k) * C k j) =
      finSum (fun k => finSum (fun r => A i r * B r k * C k j)) := by
    refine finSum_congr (fun k => ?_)
    exact (finSum_mul_right (fun r => A i r * B r k) (C k j)).symm
  have hR : finSum (fun r => A i r * finSum (fun k => B r k * C k j)) =
      finSum (fun r => finSum (fun k => A i r * (B r k * C k j))) := by
    refine finSum_congr (fun r => ?_)
    exact (finSum_mul_left (A i r) (fun k => B r k * C k j)).symm
  rw [hL, hR, finSum_comm]
  refine finSum_congr (fun r => finSum_congr (fun k => ?_))
  exact Int.mul_assoc (A i r) (B r k) (C k j)

private theorem matMul_id_left {n : Nat} (A : Mat n) :
    matMul (matId n) A = A := by
  funext i j
  dsimp only [matMul, matId]
  have h1 : finSum (fun k => (if i = k then (1 : Int) else 0) * A k j) =
      finSum (fun k => if i = k then A k j else 0) := by
    refine finSum_congr (fun k => ?_)
    rcases Decidable.em (i = k) with hik | hik
    · simp [hik]
    · simp [hik]
  rw [h1, finSum_ite_eq']

private theorem matMul_id_right {n : Nat} (A : Mat n) :
    matMul A (matId n) = A := by
  funext i j
  dsimp only [matMul, matId]
  have h1 : finSum (fun k => A i k * (if k = j then (1 : Int) else 0)) =
      finSum (fun k => if k = j then A i k else 0) := by
    refine finSum_congr (fun k => ?_)
    rcases Decidable.em (k = j) with hkj | hkj
    · simp [hkj]
    · simp [hkj]
  rw [h1, finSum_ite_eq]

private theorem matTrans_id {n : Nat} : matTrans (matId n) = matId n := by
  funext i j
  dsimp only [matTrans, matId]
  rcases Decidable.em (i = j) with h | h
  · subst h; simp
  · have h' : j ≠ i := fun hEq => h hEq.symm
    simp [h, h']

private theorem matTrans_mul {n : Nat} (A B : Mat n) :
    matTrans (matMul A B) = matMul (matTrans B) (matTrans A) := by
  funext i j
  dsimp only [matTrans, matMul]
  refine finSum_congr (fun k => Int.mul_comm (A j k) (B k i))

private theorem matNeg_mul_left {n : Nat} (A B : Mat n) :
    matMul (matNeg A) B = matNeg (matMul A B) := by
  funext i j
  dsimp only [matMul, matNeg]
  have h1 : finSum (fun k => -A i k * B k j) = finSum (fun k => -(A i k * B k j)) :=
    finSum_congr (fun k => Int.neg_mul (A i k) (B k j))
  rw [h1, finSum_neg]

private theorem matNeg_mul_right {n : Nat} (A B : Mat n) :
    matMul A (matNeg B) = matNeg (matMul A B) := by
  funext i j
  dsimp only [matMul, matNeg]
  have h1 : finSum (fun k => A i k * -B k j) = finSum (fun k => -(A i k * B k j)) :=
    finSum_congr (fun k => Int.mul_neg (A i k) (B k j))
  rw [h1, finSum_neg]

private theorem matPow_conj {n : Nat} (A D Dinv : Mat n)
    (hDD : matMul D Dinv = matId n) (hDiD : matMul Dinv D = matId n) (k : Nat) :
    matPow (matMul Dinv (matMul A D)) k = matMul Dinv (matMul (matPow A k) D) := by
  induction k with
  | zero =>
    dsimp only [matPow]
    rw [matMul_id_left, hDiD]
  | succ m ih =>
    dsimp only [matPow]
    rw [ih]
    calc
      matMul (matMul Dinv (matMul (matPow A m) D)) (matMul Dinv (matMul A D))
          = matMul Dinv (matMul (matMul (matPow A m) D) (matMul Dinv (matMul A D))) :=
            matMul_assoc Dinv _ _
      _ = matMul Dinv (matMul (matPow A m) (matMul D (matMul Dinv (matMul A D)))) := by
            rw [matMul_assoc (matPow A m) D _]
      _ = matMul Dinv (matMul (matPow A m) (matMul (matMul D Dinv) (matMul A D))) := by
            rw [← matMul_assoc D Dinv _]
      _ = matMul Dinv (matMul (matPow A m) (matMul A D)) := by
            rw [hDD, matMul_id_left]
      _ = matMul Dinv (matMul (matMul (matPow A m) A) D) := by
            rw [← matMul_assoc (matPow A m) A D]

/-! ## 2. Part 1: Unimodular Euler Congruence Invariance -/

private theorem euler_refl {n : Nat} (E : Mat n) : IsEulerCongruent E E := by
  refine ⟨matId n, matId n, matMul_id_left _, matMul_id_left _, ?_⟩
  rw [matTrans_id, matMul_id_left, matMul_id_right]

private theorem euler_symm {n : Nat} {E1 E2 : Mat n}
    (h : IsEulerCongruent E1 E2) : IsEulerCongruent E2 E1 := by
  rcases h with ⟨D, Dinv, hDD, hDiD, hCong⟩
  refine ⟨Dinv, D, hDiD, hDD, ?_⟩
  rw [← hCong]
  calc
    matMul (matTrans Dinv) (matMul (matMul (matTrans D) (matMul E1 D)) Dinv)
        = matMul (matTrans Dinv) (matMul (matTrans D) (matMul (matMul E1 D) Dinv)) := by
          rw [matMul_assoc (matTrans D) (matMul E1 D) Dinv]
    _ = matMul (matMul (matTrans Dinv) (matTrans D)) (matMul (matMul E1 D) Dinv) := by
          rw [← matMul_assoc (matTrans Dinv) (matTrans D) _]
    _ = matMul (matTrans (matMul D Dinv)) (matMul E1 (matMul D Dinv)) := by
          rw [← matTrans_mul D Dinv, matMul_assoc E1 D Dinv]
    _ = E1 := by
          rw [hDD, matTrans_id, matMul_id_left, matMul_id_right]

private theorem euler_trans {n : Nat} {E1 E2 E3 : Mat n}
    (h12 : IsEulerCongruent E1 E2) (h23 : IsEulerCongruent E2 E3) :
    IsEulerCongruent E1 E3 := by
  rcases h12 with ⟨D1, D1inv, h1R, h1L, hC1⟩
  rcases h23 with ⟨D2, D2inv, h2R, h2L, hC2⟩
  refine ⟨matMul D1 D2, matMul D2inv D1inv, ?_, ?_, ?_⟩
  · calc
      matMul (matMul D1 D2) (matMul D2inv D1inv)
          = matMul D1 (matMul D2 (matMul D2inv D1inv)) := matMul_assoc D1 D2 _
      _ = matMul D1 (matMul (matMul D2 D2inv) D1inv) := by rw [← matMul_assoc D2 D2inv D1inv]
      _ = matId n := by rw [h2R, matMul_id_left, h1R]
  · calc
      matMul (matMul D2inv D1inv) (matMul D1 D2)
          = matMul D2inv (matMul D1inv (matMul D1 D2)) := matMul_assoc D2inv D1inv _
      _ = matMul D2inv (matMul (matMul D1inv D1) D2) := by rw [← matMul_assoc D1inv D1 D2]
      _ = matId n := by rw [h1L, matMul_id_left, h2L]
  · rw [← hC2, ← hC1]
    calc
      matMul (matTrans (matMul D1 D2)) (matMul E1 (matMul D1 D2))
          = matMul (matMul (matTrans D2) (matTrans D1)) (matMul (matMul E1 D1) D2) := by
            rw [matTrans_mul D1 D2, ← matMul_assoc E1 D1 D2]
      _ = matMul (matTrans D2) (matMul (matTrans D1) (matMul (matMul E1 D1) D2)) :=
            matMul_assoc (matTrans D2) (matTrans D1) _
      _ = matMul (matTrans D2) (matMul (matMul (matTrans D1) (matMul E1 D1)) D2) := by
            rw [← matMul_assoc (matTrans D1) (matMul E1 D1) D2]

private theorem titsForm_congr_mat {n : Nat} (E D : Mat n) (x : Fin n → Int) :
    titsForm (matMul (matTrans D) (matMul E D)) x =
      titsForm E (fun i => finSum (fun a => D i a * x a)) := by
  dsimp only [titsForm, matMul, matTrans]
  have hL1 : finSum (fun a => finSum (fun b =>
      x a * finSum (fun i => D i a * finSum (fun j => E i j * D j b)) * x b)) =
      finSum (fun a => finSum (fun b =>
      finSum (fun i => finSum (fun j => (D i a * x a) * E i j * (D j b * x b))))) := by
    refine finSum_congr (fun a => finSum_congr (fun b => ?_))
    rw [← finSum_mul_left (x a), ← finSum_mul_right _ (x b)]
    refine finSum_congr (fun i => ?_)
    rw [← finSum_mul_left (D i a), ← finSum_mul_left (x a), ← finSum_mul_right _ (x b)]
    refine finSum_congr (fun j => ?_)
    calc
      x a * (D i a * (E i j * D j b)) * x b
          = (x a * D i a) * (E i j * (D j b * x b)) := by
            rw [Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, ← Int.mul_assoc (x a) (D i a)]
      _ = (D i a * x a) * (E i j * (D j b * x b)) := by
            rw [Int.mul_comm (x a) (D i a)]
      _ = (D i a * x a) * E i j * (D j b * x b) := by
            rw [← Int.mul_assoc]
  rw [hL1]
  have hSwap1 : finSum (fun a => finSum (fun b =>
      finSum (fun i => finSum (fun j => (D i a * x a) * E i j * (D j b * x b))))) =
      finSum (fun i => finSum (fun a =>
      finSum (fun b => finSum (fun j => (D i a * x a) * E i j * (D j b * x b))))) := by
    have hInner : ∀ a, finSum (fun b => finSum (fun i =>
        finSum (fun j => (D i a * x a) * E i j * (D j b * x b)))) =
        finSum (fun i => finSum (fun b =>
        finSum (fun j => (D i a * x a) * E i j * (D j b * x b)))) := fun a => finSum_comm _
    rw [finSum_congr hInner, finSum_comm]
  rw [hSwap1]
  refine finSum_congr (fun i => ?_)
  have hInner2 : ∀ a, finSum (fun b => finSum (fun j => (D i a * x a) * E i j * (D j b * x b))) =
      finSum (fun j => finSum (fun b => (D i a * x a) * E i j * (D j b * x b))) :=
    fun a => finSum_comm _
  rw [finSum_congr hInner2, finSum_comm]
  refine finSum_congr (fun j => ?_)
  have hInner3 : ∀ a, finSum (fun b => (D i a * x a) * E i j * (D j b * x b)) =
      (D i a * x a) * E i j * finSum (fun b => D j b * x b) :=
    fun a => finSum_mul_left ((D i a * x a) * E i j) (fun b => D j b * x b)
  rw [finSum_congr hInner3, finSum_mul_right, finSum_mul_right]

private theorem euler_preserves_posDef {n : Nat} {E1 E2 : Mat n}
    (hCong : IsEulerCongruent E1 E2) (hPos : IsPosDef E1) : IsPosDef E2 := by
  rcases hCong with ⟨D, Dinv, _, hDiD, hEq⟩
  intro x ⟨k, hxk⟩
  rw [← hEq, titsForm_congr_mat]
  apply hPos (fun i => finSum (fun a => D i a * x a))
  have hRec : finSum (fun i => Dinv k i * finSum (fun a => D i a * x a)) = x k := by
    have h1 : finSum (fun i => Dinv k i * finSum (fun a => D i a * x a)) =
        finSum (fun i => finSum (fun a => Dinv k i * (D i a * x a))) :=
      finSum_congr (fun i => (finSum_mul_left (Dinv k i) (fun a => D i a * x a)).symm)
    rw [h1, finSum_comm]
    have h2 : finSum (fun a => finSum (fun i => Dinv k i * (D i a * x a))) =
        finSum (fun a => matMul Dinv D k a * x a) := by
      refine finSum_congr (fun a => ?_)
      dsimp only [matMul]
      rw [← finSum_mul_right]
      exact finSum_congr (fun i => (Int.mul_assoc (Dinv k i) (D i a) (x a)).symm)
    rw [h2, hDiD]
    dsimp only [matId]
    have h3 : finSum (fun a => (if k = a then (1 : Int) else 0) * x a) =
        finSum (fun a => if k = a then x a else 0) := by
      refine finSum_congr (fun a => ?_)
      rcases Decidable.em (k = a) with hka | hka
      · simp [hka]
      · simp [hka]
    rw [h3, finSum_ite_eq']
  have hExists : ∀ (m : Nat) (g : Fin m → Int) (c : Fin m → Int),
      finSum (fun i => c i * g i) ≠ 0 → ∃ i : Fin m, g i ≠ 0 := by
    intro m
    induction m with
    | zero =>
      intro g c hne
      exact False.elim (hne rfl)
    | succ r ih =>
      intro g c hne
      dsimp only [finSum] at hne
      rcases Decidable.em (g ⟨r, Nat.lt_succ_self r⟩ = 0) with hLast | hLast
      · have hne' : finSum (fun i : Fin r => c i.castSucc * g i.castSucc) ≠ 0 := by
          intro hz
          apply hne
          rw [hz, hLast, Int.mul_zero]
          rfl
        rcases ih (fun i => g i.castSucc) (fun i => c i.castSucc) hne' with ⟨i, hi⟩
        exact ⟨i.castSucc, hi⟩
      · exact ⟨⟨r, Nat.lt_succ_self r⟩, hLast⟩
  exact hExists n (fun i => finSum (fun a => D i a * x a)) (fun i => Dinv k i) (by rw [hRec]; exact hxk)

private theorem euler_preserves_coxeter_period {n : Nat} {E1 E1inv E2 E2inv : Mat n}
    (hCong : IsEulerCongruent E1 E2)
    (h1R : matMul E1 E1inv = matId n) (_ : matMul E1inv E1 = matId n)
    (_ : matMul E2 E2inv = matId n) (h2L : matMul E2inv E2 = matId n)
    (k : Nat) :
    matPow (matNeg (matMul E1inv (matTrans E1))) k = matId n ↔
    matPow (matNeg (matMul E2inv (matTrans E2))) k = matId n := by
  rcases hCong with ⟨D, Dinv, hDD, hDiD, hEq⟩
  have hE2inv : E2inv = matMul Dinv (matMul E1inv (matTrans Dinv)) := by
    have hProd : matMul E2 (matMul Dinv (matMul E1inv (matTrans Dinv))) = matId n := by
      rw [← hEq]
      calc
        matMul (matMul (matTrans D) (matMul E1 D)) (matMul Dinv (matMul E1inv (matTrans Dinv)))
            = matMul (matTrans D) (matMul (matMul E1 D) (matMul Dinv (matMul E1inv (matTrans Dinv)))) :=
              matMul_assoc (matTrans D) _ _
        _ = matMul (matTrans D) (matMul E1 (matMul D (matMul Dinv (matMul E1inv (matTrans Dinv))))) := by
              rw [matMul_assoc E1 D _]
        _ = matMul (matTrans D) (matMul E1 (matMul (matMul D Dinv) (matMul E1inv (matTrans Dinv)))) := by
              rw [← matMul_assoc D Dinv _]
        _ = matMul (matTrans D) (matMul E1 (matMul E1inv (matTrans Dinv))) := by
              rw [hDD, matMul_id_left]
        _ = matMul (matTrans D) (matMul (matMul E1 E1inv) (matTrans Dinv)) := by
              rw [← matMul_assoc E1 E1inv _]
        _ = matMul (matTrans D) (matTrans Dinv) := by
              rw [h1R, matMul_id_left]
        _ = matTrans (matMul Dinv D) := (matTrans_mul Dinv D).symm
        _ = matId n := by rw [hDiD, matTrans_id]
    calc
      E2inv = matMul E2inv (matId n) := (matMul_id_right E2inv).symm
      _ = matMul E2inv (matMul E2 (matMul Dinv (matMul E1inv (matTrans Dinv)))) := by rw [hProd]
      _ = matMul (matMul E2inv E2) (matMul Dinv (matMul E1inv (matTrans Dinv))) :=
            (matMul_assoc E2inv E2 _).symm
      _ = matMul Dinv (matMul E1inv (matTrans Dinv)) := by rw [h2L, matMul_id_left]
  have hCox : matNeg (matMul E2inv (matTrans E2)) =
      matMul Dinv (matMul (matNeg (matMul E1inv (matTrans E1))) D) := by
    have hCore : matMul E2inv (matTrans E2) = matMul Dinv (matMul (matMul E1inv (matTrans E1)) D) := by
      rw [hE2inv, ← hEq, matTrans_mul (matTrans D) (matMul E1 D), matTrans_mul E1 D]
      have hTT : matTrans (matTrans D) = D := rfl
      rw [hTT]
      calc
        matMul (matMul Dinv (matMul E1inv (matTrans Dinv))) (matMul (matMul (matTrans D) (matTrans E1)) D)
            = matMul Dinv (matMul (matMul E1inv (matTrans Dinv)) (matMul (matMul (matTrans D) (matTrans E1)) D)) :=
              matMul_assoc Dinv _ _
        _ = matMul Dinv (matMul E1inv (matMul (matTrans Dinv) (matMul (matMul (matTrans D) (matTrans E1)) D))) := by
              rw [matMul_assoc E1inv (matTrans Dinv) _]
        _ = matMul Dinv (matMul E1inv (matMul (matTrans Dinv) (matMul (matTrans D) (matMul (matTrans E1) D)))) := by
              rw [matMul_assoc (matTrans D) (matTrans E1) D]
        _ = matMul Dinv (matMul E1inv (matMul (matMul (matTrans Dinv) (matTrans D)) (matMul (matTrans E1) D))) := by
              rw [← matMul_assoc (matTrans Dinv) (matTrans D) _]
        _ = matMul Dinv (matMul E1inv (matMul (matTrans (matMul D Dinv)) (matMul (matTrans E1) D))) := by
              rw [← matTrans_mul D Dinv]
        _ = matMul Dinv (matMul E1inv (matMul (matTrans E1) D)) := by
              rw [hDD, matTrans_id, matMul_id_left]
        _ = matMul Dinv (matMul (matMul E1inv (matTrans E1)) D) := by
              rw [← matMul_assoc E1inv (matTrans E1) D]
    rw [hCore, matNeg_mul_left, matNeg_mul_right]
  have hPow : matPow (matNeg (matMul E2inv (matTrans E2))) k =
      matMul Dinv (matMul (matPow (matNeg (matMul E1inv (matTrans E1))) k) D) := by
    rw [hCox]
    exact matPow_conj (matNeg (matMul E1inv (matTrans E1))) D Dinv hDD hDiD k
  constructor
  · intro h1
    rw [hPow, h1, matMul_id_left, hDiD]
  · intro h2
    have h3 : matMul D (matMul (matPow (matNeg (matMul E2inv (matTrans E2))) k) Dinv) =
        matPow (matNeg (matMul E1inv (matTrans E1))) k := by
      rw [hPow]
      calc
        matMul D (matMul (matMul Dinv (matMul (matPow (matNeg (matMul E1inv (matTrans E1))) k) D)) Dinv)
            = matMul D (matMul Dinv (matMul (matMul (matPow (matNeg (matMul E1inv (matTrans E1))) k) D) Dinv)) := by
              rw [matMul_assoc Dinv _ Dinv]
        _ = matMul (matMul D Dinv) (matMul (matPow (matNeg (matMul E1inv (matTrans E1))) k) (matMul D Dinv)) := by
              rw [← matMul_assoc D Dinv _, matMul_assoc _ D Dinv]
        _ = matPow (matNeg (matMul E1inv (matTrans E1))) k := by
              rw [hDD, matMul_id_left, matMul_id_right]
    rw [← h3, h2, matMul_id_left, hDD]

/-! ## 3. Part 2: General BGP Sink Reflection Theorem -/

private theorem bgpReflectionMap_invol {n : Nat} (Q : Quiver n) (v : Fin n)
    (x : Fin n → Int) :
    bgpReflectionMap Q v (bgpReflectionMap Q v x) = x := by
  funext i
  dsimp only [bgpReflectionMap]
  rcases Decidable.em (i = v) with hi | hi
  · subst hi
    simp only [↓reduceIte]
    have hSum : finSum (fun k => Int.ofNat (Q.arrows k i) *
        (if k = i then finSum (fun r => Int.ofNat (Q.arrows r i) * x r) - x i else x k)) =
        finSum (fun k => Int.ofNat (Q.arrows k i) * x k) := by
      refine finSum_congr (fun k => ?_)
      rcases Decidable.em (k = i) with hk | hk
      · subst hk
        simp [Q.no_loops]
      · simp [hk]
    rw [hSum]
    omega
  · simp [hi]

private theorem ringelForm_expand {n : Nat} (Q : Quiver n) (x y : Fin n → Int) :
    ringelForm Q x y =
      finSum (fun i => x i * y i) -
      finSum (fun i => finSum (fun j => x i * Int.ofNat (Q.arrows i j) * y j)) := by
  dsimp only [ringelForm, ringelMat]
  have h1 : finSum (fun i => finSum (fun j => x i * ((if i = j then (1 : Int) else 0) - Int.ofNat (Q.arrows i j)) * y j)) =
      finSum (fun i => finSum (fun j => (if i = j then x i * y j else 0) - x i * Int.ofNat (Q.arrows i j) * y j)) := by
    refine finSum_congr (fun i => finSum_congr (fun j => ?_))
    rcases Decidable.em (i = j) with hij | hij
    · subst hij
      simp only [↓reduceIte]
      rw [Int.mul_sub, Int.sub_mul, Int.mul_one]
    · simp only [hij, ↓reduceIte, Int.zero_sub, Int.mul_neg, Int.neg_mul]
  rw [h1]
  have h2 : finSum (fun i => finSum (fun j => (if i = j then x i * y j else 0) - x i * Int.ofNat (Q.arrows i j) * y j)) =
      finSum (fun i => x i * y i - finSum (fun j => x i * Int.ofNat (Q.arrows i j) * y j)) := by
    refine finSum_congr (fun i => ?_)
    rw [finSum_sub, finSum_ite_eq']
  rw [h2, finSum_sub]

private theorem bgpReflectionMap_isometry {n : Nat} (Q : Quiver n) (v : Fin n)
    (hSink : IsSink Q v) (x y : Fin n → Int) :
    ringelForm (bgpReflect Q v) (bgpReflectionMap Q v x) (bgpReflectionMap Q v y) =
      ringelForm Q x y := by
  rw [ringelForm_expand, ringelForm_expand]
  let Ax : Int := finSum (fun k => Int.ofNat (Q.arrows k v) * x k)
  let Ay : Int := finSum (fun k => Int.ofNat (Q.arrows k v) * y k)
  have hDiagR : finSum (fun i => bgpReflectionMap Q v x i * bgpReflectionMap Q v y i) =
      (Ax - x v) * (Ay - y v) + finSum (fun i => if i = v then 0 else x i * y i) := by
    rw [finSum_split_at v]
    have hv : bgpReflectionMap Q v x v * bgpReflectionMap Q v y v = (Ax - x v) * (Ay - y v) := by
      simp [bgpReflectionMap, Ax, Ay]
    have hRest : finSum (fun i => if i = v then 0 else bgpReflectionMap Q v x i * bgpReflectionMap Q v y i) =
        finSum (fun i => if i = v then 0 else x i * y i) := by
      refine finSum_congr (fun i => ?_)
      rcases Decidable.em (i = v) with hi | hi
      · simp [hi]
      · simp [hi, bgpReflectionMap]
    rw [hv, hRest]
  have hDiagQ : finSum (fun i => x i * y i) =
      x v * y v + finSum (fun i => if i = v then 0 else x i * y i) :=
    finSum_split_at v (fun i => x i * y i)
  have hArrQ : finSum (fun i => finSum (fun j => x i * Int.ofNat (Q.arrows i j) * y j)) =
      Ax * y v + finSum (fun i => if i = v then 0 else
        finSum (fun j => if j = v then 0 else x i * Int.ofNat (Q.arrows i j) * y j)) := by
    rw [finSum_split_at v]
    have hRowV : finSum (fun j => x v * Int.ofNat (Q.arrows v j) * y j) = 0 := by
      refine (finSum_congr (fun j => ?_)).trans finSum_zero
      rw [hSink j]
      simp
    rw [hRowV, Int.zero_add]
    have hSplitCols : finSum (fun i => if i = v then 0 else finSum (fun j => x i * Int.ofNat (Q.arrows i j) * y j)) =
        finSum (fun i => (if i = v then 0 else x i * Int.ofNat (Q.arrows i v) * y v) +
          (if i = v then 0 else finSum (fun j => if j = v then 0 else x i * Int.ofNat (Q.arrows i j) * y j))) := by
      refine finSum_congr (fun i => ?_)
      rcases Decidable.em (i = v) with hi | hi
      · simp [hi]
      · simp only [hi, ↓reduceIte]
        exact finSum_split_at v (fun j => x i * Int.ofNat (Q.arrows i j) * y j)
    rw [hSplitCols, finSum_add]
    have hColV : finSum (fun i => if i = v then 0 else x i * Int.ofNat (Q.arrows i v) * y v) = Ax * y v := by
      dsimp only [Ax]
      rw [← finSum_mul_right]
      refine finSum_congr (fun i => ?_)
      rcases Decidable.em (i = v) with hi | hi
      · subst hi
        simp [Q.no_loops]
      · simp only [hi, ↓reduceIte]
        rw [Int.mul_comm (x i) (Int.ofNat (Q.arrows i v))]
    rw [hColV]
  have hArrR : finSum (fun i => finSum (fun j =>
      bgpReflectionMap Q v x i * Int.ofNat ((bgpReflect Q v).arrows i j) * bgpReflectionMap Q v y j)) =
      (Ax - x v) * Ay + finSum (fun i => if i = v then 0 else
        finSum (fun j => if j = v then 0 else x i * Int.ofNat (Q.arrows i j) * y j)) := by
    rw [finSum_split_at v]
    have hRowV : finSum (fun j => bgpReflectionMap Q v x v * Int.ofNat ((bgpReflect Q v).arrows v j) *
        bgpReflectionMap Q v y j) = (Ax - x v) * Ay := by
      have h1 : finSum (fun j => bgpReflectionMap Q v x v * Int.ofNat ((bgpReflect Q v).arrows v j) *
          bgpReflectionMap Q v y j) =
          finSum (fun j => (Ax - x v) * (Int.ofNat (Q.arrows j v) * y j)) := by
        refine finSum_congr (fun j => ?_)
        have hx : bgpReflectionMap Q v x v = Ax - x v := by simp [bgpReflectionMap, Ax]
        have ha : (bgpReflect Q v).arrows v j = Q.arrows j v := by simp [bgpReflect]
        rw [hx, ha]
        rcases Decidable.em (j = v) with hj | hj
        · subst hj
          simp [Q.no_loops]
        · have hy : bgpReflectionMap Q v y j = y j := by simp [bgpReflectionMap, hj]
          rw [hy, Int.mul_assoc]
      rw [h1, finSum_mul_left]
    have hRest : finSum (fun i => if i = v then 0 else finSum (fun j =>
        bgpReflectionMap Q v x i * Int.ofNat ((bgpReflect Q v).arrows i j) * bgpReflectionMap Q v y j)) =
        finSum (fun i => if i = v then 0 else
          finSum (fun j => if j = v then 0 else x i * Int.ofNat (Q.arrows i j) * y j)) := by
      refine finSum_congr (fun i => ?_)
      rcases Decidable.em (i = v) with hi | hi
      · simp [hi]
      · simp only [hi, ↓reduceIte]
        refine finSum_congr (fun j => ?_)
        rcases Decidable.em (j = v) with hj | hj
        · subst hj
          simp [bgpReflect, hi]
        · simp [bgpReflect, bgpReflectionMap, hi, hj]
    rw [hRowV, hRest]
  rw [hDiagR, hDiagQ, hArrR, hArrQ]
  have hAlg : (Ax - x v) * (Ay - y v) - (Ax - x v) * Ay = x v * y v - Ax * y v := by
    rw [Int.mul_sub, Int.sub_mul, Int.sub_mul]
    omega
  omega

/-! ## 4. Part 3: Complete Classification & Derived Equivalence Class of `kA_3` -/

private theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases i with ⟨v, hv⟩
  match v with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr rfl)
  | n + 3 => omega

private def swap02 : Fin 3 → Fin 3
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 0

private def swap01 : Fin 3 → Fin 3
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 2

private def swap12 : Fin 3 → Fin 3
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 1

private def cyc120 : Fin 3 → Fin 3
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 0

private def cyc201 : Fin 3 → Fin 3
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1

private theorem perm3_cases (σ τ : Fin 3 → Fin 3) (hτσ : ∀ i, τ (σ i) = i) :
    (∀ i, σ i = i) ∨ (∀ i, σ i = swap12 i) ∨ (∀ i, σ i = swap01 i) ∨
    (∀ i, σ i = cyc120 i) ∨ (∀ i, σ i = cyc201 i) ∨ (∀ i, σ i = swap02 i) := by
  have h01 : σ 0 ≠ σ 1 := fun h => by
    have hEq := (hτσ 0).symm.trans ((congrArg τ h).trans (hτσ 1))
    cases hEq
  have h02 : σ 0 ≠ σ 2 := fun h => by
    have hEq := (hτσ 0).symm.trans ((congrArg τ h).trans (hτσ 2))
    cases hEq
  have h12 : σ 1 ≠ σ 2 := fun h => by
    have hEq := (hτσ 1).symm.trans ((congrArg τ h).trans (hτσ 2))
    cases hEq
  rcases fin3_cases (σ 0) with h0 | h0 | h0 <;>
  rcases fin3_cases (σ 1) with h1 | h1 | h1 <;>
  rcases fin3_cases (σ 2) with h2 | h2 | h2
  all_goals
    try (rw [h0, h1] at h01; exact absurd rfl h01)
    try (rw [h0, h2] at h02; exact absurd rfl h02)
    try (rw [h1, h2] at h12; exact absurd rfl h12)
  · left; intro i; rcases fin3_cases i with rfl | rfl | rfl <;> assumption
  · right; left; intro i; rcases fin3_cases i with rfl | rfl | rfl <;> assumption
  · right; right; left; intro i; rcases fin3_cases i with rfl | rfl | rfl <;> assumption
  · right; right; right; left; intro i; rcases fin3_cases i with rfl | rfl | rfl <;> assumption
  · right; right; right; right; left; intro i; rcases fin3_cases i with rfl | rfl | rfl <;> assumption
  · right; right; right; right; right; intro i; rcases fin3_cases i with rfl | rfl | rfl <;> assumption

private theorem not_permEquiv3 {A B : Mat 3}
    (h : (∃ i j : Fin 3, A i j ≠ B i j) ∧
         (∃ i j : Fin 3, A (swap12 i) (swap12 j) ≠ B i j) ∧
         (∃ i j : Fin 3, A (swap01 i) (swap01 j) ≠ B i j) ∧
         (∃ i j : Fin 3, A (cyc120 i) (cyc120 j) ≠ B i j) ∧
         (∃ i j : Fin 3, A (cyc201 i) (cyc201 j) ≠ B i j) ∧
         (∃ i j : Fin 3, A (swap02 i) (swap02 j) ≠ B i j)) :
    ¬ IsPermEquiv A B := by
  rintro ⟨σ, τ, hτσ, _, hEq⟩
  rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
  rcases perm3_cases σ τ hτσ with hσ | hσ | hσ | hσ | hσ | hσ
  · rcases h1 with ⟨i, j, hne⟩; have h0 := hEq i j; rw [hσ i, hσ j] at h0; exact hne h0
  · rcases h2 with ⟨i, j, hne⟩; have h0 := hEq i j; rw [hσ i, hσ j] at h0; exact hne h0
  · rcases h3 with ⟨i, j, hne⟩; have h0 := hEq i j; rw [hσ i, hσ j] at h0; exact hne h0
  · rcases h4 with ⟨i, j, hne⟩; have h0 := hEq i j; rw [hσ i, hσ j] at h0; exact hne h0
  · rcases h5 with ⟨i, j, hne⟩; have h0 := hEq i j; rw [hσ i, hσ j] at h0; exact hne h0
  · rcases h6 with ⟨i, j, hne⟩; have h0 := hEq i j; rw [hσ i, hσ j] at h0; exact hne h0

private theorem permEquiv_trans {n : Nat} {A B C : Mat n}
    (h1 : IsPermEquiv A B) (h2 : IsPermEquiv B C) : IsPermEquiv A C := by
  rcases h1 with ⟨σ1, τ1, h1a, h1b, h1e⟩
  rcases h2 with ⟨σ2, τ2, h2a, h2b, h2e⟩
  refine ⟨fun i => σ1 (σ2 i), fun i => τ2 (τ1 i), ?_, ?_, ?_⟩
  · intro i; dsimp only; rw [h1a, h2a]
  · intro i; dsimp only; rw [h2b, h1b]
  · intro i j; dsimp only; rw [h1e, h2e]

private theorem classify_centered (B : TreeBoundQuiver3)
    (h02 : B.adj 0 2 = 0) (h20 : B.adj 2 0 = 0) :
    IsPermEquiv (cartanTree3 B) (cartanTree3 a3Linear) ∨
    IsPermEquiv (cartanTree3 B) (cartanTree3 a3Sink) ∨
    IsPermEquiv (cartanTree3 B) (cartanTree3 a3Source) ∨
    IsPermEquiv (cartanTree3 B) (cartanTree3 a3RadSqZero) := by
  have h00 := B.no_loops 0
  have h11 := B.no_loops 1
  have h22 := B.no_loops 2
  have hs01 := B.simple_asym 0 1
  have hs12 := B.simple_asym 1 2
  have hTwo : B.adj 0 1 + B.adj 1 0 + B.adj 1 2 + B.adj 2 1 = 2 := by
    have ht := B.two_edges
    rw [finSumNat3, finSumNat3, finSumNat3, finSumNat3] at ht
    omega
  have hPair01 : (B.adj 0 1 = 1 ∧ B.adj 1 0 = 0) ∨ (B.adj 0 1 = 0 ∧ B.adj 1 0 = 1) := by omega
  have hPair12 : (B.adj 1 2 = 1 ∧ B.adj 2 1 = 0) ∨ (B.adj 1 2 = 0 ∧ B.adj 2 1 = 1) := by omega
  rcases hPair01 with ⟨ha01, ha10⟩ | ⟨ha01, ha10⟩ <;>
  rcases hPair12 with ⟨ha12, ha21⟩ | ⟨ha12, ha21⟩
  · cases hRel : B.rel 0 1 2
    · left
      refine ⟨id, id, fun _ => rfl, fun _ => rfl, fun i j => ?_⟩
      rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases fin3_cases j with rfl | rfl | rfl <;>
      simp [cartanTree3, a3Linear, h00, h11, h22, h02, h20, ha01, ha10, ha12, ha21, hRel]
    · right; right; right
      refine ⟨id, id, fun _ => rfl, fun _ => rfl, fun i j => ?_⟩
      rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases fin3_cases j with rfl | rfl | rfl <;>
      simp [cartanTree3, a3RadSqZero, h00, h11, h22, h02, h20, ha01, ha10, ha12, ha21, hRel]
  · right; left
    refine ⟨id, id, fun _ => rfl, fun _ => rfl, fun i j => ?_⟩
    rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases fin3_cases j with rfl | rfl | rfl <;>
    simp [cartanTree3, a3Sink, h00, h11, h22, h02, h20, ha01, ha10, ha12, ha21]
  · right; right; left
    refine ⟨id, id, fun _ => rfl, fun _ => rfl, fun i j => ?_⟩
    rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases fin3_cases j with rfl | rfl | rfl <;>
    simp [cartanTree3, a3Source, h00, h11, h22, h02, h20, ha01, ha10, ha12, ha21]
  · cases hRel : B.rel 2 1 0
    · left
      refine ⟨swap02, swap02, by decide, by decide, fun i j => ?_⟩
      rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases fin3_cases j with rfl | rfl | rfl <;>
      simp [swap02, cartanTree3, a3Linear, h00, h11, h22, h02, h20, ha01, ha10, ha12, ha21, hRel]
    · right; right; right
      refine ⟨swap02, swap02, by decide, by decide, fun i j => ?_⟩
      rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases fin3_cases j with rfl | rfl | rfl <;>
      simp [swap02, cartanTree3, a3RadSqZero, h00, h11, h22, h02, h20, ha01, ha10, ha12, ha21, hRel]

private def permTree3 (B : TreeBoundQuiver3) (σ : Fin 3 → Fin 3)
    (hSum : ∀ f : Fin 3 → Fin 3 → Nat,
      finSumNat (fun i => finSumNat (fun j => f (σ i) (σ j))) =
      finSumNat (fun i => finSumNat (fun j => f i j))) : TreeBoundQuiver3 where
  adj := fun i j => B.adj (σ i) (σ j)
  no_loops := fun i => B.no_loops (σ i)
  simple_asym := fun i j => B.simple_asym (σ i) (σ j)
  two_edges := (hSum B.adj).trans B.two_edges
  rel := fun i k j => B.rel (σ i) (σ k) (σ j)
  rel_valid := fun i k j h => B.rel_valid (σ i) (σ k) (σ j) h

private theorem cartanTree3_permTree3 (B : TreeBoundQuiver3) (σ : Fin 3 → Fin 3)
    (hInv : ∀ i, σ (σ i) = i)
    (hSum : ∀ f : Fin 3 → Fin 3 → Nat,
      finSumNat (fun i => finSumNat (fun j => f (σ i) (σ j))) =
      finSumNat (fun i => finSumNat (fun j => f i j)))
    (hCover : ∀ k : Fin 3, σ 0 = k ∨ σ 1 = k ∨ σ 2 = k) :
    IsPermEquiv (cartanTree3 B) (cartanTree3 (permTree3 B σ hSum)) := by
  refine ⟨σ, σ, hInv, hInv, fun i j => ?_⟩
  dsimp only [cartanTree3, permTree3]
  have hEqIff : (σ i = σ j) ↔ (i = j) :=
    ⟨fun h => (hInv i).symm.trans ((congrArg σ h).trans (hInv j)), congrArg σ⟩
  rcases Decidable.em (i = j) with hij | hij
  · subst hij; simp
  · have hsij : σ i ≠ σ j := fun h => hij (hEqIff.mp h)
    simp only [hij, hsij, ↓reduceIte]
    rcases Decidable.em (B.adj (σ i) (σ j) = 1) with hadj | hadj
    · simp [hadj]
    · simp only [hadj, ↓reduceIte]
      let P : Fin 3 → Prop := fun k =>
        B.adj (σ i) k = 1 ∧ B.adj k (σ j) = 1 ∧ B.rel (σ i) k (σ j) = false
      have hPathIff : (P 0 ∨ P 1 ∨ P 2) ↔ (P (σ 0) ∨ P (σ 1) ∨ P (σ 2)) := by
        constructor
        · rintro (h | h | h)
          · rcases hCover 0 with hc | hc | hc
            · exact Or.inl (by rw [hc]; exact h)
            · exact Or.inr (Or.inl (by rw [hc]; exact h))
            · exact Or.inr (Or.inr (by rw [hc]; exact h))
          · rcases hCover 1 with hc | hc | hc
            · exact Or.inl (by rw [hc]; exact h)
            · exact Or.inr (Or.inl (by rw [hc]; exact h))
            · exact Or.inr (Or.inr (by rw [hc]; exact h))
          · rcases hCover 2 with hc | hc | hc
            · exact Or.inl (by rw [hc]; exact h)
            · exact Or.inr (Or.inl (by rw [hc]; exact h))
            · exact Or.inr (Or.inr (by rw [hc]; exact h))
        · rintro (h | h | h)
          · rcases fin3_cases (σ 0) with hc | hc | hc
            · rw [hc] at h; exact Or.inl h
            · rw [hc] at h; exact Or.inr (Or.inl h)
            · rw [hc] at h; exact Or.inr (Or.inr h)
          · rcases fin3_cases (σ 1) with hc | hc | hc
            · rw [hc] at h; exact Or.inl h
            · rw [hc] at h; exact Or.inr (Or.inl h)
            · rw [hc] at h; exact Or.inr (Or.inr h)
          · rcases fin3_cases (σ 2) with hc | hc | hc
            · rw [hc] at h; exact Or.inl h
            · rw [hc] at h; exact Or.inr (Or.inl h)
            · rw [hc] at h; exact Or.inr (Or.inr h)
      have hPathEq : (P 0 ∨ P 1 ∨ P 2) = (P (σ 0) ∨ P (σ 1) ∨ P (σ 2)) := propext hPathIff
      simp only [P] at hPathEq
      simp only [hPathEq]

private theorem classify_treeBoundQuiver3 (B : TreeBoundQuiver3) :
    IsPermEquiv (cartanTree3 B) (cartanTree3 a3Linear) ∨
    IsPermEquiv (cartanTree3 B) (cartanTree3 a3Sink) ∨
    IsPermEquiv (cartanTree3 B) (cartanTree3 a3Source) ∨
    IsPermEquiv (cartanTree3 B) (cartanTree3 a3RadSqZero) := by
  have h00 := B.no_loops 0
  have h11 := B.no_loops 1
  have h22 := B.no_loops 2
  have hs01 := B.simple_asym 0 1
  have hs02 := B.simple_asym 0 2
  have hs12 := B.simple_asym 1 2
  have hTwo := B.two_edges
  rw [finSumNat3, finSumNat3, finSumNat3, finSumNat3] at hTwo
  have hZeroEdge :
      (B.adj 0 2 = 0 ∧ B.adj 2 0 = 0) ∨
      (B.adj 1 2 = 0 ∧ B.adj 2 1 = 0) ∨
      (B.adj 0 1 = 0 ∧ B.adj 1 0 = 0) := by omega
  rcases hZeroEdge with ⟨h02, h20⟩ | ⟨h12, h21⟩ | ⟨h01, h10⟩
  · exact classify_centered B h02 h20
  · have hSum01 : ∀ f : Fin 3 → Fin 3 → Nat,
        finSumNat (fun i => finSumNat (fun j => f (swap01 i) (swap01 j))) =
        finSumNat (fun i => finSumNat (fun j => f i j)) := by
      intro f
      rw [finSumNat3, finSumNat3, finSumNat3, finSumNat3,
          finSumNat3, finSumNat3, finSumNat3, finSumNat3]
      dsimp only [swap01]
      omega
    let B' := permTree3 B swap01 hSum01
    have hEq := cartanTree3_permTree3 B swap01 (by decide) hSum01 (by decide)
    rcases classify_centered B' h12 h21 with h | h | h | h
    · exact Or.inl (permEquiv_trans hEq h)
    · exact Or.inr (Or.inl (permEquiv_trans hEq h))
    · exact Or.inr (Or.inr (Or.inl (permEquiv_trans hEq h)))
    · exact Or.inr (Or.inr (Or.inr (permEquiv_trans hEq h)))
  · have hSum12 : ∀ f : Fin 3 → Fin 3 → Nat,
        finSumNat (fun i => finSumNat (fun j => f (swap12 i) (swap12 j))) =
        finSumNat (fun i => finSumNat (fun j => f i j)) := by
      intro f
      rw [finSumNat3, finSumNat3, finSumNat3, finSumNat3,
          finSumNat3, finSumNat3, finSumNat3, finSumNat3]
      dsimp only [swap12]
      omega
    let B' := permTree3 B swap12 hSum12
    have hEq := cartanTree3_permTree3 B swap12 (by decide) hSum12 (by decide)
    rcases classify_centered B' h01 h10 with h | h | h | h
    · exact Or.inl (permEquiv_trans hEq h)
    · exact Or.inr (Or.inl (permEquiv_trans hEq h))
    · exact Or.inr (Or.inr (Or.inl (permEquiv_trans hEq h)))
    · exact Or.inr (Or.inr (Or.inr (permEquiv_trans hEq h)))

private def mat3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Int) : Mat 3
  | ⟨0, _⟩, ⟨0, _⟩ => a00
  | ⟨0, _⟩, ⟨1, _⟩ => a01
  | ⟨0, _⟩, ⟨2, _⟩ => a02
  | ⟨1, _⟩, ⟨0, _⟩ => a10
  | ⟨1, _⟩, ⟨1, _⟩ => a11
  | ⟨1, _⟩, ⟨2, _⟩ => a12
  | ⟨2, _⟩, ⟨0, _⟩ => a20
  | ⟨2, _⟩, ⟨1, _⟩ => a21
  | ⟨2, _⟩, ⟨2, _⟩ => a22

private theorem mat3_eq_of_entries {A B : Mat 3}
    (h : ∀ i j : Fin 3, A i j = B i j) : A = B := by
  funext i j
  exact h i j

private theorem euler_a3Linear_a3Sink :
    IsEulerCongruent (cartanTree3 a3Linear) (cartanTree3 a3Sink) := by
  let D := mat3 (-1) (-1) 0 1 0 0 0 1 1
  let Dinv := mat3 0 1 0 (-1) (-1) 0 1 1 1
  refine ⟨D, Dinv, mat3_eq_of_entries (by decide), mat3_eq_of_entries (by decide),
    mat3_eq_of_entries (by decide)⟩

private theorem euler_a3Linear_a3Source :
    IsEulerCongruent (cartanTree3 a3Linear) (cartanTree3 a3Source) := by
  let D := mat3 (-1) (-1) 0 0 0 (-1) 0 1 1
  let Dinv := mat3 (-1) (-1) (-1) 0 1 1 0 (-1) 0
  refine ⟨D, Dinv, mat3_eq_of_entries (by decide), mat3_eq_of_entries (by decide),
    mat3_eq_of_entries (by decide)⟩

private theorem euler_a3Linear_a3RadSqZero :
    IsEulerCongruent (cartanTree3 a3Linear) (cartanTree3 a3RadSqZero) := by
  let D := mat3 (-1) (-1) 0 1 0 0 0 0 (-1)
  let Dinv := mat3 0 1 0 (-1) (-1) 0 0 0 (-1)
  refine ⟨D, Dinv, mat3_eq_of_entries (by decide), mat3_eq_of_entries (by decide),
    mat3_eq_of_entries (by decide)⟩

private theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  cases a with
  | ofNat n => exact Int.natCast_nonneg (n * n)
  | negSucc n =>
    have h : Int.negSucc n * Int.negSucc n = Int.ofNat ((n + 1) * (n + 1)) := rfl
    rw [h]
    exact Int.natCast_nonneg _

private theorem int_sq_pos {a : Int} (h : a ≠ 0) : 0 < a * a := by
  cases a with
  | ofNat n =>
    match n with
    | 0 => exact absurd rfl h
    | k + 1 =>
      change (0 : Int) < Int.ofNat ((k + 1) * (k + 1))
      exact Int.ofNat_lt.mpr (Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k))
  | negSucc n =>
    change (0 : Int) < Int.ofNat ((n + 1) * (n + 1))
    exact Int.ofNat_lt.mpr (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n))

private theorem posDef_a3Linear : IsPosDef (cartanTree3 a3Linear) := by
  intro x ⟨k, hxk⟩
  have hForm : 2 * titsForm (cartanTree3 a3Linear) x =
      x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + (x 0 + x 1 + x 2) * (x 0 + x 1 + x 2) := by
    dsimp only [titsForm]
    rw [finSum3, finSum3, finSum3, finSum3]
    have e00 : cartanTree3 a3Linear 0 0 = 1 := rfl
    have e01 : cartanTree3 a3Linear 0 1 = 1 := rfl
    have e02 : cartanTree3 a3Linear 0 2 = 1 := rfl
    have e10 : cartanTree3 a3Linear 1 0 = 0 := rfl
    have e11 : cartanTree3 a3Linear 1 1 = 1 := rfl
    have e12 : cartanTree3 a3Linear 1 2 = 1 := rfl
    have e20 : cartanTree3 a3Linear 2 0 = 0 := rfl
    have e21 : cartanTree3 a3Linear 2 1 = 0 := rfl
    have e22 : cartanTree3 a3Linear 2 2 = 1 := rfl
    rw [e00, e01, e02, e10, e11, e12, e20, e21, e22]
    have hExpand : (x 0 + x 1 + x 2) * (x 0 + x 1 + x 2) =
        x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + 2 * (x 0 * x 1) + 2 * (x 0 * x 2) + 2 * (x 1 * x 2) := by
      have h1 : (x 0 + x 1 + x 2) * (x 0 + x 1 + x 2) =
          (x 0 + x 1 + x 2) * x 0 + (x 0 + x 1 + x 2) * x 1 + (x 0 + x 1 + x 2) * x 2 := by
        rw [Int.mul_add, Int.mul_add]
      rw [h1, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
      have c01 : x 1 * x 0 = x 0 * x 1 := Int.mul_comm _ _
      have c02 : x 2 * x 0 = x 0 * x 2 := Int.mul_comm _ _
      have c12 : x 2 * x 1 = x 1 * x 2 := Int.mul_comm _ _
      omega
    rw [hExpand]
    simp only [Int.mul_one, Int.mul_zero, Int.zero_mul]
    omega
  have h0 := int_sq_nonneg (x 0)
  have h1 := int_sq_nonneg (x 1)
  have h2 := int_sq_nonneg (x 2)
  have hs := int_sq_nonneg (x 0 + x 1 + x 2)
  rcases fin3_cases k with rfl | rfl | rfl
  · have hp := int_sq_pos hxk; omega
  · have hp := int_sq_pos hxk; omega
  · have hp := int_sq_pos hxk; omega

private theorem a3Linear_coxeter_order4 :
    ∃ Cinv : Mat 3,
      matMul (cartanTree3 a3Linear) Cinv = matId 3 ∧
      matMul Cinv (cartanTree3 a3Linear) = matId 3 ∧
      let Φ := matNeg (matMul Cinv (matTrans (cartanTree3 a3Linear)))
      matPow Φ 4 = matId 3 ∧
      matPow Φ 1 ≠ matId 3 ∧
      matPow Φ 2 ≠ matId 3 ∧
      matPow Φ 3 ≠ matId 3 := by
  let Cinv := mat3 1 (-1) 0 0 1 (-1) 0 0 1
  refine ⟨Cinv, mat3_eq_of_entries (by decide), mat3_eq_of_entries (by decide),
    mat3_eq_of_entries (by decide), ?_, ?_, ?_⟩
  · intro h; exact absurd (congrFun (congrFun h 0) 0) (by decide)
  · intro h; exact absurd (congrFun (congrFun h 0) 0) (by decide)
  · intro h; exact absurd (congrFun (congrFun h 0) 0) (by decide)

private theorem a3_derived_invariants :
    ∀ B ∈ [a3Linear, a3Sink, a3Source, a3RadSqZero],
      IsPosDef (cartanTree3 B) ∧
      ∃ Cinv : Mat 3,
        matMul (cartanTree3 B) Cinv = matId 3 ∧
        matMul Cinv (cartanTree3 B) = matId 3 ∧
        let Φ := matNeg (matMul Cinv (matTrans (cartanTree3 B)))
        matPow Φ 4 = matId 3 ∧
        matPow Φ 1 ≠ matId 3 ∧
        matPow Φ 2 ≠ matId 3 ∧
        matPow Φ 3 ≠ matId 3 := by
  rcases a3Linear_coxeter_order4 with ⟨C1inv, h1R, h1L, h14, h11, h12, h13⟩
  have hFromCong : ∀ (B : TreeBoundQuiver3) (Cinv : Mat 3),
      IsEulerCongruent (cartanTree3 a3Linear) (cartanTree3 B) →
      matMul (cartanTree3 B) Cinv = matId 3 →
      matMul Cinv (cartanTree3 B) = matId 3 →
      IsPosDef (cartanTree3 B) ∧
      ∃ Ci : Mat 3,
        matMul (cartanTree3 B) Ci = matId 3 ∧
        matMul Ci (cartanTree3 B) = matId 3 ∧
        let Φ := matNeg (matMul Ci (matTrans (cartanTree3 B)))
        matPow Φ 4 = matId 3 ∧
        matPow Φ 1 ≠ matId 3 ∧
        matPow Φ 2 ≠ matId 3 ∧
        matPow Φ 3 ≠ matId 3 := by
    intro B Cinv hCong hBR hBL
    refine ⟨euler_preserves_posDef hCong posDef_a3Linear, Cinv, hBR, hBL, ?_, ?_, ?_, ?_⟩
    · exact (euler_preserves_coxeter_period hCong h1R h1L hBR hBL 4).mp h14
    · intro h; exact h11 ((euler_preserves_coxeter_period hCong h1R h1L hBR hBL 1).mpr h)
    · intro h; exact h12 ((euler_preserves_coxeter_period hCong h1R h1L hBR hBL 2).mpr h)
    · intro h; exact h13 ((euler_preserves_coxeter_period hCong h1R h1L hBR hBL 3).mpr h)
  intro B hB
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl | rfl | rfl
  · exact ⟨posDef_a3Linear, C1inv, h1R, h1L, h14, h11, h12, h13⟩
  · exact hFromCong a3Sink (mat3 1 (-1) 0 0 1 0 0 (-1) 1) euler_a3Linear_a3Sink
      (mat3_eq_of_entries (by decide)) (mat3_eq_of_entries (by decide))
  · exact hFromCong a3Source (mat3 1 0 0 (-1) 1 (-1) 0 0 1) euler_a3Linear_a3Source
      (mat3_eq_of_entries (by decide)) (mat3_eq_of_entries (by decide))
  · exact hFromCong a3RadSqZero (mat3 1 (-1) 1 0 1 (-1) 0 0 1) euler_a3Linear_a3RadSqZero
      (mat3_eq_of_entries (by decide)) (mat3_eq_of_entries (by decide))

/-! ## 5. Part 4: Dynkin `A_2` vs. Affine Kronecker `Ã_1` Separation -/

private theorem fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨v, hv⟩
  match v with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr rfl
  | n + 2 => omega

private theorem posDef_a2Quiver : IsPosDef (ringelMat a2Quiver) := by
  intro x ⟨k, hxk⟩
  have hForm : 2 * titsForm (ringelMat a2Quiver) x =
      x 0 * x 0 + x 1 * x 1 + (x 0 - x 1) * (x 0 - x 1) := by
    dsimp only [titsForm]
    rw [finSum2, finSum2, finSum2]
    have e00 : ringelMat a2Quiver 0 0 = 1 := rfl
    have e01 : ringelMat a2Quiver 0 1 = -1 := rfl
    have e10 : ringelMat a2Quiver 1 0 = 0 := rfl
    have e11 : ringelMat a2Quiver 1 1 = 1 := rfl
    rw [e00, e01, e10, e11]
    have hSq : (x 0 - x 1) * (x 0 - x 1) = x 0 * x 0 + x 1 * x 1 - 2 * (x 0 * x 1) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (x 1) (x 0)]
      omega
    rw [hSq]
    simp only [Int.mul_one, Int.mul_zero, Int.zero_mul, Int.mul_neg, Int.neg_mul]
    omega
  have h0 := int_sq_nonneg (x 0)
  have h1 := int_sq_nonneg (x 1)
  have hd := int_sq_nonneg (x 0 - x 1)
  rcases fin2_cases k with rfl | rfl
  · have hp := int_sq_pos hxk; omega
  · have hp := int_sq_pos hxk; omega

private theorem not_posDef_kroneckerQuiver : ¬ IsPosDef (ringelMat kroneckerQuiver) := by
  intro hPos
  have hLt := hPos (fun _ => (1 : Int)) ⟨0, by decide⟩
  exact absurd hLt (by decide)

private theorem not_eulerCongruent_a2_kronecker :
    ¬ IsEulerCongruent (ringelMat a2Quiver) (ringelMat kroneckerQuiver) := by
  intro hCong
  exact not_posDef_kroneckerQuiver (euler_preserves_posDef hCong posDef_a2Quiver)

end OMA.S_mo_370828

theorem OMA.solution : type_of% @OMA.S_mo_370828.main :=
  ⟨⟨fun E => OMA.S_mo_370828.euler_refl E,
    fun h => OMA.S_mo_370828.euler_symm h,
    fun h1 h2 => OMA.S_mo_370828.euler_trans h1 h2,
    fun hC hP => OMA.S_mo_370828.euler_preserves_posDef hC hP,
    fun hC h1R h1L h2R h2L k =>
      OMA.S_mo_370828.euler_preserves_coxeter_period hC h1R h1L h2R h2L k⟩,
   fun Q v hSink =>
     ⟨fun x => OMA.S_mo_370828.bgpReflectionMap_invol Q v x,
      fun x y => OMA.S_mo_370828.bgpReflectionMap_isometry Q v hSink x y⟩,
   ⟨⟨OMA.S_mo_370828.not_permEquiv3 (by decide),
     OMA.S_mo_370828.not_permEquiv3 (by decide),
     OMA.S_mo_370828.not_permEquiv3 (by decide),
     OMA.S_mo_370828.not_permEquiv3 (by decide),
     OMA.S_mo_370828.not_permEquiv3 (by decide),
     OMA.S_mo_370828.not_permEquiv3 (by decide)⟩,
    fun B => OMA.S_mo_370828.classify_treeBoundQuiver3 B,
    ⟨OMA.S_mo_370828.euler_a3Linear_a3Sink,
     OMA.S_mo_370828.euler_a3Linear_a3Source,
     OMA.S_mo_370828.euler_a3Linear_a3RadSqZero⟩,
    OMA.S_mo_370828.a3_derived_invariants⟩,
   ⟨OMA.S_mo_370828.posDef_a2Quiver,
    OMA.S_mo_370828.not_posDef_kroneckerQuiver,
    OMA.S_mo_370828.not_eulerCongruent_a2_kronecker⟩⟩
