import OMAStatements.S_mo_356594

namespace OMA.S_mo_356594.Proof

/-! ### Section 1: Basic commutative ring and finite sum lemmas -/

private lemma r_add_zero (R : CommRingData) (x : R.Carrier) : R.add x R.zero = x := by
  rw [R.add_comm, R.zero_add]

private lemma r_mul_one (R : CommRingData) (x : R.Carrier) : R.mul x R.one = x := by
  rw [R.mul_comm, R.one_mul]

private lemma r_add_mul (R : CommRingData) (x y z : R.Carrier) :
    R.mul (R.add x y) z = R.add (R.mul x z) (R.mul y z) := by
  rw [R.mul_comm, R.mul_add, R.mul_comm z x, R.mul_comm z y]

private lemma r_add_left_cancel (R : CommRingData) {a b c : R.Carrier}
    (h : R.add a b = R.add a c) : b = c := by
  calc
    b = R.add R.zero b := (R.zero_add b).symm
    _ = R.add (R.add a (R.neg a)) b := by rw [R.add_neg]
    _ = R.add (R.add (R.neg a) a) b := by rw [R.add_comm a (R.neg a)]
    _ = R.add (R.neg a) (R.add a b) := R.add_assoc _ _ _
    _ = R.add (R.neg a) (R.add a c) := by rw [h]
    _ = R.add (R.add (R.neg a) a) c := (R.add_assoc _ _ _).symm
    _ = R.add (R.add a (R.neg a)) c := by rw [R.add_comm (R.neg a) a]
    _ = R.add R.zero c := by rw [R.add_neg]
    _ = c := R.zero_add c

private lemma r_mul_zero (R : CommRingData) (x : R.Carrier) : R.mul x R.zero = R.zero := by
  apply r_add_left_cancel R (a := R.mul x R.zero)
  rw [← R.mul_add, R.zero_add, r_add_zero]

private lemma r_zero_mul (R : CommRingData) (x : R.Carrier) : R.mul R.zero x = R.zero := by
  rw [R.mul_comm, r_mul_zero]

private lemma rFinSum_congr (R : CommRingData) {m : Nat} {f g : Fin m → R.Carrier}
    (h : ∀ i, f i = g i) : rFinSum R f = rFinSum R g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [rFinSum]
    rw [h ⟨0, Nat.zero_lt_succ m⟩, ih (fun i => h i.succ)]

private lemma rFinSum_zero (R : CommRingData) {m : Nat} :
    rFinSum R (fun _ : Fin m => R.zero) = R.zero := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [rFinSum, R.zero_add, ih]

private lemma rFinSum_add (R : CommRingData) {m : Nat} (f g : Fin m → R.Carrier) :
    rFinSum R (fun i => R.add (f i) (g i)) = R.add (rFinSum R f) (rFinSum R g) := by
  induction m with
  | zero => simp only [rFinSum, R.zero_add]
  | succ m ih =>
    simp only [rFinSum]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    rw [R.add_assoc, R.add_assoc]
    congr 1
    rw [← R.add_assoc, R.add_comm (g ⟨0, Nat.zero_lt_succ m⟩), R.add_assoc]

private lemma rFinSum_mul_left (R : CommRingData) {m : Nat} (c : R.Carrier)
    (f : Fin m → R.Carrier) :
    R.mul c (rFinSum R f) = rFinSum R (fun i => R.mul c (f i)) := by
  induction m with
  | zero => exact r_mul_zero R c
  | succ m ih =>
    simp only [rFinSum]
    rw [R.mul_add, ih]

private lemma rFinSum_mul_right (R : CommRingData) {m : Nat} (f : Fin m → R.Carrier)
    (c : R.Carrier) :
    R.mul (rFinSum R f) c = rFinSum R (fun i => R.mul (f i) c) := by
  rw [R.mul_comm, rFinSum_mul_left]
  apply rFinSum_congr
  intro i
  exact R.mul_comm c (f i)

private lemma rFinSum_swap (R : CommRingData) {m n : Nat} (f : Fin m → Fin n → R.Carrier) :
    rFinSum R (fun i => rFinSum R (fun j => f i j)) =
      rFinSum R (fun j => rFinSum R (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [rFinSum]
    exact (rFinSum_zero R).symm
  | succ m ih =>
    simp only [rFinSum]
    rw [ih (fun i j => f i.succ j), ← rFinSum_add]

private lemma rFinSum_ite_eq (R : CommRingData) {m : Nat} (k : Fin m) (g : Fin m → R.Carrier) :
    rFinSum R (fun i => if i = k then g i else R.zero) = g k := by
  induction m with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    cases k using Fin.cases with
    | zero =>
      simp only [rFinSum]
      have h0 : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) = 0 := rfl
      rw [h0, if_pos rfl]
      have htail : rFinSum R (fun i : Fin m => if i.succ = (0 : Fin (m + 1)) then g i.succ else R.zero) =
          R.zero := by
        rw [rFinSum_congr R (g := fun _ => R.zero) (fun i => by
          have hne : i.succ ≠ (0 : Fin (m + 1)) := Fin.succ_ne_zero i
          simp [hne])]
        exact rFinSum_zero R
      rw [htail, r_add_zero]
    | succ k' =>
      simp only [rFinSum]
      have hne : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) ≠ k'.succ := (Fin.succ_ne_zero k').symm
      rw [if_neg hne, R.zero_add]
      have hEq : (fun i : Fin m => if i.succ = k'.succ then g i.succ else R.zero) =
          (fun i : Fin m => if i = k' then g i.succ else R.zero) := by
        funext i
        by_cases hi : i = k'
        · subst hi; simp
        · have hns : i.succ ≠ k'.succ := fun h => hi (Fin.succ_inj.mp h)
          simp [hi, hns]
      rw [hEq, ih k' (fun i => g i.succ)]

private lemma rFinSum_ite_eq' (R : CommRingData) {m : Nat} (k : Fin m) (g : Fin m → R.Carrier) :
    rFinSum R (fun i => if k = i then g i else R.zero) = g k := by
  rw [rFinSum_congr R (g := fun i => if i = k then g i else R.zero) (fun i => by
    by_cases hi : i = k
    · subst hi; simp
    · have h2 : k ≠ i := fun h => hi h.symm
      simp [hi, h2])]
  exact rFinSum_ite_eq R k g

/-! ### Section 2: Finite-rank algebra and dual bimodule identities -/

private def vecFinSum (R : CommRingData) {m d : Nat} (f : Fin m → Fin d → R.Carrier) :
    Fin d → R.Carrier :=
  fun k => rFinSum R (fun i => f i k)

private lemma alg_mul_zero {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (a : Fin d → R.Carrier) : A.mul a (fun _ => R.zero) = (fun _ => R.zero) := by
  have h1 : (fun _ : Fin d => R.zero) = vecSmul R R.zero A.one := by
    funext i; exact (r_zero_mul R (A.one i)).symm
  rw [h1, A.mul_smul]
  funext i
  change R.mul R.zero (A.mul a A.one i) = R.mul R.zero (A.one i)
  rw [r_zero_mul, r_zero_mul]

private lemma alg_zero_mul {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (a : Fin d → R.Carrier) : A.mul (fun _ => R.zero) a = (fun _ => R.zero) := by
  have h1 : (fun _ : Fin d => R.zero) = vecSmul R R.zero A.one := by
    funext i; exact (r_zero_mul R (A.one i)).symm
  rw [h1, A.smul_mul]
  funext i
  change R.mul R.zero (A.mul A.one a i) = R.mul R.zero (A.one i)
  rw [r_zero_mul, r_zero_mul]

private lemma vec_eq_sum_stdBasis (R : CommRingData) {d : Nat} (u : Fin d → R.Carrier) :
    u = vecFinSum R (fun i => vecSmul R (u i) (stdBasis R d i)) := by
  funext k
  simp only [vecFinSum, vecSmul, stdBasis]
  have h1 : (fun i : Fin d => R.mul (u i) (if i = k then R.one else R.zero)) =
      (fun i : Fin d => if i = k then u i else R.zero) := by
    funext i
    by_cases hi : i = k
    · simp [hi, r_mul_one]
    · simp [hi, r_mul_zero]
  rw [h1, rFinSum_ite_eq]

private lemma alg_mul_vecFinSum_left {R : CommRingData} {d m : Nat} (A : FinFreeAlg R d)
    (f : Fin m → Fin d → R.Carrier) (b : Fin d → R.Carrier) :
    A.mul (vecFinSum R f) b = vecFinSum R (fun i => A.mul (f i) b) := by
  induction m with
  | zero => exact alg_zero_mul A b
  | succ m ih =>
    have hsplit : vecFinSum R f =
        vecAdd R (f ⟨0, Nat.zero_lt_succ m⟩) (vecFinSum R (fun i => f i.succ)) := rfl
    rw [hsplit, A.add_mul, ih (fun i => f i.succ)]
    rfl

private lemma alg_mul_vecFinSum_right {R : CommRingData} {d m : Nat} (A : FinFreeAlg R d)
    (a : Fin d → R.Carrier) (f : Fin m → Fin d → R.Carrier) :
    A.mul a (vecFinSum R f) = vecFinSum R (fun i => A.mul a (f i)) := by
  induction m with
  | zero => exact alg_mul_zero A a
  | succ m ih =>
    have hsplit : vecFinSum R f =
        vecAdd R (f ⟨0, Nat.zero_lt_succ m⟩) (vecFinSum R (fun i => f i.succ)) := rfl
    rw [hsplit, A.mul_add, ih (fun i => f i.succ)]
    rfl

private lemma vecPair_stdBasis_left (R : CommRingData) {d : Nat} (i : Fin d)
    (u : Fin d → R.Carrier) : vecPair R (stdBasis R d i) u = u i := by
  simp only [vecPair, stdBasis]
  rw [rFinSum_congr R (g := fun j => if i = j then u j else R.zero) (fun j => by
    by_cases h : i = j
    · simp [h, R.one_mul]
    · simp [h, r_zero_mul])]
  exact rFinSum_ite_eq' R i u

private lemma vecPair_stdBasis_right (R : CommRingData) {d : Nat}
    (φ : Fin d → R.Carrier) (i : Fin d) : vecPair R φ (stdBasis R d i) = φ i := by
  simp only [vecPair, stdBasis]
  rw [rFinSum_congr R (g := fun j => if i = j then φ j else R.zero) (fun j => by
    by_cases h : i = j
    · simp [h, r_mul_one]
    · simp [h, r_mul_zero])]
  exact rFinSum_ite_eq' R i φ

private lemma vecPair_vecFinSum_right (R : CommRingData) {d m : Nat}
    (φ : Fin d → R.Carrier) (f : Fin m → Fin d → R.Carrier) :
    vecPair R φ (vecFinSum R f) = rFinSum R (fun i => vecPair R φ (f i)) := by
  simp only [vecPair, vecFinSum]
  rw [rFinSum_congr R (fun k => rFinSum_mul_left R (φ k) (fun i => f i k))]
  exact rFinSum_swap R (fun k i => R.mul (φ k) (f i k))

private lemma vecPair_smul_right (R : CommRingData) {d : Nat}
    (φ : Fin d → R.Carrier) (r : R.Carrier) (u : Fin d → R.Carrier) :
    vecPair R φ (vecSmul R r u) = R.mul r (vecPair R φ u) := by
  simp only [vecPair, vecSmul, rFinSum_mul_left]
  apply rFinSum_congr
  intro i
  rw [← R.mul_assoc, R.mul_comm (φ i) r, R.mul_assoc]

private lemma vecPair_daLeftAct {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (a φ u : Fin d → R.Carrier) :
    vecPair R (daLeftAct A a φ) u = vecPair R φ (A.mul u a) := by
  have hrhs : vecPair R φ (A.mul u a) =
      rFinSum R (fun i => vecPair R φ (A.mul (vecSmul R (u i) (stdBasis R d i)) a)) := by
    calc
      vecPair R φ (A.mul u a) =
          vecPair R φ (A.mul (vecFinSum R (fun i => vecSmul R (u i) (stdBasis R d i))) a) := by
            rw [← vec_eq_sum_stdBasis R u]
      _ = vecPair R φ (vecFinSum R (fun i => A.mul (vecSmul R (u i) (stdBasis R d i)) a)) := by
            rw [alg_mul_vecFinSum_left]
      _ = _ := vecPair_vecFinSum_right R φ _
  rw [hrhs]
  change rFinSum R (fun i => R.mul (vecPair R φ (A.mul (stdBasis R d i) a)) (u i)) = _
  apply rFinSum_congr
  intro i
  rw [A.smul_mul, vecPair_smul_right, R.mul_comm]

private lemma vecPair_daRightAct {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (φ b u : Fin d → R.Carrier) :
    vecPair R (daRightAct A φ b) u = vecPair R φ (A.mul b u) := by
  have hrhs : vecPair R φ (A.mul b u) =
      rFinSum R (fun i => vecPair R φ (A.mul b (vecSmul R (u i) (stdBasis R d i)))) := by
    calc
      vecPair R φ (A.mul b u) =
          vecPair R φ (A.mul b (vecFinSum R (fun i => vecSmul R (u i) (stdBasis R d i)))) := by
            rw [← vec_eq_sum_stdBasis R u]
      _ = vecPair R φ (vecFinSum R (fun i => A.mul b (vecSmul R (u i) (stdBasis R d i)))) := by
            rw [alg_mul_vecFinSum_right]
      _ = _ := vecPair_vecFinSum_right R φ _
  rw [hrhs]
  change rFinSum R (fun i => R.mul (vecPair R φ (A.mul b (stdBasis R d i))) (u i)) = _
  apply rFinSum_congr
  intro i
  rw [A.mul_smul, vecPair_smul_right, R.mul_comm]

private lemma daLeftAct_add_left {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (a b φ : Fin d → R.Carrier) :
    daLeftAct A (vecAdd R a b) φ = vecAdd R (daLeftAct A a φ) (daLeftAct A b φ) := by
  funext k
  simp only [daLeftAct, vecAdd, vecPair, A.mul_add]
  rw [← rFinSum_add]
  apply rFinSum_congr
  intro i
  exact R.mul_add (φ i) _ _

private lemma daLeftAct_add_right {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (a φ₁ φ₂ : Fin d → R.Carrier) :
    daLeftAct A a (vecAdd R φ₁ φ₂) = vecAdd R (daLeftAct A a φ₁) (daLeftAct A a φ₂) := by
  funext k
  simp only [daLeftAct, vecAdd, vecPair]
  rw [← rFinSum_add]
  apply rFinSum_congr
  intro i
  exact r_add_mul R (φ₁ i) (φ₂ i) _

private lemma daLeftAct_zero_left {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (φ : Fin d → R.Carrier) :
    daLeftAct A (fun _ => R.zero) φ = (fun _ => R.zero) := by
  funext k
  simp only [daLeftAct, alg_mul_zero, vecPair]
  rw [rFinSum_congr R (fun i => r_mul_zero R (φ i)), rFinSum_zero]

private lemma daLeftAct_zero_right {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (a : Fin d → R.Carrier) :
    daLeftAct A a (fun _ => R.zero) = (fun _ => R.zero) := by
  funext k
  simp only [daLeftAct, vecPair]
  rw [rFinSum_congr R (fun i => r_zero_mul R _), rFinSum_zero]

private lemma daLeftAct_mul {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (a b φ : Fin d → R.Carrier) :
    daLeftAct A (A.mul a b) φ = daLeftAct A a (daLeftAct A b φ) := by
  funext k
  simp only [daLeftAct]
  rw [vecPair_daLeftAct, A.mul_assoc]

private lemma daLeftAct_one {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (φ : Fin d → R.Carrier) : daLeftAct A A.one φ = φ := by
  funext k
  simp only [daLeftAct, A.mul_one, vecPair_stdBasis_right]

private lemma daLeftAct_daRightAct {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (a φ b : Fin d → R.Carrier) :
    daLeftAct A a (daRightAct A φ b) = daRightAct A (daLeftAct A a φ) b := by
  funext k
  simp only [daLeftAct, daRightAct]
  rw [vecPair_daRightAct, vecPair_daLeftAct, A.mul_assoc]

private lemma daRightAct_one {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (φ : Fin d → R.Carrier) : daRightAct A φ A.one = φ := by
  funext k
  simp only [daRightAct, A.one_mul, vecPair_stdBasis_right]

private lemma daRightAct_smul_one {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (φ : Fin d → R.Carrier) (r : R.Carrier) :
    daRightAct A φ (vecSmul R r A.one) = vecSmul R r φ := by
  funext k
  simp only [daRightAct, A.smul_mul, A.one_mul, vecPair_smul_right, vecPair_stdBasis_right, vecSmul]

private lemma daLeftAct_smul_one {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (r : R.Carrier) (φ : Fin d → R.Carrier) :
    daLeftAct A (vecSmul R r A.one) φ = vecSmul R r φ := by
  funext k
  simp only [daLeftAct, A.mul_smul, A.mul_one, vecPair_smul_right, vecPair_stdBasis_right, vecSmul]

private lemma daRightAct_stdBasis_eq_sum {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (p : Fin d) (a : Fin d → R.Carrier) :
    daRightAct A (stdBasis R d p) a =
      vecFinSum R (fun i => vecSmul R (A.mul a (stdBasis R d i) p) (stdBasis R d i)) := by
  rw [vec_eq_sum_stdBasis R (daRightAct A (stdBasis R d p) a)]
  funext k
  simp only [vecFinSum, vecSmul, daRightAct, vecPair_stdBasis_left]

private lemma daLeftAct_stdBasis_eq_sum {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (b : Fin d → R.Carrier) (q : Fin d) :
    daLeftAct A b (stdBasis R d q) =
      vecFinSum R (fun j => vecSmul R (A.mul (stdBasis R d j) b q) (stdBasis R d j)) := by
  rw [vec_eq_sum_stdBasis R (daLeftAct A b (stdBasis R d q))]
  funext k
  simp only [vecFinSum, vecSmul, daLeftAct, vecPair_stdBasis_left]

/-! ### Section 3: Enveloping dual `D(A^e)` identities -/

private def outerProd (R : CommRingData) {d : Nat} (φ ψ : Fin d → R.Carrier) :
    Fin d → Fin d → R.Carrier :=
  fun i j => R.mul (φ i) (ψ j)

private def matFinSum (R : CommRingData) {m d : Nat}
    (f : Fin m → Fin d → Fin d → R.Carrier) : Fin d → Fin d → R.Carrier :=
  fun i j => rFinSum R (fun t => f t i j)

private lemma mat_eq_sum_outerProd (R : CommRingData) {d : Nat}
    (Λ : Fin d → Fin d → R.Carrier) :
    Λ = matFinSum R (fun i => matFinSum R (fun j =>
      outerProd R (vecSmul R (Λ i j) (stdBasis R d i)) (stdBasis R d j))) := by
  funext p q
  simp only [matFinSum, outerProd, vecSmul, stdBasis]
  rw [rFinSum_congr R (g := fun i => if i = p then Λ i q else R.zero) (fun i => by
    by_cases hp : i = p
    · rw [if_pos hp, if_pos hp]
      rw [rFinSum_congr R (g := fun j => if j = q then Λ i j else R.zero) (fun j => by
        by_cases hq : j = q
        · simp [hq, r_mul_one]
        · simp [hq, r_mul_zero])]
      exact rFinSum_ite_eq R q (fun j => Λ i j)
    · rw [if_neg hp, if_neg hp]
      rw [rFinSum_congr R (g := fun _ => R.zero) (fun j => by simp [r_mul_zero, r_zero_mul])]
      exact rFinSum_zero R)]
  exact (rFinSum_ite_eq R p (fun i => Λ i q)).symm

private lemma matPair_vecFinSum_left (R : CommRingData) {d m : Nat}
    (Λ : Fin d → Fin d → R.Carrier) (f : Fin m → Fin d → R.Carrier) (v : Fin d → R.Carrier) :
    matPair R Λ (vecFinSum R f) v = rFinSum R (fun t => matPair R Λ (f t) v) := by
  simp only [matPair, vecFinSum]
  have hinner : ∀ i j, R.mul (Λ i j) (R.mul (rFinSum R (fun t => f t i)) (v j)) =
      rFinSum R (fun t => R.mul (Λ i j) (R.mul (f t i) (v j))) := by
    intro i j
    rw [rFinSum_mul_right, rFinSum_mul_left]
  rw [rFinSum_congr R (fun i => by
    rw [rFinSum_congr R (fun j => hinner i j), rFinSum_swap])]
  exact rFinSum_swap R _

private lemma matPair_vecFinSum_right (R : CommRingData) {d m : Nat}
    (Λ : Fin d → Fin d → R.Carrier) (u : Fin d → R.Carrier) (f : Fin m → Fin d → R.Carrier) :
    matPair R Λ u (vecFinSum R f) = rFinSum R (fun t => matPair R Λ u (f t)) := by
  simp only [matPair, vecFinSum]
  have hinner : ∀ i j, R.mul (Λ i j) (R.mul (u i) (rFinSum R (fun t => f t j))) =
      rFinSum R (fun t => R.mul (Λ i j) (R.mul (u i) (f t j))) := by
    intro i j
    rw [rFinSum_mul_left, rFinSum_mul_left]
  rw [rFinSum_congr R (fun i => by
    rw [rFinSum_congr R (fun j => hinner i j), rFinSum_swap])]
  exact rFinSum_swap R _

private lemma matPair_smul_left (R : CommRingData) {d : Nat}
    (Λ : Fin d → Fin d → R.Carrier) (r : R.Carrier) (u v : Fin d → R.Carrier) :
    matPair R Λ (vecSmul R r u) v = R.mul r (matPair R Λ u v) := by
  simp only [matPair, vecSmul, rFinSum_mul_left]
  apply rFinSum_congr; intro i
  apply rFinSum_congr; intro j
  rw [← R.mul_assoc, ← R.mul_assoc, R.mul_comm (Λ i j) r, R.mul_assoc, R.mul_assoc]

private lemma matPair_smul_right (R : CommRingData) {d : Nat}
    (Λ : Fin d → Fin d → R.Carrier) (r : R.Carrier) (u v : Fin d → R.Carrier) :
    matPair R Λ u (vecSmul R r v) = R.mul r (matPair R Λ u v) := by
  simp only [matPair, vecSmul, rFinSum_mul_left]
  apply rFinSum_congr; intro i
  apply rFinSum_congr; intro j
  rw [← R.mul_assoc (u i) r (v j), R.mul_comm (u i) r, R.mul_assoc r (u i) (v j), ← R.mul_assoc (Λ i j) r _, R.mul_comm (Λ i j) r, R.mul_assoc]

private lemma matPair_stdBasis (R : CommRingData) {d : Nat}
    (Λ : Fin d → Fin d → R.Carrier) (p q : Fin d) :
    matPair R Λ (stdBasis R d p) (stdBasis R d q) = Λ p q := by
  simp only [matPair, stdBasis]
  rw [rFinSum_congr R (g := fun i => if p = i then Λ i q else R.zero) (fun i => by
    by_cases hp : p = i
    · rw [if_pos hp, if_pos hp]
      rw [rFinSum_congr R (g := fun j => if q = j then Λ i j else R.zero) (fun j => by
        by_cases hq : q = j
        · simp [hq, R.one_mul, r_mul_one]
        · simp [hq, r_mul_zero])]
      exact rFinSum_ite_eq' R q (fun j => Λ i j)
    · rw [if_neg hp, if_neg hp]
      rw [rFinSum_congr R (g := fun _ => R.zero) (fun j => by simp [r_zero_mul, r_mul_zero])]
      exact rFinSum_zero R)]
  exact rFinSum_ite_eq' R p (fun i => Λ i q)

private lemma matPair_outerProd (R : CommRingData) {d : Nat}
    (φ ψ u v : Fin d → R.Carrier) :
    matPair R (outerProd R φ ψ) u v = R.mul (vecPair R φ u) (vecPair R ψ v) := by
  simp only [matPair, outerProd, vecPair, rFinSum_mul_right]
  apply rFinSum_congr; intro i
  rw [rFinSum_mul_left]
  apply rFinSum_congr; intro j
  rw [R.mul_assoc, R.mul_assoc]
  congr 1
  rw [← R.mul_assoc, R.mul_comm (ψ j) (u i), R.mul_assoc]

private lemma daeLeftAct_outerProd {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (a b φ ψ : Fin d → R.Carrier) :
    daeLeftAct A a b (outerProd R φ ψ) = outerProd R (daLeftAct A a φ) (daRightAct A ψ b) := by
  funext i j
  simp only [daeLeftAct, outerProd, daLeftAct, daRightAct, matPair_outerProd]

private lemma daeRightAct_outerProd {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (φ ψ a b : Fin d → R.Carrier) :
    daeRightAct A (outerProd R φ ψ) a b = outerProd R (daRightAct A φ a) (daLeftAct A b ψ) := by
  funext i j
  simp only [daeRightAct, outerProd, daRightAct, daLeftAct, matPair_outerProd]

private lemma matPair_daeLeftAct {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (a b : Fin d → R.Carrier) (Λ : Fin d → Fin d → R.Carrier) (u v : Fin d → R.Carrier) :
    matPair R (daeLeftAct A a b Λ) u v = matPair R Λ (A.mul u a) (A.mul b v) := by
  have hrhs1 : matPair R Λ (A.mul u a) (A.mul b v) =
      rFinSum R (fun i => matPair R Λ (A.mul (vecSmul R (u i) (stdBasis R d i)) a) (A.mul b v)) := by
    calc
      matPair R Λ (A.mul u a) (A.mul b v) =
          matPair R Λ (A.mul (vecFinSum R (fun i => vecSmul R (u i) (stdBasis R d i))) a) (A.mul b v) := by
            rw [← vec_eq_sum_stdBasis R u]
      _ = matPair R Λ (vecFinSum R (fun i => A.mul (vecSmul R (u i) (stdBasis R d i)) a)) (A.mul b v) := by
            rw [alg_mul_vecFinSum_left]
      _ = _ := matPair_vecFinSum_left R Λ _ _
  rw [hrhs1]
  change rFinSum R (fun i => rFinSum R (fun j => R.mul (matPair R Λ (A.mul (stdBasis R d i) a) (A.mul b (stdBasis R d j))) (R.mul (u i) (v j)))) = _
  apply rFinSum_congr; intro i
  rw [A.smul_mul, matPair_smul_left]
  have hrhs2 : R.mul (u i) (matPair R Λ (A.mul (stdBasis R d i) a) (A.mul b v)) =
      rFinSum R (fun j => R.mul (u i) (matPair R Λ (A.mul (stdBasis R d i) a)
        (A.mul b (vecSmul R (v j) (stdBasis R d j))))) := by
    calc
      R.mul (u i) (matPair R Λ (A.mul (stdBasis R d i) a) (A.mul b v)) =
          R.mul (u i) (matPair R Λ (A.mul (stdBasis R d i) a)
            (A.mul b (vecFinSum R (fun j => vecSmul R (v j) (stdBasis R d j))))) := by
              rw [← vec_eq_sum_stdBasis R v]
      _ = R.mul (u i) (matPair R Λ (A.mul (stdBasis R d i) a)
            (vecFinSum R (fun j => A.mul b (vecSmul R (v j) (stdBasis R d j))))) := by
              rw [alg_mul_vecFinSum_right]
      _ = R.mul (u i) (rFinSum R (fun j => matPair R Λ (A.mul (stdBasis R d i) a)
            (A.mul b (vecSmul R (v j) (stdBasis R d j))))) := by
              rw [matPair_vecFinSum_right]
      _ = _ := rFinSum_mul_left R _ _
  rw [hrhs2]
  apply rFinSum_congr; intro j
  rw [A.mul_smul, matPair_smul_right, ← R.mul_assoc, R.mul_comm _ (u i), R.mul_assoc, R.mul_comm _ (v j)]

private lemma matPair_daeRightAct {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (Λ : Fin d → Fin d → R.Carrier) (a b u v : Fin d → R.Carrier) :
    matPair R (daeRightAct A Λ a b) u v = matPair R Λ (A.mul a u) (A.mul v b) := by
  have hrhs1 : matPair R Λ (A.mul a u) (A.mul v b) =
      rFinSum R (fun i => matPair R Λ (A.mul a (vecSmul R (u i) (stdBasis R d i))) (A.mul v b)) := by
    calc
      matPair R Λ (A.mul a u) (A.mul v b) =
          matPair R Λ (A.mul a (vecFinSum R (fun i => vecSmul R (u i) (stdBasis R d i)))) (A.mul v b) := by
            rw [← vec_eq_sum_stdBasis R u]
      _ = matPair R Λ (vecFinSum R (fun i => A.mul a (vecSmul R (u i) (stdBasis R d i)))) (A.mul v b) := by
            rw [alg_mul_vecFinSum_right]
      _ = _ := matPair_vecFinSum_left R Λ _ _
  rw [hrhs1]
  change rFinSum R (fun i => rFinSum R (fun j => R.mul (matPair R Λ (A.mul a (stdBasis R d i)) (A.mul (stdBasis R d j) b)) (R.mul (u i) (v j)))) = _
  apply rFinSum_congr; intro i
  rw [A.mul_smul, matPair_smul_left]
  have hrhs2 : R.mul (u i) (matPair R Λ (A.mul a (stdBasis R d i)) (A.mul v b)) =
      rFinSum R (fun j => R.mul (u i) (matPair R Λ (A.mul a (stdBasis R d i))
        (A.mul (vecSmul R (v j) (stdBasis R d j)) b))) := by
    calc
      R.mul (u i) (matPair R Λ (A.mul a (stdBasis R d i)) (A.mul v b)) =
          R.mul (u i) (matPair R Λ (A.mul a (stdBasis R d i))
            (A.mul (vecFinSum R (fun j => vecSmul R (v j) (stdBasis R d j))) b)) := by
              rw [← vec_eq_sum_stdBasis R v]
      _ = R.mul (u i) (matPair R Λ (A.mul a (stdBasis R d i))
            (vecFinSum R (fun j => A.mul (vecSmul R (v j) (stdBasis R d j)) b))) := by
              rw [alg_mul_vecFinSum_left]
      _ = R.mul (u i) (rFinSum R (fun j => matPair R Λ (A.mul a (stdBasis R d i))
            (A.mul (vecSmul R (v j) (stdBasis R d j)) b))) := by
              rw [matPair_vecFinSum_right]
      _ = _ := rFinSum_mul_left R _ _
  rw [hrhs2]
  apply rFinSum_congr; intro j
  rw [A.smul_mul, matPair_smul_right, ← R.mul_assoc, R.mul_comm _ (u i), R.mul_assoc, R.mul_comm _ (v j)]

private lemma daeLeftAct_daeRightAct {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (a₁ b₁ a₂ b₂ : Fin d → R.Carrier) (Λ : Fin d → Fin d → R.Carrier) :
    daeLeftAct A a₁ b₁ (daeRightAct A Λ a₂ b₂) =
      daeRightAct A (daeLeftAct A a₁ b₁ Λ) a₂ b₂ := by
  funext i j
  simp only [daeLeftAct, daeRightAct]
  rw [matPair_daeRightAct, matPair_daeLeftAct, A.mul_assoc, A.mul_assoc]

private lemma daeLeftAct_comp {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (a₁ b₁ a₂ b₂ : Fin d → R.Carrier) (Λ : Fin d → Fin d → R.Carrier) :
    daeLeftAct A a₁ b₁ (daeLeftAct A a₂ b₂ Λ) =
      daeLeftAct A (A.mul a₁ a₂) (A.mul b₂ b₁) Λ := by
  funext i j
  simp only [daeLeftAct]
  rw [matPair_daeLeftAct, A.mul_assoc, A.mul_assoc]

private lemma daeLeftAct_one_one {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (Λ : Fin d → Fin d → R.Carrier) : daeLeftAct A A.one A.one Λ = Λ := by
  funext i j
  simp only [daeLeftAct, A.mul_one, A.one_mul, matPair_stdBasis]

private lemma daeLeftAct_add_mat {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (a b : Fin d → R.Carrier) (Λ₁ Λ₂ : Fin d → Fin d → R.Carrier) :
    daeLeftAct A a b (fun i j => R.add (Λ₁ i j) (Λ₂ i j)) =
      fun i j => R.add (daeLeftAct A a b Λ₁ i j) (daeLeftAct A a b Λ₂ i j) := by
  funext i j
  simp only [daeLeftAct, matPair]
  rw [← rFinSum_add]
  apply rFinSum_congr; intro p
  rw [← rFinSum_add]
  apply rFinSum_congr; intro q
  exact r_add_mul R (Λ₁ p q) (Λ₂ p q) _

private lemma daeLeftAct_zero_mat {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (a b : Fin d → R.Carrier) :
    daeLeftAct A a b (fun _ _ => R.zero) = fun _ _ => R.zero := by
  funext i j
  simp only [daeLeftAct, matPair]
  rw [rFinSum_congr R (fun p => by
    rw [rFinSum_congr R (fun q => r_zero_mul R _), rFinSum_zero]), rFinSum_zero]

private lemma daeLeftAct_add_left {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (a₁ a₂ b : Fin d → R.Carrier) (Λ : Fin d → Fin d → R.Carrier) :
    daeLeftAct A (vecAdd R a₁ a₂) b Λ =
      fun i j => R.add (daeLeftAct A a₁ b Λ i j) (daeLeftAct A a₂ b Λ i j) := by
  funext i j
  simp only [daeLeftAct, matPair, A.mul_add, vecAdd]
  rw [← rFinSum_add]
  apply rFinSum_congr; intro p
  rw [← rFinSum_add]
  apply rFinSum_congr; intro q
  rw [r_add_mul, R.mul_add]

private lemma daeLeftAct_add_right {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (a b₁ b₂ : Fin d → R.Carrier) (Λ : Fin d → Fin d → R.Carrier) :
    daeLeftAct A a (vecAdd R b₁ b₂) Λ =
      fun i j => R.add (daeLeftAct A a b₁ Λ i j) (daeLeftAct A a b₂ Λ i j) := by
  funext i j
  simp only [daeLeftAct, matPair, A.add_mul, vecAdd]
  rw [← rFinSum_add]
  apply rFinSum_congr; intro p
  rw [← rFinSum_add]
  apply rFinSum_congr; intro q
  rw [R.mul_add, R.mul_add]

private lemma daeLeftAct_zero_left {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (b : Fin d → R.Carrier) (Λ : Fin d → Fin d → R.Carrier) :
    daeLeftAct A (fun _ => R.zero) b Λ = fun _ _ => R.zero := by
  funext i j
  simp only [daeLeftAct, alg_mul_zero, matPair]
  rw [rFinSum_congr R (fun p => by
    rw [rFinSum_congr R (fun q => by rw [r_zero_mul, r_mul_zero]), rFinSum_zero]), rFinSum_zero]

private lemma daeLeftAct_zero_right {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (a : Fin d → R.Carrier) (Λ : Fin d → Fin d → R.Carrier) :
    daeLeftAct A a (fun _ => R.zero) Λ = fun _ _ => R.zero := by
  funext i j
  simp only [daeLeftAct, alg_zero_mul, matPair]
  rw [rFinSum_congr R (fun p => by
    rw [rFinSum_congr R (fun q => by rw [r_mul_zero, r_mul_zero]), rFinSum_zero]), rFinSum_zero]

private lemma daeLeftAct_one_right_eval {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (b : Fin d → R.Carrier) (Λ : Fin d → Fin d → R.Carrier) (i j : Fin d) :
    daeLeftAct A A.one b Λ i j =
      rFinSum R (fun q => R.mul (Λ i q) (A.mul b (stdBasis R d j) q)) := by
  simp only [daeLeftAct, A.mul_one, matPair, stdBasis]
  rw [rFinSum_congr R (g := fun p => if i = p then
        rFinSum R (fun q => R.mul (Λ p q) (A.mul b (stdBasis R d j) q)) else R.zero) (fun p => by
    by_cases hp : i = p
    · rw [if_pos hp, if_pos hp]
      apply rFinSum_congr; intro q
      rw [R.one_mul]
    · rw [if_neg hp, if_neg hp]
      rw [rFinSum_congr R (fun q => by rw [r_zero_mul, r_mul_zero]), rFinSum_zero])]
  exact rFinSum_ite_eq' R i (fun p => rFinSum R (fun q => R.mul (Λ p q) (A.mul b (stdBasis R d j) q)))

/-! ### Section 4: Generic tensor product `TensA` and `NuAe` builders -/

private structure AddCommMon (Z : Type) where
  zero : Z
  add : Z → Z → Z
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x

private lemma acm_four {Z : Type} (M : AddCommMon Z) (a b c d : Z) :
    M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) := by
  rw [M.add_assoc, M.add_assoc]; congr 1
  rw [← M.add_assoc, M.add_comm b c, M.add_assoc]

private def acmListSum {Z : Type} (M : AddCommMon Z) : List Z → Z
  | [] => M.zero
  | x :: xs => M.add x (acmListSum M xs)

private lemma acmListSum_append {Z : Type} (M : AddCommMon Z) (l₁ l₂ : List Z) :
    acmListSum M (l₁ ++ l₂) = M.add (acmListSum M l₁) (acmListSum M l₂) := by
  induction l₁ with
  | nil => simp [acmListSum, M.zero_add]
  | cons x xs ih => simp [acmListSum, ih, M.add_assoc]

private def acmFinSum {Z : Type} (M : AddCommMon Z) : ∀ {m : Nat}, (Fin m → Z) → Z
  | 0, _ => M.zero
  | m + 1, f => M.add (f ⟨0, Nat.zero_lt_succ m⟩) (acmFinSum M (fun i => f i.succ))

private lemma acmFinSum_congr {Z : Type} (M : AddCommMon Z) {m : Nat} {f g : Fin m → Z}
    (h : ∀ i, f i = g i) : acmFinSum M f = acmFinSum M g := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [acmFinSum, h ⟨0, Nat.zero_lt_succ m⟩, ih (fun i => h i.succ)]

private lemma acmFinSum_zero {Z : Type} (M : AddCommMon Z) {m : Nat} :
    acmFinSum M (fun _ : Fin m => M.zero) = M.zero := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [acmFinSum, M.zero_add, ih]

private lemma acmFinSum_add {Z : Type} (M : AddCommMon Z) {m : Nat} (f g : Fin m → Z) :
    acmFinSum M (fun i => M.add (f i) (g i)) = M.add (acmFinSum M f) (acmFinSum M g) := by
  induction m with
  | zero => simp only [acmFinSum, M.zero_add]
  | succ m ih =>
    simp only [acmFinSum]
    rw [ih (fun i => f i.succ) (fun i => g i.succ), M.add_assoc, M.add_assoc]
    congr 1
    rw [← M.add_assoc, M.add_comm (g ⟨0, Nat.zero_lt_succ m⟩), M.add_assoc]

private lemma acmFinSum_swap {Z : Type} (M : AddCommMon Z) {m n : Nat} (f : Fin m → Fin n → Z) :
    acmFinSum M (fun i => acmFinSum M (fun j => f i j)) =
      acmFinSum M (fun j => acmFinSum M (fun i => f i j)) := by
  induction m with
  | zero => exact (acmFinSum_zero M).symm
  | succ m ih =>
    simp only [acmFinSum]
    rw [ih (fun i j => f i.succ j), ← acmFinSum_add]

private lemma acm_map_finSum {Z W : Type} (MZ : AddCommMon Z) (MW : AddCommMon W)
    (h : Z → W) (h0 : h MZ.zero = MW.zero) (hadd : ∀ x y, h (MZ.add x y) = MW.add (h x) (h y))
    {m : Nat} (f : Fin m → Z) :
    h (acmFinSum MZ f) = acmFinSum MW (fun i => h (f i)) := by
  induction m with
  | zero => exact h0
  | succ m ih => simp only [acmFinSum, hadd, ih]

private def tensAAdd {R : CommRingData} {d : Nat} {α β : Type}
    {N : RightAct R d α} {M : LeftAct R d β} : TensA N M → TensA N M → TensA N M :=
  Quot.lift
    (fun l₁ => Quot.lift (fun l₂ => Quot.mk (TensARel N M) (l₁ ++ l₂))
      (fun _ _ h => Quot.sound (TensARel.append_cong (TensARel.refl l₁) h)))
    (fun _ _ h => by
      funext y
      induction y using Quot.ind with
      | _ l₂ => exact Quot.sound (TensARel.append_cong h (TensARel.refl l₂)))

private def tensAAcm {R : CommRingData} {d : Nat} {α β : Type}
    (N : RightAct R d α) (M : LeftAct R d β) : AddCommMon (TensA N M) where
  zero := Quot.mk (TensARel N M) []
  add := tensAAdd
  add_assoc := fun x y z => by
    induction x using Quot.ind with
    | _ l₁ =>
      induction y using Quot.ind with
      | _ l₂ =>
        induction z using Quot.ind with
        | _ l₃ =>
          change Quot.mk _ ((l₁ ++ l₂) ++ l₃) = Quot.mk _ (l₁ ++ (l₂ ++ l₃))
          rw [List.append_assoc]
  zero_add := fun x => by
    induction x using Quot.ind with
    | _ l => rfl
  add_comm := fun x y => by
    induction x using Quot.ind with
    | _ l₁ =>
      induction y using Quot.ind with
      | _ l₂ => exact Quot.sound (TensARel.append_comm l₁ l₂)

private lemma tensAPure_add_left {R : CommRingData} {d : Nat} {α β : Type}
    {N : RightAct R d α} {M : LeftAct R d β} (n₁ n₂ : α) (m : β) :
    tensAPure (N := N) (M := M) (N.add n₁ n₂) m = tensAAdd (tensAPure n₁ m) (tensAPure n₂ m) :=
  Quot.sound (TensARel.add_left n₁ n₂ m)

private lemma tensAPure_add_right {R : CommRingData} {d : Nat} {α β : Type}
    {N : RightAct R d α} {M : LeftAct R d β} (n : α) (m₁ m₂ : β) :
    tensAPure (N := N) (M := M) n (M.add m₁ m₂) = tensAAdd (tensAPure n m₁) (tensAPure n m₂) :=
  Quot.sound (TensARel.add_right n m₁ m₂)

private def tensALift {R : CommRingData} {d : Nat} {α β Z : Type}
    {N : RightAct R d α} {M : LeftAct R d β} (MZ : AddCommMon Z)
    (f : α → β → Z)
    (haddL : ∀ n₁ n₂ m, f (N.add n₁ n₂) m = MZ.add (f n₁ m) (f n₂ m))
    (haddR : ∀ n m₁ m₂, f n (M.add m₁ m₂) = MZ.add (f n m₁) (f n m₂))
    (hzeroL : ∀ m, f N.zero m = MZ.zero)
    (hzeroR : ∀ n, f n M.zero = MZ.zero)
    (hbal : ∀ n a m, f (N.rsmul n a) m = f n (M.lsmul a m)) :
    TensA N M → Z :=
  Quot.lift (fun l => acmListSum MZ (l.map (fun p => f p.1 p.2))) (by
    intro l₁ l₂ hrel
    induction hrel with
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | append_cong _ _ ih1 ih2 =>
      simp only [List.map_append, acmListSum_append, ih1, ih2]
    | append_comm l₁ l₂ =>
      simp only [List.map_append, acmListSum_append, MZ.add_comm]
    | add_left n₁ n₂ m =>
      simp only [List.map, acmListSum, haddL, MZ.add_comm _ MZ.zero, MZ.zero_add]
    | add_right n m₁ m₂ =>
      simp only [List.map, acmListSum, haddR, MZ.add_comm _ MZ.zero, MZ.zero_add]
    | zero_left m =>
      simp only [List.map, acmListSum, hzeroL, MZ.zero_add]
    | zero_right n =>
      simp only [List.map, acmListSum, hzeroR, MZ.zero_add]
    | act_bal n a m =>
      simp only [List.map, acmListSum, hbal])

private lemma tensALift_pure {R : CommRingData} {d : Nat} {α β Z : Type}
    {N : RightAct R d α} {M : LeftAct R d β} (MZ : AddCommMon Z)
    (f : α → β → Z) (haddL haddR hzeroL hzeroR hbal) (n : α) (m : β) :
    tensALift (N := N) (M := M) MZ f haddL haddR hzeroL hzeroR hbal (tensAPure n m) = f n m := by
  change MZ.add (f n m) MZ.zero = f n m
  rw [MZ.add_comm, MZ.zero_add]

private lemma tensALift_add {R : CommRingData} {d : Nat} {α β Z : Type}
    {N : RightAct R d α} {M : LeftAct R d β} (MZ : AddCommMon Z)
    (f : α → β → Z) (haddL haddR hzeroL hzeroR hbal) (x y : TensA N M) :
    tensALift MZ f haddL haddR hzeroL hzeroR hbal (tensAAdd x y) =
      MZ.add (tensALift MZ f haddL haddR hzeroL hzeroR hbal x)
        (tensALift MZ f haddL haddR hzeroL hzeroR hbal y) := by
  induction x using Quot.ind with
  | _ l₁ =>
    induction y using Quot.ind with
    | _ l₂ =>
      change acmListSum MZ ((l₁ ++ l₂).map _) =
        MZ.add (acmListSum MZ (l₁.map _)) (acmListSum MZ (l₂.map _))
      rw [List.map_append, acmListSum_append]

private lemma tensA_hom_ext {R : CommRingData} {d : Nat} {α β Z : Type}
    {N : RightAct R d α} {M : LeftAct R d β} (MZ : AddCommMon Z)
    (g₁ g₂ : TensA N M → Z)
    (h0₁ : g₁ (tensAAcm N M).zero = MZ.zero) (h0₂ : g₂ (tensAAcm N M).zero = MZ.zero)
    (ha₁ : ∀ x y, g₁ (tensAAdd x y) = MZ.add (g₁ x) (g₁ y))
    (ha₂ : ∀ x y, g₂ (tensAAdd x y) = MZ.add (g₂ x) (g₂ y))
    (hp : ∀ n m, g₁ (tensAPure n m) = g₂ (tensAPure n m)) :
    ∀ x, g₁ x = g₂ x := by
  intro x
  induction x using Quot.ind with
  | _ l =>
    induction l with
  | nil => exact h0₁.trans h0₂.symm
  | cons p ps ih =>
    let rest : TensA N M := Quot.mk (TensARel N M) ps
    have hsplit : (Quot.mk (TensARel N M) (p :: ps) : TensA N M) =
        tensAAdd (tensAPure p.1 p.2) rest := rfl
    change g₁ (Quot.mk (TensARel N M) (p :: ps)) = g₂ (Quot.mk (TensARel N M) (p :: ps))
    rw [hsplit, ha₁, ha₂, hp, ih]

private def nuAeAdd {R : CommRingData} {d : Nat} {A : FinFreeAlg R d} {X : Bimod A} :
    NuAe A X → NuAe A X → NuAe A X :=
  Quot.lift
    (fun l₁ => Quot.lift (fun l₂ => Quot.mk (NuAeRel A X) (l₁ ++ l₂))
      (fun _ _ h => Quot.sound (NuAeRel.append_cong (NuAeRel.refl l₁) h)))
    (fun _ _ h => by
      funext y
      induction y using Quot.ind with
      | _ l₂ => exact Quot.sound (NuAeRel.append_cong h (NuAeRel.refl l₂)))

private def nuAeAcm {R : CommRingData} {d : Nat} (A : FinFreeAlg R d) (X : Bimod A) :
    AddCommMon (NuAe A X) where
  zero := Quot.mk (NuAeRel A X) []
  add := nuAeAdd
  add_assoc := fun x y z => by
    induction x using Quot.ind with
    | _ l₁ =>
      induction y using Quot.ind with
      | _ l₂ =>
        induction z using Quot.ind with
        | _ l₃ =>
          change Quot.mk _ ((l₁ ++ l₂) ++ l₃) = Quot.mk _ (l₁ ++ (l₂ ++ l₃))
          rw [List.append_assoc]
  zero_add := fun x => by
    induction x using Quot.ind with
    | _ l => rfl
  add_comm := fun x y => by
    induction x using Quot.ind with
    | _ l₁ =>
      induction y using Quot.ind with
      | _ l₂ => exact Quot.sound (NuAeRel.append_comm l₁ l₂)

private def nuAeLift {R : CommRingData} {d : Nat} {A : FinFreeAlg R d} {X : Bimod A} {Z : Type}
    (MZ : AddCommMon Z)
    (f : (Fin d → Fin d → R.Carrier) → X.Carrier → Z)
    (haddL : ∀ Λ₁ Λ₂ x, f (fun i j => R.add (Λ₁ i j) (Λ₂ i j)) x = MZ.add (f Λ₁ x) (f Λ₂ x))
    (haddR : ∀ Λ x₁ x₂, f Λ (X.add x₁ x₂) = MZ.add (f Λ x₁) (f Λ x₂))
    (hzeroL : ∀ x, f (fun _ _ => R.zero) x = MZ.zero)
    (hzeroR : ∀ Λ, f Λ X.zero = MZ.zero)
    (hbal : ∀ Λ a b x, f (daeRightAct A Λ a b) x = f Λ (X.lsmul a (X.rsmul x b))) :
    NuAe A X → Z :=
  Quot.lift (fun l => acmListSum MZ (l.map (fun p => f p.1 p.2))) (by
    intro l₁ l₂ hrel
    induction hrel with
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | append_cong _ _ ih1 ih2 =>
      simp only [List.map_append, acmListSum_append, ih1, ih2]
    | append_comm l₁ l₂ =>
      simp only [List.map_append, acmListSum_append, MZ.add_comm]
    | add_left Λ₁ Λ₂ x =>
      simp only [List.map, acmListSum, haddL, MZ.add_comm _ MZ.zero, MZ.zero_add]
    | add_right Λ x₁ x₂ =>
      simp only [List.map, acmListSum, haddR, MZ.add_comm _ MZ.zero, MZ.zero_add]
    | zero_left x =>
      simp only [List.map, acmListSum, hzeroL, MZ.zero_add]
    | zero_right Λ =>
      simp only [List.map, acmListSum, hzeroR, MZ.zero_add]
    | act_bal Λ a b x =>
      simp only [List.map, acmListSum, hbal])

private lemma nuAeLift_pure {R : CommRingData} {d : Nat} {A : FinFreeAlg R d} {X : Bimod A}
    {Z : Type} (MZ : AddCommMon Z) (f) (haddL haddR hzeroL hzeroR hbal) (Λ) (x) :
    nuAeLift (A := A) (X := X) MZ f haddL haddR hzeroL hzeroR hbal (nuAePure Λ x) = f Λ x := by
  change MZ.add (f Λ x) MZ.zero = f Λ x
  rw [MZ.add_comm, MZ.zero_add]

private lemma nuAeLift_add {R : CommRingData} {d : Nat} {A : FinFreeAlg R d} {X : Bimod A}
    {Z : Type} (MZ : AddCommMon Z) (f) (haddL haddR hzeroL hzeroR hbal) (x y : NuAe A X) :
    nuAeLift (A := A) (X := X) MZ f haddL haddR hzeroL hzeroR hbal (nuAeAdd x y) =
      MZ.add (nuAeLift (A := A) (X := X) MZ f haddL haddR hzeroL hzeroR hbal x)
        (nuAeLift (A := A) (X := X) MZ f haddL haddR hzeroL hzeroR hbal y) := by
  induction x using Quot.ind with
  | _ l₁ =>
    induction y using Quot.ind with
    | _ l₂ =>
      change acmListSum MZ ((l₁ ++ l₂).map _) =
        MZ.add (acmListSum MZ (l₁.map _)) (acmListSum MZ (l₂.map _))
      rw [List.map_append, acmListSum_append]

private lemma nuAe_hom_ext {R : CommRingData} {d : Nat} {A : FinFreeAlg R d} {X : Bimod A}
    {Z : Type} (MZ : AddCommMon Z) (g₁ g₂ : NuAe A X → Z)
    (h0₁ : g₁ (nuAeAcm A X).zero = MZ.zero) (h0₂ : g₂ (nuAeAcm A X).zero = MZ.zero)
    (ha₁ : ∀ x y, g₁ (nuAeAdd x y) = MZ.add (g₁ x) (g₁ y))
    (ha₂ : ∀ x y, g₂ (nuAeAdd x y) = MZ.add (g₂ x) (g₂ y))
    (hp : ∀ Λ x, g₁ (nuAePure Λ x) = g₂ (nuAePure Λ x)) :
    ∀ x, g₁ x = g₂ x := by
  intro x
  induction x using Quot.ind with
  | _ l =>
    induction l with
  | nil => exact h0₁.trans h0₂.symm
  | cons p ps ih =>
    let rest : NuAe A X := Quot.mk (NuAeRel A X) ps
    have hsplit : (Quot.mk (NuAeRel A X) (p :: ps) : NuAe A X) =
        nuAeAdd (nuAePure p.1 p.2) rest := rfl
    change g₁ (Quot.mk (NuAeRel A X) (p :: ps)) = g₂ (Quot.mk (NuAeRel A X) (p :: ps))
    rw [hsplit, ha₁, ha₂, hp, ih]

/-! ### Section 5: Module structures on `ν_A(M)`, `X ⊗_A M`, `ν_{A^e}(X)`, `ν_{A^e}(X) ⊗_A M` -/

private def nuALsmul {R : CommRingData} {d : Nat} (A : FinFreeAlg R d) (M : LeftMod A)
    (a : Fin d → R.Carrier) :
    TensA (daRightActData A) M.inst.toLeftAct → TensA (daRightActData A) M.inst.toLeftAct :=
  tensALift (tensAAcm (daRightActData A) M.inst.toLeftAct)
    (fun φ m => tensAPure (daLeftAct A a φ) m)
    (fun φ₁ φ₂ m => by
      change tensAPure (daLeftAct A a (vecAdd R φ₁ φ₂)) m = _
      rw [daLeftAct_add_right]; exact Quot.sound (TensARel.add_left _ _ _))
    (fun φ m₁ m₂ => Quot.sound (TensARel.add_right _ _ _))
    (fun m => by
      change tensAPure (daLeftAct A a (fun _ => R.zero)) m = _
      rw [daLeftAct_zero_right]; exact Quot.sound (TensARel.zero_left _))
    (fun φ => Quot.sound (TensARel.zero_right _))
    (fun φ b m => by
      change tensAPure (daLeftAct A a (daRightAct A φ b)) m =
        tensAPure (daLeftAct A a φ) (M.inst.lsmul b m)
      rw [daLeftAct_daRightAct]
      exact Quot.sound (TensARel.act_bal _ _ _))

private lemma nuALsmul_add {R : CommRingData} {d : Nat} (A : FinFreeAlg R d) (M : LeftMod A)
    (a : Fin d → R.Carrier) (x y : TensA (daRightActData A) M.inst.toLeftAct) :
    nuALsmul A M a (tensAAdd x y) = tensAAdd (nuALsmul A M a x) (nuALsmul A M a y) :=
  tensALift_add _ _ _ _ _ _ _ x y

private lemma nuALsmul_pure {R : CommRingData} {d : Nat} (A : FinFreeAlg R d) (M : LeftMod A)
    (a φ : Fin d → R.Carrier) (m : M.Carrier) :
    nuALsmul A M a (tensAPure φ m) = tensAPure (daLeftAct A a φ) m :=
  tensALift_pure _ _ _ _ _ _ _ φ m

private def nuAMod {R : CommRingData} {d : Nat} (A : FinFreeAlg R d) (M : LeftMod A) :
    LeftModOn A (TensA (daRightActData A) M.inst.toLeftAct) where
  zero := (tensAAcm _ _).zero
  add := tensAAdd
  lsmul := nuALsmul A M
  add_assoc := (tensAAcm _ _).add_assoc
  zero_add := (tensAAcm _ _).zero_add
  add_comm := (tensAAcm _ _).add_comm
  lsmul_add := fun a x y => nuALsmul_add A M a x y
  add_lsmul := fun a b => tensA_hom_ext (tensAAcm _ _)
    (nuALsmul A M (vecAdd R a b))
    (fun x => tensAAdd (nuALsmul A M a x) (nuALsmul A M b x))
    rfl rfl
    (fun x y => nuALsmul_add A M _ x y)
    (fun x y => by
      rw [nuALsmul_add, nuALsmul_add]
      exact acm_four (tensAAcm _ _) _ _ _ _)
    (fun φ m => by
      rw [nuALsmul_pure, nuALsmul_pure, nuALsmul_pure, daLeftAct_add_left]
      exact Quot.sound (TensARel.add_left _ _ _))
  lsmul_zero := fun _ => rfl
  zero_lsmul := tensA_hom_ext (tensAAcm _ _)
    (nuALsmul A M (fun _ => R.zero)) (fun _ => (tensAAcm _ _).zero)
    rfl rfl (fun x y => nuALsmul_add A M _ x y)
    (fun _ _ => ((tensAAcm _ _).zero_add _).symm)
    (fun φ m => by
      rw [nuALsmul_pure, daLeftAct_zero_left]
      exact Quot.sound (TensARel.zero_left _))
  lsmul_mul := fun a b => tensA_hom_ext (tensAAcm _ _)
    (nuALsmul A M (A.mul a b)) (fun x => nuALsmul A M a (nuALsmul A M b x))
    rfl rfl (fun x y => nuALsmul_add A M _ x y)
    (fun x y => by rw [nuALsmul_add, nuALsmul_add]; rfl)
    (fun φ m => by rw [nuALsmul_pure, nuALsmul_pure, nuALsmul_pure, daLeftAct_mul])
  one_lsmul := tensA_hom_ext (tensAAcm _ _)
    (nuALsmul A M A.one) id rfl rfl
    (fun x y => nuALsmul_add A M _ x y) (fun _ _ => rfl)
    (fun φ m => by rw [nuALsmul_pure, daLeftAct_one]; rfl)

private def bimodTensLsmul {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (X : Bimod A) (M : LeftMod A) (a : Fin d → R.Carrier) :
    TensA X.toRightAct M.inst.toLeftAct → TensA X.toRightAct M.inst.toLeftAct :=
  tensALift (tensAAcm X.toRightAct M.inst.toLeftAct)
    (fun x m => tensAPure (X.lsmul a x) m)
    (fun x₁ x₂ m => by
      change tensAPure (X.lsmul a (X.add x₁ x₂)) m = _
      rw [X.lsmul_add]; exact Quot.sound (TensARel.add_left _ _ _))
    (fun x m₁ m₂ => Quot.sound (TensARel.add_right _ _ _))
    (fun m => by
      change tensAPure (X.lsmul a X.zero) m = _
      rw [X.lsmul_zero]
      exact Quot.sound (TensARel.zero_left _))
    (fun x => Quot.sound (TensARel.zero_right _))
    (fun x b m => by
      change tensAPure (X.lsmul a (X.rsmul x b)) m = tensAPure (X.lsmul a x) (M.inst.lsmul b m)
      rw [X.lr_assoc]
      exact Quot.sound (TensARel.act_bal _ _ _))

private lemma bimodTensLsmul_add {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (X : Bimod A) (M : LeftMod A) (a : Fin d → R.Carrier)
    (x y : TensA X.toRightAct M.inst.toLeftAct) :
    bimodTensLsmul A X M a (tensAAdd x y) = tensAAdd (bimodTensLsmul A X M a x) (bimodTensLsmul A X M a y) :=
  tensALift_add _ _ _ _ _ _ _ x y

private lemma bimodTensLsmul_pure {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (X : Bimod A) (M : LeftMod A) (a : Fin d → R.Carrier) (x : X.Carrier) (m : M.Carrier) :
    bimodTensLsmul A X M a (tensAPure x m) = tensAPure (X.lsmul a x) m :=
  tensALift_pure _ _ _ _ _ _ _ x m

private def bimodTensMod {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (X : Bimod A) (M : LeftMod A) :
    LeftModOn A (TensA X.toRightAct M.inst.toLeftAct) where
  zero := (tensAAcm _ _).zero
  add := tensAAdd
  lsmul := bimodTensLsmul A X M
  add_assoc := (tensAAcm _ _).add_assoc
  zero_add := (tensAAcm _ _).zero_add
  add_comm := (tensAAcm _ _).add_comm
  lsmul_add := fun a x y => bimodTensLsmul_add A X M a x y
  add_lsmul := fun a b => tensA_hom_ext (tensAAcm _ _)
    (bimodTensLsmul A X M (vecAdd R a b))
    (fun x => tensAAdd (bimodTensLsmul A X M a x) (bimodTensLsmul A X M b x))
    rfl rfl
    (fun x y => bimodTensLsmul_add A X M _ x y)
    (fun x y => by
      rw [bimodTensLsmul_add, bimodTensLsmul_add]
      exact acm_four (tensAAcm _ _) _ _ _ _)
    (fun x m => by
      rw [bimodTensLsmul_pure, bimodTensLsmul_pure, bimodTensLsmul_pure, X.add_lsmul]
      exact Quot.sound (TensARel.add_left _ _ _))
  lsmul_zero := fun _ => rfl
  zero_lsmul := tensA_hom_ext (tensAAcm _ _)
    (bimodTensLsmul A X M (fun _ => R.zero)) (fun _ => (tensAAcm _ _).zero)
    rfl rfl (fun x y => bimodTensLsmul_add A X M _ x y)
    (fun _ _ => ((tensAAcm _ _).zero_add _).symm)
    (fun x m => by
      rw [bimodTensLsmul_pure, X.zero_lsmul]
      exact Quot.sound (TensARel.zero_left _))
  lsmul_mul := fun a b => tensA_hom_ext (tensAAcm _ _)
    (bimodTensLsmul A X M (A.mul a b))
    (fun x => bimodTensLsmul A X M a (bimodTensLsmul A X M b x))
    rfl rfl (fun x y => bimodTensLsmul_add A X M _ x y)
    (fun x y => by rw [bimodTensLsmul_add, bimodTensLsmul_add]; rfl)
    (fun x m => by rw [bimodTensLsmul_pure, bimodTensLsmul_pure, bimodTensLsmul_pure, X.lsmul_mul])
  one_lsmul := tensA_hom_ext (tensAAcm _ _)
    (bimodTensLsmul A X M A.one) id rfl rfl
    (fun x y => bimodTensLsmul_add A X M _ x y) (fun _ _ => rfl)
    (fun x m => by rw [bimodTensLsmul_pure, X.one_lsmul]; rfl)

private def nuAeAct {R : CommRingData} {d : Nat} (A : FinFreeAlg R d) (X : Bimod A)
    (a b : Fin d → R.Carrier) : NuAe A X → NuAe A X :=
  nuAeLift (nuAeAcm A X) (fun Λ x => nuAePure (daeLeftAct A a b Λ) x)
    (fun Λ₁ Λ₂ x => by rw [daeLeftAct_add_mat]; exact Quot.sound (NuAeRel.add_left _ _ _))
    (fun Λ x₁ x₂ => Quot.sound (NuAeRel.add_right _ _ _))
    (fun x => by rw [daeLeftAct_zero_mat]; exact Quot.sound (NuAeRel.zero_left _))
    (fun Λ => Quot.sound (NuAeRel.zero_right _))
    (fun Λ c d' x => by
      rw [daeLeftAct_daeRightAct]
      exact Quot.sound (NuAeRel.act_bal _ _ _ _))

private lemma nuAeAct_add {R : CommRingData} {d : Nat} (A : FinFreeAlg R d) (X : Bimod A)
    (a b : Fin d → R.Carrier) (u v : NuAe A X) :
    nuAeAct A X a b (nuAeAdd u v) = nuAeAdd (nuAeAct A X a b u) (nuAeAct A X a b v) :=
  nuAeLift_add _ _ _ _ _ _ _ u v

private lemma nuAeAct_pure {R : CommRingData} {d : Nat} (A : FinFreeAlg R d) (X : Bimod A)
    (a b : Fin d → R.Carrier) (Λ : Fin d → Fin d → R.Carrier) (x : X.Carrier) :
    nuAeAct A X a b (nuAePure Λ x) = nuAePure (daeLeftAct A a b Λ) x :=
  nuAeLift_pure _ _ _ _ _ _ _ Λ x

private def nuAeRightMod {R : CommRingData} {d : Nat} (A : FinFreeAlg R d) (X : Bimod A) :
    RightModOn A (NuAe A X) where
  zero := (nuAeAcm A X).zero
  add := nuAeAdd
  rsmul t b := nuAeAct A X A.one b t
  add_assoc := (nuAeAcm A X).add_assoc
  zero_add := (nuAeAcm A X).zero_add
  add_comm := (nuAeAcm A X).add_comm
  rsmul_add := fun x y b => nuAeAct_add A X A.one b x y
  add_rsmul := fun x b₁ b₂ =>
    nuAe_hom_ext (nuAeAcm A X)
      (nuAeAct A X A.one (vecAdd R b₁ b₂))
      (fun t => nuAeAdd (nuAeAct A X A.one b₁ t) (nuAeAct A X A.one b₂ t))
      rfl rfl
      (fun u v => nuAeAct_add A X _ _ u v)
      (fun u v => by
        rw [nuAeAct_add, nuAeAct_add]
        exact acm_four (nuAeAcm A X) _ _ _ _)
      (fun Λ y => by
        rw [nuAeAct_pure, nuAeAct_pure, nuAeAct_pure, daeLeftAct_add_right]
        exact Quot.sound (NuAeRel.add_left _ _ _)) x
  rsmul_zero := fun _ => rfl
  zero_rsmul := nuAe_hom_ext (nuAeAcm A X)
    (nuAeAct A X A.one (fun _ => R.zero)) (fun _ => (nuAeAcm A X).zero)
    rfl rfl (fun u v => nuAeAct_add A X _ _ u v)
    (fun _ _ => ((nuAeAcm A X).zero_add _).symm)
    (fun Λ y => by
      rw [nuAeAct_pure, daeLeftAct_zero_right]
      exact Quot.sound (NuAeRel.zero_left _))
  rsmul_mul := fun x b₁ b₂ =>
    nuAe_hom_ext (nuAeAcm A X)
      (nuAeAct A X A.one (A.mul b₁ b₂))
      (fun t => nuAeAct A X A.one b₂ (nuAeAct A X A.one b₁ t))
      rfl rfl (fun u v => nuAeAct_add A X _ _ u v)
      (fun u v => by rw [nuAeAct_add, nuAeAct_add]; rfl)
      (fun Λ y => by
        rw [nuAeAct_pure, nuAeAct_pure, nuAeAct_pure, daeLeftAct_comp, A.one_mul]) x
  rsmul_one := nuAe_hom_ext (nuAeAcm A X)
    (nuAeAct A X A.one A.one) id rfl rfl
    (fun u v => nuAeAct_add A X _ _ u v) (fun _ _ => rfl)
    (fun Λ y => by rw [nuAeAct_pure, daeLeftAct_one_one]; rfl)

private lemma nuAeAct_comm {R : CommRingData} {d : Nat} (A : FinFreeAlg R d) (X : Bimod A)
    (a b : Fin d → R.Carrier) :
    ∀ t : NuAe A X, nuAeAct A X a A.one (nuAeAct A X A.one b t) =
      nuAeAct A X A.one b (nuAeAct A X a A.one t) :=
  nuAe_hom_ext (nuAeAcm A X)
    (fun t => nuAeAct A X a A.one (nuAeAct A X A.one b t))
    (fun t => nuAeAct A X A.one b (nuAeAct A X a A.one t))
    rfl rfl
    (fun u v => by rw [nuAeAct_add, nuAeAct_add]; rfl)
    (fun u v => by rw [nuAeAct_add, nuAeAct_add]; rfl)
    (fun Λ x => by
      rw [nuAeAct_pure, nuAeAct_pure, nuAeAct_pure, nuAeAct_pure,
        daeLeftAct_comp, daeLeftAct_comp, A.mul_one, A.one_mul, A.mul_one, A.one_mul])

private def nuAeTensLsmul {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (X : Bimod A) (M : LeftMod A) (a : Fin d → R.Carrier) :
    TensA (nuAeRightMod A X).toRightAct M.inst.toLeftAct →
      TensA (nuAeRightMod A X).toRightAct M.inst.toLeftAct :=
  tensALift (tensAAcm (nuAeRightMod A X).toRightAct M.inst.toLeftAct)
    (fun t m => tensAPure (nuAeAct A X a A.one t) m)
    (fun t₁ t₂ m => by
      change tensAPure (nuAeAct A X a A.one (nuAeAdd t₁ t₂)) m = _
      rw [nuAeAct_add]
      exact Quot.sound (TensARel.add_left _ _ _))
    (fun t m₁ m₂ => Quot.sound (TensARel.add_right _ _ _))
    (fun m => Quot.sound (TensARel.zero_left _))
    (fun t => Quot.sound (TensARel.zero_right _))
    (fun t b m => by
      change tensAPure (nuAeAct A X a A.one (nuAeAct A X A.one b t)) m =
        tensAPure (nuAeAct A X a A.one t) (M.inst.lsmul b m)
      rw [nuAeAct_comm]
      exact Quot.sound (TensARel.act_bal _ _ _))

private lemma nuAeTensLsmul_add {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (X : Bimod A) (M : LeftMod A) (a : Fin d → R.Carrier)
    (u v : TensA (nuAeRightMod A X).toRightAct M.inst.toLeftAct) :
    nuAeTensLsmul A X M a (tensAAdd u v) = tensAAdd (nuAeTensLsmul A X M a u) (nuAeTensLsmul A X M a v) :=
  tensALift_add _ _ _ _ _ _ _ u v

private lemma nuAeTensLsmul_pure {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (X : Bimod A) (M : LeftMod A) (a : Fin d → R.Carrier) (t : NuAe A X) (m : M.Carrier) :
    nuAeTensLsmul A X M a (tensAPure t m) = tensAPure (nuAeAct A X a A.one t) m :=
  tensALift_pure _ _ _ _ _ _ _ t m

private def nuAeTensMod {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (X : Bimod A) (M : LeftMod A) :
    LeftModOn A (TensA (nuAeRightMod A X).toRightAct M.inst.toLeftAct) where
  zero := (tensAAcm _ _).zero
  add := tensAAdd
  lsmul := nuAeTensLsmul A X M
  add_assoc := (tensAAcm _ _).add_assoc
  zero_add := (tensAAcm _ _).zero_add
  add_comm := (tensAAcm _ _).add_comm
  lsmul_add := fun a x y => nuAeTensLsmul_add A X M a x y
  add_lsmul := fun a b => tensA_hom_ext (tensAAcm _ _)
    (nuAeTensLsmul A X M (vecAdd R a b))
    (fun z => tensAAdd (nuAeTensLsmul A X M a z) (nuAeTensLsmul A X M b z))
    rfl rfl
    (fun u v => nuAeTensLsmul_add A X M _ u v)
    (fun u v => by
      rw [nuAeTensLsmul_add, nuAeTensLsmul_add]
      exact acm_four (tensAAcm _ _) _ _ _ _)
    (fun t m => by
      rw [nuAeTensLsmul_pure, nuAeTensLsmul_pure, nuAeTensLsmul_pure]
      have hact : nuAeAct A X (vecAdd R a b) A.one t =
          nuAeAdd (nuAeAct A X a A.one t) (nuAeAct A X b A.one t) :=
        nuAe_hom_ext (nuAeAcm A X)
          (nuAeAct A X (vecAdd R a b) A.one)
          (fun u => nuAeAdd (nuAeAct A X a A.one u) (nuAeAct A X b A.one u))
          rfl rfl
          (fun u v => nuAeAct_add A X _ _ u v)
          (fun u v => by
            rw [nuAeAct_add, nuAeAct_add]
            exact acm_four (nuAeAcm A X) _ _ _ _)
          (fun Λ x => by
            rw [nuAeAct_pure, nuAeAct_pure, nuAeAct_pure, daeLeftAct_add_left]
            exact Quot.sound (NuAeRel.add_left _ _ _)) t
      rw [hact]
      exact Quot.sound (TensARel.add_left _ _ _))
  lsmul_zero := fun _ => rfl
  zero_lsmul := tensA_hom_ext (tensAAcm _ _)
    (nuAeTensLsmul A X M (fun _ => R.zero)) (fun _ => (tensAAcm _ _).zero)
    rfl rfl (fun u v => nuAeTensLsmul_add A X M _ u v)
    (fun _ _ => ((tensAAcm _ _).zero_add _).symm)
    (fun t m => by
      rw [nuAeTensLsmul_pure]
      have h0 : nuAeAct A X (fun _ => R.zero) A.one t = (nuAeAcm A X).zero :=
        nuAe_hom_ext (nuAeAcm A X)
          (nuAeAct A X (fun _ => R.zero) A.one) (fun _ => (nuAeAcm A X).zero)
          rfl rfl (fun u v => nuAeAct_add A X _ _ u v)
          (fun _ _ => ((nuAeAcm A X).zero_add _).symm)
          (fun Λ x => by
            rw [nuAeAct_pure, daeLeftAct_zero_left]
            exact Quot.sound (NuAeRel.zero_left _)) t
      rw [h0]
      exact Quot.sound (TensARel.zero_left _))
  lsmul_mul := fun a b => tensA_hom_ext (tensAAcm _ _)
    (nuAeTensLsmul A X M (A.mul a b))
    (fun z => nuAeTensLsmul A X M a (nuAeTensLsmul A X M b z))
    rfl rfl (fun u v => nuAeTensLsmul_add A X M _ u v)
    (fun u v => by rw [nuAeTensLsmul_add, nuAeTensLsmul_add]; rfl)
    (fun t m => by
      rw [nuAeTensLsmul_pure, nuAeTensLsmul_pure, nuAeTensLsmul_pure]
      have hm : nuAeAct A X (A.mul a b) A.one t =
          nuAeAct A X a A.one (nuAeAct A X b A.one t) :=
        nuAe_hom_ext (nuAeAcm A X)
          (nuAeAct A X (A.mul a b) A.one)
          (fun u => nuAeAct A X a A.one (nuAeAct A X b A.one u))
          rfl rfl (fun u v => nuAeAct_add A X _ _ u v)
          (fun u v => by rw [nuAeAct_add, nuAeAct_add]; rfl)
          (fun Λ x => by
            rw [nuAeAct_pure, nuAeAct_pure, nuAeAct_pure, daeLeftAct_comp, A.one_mul]) t
      rw [hm])
  one_lsmul := tensA_hom_ext (tensAAcm _ _)
    (nuAeTensLsmul A X M A.one) id rfl rfl
    (fun u v => nuAeTensLsmul_add A X M _ u v) (fun _ _ => rfl)
    (fun t m => by
      rw [nuAeTensLsmul_pure]
      have h1 : nuAeAct A X A.one A.one t = t :=
        nuAe_hom_ext (nuAeAcm A X) (nuAeAct A X A.one A.one) id rfl rfl
          (fun u v => nuAeAct_add A X _ _ u v) (fun _ _ => rfl)
          (fun Λ x => by rw [nuAeAct_pure, daeLeftAct_one_one]; rfl) t
      rw [h1]; rfl)

/-! ### Section 6: The canonical isomorphism `ν_{A^e}(X) ⊗_A M ≅ ν_A(X ⊗_A ν_A(M))` -/

private lemma tensAPure_vecFinSum_left {R : CommRingData} {d m : Nat}
    {A : FinFreeAlg R d} {β : Type} {M : LeftAct R d β}
    (f : Fin m → Fin d → R.Carrier) (y : β) :
    tensAPure (N := daRightActData A) (M := M) (vecFinSum R f) y =
      acmFinSum (tensAAcm (daRightActData A) M) (fun i => tensAPure (f i) y) := by
  induction m with
  | zero => exact Quot.sound (TensARel.zero_left y)
  | succ m ih =>
    have hsplit : vecFinSum R f =
        vecAdd R (f ⟨0, Nat.zero_lt_succ m⟩) (vecFinSum R (fun i => f i.succ)) := rfl
    rw [hsplit]
    have h1 : tensAPure (N := daRightActData A) (M := M)
        (vecAdd R (f ⟨0, Nat.zero_lt_succ m⟩) (vecFinSum R (fun i => f i.succ))) y =
        tensAAdd (tensAPure (f ⟨0, Nat.zero_lt_succ m⟩) y)
          (tensAPure (vecFinSum R (fun i => f i.succ)) y) :=
      Quot.sound (TensARel.add_left _ _ _)
    rw [h1, ih (fun i => f i.succ)]
    rfl

private lemma tensAPure_finSum_left {R : CommRingData} {d m : Nat} {α β : Type}
    {N : RightAct R d α} {M : LeftAct R d β} (MN : AddCommMon α)
    (h0 : N.zero = MN.zero) (ha : N.add = MN.add)
    (f : Fin m → α) (y : β) :
    tensAPure (N := N) (M := M) (acmFinSum MN f) y =
      acmFinSum (tensAAcm N M) (fun i => tensAPure (f i) y) := by
  induction m with
  | zero =>
    simp only [acmFinSum]
    rw [← h0]
    exact Quot.sound (TensARel.zero_left y)
  | succ m ih =>
    simp only [acmFinSum]
    rw [← ha]
    have h1 : tensAPure (N := N) (M := M)
        (N.add (f ⟨0, Nat.zero_lt_succ m⟩) (acmFinSum MN (fun i => f i.succ))) y =
        tensAAdd (tensAPure (f ⟨0, Nat.zero_lt_succ m⟩) y)
          (tensAPure (acmFinSum MN (fun i => f i.succ)) y) :=
      Quot.sound (TensARel.add_left _ _ _)
    rw [h1, ih (fun i => f i.succ)]
    rfl

private lemma tensAPure_finSum_right {R : CommRingData} {d m : Nat} {α β : Type}
    {N : RightAct R d α} {M : LeftAct R d β} (MM : AddCommMon β)
    (h0 : M.zero = MM.zero) (ha : M.add = MM.add)
    (n : α) (f : Fin m → β) :
    tensAPure (N := N) (M := M) n (acmFinSum MM f) =
      acmFinSum (tensAAcm N M) (fun i => tensAPure n (f i)) := by
  induction m with
  | zero =>
    simp only [acmFinSum]
    rw [← h0]
    exact Quot.sound (TensARel.zero_right n)
  | succ m ih =>
    simp only [acmFinSum]
    rw [← ha]
    have h1 : tensAPure (N := N) (M := M) n
        (M.add (f ⟨0, Nat.zero_lt_succ m⟩) (acmFinSum MM (fun i => f i.succ))) =
        tensAAdd (tensAPure n (f ⟨0, Nat.zero_lt_succ m⟩))
          (tensAPure n (acmFinSum MM (fun i => f i.succ))) :=
      Quot.sound (TensARel.add_right _ _ _)
    rw [h1, ih (fun i => f i.succ)]
    rfl

private lemma nuAePure_matFinSum {R : CommRingData} {d m : Nat} {A : FinFreeAlg R d}
    {X : Bimod A} (f : Fin m → Fin d → Fin d → R.Carrier) (x : X.Carrier) :
    nuAePure (A := A) (X := X) (matFinSum R f) x =
      acmFinSum (nuAeAcm A X) (fun i => nuAePure (f i) x) := by
  induction m with
  | zero => exact Quot.sound (NuAeRel.zero_left x)
  | succ m ih =>
    have hsplit : matFinSum R f =
        fun p q => R.add (f ⟨0, Nat.zero_lt_succ m⟩ p q) (matFinSum R (fun i => f i.succ) p q) := rfl
    rw [hsplit]
    have h1 : nuAePure (A := A) (X := X)
        (fun p q => R.add (f ⟨0, Nat.zero_lt_succ m⟩ p q) (matFinSum R (fun i => f i.succ) p q)) x =
        nuAeAdd (nuAePure (f ⟨0, Nat.zero_lt_succ m⟩) x)
          (nuAePure (matFinSum R (fun i => f i.succ)) x) :=
      Quot.sound (NuAeRel.add_left _ _ _)
    rw [h1, ih (fun i => f i.succ)]
    rfl

private lemma tensAPure_rsmul_slide {R : CommRingData} {d : Nat}
    (A : FinFreeAlg R d) (X : Bimod A) (M : LeftMod A)
    (r : R.Carrier) (φ ψ : Fin d → R.Carrier) (x : X.Carrier) (m : M.Carrier) :
    tensAPure (N := daRightActData A) (M := (bimodTensMod A X ⟨_, nuAMod A M⟩).toLeftAct)
      (vecSmul R r φ)
      (tensAPure (N := X.toRightAct) (M := (nuAMod A M).toLeftAct) x (tensAPure ψ m)) =
    tensAPure (N := daRightActData A) (M := (bimodTensMod A X ⟨_, nuAMod A M⟩).toLeftAct)
      φ
      (tensAPure (N := X.toRightAct) (M := (nuAMod A M).toLeftAct) x (tensAPure (vecSmul R r ψ) m)) := by
  rw [← daRightAct_smul_one A φ r]
  have h1 : tensAPure (N := daRightActData A) (M := (bimodTensMod A X ⟨_, nuAMod A M⟩).toLeftAct)
      (daRightAct A φ (vecSmul R r A.one))
      (tensAPure (N := X.toRightAct) (M := (nuAMod A M).toLeftAct) x (tensAPure ψ m)) =
      tensAPure φ ((bimodTensMod A X ⟨_, nuAMod A M⟩).lsmul (vecSmul R r A.one)
        (tensAPure x (tensAPure ψ m))) :=
    Quot.sound (TensARel.act_bal _ _ _)
  rw [h1]
  change tensAPure φ (bimodTensLsmul A X ⟨_, nuAMod A M⟩ (vecSmul R r A.one)
    (tensAPure x (tensAPure ψ m))) = _
  rw [bimodTensLsmul_pure, X.r_central]
  have h2 : tensAPure (N := X.toRightAct) (M := (nuAMod A M).toLeftAct)
      (X.rsmul x (vecSmul R r A.one)) (tensAPure ψ m) =
      tensAPure x ((nuAMod A M).lsmul (vecSmul R r A.one) (tensAPure ψ m)) :=
    Quot.sound (TensARel.act_bal _ _ _)
  rw [h2]
  change tensAPure φ (tensAPure x (nuALsmul A M (vecSmul R r A.one) (tensAPure ψ m))) = _
  rw [nuALsmul_pure, daLeftAct_smul_one]

private lemma vecSmul_mul (R : CommRingData) {d : Nat} (r s : R.Carrier) (u : Fin d → R.Carrier) :
    vecSmul R (R.mul r s) u = vecSmul R r (vecSmul R s u) := by
  funext k; exact R.mul_assoc r s (u k)

private lemma vecSmul_add (R : CommRingData) {d : Nat} (r s : R.Carrier) (u : Fin d → R.Carrier) :
    vecSmul R (R.add r s) u = vecAdd R (vecSmul R r u) (vecSmul R s u) := by
  funext k; exact r_add_mul R r s (u k)

private lemma vecSmul_zero (R : CommRingData) {d : Nat} (u : Fin d → R.Carrier) :
    vecSmul R R.zero u = fun _ => R.zero := by
  funext k; exact r_zero_mul R (u k)

private lemma vecSmul_rFinSum (R : CommRingData) {m d : Nat} (f : Fin m → R.Carrier)
    (u : Fin d → R.Carrier) :
    vecSmul R (rFinSum R f) u = vecFinSum R (fun i => vecSmul R (f i) u) := by
  funext k
  simp only [vecSmul, vecFinSum, rFinSum_mul_right]

private def psiPure {R : CommRingData} {d : Nat} (A : FinFreeAlg R d) (X : Bimod A)
    (M : LeftMod A) (Λ : Fin d → Fin d → R.Carrier) (x : X.Carrier) (m : M.Carrier) :
    TensA (daRightActData A) (bimodTensMod A X ⟨_, nuAMod A M⟩).toLeftAct :=
  acmFinSum (tensAAcm _ _) (fun i => acmFinSum (tensAAcm _ _) (fun j =>
    tensAPure (vecSmul R (Λ i j) (stdBasis R d i))
      (tensAPure (N := X.toRightAct) (M := (nuAMod A M).toLeftAct) x
        (tensAPure (stdBasis R d j) m))))

private def psiInner {R : CommRingData} {d : Nat} (A : FinFreeAlg R d) (X : Bimod A)
    (M : LeftMod A) (m : M.Carrier) :
    NuAe A X → TensA (daRightActData A) (bimodTensMod A X ⟨_, nuAMod A M⟩).toLeftAct :=
  nuAeLift (tensAAcm _ _) (fun Λ x => psiPure A X M Λ x m)
    (fun Λ₁ Λ₂ x => by
      simp only [psiPure]
      rw [← acmFinSum_add]
      apply acmFinSum_congr; intro i
      rw [← acmFinSum_add]
      apply acmFinSum_congr; intro j
      rw [vecSmul_add]
      exact Quot.sound (TensARel.add_left _ _ _))
    (fun Λ x₁ x₂ => by
      simp only [psiPure]
      rw [← acmFinSum_add]
      apply acmFinSum_congr; intro i
      rw [← acmFinSum_add]
      apply acmFinSum_congr; intro j
      have h1 : tensAPure (N := X.toRightAct) (M := (nuAMod A M).toLeftAct)
          (X.add x₁ x₂) (tensAPure (stdBasis R d j) m) =
          tensAAdd (tensAPure x₁ (tensAPure (stdBasis R d j) m))
            (tensAPure x₂ (tensAPure (stdBasis R d j) m)) :=
        Quot.sound (TensARel.add_left _ _ _)
      rw [h1]
      exact tensAPure_add_right (N := daRightActData A)
        (M := (bimodTensMod A X ⟨_, nuAMod A M⟩).toLeftAct)
        (vecSmul R (Λ i j) (stdBasis R d i))
        (tensAPure x₁ (tensAPure (stdBasis R d j) m))
        (tensAPure x₂ (tensAPure (stdBasis R d j) m)))
    (fun x => by
      simp only [psiPure]
      rw [acmFinSum_congr _ (g := fun _ => (tensAAcm _ _).zero) (fun i => by
        rw [acmFinSum_congr _ (g := fun _ => (tensAAcm _ _).zero) (fun j => by
          rw [vecSmul_zero]
          exact Quot.sound (TensARel.zero_left _))]
        exact acmFinSum_zero _)]
      exact acmFinSum_zero _)
    (fun Λ => by
      simp only [psiPure]
      rw [acmFinSum_congr _ (g := fun _ => (tensAAcm _ _).zero) (fun i => by
        rw [acmFinSum_congr _ (g := fun _ => (tensAAcm _ _).zero) (fun j => by
          have h1 : tensAPure (N := X.toRightAct) (M := (nuAMod A M).toLeftAct)
              X.zero (tensAPure (stdBasis R d j) m) = (tensAAcm _ _).zero :=
            Quot.sound (TensARel.zero_left _)
          rw [h1]
          exact Quot.sound (TensARel.zero_right _))]
        exact acmFinSum_zero _)]
      exact acmFinSum_zero _)
    (fun Λ a b x => by
      simp only [psiPure, daeRightAct, matPair]
      have hstep : ∀ i j,
          tensAPure (N := daRightActData A) (M := (bimodTensMod A X ⟨_, nuAMod A M⟩).toLeftAct)
            (vecSmul R (rFinSum R (fun p => rFinSum R (fun q =>
              R.mul (Λ p q) (R.mul (A.mul a (stdBasis R d i) p) (A.mul (stdBasis R d j) b q)))))
              (stdBasis R d i))
            (tensAPure x (tensAPure (stdBasis R d j) m)) =
          acmFinSum (tensAAcm _ _) (fun p => acmFinSum (tensAAcm _ _) (fun q =>
            tensAPure (vecSmul R (Λ p q) (vecSmul R (A.mul a (stdBasis R d i) p) (stdBasis R d i)))
              (tensAPure x (tensAPure (vecSmul R (A.mul (stdBasis R d j) b q) (stdBasis R d j)) m)))) := by
        intro i j
        rw [vecSmul_rFinSum, tensAPure_vecFinSum_left]
        apply acmFinSum_congr; intro p
        rw [vecSmul_rFinSum, tensAPure_vecFinSum_left]
        apply acmFinSum_congr; intro q
        have hre : R.mul (Λ p q) (R.mul (A.mul a (stdBasis R d i) p) (A.mul (stdBasis R d j) b q)) =
            R.mul (A.mul (stdBasis R d j) b q) (R.mul (Λ p q) (A.mul a (stdBasis R d i) p)) := by
          rw [R.mul_comm (A.mul a (stdBasis R d i) p), ← R.mul_assoc,
            R.mul_comm (Λ p q), R.mul_assoc]
        rw [hre, vecSmul_mul, tensAPure_rsmul_slide, vecSmul_mul]
      rw [acmFinSum_congr _ (fun i => acmFinSum_congr _ (fun j => hstep i j))]
      rw [acmFinSum_congr _ (fun i => acmFinSum_swap _ _), acmFinSum_swap _ _]
      apply acmFinSum_congr; intro p
      rw [acmFinSum_congr _ (fun i => acmFinSum_swap _ _), acmFinSum_swap _ _]
      apply acmFinSum_congr; intro q
      have hcollapseJ : ∀ i,
          acmFinSum (tensAAcm (daRightActData A) (bimodTensMod A X ⟨_, nuAMod A M⟩).toLeftAct)
            (fun j => tensAPure (vecSmul R (Λ p q) (vecSmul R (A.mul a (stdBasis R d i) p) (stdBasis R d i)))
              (tensAPure (N := X.toRightAct) (M := (nuAMod A M).toLeftAct) x
                (tensAPure (vecSmul R (A.mul (stdBasis R d j) b q) (stdBasis R d j)) m))) =
          tensAPure (vecSmul R (Λ p q) (vecSmul R (A.mul a (stdBasis R d i) p) (stdBasis R d i)))
            (tensAPure (N := X.toRightAct) (M := (nuAMod A M).toLeftAct) (X.rsmul x b)
              (tensAPure (stdBasis R d q) m)) := by
        intro i
        rw [← tensAPure_finSum_right (tensAAcm _ _) rfl rfl,
          ← tensAPure_finSum_right (tensAAcm _ _) rfl rfl,
          ← tensAPure_vecFinSum_left, ← daLeftAct_stdBasis_eq_sum]
        have hbal2 : tensAPure (N := X.toRightAct) (M := (nuAMod A M).toLeftAct)
            (X.rsmul x b) (tensAPure (stdBasis R d q) m) =
            tensAPure x ((nuAMod A M).lsmul b (tensAPure (stdBasis R d q) m)) :=
          Quot.sound (TensARel.act_bal _ _ _)
        rw [hbal2]
        change tensAPure _ (tensAPure x (tensAPure (daLeftAct A b (stdBasis R d q)) m)) =
          tensAPure _ (tensAPure x (nuALsmul A M b (tensAPure (stdBasis R d q) m)))
        rw [nuALsmul_pure]
      rw [acmFinSum_congr _ hcollapseJ]
      rw [← tensAPure_vecFinSum_left]
      have hvecI : vecFinSum R (fun i => vecSmul R (Λ p q)
            (vecSmul R (A.mul a (stdBasis R d i) p) (stdBasis R d i))) =
          daRightAct A (vecSmul R (Λ p q) (stdBasis R d p)) a := by
        funext k
        simp only [vecFinSum, vecSmul, daRightAct, vecPair, stdBasis]
        rw [← rFinSum_mul_left]
        have h1 : rFinSum R (fun i : Fin d =>
              R.mul (A.mul a (stdBasis R d i) p) (if i = k then R.one else R.zero)) =
            A.mul a (stdBasis R d k) p := by
          rw [rFinSum_congr R (g := fun i => if i = k then A.mul a (stdBasis R d i) p else R.zero) (fun i => by
            by_cases hi : i = k
            · simp [hi, r_mul_one]
            · simp [hi, r_mul_zero])]
          exact rFinSum_ite_eq R k _
        rw [h1]
        rw [rFinSum_congr R (g := fun i => if p = i then R.mul (Λ p q) (A.mul a (stdBasis R d k) i) else R.zero) (fun i => by
          by_cases hi : p = i
          · simp [hi, r_mul_one]
          · simp [hi, r_mul_zero, r_zero_mul])]
        exact (rFinSum_ite_eq' R p (fun i => R.mul (Λ p q) (A.mul a (stdBasis R d k) i))).symm
      rw [hvecI]
      have hbal1 : tensAPure (N := daRightActData A) (M := (bimodTensMod A X ⟨_, nuAMod A M⟩).toLeftAct)
          (daRightAct A (vecSmul R (Λ p q) (stdBasis R d p)) a)
          (tensAPure (X.rsmul x b) (tensAPure (stdBasis R d q) m)) =
          tensAPure (vecSmul R (Λ p q) (stdBasis R d p))
            ((bimodTensMod A X ⟨_, nuAMod A M⟩).lsmul a
              (tensAPure (X.rsmul x b) (tensAPure (stdBasis R d q) m))) :=
        Quot.sound (TensARel.act_bal _ _ _)
      rw [hbal1]
      change tensAPure _ (bimodTensLsmul A X ⟨_, nuAMod A M⟩ a
        (tensAPure (X.rsmul x b) (tensAPure (stdBasis R d q) m))) = _
      rw [bimodTensLsmul_pure])

private lemma psiInner_add {R : CommRingData} {d : Nat} (A : FinFreeAlg R d) (X : Bimod A)
    (M : LeftMod A) (m : M.Carrier) (u v : NuAe A X) :
    psiInner A X M m (nuAeAdd u v) = tensAAdd (psiInner A X M m u) (psiInner A X M m v) :=
  nuAeLift_add _ _ _ _ _ _ _ u v

private lemma psiInner_pure {R : CommRingData} {d : Nat} (A : FinFreeAlg R d) (X : Bimod A)
    (M : LeftMod A) (m : M.Carrier) (Λ : Fin d → Fin d → R.Carrier) (x : X.Carrier) :
    psiInner A X M m (nuAePure Λ x) = psiPure A X M Λ x m :=
  nuAeLift_pure _ _ _ _ _ _ _ Λ x

private def psi {R : CommRingData} {d : Nat} (A : FinFreeAlg R d) (X : Bimod A) (M : LeftMod A) :
    TensA (nuAeRightMod A X).toRightAct M.inst.toLeftAct →
      TensA (daRightActData A) (bimodTensMod A X ⟨_, nuAMod A M⟩).toLeftAct :=
  tensALift (tensAAcm _ _) (fun t m => psiInner A X M m t)
    (fun t₁ t₂ m => psiInner_add A X M m t₁ t₂)
    (fun t m₁ m₂ =>
      nuAe_hom_ext (tensAAcm _ _)
        (psiInner A X M (M.inst.add m₁ m₂))
        (fun u => tensAAdd (psiInner A X M m₁ u) (psiInner A X M m₂ u))
        rfl rfl
        (fun u v => psiInner_add A X M _ u v)
        (fun u v => by
          rw [psiInner_add, psiInner_add]
          exact acm_four (tensAAcm _ _) _ _ _ _)
        (fun Λ x => by
          rw [psiInner_pure, psiInner_pure, psiInner_pure]
          simp only [psiPure]
          change acmFinSum (tensAAcm _ _) _ =
            (tensAAcm _ _).add (acmFinSum (tensAAcm _ _) _) (acmFinSum (tensAAcm _ _) _)
          rw [← acmFinSum_add]
          apply acmFinSum_congr; intro i
          rw [← acmFinSum_add]
          apply acmFinSum_congr; intro j
          have h1 : tensAPure (N := daRightActData A) (M := M.inst.toLeftAct)
              (stdBasis R d j) (M.inst.add m₁ m₂) =
              tensAAdd (tensAPure (stdBasis R d j) m₁) (tensAPure (stdBasis R d j) m₂) :=
            Quot.sound (TensARel.add_right _ _ _)
          have h2 : tensAPure (N := X.toRightAct) (M := (nuAMod A M).toLeftAct) x
              (tensAAdd (tensAPure (stdBasis R d j) m₁) (tensAPure (stdBasis R d j) m₂)) =
              tensAAdd (tensAPure x (tensAPure (stdBasis R d j) m₁))
                (tensAPure x (tensAPure (stdBasis R d j) m₂)) :=
            tensAPure_add_right (N := X.toRightAct) (M := (nuAMod A M).toLeftAct) x
              (tensAPure (stdBasis R d j) m₁) (tensAPure (stdBasis R d j) m₂)
          rw [h1, h2]
          exact tensAPure_add_right (N := daRightActData A)
            (M := (bimodTensMod A X ⟨_, nuAMod A M⟩).toLeftAct)
            (vecSmul R (Λ i j) (stdBasis R d i))
            (tensAPure x (tensAPure (stdBasis R d j) m₁))
            (tensAPure x (tensAPure (stdBasis R d j) m₂))) t)
    (fun _ => rfl)
    (fun t =>
      nuAe_hom_ext (tensAAcm _ _)
        (psiInner A X M M.inst.zero) (fun _ => (tensAAcm _ _).zero)
        rfl rfl (fun u v => psiInner_add A X M _ u v)
        (fun _ _ => ((tensAAcm _ _).zero_add _).symm)
        (fun Λ x => by
          rw [psiInner_pure]
          simp only [psiPure]
          rw [acmFinSum_congr _ (g := fun _ => (tensAAcm _ _).zero) (fun i => by
            rw [acmFinSum_congr _ (g := fun _ => (tensAAcm _ _).zero) (fun j => by
              have h1 : tensAPure (N := daRightActData A) (M := M.inst.toLeftAct)
                  (stdBasis R d j) M.inst.zero = (tensAAcm _ _).zero :=
                Quot.sound (TensARel.zero_right _)
              have h2 : tensAPure (N := X.toRightAct) (M := (nuAMod A M).toLeftAct) x
                  (tensAAcm (daRightActData A) M.inst.toLeftAct).zero = (tensAAcm _ _).zero :=
                Quot.sound (TensARel.zero_right _)
              rw [h1, h2]
              exact Quot.sound (TensARel.zero_right _))]
            exact acmFinSum_zero _)]
          exact acmFinSum_zero _) t)
    (fun t b m =>
      nuAe_hom_ext (tensAAcm _ _)
        (fun u => psiInner A X M m ((nuAeRightMod A X).rsmul u b))
        (fun u => psiInner A X M (M.inst.lsmul b m) u)
        rfl rfl
        (fun u v => by
          change psiInner A X M m (nuAeAct A X A.one b (nuAeAdd u v)) = _
          rw [nuAeAct_add, psiInner_add]; rfl)
        (fun u v => psiInner_add A X M _ u v)
        (fun Λ x => by
          change psiInner A X M m (nuAeAct A X A.one b (nuAePure Λ x)) =
            psiInner A X M (M.inst.lsmul b m) (nuAePure Λ x)
          rw [nuAeAct_pure, psiInner_pure, psiInner_pure]
          simp only [psiPure]
          apply acmFinSum_congr; intro i
          have hstep : ∀ j,
              tensAPure (N := daRightActData A) (M := (bimodTensMod A X ⟨_, nuAMod A M⟩).toLeftAct)
                (vecSmul R (daeLeftAct A A.one b Λ i j) (stdBasis R d i))
                (tensAPure x (tensAPure (stdBasis R d j) m)) =
              acmFinSum (tensAAcm _ _) (fun q =>
                tensAPure (vecSmul R (Λ i q) (stdBasis R d i))
                  (tensAPure x (tensAPure (vecSmul R (A.mul b (stdBasis R d j) q) (stdBasis R d j)) m))) := by
            intro j
            rw [daeLeftAct_one_right_eval, vecSmul_rFinSum, tensAPure_vecFinSum_left]
            apply acmFinSum_congr; intro q
            rw [R.mul_comm (Λ i q), vecSmul_mul, tensAPure_rsmul_slide]
          rw [acmFinSum_congr _ hstep, acmFinSum_swap]
          apply acmFinSum_congr; intro q
          rw [← tensAPure_finSum_right (tensAAcm _ _) rfl rfl,
            ← tensAPure_finSum_right (tensAAcm _ _) rfl rfl,
            ← tensAPure_vecFinSum_left, ← daRightAct_stdBasis_eq_sum]
          have hbal : tensAPure (N := daRightActData A) (M := M.inst.toLeftAct)
              (daRightAct A (stdBasis R d q) b) m =
              tensAPure (stdBasis R d q) (M.inst.lsmul b m) :=
            Quot.sound (TensARel.act_bal _ _ _)
          rw [hbal]) t)

private lemma psi_add {R : CommRingData} {d : Nat} (A : FinFreeAlg R d) (X : Bimod A)
    (M : LeftMod A) (u v : TensA (nuAeRightMod A X).toRightAct M.inst.toLeftAct) :
    psi A X M (tensAAdd u v) = tensAAdd (psi A X M u) (psi A X M v) :=
  tensALift_add _ _ _ _ _ _ _ u v

private lemma psi_pure {R : CommRingData} {d : Nat} (A : FinFreeAlg R d) (X : Bimod A)
    (M : LeftMod A) (t : NuAe A X) (m : M.Carrier) :
    psi A X M (tensAPure t m) = psiInner A X M m t :=
  tensALift_pure _ _ _ _ _ _ _ t m

private def psiInv1 {R : CommRingData} {d : Nat} (A : FinFreeAlg R d) (X : Bimod A)
    (M : LeftMod A) (φ : Fin d → R.Carrier) (x : X.Carrier) :
    TensA (daRightActData A) M.inst.toLeftAct →
      TensA (nuAeRightMod A X).toRightAct M.inst.toLeftAct :=
  tensALift (tensAAcm _ _) (fun ψ m => tensAPure (nuAePure (outerProd R φ ψ) x) m)
    (fun ψ₁ ψ₂ m => by
      have h1 : outerProd R φ (vecAdd R ψ₁ ψ₂) =
          fun i j => R.add (outerProd R φ ψ₁ i j) (outerProd R φ ψ₂ i j) := by
        funext i j; exact R.mul_add (φ i) (ψ₁ j) (ψ₂ j)
      change tensAPure (nuAePure (outerProd R φ (vecAdd R ψ₁ ψ₂)) x) m = _
      rw [h1]
      have h2 : nuAePure (A := A) (X := X)
          (fun i j => R.add (outerProd R φ ψ₁ i j) (outerProd R φ ψ₂ i j)) x =
          nuAeAdd (nuAePure (outerProd R φ ψ₁) x) (nuAePure (outerProd R φ ψ₂) x) :=
        Quot.sound (NuAeRel.add_left _ _ _)
      rw [h2]
      exact tensAPure_add_left (N := (nuAeRightMod A X).toRightAct) (M := M.inst.toLeftAct)
        (nuAePure (outerProd R φ ψ₁) x) (nuAePure (outerProd R φ ψ₂) x) m)
    (fun ψ m₁ m₂ => Quot.sound (TensARel.add_right _ _ _))
    (fun m => by
      have h1 : outerProd R φ (fun _ => R.zero) = fun _ _ => R.zero := by
        funext i j; exact r_mul_zero R (φ i)
      change tensAPure (nuAePure (outerProd R φ (fun _ => R.zero)) x) m = _
      rw [h1]
      have h2 : nuAePure (A := A) (X := X) (fun _ _ => R.zero) x = (nuAeAcm A X).zero :=
        Quot.sound (NuAeRel.zero_left _)
      rw [h2]
      exact Quot.sound (TensARel.zero_left _))
    (fun ψ => Quot.sound (TensARel.zero_right _))
    (fun ψ c m => by
      have h1 : outerProd R φ (daRightAct A ψ c) = daeLeftAct A A.one c (outerProd R φ ψ) := by
        rw [daeLeftAct_outerProd, daLeftAct_one]
      change tensAPure (nuAePure (outerProd R φ (daRightAct A ψ c)) x) m = _
      rw [h1]
      have h2 : nuAePure (A := A) (X := X) (daeLeftAct A A.one c (outerProd R φ ψ)) x =
          (nuAeRightMod A X).rsmul (nuAePure (outerProd R φ ψ) x) c := rfl
      rw [h2]
      exact Quot.sound (TensARel.act_bal _ _ _))

private lemma psiInv1_add {R : CommRingData} {d : Nat} (A : FinFreeAlg R d) (X : Bimod A)
    (M : LeftMod A) (φ : Fin d → R.Carrier) (x : X.Carrier)
    (u v : TensA (daRightActData A) M.inst.toLeftAct) :
    psiInv1 A X M φ x (tensAAdd u v) = tensAAdd (psiInv1 A X M φ x u) (psiInv1 A X M φ x v) :=
  tensALift_add _ _ _ _ _ _ _ u v

private lemma psiInv1_pure {R : CommRingData} {d : Nat} (A : FinFreeAlg R d) (X : Bimod A)
    (M : LeftMod A) (φ : Fin d → R.Carrier) (x : X.Carrier) (ψ : Fin d → R.Carrier) (m : M.Carrier) :
    psiInv1 A X M φ x (tensAPure ψ m) = tensAPure (nuAePure (outerProd R φ ψ) x) m :=
  tensALift_pure _ _ _ _ _ _ _ ψ m

private def psiInv2 {R : CommRingData} {d : Nat} (A : FinFreeAlg R d) (X : Bimod A)
    (M : LeftMod A) (φ : Fin d → R.Carrier) :
    TensA X.toRightAct (nuAMod A M).toLeftAct →
      TensA (nuAeRightMod A X).toRightAct M.inst.toLeftAct :=
  tensALift (tensAAcm _ _) (fun x t => psiInv1 A X M φ x t)
    (fun x₁ x₂ t =>
      tensA_hom_ext (tensAAcm _ _)
        (psiInv1 A X M φ (X.add x₁ x₂))
        (fun u => tensAAdd (psiInv1 A X M φ x₁ u) (psiInv1 A X M φ x₂ u))
        rfl rfl
        (fun u v => psiInv1_add A X M φ _ u v)
        (fun u v => by
          rw [psiInv1_add, psiInv1_add]
          exact acm_four (tensAAcm _ _) _ _ _ _)
        (fun ψ m => by
          rw [psiInv1_pure, psiInv1_pure, psiInv1_pure]
          have h1 : nuAePure (A := A) (X := X) (outerProd R φ ψ) (X.add x₁ x₂) =
              nuAeAdd (nuAePure (outerProd R φ ψ) x₁) (nuAePure (outerProd R φ ψ) x₂) :=
            Quot.sound (NuAeRel.add_right _ _ _)
          rw [h1]
          exact tensAPure_add_left (N := (nuAeRightMod A X).toRightAct) (M := M.inst.toLeftAct)
            (nuAePure (outerProd R φ ψ) x₁) (nuAePure (outerProd R φ ψ) x₂) m) t)
    (fun x t₁ t₂ => psiInv1_add A X M φ x t₁ t₂)
    (fun t =>
      tensA_hom_ext (tensAAcm _ _)
        (psiInv1 A X M φ X.zero) (fun _ => (tensAAcm _ _).zero)
        rfl rfl (fun u v => psiInv1_add A X M φ _ u v)
        (fun _ _ => ((tensAAcm _ _).zero_add _).symm)
        (fun ψ m => by
          rw [psiInv1_pure]
          have h1 : nuAePure (A := A) (X := X) (outerProd R φ ψ) X.zero = (nuAeAcm A X).zero :=
            Quot.sound (NuAeRel.zero_right _)
          rw [h1]
          exact Quot.sound (TensARel.zero_left _)) t)
    (fun _ => rfl)
    (fun x b t =>
      tensA_hom_ext (tensAAcm _ _)
        (psiInv1 A X M φ (X.rsmul x b))
        (fun u => psiInv1 A X M φ x ((nuAMod A M).lsmul b u))
        rfl rfl
        (fun u v => psiInv1_add A X M φ _ u v)
        (fun u v => by
          change psiInv1 A X M φ x (nuALsmul A M b (tensAAdd u v)) = _
          rw [nuALsmul_add, psiInv1_add]; rfl)
        (fun ψ m => by
          change psiInv1 A X M φ (X.rsmul x b) (tensAPure ψ m) =
            psiInv1 A X M φ x (nuALsmul A M b (tensAPure ψ m))
          rw [nuALsmul_pure, psiInv1_pure, psiInv1_pure]
          have h1 : outerProd R φ (daLeftAct A b ψ) = daeRightAct A (outerProd R φ ψ) A.one b := by
            rw [daeRightAct_outerProd, daRightAct_one]
          rw [h1]
          have h2 : nuAePure (A := A) (X := X) (daeRightAct A (outerProd R φ ψ) A.one b) x =
              nuAePure (outerProd R φ ψ) (X.lsmul A.one (X.rsmul x b)) :=
            Quot.sound (NuAeRel.act_bal _ _ _ _)
          rw [h2, X.one_lsmul]) t)

private lemma psiInv2_add {R : CommRingData} {d : Nat} (A : FinFreeAlg R d) (X : Bimod A)
    (M : LeftMod A) (φ : Fin d → R.Carrier)
    (w₁ w₂ : TensA X.toRightAct (nuAMod A M).toLeftAct) :
    psiInv2 A X M φ (tensAAdd w₁ w₂) = tensAAdd (psiInv2 A X M φ w₁) (psiInv2 A X M φ w₂) :=
  tensALift_add _ _ _ _ _ _ _ w₁ w₂

private lemma psiInv2_pure {R : CommRingData} {d : Nat} (A : FinFreeAlg R d) (X : Bimod A)
    (M : LeftMod A) (φ : Fin d → R.Carrier) (x : X.Carrier)
    (t : TensA (daRightActData A) M.inst.toLeftAct) :
    psiInv2 A X M φ (tensAPure x t) = psiInv1 A X M φ x t :=
  tensALift_pure _ _ _ _ _ _ _ x t

private def psiInv {R : CommRingData} {d : Nat} (A : FinFreeAlg R d) (X : Bimod A) (M : LeftMod A) :
    TensA (daRightActData A) (bimodTensMod A X ⟨_, nuAMod A M⟩).toLeftAct →
      TensA (nuAeRightMod A X).toRightAct M.inst.toLeftAct :=
  tensALift (tensAAcm _ _) (fun φ u => psiInv2 A X M φ u)
    (fun φ₁ φ₂ u =>
      tensA_hom_ext (tensAAcm _ _)
        (psiInv2 A X M (vecAdd R φ₁ φ₂))
        (fun w => tensAAdd (psiInv2 A X M φ₁ w) (psiInv2 A X M φ₂ w))
        rfl rfl
        (fun w₁ w₂ => psiInv2_add A X M _ w₁ w₂)
        (fun w₁ w₂ => by
          rw [psiInv2_add, psiInv2_add]
          exact acm_four (tensAAcm _ _) _ _ _ _)
        (fun x t => by
          rw [psiInv2_pure, psiInv2_pure, psiInv2_pure]
          exact tensA_hom_ext (tensAAcm _ _)
            (psiInv1 A X M (vecAdd R φ₁ φ₂) x)
            (fun v => tensAAdd (psiInv1 A X M φ₁ x v) (psiInv1 A X M φ₂ x v))
            rfl rfl
            (fun v₁ v₂ => psiInv1_add A X M _ x v₁ v₂)
            (fun v₁ v₂ => by
              rw [psiInv1_add, psiInv1_add]
              exact acm_four (tensAAcm _ _) _ _ _ _)
            (fun ψ m => by
              rw [psiInv1_pure, psiInv1_pure, psiInv1_pure]
              have h1 : outerProd R (vecAdd R φ₁ φ₂) ψ =
                  fun i j => R.add (outerProd R φ₁ ψ i j) (outerProd R φ₂ ψ i j) := by
                funext i j; exact r_add_mul R (φ₁ i) (φ₂ i) (ψ j)
              rw [h1]
              have h2 : nuAePure (A := A) (X := X)
                  (fun i j => R.add (outerProd R φ₁ ψ i j) (outerProd R φ₂ ψ i j)) x =
                  nuAeAdd (nuAePure (outerProd R φ₁ ψ) x) (nuAePure (outerProd R φ₂ ψ) x) :=
                Quot.sound (NuAeRel.add_left _ _ _)
              rw [h2]
              exact tensAPure_add_left (N := (nuAeRightMod A X).toRightAct) (M := M.inst.toLeftAct)
                (nuAePure (outerProd R φ₁ ψ) x) (nuAePure (outerProd R φ₂ ψ) x) m) t) u)
    (fun φ u₁ u₂ => psiInv2_add A X M φ u₁ u₂)
    (fun u =>
      tensA_hom_ext (tensAAcm _ _)
        (psiInv2 A X M (fun _ => R.zero)) (fun _ => (tensAAcm _ _).zero)
        rfl rfl (fun w₁ w₂ => psiInv2_add A X M _ w₁ w₂)
        (fun _ _ => ((tensAAcm _ _).zero_add _).symm)
        (fun x t => by
          rw [psiInv2_pure]
          exact tensA_hom_ext (tensAAcm _ _)
            (psiInv1 A X M (fun _ => R.zero) x) (fun _ => (tensAAcm _ _).zero)
            rfl rfl (fun v₁ v₂ => psiInv1_add A X M _ x v₁ v₂)
            (fun _ _ => ((tensAAcm _ _).zero_add _).symm)
            (fun ψ m => by
              rw [psiInv1_pure]
              have h1 : outerProd R (fun _ => R.zero) ψ = fun _ _ => R.zero := by
                funext i j; exact r_zero_mul R (ψ j)
              rw [h1]
              have h2 : nuAePure (A := A) (X := X) (fun _ _ => R.zero) x = (nuAeAcm A X).zero :=
                Quot.sound (NuAeRel.zero_left _)
              rw [h2]
              exact Quot.sound (TensARel.zero_left _)) t) u)
    (fun _ => rfl)
    (fun φ a u =>
      tensA_hom_ext (tensAAcm _ _)
        (psiInv2 A X M (daRightAct A φ a))
        (fun w => psiInv2 A X M φ ((bimodTensMod A X ⟨_, nuAMod A M⟩).lsmul a w))
        rfl rfl
        (fun w₁ w₂ => psiInv2_add A X M _ w₁ w₂)
        (fun w₁ w₂ => by
          change psiInv2 A X M φ (bimodTensLsmul A X ⟨_, nuAMod A M⟩ a (tensAAdd w₁ w₂)) = _
          rw [bimodTensLsmul_add, psiInv2_add]; rfl)
        (fun x t => by
          change psiInv2 A X M (daRightAct A φ a) (tensAPure x t) =
            psiInv2 A X M φ (bimodTensLsmul A X ⟨_, nuAMod A M⟩ a (tensAPure x t))
          rw [bimodTensLsmul_pure, psiInv2_pure, psiInv2_pure]
          exact tensA_hom_ext (tensAAcm _ _)
            (psiInv1 A X M (daRightAct A φ a) x)
            (psiInv1 A X M φ (X.lsmul a x))
            rfl rfl
            (fun v₁ v₂ => psiInv1_add A X M _ _ v₁ v₂)
            (fun v₁ v₂ => psiInv1_add A X M _ _ v₁ v₂)
            (fun ψ m => by
              rw [psiInv1_pure, psiInv1_pure]
              have h1 : outerProd R (daRightAct A φ a) ψ = daeRightAct A (outerProd R φ ψ) a A.one := by
                rw [daeRightAct_outerProd, daLeftAct_one]
              rw [h1]
              have h2 : nuAePure (A := A) (X := X) (daeRightAct A (outerProd R φ ψ) a A.one) x =
                  nuAePure (outerProd R φ ψ) (X.lsmul a (X.rsmul x A.one)) :=
                Quot.sound (NuAeRel.act_bal _ _ _ _)
              rw [h2, X.rsmul_one]) t) u)

private lemma psiInv_add {R : CommRingData} {d : Nat} (A : FinFreeAlg R d) (X : Bimod A)
    (M : LeftMod A) (u v : TensA (daRightActData A) (bimodTensMod A X ⟨_, nuAMod A M⟩).toLeftAct) :
    psiInv A X M (tensAAdd u v) = tensAAdd (psiInv A X M u) (psiInv A X M v) :=
  tensALift_add _ _ _ _ _ _ _ u v

private lemma psiInv_pure {R : CommRingData} {d : Nat} (A : FinFreeAlg R d) (X : Bimod A)
    (M : LeftMod A) (φ : Fin d → R.Carrier) (u : TensA X.toRightAct (nuAMod A M).toLeftAct) :
    psiInv A X M (tensAPure φ u) = psiInv2 A X M φ u :=
  tensALift_pure _ _ _ _ _ _ _ φ u

private lemma psiInv_left_inv {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (X : Bimod A) (M : LeftMod A) :
    ∀ z, psiInv A X M (psi A X M z) = z := by
  refine tensA_hom_ext (tensAAcm _ _) (fun z => psiInv A X M (psi A X M z)) id rfl rfl
    (fun u v => by rw [psi_add, psiInv_add]; rfl)
    (fun _ _ => rfl) (fun t m => ?_)
  rw [psi_pure]; change psiInv A X M (psiInner A X M m t) = tensAPure t m
  exact nuAe_hom_ext (tensAAcm _ _)
    (fun u => psiInv A X M (psiInner A X M m u)) (fun u => tensAPure u m)
    rfl (Quot.sound (TensARel.zero_left m))
    (fun u v => by rw [psiInner_add, psiInv_add]; rfl)
    (fun u v => Quot.sound (TensARel.add_left u v m))
    (fun Λ x => by
      rw [psiInner_pure]
      simp only [psiPure]
      rw [acm_map_finSum (tensAAcm _ _) (tensAAcm _ _) (psiInv A X M) rfl
        (fun u v => psiInv_add A X M u v)]
      have hinner : ∀ i : Fin d,
          psiInv A X M (acmFinSum (tensAAcm _ _) (fun j =>
            tensAPure (N := daRightActData A) (M := (bimodTensMod A X ⟨_, nuAMod A M⟩).toLeftAct)
              (vecSmul R (Λ i j) (stdBasis R d i))
              (tensAPure x (tensAPure (stdBasis R d j) m)))) =
          acmFinSum (tensAAcm _ _) (fun j =>
            tensAPure (N := (nuAeRightMod A X).toRightAct) (M := M.inst.toLeftAct)
              (nuAePure (outerProd R (vecSmul R (Λ i j) (stdBasis R d i)) (stdBasis R d j)) x) m) := by
        intro i
        rw [acm_map_finSum (tensAAcm _ _) (tensAAcm _ _) (psiInv A X M) rfl
          (fun u v => psiInv_add A X M u v)]
        exact acmFinSum_congr _ (fun j => by
          rw [psiInv_pure, psiInv2_pure, psiInv1_pure])
      rw [acmFinSum_congr _ hinner]
      rw [acmFinSum_congr _ (fun i =>
        (tensAPure_finSum_left (nuAeAcm A X) rfl rfl _ m).symm)]
      rw [← tensAPure_finSum_left (nuAeAcm A X) rfl rfl _ m]
      rw [acmFinSum_congr _ (fun i => (nuAePure_matFinSum _ x).symm),
        ← nuAePure_matFinSum _ x, ← mat_eq_sum_outerProd R Λ]) t

private lemma psiInv_right_inv {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (X : Bimod A) (M : LeftMod A) :
    ∀ w, psi A X M (psiInv A X M w) = w := by
  refine tensA_hom_ext (tensAAcm _ _) (fun w => psi A X M (psiInv A X M w)) id rfl rfl
    (fun u v => by rw [psiInv_add, psi_add]; rfl)
    (fun _ _ => rfl) (fun φ u => ?_)
  rw [psiInv_pure]; change psi A X M (psiInv2 A X M φ u) = tensAPure φ u
  exact tensA_hom_ext (tensAAcm _ _)
    (fun v => psi A X M (psiInv2 A X M φ v)) (fun v => tensAPure φ v)
    rfl (Quot.sound (TensARel.zero_right φ))
    (fun v₁ v₂ => by rw [psiInv2_add, psi_add]; rfl)
    (fun v₁ v₂ => Quot.sound (TensARel.add_right φ v₁ v₂))
    (fun x t => by
      rw [psiInv2_pure]
      exact tensA_hom_ext (tensAAcm _ _)
        (fun s => psi A X M (psiInv1 A X M φ x s))
        (fun s => tensAPure φ (tensAPure x s))
        rfl (by
          have h1 : tensAPure (N := X.toRightAct) (M := (nuAMod A M).toLeftAct) x
              (tensAAcm (daRightActData A) M.inst.toLeftAct).zero = (tensAAcm _ _).zero :=
            Quot.sound (TensARel.zero_right _)
          rw [h1]
          exact Quot.sound (TensARel.zero_right φ))
        (fun s₁ s₂ => by rw [psiInv1_add, psi_add]; rfl)
        (fun s₁ s₂ => by
          have h1 : tensAPure (N := X.toRightAct) (M := (nuAMod A M).toLeftAct) x (tensAAdd s₁ s₂) =
              tensAAdd (tensAPure x s₁) (tensAPure x s₂) :=
            Quot.sound (TensARel.add_right _ _ _)
          rw [h1]
          exact tensAPure_add_right (N := daRightActData A)
            (M := (bimodTensMod A X ⟨_, nuAMod A M⟩).toLeftAct) φ (tensAPure x s₁) (tensAPure x s₂))
        (fun ψ m => by
          rw [psiInv1_pure, psi_pure, psiInner_pure]
          simp only [psiPure, outerProd]
          have hstep : ∀ i j,
              tensAPure (N := daRightActData A) (M := (bimodTensMod A X ⟨_, nuAMod A M⟩).toLeftAct)
                (vecSmul R (R.mul (φ i) (ψ j)) (stdBasis R d i))
                (tensAPure x (tensAPure (stdBasis R d j) m)) =
              tensAPure (vecSmul R (φ i) (stdBasis R d i))
                (tensAPure x (tensAPure (vecSmul R (ψ j) (stdBasis R d j)) m)) := by
            intro i j
            rw [R.mul_comm (φ i) (ψ j), vecSmul_mul, tensAPure_rsmul_slide]
          rw [acmFinSum_congr _ (fun i => acmFinSum_congr _ (fun j => hstep i j))]
          rw [acmFinSum_congr _ (fun i => by
            rw [← tensAPure_finSum_right (tensAAcm _ _) rfl rfl,
              ← tensAPure_finSum_right (tensAAcm _ _) rfl rfl,
              ← tensAPure_vecFinSum_left, ← vec_eq_sum_stdBasis R ψ])]
          rw [← tensAPure_vecFinSum_left, ← vec_eq_sum_stdBasis R φ]) t) u

private lemma psiInv_map_lsmul {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (X : Bimod A) (M : LeftMod A) (a : Fin d → R.Carrier) :
    ∀ w, psiInv A X M ((nuAMod A ⟨_, bimodTensMod A X ⟨_, nuAMod A M⟩⟩).lsmul a w) =
      (nuAeTensMod A X M).lsmul a (psiInv A X M w) := by
  refine tensA_hom_ext (tensAAcm _ _)
    (fun w => psiInv A X M ((nuAMod A ⟨_, bimodTensMod A X ⟨_, nuAMod A M⟩⟩).lsmul a w))
    (fun w => (nuAeTensMod A X M).lsmul a (psiInv A X M w))
    rfl rfl
    (fun u v => by
      change psiInv A X M (nuALsmul A _ a (tensAAdd u v)) = _
      rw [nuALsmul_add, psiInv_add]; rfl)
    (fun u v => by
      change nuAeTensLsmul A X M a (psiInv A X M (tensAAdd u v)) = _
      rw [psiInv_add, nuAeTensLsmul_add]; rfl)
    (fun φ u => ?_)
  change psiInv A X M (nuALsmul A _ a (tensAPure φ u)) =
    nuAeTensLsmul A X M a (psiInv A X M (tensAPure φ u))
  rw [nuALsmul_pure, psiInv_pure, psiInv_pure]
  exact tensA_hom_ext (tensAAcm _ _)
    (psiInv2 A X M (daLeftAct A a φ))
    (fun v => nuAeTensLsmul A X M a (psiInv2 A X M φ v))
    rfl rfl
    (fun v₁ v₂ => psiInv2_add A X M _ v₁ v₂)
    (fun v₁ v₂ => by rw [psiInv2_add, nuAeTensLsmul_add]; rfl)
    (fun x t => by
      rw [psiInv2_pure, psiInv2_pure]
      exact tensA_hom_ext (tensAAcm _ _)
        (psiInv1 A X M (daLeftAct A a φ) x)
        (fun s => nuAeTensLsmul A X M a (psiInv1 A X M φ x s))
        rfl rfl
        (fun s₁ s₂ => psiInv1_add A X M _ x s₁ s₂)
        (fun s₁ s₂ => by rw [psiInv1_add, nuAeTensLsmul_add]; rfl)
        (fun ψ m => by
          rw [psiInv1_pure, psiInv1_pure, nuAeTensLsmul_pure, nuAeAct_pure,
            daeLeftAct_outerProd, daRightAct_one]) t) u

private def psiIso {R : CommRingData} {d : Nat} (A : FinFreeAlg R d) (X : Bimod A) (M : LeftMod A) :
    LeftActIso (nuAeTensMod A X M).toLeftAct
      (nuAMod A ⟨_, bimodTensMod A X ⟨_, nuAMod A M⟩⟩).toLeftAct where
  toFun := psi A X M
  invFun := psiInv A X M
  left_inv := psiInv_left_inv A X M
  right_inv := psiInv_right_inv A X M
  map_add := fun x y => tensALift_add _ _ _ _ _ _ _ x y
  map_lsmul := fun a z => by
    calc
      psi A X M ((nuAeTensMod A X M).lsmul a z)
          = psi A X M ((nuAeTensMod A X M).lsmul a (psiInv A X M (psi A X M z))) := by
            rw [psiInv_left_inv]
      _ = psi A X M (psiInv A X M
            ((nuAMod A ⟨_, bimodTensMod A X ⟨_, nuAMod A M⟩⟩).lsmul a (psi A X M z))) := by
            rw [psiInv_map_lsmul]
      _ = (nuAMod A ⟨_, bimodTensMod A X ⟨_, nuAMod A M⟩⟩).lsmul a (psi A X M z) :=
            psiInv_right_inv A X M _

/-! ### Section 7: Functoriality and additivity of `ν_A` -/

private def isoTrans {R : CommRingData} {d : Nat} {α β γ : Type}
    {M : LeftAct R d α} {N : LeftAct R d β} {K : LeftAct R d γ}
    (e₁ : LeftActIso M N) (e₂ : LeftActIso N K) : LeftActIso M K where
  toFun x := e₂.toFun (e₁.toFun x)
  invFun z := e₁.invFun (e₂.invFun z)
  left_inv x := by rw [e₂.left_inv, e₁.left_inv]
  right_inv z := by rw [e₁.right_inv, e₂.right_inv]
  map_add x y := by rw [e₁.map_add, e₂.map_add]
  map_lsmul a x := by rw [e₁.map_lsmul, e₂.map_lsmul]

private lemma iso_map_zero {R : CommRingData} {d : Nat} {A : FinFreeAlg R d}
    {M N : LeftMod A} (e : LeftActIso M.inst.toLeftAct N.inst.toLeftAct) :
    e.toFun M.inst.zero = N.inst.zero := by
  have h1 := e.map_lsmul (fun _ => R.zero) M.inst.zero
  rw [M.inst.zero_lsmul, N.inst.zero_lsmul] at h1
  exact h1

private lemma iso_inv_add {R : CommRingData} {d : Nat} {α β : Type}
    {M : LeftAct R d α} {N : LeftAct R d β} (e : LeftActIso M N) (x y : β) :
    e.invFun (N.add x y) = M.add (e.invFun x) (e.invFun y) := by
  calc
    e.invFun (N.add x y) = e.invFun (N.add (e.toFun (e.invFun x)) (e.toFun (e.invFun y))) := by
      rw [e.right_inv, e.right_inv]
    _ = e.invFun (e.toFun (M.add (e.invFun x) (e.invFun y))) := by rw [e.map_add]
    _ = M.add (e.invFun x) (e.invFun y) := e.left_inv _

private lemma iso_inv_lsmul {R : CommRingData} {d : Nat} {α β : Type}
    {M : LeftAct R d α} {N : LeftAct R d β} (e : LeftActIso M N) (a : Fin d → R.Carrier) (y : β) :
    e.invFun (N.lsmul a y) = M.lsmul a (e.invFun y) := by
  calc
    e.invFun (N.lsmul a y) = e.invFun (N.lsmul a (e.toFun (e.invFun y))) := by rw [e.right_inv]
    _ = e.invFun (e.toFun (M.lsmul a (e.invFun y))) := by rw [e.map_lsmul]
    _ = M.lsmul a (e.invFun y) := e.left_inv _

private def directSumMod {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (Y P : LeftMod A) : LeftModOn A (Y.Carrier × P.Carrier) where
  zero := (Y.inst.zero, P.inst.zero)
  add p q := (Y.inst.add p.1 q.1, P.inst.add p.2 q.2)
  lsmul a p := (Y.inst.lsmul a p.1, P.inst.lsmul a p.2)
  add_assoc _ _ _ := Prod.ext (Y.inst.add_assoc _ _ _) (P.inst.add_assoc _ _ _)
  zero_add _ := Prod.ext (Y.inst.zero_add _) (P.inst.zero_add _)
  add_comm _ _ := Prod.ext (Y.inst.add_comm _ _) (P.inst.add_comm _ _)
  lsmul_add _ _ _ := Prod.ext (Y.inst.lsmul_add _ _ _) (P.inst.lsmul_add _ _ _)
  add_lsmul _ _ _ := Prod.ext (Y.inst.add_lsmul _ _ _) (P.inst.add_lsmul _ _ _)
  lsmul_zero _ := Prod.ext (Y.inst.lsmul_zero _) (P.inst.lsmul_zero _)
  zero_lsmul _ := Prod.ext (Y.inst.zero_lsmul _) (P.inst.zero_lsmul _)
  lsmul_mul _ _ _ := Prod.ext (Y.inst.lsmul_mul _ _ _) (P.inst.lsmul_mul _ _ _)
  one_lsmul _ := Prod.ext (Y.inst.one_lsmul _) (P.inst.one_lsmul _)

private def nuAMapIso {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    {M N : LeftMod A} (e : LeftActIso M.inst.toLeftAct N.inst.toLeftAct) :
    LeftActIso (nuAMod A M).toLeftAct (nuAMod A N).toLeftAct := by
  let fwd : TensA (daRightActData A) M.inst.toLeftAct → TensA (daRightActData A) N.inst.toLeftAct :=
    tensALift (tensAAcm _ _) (fun φ m => tensAPure φ (e.toFun m))
      (fun φ₁ φ₂ m => Quot.sound (TensARel.add_left _ _ _))
      (fun φ m₁ m₂ => by rw [e.map_add]; exact Quot.sound (TensARel.add_right _ _ _))
      (fun m => Quot.sound (TensARel.zero_left _))
      (fun φ => by rw [iso_map_zero e]; exact Quot.sound (TensARel.zero_right _))
      (fun φ a m => by rw [e.map_lsmul]; exact Quot.sound (TensARel.act_bal _ _ _))
  let bwd : TensA (daRightActData A) N.inst.toLeftAct → TensA (daRightActData A) M.inst.toLeftAct :=
    tensALift (tensAAcm _ _) (fun φ n => tensAPure φ (e.invFun n))
      (fun φ₁ φ₂ n => Quot.sound (TensARel.add_left _ _ _))
      (fun φ n₁ n₂ => by rw [iso_inv_add e]; exact Quot.sound (TensARel.add_right _ _ _))
      (fun n => Quot.sound (TensARel.zero_left _))
      (fun φ => by
        have h0 : e.invFun N.inst.zero = M.inst.zero := by
          rw [← iso_map_zero e, e.left_inv]
        rw [h0]; exact Quot.sound (TensARel.zero_right _))
      (fun φ a n => by rw [iso_inv_lsmul e]; exact Quot.sound (TensARel.act_bal _ _ _))
  have hfwd_add : ∀ x y, fwd (tensAAdd x y) = tensAAdd (fwd x) (fwd y) :=
    fun x y => tensALift_add _ _ _ _ _ _ _ x y
  have hfwd_pure : ∀ φ m, fwd (tensAPure φ m) = tensAPure φ (e.toFun m) :=
    fun φ m => tensALift_pure _ _ _ _ _ _ _ φ m
  have hbwd_add : ∀ x y, bwd (tensAAdd x y) = tensAAdd (bwd x) (bwd y) :=
    fun x y => tensALift_add _ _ _ _ _ _ _ x y
  have hbwd_pure : ∀ φ n, bwd (tensAPure φ n) = tensAPure φ (e.invFun n) :=
    fun φ n => tensALift_pure _ _ _ _ _ _ _ φ n
  exact
    { toFun := fwd
      invFun := bwd
      left_inv := tensA_hom_ext (tensAAcm _ _) (fun x => bwd (fwd x)) id rfl rfl
        (fun x y => by rw [hfwd_add, hbwd_add]; rfl) (fun _ _ => rfl)
        (fun φ m => by dsimp only [id]; rw [hfwd_pure, hbwd_pure, e.left_inv])
      right_inv := tensA_hom_ext (tensAAcm _ _) (fun y => fwd (bwd y)) id rfl rfl
        (fun x y => by rw [hbwd_add, hfwd_add]; rfl) (fun _ _ => rfl)
        (fun φ n => by dsimp only [id]; rw [hbwd_pure, hfwd_pure, e.right_inv])
      map_add := hfwd_add
      map_lsmul := fun a => tensA_hom_ext (tensAAcm _ _)
        (fun x => fwd ((nuAMod A M).lsmul a x))
        (fun x => (nuAMod A N).lsmul a (fwd x))
        rfl rfl
        (fun x y => by
          change fwd (nuALsmul A M a (tensAAdd x y)) = _
          rw [nuALsmul_add, hfwd_add]; rfl)
        (fun x y => by
          change nuALsmul A N a (fwd (tensAAdd x y)) = _
          rw [hfwd_add, nuALsmul_add]; rfl)
        (fun φ m => by
          change fwd (nuALsmul A M a (tensAPure φ m)) = nuALsmul A N a (fwd (tensAPure φ m))
          rw [nuALsmul_pure, hfwd_pure, hfwd_pure, nuALsmul_pure]) }

private def nuADirectSumIso {R : CommRingData} {d : Nat} (A : FinFreeAlg R d) (Y P : LeftMod A) :
    LeftActIso (nuAMod A ⟨_, directSumMod A Y P⟩).toLeftAct
      (DirectSumAct (nuAMod A Y).toLeftAct (nuAMod A P).toLeftAct) := by
  let pairAcm : AddCommMon (TensA (daRightActData A) Y.inst.toLeftAct ×
      TensA (daRightActData A) P.inst.toLeftAct) :=
    { zero := ((tensAAcm _ _).zero, (tensAAcm _ _).zero)
      add := fun p q => (tensAAdd p.1 q.1, tensAAdd p.2 q.2)
      add_assoc := fun p q r => Prod.ext ((tensAAcm _ _).add_assoc _ _ _) ((tensAAcm _ _).add_assoc _ _ _)
      zero_add := fun p => Prod.ext ((tensAAcm _ _).zero_add _) ((tensAAcm _ _).zero_add _)
      add_comm := fun p q => Prod.ext ((tensAAcm _ _).add_comm _ _) ((tensAAcm _ _).add_comm _ _) }
  let fwd : TensA (daRightActData A) (directSumMod A Y P).toLeftAct →
      TensA (daRightActData A) Y.inst.toLeftAct × TensA (daRightActData A) P.inst.toLeftAct :=
    tensALift pairAcm (fun φ yp => (tensAPure φ yp.1, tensAPure φ yp.2))
      (fun φ₁ φ₂ yp => Prod.ext (Quot.sound (TensARel.add_left _ _ _)) (Quot.sound (TensARel.add_left _ _ _)))
      (fun φ yp₁ yp₂ => Prod.ext (Quot.sound (TensARel.add_right _ _ _)) (Quot.sound (TensARel.add_right _ _ _)))
      (fun yp => Prod.ext (Quot.sound (TensARel.zero_left _)) (Quot.sound (TensARel.zero_left _)))
      (fun φ => Prod.ext (Quot.sound (TensARel.zero_right _)) (Quot.sound (TensARel.zero_right _)))
      (fun φ a yp => Prod.ext (Quot.sound (TensARel.act_bal _ _ _)) (Quot.sound (TensARel.act_bal _ _ _)))
  let inl : TensA (daRightActData A) Y.inst.toLeftAct →
      TensA (daRightActData A) (directSumMod A Y P).toLeftAct :=
    tensALift (tensAAcm _ _) (fun φ y => tensAPure φ (y, P.inst.zero))
      (fun φ₁ φ₂ y => Quot.sound (TensARel.add_left _ _ _))
      (fun φ y₁ y₂ => by
        have h : (Y.inst.add y₁ y₂, P.inst.zero) =
            (directSumMod A Y P).add (y₁, P.inst.zero) (y₂, P.inst.zero) :=
          Prod.ext rfl (P.inst.zero_add _).symm
        rw [h]; exact Quot.sound (TensARel.add_right _ _ _))
      (fun y => Quot.sound (TensARel.zero_left _))
      (fun φ => Quot.sound (TensARel.zero_right _))
      (fun φ a y => by
        have h : (Y.inst.lsmul a y, P.inst.zero) = (directSumMod A Y P).lsmul a (y, P.inst.zero) :=
          Prod.ext rfl (P.inst.lsmul_zero a).symm
        rw [h]; exact Quot.sound (TensARel.act_bal _ _ _))
  let inr : TensA (daRightActData A) P.inst.toLeftAct →
      TensA (daRightActData A) (directSumMod A Y P).toLeftAct :=
    tensALift (tensAAcm _ _) (fun φ p => tensAPure φ (Y.inst.zero, p))
      (fun φ₁ φ₂ p => Quot.sound (TensARel.add_left _ _ _))
      (fun φ p₁ p₂ => by
        have h : (Y.inst.zero, P.inst.add p₁ p₂) =
            (directSumMod A Y P).add (Y.inst.zero, p₁) (Y.inst.zero, p₂) :=
          Prod.ext (Y.inst.zero_add _).symm rfl
        rw [h]; exact Quot.sound (TensARel.add_right _ _ _))
      (fun p => Quot.sound (TensARel.zero_left _))
      (fun φ => Quot.sound (TensARel.zero_right _))
      (fun φ a p => by
        have h : (Y.inst.zero, P.inst.lsmul a p) = (directSumMod A Y P).lsmul a (Y.inst.zero, p) :=
          Prod.ext (Y.inst.lsmul_zero a).symm rfl
        rw [h]; exact Quot.sound (TensARel.act_bal _ _ _))
  let bwd : TensA (daRightActData A) Y.inst.toLeftAct × TensA (daRightActData A) P.inst.toLeftAct →
      TensA (daRightActData A) (directSumMod A Y P).toLeftAct :=
    fun uv => tensAAdd (inl uv.1) (inr uv.2)
  have hfwd_add : ∀ x y, fwd (tensAAdd x y) = pairAcm.add (fwd x) (fwd y) :=
    fun x y => tensALift_add _ _ _ _ _ _ _ x y
  have hfwd_pure : ∀ φ yp, fwd (tensAPure φ yp) = (tensAPure φ yp.1, tensAPure φ yp.2) :=
    fun φ yp => tensALift_pure _ _ _ _ _ _ _ φ yp
  have hinl_add : ∀ u₁ u₂, inl (tensAAdd u₁ u₂) = tensAAdd (inl u₁) (inl u₂) :=
    fun u₁ u₂ => tensALift_add _ _ _ _ _ _ _ u₁ u₂
  have hinl_pure : ∀ φ y, inl (tensAPure φ y) = tensAPure φ (y, P.inst.zero) :=
    fun φ y => tensALift_pure _ _ _ _ _ _ _ φ y
  have hinr_add : ∀ v₁ v₂, inr (tensAAdd v₁ v₂) = tensAAdd (inr v₁) (inr v₂) :=
    fun v₁ v₂ => tensALift_add _ _ _ _ _ _ _ v₁ v₂
  have hinr_pure : ∀ φ p, inr (tensAPure φ p) = tensAPure φ (Y.inst.zero, p) :=
    fun φ p => tensALift_pure _ _ _ _ _ _ _ φ p
  exact
    { toFun := fwd
      invFun := bwd
      left_inv := tensA_hom_ext (tensAAcm _ _) (fun x => bwd (fwd x)) id rfl rfl
        (fun x y => by
          dsimp only [bwd]
          rw [hfwd_add]
          change tensAAdd (inl (tensAAdd (fwd x).1 (fwd y).1)) (inr (tensAAdd (fwd x).2 (fwd y).2)) = _
          rw [hinl_add, hinr_add]
          exact acm_four (tensAAcm _ _) _ _ _ _)
        (fun _ _ => rfl)
        (fun φ yp => by
          dsimp only [bwd, id]
          rw [hfwd_pure, hinl_pure, hinr_pure]
          have h1 : yp = (directSumMod A Y P).add (yp.1, P.inst.zero) (Y.inst.zero, yp.2) := by
            rcases yp with ⟨y, p⟩
            have hy : Y.inst.add y Y.inst.zero = y := by rw [Y.inst.add_comm, Y.inst.zero_add]
            exact Prod.ext hy.symm (P.inst.zero_add p).symm
          exact (Quot.sound (TensARel.add_right φ (yp.1, P.inst.zero) (Y.inst.zero, yp.2))).symm.trans
            (congrArg (tensAPure φ) h1.symm))
      right_inv := fun ⟨u, v⟩ => by
        dsimp only [bwd]
        rw [hfwd_add]
        have hu : fwd (inl u) = (u, (tensAAcm _ _).zero) :=
          tensA_hom_ext pairAcm (fun z => fwd (inl z)) (fun z => (z, (tensAAcm _ _).zero))
            rfl rfl
            (fun z₁ z₂ => by rw [hinl_add, hfwd_add])
            (fun z₁ z₂ => Prod.ext rfl ((tensAAcm _ _).zero_add _).symm)
            (fun φ y => by
              rw [hinl_pure, hfwd_pure]
              exact Prod.ext rfl (Quot.sound (TensARel.zero_right _))) u
        have hv : fwd (inr v) = ((tensAAcm _ _).zero, v) :=
          tensA_hom_ext pairAcm (fun z => fwd (inr z)) (fun z => ((tensAAcm _ _).zero, z))
            rfl rfl
            (fun z₁ z₂ => by rw [hinr_add, hfwd_add])
            (fun z₁ z₂ => Prod.ext ((tensAAcm _ _).zero_add _).symm rfl)
            (fun φ p => by
              rw [hinr_pure, hfwd_pure]
              exact Prod.ext (Quot.sound (TensARel.zero_right _)) rfl) v
        rw [hu, hv]
        exact Prod.ext
          (by change (tensAAcm _ _).add u (tensAAcm _ _).zero = u
              rw [(tensAAcm _ _).add_comm, (tensAAcm _ _).zero_add])
          ((tensAAcm _ _).zero_add _)
      map_add := hfwd_add
      map_lsmul := fun a => tensA_hom_ext pairAcm
        (fun x => fwd ((nuAMod A ⟨_, directSumMod A Y P⟩).lsmul a x))
        (fun x => (DirectSumAct (nuAMod A Y).toLeftAct (nuAMod A P).toLeftAct).lsmul a (fwd x))
        rfl rfl
        (fun x y => by
          change fwd (nuALsmul A _ a (tensAAdd x y)) = _
          rw [nuALsmul_add, hfwd_add]; rfl)
        (fun x y => by
          change (nuALsmul A Y a (fwd (tensAAdd x y)).1, nuALsmul A P a (fwd (tensAAdd x y)).2) = _
          rw [hfwd_add]
          exact Prod.ext (nuALsmul_add A Y a _ _) (nuALsmul_add A P a _ _))
        (fun φ yp => by
          change fwd (nuALsmul A _ a (tensAPure φ yp)) =
            (nuALsmul A Y a (fwd (tensAPure φ yp)).1, nuALsmul A P a (fwd (tensAPure φ yp)).2)
          rw [nuALsmul_pure, hfwd_pure, hfwd_pure, nuALsmul_pure, nuALsmul_pure]) }

/-! ### Section 8: Concrete 4-dimensional non-symmetric Frobenius `F_2`-algebra witness -/

private abbrev f2Ring : CommRingData where
  Carrier := Bool
  zero := false
  one := true
  add := xor
  neg := id
  mul := and
  add_assoc := by decide
  zero_add := by decide
  add_comm := by decide
  add_neg := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_comm := by decide
  mul_add := by decide

private def twoCycleMul (a b : Fin 4 → Bool) : Fin 4 → Bool
  | ⟨0, _⟩ => a ⟨0, by decide⟩ && b ⟨0, by decide⟩
  | ⟨1, _⟩ => a ⟨1, by decide⟩ && b ⟨1, by decide⟩
  | ⟨2, _⟩ => xor (a ⟨1, by decide⟩ && b ⟨2, by decide⟩) (a ⟨2, by decide⟩ && b ⟨0, by decide⟩)
  | ⟨3, _⟩ => xor (a ⟨0, by decide⟩ && b ⟨3, by decide⟩) (a ⟨3, by decide⟩ && b ⟨1, by decide⟩)

private def twoCycleOne : Fin 4 → Bool
  | ⟨0, _⟩ => true
  | ⟨1, _⟩ => true
  | ⟨2, _⟩ => false
  | ⟨3, _⟩ => false

private lemma bool_assoc2 (a1 a2 b0 b1 b2 c0 c2 : Bool) :
    xor ((a1 && b1) && c2) (xor (a1 && b2) (a2 && b0) && c0) =
      xor (a1 && xor (b1 && c2) (b2 && c0)) (a2 && (b0 && c0)) := by
  cases a1 <;> cases a2 <;> cases b0 <;> cases b1 <;> cases b2 <;> cases c0 <;> cases c2 <;> rfl

private lemma bool_mul_add2 (a1 a2 b0 b2 c0 c2 : Bool) :
    xor (a1 && xor b2 c2) (a2 && xor b0 c0) =
      xor (xor (a1 && b2) (a2 && b0)) (xor (a1 && c2) (a2 && c0)) := by
  cases a1 <;> cases a2 <;> cases b0 <;> cases b2 <;> cases c0 <;> cases c2 <;> rfl

private lemma bool_smul2 (r a1 a2 b0 b2 : Bool) :
    xor (a1 && (r && b2)) (a2 && (r && b0)) = (r && xor (a1 && b2) (a2 && b0)) := by
  cases r <;> cases a1 <;> cases a2 <;> cases b0 <;> cases b2 <;> rfl

private lemma bool_smul2' (r a1 a2 b0 b2 : Bool) :
    xor ((r && a1) && b2) ((r && a2) && b0) = (r && xor (a1 && b2) (a2 && b0)) := by
  cases r <;> cases a1 <;> cases a2 <;> cases b0 <;> cases b2 <;> rfl

private def twoCycleAlg : FinFreeAlg f2Ring 4 where
  one := twoCycleOne
  mul := twoCycleMul
  mul_assoc := fun a b c => by
    funext i
    match i with
    | ⟨0, _⟩ => exact Bool.and_assoc _ _ _
    | ⟨1, _⟩ => exact Bool.and_assoc _ _ _
    | ⟨2, _⟩ => exact bool_assoc2 _ _ _ _ _ _ _
    | ⟨3, _⟩ => exact bool_assoc2 _ _ _ _ _ _ _
  one_mul := fun a => by
    funext i
    match i with
    | ⟨0, _⟩ => exact Bool.true_and _
    | ⟨1, _⟩ => exact Bool.true_and _
    | ⟨2, _⟩ =>
      change xor (true && a ⟨2, by decide⟩) (false && a ⟨0, by decide⟩) = a ⟨2, by decide⟩
      cases a ⟨2, by decide⟩ <;> rfl
    | ⟨3, _⟩ =>
      change xor (true && a ⟨3, by decide⟩) (false && a ⟨1, by decide⟩) = a ⟨3, by decide⟩
      cases a ⟨3, by decide⟩ <;> rfl
  mul_one := fun a => by
    funext i
    match i with
    | ⟨0, _⟩ => exact Bool.and_true _
    | ⟨1, _⟩ => exact Bool.and_true _
    | ⟨2, _⟩ =>
      change xor (a ⟨1, by decide⟩ && false) (a ⟨2, by decide⟩ && true) = a ⟨2, by decide⟩
      cases a ⟨1, by decide⟩ <;> cases a ⟨2, by decide⟩ <;> rfl
    | ⟨3, _⟩ =>
      change xor (a ⟨0, by decide⟩ && false) (a ⟨3, by decide⟩ && true) = a ⟨3, by decide⟩
      cases a ⟨0, by decide⟩ <;> cases a ⟨3, by decide⟩ <;> rfl
  mul_add := fun a b c => by
    funext i
    match i with
    | ⟨0, _⟩ => exact f2Ring.mul_add _ _ _
    | ⟨1, _⟩ => exact f2Ring.mul_add _ _ _
    | ⟨2, _⟩ => exact bool_mul_add2 _ _ _ _ _ _
    | ⟨3, _⟩ => exact bool_mul_add2 _ _ _ _ _ _
  add_mul := fun a b c => by
    funext i
    match i with
    | ⟨0, _⟩ => exact r_add_mul f2Ring _ _ _
    | ⟨1, _⟩ => exact r_add_mul f2Ring _ _ _
    | ⟨2, _⟩ =>
      change xor (xor (a ⟨1, by decide⟩) (b ⟨1, by decide⟩) && c ⟨2, by decide⟩)
          (xor (a ⟨2, by decide⟩) (b ⟨2, by decide⟩) && c ⟨0, by decide⟩) =
        xor (xor (a ⟨1, by decide⟩ && c ⟨2, by decide⟩) (a ⟨2, by decide⟩ && c ⟨0, by decide⟩))
          (xor (b ⟨1, by decide⟩ && c ⟨2, by decide⟩) (b ⟨2, by decide⟩ && c ⟨0, by decide⟩))
      cases a ⟨1, by decide⟩ <;> cases b ⟨1, by decide⟩ <;> cases c ⟨2, by decide⟩ <;>
        cases a ⟨2, by decide⟩ <;> cases b ⟨2, by decide⟩ <;> cases c ⟨0, by decide⟩ <;> rfl
    | ⟨3, _⟩ =>
      change xor (xor (a ⟨0, by decide⟩) (b ⟨0, by decide⟩) && c ⟨3, by decide⟩)
          (xor (a ⟨3, by decide⟩) (b ⟨3, by decide⟩) && c ⟨1, by decide⟩) =
        xor (xor (a ⟨0, by decide⟩ && c ⟨3, by decide⟩) (a ⟨3, by decide⟩ && c ⟨1, by decide⟩))
          (xor (b ⟨0, by decide⟩ && c ⟨3, by decide⟩) (b ⟨3, by decide⟩ && c ⟨1, by decide⟩))
      cases a ⟨0, by decide⟩ <;> cases b ⟨0, by decide⟩ <;> cases c ⟨3, by decide⟩ <;>
        cases a ⟨3, by decide⟩ <;> cases b ⟨3, by decide⟩ <;> cases c ⟨1, by decide⟩ <;> rfl
  mul_smul := fun r a b => by
    funext i
    match i with
    | ⟨0, _⟩ =>
      change (a ⟨0, by decide⟩ && (r && b ⟨0, by decide⟩)) = (r && (a ⟨0, by decide⟩ && b ⟨0, by decide⟩))
      cases r <;> cases a ⟨0, by decide⟩ <;> cases b ⟨0, by decide⟩ <;> rfl
    | ⟨1, _⟩ =>
      change (a ⟨1, by decide⟩ && (r && b ⟨1, by decide⟩)) = (r && (a ⟨1, by decide⟩ && b ⟨1, by decide⟩))
      cases r <;> cases a ⟨1, by decide⟩ <;> cases b ⟨1, by decide⟩ <;> rfl
    | ⟨2, _⟩ => exact bool_smul2 _ _ _ _ _
    | ⟨3, _⟩ => exact bool_smul2 _ _ _ _ _
  smul_mul := fun r a b => by
    funext i
    match i with
    | ⟨0, _⟩ =>
      change ((r && a ⟨0, by decide⟩) && b ⟨0, by decide⟩) = (r && (a ⟨0, by decide⟩ && b ⟨0, by decide⟩))
      cases r <;> cases a ⟨0, by decide⟩ <;> cases b ⟨0, by decide⟩ <;> rfl
    | ⟨1, _⟩ =>
      change ((r && a ⟨1, by decide⟩) && b ⟨1, by decide⟩) = (r && (a ⟨1, by decide⟩ && b ⟨1, by decide⟩))
      cases r <;> cases a ⟨1, by decide⟩ <;> cases b ⟨1, by decide⟩ <;> rfl
    | ⟨2, _⟩ => exact bool_smul2' _ _ _ _ _
    | ⟨3, _⟩ => exact bool_smul2' _ _ _ _ _

private def twoCycleSigma (a : Fin 4 → Bool) : Fin 4 → Bool
  | ⟨0, _⟩ => a ⟨1, by decide⟩
  | ⟨1, _⟩ => a ⟨0, by decide⟩
  | ⟨2, _⟩ => a ⟨3, by decide⟩
  | ⟨3, _⟩ => a ⟨2, by decide⟩

private def twoCycleFrob (x : Fin 4 → Bool) : Fin 4 → Bool
  | ⟨0, _⟩ => x ⟨3, by decide⟩
  | ⟨1, _⟩ => x ⟨2, by decide⟩
  | ⟨2, _⟩ => x ⟨0, by decide⟩
  | ⟨3, _⟩ => x ⟨1, by decide⟩

private def twoCycleFrobInv (φ : Fin 4 → Bool) : Fin 4 → Bool
  | ⟨0, _⟩ => φ ⟨2, by decide⟩
  | ⟨1, _⟩ => φ ⟨3, by decide⟩
  | ⟨2, _⟩ => φ ⟨1, by decide⟩
  | ⟨3, _⟩ => φ ⟨0, by decide⟩

private def regBimod {R : CommRingData} {d : Nat} (A : FinFreeAlg R d) : Bimod A where
  Carrier := Fin d → R.Carrier
  zero := fun _ => R.zero
  add := vecAdd R
  lsmul := A.mul
  rsmul := A.mul
  add_assoc := fun x y z => funext (fun i => R.add_assoc (x i) (y i) (z i))
  zero_add := fun x => funext (fun i => R.zero_add (x i))
  add_comm := fun x y => funext (fun i => R.add_comm (x i) (y i))
  lsmul_add := A.mul_add
  add_lsmul := A.add_mul
  lsmul_zero := alg_mul_zero A
  zero_lsmul := alg_zero_mul A
  lsmul_mul := A.mul_assoc
  one_lsmul := A.one_mul
  rsmul_add := A.add_mul
  add_rsmul := A.mul_add
  rsmul_zero := alg_zero_mul A
  zero_rsmul := alg_mul_zero A
  rsmul_mul := fun x a b => (A.mul_assoc x a b).symm
  rsmul_one := A.mul_one
  lr_assoc := fun a x b => (A.mul_assoc a x b).symm
  r_central := fun r x => by rw [A.smul_mul, A.one_mul, A.mul_smul, A.mul_one]

private def regTensIso {R : CommRingData} {d : Nat} (A : FinFreeAlg R d) (M : LeftMod A) :
    LeftActIso (bimodTensMod A (regBimod A) M).toLeftAct M.inst.toLeftAct := by
  let MAcm : AddCommMon M.Carrier :=
    { zero := M.inst.zero
      add := M.inst.add
      add_assoc := M.inst.add_assoc
      zero_add := M.inst.zero_add
      add_comm := M.inst.add_comm }
  let fwd : TensA (regBimod A).toRightAct M.inst.toLeftAct → M.Carrier :=
    tensALift MAcm (fun a m => M.inst.lsmul a m)
      (fun a₁ a₂ m => M.inst.add_lsmul a₁ a₂ m)
      (fun a m₁ m₂ => M.inst.lsmul_add a m₁ m₂)
      (fun m => M.inst.zero_lsmul m)
      (fun a => M.inst.lsmul_zero a)
      (fun a b m => M.inst.lsmul_mul a b m)
  let bwd : M.Carrier → TensA (regBimod A).toRightAct M.inst.toLeftAct :=
    fun m => tensAPure A.one m
  have hfwd_add : ∀ x y, fwd (tensAAdd x y) = M.inst.add (fwd x) (fwd y) :=
    fun x y => tensALift_add _ _ _ _ _ _ _ x y
  have hfwd_pure : ∀ a m, fwd (tensAPure a m) = M.inst.lsmul a m :=
    fun a m => tensALift_pure _ _ _ _ _ _ _ a m
  exact
    { toFun := fwd
      invFun := bwd
      left_inv := tensA_hom_ext (tensAAcm _ _) (fun x => bwd (fwd x)) id
        (Quot.sound (TensARel.zero_right _)) rfl
        (fun x y => by
          dsimp only [bwd]
          rw [hfwd_add]
          exact Quot.sound (TensARel.add_right _ _ _))
        (fun _ _ => rfl)
        (fun a m => by
          dsimp only [bwd, id]
          rw [hfwd_pure]
          have h1 : tensAPure (N := (regBimod A).toRightAct) (M := M.inst.toLeftAct)
              (A.mul A.one a) m = tensAPure A.one (M.inst.lsmul a m) :=
            Quot.sound (TensARel.act_bal _ _ _)
          exact h1.symm.trans (congrArg (fun c => tensAPure (N := (regBimod A).toRightAct) (M := M.inst.toLeftAct) c m) (A.one_mul a)))
      right_inv := fun m => (hfwd_pure A.one m).trans (M.inst.one_lsmul m)
      map_add := hfwd_add
      map_lsmul := fun a => tensA_hom_ext MAcm
        (fun x => fwd ((bimodTensMod A (regBimod A) M).lsmul a x))
        (fun x => M.inst.lsmul a (fwd x))
        rfl (M.inst.lsmul_zero a)
        (fun x y => by
          change fwd (bimodTensLsmul A (regBimod A) M a (tensAAdd x y)) = _
          rw [bimodTensLsmul_add, hfwd_add]; rfl)
        (fun x y => by rw [hfwd_add, M.inst.lsmul_add])
        (fun b m => by
          change fwd (bimodTensLsmul A (regBimod A) M a (tensAPure b m)) =
            M.inst.lsmul a (fwd (tensAPure b m))
          rw [bimodTensLsmul_pure, hfwd_pure, hfwd_pure]
          exact M.inst.lsmul_mul a b m) }

private def simpleMod (k : Fin 2) : LeftMod twoCycleAlg where
  Carrier := Bool
  inst :=
    { zero := false
      add := xor
      lsmul := fun a x => a ⟨k.val, Nat.lt_trans k.isLt (by decide)⟩ && x
      add_assoc := f2Ring.add_assoc
      zero_add := f2Ring.zero_add
      add_comm := f2Ring.add_comm
      lsmul_add := fun a x y => f2Ring.mul_add _ x y
      add_lsmul := fun a b x => r_add_mul f2Ring _ _ x
      lsmul_zero := fun a => by cases a ⟨k.val, Nat.lt_trans k.isLt (by decide)⟩ <;> rfl
      zero_lsmul := fun x => rfl
      lsmul_mul := fun a b x => by
        cases k using Fin.cases with
        | zero => exact Bool.and_assoc _ _ _
        | succ k' =>
          have hk : k' = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.lt_one_iff.mp k'.isLt)
          subst hk
          exact Bool.and_assoc _ _ _
      one_lsmul := fun x => by
        cases k using Fin.cases with
        | zero => exact Bool.true_and x
        | succ k' =>
          have hk : k' = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.lt_one_iff.mp k'.isLt)
          subst hk
          exact Bool.true_and x }

private def boolAcm : AddCommMon Bool where
  zero := false
  add := xor
  add_assoc := f2Ring.add_assoc
  zero_add := f2Ring.zero_add
  add_comm := f2Ring.add_comm

private lemma twoCycle_daRightAct_3 (φ a : Fin 4 → Bool) :
    daRightAct twoCycleAlg φ a ⟨3, by decide⟩ = (φ ⟨3, by decide⟩ && a ⟨0, by decide⟩) := by
  change xor (φ ⟨0, by decide⟩ && (a ⟨0, by decide⟩ && false))
    (xor (φ ⟨1, by decide⟩ && (a ⟨1, by decide⟩ && false))
      (xor (φ ⟨2, by decide⟩ && xor (a ⟨1, by decide⟩ && false) (a ⟨2, by decide⟩ && false))
        (xor (φ ⟨3, by decide⟩ && xor (a ⟨0, by decide⟩ && true) (a ⟨3, by decide⟩ && false)) false))) =
    (φ ⟨3, by decide⟩ && a ⟨0, by decide⟩)
  simp only [Bool.and_false, Bool.and_true, Bool.xor_false, Bool.false_xor]

private lemma twoCycle_daLeftAct_3 (a φ : Fin 4 → Bool) :
    daLeftAct twoCycleAlg a φ ⟨3, by decide⟩ = (a ⟨1, by decide⟩ && φ ⟨3, by decide⟩) := by
  change xor (φ ⟨0, by decide⟩ && false)
    (xor (φ ⟨1, by decide⟩ && false)
      (xor (φ ⟨2, by decide⟩ && false)
        (xor (φ ⟨3, by decide⟩ && xor (false && a ⟨3, by decide⟩) (true && a ⟨1, by decide⟩)) false))) =
    (a ⟨1, by decide⟩ && φ ⟨3, by decide⟩)
  cases φ ⟨0, by decide⟩ <;> cases φ ⟨1, by decide⟩ <;> cases φ ⟨2, by decide⟩ <;>
    cases φ ⟨3, by decide⟩ <;> cases a ⟨1, by decide⟩ <;> cases a ⟨3, by decide⟩ <;> rfl

private lemma twoCycle_daRightAct_2 (φ a : Fin 4 → Bool) :
    daRightAct twoCycleAlg φ a ⟨2, by decide⟩ = (φ ⟨2, by decide⟩ && a ⟨1, by decide⟩) := by
  change xor (φ ⟨0, by decide⟩ && (a ⟨0, by decide⟩ && false))
    (xor (φ ⟨1, by decide⟩ && (a ⟨1, by decide⟩ && false))
      (xor (φ ⟨2, by decide⟩ && xor (a ⟨1, by decide⟩ && true) (a ⟨2, by decide⟩ && false))
        (xor (φ ⟨3, by decide⟩ && xor (a ⟨0, by decide⟩ && false) (a ⟨3, by decide⟩ && false)) false))) =
    (φ ⟨2, by decide⟩ && a ⟨1, by decide⟩)
  simp only [Bool.and_false, Bool.and_true, Bool.xor_false, Bool.false_xor]

private lemma twoCycle_daLeftAct_2 (a φ : Fin 4 → Bool) :
    daLeftAct twoCycleAlg a φ ⟨2, by decide⟩ = (a ⟨0, by decide⟩ && φ ⟨2, by decide⟩) := by
  change xor (φ ⟨0, by decide⟩ && false)
    (xor (φ ⟨1, by decide⟩ && false)
      (xor (φ ⟨2, by decide⟩ && xor (false && a ⟨2, by decide⟩) (true && a ⟨0, by decide⟩))
        (xor (φ ⟨3, by decide⟩ && false) false))) =
    (a ⟨0, by decide⟩ && φ ⟨2, by decide⟩)
  cases φ ⟨0, by decide⟩ <;> cases φ ⟨1, by decide⟩ <;> cases φ ⟨2, by decide⟩ <;>
    cases φ ⟨3, by decide⟩ <;> cases a ⟨0, by decide⟩ <;> cases a ⟨2, by decide⟩ <;> rfl

private def nuAS0IsoS1 :
    LeftActIso (nuAMod twoCycleAlg (simpleMod ⟨0, by decide⟩)).toLeftAct
      (simpleMod ⟨1, by decide⟩).inst.toLeftAct := by
  let fwd : TensA (daRightActData twoCycleAlg) (simpleMod ⟨0, by decide⟩).inst.toLeftAct → Bool :=
    tensALift boolAcm (fun φ x => φ ⟨3, by decide⟩ && x)
      (fun φ₁ φ₂ x => r_add_mul f2Ring _ _ x)
      (fun φ x₁ x₂ => f2Ring.mul_add _ x₁ x₂)
      (fun _ => rfl)
      (fun φ => by cases φ ⟨3, by decide⟩ <;> rfl)
      (fun φ a x => by
        change (daRightAct twoCycleAlg φ a ⟨3, by decide⟩ && x) =
          (φ ⟨3, by decide⟩ && (a ⟨0, by decide⟩ && x))
        rw [twoCycle_daRightAct_3]
        exact Bool.and_assoc _ _ x)
  let bwd : Bool → TensA (daRightActData twoCycleAlg) (simpleMod ⟨0, by decide⟩).inst.toLeftAct :=
    fun y => tensAPure (stdBasis f2Ring 4 ⟨3, by decide⟩) y
  have hfwd_add : ∀ x y, fwd (tensAAdd x y) = xor (fwd x) (fwd y) :=
    fun x y => tensALift_add _ _ _ _ _ _ _ x y
  have hfwd_pure : ∀ φ x, fwd (tensAPure φ x) = (φ ⟨3, by decide⟩ && x) :=
    fun φ x => tensALift_pure _ _ _ _ _ _ _ φ x
  exact
    { toFun := fwd
      invFun := bwd
      left_inv := tensA_hom_ext (tensAAcm _ _) (fun z => bwd (fwd z)) id
        (Quot.sound (TensARel.zero_right _)) rfl
        (fun x y => by
          dsimp only [bwd]
          rw [hfwd_add]
          exact Quot.sound (TensARel.add_right _ _ _))
        (fun _ _ => rfl)
        (fun φ x => by
          dsimp only [bwd, id]
          rw [hfwd_pure]
          have hdecomp : φ = vecFinSum f2Ring (fun i => vecSmul f2Ring (φ i) (stdBasis f2Ring 4 i)) :=
            vec_eq_sum_stdBasis f2Ring φ
          have hrhs : tensAPure (N := daRightActData twoCycleAlg)
              (M := (simpleMod ⟨0, by decide⟩).inst.toLeftAct) φ x =
              acmFinSum (tensAAcm _ _) (fun i =>
                tensAPure (N := daRightActData twoCycleAlg)
                  (M := (simpleMod ⟨0, by decide⟩).inst.toLeftAct)
                  (vecSmul f2Ring (φ i) (stdBasis f2Ring 4 i)) x) := by
            calc
              tensAPure φ x = tensAPure (vecFinSum f2Ring (fun i => vecSmul f2Ring (φ i) (stdBasis f2Ring 4 i))) x :=
                congrArg (fun ψ => tensAPure ψ x) hdecomp
              _ = _ := tensAPure_vecFinSum_left _ _
          rw [hrhs]
          have h0 : tensAPure (N := daRightActData twoCycleAlg)
              (M := (simpleMod ⟨0, by decide⟩).inst.toLeftAct)
              (vecSmul f2Ring (φ ⟨0, by decide⟩) (stdBasis f2Ring 4 ⟨0, by decide⟩)) x =
              (tensAAcm _ _).zero := by
            have heq : vecSmul f2Ring (φ ⟨0, by decide⟩) (stdBasis f2Ring 4 ⟨0, by decide⟩) =
                daRightAct twoCycleAlg
                  (vecSmul f2Ring (φ ⟨0, by decide⟩) (stdBasis f2Ring 4 ⟨2, by decide⟩))
                  (stdBasis f2Ring 4 ⟨2, by decide⟩) := by
              funext k
              match k with
              | ⟨0, _⟩ => cases φ ⟨0, by decide⟩ <;> rfl
              | ⟨1, _⟩ => cases φ ⟨0, by decide⟩ <;> rfl
              | ⟨2, _⟩ => cases φ ⟨0, by decide⟩ <;> rfl
              | ⟨3, _⟩ => cases φ ⟨0, by decide⟩ <;> rfl
            rw [heq]
            have hbal : tensAPure (N := daRightActData twoCycleAlg)
                (M := (simpleMod ⟨0, by decide⟩).inst.toLeftAct)
                (daRightAct twoCycleAlg
                  (vecSmul f2Ring (φ ⟨0, by decide⟩) (stdBasis f2Ring 4 ⟨2, by decide⟩))
                  (stdBasis f2Ring 4 ⟨2, by decide⟩)) x =
                tensAPure _ ((simpleMod ⟨0, by decide⟩).inst.lsmul (stdBasis f2Ring 4 ⟨2, by decide⟩) x) :=
              Quot.sound (TensARel.act_bal _ _ _)
            rw [hbal]
            exact Quot.sound (TensARel.zero_right _)
          have h1 : tensAPure (N := daRightActData twoCycleAlg)
              (M := (simpleMod ⟨0, by decide⟩).inst.toLeftAct)
              (vecSmul f2Ring (φ ⟨1, by decide⟩) (stdBasis f2Ring 4 ⟨1, by decide⟩)) x =
              (tensAAcm _ _).zero := by
            have hx : x = (simpleMod ⟨0, by decide⟩).inst.lsmul (stdBasis f2Ring 4 ⟨0, by decide⟩) x :=
              (Bool.true_and x).symm
            refine (congrArg (tensAPure (N := daRightActData twoCycleAlg)
              (M := (simpleMod ⟨0, by decide⟩).inst.toLeftAct) _) hx).trans ?_
            have hbal : tensAPure (N := daRightActData twoCycleAlg)
                (M := (simpleMod ⟨0, by decide⟩).inst.toLeftAct)
                (daRightAct twoCycleAlg
                  (vecSmul f2Ring (φ ⟨1, by decide⟩) (stdBasis f2Ring 4 ⟨1, by decide⟩))
                  (stdBasis f2Ring 4 ⟨0, by decide⟩)) x =
                tensAPure _ ((simpleMod ⟨0, by decide⟩).inst.lsmul (stdBasis f2Ring 4 ⟨0, by decide⟩) x) :=
              Quot.sound (TensARel.act_bal _ _ _)
            rw [← hbal]
            have hz : daRightAct twoCycleAlg
                (vecSmul f2Ring (φ ⟨1, by decide⟩) (stdBasis f2Ring 4 ⟨1, by decide⟩))
                (stdBasis f2Ring 4 ⟨0, by decide⟩) = fun _ => false := by
              funext k; match k with
              | ⟨0, _⟩ => cases φ ⟨1, by decide⟩ <;> rfl
              | ⟨1, _⟩ => cases φ ⟨1, by decide⟩ <;> rfl
              | ⟨2, _⟩ => cases φ ⟨1, by decide⟩ <;> rfl
              | ⟨3, _⟩ => cases φ ⟨1, by decide⟩ <;> rfl
            rw [hz]
            exact Quot.sound (TensARel.zero_left _)
          have h2 : tensAPure (N := daRightActData twoCycleAlg)
              (M := (simpleMod ⟨0, by decide⟩).inst.toLeftAct)
              (vecSmul f2Ring (φ ⟨2, by decide⟩) (stdBasis f2Ring 4 ⟨2, by decide⟩)) x =
              (tensAAcm _ _).zero := by
            have hx : x = (simpleMod ⟨0, by decide⟩).inst.lsmul (stdBasis f2Ring 4 ⟨0, by decide⟩) x :=
              (Bool.true_and x).symm
            refine (congrArg (tensAPure (N := daRightActData twoCycleAlg)
              (M := (simpleMod ⟨0, by decide⟩).inst.toLeftAct) _) hx).trans ?_
            have hbal : tensAPure (N := daRightActData twoCycleAlg)
                (M := (simpleMod ⟨0, by decide⟩).inst.toLeftAct)
                (daRightAct twoCycleAlg
                  (vecSmul f2Ring (φ ⟨2, by decide⟩) (stdBasis f2Ring 4 ⟨2, by decide⟩))
                  (stdBasis f2Ring 4 ⟨0, by decide⟩)) x =
                tensAPure _ ((simpleMod ⟨0, by decide⟩).inst.lsmul (stdBasis f2Ring 4 ⟨0, by decide⟩) x) :=
              Quot.sound (TensARel.act_bal _ _ _)
            rw [← hbal]
            have hz : daRightAct twoCycleAlg
                (vecSmul f2Ring (φ ⟨2, by decide⟩) (stdBasis f2Ring 4 ⟨2, by decide⟩))
                (stdBasis f2Ring 4 ⟨0, by decide⟩) = fun _ => false := by
              funext k; match k with
              | ⟨0, _⟩ => cases φ ⟨2, by decide⟩ <;> rfl
              | ⟨1, _⟩ => cases φ ⟨2, by decide⟩ <;> rfl
              | ⟨2, _⟩ => cases φ ⟨2, by decide⟩ <;> rfl
              | ⟨3, _⟩ => cases φ ⟨2, by decide⟩ <;> rfl
            rw [hz]
            exact Quot.sound (TensARel.zero_left _)
          have h3 : tensAPure (N := daRightActData twoCycleAlg)
              (M := (simpleMod ⟨0, by decide⟩).inst.toLeftAct)
              (vecSmul f2Ring (φ ⟨3, by decide⟩) (stdBasis f2Ring 4 ⟨3, by decide⟩)) x =
              tensAPure (stdBasis f2Ring 4 ⟨3, by decide⟩) (φ ⟨3, by decide⟩ && x) := by
            cases hφ : φ ⟨3, by decide⟩
            · have hz : vecSmul f2Ring false (stdBasis f2Ring 4 ⟨3, by decide⟩) = fun _ => false := by
                funext k; rfl
              rw [hz]
              exact (Quot.sound (TensARel.zero_left x)).trans (Quot.sound (TensARel.zero_right _)).symm
            · have ho : vecSmul f2Ring true (stdBasis f2Ring 4 ⟨3, by decide⟩) = stdBasis f2Ring 4 ⟨3, by decide⟩ := by
                funext k; exact Bool.true_and _
              rw [ho]
              exact congrArg (tensAPure (N := daRightActData twoCycleAlg)
                (M := (simpleMod ⟨0, by decide⟩).inst.toLeftAct) (stdBasis f2Ring 4 ⟨3, by decide⟩))
                (Bool.true_and x).symm
          have hsum : acmFinSum (tensAAcm (daRightActData twoCycleAlg) (simpleMod ⟨0, by decide⟩).inst.toLeftAct)
              (fun i => tensAPure (vecSmul f2Ring (φ i) (stdBasis f2Ring 4 i)) x) =
              (tensAAcm _ _).add
                (tensAPure (vecSmul f2Ring (φ ⟨0, by decide⟩) (stdBasis f2Ring 4 ⟨0, by decide⟩)) x)
                ((tensAAcm _ _).add
                  (tensAPure (vecSmul f2Ring (φ ⟨1, by decide⟩) (stdBasis f2Ring 4 ⟨1, by decide⟩)) x)
                  ((tensAAcm _ _).add
                    (tensAPure (vecSmul f2Ring (φ ⟨2, by decide⟩) (stdBasis f2Ring 4 ⟨2, by decide⟩)) x)
                    ((tensAAcm _ _).add
                      (tensAPure (vecSmul f2Ring (φ ⟨3, by decide⟩) (stdBasis f2Ring 4 ⟨3, by decide⟩)) x)
                      (tensAAcm _ _).zero))) := rfl
          rw [hsum, h0, h1, h2, h3]
          have hza := (tensAAcm (daRightActData twoCycleAlg) (simpleMod ⟨0, by decide⟩).inst.toLeftAct).zero_add
          have hac := (tensAAcm (daRightActData twoCycleAlg) (simpleMod ⟨0, by decide⟩).inst.toLeftAct).add_comm
          rw [hza, hza, hza]
          exact ((hac _ _).trans (hza _)).symm)
      right_inv := fun y => (hfwd_pure (stdBasis f2Ring 4 ⟨3, by decide⟩) y).trans (Bool.true_and y)
      map_add := hfwd_add
      map_lsmul := fun a => tensA_hom_ext boolAcm
        (fun x => fwd ((nuAMod twoCycleAlg (simpleMod ⟨0, by decide⟩)).lsmul a x))
        (fun x => (simpleMod ⟨1, by decide⟩).inst.lsmul a (fwd x))
        rfl (by change (a ⟨1, by decide⟩ && false) = false; exact Bool.and_false _)
        (fun x y => by
          change fwd (nuALsmul twoCycleAlg _ a (tensAAdd x y)) = _
          rw [nuALsmul_add, hfwd_add]; rfl)
        (fun x y => by
          change (a ⟨1, by decide⟩ && fwd (tensAAdd x y)) = _
          rw [hfwd_add]
          exact f2Ring.mul_add (a ⟨1, by decide⟩) (fwd x) (fwd y))
        (fun φ x => by
          change fwd (nuALsmul twoCycleAlg _ a (tensAPure φ x)) =
            (a ⟨1, by decide⟩ && fwd (tensAPure φ x))
          rw [nuALsmul_pure, hfwd_pure, hfwd_pure, twoCycle_daLeftAct_3]
          exact Bool.and_assoc _ _ x) }

private def nuAS1IsoS0 :
    LeftActIso (nuAMod twoCycleAlg (simpleMod ⟨1, by decide⟩)).toLeftAct
      (simpleMod ⟨0, by decide⟩).inst.toLeftAct := by
  let fwd : TensA (daRightActData twoCycleAlg) (simpleMod ⟨1, by decide⟩).inst.toLeftAct → Bool :=
    tensALift boolAcm (fun φ x => φ ⟨2, by decide⟩ && x)
      (fun φ₁ φ₂ x => r_add_mul f2Ring _ _ x)
      (fun φ x₁ x₂ => f2Ring.mul_add _ x₁ x₂)
      (fun _ => rfl)
      (fun φ => by cases φ ⟨2, by decide⟩ <;> rfl)
      (fun φ a x => by
        change (daRightAct twoCycleAlg φ a ⟨2, by decide⟩ && x) =
          (φ ⟨2, by decide⟩ && (a ⟨1, by decide⟩ && x))
        rw [twoCycle_daRightAct_2]
        exact Bool.and_assoc _ _ x)
  let bwd : Bool → TensA (daRightActData twoCycleAlg) (simpleMod ⟨1, by decide⟩).inst.toLeftAct :=
    fun y => tensAPure (stdBasis f2Ring 4 ⟨2, by decide⟩) y
  have hfwd_add : ∀ x y, fwd (tensAAdd x y) = xor (fwd x) (fwd y) :=
    fun x y => tensALift_add _ _ _ _ _ _ _ x y
  have hfwd_pure : ∀ φ x, fwd (tensAPure φ x) = (φ ⟨2, by decide⟩ && x) :=
    fun φ x => tensALift_pure _ _ _ _ _ _ _ φ x
  exact
    { toFun := fwd
      invFun := bwd
      left_inv := tensA_hom_ext (tensAAcm _ _) (fun z => bwd (fwd z)) id
        (Quot.sound (TensARel.zero_right _)) rfl
        (fun x y => by
          dsimp only [bwd]
          rw [hfwd_add]
          exact Quot.sound (TensARel.add_right _ _ _))
        (fun _ _ => rfl)
        (fun φ x => by
          dsimp only [bwd, id]
          rw [hfwd_pure]
          have hdecomp : φ = vecFinSum f2Ring (fun i => vecSmul f2Ring (φ i) (stdBasis f2Ring 4 i)) :=
            vec_eq_sum_stdBasis f2Ring φ
          have hrhs : tensAPure (N := daRightActData twoCycleAlg)
              (M := (simpleMod ⟨1, by decide⟩).inst.toLeftAct) φ x =
              acmFinSum (tensAAcm _ _) (fun i =>
                tensAPure (N := daRightActData twoCycleAlg)
                  (M := (simpleMod ⟨1, by decide⟩).inst.toLeftAct)
                  (vecSmul f2Ring (φ i) (stdBasis f2Ring 4 i)) x) := by
            calc
              tensAPure φ x = tensAPure (vecFinSum f2Ring (fun i => vecSmul f2Ring (φ i) (stdBasis f2Ring 4 i))) x :=
                congrArg (fun ψ => tensAPure ψ x) hdecomp
              _ = _ := tensAPure_vecFinSum_left _ _
          rw [hrhs]
          have h0 : tensAPure (N := daRightActData twoCycleAlg)
              (M := (simpleMod ⟨1, by decide⟩).inst.toLeftAct)
              (vecSmul f2Ring (φ ⟨0, by decide⟩) (stdBasis f2Ring 4 ⟨0, by decide⟩)) x =
              (tensAAcm _ _).zero := by
            have hx : x = (simpleMod ⟨1, by decide⟩).inst.lsmul (stdBasis f2Ring 4 ⟨1, by decide⟩) x :=
              (Bool.true_and x).symm
            refine (congrArg (tensAPure (N := daRightActData twoCycleAlg)
              (M := (simpleMod ⟨1, by decide⟩).inst.toLeftAct) _) hx).trans ?_
            have hbal : tensAPure (N := daRightActData twoCycleAlg)
                (M := (simpleMod ⟨1, by decide⟩).inst.toLeftAct)
                (daRightAct twoCycleAlg
                  (vecSmul f2Ring (φ ⟨0, by decide⟩) (stdBasis f2Ring 4 ⟨0, by decide⟩))
                  (stdBasis f2Ring 4 ⟨1, by decide⟩)) x =
                tensAPure _ ((simpleMod ⟨1, by decide⟩).inst.lsmul (stdBasis f2Ring 4 ⟨1, by decide⟩) x) :=
              Quot.sound (TensARel.act_bal _ _ _)
            rw [← hbal]
            have hz : daRightAct twoCycleAlg
                (vecSmul f2Ring (φ ⟨0, by decide⟩) (stdBasis f2Ring 4 ⟨0, by decide⟩))
                (stdBasis f2Ring 4 ⟨1, by decide⟩) = fun _ => false := by
              funext k; match k with
              | ⟨0, _⟩ => cases φ ⟨0, by decide⟩ <;> rfl
              | ⟨1, _⟩ => cases φ ⟨0, by decide⟩ <;> rfl
              | ⟨2, _⟩ => cases φ ⟨0, by decide⟩ <;> rfl
              | ⟨3, _⟩ => cases φ ⟨0, by decide⟩ <;> rfl
            rw [hz]
            exact Quot.sound (TensARel.zero_left _)
          have h1 : tensAPure (N := daRightActData twoCycleAlg)
              (M := (simpleMod ⟨1, by decide⟩).inst.toLeftAct)
              (vecSmul f2Ring (φ ⟨1, by decide⟩) (stdBasis f2Ring 4 ⟨1, by decide⟩)) x =
              (tensAAcm _ _).zero := by
            have heq : vecSmul f2Ring (φ ⟨1, by decide⟩) (stdBasis f2Ring 4 ⟨1, by decide⟩) =
                daRightAct twoCycleAlg
                  (vecSmul f2Ring (φ ⟨1, by decide⟩) (stdBasis f2Ring 4 ⟨3, by decide⟩))
                  (stdBasis f2Ring 4 ⟨3, by decide⟩) := by
              funext k
              match k with
              | ⟨0, _⟩ => cases φ ⟨1, by decide⟩ <;> rfl
              | ⟨1, _⟩ => cases φ ⟨1, by decide⟩ <;> rfl
              | ⟨2, _⟩ => cases φ ⟨1, by decide⟩ <;> rfl
              | ⟨3, _⟩ => cases φ ⟨1, by decide⟩ <;> rfl
            rw [heq]
            have hbal : tensAPure (N := daRightActData twoCycleAlg)
                (M := (simpleMod ⟨1, by decide⟩).inst.toLeftAct)
                (daRightAct twoCycleAlg
                  (vecSmul f2Ring (φ ⟨1, by decide⟩) (stdBasis f2Ring 4 ⟨3, by decide⟩))
                  (stdBasis f2Ring 4 ⟨3, by decide⟩)) x =
                tensAPure _ ((simpleMod ⟨1, by decide⟩).inst.lsmul (stdBasis f2Ring 4 ⟨3, by decide⟩) x) :=
              Quot.sound (TensARel.act_bal _ _ _)
            rw [hbal]
            exact Quot.sound (TensARel.zero_right _)
          have h2 : tensAPure (N := daRightActData twoCycleAlg)
              (M := (simpleMod ⟨1, by decide⟩).inst.toLeftAct)
              (vecSmul f2Ring (φ ⟨2, by decide⟩) (stdBasis f2Ring 4 ⟨2, by decide⟩)) x =
              tensAPure (stdBasis f2Ring 4 ⟨2, by decide⟩) (φ ⟨2, by decide⟩ && x) := by
            cases hφ : φ ⟨2, by decide⟩
            · have hz : vecSmul f2Ring false (stdBasis f2Ring 4 ⟨2, by decide⟩) = fun _ => false := by
                funext k; rfl
              rw [hz]
              exact (Quot.sound (TensARel.zero_left x)).trans (Quot.sound (TensARel.zero_right _)).symm
            · have ho : vecSmul f2Ring true (stdBasis f2Ring 4 ⟨2, by decide⟩) = stdBasis f2Ring 4 ⟨2, by decide⟩ := by
                funext k; exact Bool.true_and _
              rw [ho]
              exact congrArg (tensAPure (N := daRightActData twoCycleAlg)
                (M := (simpleMod ⟨1, by decide⟩).inst.toLeftAct) (stdBasis f2Ring 4 ⟨2, by decide⟩))
                (Bool.true_and x).symm
          have h3 : tensAPure (N := daRightActData twoCycleAlg)
              (M := (simpleMod ⟨1, by decide⟩).inst.toLeftAct)
              (vecSmul f2Ring (φ ⟨3, by decide⟩) (stdBasis f2Ring 4 ⟨3, by decide⟩)) x =
              (tensAAcm _ _).zero := by
            have hx : x = (simpleMod ⟨1, by decide⟩).inst.lsmul (stdBasis f2Ring 4 ⟨1, by decide⟩) x :=
              (Bool.true_and x).symm
            refine (congrArg (tensAPure (N := daRightActData twoCycleAlg)
              (M := (simpleMod ⟨1, by decide⟩).inst.toLeftAct) _) hx).trans ?_
            have hbal : tensAPure (N := daRightActData twoCycleAlg)
                (M := (simpleMod ⟨1, by decide⟩).inst.toLeftAct)
                (daRightAct twoCycleAlg
                  (vecSmul f2Ring (φ ⟨3, by decide⟩) (stdBasis f2Ring 4 ⟨3, by decide⟩))
                  (stdBasis f2Ring 4 ⟨1, by decide⟩)) x =
                tensAPure _ ((simpleMod ⟨1, by decide⟩).inst.lsmul (stdBasis f2Ring 4 ⟨1, by decide⟩) x) :=
              Quot.sound (TensARel.act_bal _ _ _)
            rw [← hbal]
            have hz : daRightAct twoCycleAlg
                (vecSmul f2Ring (φ ⟨3, by decide⟩) (stdBasis f2Ring 4 ⟨3, by decide⟩))
                (stdBasis f2Ring 4 ⟨1, by decide⟩) = fun _ => false := by
              funext k; match k with
              | ⟨0, _⟩ => cases φ ⟨3, by decide⟩ <;> rfl
              | ⟨1, _⟩ => cases φ ⟨3, by decide⟩ <;> rfl
              | ⟨2, _⟩ => cases φ ⟨3, by decide⟩ <;> rfl
              | ⟨3, _⟩ => cases φ ⟨3, by decide⟩ <;> rfl
            rw [hz]
            exact Quot.sound (TensARel.zero_left _)
          have hsum : acmFinSum (tensAAcm (daRightActData twoCycleAlg) (simpleMod ⟨1, by decide⟩).inst.toLeftAct)
              (fun i => tensAPure (vecSmul f2Ring (φ i) (stdBasis f2Ring 4 i)) x) =
              (tensAAcm _ _).add
                (tensAPure (vecSmul f2Ring (φ ⟨0, by decide⟩) (stdBasis f2Ring 4 ⟨0, by decide⟩)) x)
                ((tensAAcm _ _).add
                  (tensAPure (vecSmul f2Ring (φ ⟨1, by decide⟩) (stdBasis f2Ring 4 ⟨1, by decide⟩)) x)
                  ((tensAAcm _ _).add
                    (tensAPure (vecSmul f2Ring (φ ⟨2, by decide⟩) (stdBasis f2Ring 4 ⟨2, by decide⟩)) x)
                    ((tensAAcm _ _).add
                      (tensAPure (vecSmul f2Ring (φ ⟨3, by decide⟩) (stdBasis f2Ring 4 ⟨3, by decide⟩)) x)
                      (tensAAcm _ _).zero))) := rfl
          rw [hsum, h0, h1, h2, h3]
          have hza := (tensAAcm (daRightActData twoCycleAlg) (simpleMod ⟨1, by decide⟩).inst.toLeftAct).zero_add
          have hac := (tensAAcm (daRightActData twoCycleAlg) (simpleMod ⟨1, by decide⟩).inst.toLeftAct).add_comm
          rw [hza, hza, hza]
          exact ((hac _ _).trans (hza _)).symm)
      right_inv := fun y => (hfwd_pure (stdBasis f2Ring 4 ⟨2, by decide⟩) y).trans (Bool.true_and y)
      map_add := hfwd_add
      map_lsmul := fun a => tensA_hom_ext boolAcm
        (fun x => fwd ((nuAMod twoCycleAlg (simpleMod ⟨1, by decide⟩)).lsmul a x))
        (fun x => (simpleMod ⟨0, by decide⟩).inst.lsmul a (fwd x))
        rfl (by change (a ⟨0, by decide⟩ && false) = false; exact Bool.and_false _)
        (fun x y => by
          change fwd (nuALsmul twoCycleAlg _ a (tensAAdd x y)) = _
          rw [nuALsmul_add, hfwd_add]; rfl)
        (fun x y => by
          change (a ⟨0, by decide⟩ && fwd (tensAAdd x y)) = _
          rw [hfwd_add]
          exact f2Ring.mul_add (a ⟨0, by decide⟩) (fwd x) (fwd y))
        (fun φ x => by
          change fwd (nuALsmul twoCycleAlg _ a (tensAPure φ x)) =
            (a ⟨0, by decide⟩ && fwd (tensAPure φ x))
          rw [nuALsmul_pure, hfwd_pure, hfwd_pure, twoCycle_daLeftAct_2]
          exact Bool.and_assoc _ _ x) }

end OMA.S_mo_356594.Proof

open OMA.S_mo_356594 OMA.S_mo_356594.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_356594.main := by
  refine ⟨?_, ?_⟩
  · -- Part 1: Exact bimodule Nakayama decomposition & global formula corollary
    intro R d A
    refine ⟨nuAMod A, bimodTensMod A, nuAeRightMod A, nuAeTensMod A,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro M a φ m; exact nuALsmul_pure A M a φ m
    · intro X M a x m; exact bimodTensLsmul_pure A X M a x m
    · intro X Λ x b; exact nuAeAct_pure A X A.one b Λ x
    · intro X M a Λ x m
      change nuAeTensLsmul A X M a (tensAPure (nuAePure Λ x) m) = _
      rw [nuAeTensLsmul_pure, nuAeAct_pure]
    · intro X M; exact ⟨psiIso A X M⟩
    · intro X M Y P ⟨hiso⟩
      exact ⟨isoTrans (psiIso A X M)
        (isoTrans (nuAMapIso A (N := ⟨_, directSumMod A Y P⟩) hiso) (nuADirectSumIso A Y P))⟩
  · -- Part 2: Concrete 4-dimensional non-symmetric Frobenius witness
    refine ⟨f2Ring, twoCycleAlg, twoCycleSigma, twoCycleFrob,
      regBimod twoCycleAlg, simpleMod ⟨0, by decide⟩, simpleMod ⟨1, by decide⟩,
      nuAMod twoCycleAlg, nuAeRightMod twoCycleAlg (regBimod twoCycleAlg),
      nuAeTensMod twoCycleAlg (regBimod twoCycleAlg),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- σ is a ring homomorphism
      intro a b
      funext i
      match i with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ => rfl
      | ⟨3, _⟩ => rfl
    · -- σ² = id
      intro a
      funext i
      match i with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ => rfl
      | ⟨3, _⟩ => rfl
    · -- σ ≠ id
      refine ⟨stdBasis f2Ring 4 ⟨0, by decide⟩, fun h => ?_⟩
      have h0 := congrFun h ⟨0, by decide⟩
      cases h0
    · -- F is injective
      intro x y h
      funext i
      match i with
      | ⟨0, _⟩ => exact congrFun h ⟨2, by decide⟩
      | ⟨1, _⟩ => exact congrFun h ⟨3, by decide⟩
      | ⟨2, _⟩ => exact congrFun h ⟨1, by decide⟩
      | ⟨3, _⟩ => exact congrFun h ⟨0, by decide⟩
    · -- F is surjective
      intro φ
      refine ⟨twoCycleFrobInv φ, ?_⟩
      funext i
      match i with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ => rfl
      | ⟨3, _⟩ => rfl
    · -- F is left A-linear
      intro a x
      funext i
      match i with
      | ⟨0, _⟩ =>
        change xor (a ⟨0, by decide⟩ && x ⟨3, by decide⟩) (a ⟨3, by decide⟩ && x ⟨1, by decide⟩) =
          xor (x ⟨3, by decide⟩ && (true && a ⟨0, by decide⟩))
            (xor (x ⟨2, by decide⟩ && (false && a ⟨1, by decide⟩))
              (xor (x ⟨0, by decide⟩ && xor (false && a ⟨2, by decide⟩) (false && a ⟨0, by decide⟩))
                (xor (x ⟨1, by decide⟩ && xor (true && a ⟨3, by decide⟩) (false && a ⟨1, by decide⟩)) false)))
        cases a ⟨0, by decide⟩ <;> cases a ⟨3, by decide⟩ <;>
          cases x ⟨3, by decide⟩ <;> cases x ⟨1, by decide⟩ <;>
          cases x ⟨2, by decide⟩ <;> cases x ⟨0, by decide⟩ <;> rfl
      | ⟨1, _⟩ =>
        change xor (a ⟨1, by decide⟩ && x ⟨2, by decide⟩) (a ⟨2, by decide⟩ && x ⟨0, by decide⟩) =
          xor (x ⟨3, by decide⟩ && (false && a ⟨0, by decide⟩))
            (xor (x ⟨2, by decide⟩ && (true && a ⟨1, by decide⟩))
              (xor (x ⟨0, by decide⟩ && xor (true && a ⟨2, by decide⟩) (false && a ⟨0, by decide⟩))
                (xor (x ⟨1, by decide⟩ && xor (false && a ⟨3, by decide⟩) (false && a ⟨1, by decide⟩)) false)))
        cases a ⟨1, by decide⟩ <;> cases a ⟨2, by decide⟩ <;>
          cases x ⟨2, by decide⟩ <;> cases x ⟨0, by decide⟩ <;>
          cases x ⟨3, by decide⟩ <;> cases x ⟨1, by decide⟩ <;> rfl
      | ⟨2, _⟩ =>
        change (a ⟨0, by decide⟩ && x ⟨0, by decide⟩) =
          xor (x ⟨3, by decide⟩ && (false && a ⟨0, by decide⟩))
            (xor (x ⟨2, by decide⟩ && (false && a ⟨1, by decide⟩))
              (xor (x ⟨0, by decide⟩ && xor (false && a ⟨2, by decide⟩) (true && a ⟨0, by decide⟩))
                (xor (x ⟨1, by decide⟩ && xor (false && a ⟨3, by decide⟩) (false && a ⟨1, by decide⟩)) false)))
        cases a ⟨0, by decide⟩ <;> cases x ⟨0, by decide⟩ <;>
          cases x ⟨3, by decide⟩ <;> cases x ⟨2, by decide⟩ <;> cases x ⟨1, by decide⟩ <;> rfl
      | ⟨3, _⟩ =>
        change (a ⟨1, by decide⟩ && x ⟨1, by decide⟩) =
          xor (x ⟨3, by decide⟩ && (false && a ⟨0, by decide⟩))
            (xor (x ⟨2, by decide⟩ && (false && a ⟨1, by decide⟩))
              (xor (x ⟨0, by decide⟩ && xor (false && a ⟨2, by decide⟩) (false && a ⟨0, by decide⟩))
                (xor (x ⟨1, by decide⟩ && xor (false && a ⟨3, by decide⟩) (true && a ⟨1, by decide⟩)) false)))
        cases a ⟨1, by decide⟩ <;> cases x ⟨1, by decide⟩ <;>
          cases x ⟨3, by decide⟩ <;> cases x ⟨2, by decide⟩ <;> cases x ⟨0, by decide⟩ <;> rfl
    · -- F intertwines right action with σ
      intro x b
      funext i
      match i with
      | ⟨0, _⟩ =>
        change xor (x ⟨0, by decide⟩ && b ⟨2, by decide⟩) (x ⟨3, by decide⟩ && b ⟨0, by decide⟩) =
          xor (x ⟨3, by decide⟩ && (b ⟨0, by decide⟩ && true))
            (xor (x ⟨2, by decide⟩ && (b ⟨1, by decide⟩ && false))
              (xor (x ⟨0, by decide⟩ && xor (b ⟨1, by decide⟩ && false) (b ⟨2, by decide⟩ && true))
                (xor (x ⟨1, by decide⟩ && xor (b ⟨0, by decide⟩ && false) (b ⟨3, by decide⟩ && false)) false)))
        cases b ⟨0, by decide⟩ <;> cases b ⟨2, by decide⟩ <;>
          cases x ⟨0, by decide⟩ <;> cases x ⟨3, by decide⟩ <;>
          cases x ⟨2, by decide⟩ <;> cases x ⟨1, by decide⟩ <;>
          cases b ⟨1, by decide⟩ <;> cases b ⟨3, by decide⟩ <;> rfl
      | ⟨1, _⟩ =>
        change xor (x ⟨1, by decide⟩ && b ⟨3, by decide⟩) (x ⟨2, by decide⟩ && b ⟨1, by decide⟩) =
          xor (x ⟨3, by decide⟩ && (b ⟨0, by decide⟩ && false))
            (xor (x ⟨2, by decide⟩ && (b ⟨1, by decide⟩ && true))
              (xor (x ⟨0, by decide⟩ && xor (b ⟨1, by decide⟩ && false) (b ⟨2, by decide⟩ && false))
                (xor (x ⟨1, by decide⟩ && xor (b ⟨0, by decide⟩ && false) (b ⟨3, by decide⟩ && true)) false)))
        cases b ⟨1, by decide⟩ <;> cases b ⟨3, by decide⟩ <;>
          cases x ⟨1, by decide⟩ <;> cases x ⟨2, by decide⟩ <;>
          cases x ⟨3, by decide⟩ <;> cases x ⟨0, by decide⟩ <;>
          cases b ⟨0, by decide⟩ <;> cases b ⟨2, by decide⟩ <;> rfl
      | ⟨2, _⟩ =>
        change (x ⟨0, by decide⟩ && b ⟨1, by decide⟩) =
          xor (x ⟨3, by decide⟩ && (b ⟨0, by decide⟩ && false))
            (xor (x ⟨2, by decide⟩ && (b ⟨1, by decide⟩ && false))
              (xor (x ⟨0, by decide⟩ && xor (b ⟨1, by decide⟩ && true) (b ⟨2, by decide⟩ && false))
                (xor (x ⟨1, by decide⟩ && xor (b ⟨0, by decide⟩ && false) (b ⟨3, by decide⟩ && false)) false)))
        cases b ⟨1, by decide⟩ <;> cases x ⟨0, by decide⟩ <;>
          cases x ⟨3, by decide⟩ <;> cases x ⟨2, by decide⟩ <;> cases x ⟨1, by decide⟩ <;>
          cases b ⟨0, by decide⟩ <;> cases b ⟨2, by decide⟩ <;> cases b ⟨3, by decide⟩ <;> rfl
      | ⟨3, _⟩ =>
        change (x ⟨1, by decide⟩ && b ⟨0, by decide⟩) =
          xor (x ⟨3, by decide⟩ && (b ⟨0, by decide⟩ && false))
            (xor (x ⟨2, by decide⟩ && (b ⟨1, by decide⟩ && false))
              (xor (x ⟨0, by decide⟩ && xor (b ⟨1, by decide⟩ && false) (b ⟨2, by decide⟩ && false))
                (xor (x ⟨1, by decide⟩ && xor (b ⟨0, by decide⟩ && true) (b ⟨3, by decide⟩ && false)) false)))
        cases b ⟨0, by decide⟩ <;> cases x ⟨1, by decide⟩ <;>
          cases x ⟨3, by decide⟩ <;> cases x ⟨2, by decide⟩ <;> cases x ⟨0, by decide⟩ <;>
          cases b ⟨1, by decide⟩ <;> cases b ⟨2, by decide⟩ <;> cases b ⟨3, by decide⟩ <;> rfl
    · -- regA is the regular bimodule
      exact ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    · intro M a φ m; exact nuALsmul_pure twoCycleAlg M a φ m
    · intro Λ x b; exact nuAeAct_pure twoCycleAlg (regBimod twoCycleAlg) twoCycleAlg.one b Λ x
    · intro M a Λ x m
      change nuAeTensLsmul twoCycleAlg (regBimod twoCycleAlg) M a (tensAPure (nuAePure Λ x) m) = _
      rw [nuAeTensLsmul_pure, nuAeAct_pure]
    · exact ⟨nuAS0IsoS1⟩
    · exact ⟨nuAS1IsoS0⟩
    · -- ν_{A^e}(A) ⊗_A S_0 ≅ ν_A(A ⊗_A ν_A(S_0)) ≅ ν_A(ν_A(S_0)) ≅ ν_A(S_1) ≅ S_0
      exact ⟨isoTrans (psiIso twoCycleAlg (regBimod twoCycleAlg) (simpleMod ⟨0, by decide⟩))
        (isoTrans (nuAMapIso twoCycleAlg (regTensIso twoCycleAlg ⟨_, nuAMod twoCycleAlg (simpleMod ⟨0, by decide⟩)⟩))
          (isoTrans (nuAMapIso twoCycleAlg nuAS0IsoS1) nuAS1IsoS0))⟩
    · -- S_0 ≇ S_1
      rintro ⟨e⟩
      have h0 : e.toFun false = false := iso_map_zero e
      have h1 : e.toFun true = true := by
        cases ht : e.toFun true
        · have hcontra : (true : Bool) = false :=
            ((e.left_inv true).symm.trans (congrArg e.invFun ht)).trans
              ((congrArg e.invFun h0.symm).trans (e.left_inv false))
          cases hcontra
        · rfl
      have hact := e.map_lsmul (stdBasis f2Ring 4 ⟨0, by decide⟩) true
      change e.toFun true = false at hact
      rw [h1] at hact
      cases hact
