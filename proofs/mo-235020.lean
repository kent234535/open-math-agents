import OMAStatements.S_mo_235020

namespace OMA.P_mo_235020

open OMA.S_mo_235020

/-! ## Section 1: Elementary Field, Sign, and Finite Sum Lemmas -/

private lemma one_ne_zero_K {K : Type} [Field K] : (1 : K) ≠ 0 := by
  intro h
  rcases @Nontrivial.exists_pair_ne K _ with ⟨x, y, hxy⟩
  apply hxy
  rw [← one_mul x, ← one_mul y, h, zero_mul, zero_mul]

private lemma inv_one_K {K : Type} [Field K] : (1 : K)⁻¹ = 1 := by
  have h := Field.mul_inv_cancel (1 : K) one_ne_zero_K
  rwa [one_mul] at h

private lemma mul_inv_cancel_K {K : Type} [Field K] {a : K} (ha : a ≠ 0) :
    a * a⁻¹ = 1 :=
  Field.mul_inv_cancel a ha

private lemma inv_mul_cancel_K {K : Type} [Field K] {a : K} (ha : a ≠ 0) :
    a⁻¹ * a = 1 := by
  rw [mul_comm]
  exact Field.mul_inv_cancel a ha

private lemma mul_inv_rev_K {K : Type} [Field K] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b)⁻¹ = b⁻¹ * a⁻¹ := by
  have hab : a * b ≠ 0 := fun h => by
    have h1 : a⁻¹ * (a * b) = a⁻¹ * 0 := congrArg (a⁻¹ * ·) h
    rw [← mul_assoc, inv_mul_cancel_K ha, one_mul, mul_zero] at h1
    exact hb h1
  have h1 : (a * b) * (a * b)⁻¹ = (a * b) * (b⁻¹ * a⁻¹) := by
    rw [mul_inv_cancel_K hab, mul_assoc a b (b⁻¹ * a⁻¹), ← mul_assoc b b⁻¹ a⁻¹,
      mul_inv_cancel_K hb, one_mul, mul_inv_cancel_K ha]
  have h2 := congrArg ((a * b)⁻¹ * ·) h1
  rw [← mul_assoc, inv_mul_cancel_K hab, one_mul, ← mul_assoc, inv_mul_cancel_K hab, one_mul] at h2
  exact h2

private lemma natCast_add_K {K : Type} [Field K] (m : Nat) :
    ∀ n : Nat, ((m + n : Nat) : K) = (m : K) + (n : K)
  | 0 => by simp
  | n + 1 => by
    rw [Nat.add_succ, Nat.cast_succ, Nat.cast_succ, natCast_add_K m n, add_assoc]

private lemma natCast_mul_K {K : Type} [Field K] (m : Nat) :
    ∀ n : Nat, ((m * n : Nat) : K) = (m : K) * (n : K)
  | 0 => by simp
  | n + 1 => by
    rw [Nat.mul_succ, natCast_add_K, natCast_mul_K m n, Nat.cast_succ, mul_add, mul_one]

private lemma intCast_one_K {K : Type} [Field K] : ((1 : Int) : K) = 1 :=
  (AddGroupWithOne.intCast_ofNat (R := K) 1).trans Nat.cast_one

private lemma intCast_neg_one_K {K : Type} [Field K] : ((-1 : Int) : K) = -1 := by
  change IntCast.intCast (Int.negSucc 0) = -(1 : K)
  rw [AddGroupWithOne.intCast_negSucc, Nat.zero_add, Nat.cast_one]

private lemma signPow_two (K : Type) [Field K] : signPow K 2 = 1 := by
  simp [signPow]

private lemma sumFin_congr {K : Type} [Field K] :
    ∀ {n : Nat} {f g : Fin n → K}, (∀ i, f i = g i) → sumFin n f = sumFin n g
  | 0, _, _, _ => rfl
  | _ + 1, _, _, h => by
    simp only [sumFin]
    rw [sumFin_congr (fun i => h i.castSucc), h (Fin.last _)]

private lemma sumFin_mul_left {K : Type} [Field K] (c : K) :
    ∀ {n : Nat} (f : Fin n → K),
      c * sumFin n f = sumFin n (fun i => c * f i)
  | 0, _ => by simp [sumFin]
  | _ + 1, f => by
    simp only [sumFin, mul_add]
    rw [sumFin_mul_left c (fun i => f i.castSucc)]

private lemma sumFin_tail_zero {K : Type} [Field K] :
    ∀ {n : Nat} (f : Fin (n + 1) → K),
      (∀ i : Fin (n + 1), 0 < i.1 → f i = 0) →
      sumFin (n + 1) f = f ⟨0, Nat.zero_lt_succ n⟩
  | 0, f, _ => by
    simp only [sumFin, zero_add]
    rfl
  | n + 1, f, h => by
    simp only [sumFin]
    have hlast : f (Fin.last (n + 1)) = 0 := h (Fin.last (n + 1)) (Nat.zero_lt_succ n)
    rw [hlast, add_zero]
    exact sumFin_tail_zero (fun i => f i.castSucc) (fun i hi => h i.castSucc hi)

private lemma sumFinInt_congr :
    ∀ {n : Nat} {f g : Fin n → Int}, (∀ i, f i = g i) → sumFinInt n f = sumFinInt n g
  | 0, _, _, _ => rfl
  | _ + 1, _, _, h => by
    simp only [sumFinInt]
    rw [sumFinInt_congr (fun i => h i.castSucc), h (Fin.last _)]

private lemma sumFinInt_zero :
    ∀ {n : Nat} (f : Fin n → Int), (∀ i, f i = 0) → sumFinInt n f = 0
  | 0, _, _ => rfl
  | _ + 1, f, h => by
    simp only [sumFinInt]
    rw [sumFinInt_zero (fun i => f i.castSucc) (fun i => h i.castSucc), h (Fin.last _)]
    omega

private lemma sumFinInt_add :
    ∀ {n : Nat} (f g : Fin n → Int),
      sumFinInt n (fun i => f i + g i) = sumFinInt n f + sumFinInt n g
  | 0, _, _ => by simp [sumFinInt]
  | _ + 1, f, g => by
    simp only [sumFinInt]
    rw [sumFinInt_add (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

private lemma sumFinInt_neg :
    ∀ {n : Nat} (f : Fin n → Int),
      sumFinInt n (fun i => -f i) = -sumFinInt n f
  | 0, _ => by simp [sumFinInt]
  | _ + 1, f => by
    simp only [sumFinInt]
    rw [sumFinInt_neg (fun i => f i.castSucc)]
    omega

private lemma sumFinInt_swap :
    ∀ {m n : Nat} (f : Fin m → Fin n → Int),
      sumFinInt m (fun i => sumFinInt n (fun j => f i j)) =
        sumFinInt n (fun j => sumFinInt m (fun i => f i j))
  | 0, n, _ => by
    simp only [sumFinInt]
    symm
    exact sumFinInt_zero _ (fun _ => rfl)
  | m + 1, n, f => by
    simp only [sumFinInt]
    rw [sumFinInt_swap (fun i j => f i.castSucc j)]
    rw [← sumFinInt_add]

private lemma intSignPow_eq_one_or_neg_one (e : Int) :
    intSignPow e = 1 ∨ intSignPow e = -1 := by
  unfold intSignPow
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma intSignPow_zero : intSignPow 0 = 1 := by
  decide

private lemma intSignPow_add (a b : Int) :
    intSignPow (a + b) = intSignPow a * intSignPow b := by
  unfold intSignPow
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    (have hab : (a + b) % 2 = (a % 2 + b % 2) % 2 := by omega) <;>
    simp [ha, hb, hab]

private lemma intSignPow_neg (a : Int) : intSignPow (-a) = intSignPow a := by
  unfold intSignPow
  have h : (-a) % 2 = 0 ↔ a % 2 = 0 := by omega
  by_cases ha : a % 2 = 0
  · simp [ha, h.mpr ha]
  · simp [ha]

private lemma intSignPow_nat_cast {K : Type} [Field K] :
    ∀ n : Nat, (intSignPow (n : Int) : K) = signPow K n
  | 0 => by
    simp only [intSignPow, signPow]
    exact intCast_one_K
  | n + 1 => by
    have hcase : intSignPow (n : Int) = 1 ∨ intSignPow (n : Int) = -1 :=
      intSignPow_eq_one_or_neg_one (n : Int)
    have hstep : intSignPow ((n + 1 : Nat) : Int) = -intSignPow (n : Int) := by
      unfold intSignPow
      by_cases hn : (n : Int) % 2 = 0
      · have h1 : ((n + 1 : Nat) : Int) % 2 ≠ 0 := by omega
        rw [if_pos hn, if_neg h1]
      · have h1 : ((n + 1 : Nat) : Int) % 2 = 0 := by omega
        rw [if_neg hn, if_pos h1]
        rfl
    have ih := intSignPow_nat_cast (K := K) n
    rw [hstep]
    change _ = -signPow K n
    rw [← ih]
    rcases hcase with h1 | h1
    · rw [h1, intCast_neg_one_K, intCast_one_K]
    · rw [h1, intCast_neg_one_K]
      change ((1 : Int) : K) = - -1
      rw [intCast_one_K, neg_neg]

/-! ## Section 2: Self-Dual Conformal Vertex Algebra Proofs -/

private lemma cast_zero_vec {K : Type} [Field K] (A : ConformalVA K)
    {m n : Nat} (h : m = n) : h ▸ A.V.zero m = A.V.zero n := by
  cases h; rfl

private lemma iterL1_omega_pos {K : Type} [Field K] (A : ConformalVA K) :
    ∀ (j : Nat) (hj : j ≤ 2), 0 < j →
      iterL1 A 2 j hj A.omega = A.V.zero (2 - j)
  | 0, _, h0 => absurd h0 (Nat.lt_irrefl 0)
  | 1, _, _ => by
    simpa [iterL1, virL1] using A.L1_omega
  | 2, _, _ => by
    simp only [iterL1, virL1]
    have h1 : A.mode 2 2 1 A.omega A.omega = A.V.zero 1 := A.L1_omega
    rw [h1]
    exact A.mode_zero_right 2 1 0 A.omega
  | _ + 3, hj, _ => by omega

private lemma iterL1_shift_gen {K : Type} [Field K] (A : ConformalVA K) :
    ∀ (k a : Nat) (hk : k ≤ a) (v : A.V.piece (a + 1)),
      (by omega : a + 1 - (k + 1) = a - k) ▸
        iterL1 A (a + 1) (k + 1) (Nat.succ_le_succ hk) v =
        iterL1 A a k hk (virL1 A a v)
  | 0, _, _, _ => rfl
  | k + 1, a, hk, v => by
    have hprev := iterL1_shift_gen A k a (Nat.le_of_succ_le hk) v
    have heq2 : a + 1 - (k + 2) = a - (k + 1) := by omega
    have hsub : ∀ {m n : Nat} (hm : m = n) (x : A.V.piece (m + 1)) (y : A.V.piece (n + 1)),
        (congrArg (· + 1) hm ▸ x = y) →
        hm ▸ virL1 A m x = virL1 A n y := by
      intro m n hm x y hxy
      cases hm
      exact congrArg (virL1 A m) hxy
    change heq2 ▸ virL1 A (a + 1 - (k + 2))
        ((by omega : a + 1 - (k + 1) = (a + 1 - (k + 2)) + 1) ▸
          iterL1 A (a + 1) (k + 1) (Nat.le_of_succ_le (Nat.succ_le_succ hk)) v) =
      virL1 A (a - (k + 1))
        ((by omega : a - k = (a - (k + 1)) + 1) ▸
          iterL1 A a k (Nat.le_of_succ_le hk) (virL1 A a v))
    apply hsub heq2
    have haux : ∀ {p q r : Nat} (hpq : p = q) (hqr : q = r) (z : A.V.piece p),
        hqr ▸ (hpq ▸ z) = (hpq.trans hqr) ▸ z := by
      intro p q r hpq hqr z
      cases hpq; cases hqr; rfl
    rw [haux, ← hprev, haux]

private lemma dualMap_Lm1_adj {K : Type} [Field K] (S : SelfDualConformalVA K)
    (n : Nat) (u : S.toConformalVA.V.piece (n + 1)) (w : S.toConformalVA.V.piece n) :
    (S.dualMap (n + 1) u).toFun
      (S.toConformalVA.mode 2 n (n + 1) S.toConformalVA.omega w) =
      (S.dualMap n (virL1 S.toConformalVA n u)).toFun w := by
  unfold virL1
  have hhom := S.dualMap_module_hom 2 (n + 1) n S.toConformalVA.omega u w
  rw [← hhom]
  unfold contragredientModeFun
  rw [sumFin_tail_zero]
  · simp [signPow_two, factNat, iterL1, inv_one_K]
  · intro i hi
    have hzero := iterL1_omega_pos S.toConformalVA i.1 (Nat.le_of_lt_succ i.2) hi
    rw [hzero, S.toConformalVA.mode_zero_left, (S.dualMap (n + 1) u).map_zero, mul_zero]

private lemma dualMap_iterLm1_adj {K : Type} [Field K] (S : SelfDualConformalVA K) :
    ∀ (b j : Nat) (u : S.toConformalVA.V.piece (b + j)) (w : S.toConformalVA.V.piece b),
      (S.dualMap (b + j) u).toFun
        (iterLm1 S.toConformalVA.V S.toConformalVA.mode S.toConformalVA.omega b j w) =
        (S.dualMap b
          ((by omega : b + j - j = b) ▸
            iterL1 S.toConformalVA (b + j) j (Nat.le_add_left j b) u)).toFun w
  | b, 0, u, w => by
    simp [iterLm1, iterL1]
  | b, j + 1, u, w => by
    simp only [iterLm1]
    have h1 := dualMap_Lm1_adj S (b + j) u
      (iterLm1 S.toConformalVA.V S.toConformalVA.mode S.toConformalVA.omega b j w)
    change (S.dualMap (b + j + 1) u).toFun
        (S.toConformalVA.mode 2 (b + j) (b + j + 1) S.toConformalVA.omega
          (iterLm1 S.toConformalVA.V S.toConformalVA.mode S.toConformalVA.omega b j w)) = _
    rw [h1, dualMap_iterLm1_adj S b j (virL1 S.toConformalVA (b + j) u) w]
    have hsh := iterL1_shift_gen S.toConformalVA j (b + j) (Nat.le_add_left j b) u
    rw [← hsh]
    have haux : ∀ {p q r : Nat} (hpq : p = q) (hqr : q = r) (z : S.toConformalVA.V.piece p),
        hqr ▸ (hpq ▸ z) = (hpq.trans hqr) ▸ z := by
      intro p q r hpq hqr z
      cases hpq; cases hqr; rfl
    rw [haux]
    rfl

private lemma iterL1_cast_eq {K : Type} [Field K] (A : ConformalVA K)
    {a b : Nat} (hab : a = b) (j : Nat) (ha : j ≤ a) (hb : j ≤ b) (u : A.V.piece a) :
    (congrArg (· - j) hab ▸ iterL1 A a j ha u) = iterL1 A b j hb (hab ▸ u) := by
  cases hab; rfl

private lemma selfDual_vacuum_formula {K : Type} [Field K]
    (S : SelfDualConformalVA K) (a : Nat) (u : S.toConformalVA.V.piece a) :
    contragredientModeFun S.toConformalVA a a 0 u (S.dualMap a u) S.toConformalVA.vac =
      signPow K a * sumFin (a + 1) (fun j =>
        ((factNat j.1 : K)⁻¹) * ((factNat j.1 : K)⁻¹) *
          (S.dualMap (a - j.1)
            (iterL1 S.toConformalVA a j.1 (Nat.le_of_lt_succ j.2) u)).toFun
            (iterL1 S.toConformalVA a j.1 (Nat.le_of_lt_succ j.2) u)) := by
  unfold contragredientModeFun
  rw [sumFin_mul_left]
  apply sumFin_congr
  intro j
  have hj : j.1 ≤ a := Nat.le_of_lt_succ j.2
  have hadd : a - j.1 + j.1 = a := Nat.sub_add_cancel hj
  have hmode :
      (S.dualMap a u).toFun
        (S.toConformalVA.mode (a - j.1) 0 a (iterL1 S.toConformalVA a j.1 hj u) S.toConformalVA.vac) =
      (S.dualMap (a - j.1 + j.1) (hadd.symm ▸ u)).toFun
        (S.toConformalVA.mode (a - j.1) 0 (a - j.1 + j.1)
          (iterL1 S.toConformalVA a j.1 hj u) S.toConformalVA.vac) := by
    have haux : ∀ {m n : Nat} (h : m = n) (x : S.toConformalVA.V.piece m)
        (y : S.toConformalVA.V.piece (a - j.1)),
        (S.dualMap m x).toFun (S.toConformalVA.mode (a - j.1) 0 m y S.toConformalVA.vac) =
        (S.dualMap n (h ▸ x)).toFun (S.toConformalVA.mode (a - j.1) 0 n y S.toConformalVA.vac) := by
      intro m n h x y
      cases h; rfl
    exact haux hadd.symm u (iterL1 S.toConformalVA a j.1 hj u)
  rw [hmode, S.toConformalVA.vac_translation (a - j.1) j.1,
    (S.dualMap (a - j.1 + j.1) (hadd.symm ▸ u)).map_smul,
    dualMap_iterLm1_adj S (a - j.1) j.1 (hadd.symm ▸ u) (iterL1 S.toConformalVA a j.1 hj u)]
  have hiter :
      ((by omega : a - j.1 + j.1 - j.1 = a - j.1) ▸
        iterL1 S.toConformalVA (a - j.1 + j.1) j.1 (Nat.le_add_left j.1 (a - j.1)) (hadd.symm ▸ u)) =
      iterL1 S.toConformalVA a j.1 hj u := by
    rw [← iterL1_cast_eq S.toConformalVA hadd.symm j.1 hj (Nat.le_add_left j.1 (a - j.1)) u]
    have htr : ∀ {m n : Nat} (h1 : m = n) (h2 : n = m) (x : S.toConformalVA.V.piece m),
        (h2 ▸ (h1 ▸ x)) = x := by
      intro m n h1 h2 x
      cases h1; rfl
    exact htr (congrArg (· - j.1) hadd.symm) (by omega) (iterL1 S.toConformalVA a j.1 hj u)
  rw [hiter]
  simp only [mul_assoc]

private lemma iterL1_quasiPrimary_pos {K : Type} [Field K] (A : ConformalVA K) :
    ∀ (a : Nat) (u : A.V.piece a), IsQuasiPrimary A a u →
      ∀ (j : Nat) (hj : j ≤ a), 0 < j → iterL1 A a j hj u = A.V.zero (a - j)
  | 0, _, _, _, hj, _ => by omega
  | a + 1, u, hu, 0, _, h0 => absurd h0 (Nat.lt_irrefl 0)
  | a + 1, u, hu, 1, _, _ => by
    unfold IsQuasiPrimary at hu
    simpa [iterL1] using hu
  | a + 1, u, hu, j + 2, hj, _ => by
    have hprev := iterL1_quasiPrimary_pos A (a + 1) u hu (j + 1) (Nat.le_of_succ_le hj) (Nat.zero_lt_succ j)
    change virL1 A (a + 1 - (j + 2))
      ((by omega : a + 1 - (j + 1) = (a + 1 - (j + 2)) + 1) ▸
        iterL1 A (a + 1) (j + 1) (Nat.le_of_succ_le hj) u) = A.V.zero (a + 1 - (j + 2))
    rw [hprev, cast_zero_vec A]
    exact A.mode_zero_right 2 (a + 1 - (j + 2) + 1) (a + 1 - (j + 2)) A.omega

private lemma selfDual_quasiPrimary_formula {K : Type} [Field K]
    (S : SelfDualConformalVA K) (a : Nat) (u : S.toConformalVA.V.piece a)
    (hu : IsQuasiPrimary S.toConformalVA a u) :
    (∀ (c : Nat) (w : S.toConformalVA.V.piece c),
      contragredientModeFun S.toConformalVA a a c u (S.dualMap a u) w =
        signPow K a * (S.dualMap a u).toFun (S.toConformalVA.mode a c a u w)) ∧
    contragredientModeFun S.toConformalVA a a 0 u (S.dualMap a u) S.toConformalVA.vac =
      signPow K a * (S.dualMap a u).toFun u := by
  have h1 : ∀ (c : Nat) (w : S.toConformalVA.V.piece c),
      contragredientModeFun S.toConformalVA a a c u (S.dualMap a u) w =
        signPow K a * (S.dualMap a u).toFun (S.toConformalVA.mode a c a u w) := by
    intro c w
    unfold contragredientModeFun
    rw [sumFin_tail_zero]
    · simp [factNat, iterL1, inv_one_K]
    · intro i hi
      rw [iterL1_quasiPrimary_pos S.toConformalVA a u hu i.1 (Nat.le_of_lt_succ i.2) hi,
        S.toConformalVA.mode_zero_left, (S.dualMap a u).map_zero, mul_zero]
  refine ⟨h1, ?_⟩
  rw [h1 0 S.toConformalVA.vac]
  have hvac := S.toConformalVA.vac_translation a 0 u
  simp only [Nat.add_zero, factNat, Nat.cast_one, inv_one_K, iterLm1] at hvac
  rw [hvac, (S.dualMap a u).map_smul, one_mul]

/-! ## Section 3: Even Unimodular Lattice and Canonical 2-Cocycle Proofs -/

private lemma cocycleExp_zero_right {r : Nat} (L : EvenUnimodularLattice r) (α : Fin r → Int) :
    cocycleExp L α (fun _ => 0) = 0 := by
  unfold cocycleExp
  apply sumFinInt_zero
  intro i
  apply sumFinInt_zero
  intro j
  split <;> [simp; (split <;> simp)]

private lemma cocycleExp_zero_left {r : Nat} (L : EvenUnimodularLattice r) (α : Fin r → Int) :
    cocycleExp L (fun _ => 0) α = 0 := by
  unfold cocycleExp
  apply sumFinInt_zero
  intro i
  apply sumFinInt_zero
  intro j
  split <;> [simp; (split <;> simp)]

private lemma cocycleExp_add_left {r : Nat} (L : EvenUnimodularLattice r)
    (α β γ : Fin r → Int) :
    cocycleExp L (fun i => α i + β i) γ = cocycleExp L α γ + cocycleExp L β γ := by
  unfold cocycleExp
  rw [← sumFinInt_add]
  apply sumFinInt_congr
  intro i
  rw [← sumFinInt_add]
  apply sumFinInt_congr
  intro j
  split
  · rw [Int.add_mul, Int.add_mul]
  · split
    · rw [Int.mul_add, Int.add_mul]
    · omega

private lemma cocycleExp_add_right {r : Nat} (L : EvenUnimodularLattice r)
    (α β γ : Fin r → Int) :
    cocycleExp L α (fun i => β i + γ i) = cocycleExp L α β + cocycleExp L α γ := by
  unfold cocycleExp
  rw [← sumFinInt_add]
  apply sumFinInt_congr
  intro i
  rw [← sumFinInt_add]
  apply sumFinInt_congr
  intro j
  split
  · rw [Int.mul_add]
  · split
    · rw [Int.mul_add]
    · omega

private lemma cocycleExp_neg_right {r : Nat} (L : EvenUnimodularLattice r)
    (α β : Fin r → Int) :
    cocycleExp L α (fun i => -β i) = -cocycleExp L α β := by
  unfold cocycleExp
  rw [← sumFinInt_neg]
  apply sumFinInt_congr
  intro i
  rw [← sumFinInt_neg]
  apply sumFinInt_congr
  intro j
  split
  · rw [Int.mul_neg]
  · split
    · rw [Int.mul_neg]
    · omega

private lemma cocycleExp_add_swap {r : Nat} (L : EvenUnimodularLattice r)
    (α β : Fin r → Int) :
    cocycleExp L α β + cocycleExp L β α = bilinearForm L.gram α β := by
  unfold cocycleExp bilinearForm
  have hswap :
      sumFinInt r (fun i => sumFinInt r (fun j =>
        if i.1 < j.1 then β i * L.gram i j * α j
        else if i.1 = j.1 then (L.gram i i / 2) * β i * α i
        else 0)) =
      sumFinInt r (fun i => sumFinInt r (fun j =>
        if j.1 < i.1 then β j * L.gram j i * α i
        else if j.1 = i.1 then (L.gram j j / 2) * β j * α j
        else 0)) := sumFinInt_swap _
  rw [hswap, ← sumFinInt_add]
  apply sumFinInt_congr
  intro i
  rw [← sumFinInt_add]
  apply sumFinInt_congr
  intro j
  by_cases hlt : i.1 < j.1
  · have hnotlt : ¬ j.1 < i.1 := by omega
    have hne : j.1 ≠ i.1 := by omega
    simp [hlt, hnotlt, hne]
  · by_cases heq : i.1 = j.1
    · have hij : i = j := Fin.ext heq
      subst hij
      have heven := L.even_diag i
      have h2 : 2 * (L.gram i i / 2) = L.gram i i := by omega
      have hnl : ¬ i.1 < i.1 := Nat.lt_irrefl i.1
      rw [if_neg hnl, if_pos rfl, if_neg hnl, if_pos rfl]
      have hlhs :
          L.gram i i / 2 * α i * β i + L.gram i i / 2 * β i * α i =
            α i * (2 * (L.gram i i / 2)) * β i := by
        have hm1 : L.gram i i / 2 * β i * α i = L.gram i i / 2 * α i * β i := by
          rw [Int.mul_assoc, Int.mul_comm (β i) (α i), ← Int.mul_assoc]
        rw [hm1]
        have hm2 : L.gram i i / 2 * α i * β i + L.gram i i / 2 * α i * β i =
            (2 * (L.gram i i / 2)) * α i * β i := by
          have : (2 : Int) = 1 + 1 := rfl
          rw [this, Int.add_mul, Int.one_mul, Int.add_mul, Int.add_mul]
        rw [hm2, Int.mul_comm (2 * (L.gram i i / 2)) (α i)]
      rw [hlhs, h2]
    · have hgt : j.1 < i.1 := by omega
      simp only [hlt, heq, hgt, ite_false, ite_true, Int.zero_add]
      rw [L.symm j i, Int.mul_assoc, Int.mul_comm (L.gram i j) (α i),
        ← Int.mul_assoc, Int.mul_comm (β j) (α i), Int.mul_assoc,
        Int.mul_comm (β j) (L.gram i j), ← Int.mul_assoc]

private lemma bilinearForm_neg_right {r : Nat} (G : Fin r → Fin r → Int)
    (α β : Fin r → Int) :
    bilinearForm G α (fun i => -β i) = -bilinearForm G α β := by
  unfold bilinearForm
  rw [← sumFinInt_neg]
  apply sumFinInt_congr
  intro i
  rw [← sumFinInt_neg]
  apply sumFinInt_congr
  intro j
  rw [Int.mul_neg]

private lemma bilinearForm_zero_self {r : Nat} (G : Fin r → Fin r → Int) :
    bilinearForm G (fun _ => 0) (fun _ => 0) = 0 := by
  unfold bilinearForm
  apply sumFinInt_zero
  intro i
  apply sumFinInt_zero
  intro j
  simp

private lemma canonicalCocycle_laws {r : Nat} (L : EvenUnimodularLattice r)
    (α β γ : Fin r → Int) :
    (canonicalCocycle L α β = 1 ∨ canonicalCocycle L α β = -1) ∧
    canonicalCocycle L α (fun _ => 0) = 1 ∧
    canonicalCocycle L (fun _ => 0) α = 1 ∧
    canonicalCocycle L α β * canonicalCocycle L (fun i => α i + β i) γ =
      canonicalCocycle L α (fun i => β i + γ i) * canonicalCocycle L β γ ∧
    canonicalCocycle L α β * canonicalCocycle L β α =
      intSignPow (bilinearForm L.gram α β) := by
  refine ⟨intSignPow_eq_one_or_neg_one _, ?_, ?_, ?_, ?_⟩
  · simp [canonicalCocycle, cocycleExp_zero_right, intSignPow_zero]
  · simp [canonicalCocycle, cocycleExp_zero_left, intSignPow_zero]
  · unfold canonicalCocycle
    rw [← intSignPow_add, ← intSignPow_add, cocycleExp_add_left, cocycleExp_add_right]
    congr 1
    omega
  · unfold canonicalCocycle
    rw [← intSignPow_add, cocycleExp_add_swap]

/-! ## Section 4: Heisenberg Creation Algebra `HeisPoly K` and Schur Polynomials -/

private def IsPoly {K : Type} [Field K] (p : HeisPoly K) : Prop :=
  ∀ m, trimZeros m ≠ m → p m = 0

private lemma trimZeros_idemp : ∀ m : List Nat, trimZeros (trimZeros m) = trimZeros m
  | [] => rfl
  | a :: rest => by
    simp only [trimZeros]
    split
    · rfl
    · rename_i h
      simp only [trimZeros, trimZeros_idemp rest]
      rw [if_neg h]

private lemma genExp_canon : ∀ n : Nat, trimZeros (genExp n) = genExp n
  | 0 => rfl
  | n + 1 => by
    have hne : genExp n ≠ [] := by cases n <;> simp [genExp]
    simp [genExp, trimZeros, genExp_canon n, hne]

private lemma isPoly_gen {K : Type} [Field K] (n : Nat) : IsPoly (hGen (K := K) n) := by
  intro m hm
  unfold hGen
  have hne : m ≠ genExp n := fun h => hm (by rw [h, genExp_canon])
  simp [hne]

private lemma hAdd_comm {K : Type} [Field K] (p q : HeisPoly K) : hAdd p q = hAdd q p := by
  funext m; exact add_comm (p m) (q m)

private lemma hAdd_assoc {K : Type} [Field K] (p q r : HeisPoly K) :
    hAdd (hAdd p q) r = hAdd p (hAdd q r) := by
  funext m; exact add_assoc (p m) (q m) (r m)

private lemma hZero_add {K : Type} [Field K] (p : HeisPoly K) : hAdd hZero p = p := by
  funext m; exact zero_add (p m)

private lemma hAdd_zero {K : Type} [Field K] (p : HeisPoly K) : hAdd p hZero = p := by
  funext m; exact add_zero (p m)

private lemma hSmul_add {K : Type} [Field K] (c : K) (p q : HeisPoly K) :
    hSmul c (hAdd p q) = hAdd (hSmul c p) (hSmul c q) := by
  funext m; exact mul_add c (p m) (q m)

private lemma hAdd_smul {K : Type} [Field K] (c d : K) (p : HeisPoly K) :
    hSmul (c + d) p = hAdd (hSmul c p) (hSmul d p) := by
  funext m; exact add_mul c d (p m)

private lemma hSmul_smul {K : Type} [Field K] (c d : K) (p : HeisPoly K) :
    hSmul c (hSmul d p) = hSmul (c * d) p := by
  funext m; exact (mul_assoc c d (p m)).symm

private lemma hOne_smul {K : Type} [Field K] (p : HeisPoly K) : hSmul 1 p = p := by
  funext m; exact one_mul (p m)

private lemma hZero_smul {K : Type} [Field K] (p : HeisPoly K) : hSmul 0 p = hZero := by
  funext m; exact zero_mul (p m)

private lemma hSmul_zero {K : Type} [Field K] (c : K) : hSmul c (hZero (K := K)) = hZero := by
  funext m; exact mul_zero c

private lemma foldl_add_shift {K : Type} [Field K] {α : Type} (f : α → K) :
    ∀ (l : List α) (init : K),
      l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0
  | [], init => by simp
  | x :: xs, init => by
    simp only [List.foldl]
    rw [foldl_add_shift f xs (init + f x), foldl_add_shift f xs (0 + f x), zero_add, add_assoc]

private lemma foldl_add_append {K : Type} [Field K] {α : Type} (f : α → K)
    (l₁ l₂ : List α) :
    (l₁ ++ l₂).foldl (fun acc x => acc + f x) 0 =
      l₁.foldl (fun acc x => acc + f x) 0 + l₂.foldl (fun acc x => acc + f x) 0 := by
  rw [List.foldl_append, foldl_add_shift]

private lemma foldl_add_map {K : Type} [Field K] {α β : Type} (g : α → β) (f : β → K) :
    ∀ (l : List α),
      (l.map g).foldl (fun acc x => acc + f x) 0 = l.foldl (fun acc x => acc + f (g x)) 0
  | [] => rfl
  | x :: xs => by
    simp only [List.map, List.foldl]
    rw [foldl_add_shift f (xs.map g), foldl_add_shift (fun y => f (g y)) xs, foldl_add_map g f xs]

private lemma foldl_add_flatMap {K : Type} [Field K] {α β : Type}
    (g : α → List β) (f : β → K) :
    ∀ (l : List α),
      (l.flatMap g).foldl (fun acc x => acc + f x) 0 =
        l.foldl (fun acc a => acc + (g a).foldl (fun acc' b => acc' + f b) 0) 0
  | [] => rfl
  | x :: xs => by
    simp only [List.flatMap_cons, List.foldl]
    rw [foldl_add_append, foldl_add_flatMap g f xs]
    rw [foldl_add_shift (fun a => (g a).foldl (fun acc' b => acc' + f b) 0) xs
      (0 + (g x).foldl (fun acc' b => acc' + f b) 0), zero_add]

private lemma foldl_add_congr {K : Type} [Field K] {α : Type} {f g : α → K} :
    ∀ (l : List α), (∀ x ∈ l, f x = g x) →
      l.foldl (fun acc x => acc + f x) 0 = l.foldl (fun acc x => acc + g x) 0
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.foldl]
    rw [foldl_add_shift f xs, foldl_add_shift g xs,
      h x List.mem_cons_self, foldl_add_congr xs (fun y hy => h y (List.mem_cons_of_mem x hy))]

private lemma foldl_add_zero {K : Type} [Field K] {α : Type} (f : α → K) :
    ∀ (l : List α), (∀ x ∈ l, f x = 0) →
      l.foldl (fun acc x => acc + f x) 0 = 0
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.foldl]
    rw [h x List.mem_cons_self, add_zero]
    exact foldl_add_zero f xs (fun y hy => h y (List.mem_cons_of_mem x hy))

private lemma foldl_add_distrib {K : Type} [Field K] {α : Type} (f g : α → K) :
    ∀ (l : List α),
      l.foldl (fun acc x => acc + (f x + g x)) 0 =
        l.foldl (fun acc x => acc + f x) 0 + l.foldl (fun acc x => acc + g x) 0
  | [] => by simp
  | x :: xs => by
    simp only [List.foldl]
    rw [foldl_add_shift (fun y => f y + g y) xs, foldl_add_shift f xs, foldl_add_shift g xs,
      foldl_add_distrib f g xs, zero_add, zero_add, zero_add]
    rw [add_assoc, ← add_assoc (g x), add_comm (g x), add_assoc, ← add_assoc]

private lemma foldl_mul_left {K : Type} [Field K] {α : Type} (c : K) (f : α → K) :
    ∀ (l : List α),
      l.foldl (fun acc x => acc + c * f x) 0 = c * l.foldl (fun acc x => acc + f x) 0
  | [] => by simp
  | x :: xs => by
    simp only [List.foldl]
    rw [foldl_add_shift (fun y => c * f y) xs, foldl_add_shift f xs, foldl_mul_left c f xs,
      zero_add, zero_add, mul_add]

private lemma foldl_mul_right {K : Type} [Field K] {α : Type} (c : K) (f : α → K) :
    ∀ (l : List α),
      l.foldl (fun acc x => acc + f x * c) 0 = l.foldl (fun acc x => acc + f x) 0 * c
  | [] => by simp
  | x :: xs => by
    simp only [List.foldl]
    rw [foldl_add_shift (fun y => f y * c) xs, foldl_add_shift f xs, foldl_mul_right c f xs,
      zero_add, zero_add, add_mul]

private lemma foldl_add_reverse {K : Type} [Field K] {α : Type} (f : α → K) :
    ∀ (l : List α),
      l.reverse.foldl (fun acc x => acc + f x) 0 = l.foldl (fun acc x => acc + f x) 0
  | [] => rfl
  | x :: xs => by
    simp only [List.reverse_cons, List.foldl]
    rw [foldl_add_append, foldl_add_reverse f xs]
    simp only [List.foldl, zero_add]
    rw [foldl_add_shift f xs (f x), add_comm]

private lemma foldl_swap_lists {K : Type} [Field K] {α β : Type}
    (l₁ : List α) (l₂ : List β) (F : α → β → K) :
    l₁.foldl (fun acc x => acc + l₂.foldl (fun acc' y => acc' + F x y) 0) 0 =
    l₂.foldl (fun acc' y => acc' + l₁.foldl (fun acc x => acc + F x y) 0) 0 := by
  induction l₁ with
  | nil =>
    simp only [List.foldl]
    symm
    exact foldl_add_zero _ l₂ (fun _ _ => rfl)
  | cons x xs ihx =>
    simp only [List.foldl]
    rw [foldl_add_shift _ xs, zero_add, ihx, ← foldl_add_distrib]
    apply foldl_add_congr
    intro y _
    rw [foldl_add_shift (fun z => F z y) xs (0 + F x y), zero_add]

private lemma range_reverse_map (a : Nat) :
    (List.range (a + 1)).reverse.map (fun i => a - i) = List.range (a + 1) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_reverse, List.getElem_range, List.length_range]
    simp only [List.length_range] at h2
    omega

private lemma foldl_range_symm {K : Type} [Field K] (a : Nat) (f : Nat → K) :
    (List.range (a + 1)).foldl (fun acc i => acc + f (a - i)) 0 =
      (List.range (a + 1)).foldl (fun acc i => acc + f i) 0 := by
  rw [← foldl_add_map (fun i => a - i) f, ← foldl_add_reverse, ← List.map_reverse,
    range_reverse_map]

private lemma foldl_subExps_swap {K : Type} [Field K] (f : List Nat → List Nat → K) :
    ∀ m : List Nat,
      (subExps m).foldl (fun acc p => acc + f (trimZeros p.1) (trimZeros p.2)) 0 =
        (subExps m).foldl (fun acc p => acc + f (trimZeros p.2) (trimZeros p.1)) 0
  | [] => by simp [subExps]
  | a :: rest => by
    simp only [subExps]
    rw [foldl_add_flatMap, foldl_add_flatMap]
    have hinner : ∀ i : Nat,
        ((subExps rest).map (fun p => (i :: p.1, (a - i) :: p.2))).foldl
          (fun acc p => acc + f (trimZeros p.1) (trimZeros p.2)) 0 =
        ((subExps rest).map (fun p => ((a - i) :: p.1, i :: p.2))).foldl
          (fun acc p => acc + f (trimZeros p.2) (trimZeros p.1)) 0 := by
      intro i
      rw [foldl_add_map, foldl_add_map]
      exact foldl_subExps_swap
        (fun x y => f (if i = 0 ∧ x = [] then [] else i :: x)
                      (if a - i = 0 ∧ y = [] then [] else (a - i) :: y)) rest
    have h1 :
        (List.range (a + 1)).foldl
          (fun acc i => acc + ((subExps rest).map (fun p => (i :: p.1, (a - i) :: p.2))).foldl
            (fun acc' p => acc' + f (trimZeros p.1) (trimZeros p.2)) 0) 0 =
        (List.range (a + 1)).foldl
          (fun acc i => acc + ((subExps rest).map (fun p => ((a - i) :: p.1, i :: p.2))).foldl
            (fun acc' p => acc' + f (trimZeros p.2) (trimZeros p.1)) 0) 0 := by
      apply foldl_add_congr
      intro i _
      exact hinner i
    rw [h1]
    have h2 :
        (List.range (a + 1)).foldl
          (fun acc i => acc + ((subExps rest).map (fun p => ((a - i) :: p.1, i :: p.2))).foldl
            (fun acc' p => acc' + f (trimZeros p.2) (trimZeros p.1)) 0) 0 =
        (List.range (a + 1)).foldl
          (fun acc i => acc + ((subExps rest).map (fun p => ((a - i) :: p.1, (a - (a - i)) :: p.2))).foldl
            (fun acc' p => acc' + f (trimZeros p.2) (trimZeros p.1)) 0) 0 := by
      apply foldl_add_congr
      intro i hi
      have hle : i ≤ a := Nat.le_of_lt_succ (List.mem_range.mp hi)
      have hsub : a - (a - i) = i := Nat.sub_sub_self hle
      rw [hsub]
    rw [h2]
    exact foldl_range_symm a (fun j =>
      ((subExps rest).map (fun p => (j :: p.1, (a - j) :: p.2))).foldl
        (fun acc' p => acc' + f (trimZeros p.2) (trimZeros p.1)) 0)

private lemma hMul_comm {K : Type} [Field K] (p q : HeisPoly K) : hMul p q = hMul q p := by
  funext m
  unfold hMul
  split
  · rw [foldl_subExps_swap (fun x y => p x * q y) m]
    apply foldl_add_congr
    intro pair _
    exact mul_comm _ _
  · rfl

private lemma hMul_zero_left {K : Type} [Field K] (q : HeisPoly K) : hMul hZero q = hZero := by
  funext m
  unfold hMul
  split
  · exact foldl_add_zero _ _ (fun _ _ => by simp [hZero])
  · rfl

private lemma hMul_zero_right {K : Type} [Field K] (p : HeisPoly K) : hMul p hZero = hZero := by
  rw [hMul_comm]; exact hMul_zero_left p

private lemma hMul_add_left {K : Type} [Field K] (p₁ p₂ q : HeisPoly K) :
    hMul (hAdd p₁ p₂) q = hAdd (hMul p₁ q) (hMul p₂ q) := by
  funext m
  by_cases hm : trimZeros m = m
  · simp only [hMul, hAdd, hm, ite_true]
    rw [← foldl_add_distrib]
    apply foldl_add_congr
    intro pair _
    exact add_mul _ _ _
  · simp only [hMul, hAdd, hm, ite_false, add_zero]

private lemma hMul_add_right {K : Type} [Field K] (p q₁ q₂ : HeisPoly K) :
    hMul p (hAdd q₁ q₂) = hAdd (hMul p q₁) (hMul p q₂) := by
  rw [hMul_comm, hMul_add_left, hMul_comm q₁ p, hMul_comm q₂ p]

private lemma hMul_smul_left {K : Type} [Field K] (c : K) (p q : HeisPoly K) :
    hMul (hSmul c p) q = hSmul c (hMul p q) := by
  funext m
  by_cases hm : trimZeros m = m
  · simp only [hMul, hSmul, hm, ite_true]
    rw [← foldl_mul_left]
    apply foldl_add_congr
    intro pair _
    exact mul_assoc _ _ _
  · simp only [hMul, hSmul, hm, ite_false, mul_zero]

private lemma hMul_smul_right {K : Type} [Field K] (c : K) (p q : HeisPoly K) :
    hMul p (hSmul c q) = hSmul c (hMul p q) := by
  rw [hMul_comm, hMul_smul_left, hMul_comm]

private lemma foldl_subExps_trimZeros {K : Type} [Field K] (f : List Nat → List Nat → K) :
    ∀ m : List Nat,
      (subExps (trimZeros m)).foldl (fun acc p => acc + f (trimZeros p.1) (trimZeros p.2)) 0 =
        (subExps m).foldl (fun acc p => acc + f (trimZeros p.1) (trimZeros p.2)) 0
  | [] => rfl
  | a :: rest => by
    have hcons :
        (subExps (a :: trimZeros rest)).foldl
          (fun acc p => acc + f (trimZeros p.1) (trimZeros p.2)) 0 =
        (subExps (a :: rest)).foldl
          (fun acc p => acc + f (trimZeros p.1) (trimZeros p.2)) 0 := by
      simp only [subExps]
      rw [foldl_add_flatMap, foldl_add_flatMap]
      apply foldl_add_congr
      intro i _
      rw [foldl_add_map, foldl_add_map]
      exact foldl_subExps_trimZeros
        (fun x y => f (if i = 0 ∧ x = [] then [] else i :: x)
                      (if a - i = 0 ∧ y = [] then [] else (a - i) :: y)) rest
    simp only [trimZeros]
    split
    · rename_i h
      rcases h with ⟨ha, ht⟩
      rw [← hcons, ha, ht]
      simp [subExps, trimZeros]
    · exact hcons

private lemma foldl_subExps_one_left {K : Type} [Field K] (p : HeisPoly K) :
    ∀ m : List Nat,
      (subExps m).foldl (fun acc pair => acc + hOne (trimZeros pair.1) * p (trimZeros pair.2)) 0 =
        p (trimZeros m)
  | [] => by simp [subExps, trimZeros, hOne]
  | a :: rest => by
    simp only [subExps]
    rw [foldl_add_flatMap]
    have hrange : List.range (a + 1) = 0 :: (List.range a).map (· + 1) := by
      rw [List.range_succ_eq_map]
    rw [hrange, List.foldl_cons, foldl_add_shift]
    have htail :
        ((List.range a).map (· + 1)).foldl
          (fun acc i => acc + ((subExps rest).map (fun pair => (i :: pair.1, (a - i) :: pair.2))).foldl
            (fun acc' pair => acc' + hOne (trimZeros pair.1) * p (trimZeros pair.2)) 0) 0 = 0 := by
      apply foldl_add_zero
      intro i hi
      rcases List.mem_map.mp hi with ⟨j, _, rfl⟩
      rw [foldl_add_map]
      apply foldl_add_zero
      intro pair _
      have hne : trimZeros ((j + 1) :: pair.1) ≠ [] := by
        simp [trimZeros]
      simp [hOne, hne]
    rw [htail, add_zero, zero_add, foldl_add_map]
    have h0 :
        (subExps rest).foldl
          (fun acc pair => acc + hOne (trimZeros (0 :: pair.1)) * p (trimZeros ((a - 0) :: pair.2))) 0 =
        (subExps rest).foldl
          (fun acc pair => acc + hOne (trimZeros pair.1) *
            (fun x => p (if a = 0 ∧ x = [] then [] else a :: x)) (trimZeros pair.2)) 0 := by
      apply foldl_add_congr
      intro pair _
      have h1 : trimZeros (0 :: pair.1) = [] ↔ trimZeros pair.1 = [] := by
        simp only [trimZeros]
        split
        · rename_i h; simp [h.2]
        · rename_i h
          constructor
          · intro hc; cases hc
          · intro ht; exact absurd ⟨True.intro, ht⟩ h
      have h2 : hOne (K := K) (trimZeros (0 :: pair.1)) = hOne (trimZeros pair.1) := by
        unfold hOne
        by_cases ht : trimZeros pair.1 = []
        · simp [ht, h1.mpr ht]
        · have ht' : trimZeros (0 :: pair.1) ≠ [] := fun hc => ht (h1.mp hc)
          simp [ht, ht']
      rw [h2, Nat.sub_zero]
      simp only [trimZeros]
    rw [h0, foldl_subExps_one_left (fun x => p (if a = 0 ∧ x = [] then [] else a :: x)) rest]
    simp only [trimZeros]

private lemma hMul_one_left {K : Type} [Field K] {p : HeisPoly K} (hp : IsPoly p) :
    hMul hOne p = p := by
  funext m
  unfold hMul
  split
  · rename_i hm
    rw [foldl_subExps_one_left p m, hm]
  · rename_i hm
    exact (hp m hm).symm

private lemma hMul_one_right {K : Type} [Field K] {p : HeisPoly K} (hp : IsPoly p) :
    hMul p hOne = p := by
  rw [hMul_comm]; exact hMul_one_left hp

private lemma foldl_flatMap_swap_range {K : Type} [Field K] :
    ∀ (a : Nat) (f : Nat → Nat → Nat → K),
      (List.range (a + 1)).foldl
        (fun acc ab => acc + (List.range (ab + 1)).foldl
          (fun acc' i => acc' + f i (ab - i) (a - ab)) 0) 0 =
      (List.range (a + 1)).foldl
        (fun acc i => acc + (List.range (a - i + 1)).foldl
          (fun acc' j => acc' + f i j (a - i - j)) 0) 0
  | 0, _ => by simp
  | a + 1, f => by
    have hlhs_split :
        (List.range (a + 2)).foldl
          (fun acc ab => acc + (List.range (ab + 1)).foldl
            (fun acc' i => acc' + f i (ab - i) (a + 1 - ab)) 0) 0 =
        (List.range (a + 1)).foldl
          (fun acc ab => acc + (List.range (ab + 1)).foldl
            (fun acc' i => acc' + f i (ab - i) (a + 1 - ab)) 0) 0 +
        (List.range (a + 2)).foldl
          (fun acc' i => acc' + f i (a + 1 - i) 0) 0 := by
      rw [List.range_succ, foldl_add_append]
      simp only [List.foldl, zero_add, Nat.sub_self]
      congr 1
      rw [List.range_succ]
    rw [hlhs_split]
    have hlhs :
        (List.range (a + 1)).foldl
          (fun acc ab => acc + (List.range (ab + 1)).foldl
            (fun acc' i => acc' + f i (ab - i) (a + 1 - ab)) 0) 0 =
        (List.range (a + 1)).foldl
          (fun acc i => acc + (List.range (a - i + 1)).foldl
            (fun acc' j => acc' + f i j (a - i - j + 1)) 0) 0 := by
      have h1 :
          (List.range (a + 1)).foldl
            (fun acc ab => acc + (List.range (ab + 1)).foldl
              (fun acc' i => acc' + f i (ab - i) (a + 1 - ab)) 0) 0 =
          (List.range (a + 1)).foldl
            (fun acc ab => acc + (List.range (ab + 1)).foldl
              (fun acc' i => acc' + (fun x y z => f x y (z + 1)) i (ab - i) (a - ab)) 0) 0 := by
        apply foldl_add_congr
        intro ab hab
        have hle : ab ≤ a := Nat.le_of_lt_succ (List.mem_range.mp hab)
        have hsub : a + 1 - ab = a - ab + 1 := by omega
        apply foldl_add_congr
        intro i _
        rw [hsub]
      rw [h1, foldl_flatMap_swap_range a (fun x y z => f x y (z + 1))]
    rw [hlhs]
    have hrhs_split :
        (List.range (a + 2)).foldl
          (fun acc i => acc + (List.range (a + 1 - i + 1)).foldl
            (fun acc' j => acc' + f i j (a + 1 - i - j)) 0) 0 =
        (List.range (a + 1)).foldl
          (fun acc i => acc + (List.range (a + 1 - i + 1)).foldl
            (fun acc' j => acc' + f i j (a + 1 - i - j)) 0) 0 +
        f (a + 1) 0 0 := by
      rw [List.range_succ, foldl_add_append]
      simp [List.foldl, Nat.sub_self, List.range_one]
    rw [hrhs_split]
    have hrhs :
        (List.range (a + 1)).foldl
          (fun acc i => acc + (List.range (a + 1 - i + 1)).foldl
            (fun acc' j => acc' + f i j (a + 1 - i - j)) 0) 0 =
        (List.range (a + 1)).foldl
          (fun acc i => acc + (List.range (a - i + 1)).foldl
            (fun acc' j => acc' + f i j (a - i - j + 1)) 0) 0 +
        (List.range (a + 1)).foldl
          (fun acc i => acc + f i (a + 1 - i) 0) 0 := by
      rw [← foldl_add_distrib]
      apply foldl_add_congr
      intro i hi
      have hle : i ≤ a := Nat.le_of_lt_succ (List.mem_range.mp hi)
      have hsub1 : a + 1 - i = a - i + 1 := by omega
      rw [hsub1, List.range_succ, foldl_add_append]
      simp only [List.foldl, zero_add]
      rw [Nat.sub_self]
      congr 1
      apply foldl_add_congr
      intro j hj
      have hjle : j ≤ a - i := Nat.le_of_lt_succ (List.mem_range.mp hj)
      have hsub2 : a - i + 1 - j = a - i - j + 1 := by omega
      rw [hsub2]
    rw [hrhs, add_assoc]
    congr 1
    rw [List.range_succ, foldl_add_append]
    simp only [List.foldl, zero_add, Nat.sub_self]

private lemma foldl_subExps_assoc {K : Type} [Field K] (p q r : HeisPoly K) :
    ∀ m : List Nat,
      (subExps m).foldl
        (fun acc pair => acc +
          ((subExps pair.1).foldl
            (fun acc' pair' => acc' + p (trimZeros pair'.1) * q (trimZeros pair'.2)) 0) *
          r (trimZeros pair.2)) 0 =
      (subExps m).foldl
        (fun acc pair => acc +
          p (trimZeros pair.1) *
          ((subExps pair.2).foldl
            (fun acc' pair' => acc' + q (trimZeros pair'.1) * r (trimZeros pair'.2)) 0)) 0
  | [] => by simp [subExps, trimZeros, mul_assoc]
  | a :: rest => by
    simp only [subExps]
    rw [foldl_add_flatMap, foldl_add_flatMap]
    have hL_match :
        (List.range (a + 1)).foldl
          (fun acc ab => acc + ((subExps rest).map (fun pair => (ab :: pair.1, (a - ab) :: pair.2))).foldl
            (fun acc' pair => acc' +
              ((subExps pair.1).foldl
                (fun acc'' pair' => acc'' + p (trimZeros pair'.1) * q (trimZeros pair'.2)) 0) *
              r (trimZeros pair.2)) 0) 0 =
        (List.range (a + 1)).foldl
          (fun acc ab => acc + (List.range (ab + 1)).foldl
            (fun acc' i => acc' +
              (subExps rest).foldl
                (fun acc'' pair => acc'' +
                  ((subExps pair.1).foldl
                    (fun acc''' pair' => acc''' +
                      p (trimZeros (i :: pair'.1)) * q (trimZeros ((ab - i) :: pair'.2))) 0) *
                  r (trimZeros ((a - ab) :: pair.2))) 0) 0) 0 := by
      apply foldl_add_congr
      intro ab _
      rw [foldl_add_map, ← foldl_swap_lists (subExps rest) (List.range (ab + 1))]
      apply foldl_add_congr
      intro pair _
      simp only [subExps]
      rw [foldl_add_flatMap, ← foldl_mul_right]
      apply foldl_add_congr
      intro i _
      rw [foldl_add_map]
    have hR_match :
        (List.range (a + 1)).foldl
          (fun acc i => acc + ((subExps rest).map (fun pair => (i :: pair.1, (a - i) :: pair.2))).foldl
            (fun acc' pair => acc' +
              p (trimZeros pair.1) *
              ((subExps pair.2).foldl
                (fun acc'' pair' => acc'' + q (trimZeros pair'.1) * r (trimZeros pair'.2)) 0)) 0) 0 =
        (List.range (a + 1)).foldl
          (fun acc i => acc + (List.range (a - i + 1)).foldl
            (fun acc' j => acc' +
              (subExps rest).foldl
                (fun acc'' pair => acc'' +
                  p (trimZeros (i :: pair.1)) *
                  ((subExps pair.2).foldl
                    (fun acc''' pair' => acc''' +
                      q (trimZeros (j :: pair'.1)) * r (trimZeros ((a - i - j) :: pair'.2))) 0)) 0) 0) 0 := by
      apply foldl_add_congr
      intro i _
      rw [foldl_add_map, ← foldl_swap_lists (subExps rest) (List.range (a - i + 1))]
      apply foldl_add_congr
      intro pair _
      simp only [subExps]
      rw [foldl_add_flatMap, ← foldl_mul_left]
      apply foldl_add_congr
      intro j _
      rw [foldl_add_map]
    rw [hL_match, hR_match]
    rw [foldl_flatMap_swap_range a (fun i j k =>
      (subExps rest).foldl
        (fun acc'' pair => acc'' +
          ((subExps pair.1).foldl
            (fun acc''' pair' => acc''' +
              p (trimZeros (i :: pair'.1)) * q (trimZeros (j :: pair'.2))) 0) *
          r (trimZeros (k :: pair.2))) 0)]
    apply foldl_add_congr
    intro i _
    apply foldl_add_congr
    intro j _
    exact foldl_subExps_assoc
      (fun x => p (if i = 0 ∧ x = [] then [] else i :: x))
      (fun x => q (if j = 0 ∧ x = [] then [] else j :: x))
      (fun x => r (if a - i - j = 0 ∧ x = [] then [] else (a - i - j) :: x)) rest

private lemma hMul_assoc {K : Type} [Field K] (p q r : HeisPoly K) :
    hMul (hMul p q) r = hMul p (hMul q r) := by
  funext m
  unfold hMul
  split
  · have h1 :
        (subExps m).foldl
          (fun acc pair => acc +
            (if trimZeros (trimZeros pair.1) = trimZeros pair.1 then
              (subExps (trimZeros pair.1)).foldl
                (fun acc' pair' => acc' + p (trimZeros pair'.1) * q (trimZeros pair'.2)) 0
            else 0) * r (trimZeros pair.2)) 0 =
        (subExps m).foldl
          (fun acc pair => acc +
            ((subExps pair.1).foldl
              (fun acc' pair' => acc' + p (trimZeros pair'.1) * q (trimZeros pair'.2)) 0) *
            r (trimZeros pair.2)) 0 := by
      apply foldl_add_congr
      intro pair _
      rw [if_pos (trimZeros_idemp pair.1), foldl_subExps_trimZeros (fun x y => p x * q y) pair.1]
    have h2 :
        (subExps m).foldl
          (fun acc pair => acc +
            p (trimZeros pair.1) *
            (if trimZeros (trimZeros pair.2) = trimZeros pair.2 then
              (subExps (trimZeros pair.2)).foldl
                (fun acc' pair' => acc' + q (trimZeros pair'.1) * r (trimZeros pair'.2)) 0
            else 0)) 0 =
        (subExps m).foldl
          (fun acc pair => acc +
            p (trimZeros pair.1) *
            ((subExps pair.2).foldl
              (fun acc' pair' => acc' + q (trimZeros pair'.1) * r (trimZeros pair'.2)) 0)) 0 := by
      apply foldl_add_congr
      intro pair _
      rw [if_pos (trimZeros_idemp pair.2), foldl_subExps_trimZeros (fun x y => q x * r y) pair.2]
    rw [h1, h2]
    exact foldl_subExps_assoc p q r m
  · rfl

/-! ### Formal Power Series Lemmas and `fkExpCoeff = schurPoly` -/

private lemma sumFinPoly_congr {K : Type} [Field K] :
    ∀ {n : Nat} {f g : Fin n → HeisPoly K}, (∀ i, f i = g i) →
      sumFinPoly n f = sumFinPoly n g
  | 0, _, _, _ => rfl
  | _ + 1, _, _, h => by
    simp only [sumFinPoly]
    rw [sumFinPoly_congr (fun i => h i.castSucc), h (Fin.last _)]

private lemma sumFinPoly_zero {K : Type} [Field K] :
    ∀ {n : Nat} (f : Fin n → HeisPoly K), (∀ i, f i = hZero) →
      sumFinPoly n f = hZero
  | 0, _, _ => rfl
  | _ + 1, f, h => by
    simp only [sumFinPoly]
    rw [sumFinPoly_zero (fun i => f i.castSucc) (fun i => h i.castSucc), h (Fin.last _), hZero_add]

private lemma sumFinPoly_add {K : Type} [Field K] :
    ∀ {n : Nat} (f g : Fin n → HeisPoly K),
      sumFinPoly n (fun i => hAdd (f i) (g i)) = hAdd (sumFinPoly n f) (sumFinPoly n g)
  | 0, _, _ => (hZero_add hZero).symm
  | n + 1, f, g => by
    simp only [sumFinPoly]
    rw [sumFinPoly_add (fun i => f i.castSucc) (fun i => g i.castSucc)]
    funext m
    simp only [hAdd]
    rw [add_assoc, ← add_assoc (sumFinPoly n (fun i => g i.castSucc) m),
      add_comm (sumFinPoly n (fun i => g i.castSucc) m), add_assoc, ← add_assoc]

private lemma sumFinPoly_smul {K : Type} [Field K] (c : K) :
    ∀ {n : Nat} (f : Fin n → HeisPoly K),
      hSmul c (sumFinPoly n f) = sumFinPoly n (fun i => hSmul c (f i))
  | 0, _ => hSmul_zero c
  | _ + 1, f => by
    simp only [sumFinPoly, hSmul_add]
    rw [sumFinPoly_smul c (fun i => f i.castSucc)]

private lemma sumFinPoly_mul_left {K : Type} [Field K] (p : HeisPoly K) :
    ∀ {n : Nat} (f : Fin n → HeisPoly K),
      hMul p (sumFinPoly n f) = sumFinPoly n (fun i => hMul p (f i))
  | 0, _ => hMul_zero_right p
  | _ + 1, f => by
    simp only [sumFinPoly, hMul_add_right]
    rw [sumFinPoly_mul_left p (fun i => f i.castSucc)]

private lemma sumFinPoly_mul_right {K : Type} [Field K] (p : HeisPoly K) :
    ∀ {n : Nat} (f : Fin n → HeisPoly K),
      hMul (sumFinPoly n f) p = sumFinPoly n (fun i => hMul (f i) p)
  | 0, _ => hMul_zero_left p
  | _ + 1, f => by
    simp only [sumFinPoly, hMul_add_left]
    rw [sumFinPoly_mul_right p (fun i => f i.castSucc)]

private lemma sumFinPoly_succ_front {K : Type} [Field K] :
    ∀ {n : Nat} (f : Fin (n + 1) → HeisPoly K),
      sumFinPoly (n + 1) f =
        hAdd (f ⟨0, Nat.zero_lt_succ n⟩) (sumFinPoly n (fun i => f i.succ))
  | 0, f => by
    simp only [sumFinPoly, hZero_add, hAdd_zero]
    rfl
  | n + 1, f => by
    change hAdd (sumFinPoly (n + 1) (fun i => f i.castSucc)) (f (Fin.last (n + 1))) =
      hAdd (f ⟨0, Nat.zero_lt_succ (n + 1)⟩)
        (hAdd (sumFinPoly n (fun i => f i.castSucc.succ)) (f (Fin.last n).succ))
    rw [sumFinPoly_succ_front (fun i => f i.castSucc), hAdd_assoc]
    rfl

private lemma sumFinPoly_rev {K : Type} [Field K] :
    ∀ {n : Nat} (f : Fin n → HeisPoly K),
      sumFinPoly n (fun i => f ⟨n - 1 - i.1, by omega⟩) = sumFinPoly n f
  | 0, _ => rfl
  | n + 1, f => by
    rw [sumFinPoly_succ_front]
    change hAdd (f ⟨n + 1 - 1 - 0, by omega⟩)
        (sumFinPoly n (fun i => f ⟨n + 1 - 1 - i.succ.1, by omega⟩)) =
      hAdd (sumFinPoly n (fun i => f i.castSucc)) (f (Fin.last n))
    have h0 : (⟨n + 1 - 1 - 0, by omega⟩ : Fin (n + 1)) = Fin.last n := by
      apply Fin.ext; simp
    rw [h0, hAdd_comm]
    congr 1
    have hrest :
        (fun i : Fin n => f ⟨n + 1 - 1 - i.succ.1, by omega⟩) =
        (fun i : Fin n => (fun j : Fin n => f j.castSucc) ⟨n - 1 - i.1, by omega⟩) := by
      funext i
      congr 1
      apply Fin.ext
      simp only [Fin.val_succ, Fin.castSucc_mk]
      omega
    rw [hrest]
    exact sumFinPoly_rev (fun j : Fin n => f j.castSucc)

private lemma sumFinPoly_swap {K : Type} [Field K] :
    ∀ {m n : Nat} (f : Fin m → Fin n → HeisPoly K),
      sumFinPoly m (fun i => sumFinPoly n (fun j => f i j)) =
        sumFinPoly n (fun j => sumFinPoly m (fun i => f i j))
  | 0, n, _ => by
    simp only [sumFinPoly]
    symm
    exact sumFinPoly_zero _ (fun _ => rfl)
  | m + 1, n, f => by
    simp only [sumFinPoly]
    rw [sumFinPoly_swap (fun i j => f i.castSucc j), ← sumFinPoly_add]

private lemma sumFinPoly_tri_swap {K : Type} [Field K] :
    ∀ (k : Nat) (F : Nat → Nat → Nat → HeisPoly K),
      sumFinPoly (k + 1) (fun a => sumFinPoly (a.1 + 1) (fun i => F i.1 (a.1 - i.1) (k - a.1))) =
      sumFinPoly (k + 1) (fun i => sumFinPoly (k - i.1 + 1) (fun j => F i.1 j.1 (k - i.1 - j.1)))
  | 0, F => by simp [sumFinPoly, hZero_add]
  | k + 1, F => by
    change hAdd
        (sumFinPoly (k + 1) (fun a => sumFinPoly (a.1 + 1) (fun i => F i.1 (a.1 - i.1) (k + 1 - a.1))))
        (sumFinPoly (k + 1 + 1) (fun i => F i.1 (k + 1 - i.1) (k + 1 - (k + 1)))) =
      hAdd
        (sumFinPoly (k + 1) (fun i => sumFinPoly (k + 1 - i.1 + 1) (fun j => F i.1 j.1 (k + 1 - i.1 - j.1))))
        (sumFinPoly (k + 1 - (k + 1) + 1) (fun j => F (k + 1) j.1 (k + 1 - (k + 1) - j.1)))
    have hlhs :
        sumFinPoly (k + 1) (fun a => sumFinPoly (a.1 + 1) (fun i => F i.1 (a.1 - i.1) (k + 1 - a.1))) =
        sumFinPoly (k + 1) (fun i => sumFinPoly (k - i.1 + 1) (fun j => F i.1 j.1 (k - i.1 - j.1 + 1))) := by
      have h1 :
          sumFinPoly (k + 1) (fun a => sumFinPoly (a.1 + 1) (fun i => F i.1 (a.1 - i.1) (k + 1 - a.1))) =
          sumFinPoly (k + 1) (fun a => sumFinPoly (a.1 + 1) (fun i => (fun x y z => F x y (z + 1)) i.1 (a.1 - i.1) (k - a.1))) := by
        apply sumFinPoly_congr
        intro a
        have hsub : k + 1 - a.1 = k - a.1 + 1 := by omega
        apply sumFinPoly_congr
        intro i
        rw [hsub]
      rw [h1, sumFinPoly_tri_swap k (fun x y z => F x y (z + 1))]
    have hrhs :
        sumFinPoly (k + 1) (fun i => sumFinPoly (k + 1 - i.1 + 1) (fun j => F i.1 j.1 (k + 1 - i.1 - j.1))) =
        hAdd
          (sumFinPoly (k + 1) (fun i => sumFinPoly (k - i.1 + 1) (fun j => F i.1 j.1 (k - i.1 - j.1 + 1))))
          (sumFinPoly (k + 1) (fun i => F i.1 (k + 1 - i.1) 0)) := by
      rw [← sumFinPoly_add]
      apply sumFinPoly_congr
      intro i
      have hsub1 : k + 1 - i.1 = k - i.1 + 1 := by omega
      have hcast_gen : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂) (g : Nat → HeisPoly K),
          sumFinPoly n₁ (fun j => g j.1) = sumFinPoly n₂ (fun j => g j.1) :=
        fun hn _ => by cases hn; rfl
      rw [hcast_gen (congrArg (· + 1) hsub1) (fun j => F i.1 j (k + 1 - i.1 - j))]
      change hAdd
          (sumFinPoly (k - i.1 + 1) (fun j => F i.1 j.1 (k + 1 - i.1 - j.1)))
          (F i.1 (k - i.1 + 1) (k + 1 - i.1 - (k - i.1 + 1))) = _
      have hlast : k + 1 - i.1 - (k - i.1 + 1) = 0 := by omega
      rw [hlast, ← hsub1]
      congr 1
      apply sumFinPoly_congr
      intro j
      have hsub2 : k + 1 - i.1 - j.1 = k - i.1 - j.1 + 1 := by omega
      rw [hsub2]
    rw [hlhs, hrhs, hAdd_assoc]
    congr 1
    have hcast0 : ∀ {n : Nat} (hn : n = 0) (g : Nat → HeisPoly K),
        sumFinPoly n (fun j => g j.1) = hZero := fun hn _ => by cases hn; rfl
    simp only [sumFinPoly, Fin.val_last, Fin.val_castSucc]
    rw [hcast0 (Nat.sub_self (k + 1)) (fun j => F (k + 1) j (k + 1 - (k + 1) - j)), hZero_add]
    simp only [Nat.sub_self]

private def fpsDeriv {K : Type} [Field K] (f : Nat → HeisPoly K) : Nat → HeisPoly K :=
  fun k => hSmul ((k + 1 : Nat) : K) (f (k + 1))

private lemma fpsMul_comm {K : Type} [Field K] (f g : Nat → HeisPoly K) :
    fpsMul f g = fpsMul g f := by
  funext k
  unfold fpsMul
  rw [← sumFinPoly_rev (fun j : Fin (k + 1) => hMul (f j.1) (g (k - j.1)))]
  apply sumFinPoly_congr
  intro j
  have h1 : k + 1 - 1 - j.1 = k - j.1 := by omega
  have h2 : k - (k - j.1) = j.1 := by omega
  simp only [h1, h2]
  exact hMul_comm _ _

private lemma fpsMul_assoc {K : Type} [Field K] (f g h : Nat → HeisPoly K) :
    fpsMul (fpsMul f g) h = fpsMul f (fpsMul g h) := by
  funext k
  unfold fpsMul
  have hL :
      sumFinPoly (k + 1) (fun a => hMul (sumFinPoly (a.1 + 1) (fun i => hMul (f i.1) (g (a.1 - i.1)))) (h (k - a.1))) =
      sumFinPoly (k + 1) (fun a => sumFinPoly (a.1 + 1) (fun i => hMul (hMul (f i.1) (g (a.1 - i.1))) (h (k - a.1)))) := by
    apply sumFinPoly_congr
    intro a
    exact sumFinPoly_mul_right _ _
  have hR :
      sumFinPoly (k + 1) (fun i => hMul (f i.1) (sumFinPoly (k - i.1 + 1) (fun j => hMul (g j.1) (h (k - i.1 - j.1))))) =
      sumFinPoly (k + 1) (fun i => sumFinPoly (k - i.1 + 1) (fun j => hMul (f i.1) (hMul (g j.1) (h (k - i.1 - j.1))))) := by
    apply sumFinPoly_congr
    intro i
    exact sumFinPoly_mul_left _ _
  rw [hL, hR, sumFinPoly_tri_swap k (fun x y z => hMul (hMul (f x) (g y)) (h z))]
  apply sumFinPoly_congr
  intro i
  apply sumFinPoly_congr
  intro j
  exact hMul_assoc _ _ _

private lemma fpsDeriv_mul {K : Type} [Field K] (f g : Nat → HeisPoly K) (k : Nat) :
    fpsDeriv (fpsMul f g) k =
      hAdd (fpsMul (fpsDeriv f) g k) (fpsMul f (fpsDeriv g) k) := by
  unfold fpsDeriv fpsMul
  rw [sumFinPoly_smul]
  have hsplit :
      sumFinPoly (k + 2) (fun j => hSmul ((k + 1 : Nat) : K) (hMul (f j.1) (g (k + 1 - j.1)))) =
      hAdd
        (sumFinPoly (k + 2) (fun j => hSmul (j.1 : K) (hMul (f j.1) (g (k + 1 - j.1)))))
        (sumFinPoly (k + 2) (fun j => hSmul ((k + 1 - j.1 : Nat) : K) (hMul (f j.1) (g (k + 1 - j.1))))) := by
    rw [← sumFinPoly_add]
    apply sumFinPoly_congr
    intro j
    have hadd : ((k + 1 : Nat) : K) = (j.1 : K) + ((k + 1 - j.1 : Nat) : K) := by
      have hn : k + 1 = j.1 + (k + 1 - j.1) := by omega
      rw [← natCast_add_K, ← hn]
    rw [hadd, hAdd_smul]
  rw [hsplit]
  congr 1
  · rw [sumFinPoly_succ_front]
    simp only [Nat.cast_zero, hZero_smul, hZero_add]
    apply sumFinPoly_congr
    intro j
    have hsub : k + 1 - (j.1 + 1) = k - j.1 := by omega
    simp only [Fin.val_succ, hsub, hMul_smul_left]
  · change hAdd
        (sumFinPoly (k + 1) (fun j => hSmul ((k + 1 - j.1 : Nat) : K) (hMul (f j.1) (g (k + 1 - j.1)))))
        (hSmul ((k + 1 - (k + 1) : Nat) : K) (hMul (f (k + 1)) (g (k + 1 - (k + 1))))) =
      sumFinPoly (k + 1) (fun j => hMul (f j.1) (hSmul ((k - j.1 + 1 : Nat) : K) (g (k - j.1 + 1))))
    simp only [Nat.sub_self, Nat.cast_zero, hZero_smul, hAdd_zero]
    apply sumFinPoly_congr
    intro j
    have hsub : k + 1 - j.1 = (k - j.1) + 1 := by omega
    rw [hsub, hMul_smul_right]

private lemma fpsMul_one_right {K : Type} [Field K] (f : Nat → HeisPoly K) :
    fpsMul f fpsOne = fun n => hMul (f n) hOne := by
  funext n
  unfold fpsMul
  change hAdd (sumFinPoly n (fun i : Fin n => hMul (f i.1) (fpsOne (n - i.1))))
    (hMul (f n) (fpsOne (n - n))) = hMul (f n) hOne
  have hpre : sumFinPoly n (fun i : Fin n => hMul (f i.1) (fpsOne (n - i.1))) = hZero := by
    apply sumFinPoly_zero
    intro i
    have hpos : ∃ d, n - i.1 = d + 1 := ⟨n - i.1 - 1, by omega⟩
    rcases hpos with ⟨d, hd⟩
    rw [hd]
    exact hMul_zero_right _
  rw [hpre, hZero_add, Nat.sub_self]
  rfl

private lemma fpsDeriv_pow {K : Type} [Field K] (f : Nat → HeisPoly K) :
    ∀ (m k : Nat),
      fpsDeriv (fpsPow f (m + 1)) k =
        hSmul ((m + 1 : Nat) : K) (fpsMul (fpsDeriv f) (fpsPow f m) k)
  | 0, k => by
    simp only [fpsPow]
    rw [fpsMul_one_right f, fpsMul_one_right (fpsDeriv f)]
    simp only [fpsDeriv, Nat.zero_add, Nat.cast_one, hOne_smul, hMul_smul_left]
  | m + 1, k => by
    change fpsDeriv (fpsMul f (fpsPow f (m + 1))) k = _
    rw [fpsDeriv_mul f (fpsPow f (m + 1)) k]
    have h2 : fpsMul f (fpsDeriv (fpsPow f (m + 1))) k =
        hSmul ((m + 1 : Nat) : K) (fpsMul (fpsDeriv f) (fpsPow f (m + 1)) k) := by
      have hfn : fpsDeriv (fpsPow f (m + 1)) =
          fun n => hSmul ((m + 1 : Nat) : K) (fpsMul (fpsDeriv f) (fpsPow f m) n) := by
        funext n; exact fpsDeriv_pow f m n
      rw [hfn]
      have hmul :
          fpsMul f (fun n => hSmul ((m + 1 : Nat) : K) (fpsMul (fpsDeriv f) (fpsPow f m) n)) k =
          hSmul ((m + 1 : Nat) : K) (fpsMul f (fpsMul (fpsDeriv f) (fpsPow f m)) k) := by
        unfold fpsMul
        rw [sumFinPoly_smul]
        apply sumFinPoly_congr
        intro j
        exact hMul_smul_right _ _ _
      rw [hmul, ← fpsMul_assoc, fpsMul_comm f (fpsDeriv f), fpsMul_assoc]
      rfl
    rw [h2]
    have h1 :
        hAdd (fpsMul (fpsDeriv f) (fpsPow f (m + 1)) k)
          (hSmul ((m + 1 : Nat) : K) (fpsMul (fpsDeriv f) (fpsPow f (m + 1)) k)) =
        hAdd (hSmul (1 : K) (fpsMul (fpsDeriv f) (fpsPow f (m + 1)) k))
          (hSmul ((m + 1 : Nat) : K) (fpsMul (fpsDeriv f) (fpsPow f (m + 1)) k)) := by
      rw [hOne_smul]
    rw [h1, ← hAdd_smul]
    congr 1
    rw [Nat.cast_succ (m + 1), add_comm]

private lemma fpsPow_creationCoeff_gt {K : Type} [Field K] :
    ∀ (m k : Nat), k < m → fpsPow (creationCoeff K) m k = hZero
  | 0, _, h => by omega
  | m + 1, k, h => by
    change fpsMul (creationCoeff K) (fpsPow (creationCoeff K) m) k = hZero
    unfold fpsMul
    apply sumFinPoly_zero
    intro j
    by_cases hj : j.1 = 0
    · rw [hj]; exact hMul_zero_left _
    · have hlt : k - j.1 < m := by omega
      rw [fpsPow_creationCoeff_gt m (k - j.1) hlt]
      exact hMul_zero_right _

private lemma fpsDeriv_creationCoeff {K : Type} [Field K] (hK : CharZeroK K) (j : Nat) :
    fpsDeriv (creationCoeff K) j = hGen j := by
  unfold fpsDeriv creationCoeff
  rw [hSmul_smul, mul_inv_cancel_K (hK j), hOne_smul]

private lemma fkExpCoeff_eq_schurPoly {K : Type} [Field K] (hK : CharZeroK K) :
    ∀ k : Nat, fkExpCoeff K k = schurPoly K k
  | 0 => by
    simp only [fkExpCoeff, sumFinPoly, Fin.val_last, factNat, fpsPow, fpsOne, Nat.cast_one,
      inv_one_K, hOne_smul, hZero_add, schurPoly]
  | k + 1 => by
    have hode :
        hSmul ((k + 1 : Nat) : K) (fkExpCoeff K (k + 1)) =
          sumFinPoly (k + 1) (fun j => hMul (hGen j.1) (fkExpCoeff K (k - j.1))) := by
      unfold fkExpCoeff
      rw [sumFinPoly_smul]
      rw [sumFinPoly_succ_front]
      have hm0 :
          hSmul ((k + 1 : Nat) : K) (hSmul ((factNat 0 : K)⁻¹) (fpsPow (creationCoeff K) 0 (k + 1))) =
            hZero := by
        simp [fpsPow, fpsOne, hSmul_zero]
      rw [hm0, hZero_add]
      have hterm :
          sumFinPoly (k + 1) (fun m : Fin (k + 1) =>
            hSmul ((k + 1 : Nat) : K) (hSmul ((factNat m.succ.1 : K)⁻¹)
              (fpsPow (creationCoeff K) m.succ.1 (k + 1)))) =
          sumFinPoly (k + 1) (fun m : Fin (k + 1) =>
            hSmul ((factNat m.1 : K)⁻¹)
              (fpsMul (fpsDeriv (creationCoeff K)) (fpsPow (creationCoeff K) m.1) k)) := by
        apply sumFinPoly_congr
        intro m
        simp only [Fin.val_succ]
        rw [hSmul_smul, mul_comm, ← hSmul_smul]
        change hSmul ((factNat (m.1 + 1) : K)⁻¹) (fpsDeriv (fpsPow (creationCoeff K) (m.1 + 1)) k) = _
        rw [fpsDeriv_pow (creationCoeff K) m.1 k, hSmul_smul]
        congr 1
        have hfac : (factNat (m.1 + 1) : K) = ((m.1 + 1 : Nat) : K) * (factNat m.1 : K) := by
          simp only [factNat]
          exact natCast_mul_K (m.1 + 1) (factNat m.1)
        have hfn : ∀ n : Nat, (factNat n : K) ≠ 0 := by
          intro n
          induction n with
          | zero => simpa [factNat] using hK 0
          | succ n ihn =>
            simp only [factNat]
            rw [natCast_mul_K]
            intro h
            have h1 := congrArg ((((n + 1 : Nat) : K)⁻¹) * ·) h
            rw [← mul_assoc, inv_mul_cancel_K (hK n), one_mul, mul_zero] at h1
            exact ihn h1
        rw [hfac, mul_inv_rev_K (hK m.1) (hfn m.1), mul_assoc, inv_mul_cancel_K (hK m.1), mul_one]
      rw [hterm]
      unfold fpsMul
      have hswap1 :
          sumFinPoly (k + 1) (fun m : Fin (k + 1) =>
            hSmul ((factNat m.1 : K)⁻¹)
              (sumFinPoly (k + 1) (fun j : Fin (k + 1) =>
                hMul (fpsDeriv (creationCoeff K) j.1) (fpsPow (creationCoeff K) m.1 (k - j.1))))) =
          sumFinPoly (k + 1) (fun j : Fin (k + 1) =>
            hMul (hGen j.1)
              (sumFinPoly (k + 1) (fun m : Fin (k + 1) =>
                hSmul ((factNat m.1 : K)⁻¹) (fpsPow (creationCoeff K) m.1 (k - j.1))))) := by
        have h1 :
            sumFinPoly (k + 1) (fun m : Fin (k + 1) =>
              hSmul ((factNat m.1 : K)⁻¹)
                (sumFinPoly (k + 1) (fun j : Fin (k + 1) =>
                  hMul (fpsDeriv (creationCoeff K) j.1) (fpsPow (creationCoeff K) m.1 (k - j.1))))) =
            sumFinPoly (k + 1) (fun m : Fin (k + 1) =>
              sumFinPoly (k + 1) (fun j : Fin (k + 1) =>
                hMul (hGen j.1) (hSmul ((factNat m.1 : K)⁻¹) (fpsPow (creationCoeff K) m.1 (k - j.1))))) := by
          apply sumFinPoly_congr
          intro m
          rw [sumFinPoly_smul]
          apply sumFinPoly_congr
          intro j
          rw [fpsDeriv_creationCoeff hK j.1, hMul_smul_right]
        rw [h1, sumFinPoly_swap]
        apply sumFinPoly_congr
        intro j
        rw [sumFinPoly_mul_left]
      rw [hswap1]
      apply sumFinPoly_congr
      intro j
      congr 1
      have htrunc : ∀ (n d : Nat) (f : Nat → HeisPoly K),
          (∀ m, n ≤ m → f m = hZero) →
          sumFinPoly (n + d) (fun m => f m.1) = sumFinPoly n (fun m => f m.1) := by
        intro n d f hf
        induction d with
        | zero => rfl
        | succ d ihd =>
          change hAdd (sumFinPoly (n + d) (fun m => f m.1)) (f (n + d)) = sumFinPoly n (fun m => f m.1)
          rw [hf (n + d) (Nat.le_add_right n d), hAdd_zero]
          exact ihd
      have hcast_gen : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂) (f : Nat → HeisPoly K),
          sumFinPoly n₁ (fun m => f m.1) = sumFinPoly n₂ (fun m => f m.1) := by
        intro n₁ n₂ hn f; cases hn; rfl
      have hsplitk : k + 1 = (k - j.1 + 1) + j.1 := by omega
      have hcast := hcast_gen hsplitk
        (fun m => hSmul ((factNat m : K)⁻¹) (fpsPow (creationCoeff K) m (k - j.1)))
      rw [hcast]
      exact htrunc (k - j.1 + 1) j.1
        (fun m => hSmul ((factNat m : K)⁻¹) (fpsPow (creationCoeff K) m (k - j.1)))
        (fun m hm => by rw [fpsPow_creationCoeff_gt m (k - j.1) (by omega), hSmul_zero])
    have hinv : fkExpCoeff K (k + 1) =
        hSmul (((k + 1 : Nat) : K)⁻¹) (hSmul ((k + 1 : Nat) : K) (fkExpCoeff K (k + 1))) := by
      rw [hSmul_smul, inv_mul_cancel_K (hK k), hOne_smul]
    rw [hinv, hode]
    simp only [schurPoly]
    congr 1
    apply sumFinPoly_congr
    intro j
    rw [fkExpCoeff_eq_schurPoly hK (k - j.1)]

private lemma schurPoly_explicit {K : Type} [Field K] (hK : CharZeroK K) :
    schurPoly K 0 = hOne ∧
    schurPoly K 1 = hGen 0 ∧
    schurPoly K 2 = hSmul ((2 : Nat) : K)⁻¹ (hAdd (hMul (hGen 0) (hGen 0)) (hGen 1)) ∧
    schurPoly K 3 = hSmul ((6 : Nat) : K)⁻¹
      (hAdd
        (hAdd (hMul (hGen 0) (hMul (hGen 0) (hGen 0)))
              (hSmul ((3 : Nat) : K) (hMul (hGen 0) (hGen 1))))
        (hSmul ((2 : Nat) : K) (hGen 2))) := by
  have hp0 : schurPoly K 0 = hOne := by simp [schurPoly]
  have hp1 : schurPoly K 1 = hGen 0 := by
    rw [schurPoly]
    simp only [sumFinPoly, Fin.val_last, Nat.zero_add, Nat.sub_zero, Nat.cast_one, inv_one_K,
      hOne_smul, hZero_add]
    rw [hp0]
    exact hMul_one_right (isPoly_gen (K := K) 0)
  have hp2 : schurPoly K 2 =
      hSmul ((2 : Nat) : K)⁻¹ (hAdd (hMul (hGen 0) (hGen 0)) (hGen 1)) := by
    rw [schurPoly]
    simp only [sumFinPoly, Fin.val_castSucc, Fin.val_last, Nat.sub_zero, Nat.sub_self,
      hZero_add]
    rw [hp1, hp0, hMul_one_right (isPoly_gen (K := K) 1)]
  have hp3 : schurPoly K 3 = hSmul ((6 : Nat) : K)⁻¹
      (hAdd
        (hAdd (hMul (hGen 0) (hMul (hGen 0) (hGen 0)))
              (hSmul ((3 : Nat) : K) (hMul (hGen 0) (hGen 1))))
        (hSmul ((2 : Nat) : K) (hGen 2))) := by
    have h2ne : ((2 : Nat) : K) ≠ 0 := hK 1
    have h3ne : ((3 : Nat) : K) ≠ 0 := hK 2
    have h6eq : ((6 : Nat) : K) = ((3 : Nat) : K) * ((2 : Nat) : K) := by
      exact natCast_mul_K 3 2
    rw [schurPoly]
    simp only [sumFinPoly, Fin.val_castSucc, Fin.val_last, Nat.sub_zero, Nat.sub_self,
      hZero_add]
    rw [hp2, hp1, hp0, hMul_one_right (isPoly_gen 2),
      hMul_smul_right, hMul_add_right, hMul_comm (hGen 1) (hGen 0)]
    rw [hSmul_add, hSmul_add, hSmul_smul, hSmul_add]
    rw [hSmul_add, hSmul_add, hSmul_smul, hSmul_smul]
    have hc1 : ((3 : Nat) : K)⁻¹ * ((2 : Nat) : K)⁻¹ = ((6 : Nat) : K)⁻¹ := by
      rw [h6eq, mul_inv_rev_K h3ne h2ne, mul_comm]
    have hc2 : ((6 : Nat) : K)⁻¹ * ((2 : Nat) : K) = ((3 : Nat) : K)⁻¹ := by
      rw [h6eq, mul_inv_rev_K h3ne h2ne, mul_comm (((2 : Nat) : K)⁻¹), mul_assoc,
        inv_mul_cancel_K h2ne, mul_one]
    have hc3 : ((6 : Nat) : K)⁻¹ * ((3 : Nat) : K) =
        ((6 : Nat) : K)⁻¹ + ((3 : Nat) : K)⁻¹ := by
      have h3 : ((3 : Nat) : K) = 1 + ((2 : Nat) : K) := by
        have : (3 : Nat) = 1 + 2 := rfl
        rw [this, natCast_add_K, Nat.cast_one]
      calc ((6 : Nat) : K)⁻¹ * ((3 : Nat) : K)
          = ((6 : Nat) : K)⁻¹ * (1 + ((2 : Nat) : K)) := by rw [h3]
        _ = ((6 : Nat) : K)⁻¹ + ((3 : Nat) : K)⁻¹ := by rw [mul_add, mul_one, hc2]
    rw [hc1, hc2, hc3, hAdd_smul]
    rw [← hAdd_assoc, hAdd_assoc (hSmul ((6 : Nat) : K)⁻¹ (hMul (hGen 0) (hMul (hGen 0) (hGen 0))))]
  exact ⟨hp0, hp1, hp2, hp3⟩

/-! ## Section 5: Concrete Rank-8 `E_8` Positive Definite Even Unimodular Lattice -/

private def e8Gram : Fin 8 → Fin 8 → Int := fun i j =>
  match i.1, j.1 with
  | 0, 0 => 2  | 0, 1 => -1
  | 1, 0 => -1 | 1, 1 => 2  | 1, 2 => -1
  | 2, 1 => -1 | 2, 2 => 2  | 2, 3 => -1
  | 3, 2 => -1 | 3, 3 => 2  | 3, 4 => -1
  | 4, 3 => -1 | 4, 4 => 2  | 4, 5 => -1 | 4, 7 => -1
  | 5, 4 => -1 | 5, 5 => 2  | 5, 6 => -1
  | 6, 5 => -1 | 6, 6 => 2
  | 7, 4 => -1 | 7, 7 => 2
  | _, _ => 0

private def e8GramInv : Fin 8 → Fin 8 → Int := fun i j =>
  match i.1, j.1 with
  | 0, 0 => 2  | 0, 1 => 3  | 0, 2 => 4  | 0, 3 => 5  | 0, 4 => 6  | 0, 5 => 4  | 0, 6 => 2  | 0, 7 => 3
  | 1, 0 => 3  | 1, 1 => 6  | 1, 2 => 8  | 1, 3 => 10 | 1, 4 => 12 | 1, 5 => 8  | 1, 6 => 4  | 1, 7 => 6
  | 2, 0 => 4  | 2, 1 => 8  | 2, 2 => 12 | 2, 3 => 15 | 2, 4 => 18 | 2, 5 => 12 | 2, 6 => 6  | 2, 7 => 9
  | 3, 0 => 5  | 3, 1 => 10 | 3, 2 => 15 | 3, 3 => 20 | 3, 4 => 24 | 3, 5 => 16 | 3, 6 => 8  | 3, 7 => 12
  | 4, 0 => 6  | 4, 1 => 12 | 4, 2 => 18 | 4, 3 => 24 | 4, 4 => 30 | 4, 5 => 20 | 4, 6 => 10 | 4, 7 => 15
  | 5, 0 => 4  | 5, 1 => 8  | 5, 2 => 12 | 5, 3 => 16 | 5, 4 => 20 | 5, 5 => 14 | 5, 6 => 7  | 5, 7 => 10
  | 6, 0 => 2  | 6, 1 => 4  | 6, 2 => 6  | 6, 3 => 8  | 6, 4 => 10 | 6, 5 => 7  | 6, 6 => 4  | 6, 7 => 5
  | 7, 0 => 3  | 7, 1 => 6  | 7, 2 => 9  | 7, 3 => 12 | 7, 4 => 15 | 7, 5 => 10 | 7, 6 => 5  | 7, 7 => 8
  | _, _ => 0

private lemma int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have := Int.mul_nonneg hn hn
    simpa [Int.neg_mul, Int.mul_neg] using this

private lemma int_sq_eq_zero {x : Int} (h : x * x = 0) : x = 0 := by
  rcases Int.mul_eq_zero.mp h with h1 | h1 <;> exact h1

private lemma e8_quad_expand (α : Fin 8 → Int) :
    bilinearForm e8Gram α α =
      2 * (α 0 * α 0) - 2 * (α 0 * α 1) +
      2 * (α 1 * α 1) - 2 * (α 1 * α 2) +
      2 * (α 2 * α 2) - 2 * (α 2 * α 3) +
      2 * (α 3 * α 3) - 2 * (α 3 * α 4) +
      2 * (α 4 * α 4) - 2 * (α 4 * α 5) - 2 * (α 4 * α 7) +
      2 * (α 5 * α 5) - 2 * (α 5 * α 6) +
      2 * (α 6 * α 6) +
      2 * (α 7 * α 7) := by
  simp only [bilinearForm, sumFinInt, e8Gram, Fin.castSucc_mk, Fin.last, Fin.val_mk]
  have hc : ∀ a b : Int, a * (-1) * b = -(a * b) := fun a b => by
    rw [Int.mul_neg, Int.mul_one, Int.neg_mul]
  have h2 : ∀ a : Int, a * 2 * a = 2 * (a * a) := fun a => by
    rw [Int.mul_comm a 2, Int.mul_assoc]
  simp only [Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, hc, h2]
  have hcomm10 : α 1 * α 0 = α 0 * α 1 := Int.mul_comm _ _
  have hcomm21 : α 2 * α 1 = α 1 * α 2 := Int.mul_comm _ _
  have hcomm32 : α 3 * α 2 = α 2 * α 3 := Int.mul_comm _ _
  have hcomm43 : α 4 * α 3 = α 3 * α 4 := Int.mul_comm _ _
  have hcomm54 : α 5 * α 4 = α 4 * α 5 := Int.mul_comm _ _
  have hcomm65 : α 6 * α 5 = α 5 * α 6 := Int.mul_comm _ _
  have hcomm74 : α 7 * α 4 = α 4 * α 7 := Int.mul_comm _ _
  change _ = _
  rw [show (⟨0, _⟩ : Fin 8) = 0 from rfl, show (⟨1, _⟩ : Fin 8) = 1 from rfl,
    show (⟨2, _⟩ : Fin 8) = 2 from rfl, show (⟨3, _⟩ : Fin 8) = 3 from rfl,
    show (⟨4, _⟩ : Fin 8) = 4 from rfl, show (⟨5, _⟩ : Fin 8) = 5 from rfl,
    show (⟨6, _⟩ : Fin 8) = 6 from rfl, show (⟨7, _⟩ : Fin 8) = 7 from rfl]
  rw [hcomm10, hcomm21, hcomm32, hcomm43, hcomm54, hcomm65, hcomm74]
  omega

private lemma e8_sos_identity (a0 a1 a2 a3 a4 a5 a6 a7 : Int) :
    840 * (2 * (a0 * a0) - 2 * (a0 * a1) +
           2 * (a1 * a1) - 2 * (a1 * a2) +
           2 * (a2 * a2) - 2 * (a2 * a3) +
           2 * (a3 * a3) - 2 * (a3 * a4) +
           2 * (a4 * a4) - 2 * (a4 * a5) - 2 * (a4 * a7) +
           2 * (a5 * a5) - 2 * (a5 * a6) +
           2 * (a6 * a6) +
           2 * (a7 * a7)) =
    420 * ((2 * a0 - a1) * (2 * a0 - a1)) +
    140 * ((3 * a1 - 2 * a2) * (3 * a1 - 2 * a2)) +
    70 * ((4 * a2 - 3 * a3) * (4 * a2 - 3 * a3)) +
    42 * ((5 * a3 - 4 * a4) * (5 * a3 - 4 * a4)) +
    28 * ((6 * a4 - 5 * a5 - 5 * a7) * (6 * a4 - 5 * a5 - 5 * a7)) +
    20 * ((7 * a5 - 6 * a6 - 5 * a7) * (7 * a5 - 6 * a6 - 5 * a7)) +
    15 * ((8 * a6 - 5 * a7) * (8 * a6 - 5 * a7)) +
    105 * (a7 * a7) := by
  have hexp2 : ∀ c d x y : Int,
      (c * x - d * y) * (c * x - d * y) =
        (c * c) * (x * x) - (2 * c * d) * (x * y) + (d * d) * (y * y) := fun c d x y => by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have h1 : (c * x) * (c * x) = (c * c) * (x * x) := by
      rw [Int.mul_assoc, ← Int.mul_assoc x c x, Int.mul_comm x c, Int.mul_assoc c x x, ← Int.mul_assoc]
    have h2 : (d * y) * (d * y) = (d * d) * (y * y) := by
      rw [Int.mul_assoc, ← Int.mul_assoc y d y, Int.mul_comm y d, Int.mul_assoc d y y, ← Int.mul_assoc]
    have h3 : (c * x) * (d * y) = (c * d) * (x * y) := by
      rw [Int.mul_assoc, ← Int.mul_assoc x d y, Int.mul_comm x d, Int.mul_assoc d x y, ← Int.mul_assoc]
    have h4 : (d * y) * (c * x) = (c * d) * (x * y) := by
      rw [Int.mul_comm (d * y) (c * x), h3]
    rw [h1, h2, h3, h4]
    have : (2 * c * d) * (x * y) = (c * d) * (x * y) + (c * d) * (x * y) := by
      have h21 : (2 : Int) = 1 + 1 := rfl
      rw [h21, Int.add_mul, Int.one_mul, Int.add_mul, Int.add_mul]
    omega
  have hexp3 : ∀ c d e x y z : Int,
      (c * x - d * y - e * z) * (c * x - d * y - e * z) =
        (c * c) * (x * x) + (d * d) * (y * y) + (e * e) * (z * z) -
        (2 * c * d) * (x * y) - (2 * c * e) * (x * z) + (2 * d * e) * (y * z) := fun c d e x y z => by
    have hsq : ∀ p q : Int, (p - q) * (p - q) = p * p - 2 * (p * q) + q * q := fun p q => by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm q p]
      have : (2 : Int) = 1 + 1 := rfl
      rw [this, Int.add_mul, Int.one_mul]
      omega
    rw [hsq (c * x - d * y) (e * z), hexp2 c d x y, Int.sub_mul]
    have h1 : (e * z) * (e * z) = (e * e) * (z * z) := by
      rw [Int.mul_assoc, ← Int.mul_assoc z e z, Int.mul_comm z e, Int.mul_assoc e z z, ← Int.mul_assoc]
    have h2 : (c * x) * (e * z) = (c * e) * (x * z) := by
      rw [Int.mul_assoc, ← Int.mul_assoc x e z, Int.mul_comm x e, Int.mul_assoc e x z, ← Int.mul_assoc]
    have h3 : (d * y) * (e * z) = (d * e) * (y * z) := by
      rw [Int.mul_assoc, ← Int.mul_assoc y e z, Int.mul_comm y e, Int.mul_assoc e y z, ← Int.mul_assoc]
    rw [h1, h2, h3, Int.mul_sub, ← Int.mul_assoc 2 (c * e), ← Int.mul_assoc 2 c e,
      ← Int.mul_assoc 2 (d * e), ← Int.mul_assoc 2 d e]
    omega
  have h1a : 2 * a0 - a1 = 2 * a0 - 1 * a1 := by omega
  rw [h1a, hexp2 2 1 a0 a1, hexp2 3 2 a1 a2, hexp2 4 3 a2 a3, hexp2 5 4 a3 a4,
    hexp3 6 5 5 a4 a5 a7, hexp3 7 6 5 a5 a6 a7, hexp2 8 5 a6 a7]
  simp only [Int.mul_add, Int.mul_sub]
  omega

private lemma e8_pos_def (α : Fin 8 → Int) (hne : ∃ i, α i ≠ 0) :
    bilinearForm e8Gram α α > 0 := by
  have hsos := e8_sos_identity (α 0) (α 1) (α 2) (α 3) (α 4) (α 5) (α 6) (α 7)
  rw [← e8_quad_expand α] at hsos
  have h0 := int_sq_nonneg (2 * α 0 - α 1)
  have h1 := int_sq_nonneg (3 * α 1 - 2 * α 2)
  have h2 := int_sq_nonneg (4 * α 2 - 3 * α 3)
  have h3 := int_sq_nonneg (5 * α 3 - 4 * α 4)
  have h4 := int_sq_nonneg (6 * α 4 - 5 * α 5 - 5 * α 7)
  have h5 := int_sq_nonneg (7 * α 5 - 6 * α 6 - 5 * α 7)
  have h6 := int_sq_nonneg (8 * α 6 - 5 * α 7)
  have h7 := int_sq_nonneg (α 7)
  have hlin : ∀ (q s0 s1 s2 s3 s4 s5 s6 s7 : Int),
      840 * q = 420 * s0 + 140 * s1 + 70 * s2 + 42 * s3 + 28 * s4 + 20 * s5 + 15 * s6 + 105 * s7 →
      0 ≤ s0 → 0 ≤ s1 → 0 ≤ s2 → 0 ≤ s3 → 0 ≤ s4 → 0 ≤ s5 → 0 ≤ s6 → 0 ≤ s7 →
      ¬ q > 0 →
      s0 = 0 ∧ s1 = 0 ∧ s2 = 0 ∧ s3 = 0 ∧ s4 = 0 ∧ s5 = 0 ∧ s6 = 0 ∧ s7 = 0 := by
    intros; omega
  apply Classical.byContradiction
  intro hle
  rcases hlin (bilinearForm e8Gram α α)
    ((2 * α 0 - α 1) * (2 * α 0 - α 1))
    ((3 * α 1 - 2 * α 2) * (3 * α 1 - 2 * α 2))
    ((4 * α 2 - 3 * α 3) * (4 * α 2 - 3 * α 3))
    ((5 * α 3 - 4 * α 4) * (5 * α 3 - 4 * α 4))
    ((6 * α 4 - 5 * α 5 - 5 * α 7) * (6 * α 4 - 5 * α 5 - 5 * α 7))
    ((7 * α 5 - 6 * α 6 - 5 * α 7) * (7 * α 5 - 6 * α 6 - 5 * α 7))
    ((8 * α 6 - 5 * α 7) * (8 * α 6 - 5 * α 7))
    (α 7 * α 7)
    hsos h0 h1 h2 h3 h4 h5 h6 h7 hle with ⟨hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz7⟩
  have ha7 : α 7 = 0 := int_sq_eq_zero hz7
  have ha6 : α 6 = 0 := by have := int_sq_eq_zero hz6; omega
  have ha5 : α 5 = 0 := by have := int_sq_eq_zero hz5; omega
  have ha4 : α 4 = 0 := by have := int_sq_eq_zero hz4; omega
  have ha3 : α 3 = 0 := by have := int_sq_eq_zero hz3; omega
  have ha2 : α 2 = 0 := by have := int_sq_eq_zero hz2; omega
  have ha1 : α 1 = 0 := by have := int_sq_eq_zero hz1; omega
  have ha0 : α 0 = 0 := by have := int_sq_eq_zero hz0; omega
  rcases hne with ⟨i, hi⟩
  have hval : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
    match i with
    | ⟨0, _⟩ => exact Or.inl rfl
    | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
    | ⟨2, _⟩ => exact Or.inr (Or.inr (Or.inl rfl))
    | ⟨3, _⟩ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | ⟨4, _⟩ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    | ⟨5, _⟩ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    | ⟨6, _⟩ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    | ⟨7, _⟩ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  rcases hval with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> contradiction

private def e8Lattice : EvenUnimodularLattice 8 where
  gram := e8Gram
  gramInv := e8GramInv
  symm := by decide
  even_diag := by decide
  unimodular := by decide
  pos_def := e8_pos_def

private def e8Root : Fin 8 → Int := fun i => if i.1 = 0 then 1 else 0

/-! ## Section 6: Assembly of `OMA.solution` -/

end OMA.P_mo_235020

theorem OMA.solution : type_of% @OMA.S_mo_235020.main := by
  open OMA.S_mo_235020 OMA.P_mo_235020 in
  refine ⟨?_, ?_, ?_⟩
  · intro K _ _ S a u
    refine ⟨?_, ?_, ?_⟩
    · intro c w
      exact ⟨S.dualMap_module_hom a a c u u w, (S.dualMap_module_hom a a c u u w).symm⟩
    · exact selfDual_vacuum_formula S a u
    · exact selfDual_quasiPrimary_formula S a u
  · intro K _ hK r L
    refine ⟨?_, ?_, ?_⟩
    · exact canonicalCocycle_laws L
    · intro α k
      have hdouble : cocycleExp L α α + cocycleExp L α α = bilinearForm L.gram α α :=
        cocycleExp_add_swap L α α
      have heven : bilinearForm L.gram α α % 2 = 0 := by omega
      have hnonneg : bilinearForm L.gram α α ≥ 0 := by
        by_cases h : ∃ i, α i ≠ 0
        · have := L.pos_def α h; omega
        · have hz : α = fun _ => 0 := by
            funext i
            exact Classical.byContradiction fun hi => h ⟨i, hi⟩
          rw [hz, bilinearForm_zero_self]
          omega
      have hneg : bilinearForm L.gram α (fun i => -α i) = -(2 * (bilinearForm L.gram α α / 2)) := by
        rw [bilinearForm_neg_right]
        omega
      have hcoc : canonicalCocycle L α (fun i => -α i) = intSignPow (bilinearForm L.gram α α / 2) := by
        unfold canonicalCocycle
        rw [cocycleExp_neg_right, intSignPow_neg]
        congr 1
        omega
      have hmom : (latticeVertexOpCoeff K L α (fun i => -α i) k).momentum = (fun _ => 0) := by
        funext i
        simp only [latticeVertexOpCoeff]
        omega
      have hfock :
          (latticeVertexOpCoeff K L α (fun i => -α i) k).fock =
            hSmul (signPow K (bilinearForm L.gram α α / 2).toNat) (schurPoly K k) := by
        simp only [latticeVertexOpCoeff]
        rw [hcoc, fkExpCoeff_eq_schurPoly hK k]
        congr 1
        have hnat : ((bilinearForm L.gram α α / 2).toNat : Int) = bilinearForm L.gram α α / 2 := by
          omega
        rw [← intSignPow_nat_cast, hnat]
      exact ⟨heven, hnonneg, hneg, hcoc, hmom, hfock⟩
    · exact schurPoly_explicit hK
  · refine ⟨e8Lattice, e8Root, ?_, ?_⟩
    · simp only [e8Lattice]; decide
    · simp only [canonicalCocycle, cocycleExp, e8Lattice]; decide
