import OMAStatements.S_mo_118124

open OMA.S_mo_118124

namespace OMA.P_mo_118124

-- ============================================================================
-- 1. Part 1: General Doi-Takeuchi 2-Cocycle Twist Theory
-- ============================================================================

private theorem sign_sq {G : Type} {grp : Elem2Grp G} (σ : SignCocycle grp) (g h : G) :
    σ.val g h * σ.val g h = 1 := by
  cases σ.is_sign g h with
  | inl h1 => rw [h1]; rfl
  | inr h2 => rw [h2]; rfl

private theorem eq_rec_smul {G : Type} {grp : Elem2Grp G} (A : BigradedCommAlg grp)
    {l1 l2 r1 r2 : G} (hl : l1 = l2) (hr : r1 = r2) (c : Int) (x : A.carrier l1 r1) :
    A.smul c (Eq.rec (motive := fun l _ => A.carrier l r2)
      (Eq.rec (motive := fun r _ => A.carrier l1 r) x hr) hl) =
    Eq.rec (motive := fun l _ => A.carrier l r2)
      (Eq.rec (motive := fun r _ => A.carrier l1 r) (A.smul c x) hr) hl := by
  cases hl
  cases hr
  rfl

private theorem part1_doi_takeuchi
    (G : Type) (grp : Elem2Grp G) (σ : SignCocycle grp) (A : BigradedCommAlg grp) :
    (∀ {l1 r1 l2 r2 l3 r3} (x : A.carrier l1 r1) (y : A.carrier l2 r2) (z : A.carrier l3 r3),
      doiTakeuchiMul A σ (doiTakeuchiMul A σ x y) z =
        Eq.rec (Eq.rec (doiTakeuchiMul A σ x (doiTakeuchiMul A σ y z))
          (grp.add_assoc r1 r2 r3).symm) (grp.add_assoc l1 l2 l3).symm) ∧
    (∀ {l r} (x : A.carrier l r),
      doiTakeuchiMul A σ A.one x =
        Eq.rec (Eq.rec x (grp.zero_add r).symm) (grp.zero_add l).symm ∧
      doiTakeuchiMul A σ x A.one =
        Eq.rec (Eq.rec x ((grp.add_comm r grp.zero).trans (grp.zero_add r)).symm)
               ((grp.add_comm l grp.zero).trans (grp.zero_add l)).symm) ∧
    (∀ l1 l2 k1 k2 r1 r2,
      comulTwistFactor σ l1 l2 k1 k2 r1 r2 = σ.val l1 l2 * σ.val r1 r2) ∧
    (∀ {l1 r1 l2 r2} (x : A.carrier l1 r1) (y : A.carrier l2 r2),
      doiTakeuchiMul A σ x y =
        Eq.rec (Eq.rec (A.smul (altBichar σ l1 l2 * altBichar σ r1 r2) (doiTakeuchiMul A σ y x))
          (grp.add_comm r2 r1)) (grp.add_comm l2 l1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1A: Associativity of Doi-Takeuchi twisted product
    intro l1 r1 l2 r2 l3 r3 x y z
    dsimp only [doiTakeuchiMul]
    rw [A.mul_smul_left, A.smul_mul_assoc, A.mul_smul_right, A.smul_mul_assoc]
    have hcoeff :
        (σ.val (grp.add l1 l2) l3 * σ.val (grp.add r1 r2) r3) * (σ.val l1 l2 * σ.val r1 r2) =
        (σ.val l1 (grp.add l2 l3) * σ.val r1 (grp.add r2 r3)) * (σ.val l2 l3 * σ.val r2 r3) := by
      have hl := σ.cocycle l1 l2 l3
      have hr := σ.cocycle r1 r2 r3
      calc (σ.val (grp.add l1 l2) l3 * σ.val (grp.add r1 r2) r3) * (σ.val l1 l2 * σ.val r1 r2)
          = (σ.val l1 l2 * σ.val (grp.add l1 l2) l3) * (σ.val r1 r2 * σ.val (grp.add r1 r2) r3) := by
              rw [Int.mul_assoc, Int.mul_left_comm (σ.val (grp.add r1 r2) r3),
                  ← Int.mul_assoc, Int.mul_comm (σ.val (grp.add l1 l2) l3) (σ.val l1 l2),
                  Int.mul_assoc, Int.mul_comm (σ.val (grp.add r1 r2) r3) (σ.val r1 r2),
                  ← Int.mul_assoc]
        _ = (σ.val l2 l3 * σ.val l1 (grp.add l2 l3)) * (σ.val r2 r3 * σ.val r1 (grp.add r2 r3)) := by
              rw [hl, hr]
        _ = (σ.val l1 (grp.add l2 l3) * σ.val r1 (grp.add r2 r3)) * (σ.val l2 l3 * σ.val r2 r3) := by
              rw [Int.mul_comm (σ.val l2 l3), Int.mul_comm (σ.val r2 r3),
                  Int.mul_assoc, Int.mul_left_comm (σ.val l2 l3), ← Int.mul_assoc]
    rw [hcoeff, A.mul_assoc]
    exact eq_rec_smul A (grp.add_assoc l1 l2 l3).symm (grp.add_assoc r1 r2 r3).symm _ _
  · -- 1B: Left & right unitality
    intro l r x
    constructor
    · dsimp only [doiTakeuchiMul]
      rw [σ.norm_left, σ.norm_left, Int.one_mul, A.smul_one, A.one_mul]
    · dsimp only [doiTakeuchiMul]
      rw [σ.norm_right, σ.norm_right, Int.one_mul, A.smul_one, A.mul_one]
  · -- 1C: Comultiplication middle-factor cancellation
    intro l1 l2 k1 k2 r1 r2
    dsimp only [comulTwistFactor]
    have hsq := sign_sq σ k1 k2
    calc (σ.val l1 l2 * σ.val k1 k2) * (σ.val k1 k2 * σ.val r1 r2)
        = σ.val l1 l2 * ((σ.val k1 k2 * σ.val k1 k2) * σ.val r1 r2) := by
            rw [Int.mul_assoc, Int.mul_assoc]
      _ = σ.val l1 l2 * (1 * σ.val r1 r2) := by rw [hsq]
      _ = σ.val l1 l2 * σ.val r1 r2 := by rw [Int.one_mul]
  · -- 1D: Twisted commutation law via alternating bicharacter
    intro l1 r1 l2 r2 x y
    dsimp only [doiTakeuchiMul, altBichar]
    rw [A.smul_mul_assoc]
    have hcoeff :
        σ.val l1 l2 * σ.val r1 r2 =
        ((σ.val l1 l2 * σ.val l2 l1) * (σ.val r1 r2 * σ.val r2 r1)) *
          (σ.val l2 l1 * σ.val r2 r1) := by
      have hl := sign_sq σ l2 l1
      have hr := sign_sq σ r2 r1
      calc σ.val l1 l2 * σ.val r1 r2
          = (σ.val l1 l2 * 1) * (σ.val r1 r2 * 1) := by rw [Int.mul_one, Int.mul_one]
        _ = (σ.val l1 l2 * (σ.val l2 l1 * σ.val l2 l1)) *
            (σ.val r1 r2 * (σ.val r2 r1 * σ.val r2 r1)) := by rw [hl, hr]
        _ = ((σ.val l1 l2 * σ.val l2 l1) * σ.val l2 l1) *
            ((σ.val r1 r2 * σ.val r2 r1) * σ.val r2 r1) := by
              rw [← Int.mul_assoc (σ.val l1 l2), ← Int.mul_assoc (σ.val r1 r2)]
        _ = ((σ.val l1 l2 * σ.val l2 l1) * (σ.val r1 r2 * σ.val r2 r1)) *
            (σ.val l2 l1 * σ.val r2 r1) := by
              rw [Int.mul_assoc, Int.mul_left_comm (σ.val l2 l1), ← Int.mul_assoc]
    rw [hcoeff, A.mul_comm]
    exact eq_rec_smul A (grp.add_comm l2 l1) (grp.add_comm r2 r1) _ _

-- ============================================================================
-- 2. Integer Sum & Matrix Algebra Helpers + Part 2 (Zakrzewski's 2 x 2 Model)
-- ============================================================================

private theorem intSumAux_congr :
    ∀ (k n : Nat) (h : k ≤ n) (f g : Fin n → Int),
      (∀ i : Fin n, i.val < k → f i = g i) →
      intSumAux k n h f = intSumAux k n h g
  | 0, _, _, _, _, _ => rfl
  | k + 1, n, h, f, g, hfg => by
    dsimp only [intSumAux]
    rw [intSumAux_congr k n (Nat.le_of_succ_le h) f g (fun i hi => hfg i (Nat.lt_succ_of_lt hi)),
        hfg ⟨k, h⟩ (Nat.lt_succ_self k)]

private theorem intSum_congr {n : Nat} (f g : Fin n → Int) (h : ∀ i, f i = g i) :
    intSum f = intSum g :=
  intSumAux_congr n n (Nat.le_refl n) f g (fun i _ => h i)

private theorem intSumAux_mul_right (c : Int) :
    ∀ (k n : Nat) (h : k ≤ n) (f : Fin n → Int),
      intSumAux k n h f * c = intSumAux k n h (fun i => f i * c)
  | 0, _, _, _ => Int.zero_mul c
  | k + 1, n, h, f => by
    dsimp only [intSumAux]
    rw [Int.add_mul, intSumAux_mul_right c k n (Nat.le_of_succ_le h) f]

private theorem intSum_mul_right {n : Nat} (c : Int) (f : Fin n → Int) :
    intSum f * c = intSum (fun i => f i * c) :=
  intSumAux_mul_right c n n (Nat.le_refl n) f

private theorem matMul_smul_left {n : Nat} (c : Int) (A B : Mat n) :
    matMul (matSmul c A) B = matSmul c (matMul A B) := by
  funext i j
  dsimp only [matMul, matSmul]
  have h1 : ∀ k : Fin n, (c * A i k) * B k j = (A i k * B k j) * c := fun k => by
    rw [Int.mul_comm c (A i k), Int.mul_assoc, Int.mul_comm c (B k j), ← Int.mul_assoc]
  rw [intSum_congr _ _ h1, ← intSum_mul_right, Int.mul_comm]

private theorem matMul_smul_right {n : Nat} (c : Int) (A B : Mat n) :
    matMul A (matSmul c B) = matSmul c (matMul A B) := by
  funext i j
  dsimp only [matMul, matSmul]
  have h1 : ∀ k : Fin n, A i k * (c * B k j) = (A i k * B k j) * c := fun k => by
    rw [Int.mul_comm c (B k j), ← Int.mul_assoc]
  rw [intSum_congr _ _ h1, ← intSum_mul_right, Int.mul_comm]

private theorem fin2_forall (P : Fin 2 → Prop)
    (h0 : P ⟨0, by omega⟩) (h1 : P ⟨1, by omega⟩) : ∀ i : Fin 2, P i := by
  intro ⟨v, hv⟩
  match v with
  | 0 => exact h0
  | 1 => exact h1
  | _ + 2 => omega

private theorem fin3_forall (P : Fin 3 → Prop)
    (h0 : P ⟨0, by omega⟩) (h1 : P ⟨1, by omega⟩) (h2 : P ⟨2, by omega⟩) :
    ∀ i : Fin 3, P i := by
  intro ⟨v, hv⟩
  match v with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | _ + 3 => omega

private theorem fin4_forall (P : Fin 4 → Prop)
    (h0 : P ⟨0, by omega⟩) (h1 : P ⟨1, by omega⟩) (h2 : P ⟨2, by omega⟩) (h3 : P ⟨3, by omega⟩) :
    ∀ i : Fin 4, P i := by
  intro ⟨v, hv⟩
  match v with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | _ + 4 => omega

private theorem zakEA_sq : matMul zakEA zakEA = matId 2 := by
  funext i j
  refine fin2_forall (fun i => ∀ j, matMul zakEA zakEA i j = matId 2 i j) ?_ ?_ i j <;>
  · refine fin2_forall (fun j => matMul zakEA zakEA _ j = matId 2 _ j) ?_ ?_ <;> rfl

private theorem zakEB_sq : matMul zakEB zakEB = matNeg (matId 2) := by
  funext i j
  refine fin2_forall (fun i => ∀ j, matMul zakEB zakEB i j = matNeg (matId 2) i j) ?_ ?_ i j <;>
  · refine fin2_forall (fun j => matMul zakEB zakEB _ j = matNeg (matId 2) _ j) ?_ ?_ <;> rfl

private theorem zakEA_EB_anticomm : matMul zakEA zakEB = matNeg (matMul zakEB zakEA) := by
  funext i j
  refine fin2_forall (fun i => ∀ j, matMul zakEA zakEB i j = matNeg (matMul zakEB zakEA) i j) ?_ ?_ i j <;>
  · refine fin2_forall (fun j => matMul zakEA zakEB _ j = matNeg (matMul zakEB zakEA) _ j) ?_ ?_ <;> rfl

private theorem matNeg_smul {n : Nat} (c : Int) (A : Mat n) :
    matSmul c (matNeg A) = matNeg (matSmul c A) := by
  funext i j
  dsimp only [matSmul, matNeg]
  exact Int.mul_neg c (A i j)

private theorem matSmul_smul {n : Nat} (a b : Int) (A : Mat n) :
    matSmul a (matSmul b A) = matSmul (a * b) A := by
  funext i j
  dsimp only [matSmul]
  exact (Int.mul_assoc a b (A i j)).symm

private theorem part2_zakrzewski :
    (∀ a b c d : Int,
      let (A, B, C, D) := zakModel a b c d
      matMul A B = matNeg (matMul B A) ∧
      matMul A C = matNeg (matMul C A) ∧
      matMul B D = matNeg (matMul D B) ∧
      matMul C D = matNeg (matMul D C) ∧
      matMul B C = matMul C B ∧
      matMul A D = matMul D A ∧
      matAdd (matMul A D) (matMul B C) = matSmul (a * d - b * c) (matId 2)) ∧
    (∀ c0 c1 c2 c3 : Int,
      matAdd (matAdd (matSmul c0 (matId 2)) (matSmul c1 zakEA))
             (matAdd (matSmul c2 zakEB) (matSmul c3 (matMul zakEA zakEB))) = matZero 2 →
      c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0) := by
  constructor
  · intro a b c d
    dsimp only [zakModel]
    have hab : ∀ x y : Int,
        matMul (matSmul x zakEA) (matSmul y zakEB) =
        matNeg (matMul (matSmul y zakEB) (matSmul x zakEA)) := by
      intro x y
      rw [matMul_smul_left, matMul_smul_right, matMul_smul_left, matMul_smul_right,
          matSmul_smul, matSmul_smul, Int.mul_comm y x, zakEA_EB_anticomm, matNeg_smul]
    have hba : ∀ x y : Int,
        matMul (matSmul x zakEB) (matSmul y zakEA) =
        matNeg (matMul (matSmul y zakEA) (matSmul x zakEB)) := by
      intro x y
      rw [hab y x]
      funext i j; dsimp only [matNeg]; omega
    refine ⟨hab a b, hab a c, hba b d, hba c d, ?_, ?_, ?_⟩
    · rw [matMul_smul_left, matMul_smul_right, matMul_smul_left, matMul_smul_right,
          matSmul_smul, matSmul_smul, Int.mul_comm c b]
    · rw [matMul_smul_left, matMul_smul_right, matMul_smul_left, matMul_smul_right,
          matSmul_smul, matSmul_smul, Int.mul_comm d a]
    · rw [matMul_smul_left, matMul_smul_right, matMul_smul_left, matMul_smul_right,
          matSmul_smul, matSmul_smul, zakEA_sq, zakEB_sq]
      funext i j
      dsimp only [matAdd, matSmul, matNeg, matId]
      by_cases hij : i = j
      · rw [if_pos hij]; omega
      · rw [if_neg hij]; omega
  · intro c0 c1 c2 c3 h
    have h00 := congrFun (congrFun h ⟨0, by omega⟩) ⟨0, by omega⟩
    have h11 := congrFun (congrFun h ⟨1, by omega⟩) ⟨1, by omega⟩
    have h01 := congrFun (congrFun h ⟨0, by omega⟩) ⟨1, by omega⟩
    have h10 := congrFun (congrFun h ⟨1, by omega⟩) ⟨0, by omega⟩
    simp [matAdd, matSmul, matId, zakEA, zakEB, matMul, intSum, intSumAux, matZero] at h00 h11 h01 h10
    omega

-- ============================================================================
-- 3. Part 3: Banica-Bichon's `4 x 4` Matrix Model for `O_{-1}(3)` / `SO_{-1}(3)`
-- ============================================================================

private theorem intSumAux_zero :
    ∀ (k n : Nat) (h : k ≤ n), intSumAux k n h (fun _ => 0) = 0
  | 0, _, _ => rfl
  | k + 1, n, h => by
    dsimp only [intSumAux]
    rw [intSumAux_zero k n (Nat.le_of_succ_le h)]; omega

private theorem intSum_zero {n : Nat} : intSum (fun _ : Fin n => (0 : Int)) = 0 :=
  intSumAux_zero n n (Nat.le_refl n)

private theorem intSumAux_add :
    ∀ (k n : Nat) (h : k ≤ n) (f g : Fin n → Int),
      intSumAux k n h (fun i => f i + g i) = intSumAux k n h f + intSumAux k n h g
  | 0, _, _, _, _ => rfl
  | k + 1, n, h, f, g => by
    dsimp only [intSumAux]
    rw [intSumAux_add k n (Nat.le_of_succ_le h) f g]; omega

private theorem intSum_add {n : Nat} (f g : Fin n → Int) :
    intSum (fun i => f i + g i) = intSum f + intSum g :=
  intSumAux_add n n (Nat.le_refl n) f g

private theorem intSumAux_mul_left (c : Int) :
    ∀ (k n : Nat) (h : k ≤ n) (f : Fin n → Int),
      c * intSumAux k n h f = intSumAux k n h (fun i => c * f i)
  | 0, _, _, _ => Int.mul_zero c
  | k + 1, n, h, f => by
    dsimp only [intSumAux]
    rw [Int.mul_add, intSumAux_mul_left c k n (Nat.le_of_succ_le h) f]

private theorem intSum_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    c * intSum f = intSum (fun i => c * f i) :=
  intSumAux_mul_left c n n (Nat.le_refl n) f

private theorem intSumAux_swap {n2 : Nat} :
    ∀ (k1 n1 : Nat) (h1 : k1 ≤ n1) (f : Fin n1 → Fin n2 → Int),
      intSumAux k1 n1 h1 (fun i => intSum (fun j => f i j)) =
      intSum (fun j => intSumAux k1 n1 h1 (fun i => f i j))
  | 0, _, _, _ => intSum_zero.symm
  | k1 + 1, n1, h1, f => by
    dsimp only [intSumAux]
    rw [intSumAux_swap k1 n1 (Nat.le_of_succ_le h1) f, ← intSum_add]

private theorem intSum_swap {n1 n2 : Nat} (f : Fin n1 → Fin n2 → Int) :
    intSum (fun i => intSum (fun j => f i j)) = intSum (fun j => intSum (fun i => f i j)) :=
  intSumAux_swap n1 n1 (Nat.le_refl n1) f

private theorem matMul_assoc {n : Nat} (A B C : Mat n) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  dsimp only [matMul]
  refine Eq.trans (b := intSum (fun k : Fin n => intSum (fun l : Fin n => A i l * B l k * C k j))) ?_ ?_
  · apply intSum_congr; intro k
    rw [intSum_mul_right]
  · rw [intSum_swap]
    apply intSum_congr; intro l
    rw [intSum_mul_left]
    apply intSum_congr; intro k
    exact Int.mul_assoc _ _ _

private theorem matMul_neg_left {n : Nat} (A B : Mat n) :
    matMul (matNeg A) B = matNeg (matMul A B) := by
  have h1 : matNeg A = matSmul (-1) A := by
    funext i j; dsimp only [matNeg, matSmul]; omega
  have h2 : matNeg (matMul A B) = matSmul (-1) (matMul A B) := by
    funext i j; dsimp only [matNeg, matSmul]; omega
  rw [h1, h2, matMul_smul_left]

private theorem matMul_neg_right {n : Nat} (A B : Mat n) :
    matMul A (matNeg B) = matNeg (matMul A B) := by
  have h1 : matNeg B = matSmul (-1) B := by
    funext i j; dsimp only [matNeg, matSmul]; omega
  have h2 : matNeg (matMul A B) = matSmul (-1) (matMul A B) := by
    funext i j; dsimp only [matNeg, matSmul]; omega
  rw [h1, h2, matMul_smul_right]

private theorem matMul_id_left {n : Nat} (A : Mat n) : matMul (matId n) A = A := by
  funext i j
  dsimp only [matMul, matId]
  have hsingle : ∀ (k : Nat) (hk : k ≤ n),
      intSumAux k n hk (fun r => (if i = r then 1 else 0) * A r j) =
      if i.val < k then A i j else 0 := by
    intro k
    induction k with
    | zero => intro _; rw [if_neg (Nat.not_lt_zero _)]; rfl
    | succ k ih =>
      intro hk
      dsimp only [intSumAux]
      rw [ih (Nat.le_of_succ_le hk)]
      by_cases hlt : i.val < k
      · have hne : i ≠ ⟨k, hk⟩ := fun heq => by have : i.val = k := congrArg Fin.val heq; omega
        rw [if_pos hlt, if_pos (Nat.lt_succ_of_lt hlt), if_neg hne]; omega
      · by_cases heq : i.val = k
        · have hfin : i = ⟨k, hk⟩ := Fin.ext heq
          rw [if_neg hlt, if_pos hfin, ← hfin, if_pos (by omega)]; omega
        · have hne : i ≠ ⟨k, hk⟩ := fun h' => heq (congrArg Fin.val h')
          rw [if_neg hlt, if_neg hne, if_neg (by omega)]; omega
  dsimp only [intSum]
  rw [hsingle n (Nat.le_refl n), if_pos i.isLt]

private theorem matMul_id_right {n : Nat} (A : Mat n) : matMul A (matId n) = A := by
  funext i j
  dsimp only [matMul, matId]
  have hsingle : ∀ (k : Nat) (hk : k ≤ n),
      intSumAux k n hk (fun r => A i r * (if r = j then 1 else 0)) =
      if j.val < k then A i j else 0 := by
    intro k
    induction k with
    | zero => intro _; rw [if_neg (Nat.not_lt_zero _)]; rfl
    | succ k ih =>
      intro hk
      dsimp only [intSumAux]
      rw [ih (Nat.le_of_succ_le hk)]
      by_cases hlt : j.val < k
      · have hne : (⟨k, hk⟩ : Fin n) ≠ j := fun heq => by have : k = j.val := congrArg Fin.val heq; omega
        rw [if_pos hlt, if_pos (Nat.lt_succ_of_lt hlt), if_neg hne]; omega
      · by_cases heq : j.val = k
        · have hfin : (⟨k, hk⟩ : Fin n) = j := Fin.ext heq.symm
          rw [if_neg hlt, if_pos hfin, hfin, if_pos (by omega)]; omega
        · have hne : (⟨k, hk⟩ : Fin n) ≠ j := fun h' => heq (congrArg Fin.val h').symm
          rw [if_neg hlt, if_neg hne, if_neg (by omega)]; omega
  dsimp only [intSum]
  rw [hsingle n (Nat.le_refl n), if_pos j.isLt]

private theorem quatL_sq (i : Fin 3) : matMul (quatL i) (quatL i) = matNeg (matId 4) := by
  funext r c
  refine fin3_forall (fun i => ∀ r c, matMul (quatL i) (quatL i) r c = matNeg (matId 4) r c) ?_ ?_ ?_ i r c <;>
  · refine fin4_forall (fun r => ∀ c, matMul (quatL _) (quatL _) r c = matNeg (matId 4) r c) ?_ ?_ ?_ ?_ <;>
    · refine fin4_forall (fun c => matMul (quatL _) (quatL _) _ c = matNeg (matId 4) _ c) ?_ ?_ ?_ ?_ <;> rfl

private theorem quatR_sq (i : Fin 3) : matMul (quatR i) (quatR i) = matNeg (matId 4) := by
  funext r c
  refine fin3_forall (fun i => ∀ r c, matMul (quatR i) (quatR i) r c = matNeg (matId 4) r c) ?_ ?_ ?_ i r c <;>
  · refine fin4_forall (fun r => ∀ c, matMul (quatR _) (quatR _) r c = matNeg (matId 4) r c) ?_ ?_ ?_ ?_ <;>
    · refine fin4_forall (fun c => matMul (quatR _) (quatR _) _ c = matNeg (matId 4) _ c) ?_ ?_ ?_ ?_ <;> rfl

private theorem quatL_quatR_comm (i j : Fin 3) :
    matMul (quatL i) (quatR j) = matMul (quatR j) (quatL i) := by
  funext r c
  refine fin3_forall (fun i => ∀ j r c, matMul (quatL i) (quatR j) r c = matMul (quatR j) (quatL i) r c) ?_ ?_ ?_ i j r c <;>
  · refine fin3_forall (fun j => ∀ r c, matMul (quatL _) (quatR j) r c = matMul (quatR j) (quatL _) r c) ?_ ?_ ?_ <;>
    · refine fin4_forall (fun r => ∀ c, matMul (quatL _) (quatR _) r c = matMul (quatR _) (quatL _) r c) ?_ ?_ ?_ ?_ <;>
      · refine fin4_forall (fun c => matMul (quatL _) (quatR _) _ c = matMul (quatR _) (quatL _) _ c) ?_ ?_ ?_ ?_ <;> rfl

private theorem quatL_anticomm (i k : Fin 3) (hik : i ≠ k) :
    matMul (quatL i) (quatL k) = matNeg (matMul (quatL k) (quatL i)) := by
  funext r c
  revert hik r c
  refine fin3_forall (fun i => ∀ k, i ≠ k → ∀ r c, matMul (quatL i) (quatL k) r c = matNeg (matMul (quatL k) (quatL i)) r c) ?_ ?_ ?_ i k <;>
  · refine fin3_forall (fun k => _ ≠ k → ∀ r c, matMul (quatL _) (quatL k) r c = matNeg (matMul (quatL k) (quatL _)) r c) ?_ ?_ ?_ <;>
    · intro hne
      first
      | exact absurd rfl hne
      | (refine fin4_forall (fun r => ∀ c, matMul (quatL _) (quatL _) r c = matNeg (matMul (quatL _) (quatL _)) r c) ?_ ?_ ?_ ?_ <;>
          · refine fin4_forall (fun c => matMul (quatL _) (quatL _) _ c = matNeg (matMul (quatL _) (quatL _)) _ c) ?_ ?_ ?_ ?_ <;> rfl)

private theorem quatR_anticomm (j l : Fin 3) (hjl : j ≠ l) :
    matMul (quatR j) (quatR l) = matNeg (matMul (quatR l) (quatR j)) := by
  funext r c
  revert hjl r c
  refine fin3_forall (fun j => ∀ l, j ≠ l → ∀ r c, matMul (quatR j) (quatR l) r c = matNeg (matMul (quatR l) (quatR j)) r c) ?_ ?_ ?_ j l <;>
  · refine fin3_forall (fun l => _ ≠ l → ∀ r c, matMul (quatR _) (quatR l) r c = matNeg (matMul (quatR l) (quatR _)) r c) ?_ ?_ ?_ <;>
    · intro hne
      first
      | exact absurd rfl hne
      | (refine fin4_forall (fun r => ∀ c, matMul (quatR _) (quatR _) r c = matNeg (matMul (quatR _) (quatR _)) r c) ?_ ?_ ?_ ?_ <;>
          · refine fin4_forall (fun c => matMul (quatR _) (quatR _) _ c = matNeg (matMul (quatR _) (quatR _)) _ c) ?_ ?_ ?_ ?_ <;> rfl)

private theorem quatLR_mul (i j k l : Fin 3) :
    matMul (matMul (quatL i) (quatR j)) (matMul (quatL k) (quatR l)) =
    matMul (matMul (quatL i) (quatL k)) (matMul (quatR j) (quatR l)) := by
  rw [matMul_assoc, ← matMul_assoc (quatR j), ← quatL_quatR_comm,
      matMul_assoc (quatL k), ← matMul_assoc (quatL i)]

private theorem part3_banica_bichon :
    (∀ (g : Mat 3) (i j k l : Fin 3),
      (i = k → j ≠ l → matMul (banicaBichonGen g i j) (banicaBichonGen g k l) =
        matNeg (matMul (banicaBichonGen g k l) (banicaBichonGen g i j))) ∧
      (i ≠ k → j = l → matMul (banicaBichonGen g i j) (banicaBichonGen g k l) =
        matNeg (matMul (banicaBichonGen g k l) (banicaBichonGen g i j))) ∧
      (i ≠ k → j ≠ l → matMul (banicaBichonGen g i j) (banicaBichonGen g k l) =
        matMul (banicaBichonGen g k l) (banicaBichonGen g i j))) ∧
    (∀ (g : Mat 3), IsClassicalOrth g →
      (∀ i j : Fin 3,
        (fun r c => intSum (fun k : Fin 3 => matMul (banicaBichonGen g i k) (banicaBichonGen g j k) r c)) =
          if i = j then matId 4 else matZero 4) ∧
      (∀ i j : Fin 3,
        (fun r c => intSum (fun k : Fin 3 => matMul (banicaBichonGen g k i) (banicaBichonGen g k j) r c)) =
          if i = j then matId 4 else matZero 4)) ∧
    (∀ (c : Fin 3 → Fin 3 → Int),
      (fun r c' => intSum (fun i : Fin 3 => intSum (fun j : Fin 3 =>
        c i j * matMul (quatL i) (quatR j) r c'))) = matZero 4 →
      ∀ i j : Fin 3, c i j = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · -- 3A: All O_{-1}(3) q = -1 commutation relations
    intro g i j k l
    dsimp only [banicaBichonGen]
    have hmul : ∀ a b c' d' : Fin 3,
        matMul (matSmul (g a b) (matMul (quatL a) (quatR b)))
               (matSmul (g c' d') (matMul (quatL c') (quatR d'))) =
        matSmul (g a b * g c' d') (matMul (matMul (quatL a) (quatL c')) (matMul (quatR b) (quatR d'))) := by
      intro a b c' d'
      rw [matMul_smul_left, matMul_smul_right, matSmul_smul, quatLR_mul]
    refine ⟨?_, ?_, ?_⟩
    · intro hik hjl
      subst hik
      rw [hmul, hmul, Int.mul_comm (g i l) (g i j), quatR_anticomm j l hjl,
          matMul_neg_right, matNeg_smul]
    · intro hik hjl
      subst hjl
      rw [hmul, hmul, Int.mul_comm (g k j) (g i j), quatL_anticomm i k hik,
          matMul_neg_left, matNeg_smul]
    · intro hik hjl
      rw [hmul, hmul, Int.mul_comm (g k l) (g i j),
          quatL_anticomm i k hik, quatR_anticomm j l hjl,
          matMul_neg_left, matMul_neg_right]
      funext r c; dsimp only [matSmul, matNeg]; rw [Int.neg_neg]
  · -- 3B: Orthogonality preservation
    intro g horth
    constructor
    · intro i j
      funext r c
      have hterm : ∀ k : Fin 3,
          matMul (banicaBichonGen g i k) (banicaBichonGen g j k) r c =
          (g i k * g j k) * (matNeg (matMul (quatL i) (quatL j)) r c) := by
        intro k
        dsimp only [banicaBichonGen]
        rw [matMul_smul_left, matMul_smul_right, matSmul_smul, quatLR_mul, quatR_sq,
            matMul_neg_right, matMul_id_right]
        rfl
      rw [intSum_congr _ _ hterm, ← intSum_mul_right, horth.1 i j]
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, if_pos rfl, quatL_sq]
        dsimp only [matNeg, matId]; omega
      · rw [if_neg hij, if_neg hij]; dsimp only [matZero]; omega
    · intro i j
      funext r c
      have hterm : ∀ k : Fin 3,
          matMul (banicaBichonGen g k i) (banicaBichonGen g k j) r c =
          (g k i * g k j) * (matNeg (matMul (quatR i) (quatR j)) r c) := by
        intro k
        dsimp only [banicaBichonGen]
        rw [matMul_smul_left, matMul_smul_right, matSmul_smul, quatLR_mul, quatL_sq,
            matMul_neg_left, matMul_id_left]
        rfl
      rw [intSum_congr _ _ hterm, ← intSum_mul_right, horth.2 i j]
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, if_pos rfl, quatR_sq]
        dsimp only [matNeg, matId]; omega
      · rw [if_neg hij, if_neg hij]; dsimp only [matZero]; omega
  · -- 3C: Z-linear independence of all 9 matrices `{J_i * R_j}` in `M_4(Z)`
    intro c h
    let c00 := c ⟨0, by omega⟩ ⟨0, by omega⟩
    let c01 := c ⟨0, by omega⟩ ⟨1, by omega⟩
    let c02 := c ⟨0, by omega⟩ ⟨2, by omega⟩
    let c10 := c ⟨1, by omega⟩ ⟨0, by omega⟩
    let c11 := c ⟨1, by omega⟩ ⟨1, by omega⟩
    let c12 := c ⟨1, by omega⟩ ⟨2, by omega⟩
    let c20 := c ⟨2, by omega⟩ ⟨0, by omega⟩
    let c21 := c ⟨2, by omega⟩ ⟨1, by omega⟩
    let c22 := c ⟨2, by omega⟩ ⟨2, by omega⟩
    have e00 := congrFun (congrFun h ⟨0, by omega⟩) ⟨0, by omega⟩
    have e11 := congrFun (congrFun h ⟨1, by omega⟩) ⟨1, by omega⟩
    have e22 := congrFun (congrFun h ⟨2, by omega⟩) ⟨2, by omega⟩
    have e01 := congrFun (congrFun h ⟨0, by omega⟩) ⟨1, by omega⟩
    have e10 := congrFun (congrFun h ⟨1, by omega⟩) ⟨0, by omega⟩
    have e02 := congrFun (congrFun h ⟨0, by omega⟩) ⟨2, by omega⟩
    have e20 := congrFun (congrFun h ⟨2, by omega⟩) ⟨0, by omega⟩
    have e03 := congrFun (congrFun h ⟨0, by omega⟩) ⟨3, by omega⟩
    have e30 := congrFun (congrFun h ⟨3, by omega⟩) ⟨0, by omega⟩
    have e12 := congrFun (congrFun h ⟨1, by omega⟩) ⟨2, by omega⟩
    have e21 := congrFun (congrFun h ⟨2, by omega⟩) ⟨1, by omega⟩
    have e13 := congrFun (congrFun h ⟨1, by omega⟩) ⟨3, by omega⟩
    have e31 := congrFun (congrFun h ⟨3, by omega⟩) ⟨1, by omega⟩
    have e23 := congrFun (congrFun h ⟨2, by omega⟩) ⟨3, by omega⟩
    have e32 := congrFun (congrFun h ⟨3, by omega⟩) ⟨2, by omega⟩
    simp only [intSum, intSumAux, matMul, quatL, quatR, matZero] at e00 e11 e22 e01 e10 e02 e20 e03 e30 e12 e21 e13 e31 e23 e32
    have hall : c00 = 0 ∧ c01 = 0 ∧ c02 = 0 ∧ c10 = 0 ∧ c11 = 0 ∧ c12 = 0 ∧ c20 = 0 ∧ c21 = 0 ∧ c22 = 0 := by
      dsimp only [c00, c01, c02, c10, c11, c12, c20, c21, c22]
      omega
    intro i j
    refine fin3_forall (fun i => ∀ j, c i j = 0) ?_ ?_ ?_ i j
    · refine fin3_forall (fun j => c ⟨0, by omega⟩ j = 0) hall.1 hall.2.1 hall.2.2.1
    · refine fin3_forall (fun j => c ⟨1, by omega⟩ j = 0) hall.2.2.2.1 hall.2.2.2.2.1 hall.2.2.2.2.2.1
    · refine fin3_forall (fun j => c ⟨2, by omega⟩ j = 0) hall.2.2.2.2.2.2.1 hall.2.2.2.2.2.2.2.1 hall.2.2.2.2.2.2.2.2

-- ============================================================================
-- 4. Part 4: Universal Higher-Dimensional `O_{-1}(n)` Matrix Model (All `n >= 2`)
-- ============================================================================

private theorem xor_comm (a b : Bool) : xor a b = xor b a := by
  cases a <;> cases b <;> rfl

private theorem xor_assoc (a b c : Bool) : xor (xor a b) c = xor a (xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem xor_false_left (a : Bool) : xor false a = a := by
  cases a <;> rfl

private theorem xor_false_right (a : Bool) : xor a false = a := by
  cases a <;> rfl

private theorem boolXorAux_congr :
    ∀ (k m : Nat) (h : k ≤ m) (f g : Fin m → Bool),
      (∀ i : Fin m, i.val < k → f i = g i) →
      boolXorAux k m h f = boolXorAux k m h g
  | 0, _, _, _, _, _ => rfl
  | k + 1, m, h, f, g, hfg => by
    dsimp only [boolXorAux]
    rw [boolXorAux_congr k m (Nat.le_of_succ_le h) f g (fun i hi => hfg i (Nat.lt_succ_of_lt hi)),
        hfg ⟨k, h⟩ (Nat.lt_succ_self k)]

private theorem boolXorSum_congr {m : Nat} (f g : Fin m → Bool) (h : ∀ i, f i = g i) :
    boolXorSum f = boolXorSum g :=
  boolXorAux_congr m m (Nat.le_refl m) f g (fun i _ => h i)

private theorem boolXorAux_false :
    ∀ (k m : Nat) (h : k ≤ m), boolXorAux k m h (fun _ => false) = false
  | 0, _, _ => rfl
  | k + 1, m, h => by
    dsimp only [boolXorAux]
    rw [boolXorAux_false k m (Nat.le_of_succ_le h)]; rfl

private theorem boolXorSum_false {m : Nat} : boolXorSum (fun _ : Fin m => false) = false :=
  boolXorAux_false m m (Nat.le_refl m)

private theorem boolXorAux_xor :
    ∀ (k m : Nat) (h : k ≤ m) (f g : Fin m → Bool),
      boolXorAux k m h (fun i => xor (f i) (g i)) = xor (boolXorAux k m h f) (boolXorAux k m h g)
  | 0, _, _, _, _ => rfl
  | k + 1, m, h, f, g => by
    dsimp only [boolXorAux]
    rw [boolXorAux_xor k m (Nat.le_of_succ_le h) f g]
    rw [xor_assoc, ← xor_assoc (boolXorAux k m _ g) (f ⟨k, h⟩),
        xor_comm (boolXorAux k m _ g) (f ⟨k, h⟩), xor_assoc (f ⟨k, h⟩), ← xor_assoc]

private theorem boolXorSum_xor {m : Nat} (f g : Fin m → Bool) :
    boolXorSum (fun i => xor (f i) (g i)) = xor (boolXorSum f) (boolXorSum g) :=
  boolXorAux_xor m m (Nat.le_refl m) f g

private theorem boolXorAux_single :
    ∀ (k m : Nat) (h : k ≤ m) (r : Fin m) (f : Fin m → Bool),
      (∀ i : Fin m, i ≠ r → f i = false) →
      boolXorAux k m h f = if r.val < k then f r else false
  | 0, _, _, r, _, _ => by rw [if_neg (Nat.not_lt_zero _)]; rfl
  | k + 1, m, h, r, f, hzero => by
    dsimp only [boolXorAux]
    rw [boolXorAux_single k m (Nat.le_of_succ_le h) r f hzero]
    by_cases hr : r.val < k
    · have hne : (⟨k, h⟩ : Fin m) ≠ r := fun heq => by
        have hv : k = r.val := congrArg Fin.val heq; omega
      rw [if_pos hr, if_pos (Nat.lt_succ_of_lt hr), hzero ⟨k, h⟩ hne, xor_false_right]
    · by_cases heq : r.val = k
      · have hfin : (⟨k, h⟩ : Fin m) = r := Fin.ext heq.symm
        rw [if_neg hr, if_pos (by omega), xor_false_left, hfin]
      · have hne : (⟨k, h⟩ : Fin m) ≠ r := fun h' => heq (congrArg Fin.val h').symm
        rw [if_neg hr, if_neg (by omega), hzero ⟨k, h⟩ hne]; rfl

private theorem boolXorSum_single {m : Nat} (r : Fin m) (f : Fin m → Bool)
    (hzero : ∀ i : Fin m, i ≠ r → f i = false) :
    boolXorSum f = f r := by
  dsimp only [boolXorSum]
  rw [boolXorAux_single m m (Nat.le_refl m) r f hzero, if_pos r.isLt]

private theorem upperForm_zero_left (n : Nat) (v : BoolVec n) :
    upperForm n (boolVecGrp n).zero v = false := by
  dsimp only [upperForm, boolVecGrp]
  refine Eq.trans (b := boolXorSum (fun _ : Fin n => false)) ?_ boolXorSum_false
  apply boolXorSum_congr; intro i
  refine Eq.trans (b := boolXorSum (fun _ : Fin n => false)) ?_ boolXorSum_false
  apply boolXorSum_congr; intro j
  cases decide (i.val < j.val) <;> cases v j <;> rfl

private theorem upperForm_zero_right (n : Nat) (u : BoolVec n) :
    upperForm n u (boolVecGrp n).zero = false := by
  dsimp only [upperForm, boolVecGrp]
  refine Eq.trans (b := boolXorSum (fun _ : Fin n => false)) ?_ boolXorSum_false
  apply boolXorSum_congr; intro i
  refine Eq.trans (b := boolXorSum (fun _ : Fin n => false)) ?_ boolXorSum_false
  apply boolXorSum_congr; intro j
  cases decide (i.val < j.val) <;> cases u i <;> rfl

private theorem upperForm_add_left (n : Nat) (u1 u2 v : BoolVec n) :
    upperForm n (boolVecAdd u1 u2) v = xor (upperForm n u1 v) (upperForm n u2 v) := by
  dsimp only [upperForm, boolVecAdd]
  rw [← boolXorSum_xor]
  apply boolXorSum_congr; intro i
  rw [← boolXorSum_xor]
  apply boolXorSum_congr; intro j
  cases decide (i.val < j.val) <;> cases u1 i <;> cases u2 i <;> cases v j <;> rfl

private theorem upperForm_add_right (n : Nat) (u v1 v2 : BoolVec n) :
    upperForm n u (boolVecAdd v1 v2) = xor (upperForm n u v1) (upperForm n u v2) := by
  dsimp only [upperForm, boolVecAdd]
  rw [← boolXorSum_xor]
  apply boolXorSum_congr; intro i
  rw [← boolXorSum_xor]
  apply boolXorSum_congr; intro j
  cases decide (i.val < j.val) <;> cases u i <;> cases v1 j <;> cases v2 j <;> rfl

private theorem upperForm_basis {n : Nat} (i j : Fin n) :
    upperForm n (boolBasis i) (boolBasis j) = decide (i.val < j.val) := by
  dsimp only [upperForm]
  rw [boolXorSum_single i]
  · rw [boolXorSum_single j]
    · dsimp only [boolBasis]
      rw [decide_eq_true rfl, decide_eq_true rfl]
      cases decide (i.val < j.val) <;> rfl
    · intro k hk
      dsimp only [boolBasis]
      rw [decide_eq_false hk]
      cases decide (i.val < k.val) <;> cases decide (i = i) <;> rfl
  · intro k hk
    refine Eq.trans (b := boolXorSum (fun _ : Fin n => false)) ?_ boolXorSum_false
    apply boolXorSum_congr; intro l
    dsimp only [boolBasis]
    rw [decide_eq_false hk]
    cases decide (k.val < l.val) <;> cases decide (l = j) <;> rfl

private theorem sign_of_xor (a b : Bool) :
    (if xor a b then (-1 : Int) else 1) = (if a then -1 else 1) * (if b then -1 else 1) := by
  cases a <;> cases b <;> rfl

private theorem upperSign_add_left (n : Nat) (u1 u2 v : BoolVec n) :
    upperSign n (boolVecAdd u1 u2) v = upperSign n u1 v * upperSign n u2 v := by
  dsimp only [upperSign]
  rw [upperForm_add_left, sign_of_xor]

private theorem upperSign_add_right (n : Nat) (u v1 v2 : BoolVec n) :
    upperSign n u (boolVecAdd v1 v2) = upperSign n u v1 * upperSign n u v2 := by
  dsimp only [upperSign]
  rw [upperForm_add_right, sign_of_xor]

private def upperCocycle (n : Nat) : SignCocycle (boolVecGrp n) where
  val := upperSign n
  is_sign := fun g h => by
    dsimp only [upperSign]
    cases upperForm n g h
    · exact Or.inl rfl
    · exact Or.inr rfl
  norm_left := fun g => by
    dsimp only [upperSign]
    rw [upperForm_zero_left]
    rfl
  norm_right := fun g => by
    dsimp only [upperSign]
    rw [upperForm_zero_right]
    rfl
  cocycle := fun g h k => by
    change upperSign n g h * upperSign n (boolVecAdd g h) k =
      upperSign n h k * upperSign n g (boolVecAdd h k)
    rw [upperSign_add_left, upperSign_add_right,
        Int.mul_comm (upperSign n g k) (upperSign n h k),
        Int.mul_left_comm (upperSign n g h) (upperSign n h k)]

private theorem part4_universal_matrix_model (n : Nat) (_hn : 2 ≤ n) :
    ∃ σ : SignCocycle (boolVecGrp n),
      (∀ u v, σ.val u v = upperSign n u v) ∧
      (∀ i j : Fin n, altBichar σ (boolBasis i) (boolBasis j) = if i = j then 1 else -1) ∧
      (∀ u v : BoolVec n,
        regComp (leftTwistedReg n u) (leftTwistedReg n v) =
          regSmul (σ.val v u) (leftTwistedReg n (boolVecAdd u v)) ∧
        regComp (rightTwistedReg n u) (rightTwistedReg n v) =
          regSmul (σ.val u v) (rightTwistedReg n (boolVecAdd u v)) ∧
        regComp (leftTwistedReg n u) (rightTwistedReg n v) =
          regComp (rightTwistedReg n v) (leftTwistedReg n u)) ∧
      (∀ (g : Mat n) (i j k l : Fin n),
        (i = k → j ≠ l → regComp (univOminus1Gen g i j) (univOminus1Gen g k l) =
          regNeg (regComp (univOminus1Gen g k l) (univOminus1Gen g i j))) ∧
        (i ≠ k → j = l → regComp (univOminus1Gen g i j) (univOminus1Gen g k l) =
          regNeg (regComp (univOminus1Gen g k l) (univOminus1Gen g i j))) ∧
        (i ≠ k → j ≠ l → regComp (univOminus1Gen g i j) (univOminus1Gen g k l) =
          regComp (univOminus1Gen g k l) (univOminus1Gen g i j))) ∧
      (∀ (g : Mat n), IsClassicalOrth g →
        (∀ i j : Fin n,
          regSum (fun k : Fin n => regComp (univOminus1Gen g i k) (univOminus1Gen g j k)) =
            if i = j then regId n else regSmul 0 (regId n)) ∧
        (∀ i j : Fin n,
          regSum (fun k : Fin n => regComp (univOminus1Gen g k i) (univOminus1Gen g k j)) =
            if i = j then regId n else regSmul 0 (regId n))) ∧
      (∀ i j : Fin n,
        regComp (leftTwistedReg n (boolBasis i)) (rightTwistedReg n (boolBasis j)) ≠
          regSmul 0 (regId n)) := by
  let σ := upperCocycle n
  have halt : ∀ i j : Fin n, altBichar σ (boolBasis i) (boolBasis j) = if i = j then 1 else -1 := by
    intro i j
    dsimp only [altBichar, σ, upperCocycle, upperSign]
    rw [upperForm_basis, upperForm_basis]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, decide_eq_false (Nat.lt_irrefl _)]; rfl
    · rw [if_neg hij]
      have hne : i.val ≠ j.val := fun hv => hij (Fin.ext hv)
      by_cases hlt : i.val < j.val
      · rw [decide_eq_true hlt, decide_eq_false (by omega)]; rfl
      · have hgt : j.val < i.val := by omega
        rw [decide_eq_false hlt, decide_eq_true hgt]; rfl
  have hLcomp : ∀ u v : BoolVec n,
      regComp (leftTwistedReg n u) (leftTwistedReg n v) =
      regSmul (upperSign n v u) (leftTwistedReg n (boolVecAdd u v)) := by
    intro u v
    funext f x
    dsimp only [regComp, leftTwistedReg, regSmul]
    rw [upperSign_add_right, upperSign_add_left,
        ← Int.mul_assoc, Int.mul_left_comm (upperSign n u x) (upperSign n v u),
        Int.mul_assoc (upperSign n v u), ← Int.mul_assoc (upperSign n v u),
        Int.mul_assoc]
    have harg : boolVecAdd v (boolVecAdd u x) = boolVecAdd (boolVecAdd u v) x := by
      have h1 := (boolVecGrp n).add_assoc v u x
      have h2 := (boolVecGrp n).add_comm v u
      exact Eq.trans h1.symm (congrArg (fun w => boolVecAdd w x) h2)
    rw [harg]
  have hRcomp : ∀ u v : BoolVec n,
      regComp (rightTwistedReg n u) (rightTwistedReg n v) =
      regSmul (upperSign n u v) (rightTwistedReg n (boolVecAdd u v)) := by
    intro u v
    funext f x
    dsimp only [regComp, rightTwistedReg, regSmul]
    rw [upperSign_add_left, upperSign_add_right,
        Int.mul_comm (upperSign n x v) (upperSign n u v),
        Int.mul_assoc (upperSign n u v),
        Int.mul_left_comm (upperSign n x u) (upperSign n u v),
        ← Int.mul_assoc (upperSign n x u)]
    have harg : boolVecAdd (boolVecAdd x u) v = boolVecAdd x (boolVecAdd u v) :=
      (boolVecGrp n).add_assoc x u v
    rw [harg]
  have hLRcomm : ∀ u v : BoolVec n,
      regComp (leftTwistedReg n u) (rightTwistedReg n v) =
      regComp (rightTwistedReg n v) (leftTwistedReg n u) := by
    intro u v
    funext f x
    dsimp only [regComp, leftTwistedReg, rightTwistedReg]
    have hcoc := σ.cocycle u x v
    dsimp only [σ, upperCocycle, boolVecGrp] at hcoc
    change upperSign n u x * (upperSign n (boolVecAdd u x) v * f (boolVecAdd (boolVecAdd u x) v)) =
      upperSign n x v * (upperSign n u (boolVecAdd x v) * f (boolVecAdd u (boolVecAdd x v)))
    rw [← Int.mul_assoc, ← Int.mul_assoc, hcoc]
    have harg : boolVecAdd (boolVecAdd u x) v = boolVecAdd u (boolVecAdd x v) :=
      (boolVecGrp n).add_assoc u x v
    rw [harg]
  have hLsq : ∀ i : Fin n,
      regComp (leftTwistedReg n (boolBasis i)) (leftTwistedReg n (boolBasis i)) = regId n := by
    intro i
    rw [hLcomp]
    funext f x
    dsimp only [regSmul, leftTwistedReg, regId, upperSign]
    rw [upperForm_basis, decide_eq_false (Nat.lt_irrefl _)]
    have hzero : boolVecAdd (boolBasis i) (boolBasis i) = (boolVecGrp n).zero :=
      (boolVecGrp n).add_self (boolBasis i)
    rw [hzero, upperForm_zero_left]
    have hx : boolVecAdd (boolVecGrp n).zero x = x := (boolVecGrp n).zero_add x
    rw [hx]; change 1 * (1 * f x) = f x; omega
  have hRsq : ∀ j : Fin n,
      regComp (rightTwistedReg n (boolBasis j)) (rightTwistedReg n (boolBasis j)) = regId n := by
    intro j
    rw [hRcomp]
    funext f x
    dsimp only [regSmul, rightTwistedReg, regId, upperSign]
    rw [upperForm_basis, decide_eq_false (Nat.lt_irrefl _)]
    have hzero : boolVecAdd (boolBasis j) (boolBasis j) = (boolVecGrp n).zero :=
      (boolVecGrp n).add_self (boolBasis j)
    rw [hzero, upperForm_zero_right]
    have hx : boolVecAdd x (boolVecGrp n).zero = x :=
      Eq.trans ((boolVecGrp n).add_comm x _) ((boolVecGrp n).zero_add x)
    rw [hx]; change 1 * (1 * f x) = f x; omega
  have hgen_comp : ∀ (g : Mat n) (i j k l : Fin n),
      regComp (univOminus1Gen g i j) (univOminus1Gen g k l) =
      regSmul (g i j * g k l * upperSign n (boolBasis k) (boolBasis i) *
               upperSign n (boolBasis j) (boolBasis l))
        (regComp (leftTwistedReg n (boolVecAdd (boolBasis i) (boolBasis k)))
                 (rightTwistedReg n (boolVecAdd (boolBasis j) (boolBasis l)))) := by
    intro g i j k l
    funext f x
    dsimp only [univOminus1Gen, regComp, regSmul]
    have hstep1 : leftTwistedReg n (boolBasis i)
        (rightTwistedReg n (boolBasis j)
          (regSmul (g k l) (regComp (leftTwistedReg n (boolBasis k)) (rightTwistedReg n (boolBasis l))) f)) x =
        g k l * (regComp (leftTwistedReg n (boolBasis i))
          (regComp (rightTwistedReg n (boolBasis j))
            (regComp (leftTwistedReg n (boolBasis k)) (rightTwistedReg n (boolBasis l)))) f x) := by
      dsimp only [regSmul, regComp, leftTwistedReg, rightTwistedReg]
      rw [Int.mul_left_comm (upperSign n (boolVecAdd (boolBasis i) x) (boolBasis j)) (g k l),
          Int.mul_left_comm (upperSign n (boolBasis i) x) (g k l)]
    have hmid : regComp (leftTwistedReg n (boolBasis i))
        (regComp (rightTwistedReg n (boolBasis j))
          (regComp (leftTwistedReg n (boolBasis k)) (rightTwistedReg n (boolBasis l)))) =
        regComp (regComp (leftTwistedReg n (boolBasis i)) (leftTwistedReg n (boolBasis k)))
                (regComp (rightTwistedReg n (boolBasis j)) (rightTwistedReg n (boolBasis l))) := by
      funext h y
      have hcomm := congrFun (congrFun (hLRcomm (boolBasis k) (boolBasis j)) (rightTwistedReg n (boolBasis l) h))
        (boolVecAdd (boolBasis i) y)
      dsimp only [regComp, leftTwistedReg] at hcomm ⊢
      exact congrArg (upperSign n (boolBasis i) y * ·) hcomm.symm
    rw [hstep1, hmid, hLcomp, hRcomp]
    dsimp only [regComp, regSmul, leftTwistedReg, rightTwistedReg]
    -- Pure integer multiplication associativity/commutativity
    have hlin : ∀ (c1 c2 c3 c4 c5 v : Int),
        c1 * (c2 * (c3 * (c4 * (c5 * v)))) = c1 * c2 * c3 * c4 * (c5 * v) := by
      intro c1 c2 c3 c4 c5 v
      rw [Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
    have hcomm_inner : upperSign n (boolVecAdd (boolBasis i) (boolBasis k)) x *
        (upperSign n (boolBasis j) (boolBasis l) *
          (upperSign n (boolVecAdd (boolVecAdd (boolBasis i) (boolBasis k)) x)
            (boolVecAdd (boolBasis j) (boolBasis l)) *
            f (boolVecAdd (boolVecAdd (boolVecAdd (boolBasis i) (boolBasis k)) x)
              (boolVecAdd (boolBasis j) (boolBasis l))))) =
        upperSign n (boolBasis j) (boolBasis l) *
          (upperSign n (boolVecAdd (boolBasis i) (boolBasis k)) x *
            (upperSign n (boolVecAdd (boolVecAdd (boolBasis i) (boolBasis k)) x)
              (boolVecAdd (boolBasis j) (boolBasis l)) *
              f (boolVecAdd (boolVecAdd (boolVecAdd (boolBasis i) (boolBasis k)) x)
                (boolVecAdd (boolBasis j) (boolBasis l))))) := by
      rw [Int.mul_left_comm]
    rw [hcomm_inner]
    exact hlin _ _ _ _ _ _
  refine ⟨σ, fun _ _ => rfl, halt, fun u v => ⟨hLcomp u v, hRcomp u v, hLRcomm u v⟩, ?_, ?_, ?_⟩
  · -- 4A: O_{-1}(n) q = -1 commutation relations
    intro g i j k l
    have hgen_ratio : ∀ (s : Int),
        upperSign n (boolBasis k) (boolBasis i) * upperSign n (boolBasis j) (boolBasis l) =
        s * (upperSign n (boolBasis i) (boolBasis k) * upperSign n (boolBasis l) (boolBasis j)) →
        regComp (univOminus1Gen g i j) (univOminus1Gen g k l) =
        regSmul s (regComp (univOminus1Gen g k l) (univOminus1Gen g i j)) := by
      intro s hs
      rw [hgen_comp g i j k l, hgen_comp g k l i j]
      have hl_comm : boolVecAdd (boolBasis i) (boolBasis k) = boolVecAdd (boolBasis k) (boolBasis i) :=
        (boolVecGrp n).add_comm _ _
      have hr_comm : boolVecAdd (boolBasis j) (boolBasis l) = boolVecAdd (boolBasis l) (boolBasis j) :=
        (boolVecGrp n).add_comm _ _
      rw [hl_comm, hr_comm]
      funext f x
      dsimp only [regSmul]
      rw [← Int.mul_assoc]
      apply congrArg (· * _)
      calc g i j * g k l * upperSign n (boolBasis k) (boolBasis i) * upperSign n (boolBasis j) (boolBasis l)
          = (g i j * g k l) * (upperSign n (boolBasis k) (boolBasis i) * upperSign n (boolBasis j) (boolBasis l)) :=
              Int.mul_assoc _ _ _
        _ = (g k l * g i j) * (s * (upperSign n (boolBasis i) (boolBasis k) * upperSign n (boolBasis l) (boolBasis j))) := by
              rw [Int.mul_comm (g i j) (g k l), hs]
        _ = s * (g k l * g i j * upperSign n (boolBasis i) (boolBasis k) * upperSign n (boolBasis l) (boolBasis j)) := by
              rw [Int.mul_left_comm, Int.mul_assoc (g k l * g i j)]
    have hsign_alt : ∀ a b : Fin n,
        upperSign n (boolBasis a) (boolBasis b) =
        (if a = b then 1 else -1) * upperSign n (boolBasis b) (boolBasis a) := by
      intro a b
      have hb := halt a b
      dsimp only [altBichar, σ, upperCocycle] at hb
      have hsq : upperSign n (boolBasis b) (boolBasis a) * upperSign n (boolBasis b) (boolBasis a) = 1 :=
        sign_sq σ (boolBasis b) (boolBasis a)
      calc upperSign n (boolBasis a) (boolBasis b)
          = upperSign n (boolBasis a) (boolBasis b) * 1 := (Int.mul_one _).symm
        _ = upperSign n (boolBasis a) (boolBasis b) *
            (upperSign n (boolBasis b) (boolBasis a) * upperSign n (boolBasis b) (boolBasis a)) := by rw [hsq]
        _ = (upperSign n (boolBasis a) (boolBasis b) * upperSign n (boolBasis b) (boolBasis a)) *
            upperSign n (boolBasis b) (boolBasis a) := (Int.mul_assoc _ _ _).symm
        _ = (if a = b then 1 else -1) * upperSign n (boolBasis b) (boolBasis a) := by rw [hb]
    refine ⟨?_, ?_, ?_⟩
    · intro hik hjl
      subst hik
      have hs : upperSign n (boolBasis i) (boolBasis i) * upperSign n (boolBasis j) (boolBasis l) =
          (-1) * (upperSign n (boolBasis i) (boolBasis i) * upperSign n (boolBasis l) (boolBasis j)) := by
        rw [hsign_alt j l, if_neg hjl, Int.mul_left_comm]
      rw [hgen_ratio (-1) hs]
      funext f x; dsimp only [regSmul, regNeg]; omega
    · intro hik hjl
      subst hjl
      have hs : upperSign n (boolBasis k) (boolBasis i) * upperSign n (boolBasis j) (boolBasis j) =
          (-1) * (upperSign n (boolBasis i) (boolBasis k) * upperSign n (boolBasis j) (boolBasis j)) := by
        rw [hsign_alt k i, if_neg hik.symm, Int.mul_assoc]
      rw [hgen_ratio (-1) hs]
      funext f x; dsimp only [regSmul, regNeg]; omega
    · intro hik hjl
      have hs : upperSign n (boolBasis k) (boolBasis i) * upperSign n (boolBasis j) (boolBasis l) =
          1 * (upperSign n (boolBasis i) (boolBasis k) * upperSign n (boolBasis l) (boolBasis j)) := by
        rw [hsign_alt k i, hsign_alt j l, if_neg hik.symm, if_neg hjl]
        rw [Int.mul_assoc (-1), Int.mul_left_comm (upperSign n (boolBasis i) (boolBasis k)) (-1),
            ← Int.mul_assoc (-1) (-1)]
        rfl
      rw [hgen_ratio 1 hs]
      funext f x; dsimp only [regSmul]; omega
  · -- 4B: Orthogonality preservation for every `g` with `IsClassicalOrth g`
    intro g horth
    constructor
    · intro i j
      funext f x
      dsimp only [regSum]
      have hterm : ∀ k : Fin n,
          regComp (univOminus1Gen g i k) (univOminus1Gen g j k) f x =
          (g i k * g j k) *
            (regComp (leftTwistedReg n (boolBasis i)) (leftTwistedReg n (boolBasis j)) f x) := by
        intro k
        rw [hgen_comp g i k j k]
        have hk0 : boolVecAdd (boolBasis k) (boolBasis k) = (boolVecGrp n).zero :=
          (boolVecGrp n).add_self (boolBasis k)
        have hkk : upperSign n (boolBasis k) (boolBasis k) = 1 := by
          dsimp only [upperSign]; rw [upperForm_basis, decide_eq_false (Nat.lt_irrefl _)]; rfl
        have hR0 : rightTwistedReg n (boolVecGrp n).zero = regId n := by
          funext h y
          dsimp only [rightTwistedReg, regId, upperSign]
          rw [upperForm_zero_right]
          have hy : boolVecAdd y (boolVecGrp n).zero = y :=
            Eq.trans ((boolVecGrp n).add_comm y _) ((boolVecGrp n).zero_add y)
          rw [hy]; change 1 * h y = h y; omega
        rw [hk0, hkk, hR0, hLcomp]
        dsimp only [regComp, regSmul, regId]
        rw [Int.mul_one, Int.mul_assoc]
      rw [intSum_congr _ _ hterm, ← intSum_mul_right, horth.1 i j]
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, if_pos rfl, hLsq i]; dsimp only [regId]; omega
      · rw [if_neg hij, if_neg hij]; dsimp only [regSmul, regId]; omega
    · intro i j
      funext f x
      dsimp only [regSum]
      have hterm : ∀ k : Fin n,
          regComp (univOminus1Gen g k i) (univOminus1Gen g k j) f x =
          (g k i * g k j) *
            (regComp (rightTwistedReg n (boolBasis i)) (rightTwistedReg n (boolBasis j)) f x) := by
        intro k
        rw [hgen_comp g k i k j]
        have hk0 : boolVecAdd (boolBasis k) (boolBasis k) = (boolVecGrp n).zero :=
          (boolVecGrp n).add_self (boolBasis k)
        have hkk : upperSign n (boolBasis k) (boolBasis k) = 1 := by
          dsimp only [upperSign]; rw [upperForm_basis, decide_eq_false (Nat.lt_irrefl _)]; rfl
        have hL0 : leftTwistedReg n (boolVecGrp n).zero = regId n := by
          funext h y
          dsimp only [leftTwistedReg, regId, upperSign]
          rw [upperForm_zero_left]
          have hy : boolVecAdd (boolVecGrp n).zero y = y := (boolVecGrp n).zero_add y
          rw [hy]; change 1 * h y = h y; omega
        rw [hk0, hkk, hL0, hRcomp]
        dsimp only [regComp, regSmul, regId]
        rw [Int.mul_one, Int.mul_assoc]
      rw [intSum_congr _ _ hterm, ← intSum_mul_right, horth.2 i j]
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, if_pos rfl, hRsq i]; dsimp only [regId]; omega
      · rw [if_neg hij, if_neg hij]; dsimp only [regSmul, regId]; omega
  · -- 4C: Non-vanishing of every generator `L(e_i) o R(e_j)`
    intro i j heq
    let constOne : BoolVec n → Int := fun _ => 1
    have hval := congrFun (congrFun heq constOne) (boolVecGrp n).zero
    dsimp only [regComp, leftTwistedReg, rightTwistedReg, regSmul, regId, constOne] at hval
    have h1 := σ.is_sign (boolBasis i) (boolVecGrp n).zero
    have h2 := σ.is_sign (boolVecAdd (boolBasis i) (boolVecGrp n).zero) (boolBasis j)
    dsimp only [σ, upperCocycle] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] at hval <;> omega

end OMA.P_mo_118124

theorem OMA.solution : type_of% @OMA.S_mo_118124.main :=
  ⟨OMA.P_mo_118124.part1_doi_takeuchi,
   OMA.P_mo_118124.part2_zakrzewski,
   OMA.P_mo_118124.part3_banica_bichon,
   OMA.P_mo_118124.part4_universal_matrix_model⟩
