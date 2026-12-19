import OMAStatements.S_mo_282620

namespace OMA.P_mo_282620

open OMA.S_mo_282620

-- ============================================================
-- Section 1: Abelian Group & Unramified Extension Helpers
-- ============================================================

private theorem ab_add_zero (A : AbGrpData) (x : A.Carrier) : A.add x A.zero = x := by
  rw [A.add_comm, A.zero_add]

private theorem ab_add_neg (A : AbGrpData) (x : A.Carrier) : A.add x (A.neg x) = A.zero := by
  rw [A.add_comm, A.neg_add]

private theorem ab_neg_zero (A : AbGrpData) : A.neg A.zero = A.zero := by
  have h := A.neg_add A.zero
  rw [ab_add_zero] at h
  exact h

private theorem ab_neg_add (A : AbGrpData) (x y : A.Carrier) :
    A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := by
  have h : A.add (A.add x y) (A.add (A.neg x) (A.neg y)) = A.zero := by
    rw [A.add_assoc, ← A.add_assoc y, A.add_comm y (A.neg x), A.add_assoc (A.neg x),
        ab_add_neg, ab_add_zero, ab_add_neg]
  have h2 := congrArg (fun t => A.add (A.neg (A.add x y)) t) h
  rw [← A.add_assoc, A.neg_add, A.zero_add, ab_add_zero] at h2
  exact h2.symm

private theorem ab_neg_neg (A : AbGrpData) (x : A.Carrier) : A.neg (A.neg x) = x := by
  have h := A.neg_add (A.neg x)
  have h2 := congrArg (fun t => A.add t x) h
  rw [A.add_assoc, A.neg_add, ab_add_zero, A.zero_add] at h2
  exact h2

private theorem ab_nsmul_add_nat (A : AbGrpData) (m n : Nat) (x : A.Carrier) :
    A.nsmul (m + n) x = A.add (A.nsmul m x) (A.nsmul n x) := by
  induction m with
  | zero => simp only [Nat.zero_add, AbGrpData.nsmul, A.zero_add]
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [AbGrpData.nsmul]
    rw [ih, A.add_assoc]

private theorem ab_nsmul_neg (A : AbGrpData) (n : Nat) (x : A.Carrier) :
    A.nsmul n (A.neg x) = A.neg (A.nsmul n x) := by
  induction n with
  | zero => exact (ab_neg_zero A).symm
  | succ k ih =>
    simp only [AbGrpData.nsmul]
    rw [ih, ab_neg_add]

private theorem ab_nsmul_mul (A : AbGrpData) (m n : Nat) (x : A.Carrier) :
    A.nsmul (m * n) x = A.nsmul m (A.nsmul n x) := by
  induction m with
  | zero => simp only [Nat.zero_mul, AbGrpData.nsmul]
  | succ k ih =>
    rw [Nat.succ_mul, Nat.add_comm (k * n) n, ab_nsmul_add_nat, ih]
    rfl

private theorem ab_zsmul_zero (A : AbGrpData) (x : A.Carrier) : A.zsmul 0 x = A.zero := rfl

private theorem ab_zsmul_neg_int (A : AbGrpData) (z : Int) (x : A.Carrier) :
    A.zsmul (-z) x = A.neg (A.zsmul z x) := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => exact (ab_neg_zero A).symm
    | succ k => rfl
  | negSucc n =>
    change A.nsmul (n + 1) x = A.neg (A.neg (A.nsmul (n + 1) x))
    exact (ab_neg_neg A _).symm

private theorem ab_zsmul_sub_nat (A : AbGrpData) (m n : Nat) (x : A.Carrier) :
    A.zsmul ((m : Int) - (n : Int)) x = A.add (A.nsmul m x) (A.neg (A.nsmul n x)) := by
  by_cases h : n ≤ m
  · have hm : m = (m - n) + n := by omega
    have hsub : ((m : Int) - (n : Int)) = ((m - n : Nat) : Int) := by omega
    rw [hsub]
    change A.nsmul (m - n) x = A.add (A.nsmul m x) (A.neg (A.nsmul n x))
    have h1 : A.nsmul m x = A.add (A.nsmul (m - n) x) (A.nsmul n x) := by
      have := congrArg (fun k => A.nsmul k x) hm
      rw [ab_nsmul_add_nat] at this
      exact this
    rw [h1, A.add_assoc, ab_add_neg, ab_add_zero]
  · have hn : n = (n - m) + m := by omega
    have hpos : n - m = (n - m - 1) + 1 := by omega
    have hsub : ((m : Int) - (n : Int)) = Int.negSucc (n - m - 1) := by omega
    rw [hsub]
    change A.neg (A.nsmul (n - m - 1 + 1) x) = A.add (A.nsmul m x) (A.neg (A.nsmul n x))
    rw [← hpos]
    have h1 : A.nsmul n x = A.add (A.nsmul (n - m) x) (A.nsmul m x) := by
      have := congrArg (fun k => A.nsmul k x) hn
      rw [ab_nsmul_add_nat] at this
      exact this
    rw [h1, ab_neg_add, A.add_comm (A.neg (A.nsmul (n - m) x)), ← A.add_assoc,
        ab_add_neg, A.zero_add]

private theorem ab_zsmul_add_int (A : AbGrpData) (a b : Int) (x : A.Carrier) :
    A.zsmul (a + b) x = A.add (A.zsmul a x) (A.zsmul b x) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      exact ab_nsmul_add_nat A m n x
    | negSucc n =>
      have h : (Int.ofNat m) + (Int.negSucc n) = (m : Int) - ((n + 1 : Nat) : Int) := by
        change (m : Int) + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int); omega
      rw [h]
      exact ab_zsmul_sub_nat A m (n + 1) x
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h : (Int.negSucc m) + (Int.ofNat n) = (n : Int) - ((m + 1 : Nat) : Int) := by
        change Int.negSucc m + (n : Int) = (n : Int) - ((m + 1 : Nat) : Int); omega
      rw [h, A.add_comm]
      exact ab_zsmul_sub_nat A n (m + 1) x
    | negSucc n =>
      have h : (Int.negSucc m) + (Int.negSucc n) = Int.negSucc (m + n + 1) := by omega
      rw [h]
      simp only [AbGrpData.zsmul]
      have hidx : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
      rw [hidx, ab_nsmul_add_nat, ab_neg_add]

private theorem ab_zsmul_mul (A : AbGrpData) (a b : Int) (x : A.Carrier) :
    A.zsmul (a * b) x = A.zsmul a (A.zsmul b x) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact ab_nsmul_mul A m n x
    | negSucc n =>
      have h : (Int.ofNat m) * (Int.negSucc n) = -(((m * (n + 1) : Nat) : Int)) := by
        have h1 : Int.ofNat m = (m : Int) := rfl
        have h2 : Int.negSucc n = -(((n + 1 : Nat) : Int)) := by omega
        rw [h1, h2, Int.mul_neg, ← Int.natCast_mul]
      rw [h, ab_zsmul_neg_int]
      change A.neg (A.nsmul (m * (n + 1)) x) = A.nsmul m (A.neg (A.nsmul (n + 1) x))
      rw [ab_nsmul_mul, ab_nsmul_neg]
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h : (Int.negSucc m) * (Int.ofNat n) = -((((m + 1) * n : Nat) : Int)) := by
        have h1 : Int.negSucc m = -(((m + 1 : Nat) : Int)) := by omega
        have h2 : Int.ofNat n = (n : Int) := rfl
        rw [h1, h2, Int.neg_mul, ← Int.natCast_mul]
      rw [h, ab_zsmul_neg_int]
      change A.neg (A.nsmul ((m + 1) * n) x) = A.neg (A.nsmul (m + 1) (A.nsmul n x))
      rw [ab_nsmul_mul]
    | negSucc n =>
      have h : (Int.negSucc m) * (Int.negSucc n) = (((m + 1) * (n + 1) : Nat) : Int) := by
        have h1 : Int.negSucc m = -(((m + 1 : Nat) : Int)) := by omega
        have h2 : Int.negSucc n = -(((n + 1 : Nat) : Int)) := by omega
        rw [h1, h2, Int.neg_mul, Int.mul_neg, Int.neg_neg, ← Int.natCast_mul]
      rw [h]
      change A.nsmul ((m + 1) * (n + 1)) x = A.neg (A.nsmul (m + 1) (A.neg (A.nsmul (n + 1) x)))
      rw [ab_nsmul_neg, ab_neg_neg, ab_nsmul_mul]

private theorem unram_val_neg (E : UnramExtData) (x : E.Lmul.Carrier) :
    E.val (E.Lmul.neg x) = - E.val x := by
  have h := E.val_add (E.Lmul.neg x) x
  rw [E.Lmul.neg_add, E.val_zero] at h
  omega

private theorem unram_val_nsmul (E : UnramExtData) (n : Nat) (x : E.Lmul.Carrier) :
    E.val (E.Lmul.nsmul n x) = (n : Int) * E.val x := by
  induction n with
  | zero => simp only [AbGrpData.nsmul, E.val_zero]; omega
  | succ k ih =>
    simp only [AbGrpData.nsmul]
    rw [E.val_add, ih]
    have hk : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [hk, Int.add_mul, Int.one_mul, Int.add_comm]

private theorem unram_val_zsmul (E : UnramExtData) (z : Int) (x : E.Lmul.Carrier) :
    E.val (E.Lmul.zsmul z x) = z * E.val x := by
  cases z with
  | ofNat n => exact unram_val_nsmul E n x
  | negSucc n =>
    simp only [AbGrpData.zsmul]
    rw [unram_val_neg, unram_val_nsmul]
    have h : Int.negSucc n = -(((n + 1 : Nat) : Int)) := by omega
    rw [h, Int.neg_mul]

private theorem unram_act_zero (E : UnramExtData) (g : E.Γ.Carrier) :
    E.act g E.Lmul.zero = E.Lmul.zero := by
  have h := E.act_add g E.Lmul.zero E.Lmul.zero
  rw [E.Lmul.zero_add] at h
  have h2 := congrArg (fun t => E.Lmul.add (E.Lmul.neg (E.act g E.Lmul.zero)) t) h
  rw [E.Lmul.neg_add, ← E.Lmul.add_assoc, E.Lmul.neg_add, E.Lmul.zero_add] at h2
  exact h2.symm

private theorem unram_act_neg (E : UnramExtData) (g : E.Γ.Carrier) (x : E.Lmul.Carrier) :
    E.act g (E.Lmul.neg x) = E.Lmul.neg (E.act g x) := by
  have h := E.act_add g (E.Lmul.neg x) x
  rw [E.Lmul.neg_add, unram_act_zero] at h
  have h2 := congrArg (fun t => E.Lmul.add t (E.Lmul.neg (E.act g x))) h
  rw [E.Lmul.zero_add, E.Lmul.add_assoc, ab_add_neg, ab_add_zero] at h2
  exact h2.symm

private theorem unram_act_nsmul (E : UnramExtData) (g : E.Γ.Carrier) (n : Nat) (x : E.Lmul.Carrier) :
    E.act g (E.Lmul.nsmul n x) = E.Lmul.nsmul n (E.act g x) := by
  induction n with
  | zero => exact unram_act_zero E g
  | succ k ih =>
    simp only [AbGrpData.nsmul]
    rw [E.act_add, ih]

private theorem unram_act_zsmul (E : UnramExtData) (g : E.Γ.Carrier) (z : Int) (x : E.Lmul.Carrier) :
    E.act g (E.Lmul.zsmul z x) = E.Lmul.zsmul z (E.act g x) := by
  cases z with
  | ofNat n => exact unram_act_nsmul E g n x
  | negSucc n =>
    simp only [AbGrpData.zsmul]
    rw [unram_act_neg, unram_act_nsmul]

-- ============================================================
-- Section 2: Z[Gamma]-Lattice Linearity & Neron Valuation Sequence
-- ============================================================

private theorem lattice_act_neg {Γ : GrpData} (Y : ZGammaLattice Γ) (g : Γ.Carrier)
    (v : Fin Y.rank → Int) :
    Y.act g (fun i => - v i) = fun i => - Y.act g v i := by
  have h := Y.act_add g (fun i => - v i) v
  have h0 : (fun i => - v i + v i) = fun _ => 0 := funext fun i => Int.add_left_neg (v i)
  rw [h0, Y.act_zero] at h
  funext i
  have hi := congrFun h i
  omega

private theorem lattice_act_nsmul {Γ : GrpData} (Y : ZGammaLattice Γ) (g : Γ.Carrier)
    (n : Nat) (v : Fin Y.rank → Int) :
    Y.act g (fun i => (n : Int) * v i) = fun i => (n : Int) * Y.act g v i := by
  induction n with
  | zero =>
    have h0 : (fun i => ((0 : Nat) : Int) * v i) = fun _ => 0 := funext fun _ => Int.zero_mul _
    rw [h0, Y.act_zero]
    funext i; exact (Int.zero_mul _).symm
  | succ k ih =>
    have h1 : (fun i => ((k + 1 : Nat) : Int) * v i) = fun i => v i + (k : Int) * v i :=
      funext fun i => by
        have hk : ((k + 1 : Nat) : Int) = 1 + (k : Int) := by omega
        rw [hk, Int.add_mul, Int.one_mul]
    rw [h1, Y.act_add, ih]
    funext i
    have hk : ((k + 1 : Nat) : Int) = 1 + (k : Int) := by omega
    rw [hk, Int.add_mul, Int.one_mul]

private theorem lattice_act_zsmul {Γ : GrpData} (Y : ZGammaLattice Γ) (g : Γ.Carrier)
    (z : Int) (v : Fin Y.rank → Int) :
    Y.act g (fun i => z * v i) = fun i => z * Y.act g v i := by
  cases z with
  | ofNat n => exact lattice_act_nsmul Y g n v
  | negSucc n =>
    have h : Int.negSucc n = -(((n + 1 : Nat) : Int)) := by omega
    rw [h]
    have h1 : (fun i => (-(((n + 1 : Nat) : Int))) * v i) =
        fun i => -((((n + 1 : Nat) : Int)) * v i) := funext fun i => Int.neg_mul _ _
    rw [h1, lattice_act_neg, lattice_act_nsmul]
    funext i; exact (Int.neg_mul _ _).symm

/-- Linear combination of standard basis vectors up to index `k`. -/
private def basisSum {r : Nat} (v : Fin r → Int) : Nat → (Fin r → Int)
  | 0 => fun _ => 0
  | k + 1 =>
    if h : k < r then
      fun i => v ⟨k, h⟩ * (if i.val = k then 1 else 0) + basisSum v k i
    else basisSum v k

private theorem basisSum_eval {r : Nat} (v : Fin r → Int) (k : Nat) (i : Fin r) :
    basisSum v k i = if i.val < k then v i else 0 := by
  induction k with
  | zero => simp only [basisSum, Nat.not_lt_zero, ↓reduceIte]
  | succ m ih =>
    simp only [basisSum]
    by_cases hm : m < r
    · simp only [hm, ↓reduceDIte, ih]
      by_cases heq : i.val = m
      · have hi : i = ⟨m, hm⟩ := Fin.ext heq
        subst hi
        simp only [Nat.lt_irrefl, Nat.lt_succ_self, ↓reduceIte, Int.mul_one, Int.add_zero]
      · simp only [heq, ↓reduceIte, Int.mul_zero, Int.zero_add]
        by_cases hlt : i.val < m
        · have h1 : i.val < m + 1 := by omega
          simp only [hlt, h1, ↓reduceIte]
        · have h1 : ¬(i.val < m + 1) := by omega
          simp only [hlt, h1, ↓reduceIte]
    · simp only [hm, ↓reduceDIte, ih]
      have hi := i.isLt
      have h1 : i.val < m := by omega
      have h2 : i.val < m + 1 := by omega
      simp only [h1, h2, ↓reduceIte]

private theorem basisSum_full {r : Nat} (v : Fin r → Int) : basisSum v r = v := by
  funext i
  rw [basisSum_eval]
  simp only [i.isLt, ↓reduceIte]

private def latticeMatrixSum {Γ : GrpData} (Y : ZGammaLattice Γ) (g : Γ.Carrier)
    (v : Fin Y.rank → Int) (i : Fin Y.rank) : Nat → Int
  | 0 => 0
  | k + 1 =>
    if h : k < Y.rank then
      let e_k : Fin Y.rank → Int := fun j => if j.val = k then 1 else 0
      Y.act g e_k i * v ⟨k, h⟩ + latticeMatrixSum Y g v i k
    else latticeMatrixSum Y g v i k

private theorem lattice_act_basisSum {Γ : GrpData} (Y : ZGammaLattice Γ) (g : Γ.Carrier)
    (v : Fin Y.rank → Int) (k : Nat) (i : Fin Y.rank) :
    Y.act g (basisSum v k) i = latticeMatrixSum Y g v i k := by
  induction k with
  | zero =>
    simp only [basisSum, latticeMatrixSum, Y.act_zero]
  | succ m ih =>
    simp only [basisSum, latticeMatrixSum]
    by_cases hm : m < Y.rank
    · simp only [hm, ↓reduceDIte]
      rw [Y.act_add, lattice_act_zsmul]
      dsimp only
      rw [ih, Int.mul_comm]
    · simp only [hm, ↓reduceDIte]
      exact ih

private theorem lattice_act_eq_matrixSum {Γ : GrpData} (Y : ZGammaLattice Γ) (g : Γ.Carrier)
    (v : Fin Y.rank → Int) (i : Fin Y.rank) :
    Y.act g v i = latticeMatrixSum Y g v i Y.rank := by
  have h := lattice_act_basisSum Y g v Y.rank i
  rw [basisSum_full] at h
  exact h

private theorem val_tensorAct_go (E : UnramExtData) (Y : ZGammaLattice E.Γ) (g : E.Γ.Carrier)
    (f : Fin Y.rank → E.Lmul.Carrier) (i : Fin Y.rank) (k : Nat) :
    E.val (tensorAct.sumRec Y E.Lmul E.act g f i k) =
    latticeMatrixSum Y g (fun j => E.val (f j)) i k := by
  induction k with
  | zero =>
    simp only [tensorAct.sumRec, latticeMatrixSum, E.val_zero]
  | succ m ih =>
    simp only [tensorAct.sumRec, latticeMatrixSum]
    by_cases hm : m < Y.rank
    · simp only [hm, ↓reduceDIte]
      rw [E.val_add, unram_val_zsmul, E.val_act, ih]
    · simp only [hm, ↓reduceDIte]
      exact ih

private theorem val_tensorAct (E : UnramExtData) (Y : ZGammaLattice E.Γ) (g : E.Γ.Carrier)
    (f : Fin Y.rank → E.Lmul.Carrier) (i : Fin Y.rank) :
    E.val (tensorAct Y E.Lmul E.act g f i) = Y.act g (fun j => E.val (f j)) i := by
  rw [lattice_act_eq_matrixSum]
  exact val_tensorAct_go E Y g f i Y.rank

private theorem tensorAct_varpi_go (E : UnramExtData) (Y : ZGammaLattice E.Γ) (g : E.Γ.Carrier)
    (v : Fin Y.rank → Int) (i : Fin Y.rank) (k : Nat) :
    tensorAct.sumRec Y E.Lmul E.act g (fun j => E.Lmul.zsmul (v j) E.varpi) i k =
    E.Lmul.zsmul (latticeMatrixSum Y g v i k) E.varpi := by
  induction k with
  | zero =>
    simp only [tensorAct.sumRec, latticeMatrixSum, ab_zsmul_zero]
  | succ m ih =>
    simp only [tensorAct.sumRec, latticeMatrixSum]
    by_cases hm : m < Y.rank
    · simp only [hm, ↓reduceDIte]
      rw [unram_act_zsmul, E.act_varpi, ← ab_zsmul_mul, ih, ← ab_zsmul_add_int]
    · simp only [hm, ↓reduceDIte]
      exact ih

private def neronValMap (E : UnramExtData) (Y : ZGammaLattice E.Γ)
    (x : TorusKPoints E Y) : NeronComponentGroup Y where
  vec := fun i => E.val (x.coords i)
  galois_inv g := funext fun i => by
    rw [← val_tensorAct E Y g x.coords i, x.galois_inv g]

private theorem part1_neron_exact_seq (E : UnramExtData) (Y : ZGammaLattice E.Γ) :
    ∃ (valMap : TorusKPoints E Y → NeronComponentGroup Y),
      (∀ x y : IntegralTorusPoints E Y, x.toK = y.toK → x = y) ∧
      (∀ x : TorusKPoints E Y,
        (valMap x).vec = (fun _ => 0) ↔ ∃ u : IntegralTorusPoints E Y, u.toK = x) ∧
      (∀ c : NeronComponentGroup Y, ∃ x : TorusKPoints E Y, valMap x = c) := by
  refine ⟨neronValMap E Y, ?_, ?_, ?_⟩
  · intro x y h
    cases x; cases y; dsimp only at h; subst h; rfl
  · intro x
    constructor
    · intro h
      refine ⟨⟨x, fun i => congrFun h i⟩, rfl⟩
    · rintro ⟨u, rfl⟩
      funext i
      exact u.is_unit i
  · intro c
    let x : TorusKPoints E Y :=
      { coords := fun i => E.Lmul.zsmul (c.vec i) E.varpi
        galois_inv := fun g => funext fun i => by
          show tensorAct.sumRec Y E.Lmul E.act g (fun j => E.Lmul.zsmul (c.vec j) E.varpi) i Y.rank =
               E.Lmul.zsmul (c.vec i) E.varpi
          rw [tensorAct_varpi_go, ← lattice_act_eq_matrixSum, c.galois_inv g] }
    refine ⟨x, ?_⟩
    have hvec : (neronValMap E Y x).vec = c.vec := funext fun i => by
      dsimp only [neronValMap, x]
      rw [unram_val_zsmul, E.val_varpi, Int.mul_one]
    cases c
    dsimp only [neronValMap] at hvec ⊢
    congr 1

private theorem part2_anisotropic_iff (E : UnramExtData) (Y : ZGammaLattice E.Γ) :
    (∀ x : TorusKPoints E Y, ∃ u : IntegralTorusPoints E Y, u.toK = x) ↔
    (∀ c : NeronComponentGroup Y, c.vec = fun _ => 0) := by
  rcases part1_neron_exact_seq E Y with ⟨valMap, _, hexact, hsurj⟩
  constructor
  · intro hall c
    rcases hsurj c with ⟨x, rfl⟩
    exact (hexact x).mpr (hall x)
  · intro hzero x
    exact (hexact x).mp (hzero (valMap x))

private theorem part2_split_nontrivial :
    ∃ c : NeronComponentGroup (splitRank1Lattice unramQuadExt.Γ), c.vec ≠ fun _ => 0 := by
  refine ⟨⟨fun _ => 1, fun _ => rfl⟩, fun h => ?_⟩
  have h0 := congrFun h ⟨0, by decide⟩
  dsimp only at h0
  omega

private theorem part2_norm1_trivial :
    ∀ c : NeronComponentGroup norm1AnisotropicLattice, c.vec = fun _ => 0 := by
  intro c
  funext i
  have h := congrFun (c.galois_inv true) i
  dsimp only [norm1AnisotropicLattice] at h
  omega

-- ============================================================
-- Section 3: Pinned Galois Datum for Unramified SU_3
-- ============================================================

private def a2IdAut : PinnedAut a2PinnedRootDatum where
  actX := id
  invX := id
  actY := id
  invY := id
  permR := id
  actX_zero := rfl
  actX_add := fun _ _ => rfl
  actY_zero := rfl
  actY_add := fun _ _ => rfl
  left_invX := fun _ => rfl
  right_invX := fun _ => rfl
  left_invY := fun _ => rfl
  right_invY := fun _ => rfl
  preserves_pairing := fun _ _ => rfl
  preserves_roots := fun _ => rfl
  preserves_coroots := fun _ => rfl
  preserves_simple := fun _ => rfl

/-- Order-2 Dynkin diagram outer automorphism of `A_2` swapping the two simple roots `alpha_1 <-> alpha_2`
(giving the unramified quasi-split unitary group `SU_3(L/K)` over `O_K`). -/
private def a2OuterAut : PinnedAut a2PinnedRootDatum where
  actX := fun v i => v ⟨1 - i.val, by have hi := i.isLt; dsimp only [a2PinnedRootDatum] at hi ⊢; omega⟩
  invX := fun v i => v ⟨1 - i.val, by have hi := i.isLt; dsimp only [a2PinnedRootDatum] at hi ⊢; omega⟩
  actY := fun v i => v ⟨1 - i.val, by have hi := i.isLt; dsimp only [a2PinnedRootDatum] at hi ⊢; omega⟩
  invY := fun v i => v ⟨1 - i.val, by have hi := i.isLt; dsimp only [a2PinnedRootDatum] at hi ⊢; omega⟩
  permR := fun α =>
    match α.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨2, by decide⟩
    | 3 => ⟨4, by decide⟩
    | 4 => ⟨3, by decide⟩
    | _ => ⟨5, by decide⟩
  actX_zero := funext fun _ => rfl
  actX_add := fun _ _ => funext fun _ => rfl
  actY_zero := funext fun _ => rfl
  actY_add := fun _ _ => funext fun _ => rfl
  left_invX := fun v => funext fun i => by
    have hi := i.isLt; dsimp only [a2PinnedRootDatum] at hi
    have h : (1 - (1 - i.val)) = i.val := by omega
    exact congrArg v (Fin.ext h)
  right_invX := fun v => funext fun i => by
    have hi := i.isLt; dsimp only [a2PinnedRootDatum] at hi
    have h : (1 - (1 - i.val)) = i.val := by omega
    exact congrArg v (Fin.ext h)
  left_invY := fun v => funext fun i => by
    have hi := i.isLt; dsimp only [a2PinnedRootDatum] at hi
    have h : (1 - (1 - i.val)) = i.val := by omega
    exact congrArg v (Fin.ext h)
  right_invY := fun v => funext fun i => by
    have hi := i.isLt; dsimp only [a2PinnedRootDatum] at hi
    have h : (1 - (1 - i.val)) = i.val := by omega
    exact congrArg v (Fin.ext h)
  preserves_pairing := fun x y => by
    show x ⟨0, by decide⟩ * y ⟨0, by decide⟩ + (x ⟨1, by decide⟩ * y ⟨1, by decide⟩ + 0) =
         x ⟨1, by decide⟩ * y ⟨1, by decide⟩ + (x ⟨0, by decide⟩ * y ⟨0, by decide⟩ + 0)
    omega
  preserves_roots := fun α => funext fun i => by revert α i; decide
  preserves_coroots := fun α => funext fun i => by revert α i; decide
  preserves_simple := by decide

private theorem part3_a2_unitary_datum :
    ∃ D : PinnedGaloisDatum z2Grp,
      D.datum = a2PinnedRootDatum ∧
      ∃ v : Fin D.cocharLattice.rank → Int, D.cocharLattice.act true v ≠ v := by
  let D : PinnedGaloisDatum z2Grp :=
    { datum := a2PinnedRootDatum
      rho := fun g => match g with | false => a2IdAut | true => a2OuterAut
      rho_one_X := fun _ => rfl
      rho_mul_X := fun g h v => by
        cases g <;> cases h
        · rfl
        · rfl
        · rfl
        · exact (a2OuterAut.left_invX v).symm
      rho_one_Y := fun _ => rfl
      rho_mul_Y := fun g h v => by
        cases g <;> cases h
        · rfl
        · rfl
        · rfl
        · exact (a2OuterAut.left_invY v).symm }
  refine ⟨D, rfl, fun i => if i.val = 0 then 1 else 0, fun h => ?_⟩
  have h0 := congrFun h ⟨0, by decide⟩
  dsimp only [D, PinnedGaloisDatum.cocharLattice, a2OuterAut] at h0
  omega

-- ============================================================
-- Section 4: ValuedField Algebra & SL_2 Hyperspecial Subgroups
-- ============================================================

private theorem vf_add_zero (K : ValuedField) (a : K.Carrier) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

private theorem vf_neg_add (K : ValuedField) (a : K.Carrier) : K.add (K.neg a) a = K.zero := by
  rw [K.add_comm, K.add_neg]

private theorem vf_mul_one (K : ValuedField) (a : K.Carrier) : K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

private theorem vf_right_distrib (K : ValuedField) (a b c : K.Carrier) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

private theorem vf_mul_zero (K : ValuedField) (a : K.Carrier) : K.mul a K.zero = K.zero := by
  have h1 : K.add (K.mul a K.zero) (K.mul a K.zero) = K.add (K.mul a K.zero) K.zero := by
    rw [← K.left_distrib, K.zero_add, vf_add_zero]
  have h2 := congrArg (fun t => K.add (K.neg (K.mul a K.zero)) t) h1
  rw [← K.add_assoc, ← K.add_assoc, vf_neg_add, K.zero_add, K.zero_add] at h2
  exact h2

private theorem vf_zero_mul (K : ValuedField) (a : K.Carrier) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, vf_mul_zero]

private theorem vf_neg_zero (K : ValuedField) : K.neg K.zero = K.zero := by
  have h := K.add_neg K.zero
  rw [K.zero_add] at h
  exact h

private theorem vf_mul_neg (K : ValuedField) (a b : K.Carrier) :
    K.mul a (K.neg b) = K.neg (K.mul a b) := by
  have h1 : K.add (K.mul a b) (K.mul a (K.neg b)) = K.zero := by
    rw [← K.left_distrib, K.add_neg, vf_mul_zero]
  have h2 := congrArg (fun t => K.add (K.neg (K.mul a b)) t) h1
  rw [← K.add_assoc, vf_neg_add, K.zero_add, vf_add_zero] at h2
  exact h2

private theorem vf_neg_mul (K : ValuedField) (a b : K.Carrier) :
    K.mul (K.neg a) b = K.neg (K.mul a b) := by
  rw [K.mul_comm, vf_mul_neg, K.mul_comm]

private theorem vf_neg_add_dist (K : ValuedField) (a b : K.Carrier) :
    K.neg (K.add a b) = K.add (K.neg a) (K.neg b) := by
  have h : K.add (K.add a b) (K.add (K.neg a) (K.neg b)) = K.zero := by
    rw [K.add_assoc, ← K.add_assoc b, K.add_comm b (K.neg a), K.add_assoc (K.neg a),
        K.add_neg, vf_add_zero, K.add_neg]
  have h2 := congrArg (fun t => K.add (K.neg (K.add a b)) t) h
  rw [← K.add_assoc, vf_neg_add, K.zero_add, vf_add_zero] at h2
  exact h2.symm

private theorem vf_neg_neg (K : ValuedField) (a : K.Carrier) : K.neg (K.neg a) = a := by
  have h := K.add_neg (K.neg a)
  have h2 := congrArg (fun t => K.add a t) h
  rw [← K.add_assoc, K.add_neg, K.zero_add, vf_add_zero] at h2
  exact h2

private theorem vf_add4 (K : ValuedField) (a b c d : K.Carrier) :
    K.add (K.add a b) (K.add c d) = K.add (K.add a c) (K.add b d) := by
  rw [K.add_assoc, ← K.add_assoc b, K.add_comm b c, K.add_assoc c, ← K.add_assoc]

private theorem vf_inv_mul_cancel (K : ValuedField) (a : K.Carrier) (ha : a ≠ K.zero) :
    K.mul (K.inv a) a = K.one := by
  rw [K.mul_comm, K.mul_inv_cancel a ha]

private theorem vf_mul_ne_zero (K : ValuedField) (a b : K.Carrier)
    (ha : a ≠ K.zero) (hb : b ≠ K.zero) : K.mul a b ≠ K.zero := by
  intro h
  have h1 := congrArg (fun t => K.mul (K.inv a) t) h
  rw [← K.mul_assoc, vf_inv_mul_cancel K a ha, K.one_mul, vf_mul_zero] at h1
  exact hb h1

private theorem vf_inv_ne_zero (K : ValuedField) (a : K.Carrier) (ha : a ≠ K.zero) :
    K.inv a ≠ K.zero := by
  intro h
  have h1 := K.mul_inv_cancel a ha
  rw [h, vf_mul_zero] at h1
  exact K.zero_ne_one h1

private theorem vf_neg_ne_zero (K : ValuedField) (a : K.Carrier) (ha : a ≠ K.zero) :
    K.neg a ≠ K.zero := by
  intro h
  have h1 := congrArg K.neg h
  rw [vf_neg_neg, vf_neg_zero] at h1
  exact ha h1

private theorem vf_val_inv (K : ValuedField) (a : K.Carrier) (ha : a ≠ K.zero) :
    K.val (K.inv a) = - K.val a := by
  have h := K.val_mul a (K.inv a) ha (vf_inv_ne_zero K a ha)
  rw [K.mul_inv_cancel a ha, K.val_one] at h
  omega

private theorem vf_inO_zero (K : ValuedField) : K.inO K.zero := Or.inl rfl

private theorem vf_inO_one (K : ValuedField) : K.inO K.one := Or.inr (by rw [K.val_one]; omega)

private theorem vf_inO_neg (K : ValuedField) (a : K.Carrier) (ha : K.inO a) : K.inO (K.neg a) := by
  rcases ha with rfl | hge
  · exact Or.inl (vf_neg_zero K)
  · by_cases h0 : a = K.zero
    · rw [h0]; exact Or.inl (vf_neg_zero K)
    · exact Or.inr (by rw [K.val_neg a h0]; exact hge)

private theorem vf_inO_add (K : ValuedField) (a b : K.Carrier) (ha : K.inO a) (hb : K.inO b) :
    K.inO (K.add a b) := by
  rcases ha with rfl | ha_ge
  · rw [K.zero_add]; exact hb
  · rcases hb with rfl | hb_ge
    · rw [vf_add_zero]; exact Or.inr ha_ge
    · by_cases ha0 : a = K.zero
      · rw [ha0, K.zero_add]; exact Or.inr hb_ge
      · by_cases hb0 : b = K.zero
        · rw [hb0, vf_add_zero]; exact Or.inr ha_ge
        · by_cases hab0 : K.add a b = K.zero
          · exact Or.inl hab0
          · right
            have hmin := K.val_add_ge a b ha0 hb0 hab0
            omega

private theorem vf_inO_mul (K : ValuedField) (a b : K.Carrier) (ha : K.inO a) (hb : K.inO b) :
    K.inO (K.mul a b) := by
  rcases ha with rfl | ha_ge
  · rw [vf_zero_mul]; exact Or.inl rfl
  · rcases hb with rfl | hb_ge
    · rw [vf_mul_zero]; exact Or.inl rfl
    · by_cases ha0 : a = K.zero
      · rw [ha0, vf_zero_mul]; exact Or.inl rfl
      · by_cases hb0 : b = K.zero
        · rw [hb0, vf_mul_zero]; exact Or.inl rfl
        · right
          rw [K.val_mul a b ha0 hb0]
          omega

private theorem mat2_det_id (K : ValuedField) : (Mat2.id K).det = K.one := by
  dsimp only [Mat2.id, Mat2.det]
  rw [K.one_mul, vf_mul_zero, vf_neg_zero, vf_add_zero]

private theorem mat2_det_mul {K : ValuedField} (M N : Mat2 K) :
    (Mat2.mul M N).det = K.mul M.det N.det := by
  dsimp only [Mat2.mul, Mat2.det]
  -- Expand both sides into sums of 4-fold products and cancel cross terms
  rw [K.left_distrib, vf_right_distrib, vf_right_distrib,
      K.left_distrib, vf_right_distrib, vf_right_distrib,
      vf_neg_add_dist, vf_neg_add_dist, vf_neg_add_dist]
  rw [K.left_distrib, vf_right_distrib, vf_right_distrib,
      vf_mul_neg, vf_neg_mul, vf_mul_neg, vf_neg_mul, vf_neg_neg]
  have h1 : K.mul (K.mul M.a N.a) (K.mul M.c N.b) = K.mul (K.mul M.a N.b) (K.mul M.c N.a) := by
    rw [K.mul_assoc, K.mul_assoc, ← K.mul_assoc N.a, K.mul_comm N.a M.c,
        K.mul_assoc M.c, K.mul_comm N.a N.b, ← K.mul_assoc M.c, K.mul_comm M.c N.b,
        K.mul_assoc N.b]
  have h2 : K.mul (K.mul M.b N.c) (K.mul M.d N.d) = K.mul (K.mul M.b N.d) (K.mul M.d N.c) := by
    rw [K.mul_assoc, K.mul_assoc, ← K.mul_assoc N.c, K.mul_comm N.c M.d,
        K.mul_assoc M.d, K.mul_comm N.c N.d, ← K.mul_assoc M.d, K.mul_comm M.d N.d,
        K.mul_assoc N.d]
  have h3 : K.mul (K.mul M.a N.a) (K.mul M.d N.d) = K.mul (K.mul M.a M.d) (K.mul N.a N.d) := by
    rw [K.mul_assoc, K.mul_assoc, ← K.mul_assoc N.a, K.mul_comm N.a M.d, K.mul_assoc M.d]
  have h4 : K.mul (K.mul M.b N.c) (K.mul M.c N.b) = K.mul (K.mul M.b M.c) (K.mul N.b N.c) := by
    rw [K.mul_assoc, K.mul_assoc, ← K.mul_assoc N.c, K.mul_comm N.c M.c,
        K.mul_assoc M.c, K.mul_comm N.c N.b]
  have h5 : K.mul (K.mul M.a N.b) (K.mul M.d N.c) = K.mul (K.mul M.a M.d) (K.mul N.b N.c) := by
    rw [K.mul_assoc, K.mul_assoc, ← K.mul_assoc N.b, K.mul_comm N.b M.d, K.mul_assoc M.d]
  have h6 : K.mul (K.mul M.b N.d) (K.mul M.c N.a) = K.mul (K.mul M.b M.c) (K.mul N.a N.d) := by
    rw [K.mul_assoc, K.mul_assoc, ← K.mul_assoc N.d, K.mul_comm N.d M.c,
        K.mul_assoc M.c, K.mul_comm N.d N.a]
  rw [h1, h2, h3, h4, h5, h6]
  let t1 := K.mul (K.mul M.a M.d) (K.mul N.a N.d)
  let t2 := K.mul (K.mul M.b M.c) (K.mul N.b N.c)
  let t3 := K.mul (K.mul M.a M.d) (K.mul N.b N.c)
  let t4 := K.mul (K.mul M.b M.c) (K.mul N.a N.d)
  let c1 := K.mul (K.mul M.a N.b) (K.mul M.c N.a)
  let c2 := K.mul (K.mul M.b N.d) (K.mul M.d N.c)
  show K.add (K.add (K.add c1 t2) (K.add t1 c2))
             (K.add (K.add (K.neg c1) (K.neg t4)) (K.add (K.neg t3) (K.neg c2))) =
       K.add (K.add t1 (K.neg t4)) (K.add (K.neg t3) t2)
  rw [vf_add4 K (K.add c1 t2) (K.add t1 c2) (K.add (K.neg c1) (K.neg t4)) (K.add (K.neg t3) (K.neg c2)),
      vf_add4 K c1 t2 (K.neg c1) (K.neg t4), K.add_neg, K.zero_add,
      vf_add4 K t1 c2 (K.neg t3) (K.neg c2), K.add_neg, vf_add_zero,
      K.add_comm (K.add t2 (K.neg t4)),
      vf_add4 K t1 (K.neg t3) t2 (K.neg t4), K.add_comm (K.neg t3) (K.neg t4),
      vf_add4 K t1 t2 (K.neg t4) (K.neg t3), K.add_comm t2 (K.neg t3)]

private theorem mat2_mul_assoc {K : ValuedField} (A B C : Mat2 K) :
    Mat2.mul (Mat2.mul A B) C = Mat2.mul A (Mat2.mul B C) := by
  dsimp only [Mat2.mul]
  congr 1
  · rw [vf_right_distrib, vf_right_distrib, K.left_distrib, K.left_distrib,
        K.mul_assoc, K.mul_assoc, K.mul_assoc, K.mul_assoc, vf_add4]
  · rw [vf_right_distrib, vf_right_distrib, K.left_distrib, K.left_distrib,
        K.mul_assoc, K.mul_assoc, K.mul_assoc, K.mul_assoc, vf_add4]
  · rw [vf_right_distrib, vf_right_distrib, K.left_distrib, K.left_distrib,
        K.mul_assoc, K.mul_assoc, K.mul_assoc, K.mul_assoc, vf_add4]
  · rw [vf_right_distrib, vf_right_distrib, K.left_distrib, K.left_distrib,
        K.mul_assoc, K.mul_assoc, K.mul_assoc, K.mul_assoc, vf_add4]

private theorem mat2_mul_id {K : ValuedField} (A : Mat2 K) : Mat2.mul A (Mat2.id K) = A := by
  cases A; dsimp only [Mat2.mul, Mat2.id]
  congr 1
  · rw [vf_mul_one, vf_mul_zero, vf_add_zero]
  · rw [vf_mul_zero, vf_mul_one, K.zero_add]
  · rw [vf_mul_one, vf_mul_zero, vf_add_zero]
  · rw [vf_mul_zero, vf_mul_one, K.zero_add]

private theorem mat2_id_mul {K : ValuedField} (A : Mat2 K) : Mat2.mul (Mat2.id K) A = A := by
  cases A; dsimp only [Mat2.mul, Mat2.id]
  congr 1
  · rw [K.one_mul, vf_zero_mul, vf_add_zero]
  · rw [K.one_mul, vf_zero_mul, vf_add_zero]
  · rw [vf_zero_mul, K.one_mul, K.zero_add]
  · rw [vf_zero_mul, K.one_mul, K.zero_add]

private theorem gl2_mul_invMat {K : ValuedField} (P : GL2 K) :
    Mat2.mul P.mat P.invMat = Mat2.id K := by
  dsimp only [Mat2.mul, GL2.invMat, Mat2.id]
  congr 1
  · rw [K.mul_comm (K.inv P.mat.det) P.mat.d, ← K.mul_assoc,
        K.mul_comm (K.inv P.mat.det) (K.neg P.mat.c), ← K.mul_assoc,
        vf_mul_neg, ← vf_right_distrib]
    exact K.mul_inv_cancel P.mat.det P.det_ne_zero
  · rw [K.mul_comm (K.inv P.mat.det) (K.neg P.mat.b), ← K.mul_assoc,
        K.mul_comm (K.inv P.mat.det) P.mat.a, ← K.mul_assoc,
        vf_mul_neg, K.mul_comm P.mat.b P.mat.a, ← vf_right_distrib, vf_neg_add, vf_zero_mul]
  · rw [K.mul_comm (K.inv P.mat.det) P.mat.d, ← K.mul_assoc,
        K.mul_comm (K.inv P.mat.det) (K.neg P.mat.c), ← K.mul_assoc,
        vf_mul_neg, K.mul_comm P.mat.d P.mat.c, ← vf_right_distrib, K.add_neg, vf_zero_mul]
  · rw [K.mul_comm (K.inv P.mat.det) (K.neg P.mat.b), ← K.mul_assoc,
        K.mul_comm (K.inv P.mat.det) P.mat.a, ← K.mul_assoc,
        vf_mul_neg, K.mul_comm P.mat.c P.mat.b, K.mul_comm P.mat.d P.mat.a,
        K.add_comm, ← vf_right_distrib]
    exact K.mul_inv_cancel P.mat.det P.det_ne_zero

private theorem gl2_invMat_mul {K : ValuedField} (P : GL2 K) :
    Mat2.mul P.invMat P.mat = Mat2.id K := by
  dsimp only [Mat2.mul, GL2.invMat, Mat2.id]
  congr 1
  · rw [K.mul_assoc, K.mul_assoc, ← K.left_distrib, vf_neg_mul,
        K.mul_comm P.mat.d P.mat.a]
    exact vf_inv_mul_cancel K P.mat.det P.det_ne_zero
  · rw [K.mul_assoc, K.mul_assoc, ← K.left_distrib, vf_neg_mul,
        K.mul_comm P.mat.d P.mat.b, K.add_neg, vf_mul_zero]
  · rw [K.mul_assoc, K.mul_assoc, ← K.left_distrib, vf_neg_mul,
        K.mul_comm P.mat.c P.mat.a, vf_neg_add, vf_mul_zero]
  · rw [K.mul_assoc, K.mul_assoc, ← K.left_distrib, vf_neg_mul,
        K.mul_comm P.mat.c P.mat.b, K.add_comm]
    exact vf_inv_mul_cancel K P.mat.det P.det_ne_zero

private theorem gl2_conj_comp {K : ValuedField} (A B : GL2 K) (M : Mat2 K) :
    A.conj (B.conj M) =
      (⟨Mat2.mul A.mat B.mat, by
        rw [mat2_det_mul]
        exact vf_mul_ne_zero K A.mat.det B.mat.det A.det_ne_zero B.det_ne_zero⟩ : GL2 K).conj M := by
  let AB : GL2 K :=
    ⟨Mat2.mul A.mat B.mat, by
      rw [mat2_det_mul]
      exact vf_mul_ne_zero K A.mat.det B.mat.det A.det_ne_zero B.det_ne_zero⟩
  have hinv : AB.invMat = Mat2.mul B.invMat A.invMat := by
    have h1 := congrArg (fun X => Mat2.mul X AB.invMat) (show Mat2.mul (Mat2.mul B.invMat A.invMat) AB.mat = Mat2.id K by
      dsimp only [AB]
      rw [mat2_mul_assoc, ← mat2_mul_assoc A.invMat, gl2_invMat_mul, mat2_id_mul, gl2_invMat_mul])
    rw [mat2_mul_assoc, gl2_mul_invMat, mat2_mul_id, mat2_id_mul] at h1
    exact h1.symm
  show Mat2.mul (Mat2.mul A.mat (Mat2.mul (Mat2.mul B.mat M) B.invMat)) A.invMat =
       Mat2.mul (Mat2.mul AB.mat M) AB.invMat
  rw [hinv]
  dsimp only [AB]
  rw [mat2_mul_assoc, mat2_mul_assoc, mat2_mul_assoc, mat2_mul_assoc, mat2_mul_assoc]

/-- Key Bruhat-Tits valuation-parity lemma: any `Q in GL_2(K)` normalizing `SL_2(O_K)` has even
`val(det Q)`. -/
private theorem normalizer_det_val_even (K : ValuedField) (Q : GL2 K)
    (hnorm : ∀ M : Mat2 K, isStdHyperspecial K M → isStdHyperspecial K (Q.conj M)) :
    ∃ k : Int, K.val Q.mat.det = 2 * k := by
  let p := Q.mat.a
  let q := Q.mat.b
  let r := Q.mat.c
  let s := Q.mat.d
  let δ := Q.mat.det
  have hδ : δ ≠ K.zero := Q.det_ne_zero
  -- Apply normalization to E12 = [[1,1],[0,1]] and E21 = [[1,0],[1,1]]
  let E12 : Mat2 K := ⟨K.one, K.one, K.zero, K.one⟩
  let E21 : Mat2 K := ⟨K.one, K.zero, K.one, K.one⟩
  have hE12 : isStdHyperspecial K E12 := by
    refine ⟨?_, vf_inO_one K, vf_inO_one K, vf_inO_zero K, vf_inO_one K⟩
    dsimp only [E12, Mat2.det]
    rw [K.one_mul, vf_mul_zero, vf_neg_zero, vf_add_zero]
  have hE21 : isStdHyperspecial K E21 := by
    refine ⟨?_, vf_inO_one K, vf_inO_zero K, vf_inO_one K, vf_inO_one K⟩
    dsimp only [E21, Mat2.det]
    rw [K.one_mul, vf_zero_mul, vf_neg_zero, vf_add_zero]
  have h12 := hnorm E12 hE12
  have h21 := hnorm E21 hE21
  -- Extract the off-diagonal entries of Q * E12 * Q^-1 and Q * E21 * Q^-1
  have hp2 : K.inO (K.mul (K.inv δ) (K.mul p p)) := by
    have hb := h12.2.2.1
    have heq : (Q.conj E12).b = K.mul (K.inv δ) (K.mul p p) := by
      dsimp only [GL2.conj, Mat2.mul, GL2.invMat, E12, p, δ]
      rw [vf_mul_one, vf_mul_zero, vf_add_zero, vf_mul_one,
          vf_right_distrib, K.mul_comm (K.inv Q.mat.det) (K.neg Q.mat.b), ← K.mul_assoc,
          K.mul_comm (K.inv Q.mat.det) Q.mat.a, ← K.mul_assoc, ← K.mul_assoc,
          vf_mul_neg, K.mul_comm Q.mat.b Q.mat.a,
          K.add_comm (K.mul (K.mul Q.mat.a Q.mat.a) (K.inv Q.mat.det)),
          ← K.add_assoc, ← vf_right_distrib, vf_neg_add, vf_zero_mul, K.zero_add, K.mul_comm]
    rw [heq] at hb; exact hb
  have hr2 : K.inO (K.mul (K.inv δ) (K.mul r r)) := by
    have hc := h12.2.2.2.1
    have heq : (Q.conj E12).c = K.neg (K.mul (K.inv δ) (K.mul r r)) := by
      dsimp only [GL2.conj, Mat2.mul, GL2.invMat, E12, r, δ]
      rw [vf_mul_one, vf_mul_zero, vf_add_zero, vf_mul_one,
          vf_right_distrib, K.mul_comm (K.inv Q.mat.det) Q.mat.d, ← K.mul_assoc,
          K.mul_comm (K.inv Q.mat.det) (K.neg Q.mat.c), ← K.mul_assoc, ← K.mul_assoc,
          vf_mul_neg, vf_mul_neg, vf_neg_mul, K.mul_comm Q.mat.d Q.mat.c,
          K.add_comm (K.neg (K.mul (K.mul Q.mat.c Q.mat.c) (K.inv Q.mat.det))),
          ← K.add_assoc, ← vf_right_distrib, K.add_neg, vf_zero_mul, K.zero_add,
          K.mul_comm (K.mul Q.mat.c Q.mat.c)]
    rw [heq] at hc
    have hneg := vf_inO_neg K _ hc
    rw [vf_neg_neg] at hneg
    exact hneg
  have hq2 : K.inO (K.mul (K.inv δ) (K.mul q q)) := by
    have hb := h21.2.2.1
    have heq : (Q.conj E21).b = K.neg (K.mul (K.inv δ) (K.mul q q)) := by
      dsimp only [GL2.conj, Mat2.mul, GL2.invMat, E21, q, δ]
      rw [vf_mul_one, vf_mul_one, vf_mul_zero, K.zero_add,
          vf_right_distrib, K.mul_comm (K.inv Q.mat.det) (K.neg Q.mat.b), ← K.mul_assoc,
          ← K.mul_assoc, K.mul_comm (K.inv Q.mat.det) Q.mat.a, ← K.mul_assoc,
          vf_mul_neg, vf_mul_neg, vf_neg_mul, vf_neg_mul, K.mul_comm Q.mat.b Q.mat.a,
          K.add_assoc, K.add_comm (K.neg (K.mul (K.mul Q.mat.b Q.mat.b) (K.inv Q.mat.det))),
          ← K.add_assoc, vf_neg_add, K.zero_add,
          K.mul_comm (K.mul Q.mat.b Q.mat.b)]
    rw [heq] at hb
    have hneg := vf_inO_neg K _ hb
    rw [vf_neg_neg] at hneg
    exact hneg
  have hs2 : K.inO (K.mul (K.inv δ) (K.mul s s)) := by
    have hc := h21.2.2.2.1
    have heq : (Q.conj E21).c = K.mul (K.inv δ) (K.mul s s) := by
      dsimp only [GL2.conj, Mat2.mul, GL2.invMat, E21, s, δ]
      rw [vf_mul_one, vf_mul_one, vf_mul_zero, K.zero_add,
          vf_right_distrib, K.mul_comm (K.inv Q.mat.det) Q.mat.d, ← K.mul_assoc,
          ← K.mul_assoc, K.mul_comm (K.inv Q.mat.det) (K.neg Q.mat.c), ← K.mul_assoc,
          vf_mul_neg, K.mul_comm Q.mat.c Q.mat.d,
          K.add_assoc, K.add_comm (K.mul (K.mul Q.mat.d Q.mat.d) (K.inv Q.mat.det)),
          ← K.add_assoc, ← vf_right_distrib, K.add_neg, vf_zero_mul, K.zero_add,
          K.mul_comm (K.mul Q.mat.d Q.mat.d)]
    rw [heq] at hc; exact hc
  -- Helper: if x != 0 and δ^-1 * x^2 in O, then val(δ) <= 2 * val(x)
  have hval_sq : ∀ x : K.Carrier, x ≠ K.zero → K.inO (K.mul (K.inv δ) (K.mul x x)) →
      K.val δ ≤ 2 * K.val x := fun x hx hin => by
    have hx2 : K.mul x x ≠ K.zero := vf_mul_ne_zero K x x hx hx
    have hprod : K.mul (K.inv δ) (K.mul x x) ≠ K.zero :=
      vf_mul_ne_zero K (K.inv δ) (K.mul x x) (vf_inv_ne_zero K δ hδ) hx2
    rcases hin with h0 | hge
    · exact absurd h0 hprod
    · rw [K.val_mul (K.inv δ) (K.mul x x) (vf_inv_ne_zero K δ hδ) hx2,
          vf_val_inv K δ hδ, K.val_mul x x hx hx] at hge
      omega
  -- Now δ = p*s + -(q*r) != 0; extract parity from the dominant term
  have hdom : (p ≠ K.zero ∧ s ≠ K.zero ∧ K.val (K.mul p s) ≤ K.val δ) ∨
              (q ≠ K.zero ∧ r ≠ K.zero ∧ K.val (K.mul q r) ≤ K.val δ) := by
    by_cases hps : K.mul p s = K.zero
    · by_cases hqr : K.mul q r = K.zero
      · exfalso
        have h0 : δ = K.zero := by
          dsimp only [δ, Mat2.det, p, q, r, s]
          rw [hps, hqr, vf_neg_zero, K.zero_add]
        exact hδ h0
      · right
        have hq0 : q ≠ K.zero := fun h => hqr (by rw [h, vf_zero_mul])
        have hr0 : r ≠ K.zero := fun h => hqr (by rw [h, vf_mul_zero])
        refine ⟨hq0, hr0, ?_⟩
        have hdeq : δ = K.neg (K.mul q r) := by
          dsimp only [δ, Mat2.det, p, q, r, s]; rw [hps, K.zero_add]
        rw [hdeq, K.val_neg _ hqr]; omega
    · by_cases hqr : K.mul q r = K.zero
      · left
        have hp0 : p ≠ K.zero := fun h => hps (by rw [h, vf_zero_mul])
        have hs0 : s ≠ K.zero := fun h => hps (by rw [h, vf_mul_zero])
        refine ⟨hp0, hs0, ?_⟩
        have hdeq : δ = K.mul p s := by
          dsimp only [δ, Mat2.det, p, q, r, s]; rw [hqr, vf_neg_zero, vf_add_zero]
        rw [hdeq]; omega
      · have hmin := K.val_add_ge (K.mul p s) (K.neg (K.mul q r)) hps (vf_neg_ne_zero K _ hqr) hδ
        rw [K.val_neg _ hqr] at hmin
        change min (K.val (K.mul p s)) (K.val (K.mul q r)) ≤ K.val δ at hmin
        by_cases hcmp : K.val (K.mul p s) ≤ K.val (K.mul q r)
        · left
          have hp0 : p ≠ K.zero := fun h => hps (by rw [h, vf_zero_mul])
          have hs0 : s ≠ K.zero := fun h => hps (by rw [h, vf_mul_zero])
          exact ⟨hp0, hs0, by omega⟩
        · right
          have hq0 : q ≠ K.zero := fun h => hqr (by rw [h, vf_zero_mul])
          have hr0 : r ≠ K.zero := fun h => hqr (by rw [h, vf_mul_zero])
          exact ⟨hq0, hr0, by omega⟩
  rcases hdom with ⟨hp0, hs0, hle⟩ | ⟨hq0, hr0, hle⟩
  · have h1 := hval_sq p hp0 hp2
    have h2 := hval_sq s hs0 hs2
    rw [K.val_mul p s hp0 hs0] at hle
    exact ⟨K.val p, by show K.val δ = 2 * K.val p; omega⟩
  · have h1 := hval_sq q hq0 hq2
    have h2 := hval_sq r hr0 hr2
    rw [K.val_mul q r hq0 hr0] at hle
    exact ⟨K.val q, by show K.val δ = 2 * K.val q; omega⟩

private theorem part4_bruhat_tits_sl2 (K : ValuedField) :
    isStdHyperspecial K (Mat2.id K) ∧
    (∀ M N : Mat2 K, isStdHyperspecial K M → isStdHyperspecial K N →
      isStdHyperspecial K (Mat2.mul M N)) ∧
    isTwistedHyperspecial K (Mat2.id K) ∧
    (∀ M N : Mat2 K, isTwistedHyperspecial K M → isTwistedHyperspecial K N →
      isTwistedHyperspecial K (Mat2.mul M N)) ∧
    (∃ M : Mat2 K, isTwistedHyperspecial K M ∧ ¬ isStdHyperspecial K M) ∧
    (∃ P : GL2 K, ∀ M : Mat2 K, isStdHyperspecial K M ↔ isTwistedHyperspecial K (P.conj M)) ∧
    (∀ P : GL2 K, P.mat.det = K.one →
      ¬ (∀ M : Mat2 K, isStdHyperspecial K M ↔ isTwistedHyperspecial K (P.conj M))) := by
  have hϖ := K.varpi_ne_zero
  have hϖi := vf_inv_ne_zero K K.varpi hϖ
  -- Define diag(varpi, 1) and diag(varpi^-1, 1) in GL2 K
  let D : GL2 K :=
    ⟨⟨K.varpi, K.zero, K.zero, K.one⟩, by
      dsimp only [Mat2.det]; rw [vf_mul_one, vf_mul_zero, vf_neg_zero, vf_add_zero]; exact hϖ⟩
  let Dinv : GL2 K :=
    ⟨⟨K.inv K.varpi, K.zero, K.zero, K.one⟩, by
      dsimp only [Mat2.det]; rw [vf_mul_one, vf_mul_zero, vf_neg_zero, vf_add_zero]; exact hϖi⟩
  have hDdet : D.mat.det = K.varpi := by
    dsimp only [D, Mat2.det]; rw [vf_mul_one, vf_mul_zero, vf_neg_zero, vf_add_zero]
  have hDinvdet : Dinv.mat.det = K.inv K.varpi := by
    dsimp only [Dinv, Mat2.det]; rw [vf_mul_one, vf_mul_zero, vf_neg_zero, vf_add_zero]
  have hD_conj : ∀ M : Mat2 K,
      D.conj M = ⟨M.a, K.mul K.varpi M.b, K.mul (K.inv K.varpi) M.c, M.d⟩ := fun M => by
    dsimp only [GL2.conj, Mat2.mul, GL2.invMat]
    rw [hDdet]
    dsimp only [D]
    congr 1
    · simp only [vf_zero_mul, vf_mul_zero, vf_neg_zero, vf_add_zero, vf_mul_one]
      rw [K.mul_comm K.varpi M.a, K.mul_assoc, K.mul_inv_cancel K.varpi hϖ, vf_mul_one]
    · simp only [vf_zero_mul, vf_mul_zero, vf_neg_zero, vf_add_zero, K.zero_add]
      rw [K.mul_comm (K.inv K.varpi) K.varpi, K.mul_inv_cancel K.varpi hϖ, vf_mul_one]
    · simp only [vf_zero_mul, vf_mul_zero, vf_neg_zero, vf_add_zero, K.zero_add, vf_mul_one, K.one_mul]
      rw [K.mul_comm]
    · simp only [vf_zero_mul, vf_mul_zero, vf_neg_zero, K.zero_add, K.one_mul]
      rw [K.mul_comm (K.inv K.varpi) K.varpi, K.mul_inv_cancel K.varpi hϖ, vf_mul_one]
  have hDinv_conj : ∀ M : Mat2 K,
      Dinv.conj M = ⟨M.a, K.mul (K.inv K.varpi) M.b, K.mul K.varpi M.c, M.d⟩ := fun M => by
    have hinv_inv : K.inv (K.inv K.varpi) = K.varpi := by
      have h1 := K.mul_inv_cancel (K.inv K.varpi) hϖi
      have h2 := congrArg (fun t => K.mul K.varpi t) h1
      rw [← K.mul_assoc, K.mul_inv_cancel K.varpi hϖ, K.one_mul, vf_mul_one] at h2
      exact h2
    dsimp only [GL2.conj, Mat2.mul, GL2.invMat]
    rw [hDinvdet, hinv_inv]
    dsimp only [Dinv]
    congr 1
    · simp only [vf_zero_mul, vf_mul_zero, vf_neg_zero, vf_add_zero, vf_mul_one]
      rw [K.mul_comm (K.inv K.varpi) M.a, K.mul_assoc, vf_inv_mul_cancel K K.varpi hϖ, vf_mul_one]
    · simp only [vf_zero_mul, vf_mul_zero, vf_neg_zero, vf_add_zero, K.zero_add]
      rw [K.mul_inv_cancel K.varpi hϖ, vf_mul_one]
    · simp only [vf_zero_mul, vf_mul_zero, vf_neg_zero, vf_add_zero, K.zero_add, vf_mul_one, K.one_mul]
      rw [K.mul_comm]
    · simp only [vf_zero_mul, vf_mul_zero, vf_neg_zero, K.zero_add, K.one_mul]
      rw [K.mul_inv_cancel K.varpi hϖ, vf_mul_one]
  have hD_equiv : ∀ M : Mat2 K, isStdHyperspecial K M ↔ isTwistedHyperspecial K (D.conj M) := fun M => by
    rw [hD_conj M]
    dsimp only [isStdHyperspecial, isTwistedHyperspecial]
    have hdet : (⟨M.a, K.mul K.varpi M.b, K.mul (K.inv K.varpi) M.c, M.d⟩ : Mat2 K).det = M.det := by
      dsimp only [Mat2.det]
      have hbc : K.mul (K.mul K.varpi M.b) (K.mul (K.inv K.varpi) M.c) = K.mul M.b M.c := by
        rw [K.mul_assoc, ← K.mul_assoc M.b, K.mul_comm M.b (K.inv K.varpi),
            ← K.mul_assoc K.varpi, ← K.mul_assoc K.varpi, K.mul_inv_cancel K.varpi hϖ, K.one_mul]
      rw [hbc]
    have hb : K.mul (K.inv K.varpi) (K.mul K.varpi M.b) = M.b := by
      rw [← K.mul_assoc, vf_inv_mul_cancel K K.varpi hϖ, K.one_mul]
    have hc : K.mul K.varpi (K.mul (K.inv K.varpi) M.c) = M.c := by
      rw [← K.mul_assoc, K.mul_inv_cancel K.varpi hϖ, K.one_mul]
    rw [hdet, hb, hc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨D, hD_equiv⟩, ?_⟩
  · -- id in K_0
    exact ⟨mat2_det_id K, vf_inO_one K, vf_inO_zero K, vf_inO_zero K, vf_inO_one K⟩
  · -- K_0 closed under mul
    rintro M N ⟨hMd, hMa, hMb, hMc, hMd'⟩ ⟨hNd, hNa, hNb, hNc, hNd'⟩
    refine ⟨by rw [mat2_det_mul, hMd, hNd, K.one_mul],
      vf_inO_add K _ _ (vf_inO_mul K _ _ hMa hNa) (vf_inO_mul K _ _ hMb hNc),
      vf_inO_add K _ _ (vf_inO_mul K _ _ hMa hNb) (vf_inO_mul K _ _ hMb hNd'),
      vf_inO_add K _ _ (vf_inO_mul K _ _ hMc hNa) (vf_inO_mul K _ _ hMd' hNc),
      vf_inO_add K _ _ (vf_inO_mul K _ _ hMc hNb) (vf_inO_mul K _ _ hMd' hNd')⟩
  · -- id in K_1
    refine ⟨mat2_det_id K, vf_inO_one K, ?_, ?_, vf_inO_one K⟩
    · dsimp only [Mat2.id]; rw [vf_mul_zero]; exact vf_inO_zero K
    · dsimp only [Mat2.id]; rw [vf_mul_zero]; exact vf_inO_zero K
  · -- K_1 closed under mul
    rintro M N ⟨hMd, hMa, hMb, hMc, hMd'⟩ ⟨hNd, hNa, hNb, hNc, hNd'⟩
    refine ⟨by rw [mat2_det_mul, hMd, hNd, K.one_mul], ?_, ?_, ?_, ?_⟩
    · dsimp only [Mat2.mul]
      have hbc : K.mul M.b N.c = K.mul (K.mul (K.inv K.varpi) M.b) (K.mul K.varpi N.c) := by
        symm
        rw [K.mul_assoc, ← K.mul_assoc M.b, K.mul_comm M.b K.varpi,
            ← K.mul_assoc (K.inv K.varpi), ← K.mul_assoc (K.inv K.varpi),
            vf_inv_mul_cancel K K.varpi hϖ, K.one_mul]
      rw [hbc]
      exact vf_inO_add K _ _ (vf_inO_mul K _ _ hMa hNa) (vf_inO_mul K _ _ hMb hNc)
    · dsimp only [Mat2.mul]
      have h1 : K.mul (K.inv K.varpi) (K.mul M.a N.b) = K.mul M.a (K.mul (K.inv K.varpi) N.b) := by
        rw [← K.mul_assoc, K.mul_comm (K.inv K.varpi) M.a, K.mul_assoc]
      have h2 : K.mul (K.inv K.varpi) (K.mul M.b N.d) = K.mul (K.mul (K.inv K.varpi) M.b) N.d := by
        rw [← K.mul_assoc]
      rw [K.left_distrib, h1, h2]
      exact vf_inO_add K _ _ (vf_inO_mul K _ _ hMa hNb) (vf_inO_mul K _ _ hMb hNd')
    · dsimp only [Mat2.mul]
      have h1 : K.mul K.varpi (K.mul M.c N.a) = K.mul (K.mul K.varpi M.c) N.a := by
        rw [← K.mul_assoc]
      have h2 : K.mul K.varpi (K.mul M.d N.c) = K.mul M.d (K.mul K.varpi N.c) := by
        rw [← K.mul_assoc, K.mul_comm K.varpi M.d, K.mul_assoc]
      rw [K.left_distrib, h1, h2]
      exact vf_inO_add K _ _ (vf_inO_mul K _ _ hMc hNa) (vf_inO_mul K _ _ hMd' hNc)
    · dsimp only [Mat2.mul]
      have hcb : K.mul M.c N.b = K.mul (K.mul K.varpi M.c) (K.mul (K.inv K.varpi) N.b) := by
        symm
        rw [K.mul_assoc, ← K.mul_assoc M.c, K.mul_comm M.c (K.inv K.varpi),
            ← K.mul_assoc K.varpi, ← K.mul_assoc K.varpi, K.mul_inv_cancel K.varpi hϖ, K.one_mul]
      rw [hcb]
      exact vf_inO_add K _ _ (vf_inO_mul K _ _ hMc hNb) (vf_inO_mul K _ _ hMd' hNd')
  · -- K_1 != K_0 witnessed by [[1, 0], [varpi^-1, 1]]
    let M : Mat2 K := ⟨K.one, K.zero, K.inv K.varpi, K.one⟩
    refine ⟨M, ?_, ?_⟩
    · refine ⟨?_, vf_inO_one K, ?_, ?_, vf_inO_one K⟩
      · dsimp only [M, Mat2.det]; rw [K.one_mul, vf_zero_mul, vf_neg_zero, vf_add_zero]
      · dsimp only [M]; rw [vf_mul_zero]; exact vf_inO_zero K
      · dsimp only [M]; rw [K.mul_inv_cancel K.varpi hϖ]; exact vf_inO_one K
    · intro hstd
      rcases hstd.2.2.2.1 with h0 | hge
      · exact hϖi h0
      · rw [vf_val_inv K K.varpi hϖ, K.val_varpi] at hge
        omega
  · -- Not conjugate in SL_2(K)
    intro P hPdet hconj
    let Q : GL2 K :=
      ⟨Mat2.mul Dinv.mat P.mat, by
        rw [mat2_det_mul]
        exact vf_mul_ne_zero K Dinv.mat.det P.mat.det Dinv.det_ne_zero P.det_ne_zero⟩
    have hQnorm : ∀ M : Mat2 K, isStdHyperspecial K M → isStdHyperspecial K (Q.conj M) := by
      intro M hM
      have h1 : isTwistedHyperspecial K (P.conj M) := (hconj M).mp hM
      have h2 : Dinv.conj (P.conj M) = Q.conj M := gl2_conj_comp Dinv P M
      rw [← h2, hDinv_conj (P.conj M)]
      rcases h1 with ⟨hd, ha, hb, hc, hd'⟩
      refine ⟨?_, ha, hb, hc, hd'⟩
      dsimp only [Mat2.det] at hd ⊢
      have hbc : K.mul (K.mul (K.inv K.varpi) (P.conj M).b) (K.mul K.varpi (P.conj M).c) =
          K.mul (P.conj M).b (P.conj M).c := by
        rw [K.mul_assoc, ← K.mul_assoc (P.conj M).b, K.mul_comm (P.conj M).b K.varpi,
            ← K.mul_assoc (K.inv K.varpi), ← K.mul_assoc (K.inv K.varpi),
            vf_inv_mul_cancel K K.varpi hϖ, K.one_mul]
      rw [hbc]; exact hd
    rcases normalizer_det_val_even K Q hQnorm with ⟨k, hk⟩
    have hQdet : Q.mat.det = K.inv K.varpi := by
      dsimp only [Q]
      rw [mat2_det_mul, hPdet, vf_mul_one]
      dsimp only [Dinv, Mat2.det]
      rw [vf_mul_one, vf_mul_zero, vf_neg_zero, vf_add_zero]
    rw [hQdet, vf_val_inv K K.varpi hϖ, K.val_varpi] at hk
    omega

-- ============================================================
-- Section 5: Concrete ValuedField Witness (Q with 2-adic valuation)
-- ============================================================

private def v2Nat : Nat → Nat
  | 0 => 0
  | n + 1 =>
    if (n + 1) % 2 = 0 then
      1 + v2Nat ((n + 1) / 2)
    else 0

private theorem two_pow_dvd_iff_le_v2Nat : ∀ (n k : Nat), n ≠ 0 → (2 ^ k ∣ n ↔ k ≤ v2Nat n) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro k hn
    cases n with
    | zero => exact absurd rfl hn
    | succ m =>
      unfold v2Nat
      by_cases heven : (m + 1) % 2 = 0
      · simp only [heven, ↓reduceIte]
        have hhalf_lt : (m + 1) / 2 < m + 1 := by omega
        have hhalf_ne : (m + 1) / 2 ≠ 0 := by omega
        have hmul2 : 2 * ((m + 1) / 2) = m + 1 := by omega
        cases k with
        | zero =>
          simp only [Nat.pow_zero, Nat.one_dvd, Nat.zero_le]
        | succ k' =>
          have hpow : 2 ^ (k' + 1) = 2 * 2 ^ k' := by rw [Nat.pow_succ, Nat.mul_comm]
          have hdvd : (2 ^ (k' + 1) ∣ m + 1) ↔ (2 ^ k' ∣ (m + 1) / 2) := by
            have h := Nat.mul_dvd_mul_iff_left (a := 2) (b := 2 ^ k') (c := (m + 1) / 2) (by decide)
            rwa [← hpow, hmul2] at h
          rw [hdvd, ih ((m + 1) / 2) hhalf_lt k' hhalf_ne]
          constructor <;> intro hle <;> omega
      · simp only [heven, ↓reduceIte]
        cases k with
        | zero => simp only [Nat.pow_zero, Nat.one_dvd, Nat.le_refl]
        | succ k' =>
          constructor
          · intro ⟨t, ht⟩
            have hpow : 2 ^ (k' + 1) = 2 * 2 ^ k' := by rw [Nat.pow_succ, Nat.mul_comm]
            rw [hpow, Nat.mul_assoc] at ht
            omega
          · intro hle; omega

private theorem v2Nat_mul (a b : Nat) (ha : a ≠ 0) (hb : b ≠ 0) :
    v2Nat (a * b) = v2Nat a + v2Nat b := by
  have hab : a * b ≠ 0 := Nat.mul_ne_zero ha hb
  have h1 : 2 ^ (v2Nat a + v2Nat b) ∣ a * b := by
    rw [Nat.pow_add]
    exact Nat.mul_dvd_mul ((two_pow_dvd_iff_le_v2Nat a _ ha).mpr (Nat.le_refl _))
                          ((two_pow_dvd_iff_le_v2Nat b _ hb).mpr (Nat.le_refl _))
  have hle : v2Nat a + v2Nat b ≤ v2Nat (a * b) := (two_pow_dvd_iff_le_v2Nat _ _ hab).mp h1
  have hge : v2Nat (a * b) ≤ v2Nat a + v2Nat b := by
    by_cases hgt : v2Nat a + v2Nat b < v2Nat (a * b)
    · exfalso
      have hdvd : 2 ^ (v2Nat a + v2Nat b + 1) ∣ a * b :=
        (two_pow_dvd_iff_le_v2Nat _ _ hab).mpr (by omega)
      rcases (two_pow_dvd_iff_le_v2Nat a (v2Nat a) ha).mpr (Nat.le_refl _) with ⟨qa, hqa⟩
      rcases (two_pow_dvd_iff_le_v2Nat b (v2Nat b) hb).mpr (Nat.le_refl _) with ⟨qb, hqb⟩
      have hqa_odd : qa % 2 = 1 := by
        by_cases he : qa % 2 = 0
        · exfalso
          have h2a : 2 ^ (v2Nat a + 1) ∣ a := ⟨qa / 2, by
            have hq2 : 2 * (qa / 2) = qa := by omega
            rw [Nat.pow_succ, Nat.mul_assoc, hq2, ← hqa]⟩
          have := (two_pow_dvd_iff_le_v2Nat a (v2Nat a + 1) ha).mp h2a
          omega
        · omega
      have hqb_odd : qb % 2 = 1 := by
        by_cases he : qb % 2 = 0
        · exfalso
          have h2b : 2 ^ (v2Nat b + 1) ∣ b := ⟨qb / 2, by
            have hq2 : 2 * (qb / 2) = qb := by omega
            rw [Nat.pow_succ, Nat.mul_assoc, hq2, ← hqb]⟩
          have := (two_pow_dvd_iff_le_v2Nat b (v2Nat b + 1) hb).mp h2b
          omega
        · omega
      rcases hdvd with ⟨t, ht⟩
      have hmul : a * b = 2 ^ (v2Nat a + v2Nat b) * (qa * qb) := by
        have hstep : (2 ^ v2Nat a * qa) * (2 ^ v2Nat b * qb) =
            2 ^ (v2Nat a + v2Nat b) * (qa * qb) := by
          rw [Nat.pow_add, Nat.mul_assoc (2 ^ v2Nat a) qa,
              ← Nat.mul_assoc qa (2 ^ v2Nat b) qb, Nat.mul_comm qa (2 ^ v2Nat b),
              Nat.mul_assoc (2 ^ v2Nat b) qa qb, ← Nat.mul_assoc]
        rwa [← hqa, ← hqb] at hstep
      rw [hmul, Nat.pow_succ, Nat.mul_assoc] at ht
      have hcancel := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) ht
      have hodd : (qa * qb) % 2 = 1 := by
        rw [Nat.mul_mod, hqa_odd, hqb_odd]
      omega
    · omega
  omega

private theorem v2Nat_add_int (x y : Int) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    min (v2Nat x.natAbs) (v2Nat y.natAbs) ≤ v2Nat (x + y).natAbs := by
  let k := min (v2Nat x.natAbs) (v2Nat y.natAbs)
  have hx0 : x.natAbs ≠ 0 := fun h => hx (Int.natAbs_eq_zero.mp h)
  have hy0 : y.natAbs ≠ 0 := fun h => hy (Int.natAbs_eq_zero.mp h)
  have hxy0 : (x + y).natAbs ≠ 0 := fun h => hxy (Int.natAbs_eq_zero.mp h)
  have hdx : 2 ^ k ∣ x.natAbs := (two_pow_dvd_iff_le_v2Nat _ k hx0).mpr (by omega)
  have hdy : 2 ^ k ∣ y.natAbs := (two_pow_dvd_iff_le_v2Nat _ k hy0).mpr (by omega)
  have nat_to_int_dvd : ∀ (z : Int), 2 ^ k ∣ z.natAbs → ((2 ^ k : Nat) : Int) ∣ z := by
    intro z ⟨q, hq⟩
    by_cases hz : z ≥ 0
    · refine ⟨(q : Int), ?_⟩
      have hzeq : z = (z.natAbs : Int) := by omega
      rw [hzeq, hq, Int.natCast_mul]
    · refine ⟨-(q : Int), ?_⟩
      have hzeq : z = -(z.natAbs : Int) := by omega
      rw [hzeq, hq, Int.natCast_mul, Int.mul_neg]
  have hdxI : ((2 ^ k : Nat) : Int) ∣ x := nat_to_int_dvd x hdx
  have hdyI : ((2 ^ k : Nat) : Int) ∣ y := nat_to_int_dvd y hdy
  have hdxyI : ((2 ^ k : Nat) : Int) ∣ x + y := Int.dvd_add hdxI hdyI
  have hdxy : 2 ^ k ∣ (x + y).natAbs := by
    rcases hdxyI with ⟨q, hq⟩
    refine ⟨q.natAbs, ?_⟩
    have h1 := congrArg Int.natAbs hq
    rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
    exact h1
  exact (two_pow_dvd_iff_le_v2Nat _ k hxy0).mp hdxy

private def ratRaw : Type := { p : Int × Nat // 0 < p.2 }

private def ratRel (x y : ratRaw) : Prop :=
  x.1.1 * (y.1.2 : Int) = y.1.1 * (x.1.2 : Int)

private def Rat2 : Type := Quot ratRel

private def rat2Zero : Rat2 := Quot.mk ratRel ⟨(0, 1), by decide⟩
private def rat2One : Rat2 := Quot.mk ratRel ⟨(1, 1), by decide⟩
private def rat2Two : Rat2 := Quot.mk ratRel ⟨(2, 1), by decide⟩

private def rat2Add : Rat2 → Rat2 → Rat2 :=
  Quot.lift
    (fun x => Quot.lift
      (fun y => Quot.mk ratRel ⟨(x.1.1 * (y.1.2 : Int) + y.1.1 * (x.1.2 : Int), x.1.2 * y.1.2),
        Nat.mul_pos x.2 y.2⟩)
      (fun y1 y2 hy => Quot.sound (by
        show (x.1.1 * (y1.1.2 : Int) + y1.1.1 * (x.1.2 : Int)) * ((x.1.2 * y2.1.2 : Nat) : Int) =
             (x.1.1 * (y2.1.2 : Int) + y2.1.1 * (x.1.2 : Int)) * ((x.1.2 * y1.1.2 : Nat) : Int)
        have hy' : y1.1.1 * (y2.1.2 : Int) = y2.1.1 * (y1.1.2 : Int) := hy
        rw [Int.natCast_mul, Int.natCast_mul, Int.add_mul, Int.add_mul]
        have h1 : x.1.1 * (y1.1.2 : Int) * ((x.1.2 : Int) * (y2.1.2 : Int)) =
                  x.1.1 * (y2.1.2 : Int) * ((x.1.2 : Int) * (y1.1.2 : Int)) := by
          rw [Int.mul_assoc, Int.mul_assoc, ← Int.mul_assoc (y1.1.2 : Int),
              Int.mul_comm (y1.1.2 : Int) (x.1.2 : Int), Int.mul_assoc (x.1.2 : Int),
              Int.mul_comm (y1.1.2 : Int) (y2.1.2 : Int), ← Int.mul_assoc (x.1.2 : Int),
              Int.mul_comm (x.1.2 : Int) (y2.1.2 : Int), Int.mul_assoc (y2.1.2 : Int)]
        have h2 : y1.1.1 * (x.1.2 : Int) * ((x.1.2 : Int) * (y2.1.2 : Int)) =
                  y2.1.1 * (x.1.2 : Int) * ((x.1.2 : Int) * (y1.1.2 : Int)) := by
          have ha : y1.1.1 * (x.1.2 : Int) * ((x.1.2 : Int) * (y2.1.2 : Int)) =
                    (y1.1.1 * (y2.1.2 : Int)) * ((x.1.2 : Int) * (x.1.2 : Int)) := by
            rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (x.1.2 : Int) (y2.1.2 : Int),
                ← Int.mul_assoc (x.1.2 : Int) (y2.1.2 : Int), Int.mul_comm (x.1.2 : Int) (y2.1.2 : Int),
                Int.mul_assoc (y2.1.2 : Int), ← Int.mul_assoc y1.1.1]
          have hb : y2.1.1 * (x.1.2 : Int) * ((x.1.2 : Int) * (y1.1.2 : Int)) =
                    (y2.1.1 * (y1.1.2 : Int)) * ((x.1.2 : Int) * (x.1.2 : Int)) := by
            rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (x.1.2 : Int) (y1.1.2 : Int),
                ← Int.mul_assoc (x.1.2 : Int) (y1.1.2 : Int), Int.mul_comm (x.1.2 : Int) (y1.1.2 : Int),
                Int.mul_assoc (y1.1.2 : Int), ← Int.mul_assoc y2.1.1]
          rw [ha, hb, hy']
        rw [h1, h2])))
    (fun x1 x2 hx => funext fun q => Quot.inductionOn q fun y => Quot.sound (by
      show (x1.1.1 * (y.1.2 : Int) + y.1.1 * (x1.1.2 : Int)) * ((x2.1.2 * y.1.2 : Nat) : Int) =
           (x2.1.1 * (y.1.2 : Int) + y.1.1 * (x2.1.2 : Int)) * ((x1.1.2 * y.1.2 : Nat) : Int)
      have hx' : x1.1.1 * (x2.1.2 : Int) = x2.1.1 * (x1.1.2 : Int) := hx
      rw [Int.natCast_mul, Int.natCast_mul, Int.add_mul, Int.add_mul]
      have h1 : x1.1.1 * (y.1.2 : Int) * ((x2.1.2 : Int) * (y.1.2 : Int)) =
                x2.1.1 * (y.1.2 : Int) * ((x1.1.2 : Int) * (y.1.2 : Int)) := by
        have ha : x1.1.1 * (y.1.2 : Int) * ((x2.1.2 : Int) * (y.1.2 : Int)) =
                  (x1.1.1 * (x2.1.2 : Int)) * ((y.1.2 : Int) * (y.1.2 : Int)) := by
          rw [Int.mul_assoc, ← Int.mul_assoc (y.1.2 : Int), Int.mul_comm (y.1.2 : Int) (x2.1.2 : Int),
              Int.mul_assoc (x2.1.2 : Int), ← Int.mul_assoc x1.1.1]
        have hb : x2.1.1 * (y.1.2 : Int) * ((x1.1.2 : Int) * (y.1.2 : Int)) =
                  (x2.1.1 * (x1.1.2 : Int)) * ((y.1.2 : Int) * (y.1.2 : Int)) := by
          rw [Int.mul_assoc, ← Int.mul_assoc (y.1.2 : Int), Int.mul_comm (y.1.2 : Int) (x1.1.2 : Int),
              Int.mul_assoc (x1.1.2 : Int), ← Int.mul_assoc x2.1.1]
        rw [ha, hb, hx']
      have h2 : y.1.1 * (x1.1.2 : Int) * ((x2.1.2 : Int) * (y.1.2 : Int)) =
                y.1.1 * (x2.1.2 : Int) * ((x1.1.2 : Int) * (y.1.2 : Int)) := by
        rw [Int.mul_assoc, Int.mul_assoc, ← Int.mul_assoc (x1.1.2 : Int),
            Int.mul_comm (x1.1.2 : Int) (x2.1.2 : Int), Int.mul_assoc (x2.1.2 : Int)]
      rw [h1, h2]))

private def rat2Neg : Rat2 → Rat2 :=
  Quot.lift (fun x => Quot.mk ratRel ⟨(-x.1.1, x.1.2), x.2⟩)
    (fun x1 x2 hx => Quot.sound (by
      show (-x1.1.1) * (x2.1.2 : Int) = (-x2.1.1) * (x1.1.2 : Int)
      rw [Int.neg_mul, Int.neg_mul]; exact congrArg Neg.neg hx))

private def rat2Mul : Rat2 → Rat2 → Rat2 :=
  Quot.lift
    (fun x => Quot.lift
      (fun y => Quot.mk ratRel ⟨(x.1.1 * y.1.1, x.1.2 * y.1.2), Nat.mul_pos x.2 y.2⟩)
      (fun y1 y2 hy => Quot.sound (by
        show x.1.1 * y1.1.1 * ((x.1.2 * y2.1.2 : Nat) : Int) =
             x.1.1 * y2.1.1 * ((x.1.2 * y1.1.2 : Nat) : Int)
        have hy' : y1.1.1 * (y2.1.2 : Int) = y2.1.1 * (y1.1.2 : Int) := hy
        rw [Int.natCast_mul, Int.natCast_mul, Int.mul_assoc, Int.mul_assoc,
            Int.mul_comm (x.1.2 : Int) (y2.1.2 : Int), ← Int.mul_assoc y1.1.1, hy',
            Int.mul_assoc y2.1.1, Int.mul_comm (y1.1.2 : Int) (x.1.2 : Int)])))
    (fun x1 x2 hx => funext fun q => Quot.inductionOn q fun y => Quot.sound (by
      show x1.1.1 * y.1.1 * ((x2.1.2 * y.1.2 : Nat) : Int) =
           x2.1.1 * y.1.1 * ((x1.1.2 * y.1.2 : Nat) : Int)
      have hx' : x1.1.1 * (x2.1.2 : Int) = x2.1.1 * (x1.1.2 : Int) := hx
      have ha : x1.1.1 * y.1.1 * ((x2.1.2 * y.1.2 : Nat) : Int) =
                (x1.1.1 * (x2.1.2 : Int)) * (y.1.1 * (y.1.2 : Int)) := by
        rw [Int.natCast_mul, Int.mul_assoc, ← Int.mul_assoc y.1.1, Int.mul_comm y.1.1 (x2.1.2 : Int),
            Int.mul_assoc (x2.1.2 : Int), ← Int.mul_assoc x1.1.1]
      have hb : x2.1.1 * y.1.1 * ((x1.1.2 * y.1.2 : Nat) : Int) =
                (x2.1.1 * (x1.1.2 : Int)) * (y.1.1 * (y.1.2 : Int)) := by
        rw [Int.natCast_mul, Int.mul_assoc, ← Int.mul_assoc y.1.1, Int.mul_comm y.1.1 (x1.1.2 : Int),
            Int.mul_assoc (x1.1.2 : Int), ← Int.mul_assoc x2.1.1]
      rw [ha, hb, hx']))

private def rat2Inv : Rat2 → Rat2 :=
  Quot.lift
    (fun x =>
      if h : x.1.1 = 0 then rat2Zero
      else if x.1.1 > 0 then Quot.mk ratRel ⟨((x.1.2 : Int), x.1.1.natAbs), by omega⟩
      else Quot.mk ratRel ⟨(-(x.1.2 : Int), x.1.1.natAbs), by omega⟩)
    (fun x1 x2 hx => by
      have hx' : x1.1.1 * (x2.1.2 : Int) = x2.1.1 * (x1.1.2 : Int) := hx
      have hd1 : (0 : Int) < (x1.1.2 : Int) := by have := x1.2; omega
      have hd2 : (0 : Int) < (x2.1.2 : Int) := by have := x2.2; omega
      by_cases h1 : x1.1.1 = 0
      · have h2 : x2.1.1 = 0 := by
          rw [h1, Int.zero_mul] at hx'
          rcases Int.mul_eq_zero.mp hx'.symm with h | h
          · exact h
          · omega
        simp only [h1, h2, ↓reduceDIte]
      · have h2 : x2.1.1 ≠ 0 := by
          intro hz; rw [hz, Int.zero_mul] at hx'
          rcases Int.mul_eq_zero.mp hx' with h | h
          · exact h1 h
          · omega
        simp only [h1, h2, ↓reduceDIte]
        by_cases hp1 : x1.1.1 > 0
        · have hp2 : x2.1.1 > 0 := by
            have hpos : x1.1.1 * (x2.1.2 : Int) > 0 := Int.mul_pos hp1 hd2
            rw [hx'] at hpos
            by_cases hle : x2.1.1 ≤ 0
            · have : x2.1.1 * (x1.1.2 : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hle (by omega)
              omega
            · omega
          simp only [hp1, hp2, ↓reduceIte]
          exact Quot.sound (by
            show (x1.1.2 : Int) * (x2.1.1.natAbs : Int) = (x2.1.2 : Int) * (x1.1.1.natAbs : Int)
            have ha1 : (x1.1.1.natAbs : Int) = x1.1.1 := by omega
            have ha2 : (x2.1.1.natAbs : Int) = x2.1.1 := by omega
            rw [ha1, ha2, Int.mul_comm (x1.1.2 : Int), Int.mul_comm (x2.1.2 : Int), hx'])
        · have hp2 : ¬(x2.1.1 > 0) := by
            intro hpos2
            have hpos : x2.1.1 * (x1.1.2 : Int) > 0 := Int.mul_pos hpos2 hd1
            rw [← hx'] at hpos
            have hle : x1.1.1 * (x2.1.2 : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
            omega
          simp only [hp1, hp2, ↓reduceIte]
          exact Quot.sound (by
            show (-(x1.1.2 : Int)) * (x2.1.1.natAbs : Int) = (-(x2.1.2 : Int)) * (x1.1.1.natAbs : Int)
            have ha1 : (x1.1.1.natAbs : Int) = -x1.1.1 := by omega
            have ha2 : (x2.1.1.natAbs : Int) = -x2.1.1 := by omega
            rw [ha1, ha2, Int.neg_mul, Int.mul_neg, Int.neg_neg,
                Int.neg_mul, Int.mul_neg, Int.neg_neg,
                Int.mul_comm (x1.1.2 : Int), Int.mul_comm (x2.1.2 : Int), hx'])
    )

private def rat2Val : Rat2 → Int :=
  Quot.lift
    (fun x => if x.1.1 = 0 then 0 else (v2Nat x.1.1.natAbs : Int) - (v2Nat x.1.2 : Int))
    (fun x1 x2 hx => by
      have hx' : x1.1.1 * (x2.1.2 : Int) = x2.1.1 * (x1.1.2 : Int) := hx
      have hd1 : x1.1.2 ≠ 0 := Nat.ne_of_gt x1.2
      have hd2 : x2.1.2 ≠ 0 := Nat.ne_of_gt x2.2
      by_cases h1 : x1.1.1 = 0
      · have h2 : x2.1.1 = 0 := by
          rw [h1, Int.zero_mul] at hx'
          rcases Int.mul_eq_zero.mp hx'.symm with h | h
          · exact h
          · omega
        simp only [h1, h2, ↓reduceIte]
      · have h2 : x2.1.1 ≠ 0 := by
          intro hz; rw [hz, Int.zero_mul] at hx'
          rcases Int.mul_eq_zero.mp hx' with h | h
          · exact h1 h
          · omega
        simp only [h1, h2, ↓reduceIte]
        have hn1 : x1.1.1.natAbs ≠ 0 := fun h => h1 (Int.natAbs_eq_zero.mp h)
        have hn2 : x2.1.1.natAbs ≠ 0 := fun h => h2 (Int.natAbs_eq_zero.mp h)
        have habs : x1.1.1.natAbs * x2.1.2 = x2.1.1.natAbs * x1.1.2 := by
          have h := congrArg Int.natAbs hx'
          rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h
          exact h
        have hv := congrArg v2Nat habs
        rw [v2Nat_mul _ _ hn1 hd2, v2Nat_mul _ _ hn2 hd1] at hv
        omega)

private theorem rat2_eq_zero_iff_num (x : ratRaw) :
    Quot.mk ratRel x = rat2Zero ↔ x.1.1 = 0 := by
  constructor
  · intro h
    let isZ : Rat2 → Prop := Quot.lift (fun y => y.1.1 = 0) (fun a b hab => propext (by
      have ha : (0 : Int) < (a.1.2 : Int) := by have := a.2; omega
      have hb : (0 : Int) < (b.1.2 : Int) := by have := b.2; omega
      have hab' : a.1.1 * (b.1.2 : Int) = b.1.1 * (a.1.2 : Int) := hab
      constructor
      · intro h0; rw [h0, Int.zero_mul] at hab'
        rcases Int.mul_eq_zero.mp hab'.symm with h' | h' <;> omega
      · intro h0; rw [h0, Int.zero_mul] at hab'
        rcases Int.mul_eq_zero.mp hab' with h' | h' <;> omega))
    have h0 : isZ rat2Zero := rfl
    rw [← h] at h0
    exact h0
  · intro h0
    exact Quot.sound (by
      show x.1.1 * (1 : Int) = (0 : Int) * (x.1.2 : Int)
      rw [h0, Int.zero_mul, Int.zero_mul])

private def ratVal2 : ValuedField where
  Carrier := Rat2
  zero := rat2Zero
  one := rat2One
  add := rat2Add
  neg := rat2Neg
  mul := rat2Mul
  inv := rat2Inv
  zero_ne_one := fun h => by
    have h1 : (1 : Int) = 0 := (rat2_eq_zero_iff_num ⟨(1, 1), by decide⟩).mp h.symm
    omega
  add_assoc := fun a b c =>
    Quot.inductionOn a fun x => Quot.inductionOn b fun y => Quot.inductionOn c fun z =>
      Quot.sound (by
        show ((x.1.1 * (y.1.2 : Int) + y.1.1 * (x.1.2 : Int)) * (z.1.2 : Int) +
              z.1.1 * ((x.1.2 * y.1.2 : Nat) : Int)) * ((x.1.2 * (y.1.2 * z.1.2) : Nat) : Int) =
             (x.1.1 * ((y.1.2 * z.1.2 : Nat) : Int) +
              (y.1.1 * (z.1.2 : Int) + z.1.1 * (y.1.2 : Int)) * (x.1.2 : Int)) *
             (((x.1.2 * y.1.2) * z.1.2 : Nat) : Int)
        have hden : ((x.1.2 * (y.1.2 * z.1.2) : Nat) : Int) = (((x.1.2 * y.1.2) * z.1.2 : Nat) : Int) := by
          rw [Nat.mul_assoc]
        rw [hden]
        congr 1
        rw [Int.natCast_mul, Int.natCast_mul, Int.add_mul, Int.add_mul,
            Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc,
            Int.mul_comm (z.1.2 : Int) (x.1.2 : Int), ← Int.mul_assoc (y.1.1),
            Int.mul_assoc (y.1.1), Int.mul_comm (x.1.2 : Int) (z.1.2 : Int),
            Int.mul_comm (y.1.2 : Int) (x.1.2 : Int),
            Int.add_assoc])
  add_comm := fun a b =>
    Quot.inductionOn a fun x => Quot.inductionOn b fun y =>
      Quot.sound (by
        show (x.1.1 * (y.1.2 : Int) + y.1.1 * (x.1.2 : Int)) * ((y.1.2 * x.1.2 : Nat) : Int) =
             (y.1.1 * (x.1.2 : Int) + x.1.1 * (y.1.2 : Int)) * ((x.1.2 * y.1.2 : Nat) : Int)
        rw [Int.add_comm, Nat.mul_comm])
  zero_add := fun a =>
    Quot.inductionOn a fun x =>
      Quot.sound (by
        show ((0 : Int) * (x.1.2 : Int) + x.1.1 * (1 : Int)) * (x.1.2 : Int) =
             x.1.1 * ((1 * x.1.2 : Nat) : Int)
        rw [Int.zero_mul, Int.zero_add, Int.mul_one, Nat.one_mul])
  add_neg := fun a =>
    Quot.inductionOn a fun x =>
      Quot.sound (by
        show (x.1.1 * (x.1.2 : Int) + (-x.1.1) * (x.1.2 : Int)) * (1 : Int) =
             (0 : Int) * ((x.1.2 * x.1.2 : Nat) : Int)
        rw [Int.neg_mul, Int.add_right_neg, Int.zero_mul, Int.zero_mul])
  mul_assoc := fun a b c =>
    Quot.inductionOn a fun x => Quot.inductionOn b fun y => Quot.inductionOn c fun z =>
      Quot.sound (by
        show (x.1.1 * y.1.1) * z.1.1 * ((x.1.2 * (y.1.2 * z.1.2) : Nat) : Int) =
             x.1.1 * (y.1.1 * z.1.1) * (((x.1.2 * y.1.2) * z.1.2 : Nat) : Int)
        rw [Int.mul_assoc x.1.1 y.1.1 z.1.1, Nat.mul_assoc])
  mul_comm := fun a b =>
    Quot.inductionOn a fun x => Quot.inductionOn b fun y =>
      Quot.sound (by
        show x.1.1 * y.1.1 * ((y.1.2 * x.1.2 : Nat) : Int) =
             y.1.1 * x.1.1 * ((x.1.2 * y.1.2 : Nat) : Int)
        rw [Int.mul_comm x.1.1 y.1.1, Nat.mul_comm])
  one_mul := fun a =>
    Quot.inductionOn a fun x =>
      Quot.sound (by
        show (1 : Int) * x.1.1 * (x.1.2 : Int) = x.1.1 * ((1 * x.1.2 : Nat) : Int)
        rw [Int.one_mul, Nat.one_mul])
  left_distrib := fun a b c =>
    Quot.inductionOn a fun x => Quot.inductionOn b fun y => Quot.inductionOn c fun z =>
      Quot.sound (by
        show x.1.1 * (y.1.1 * (z.1.2 : Int) + z.1.1 * (y.1.2 : Int)) *
             (((x.1.2 * y.1.2) * (x.1.2 * z.1.2) : Nat) : Int) =
             ((x.1.1 * y.1.1) * ((x.1.2 * z.1.2 : Nat) : Int) +
              (x.1.1 * z.1.1) * ((x.1.2 * y.1.2 : Nat) : Int)) *
             ((x.1.2 * (y.1.2 * z.1.2) : Nat) : Int)
        rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul,
            Int.mul_add, Int.add_mul, Int.add_mul]
        have h1 : x.1.1 * (y.1.1 * (z.1.2 : Int)) *
                  (((x.1.2 : Int) * (y.1.2 : Int)) * ((x.1.2 : Int) * (z.1.2 : Int))) =
                  x.1.1 * y.1.1 * ((x.1.2 : Int) * (z.1.2 : Int)) *
                  ((x.1.2 : Int) * ((y.1.2 : Int) * (z.1.2 : Int))) := by
          rw [← Int.mul_assoc x.1.1 y.1.1 (z.1.2 : Int),
              Int.mul_assoc (x.1.1 * y.1.1), Int.mul_assoc (x.1.1 * y.1.1)]
          congr 1
          have hl : (z.1.2 : Int) * (((x.1.2 : Int) * (y.1.2 : Int)) * ((x.1.2 : Int) * (z.1.2 : Int))) =
                    ((x.1.2 : Int) * (x.1.2 : Int)) * ((y.1.2 : Int) * ((z.1.2 : Int) * (z.1.2 : Int))) := by
            rw [Int.mul_comm (z.1.2 : Int), Int.mul_assoc ((x.1.2 : Int) * (y.1.2 : Int)),
                Int.mul_assoc (x.1.2 : Int) (z.1.2 : Int),
                Int.mul_assoc (x.1.2 : Int) (y.1.2 : Int),
                Int.mul_comm (y.1.2 : Int) ((x.1.2 : Int) * ((z.1.2 : Int) * (z.1.2 : Int))),
                Int.mul_assoc (x.1.2 : Int) ((z.1.2 : Int) * (z.1.2 : Int)),
                Int.mul_comm ((z.1.2 : Int) * (z.1.2 : Int)) (y.1.2 : Int),
                ← Int.mul_assoc (x.1.2 : Int) (x.1.2 : Int)]
          have hr : (x.1.2 : Int) * (z.1.2 : Int) * ((x.1.2 : Int) * ((y.1.2 : Int) * (z.1.2 : Int))) =
                    ((x.1.2 : Int) * (x.1.2 : Int)) * ((y.1.2 : Int) * ((z.1.2 : Int) * (z.1.2 : Int))) := by
            rw [Int.mul_assoc (x.1.2 : Int) (z.1.2 : Int),
                Int.mul_comm (z.1.2 : Int) ((x.1.2 : Int) * ((y.1.2 : Int) * (z.1.2 : Int))),
                Int.mul_assoc (x.1.2 : Int) ((y.1.2 : Int) * (z.1.2 : Int)),
                Int.mul_assoc (y.1.2 : Int) (z.1.2 : Int),
                ← Int.mul_assoc (x.1.2 : Int) (x.1.2 : Int)]
          rw [hl, hr]
        have h2 : x.1.1 * (z.1.1 * (y.1.2 : Int)) *
                  (((x.1.2 : Int) * (y.1.2 : Int)) * ((x.1.2 : Int) * (z.1.2 : Int))) =
                  x.1.1 * z.1.1 * ((x.1.2 : Int) * (y.1.2 : Int)) *
                  ((x.1.2 : Int) * ((y.1.2 : Int) * (z.1.2 : Int))) := by
          rw [← Int.mul_assoc x.1.1 z.1.1 (y.1.2 : Int),
              Int.mul_assoc (x.1.1 * z.1.1), Int.mul_assoc (x.1.1 * z.1.1)]
          congr 1
          rw [Int.mul_comm (y.1.2 : Int) (((x.1.2 : Int) * (y.1.2 : Int)) * ((x.1.2 : Int) * (z.1.2 : Int))),
              Int.mul_assoc ((x.1.2 : Int) * (y.1.2 : Int)),
              Int.mul_assoc (x.1.2 : Int) (z.1.2 : Int),
              Int.mul_comm (z.1.2 : Int) (y.1.2 : Int)]
        rw [h1, h2])
  mul_inv_cancel := fun a ha =>
    Quot.inductionOn a (fun x hx => by
      have hx0 : x.1.1 ≠ 0 := fun h => hx ((rat2_eq_zero_iff_num x).mpr h)
      change rat2Mul (Quot.mk ratRel x) (rat2Inv (Quot.mk ratRel x)) = rat2One
      dsimp only [rat2Inv]
      simp only [hx0, ↓reduceDIte]
      by_cases hpos : x.1.1 > 0
      · simp only [hpos, ↓reduceIte]
        exact Quot.sound (by
          show x.1.1 * (x.1.2 : Int) * (1 : Int) = (1 : Int) * ((x.1.2 * x.1.1.natAbs : Nat) : Int)
          have ha : (x.1.1.natAbs : Int) = x.1.1 := by omega
          rw [Int.mul_one, Int.one_mul, Int.natCast_mul, ha, Int.mul_comm])
      · simp only [hpos, ↓reduceIte]
        exact Quot.sound (by
          show x.1.1 * (-(x.1.2 : Int)) * (1 : Int) = (1 : Int) * ((x.1.2 * x.1.1.natAbs : Nat) : Int)
          have ha : (x.1.1.natAbs : Int) = -x.1.1 := by omega
          rw [Int.mul_one, Int.one_mul, Int.natCast_mul, ha, Int.mul_neg, Int.mul_neg, Int.mul_comm])) ha
  val := rat2Val
  val_one := by
    show (if (1 : Int) = 0 then 0 else (v2Nat (1 : Int).natAbs : Int) - (v2Nat 1 : Int)) = 0
    have hv1 : v2Nat 1 = 0 := by unfold v2Nat; rfl
    simp only [Int.natAbs_one, hv1]; rfl
  val_neg := fun a ha =>
    Quot.inductionOn a (fun x hx => by
      have hx0 : x.1.1 ≠ 0 := fun h => hx ((rat2_eq_zero_iff_num x).mpr h)
      have hnx0 : -x.1.1 ≠ 0 := by omega
      change (if -x.1.1 = 0 then 0 else (v2Nat (-x.1.1).natAbs : Int) - (v2Nat x.1.2 : Int)) =
             (if x.1.1 = 0 then 0 else (v2Nat x.1.1.natAbs : Int) - (v2Nat x.1.2 : Int))
      simp only [hx0, hnx0, ↓reduceIte, Int.natAbs_neg]) ha
  val_mul := fun a b ha hb =>
    Quot.inductionOn a (fun x hx => Quot.inductionOn b (fun y hy => by
      have hx0 : x.1.1 ≠ 0 := fun h => hx ((rat2_eq_zero_iff_num x).mpr h)
      have hy0 : y.1.1 ≠ 0 := fun h => hy ((rat2_eq_zero_iff_num y).mpr h)
      have hxy0 : x.1.1 * y.1.1 ≠ 0 := Int.mul_ne_zero hx0 hy0
      have hxn : x.1.1.natAbs ≠ 0 := fun h => hx0 (Int.natAbs_eq_zero.mp h)
      have hyn : y.1.1.natAbs ≠ 0 := fun h => hy0 (Int.natAbs_eq_zero.mp h)
      have hxd : x.1.2 ≠ 0 := Nat.ne_of_gt x.2
      have hyd : y.1.2 ≠ 0 := Nat.ne_of_gt y.2
      change (if x.1.1 * y.1.1 = 0 then 0 else (v2Nat (x.1.1 * y.1.1).natAbs : Int) - (v2Nat (x.1.2 * y.1.2) : Int)) =
             (if x.1.1 = 0 then 0 else (v2Nat x.1.1.natAbs : Int) - (v2Nat x.1.2 : Int)) +
             (if y.1.1 = 0 then 0 else (v2Nat y.1.1.natAbs : Int) - (v2Nat y.1.2 : Int))
      simp only [hx0, hy0, hxy0, ↓reduceIte, Int.natAbs_mul]
      rw [v2Nat_mul _ _ hxn hyn, v2Nat_mul _ _ hxd hyd]
      omega) hb) ha
  val_add_ge := fun a b ha hb hab =>
    Quot.inductionOn a (fun x hx hab' => Quot.inductionOn b (fun y hy hxy => by
      have hx0 : x.1.1 ≠ 0 := fun h => hx ((rat2_eq_zero_iff_num x).mpr h)
      have hy0 : y.1.1 ≠ 0 := fun h => hy ((rat2_eq_zero_iff_num y).mpr h)
      have hxd : x.1.2 ≠ 0 := Nat.ne_of_gt x.2
      have hyd : y.1.2 ≠ 0 := Nat.ne_of_gt y.2
      have hnum0 : x.1.1 * (y.1.2 : Int) + y.1.1 * (x.1.2 : Int) ≠ 0 := fun h => by
        have hzero : rat2Add (Quot.mk ratRel x) (Quot.mk ratRel y) = rat2Zero :=
          (rat2_eq_zero_iff_num ⟨(x.1.1 * (y.1.2 : Int) + y.1.1 * (x.1.2 : Int), x.1.2 * y.1.2),
            Nat.mul_pos x.2 y.2⟩).mpr h
        exact hxy hzero
      have ht1 : x.1.1 * (y.1.2 : Int) ≠ 0 := Int.mul_ne_zero hx0 (by omega)
      have ht2 : y.1.1 * (x.1.2 : Int) ≠ 0 := Int.mul_ne_zero hy0 (by omega)
      have hxn : x.1.1.natAbs ≠ 0 := fun h => hx0 (Int.natAbs_eq_zero.mp h)
      have hyn : y.1.1.natAbs ≠ 0 := fun h => hy0 (Int.natAbs_eq_zero.mp h)
      change min (if x.1.1 = 0 then 0 else (v2Nat x.1.1.natAbs : Int) - (v2Nat x.1.2 : Int))
                 (if y.1.1 = 0 then 0 else (v2Nat y.1.1.natAbs : Int) - (v2Nat y.1.2 : Int)) ≤
             (if x.1.1 * (y.1.2 : Int) + y.1.1 * (x.1.2 : Int) = 0 then 0
              else (v2Nat (x.1.1 * (y.1.2 : Int) + y.1.1 * (x.1.2 : Int)).natAbs : Int) -
                   (v2Nat (x.1.2 * y.1.2) : Int))
      simp only [hx0, hy0, hnum0, ↓reduceIte]
      have hsum := v2Nat_add_int (x.1.1 * (y.1.2 : Int)) (y.1.1 * (x.1.2 : Int)) ht1 ht2 hnum0
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast,
          v2Nat_mul _ _ hxn hyd, v2Nat_mul _ _ hyn hxd] at hsum
      rw [v2Nat_mul _ _ hxd hyd]
      omega) hb hab') ha hab
  varpi := rat2Two
  varpi_ne_zero := fun h => by
    have h2 : (2 : Int) = 0 := (rat2_eq_zero_iff_num ⟨(2, 1), by decide⟩).mp h
    omega
  val_varpi := by
    show (if (2 : Int) = 0 then 0 else (v2Nat (2 : Int).natAbs : Int) - (v2Nat 1 : Int)) = 1
    have hv1 : v2Nat 1 = 0 := by unfold v2Nat; rfl
    have hv2 : v2Nat 2 = 1 := by unfold v2Nat; simp only [hv1]; decide
    change (if (2 : Int) = 0 then 0 else (v2Nat 2 : Int) - (v2Nat 1 : Int)) = 1
    rw [hv2, hv1]; rfl

end OMA.P_mo_282620

theorem OMA.solution : type_of% @OMA.S_mo_282620.main :=
  ⟨OMA.P_mo_282620.part1_neron_exact_seq,
   OMA.P_mo_282620.part2_anisotropic_iff,
   OMA.P_mo_282620.part2_split_nontrivial,
   OMA.P_mo_282620.part2_norm1_trivial,
   OMA.P_mo_282620.part3_a2_unitary_datum,
   OMA.P_mo_282620.part4_bruhat_tits_sl2,
   ⟨OMA.P_mo_282620.ratVal2⟩⟩
