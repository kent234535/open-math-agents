import OMAStatements.S_mo_282163

/-!
# Proof of MathOverflow 282163: Étale cohomology of tori over `A((t))`

Constructive, first-principles proof (zero `Classical.choice`, zero `sorry`) of all parts of
`OMA.S_mo_282163.main`.
-/

namespace OMA.P_mo_282163

open OMA.S_mo_282163

/-! ## Section 1: Abelian Group & `CyclicModule` Algebra -/

private theorem ab_add_zero (A : AbGrp) (a : A.Carrier) : A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

private theorem ab_add_neg (A : AbGrp) (a : A.Carrier) : A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.neg_add]

private theorem ab_neg_zero (A : AbGrp) : A.neg A.zero = A.zero := by
  have h := A.neg_add A.zero
  rw [ab_add_zero] at h
  exact h

private theorem ab_neg_neg (A : AbGrp) (a : A.Carrier) : A.neg (A.neg a) = a := by
  have h := A.neg_add a
  have h2 := congrArg (fun t => A.add (A.neg (A.neg a)) t) h
  rw [ab_add_zero, ← A.add_assoc, A.neg_add, A.zero_add] at h2
  exact h2.symm

private theorem ab_neg_add_dist (A : AbGrp) (a b : A.Carrier) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  have h1 : A.add (A.add (A.neg a) (A.neg b)) (A.add a b) = A.zero := by
    rw [A.add_assoc, ← A.add_assoc (A.neg b), A.add_comm (A.neg b) a,
        A.add_assoc a, A.neg_add, ab_add_zero, A.neg_add]
  have h2 := congrArg (fun t => A.add t (A.neg (A.add a b))) h1
  rw [A.zero_add, A.add_assoc, ab_add_neg, ab_add_zero] at h2
  exact h2.symm

private theorem ab_add4 (A : AbGrp) (a b c d : A.Carrier) :
    A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
  rw [A.add_assoc, ← A.add_assoc b, A.add_comm b c, A.add_assoc c, ← A.add_assoc]

private theorem ab_eq_of_sub_eq_zero (A : AbGrp) (a b : A.Carrier)
    (h : A.add a (A.neg b) = A.zero) : a = b := by
  have h2 := congrArg (fun t => A.add t b) h
  rw [A.zero_add, A.add_assoc, A.neg_add, ab_add_zero] at h2
  exact h2

private theorem ab_eq_of_add_left (A : AbGrp) (c a b : A.Carrier)
    (h : A.add c a = A.add c b) : a = b := by
  have h2 := congrArg (fun t => A.add (A.neg c) t) h
  rw [← A.add_assoc, ← A.add_assoc, A.neg_add, A.zero_add, A.zero_add] at h2
  exact h2

private theorem ab_nsmul_zero (A : AbGrp) (k : Nat) : A.nsmul k A.zero = A.zero := by
  induction k with
  | zero => rfl
  | succ m ih => dsimp only [AbGrp.nsmul]; rw [ih, A.zero_add]

private theorem ab_nsmul_add (A : AbGrp) (k : Nat) (x y : A.Carrier) :
    A.nsmul k (A.add x y) = A.add (A.nsmul k x) (A.nsmul k y) := by
  induction k with
  | zero => exact (A.zero_add A.zero).symm
  | succ m ih =>
      dsimp only [AbGrp.nsmul]
      rw [ih, ab_add4]

private theorem ab_nsmul_add_nat (A : AbGrp) (j k : Nat) (x : A.Carrier) :
    A.nsmul (j + k) x = A.add (A.nsmul j x) (A.nsmul k x) := by
  induction j with
  | zero =>
      rw [Nat.zero_add]
      exact (A.zero_add _).symm
  | succ m ih =>
      rw [Nat.succ_add]
      dsimp only [AbGrp.nsmul]
      rw [ih, A.add_assoc]

private theorem ab_nsmul_neg (A : AbGrp) (k : Nat) (x : A.Carrier) :
    A.nsmul k (A.neg x) = A.neg (A.nsmul k x) := by
  induction k with
  | zero => exact (ab_neg_zero A).symm
  | succ m ih =>
      dsimp only [AbGrp.nsmul]
      rw [ih, ab_neg_add_dist]

private theorem ab_nsmul_mul (A : AbGrp) (j k : Nat) (x : A.Carrier) :
    A.nsmul (j * k) x = A.nsmul j (A.nsmul k x) := by
  induction j with
  | zero =>
      rw [Nat.zero_mul]; rfl
  | succ m ih =>
      rw [Nat.succ_mul, Nat.add_comm]
      dsimp only [AbGrp.nsmul]
      rw [ab_nsmul_add_nat, ih]

private theorem ab_zsmul_zero (A : AbGrp) (z : Int) : A.zsmul z A.zero = A.zero := by
  cases z with
  | ofNat k => exact ab_nsmul_zero A k
  | negSucc k => dsimp only [AbGrp.zsmul]; rw [ab_nsmul_zero, ab_neg_zero]

private theorem ab_zsmul_add (A : AbGrp) (z : Int) (x y : A.Carrier) :
    A.zsmul z (A.add x y) = A.add (A.zsmul z x) (A.zsmul z y) := by
  cases z with
  | ofNat k => exact ab_nsmul_add A k x y
  | negSucc k =>
      dsimp only [AbGrp.zsmul]
      rw [ab_nsmul_add, ab_neg_add_dist]

private theorem ab_zsmul_sub_nat (A : AbGrp) (a b : Nat) (x : A.Carrier) :
    A.zsmul ((a : Int) - (b : Int)) x = A.add (A.nsmul a x) (A.neg (A.nsmul b x)) := by
  by_cases h : b ≤ a
  · have heq : (a : Int) - (b : Int) = Int.ofNat (a - b) := by
      change (a : Int) - (b : Int) = ((a - b : Nat) : Int); omega
    rw [heq]
    dsimp only [AbGrp.zsmul]
    have ha : a = (a - b) + b := by omega
    conv => rhs; arg 2; rw [ha, ab_nsmul_add_nat]
    rw [A.add_assoc, ab_add_neg, ab_add_zero]
  · have heq : (a : Int) - (b : Int) = Int.negSucc (b - a - 1) := by omega
    rw [heq]
    dsimp only [AbGrp.zsmul]
    have hb : b = (b - a - 1 + 1) + a := by omega
    conv => rhs; arg 3; arg 2; rw [hb, ab_nsmul_add_nat]
    rw [ab_neg_add_dist, A.add_comm (A.neg (A.nsmul _ x)), ← A.add_assoc, ab_add_neg, A.zero_add]

private theorem ab_zsmul_add_int (A : AbGrp) (z w : Int) (x : A.Carrier) :
    A.zsmul (z + w) x = A.add (A.zsmul z x) (A.zsmul w x) := by
  cases z with
  | ofNat a =>
      cases w with
      | ofNat b =>
          change A.nsmul (a + b) x = A.add (A.nsmul a x) (A.nsmul b x)
          exact ab_nsmul_add_nat A a b x
      | negSucc b =>
          have h : Int.ofNat a + Int.negSucc b = (a : Int) - ((b + 1 : Nat) : Int) := by
            change (a : Int) + Int.negSucc b = (a : Int) - ((b + 1 : Nat) : Int); omega
          rw [h, ab_zsmul_sub_nat]
          rfl
  | negSucc a =>
      cases w with
      | ofNat b =>
          have h : Int.negSucc a + Int.ofNat b = (b : Int) - ((a + 1 : Nat) : Int) := by
            change Int.negSucc a + (b : Int) = (b : Int) - ((a + 1 : Nat) : Int); omega
          rw [h, ab_zsmul_sub_nat, A.add_comm]
          rfl
      | negSucc b =>
          have h : Int.negSucc a + Int.negSucc b = Int.negSucc (a + b + 1) := by omega
          rw [h]
          dsimp only [AbGrp.zsmul]
          have hnat : a + b + 1 + 1 = (a + 1) + (b + 1) := by omega
          rw [hnat, ab_nsmul_add_nat, ab_neg_add_dist]

private theorem ab_zsmul_mul_nat (A : AbGrp) (n : Nat) (z : Int) (x : A.Carrier) :
    A.zsmul ((n : Int) * z) x = A.nsmul n (A.zsmul z x) := by
  induction n with
  | zero =>
      rw [Int.natCast_zero, Int.zero_mul]; rfl
  | succ m ih =>
      have h : ((m + 1 : Nat) : Int) * z = z + (m : Int) * z := by
        rw [Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul, Int.add_comm]
      rw [h, ab_zsmul_add_int, ih]
      rfl

private theorem abHom_map_zero {A B : AbGrp} (f : AbHom A B) :
    f.toFun A.zero = B.zero := by
  have h := f.map_add A.zero A.zero
  rw [A.zero_add] at h
  have h2 := congrArg (fun t => B.add (B.neg (f.toFun A.zero)) t) h
  rw [B.neg_add, ← B.add_assoc, B.neg_add, B.zero_add] at h2
  exact h2.symm

private theorem abHom_map_neg {A B : AbGrp} (f : AbHom A B) (x : A.Carrier) :
    f.toFun (A.neg x) = B.neg (f.toFun x) := by
  have h : B.add (f.toFun (A.neg x)) (f.toFun x) = B.zero := by
    rw [← f.map_add, A.neg_add, abHom_map_zero]
  have h2 := congrArg (fun t => B.add t (B.neg (f.toFun x))) h
  rw [B.zero_add, B.add_assoc, ab_add_neg, ab_add_zero] at h2
  exact h2

private theorem abHom_map_nsmul {A B : AbGrp} (f : AbHom A B) (k : Nat) (x : A.Carrier) :
    f.toFun (A.nsmul k x) = B.nsmul k (f.toFun x) := by
  induction k with
  | zero => exact abHom_map_zero f
  | succ m ih =>
      dsimp only [AbGrp.nsmul]
      rw [f.map_add, ih]

private theorem abHom_map_zsmul {A B : AbGrp} (f : AbHom A B) (z : Int) (x : A.Carrier) :
    f.toFun (A.zsmul z x) = B.zsmul z (f.toFun x) := by
  cases z with
  | ofNat k => exact abHom_map_nsmul f k x
  | negSucc k =>
      dsimp only [AbGrp.zsmul]
      rw [abHom_map_neg, abHom_map_nsmul]

private def cmActHom {n : Nat} (M : CyclicModule n) : AbHom M.ab M.ab where
  toFun := M.act
  map_add := M.act_add

private theorem cm_act_zero {n : Nat} (M : CyclicModule n) :
    M.act M.ab.zero = M.ab.zero :=
  abHom_map_zero (cmActHom M)

private theorem cm_act_neg {n : Nat} (M : CyclicModule n) (x : M.ab.Carrier) :
    M.act (M.ab.neg x) = M.ab.neg (M.act x) :=
  abHom_map_neg (cmActHom M) x

private theorem cm_act_nsmul {n : Nat} (M : CyclicModule n) (k : Nat) (x : M.ab.Carrier) :
    M.act (M.ab.nsmul k x) = M.ab.nsmul k (M.act x) :=
  abHom_map_nsmul (cmActHom M) k x

private theorem cm_act_zsmul {n : Nat} (M : CyclicModule n) (z : Int) (x : M.ab.Carrier) :
    M.act (M.ab.zsmul z x) = M.ab.zsmul z (M.act x) :=
  abHom_map_zsmul (cmActHom M) z x

private theorem cm_iter_add {n : Nat} (M : CyclicModule n) (k : Nat) (x y : M.ab.Carrier) :
    iterFun M.act k (M.ab.add x y) = M.ab.add (iterFun M.act k x) (iterFun M.act k y) := by
  induction k with
  | zero => rfl
  | succ m ih => dsimp only [iterFun]; rw [ih, M.act_add]

private theorem cm_iter_neg {n : Nat} (M : CyclicModule n) (k : Nat) (x : M.ab.Carrier) :
    iterFun M.act k (M.ab.neg x) = M.ab.neg (iterFun M.act k x) := by
  induction k with
  | zero => rfl
  | succ m ih => dsimp only [iterFun]; rw [ih, cm_act_neg]

private theorem cm_iter_zsmul {n : Nat} (M : CyclicModule n) (k : Nat) (z : Int) (x : M.ab.Carrier) :
    iterFun M.act k (M.ab.zsmul z x) = M.ab.zsmul z (iterFun M.act k x) := by
  induction k with
  | zero => rfl
  | succ m ih => dsimp only [iterFun]; rw [ih, cm_act_zsmul]

private theorem cm_iter_comm {n : Nat} (M : CyclicModule n) (k : Nat) (x : M.ab.Carrier) :
    M.act (iterFun M.act k x) = iterFun M.act k (M.act x) := by
  induction k with
  | zero => rfl
  | succ m ih => dsimp only [iterFun]; exact congrArg M.act ih

private theorem cm_normSum_add {n : Nat} (M : CyclicModule n) (k : Nat) (x y : M.ab.Carrier) :
    M.normSum k (M.ab.add x y) = M.ab.add (M.normSum k x) (M.normSum k y) := by
  induction k with
  | zero => exact (M.ab.zero_add M.ab.zero).symm
  | succ m ih =>
      dsimp only [CyclicModule.normSum]
      rw [cm_iter_add, ih, ab_add4]

private theorem cm_normSum_neg {n : Nat} (M : CyclicModule n) (k : Nat) (x : M.ab.Carrier) :
    M.normSum k (M.ab.neg x) = M.ab.neg (M.normSum k x) := by
  induction k with
  | zero => exact (ab_neg_zero M.ab).symm
  | succ m ih =>
      dsimp only [CyclicModule.normSum]
      rw [cm_iter_neg, ih, ab_neg_add_dist]

private theorem cm_normSum_zsmul {n : Nat} (M : CyclicModule n) (k : Nat) (z : Int) (x : M.ab.Carrier) :
    M.normSum k (M.ab.zsmul z x) = M.ab.zsmul z (M.normSum k x) := by
  induction k with
  | zero => exact (ab_zsmul_zero M.ab z).symm
  | succ m ih =>
      dsimp only [CyclicModule.normSum]
      rw [cm_iter_zsmul, ih, ab_zsmul_add]

private theorem cm_act_normSum {n : Nat} (M : CyclicModule n) (k : Nat) (x : M.ab.Carrier) :
    M.act (M.normSum k x) = M.normSum k (M.act x) := by
  induction k with
  | zero => exact cm_act_zero M
  | succ m ih =>
      dsimp only [CyclicModule.normSum]
      rw [M.act_add, cm_iter_comm, ih]

private theorem cm_aug_add {n : Nat} (M : CyclicModule n) (x y : M.ab.Carrier) :
    M.aug (M.ab.add x y) = M.ab.add (M.aug x) (M.aug y) := by
  dsimp only [CyclicModule.aug]
  rw [M.act_add, ab_neg_add_dist, ab_add4]

private theorem cm_aug_nsmul {n : Nat} (M : CyclicModule n) (k : Nat) (x : M.ab.Carrier) :
    M.aug (M.ab.nsmul k x) = M.ab.nsmul k (M.aug x) := by
  dsimp only [CyclicModule.aug]
  rw [cm_act_nsmul, ← ab_nsmul_neg, ← ab_nsmul_add]

private theorem cm_aug_zsmul {n : Nat} (M : CyclicModule n) (z : Int) (x : M.ab.Carrier) :
    M.aug (M.ab.zsmul z x) = M.ab.zsmul z (M.aug x) := by
  cases z with
  | ofNat k => exact cm_aug_nsmul M k x
  | negSucc k =>
      dsimp only [AbGrp.zsmul, CyclicModule.aug]
      rw [cm_act_neg, cm_act_nsmul, ab_neg_neg, ab_nsmul_add, ab_nsmul_neg, ab_neg_add_dist,
          ab_neg_neg]

private theorem cm_normSum_aug {n : Nat} (M : CyclicModule n) (k : Nat) (x : M.ab.Carrier) :
    M.normSum k (M.aug x) = M.ab.add (iterFun M.act k x) (M.ab.neg x) := by
  induction k with
  | zero =>
      dsimp only [CyclicModule.normSum, iterFun]
      exact (ab_add_neg M.ab x).symm
  | succ m ih =>
      dsimp only [CyclicModule.normSum]
      rw [ih]
      dsimp only [CyclicModule.aug]
      rw [cm_iter_add, cm_iter_neg, ← cm_iter_comm]
      show M.ab.add (M.ab.add (iterFun M.act (m + 1) x) (M.ab.neg (iterFun M.act m x)))
                    (M.ab.add (iterFun M.act m x) (M.ab.neg x)) =
           M.ab.add (iterFun M.act (m + 1) x) (M.ab.neg x)
      rw [M.ab.add_assoc, ← M.ab.add_assoc (M.ab.neg (iterFun M.act m x)), M.ab.neg_add,
          M.ab.zero_add]

private theorem cm_norm_aug {n : Nat} (M : CyclicModule n) (x : M.ab.Carrier) :
    M.norm (M.aug x) = M.ab.zero := by
  dsimp only [CyclicModule.norm]
  rw [cm_normSum_aug, M.act_pow_n, ab_add_neg]

private theorem cm_act_norm {n : Nat} (M : CyclicModule n) (x : M.ab.Carrier) :
    M.act (M.norm x) = M.norm x := by
  apply ab_eq_of_sub_eq_zero M.ab
  dsimp only [CyclicModule.norm]
  rw [cm_act_normSum, ← cm_normSum_neg, ← cm_normSum_add]
  exact cm_norm_aug M x

/-- Weighted sum `sum_{j=0}^{k-1} (j + 1) • sigma^j(x)` for proving acyclicity of uniquely
`n`-divisible `C_n`-modules. -/
private def weightedSum {n : Nat} (M : CyclicModule n) : Nat → M.ab.Carrier → M.ab.Carrier
  | 0, _ => M.ab.zero
  | k + 1, x => M.ab.add (M.ab.nsmul (k + 1) (iterFun M.act k x)) (weightedSum M k x)

private theorem cm_aug_weightedSum {n : Nat} (M : CyclicModule n) (k : Nat) (x : M.ab.Carrier) :
    M.aug (weightedSum M k x) = M.ab.add (M.ab.nsmul k (iterFun M.act k x)) (M.ab.neg (M.normSum k x)) := by
  induction k with
  | zero =>
      dsimp only [weightedSum, CyclicModule.aug, CyclicModule.normSum, AbGrp.nsmul]
      rw [cm_act_zero, ab_neg_zero, M.ab.zero_add]
  | succ m ih =>
      dsimp only [weightedSum, CyclicModule.normSum]
      rw [cm_aug_add, cm_aug_nsmul, ih]
      dsimp only [CyclicModule.aug]
      rw [ab_nsmul_add, ab_nsmul_neg]
      have h1 : M.ab.add (M.ab.neg (M.ab.nsmul (m + 1) (iterFun M.act m x)))
                         (M.ab.nsmul m (iterFun M.act m x)) =
                M.ab.neg (iterFun M.act m x) := by
        dsimp only [AbGrp.nsmul]
        rw [ab_neg_add_dist, M.ab.add_assoc, M.ab.neg_add, ab_add_zero]
      rw [M.ab.add_assoc, ← M.ab.add_assoc (M.ab.neg (M.ab.nsmul (m + 1) (iterFun M.act m x))),
          h1, ← ab_neg_add_dist]
      rfl

private theorem cm_normSum_fixed {n : Nat} (M : CyclicModule n) (k : Nat) (x : M.ab.Carrier)
    (hx : M.act x = x) : M.normSum k x = M.ab.nsmul k x := by
  have hiter : ∀ j : Nat, iterFun M.act j x = x := by
    intro j
    induction j with
    | zero => rfl
    | succ m ih => dsimp only [iterFun]; rw [ih, hx]
  induction k with
  | zero => rfl
  | succ m ih =>
      dsimp only [CyclicModule.normSum, AbGrp.nsmul]
      rw [hiter m, ih]

private theorem part1_cyclic_basics (n : Nat) (M : CyclicModule n) :
    (∀ x : M.ab.Carrier, M.norm (M.aug x) = M.ab.zero) ∧
    (∀ x : M.ab.Carrier, M.act (M.norm x) = M.norm x) ∧
    (1 ≤ n → M.ab.IsDivisible n → M.ab.IsTorsionFree n → M.H1Zero ∧ M.H2Zero) := by
  refine ⟨cm_norm_aug M, cm_act_norm M, fun _ hdiv htf => ⟨?_, ?_⟩⟩
  · intro x hnx
    rcases hdiv (weightedSum M n x) with ⟨y, hy⟩
    refine ⟨y, ?_⟩
    apply ab_eq_of_sub_eq_zero M.ab
    apply htf
    rw [ab_nsmul_add, ab_nsmul_neg, ← cm_aug_nsmul, hy, cm_aug_weightedSum, M.act_pow_n]
    change M.ab.add (M.ab.add (M.ab.nsmul n x) (M.ab.neg (M.norm x))) (M.ab.neg (M.ab.nsmul n x)) = M.ab.zero
    rw [hnx, ab_neg_zero, ab_add_zero, ab_add_neg]
  · intro x hfx
    rcases hdiv x with ⟨y, hy⟩
    have hfy : M.act y = y := by
      apply ab_eq_of_sub_eq_zero M.ab
      apply htf
      rw [ab_nsmul_add, ab_nsmul_neg, ← cm_act_nsmul, hy, hfx, ab_add_neg]
    refine ⟨y, ?_⟩
    dsimp only [CyclicModule.norm]
    rw [cm_normSum_fixed M n y hfy, hy]

/-! ## Section 2: Hilbert 90 & Norm Surjectivity for `KummerLaurentUnits n` -/

private def tri : Nat → Nat
  | 0 => 0
  | k + 1 => k + tri k

private theorem kummer_iter_u {n : Nat} (K : KummerLaurentUnits n) (k : Nat) :
    iterFun K.M.act k K.u = K.M.ab.add K.u (K.inclA.toFun (K.AUnits.nsmul k K.zeta)) := by
  induction k with
  | zero =>
      dsimp only [iterFun, AbGrp.nsmul]
      rw [abHom_map_zero, ab_add_zero]
  | succ m ih =>
      dsimp only [iterFun]
      rw [ih, K.M.act_add, K.act_u, K.inclA_act, K.M.ab.add_assoc, ← K.inclA.map_add]
      rfl

private theorem kummer_normSum_u {n : Nat} (K : KummerLaurentUnits n) (k : Nat) :
    K.M.normSum k K.u =
      K.M.ab.add (K.M.ab.nsmul k K.u) (K.inclA.toFun (K.AUnits.nsmul (tri k) K.zeta)) := by
  induction k with
  | zero =>
      dsimp only [CyclicModule.normSum, AbGrp.nsmul, tri]
      rw [abHom_map_zero, K.M.ab.zero_add]
  | succ m ih =>
      dsimp only [CyclicModule.normSum, AbGrp.nsmul, tri]
      rw [kummer_iter_u, ih, ab_add4, ← K.inclA.map_add, ab_nsmul_add_nat]

private theorem kummer_iter_inclA {n : Nat} (K : KummerLaurentUnits n) (k : Nat) (a : K.AUnits.Carrier) :
    iterFun K.M.act k (K.inclA.toFun a) = K.inclA.toFun a := by
  induction k with
  | zero => rfl
  | succ m ih => dsimp only [iterFun]; rw [ih, K.inclA_act]

private theorem kummer_normSum_inclA {n : Nat} (K : KummerLaurentUnits n) (k : Nat) (a : K.AUnits.Carrier) :
    K.M.normSum k (K.inclA.toFun a) = K.inclA.toFun (K.AUnits.nsmul k a) := by
  induction k with
  | zero => exact (abHom_map_zero K.inclA).symm
  | succ m ih =>
      dsimp only [CyclicModule.normSum, AbGrp.nsmul]
      rw [kummer_iter_inclA, ih, K.inclA.map_add]

private theorem kummer_iter_inclP {n : Nat} (K : KummerLaurentUnits n) (k : Nat) (p : K.P.ab.Carrier) :
    iterFun K.M.act k (K.inclP.toFun p) = K.inclP.toFun (iterFun K.P.act k p) := by
  induction k with
  | zero => rfl
  | succ m ih => dsimp only [iterFun]; rw [ih, K.inclP_act]

private theorem kummer_normSum_inclP {n : Nat} (K : KummerLaurentUnits n) (k : Nat) (p : K.P.ab.Carrier) :
    K.M.normSum k (K.inclP.toFun p) = K.inclP.toFun (K.P.normSum k p) := by
  induction k with
  | zero => exact (abHom_map_zero K.inclP).symm
  | succ m ih =>
      dsimp only [CyclicModule.normSum]
      rw [kummer_iter_inclP, ih, K.inclP.map_add]

private theorem kummer_norm_decomp {n : Nat} (K : KummerLaurentUnits n)
    (m : Int) (a : K.AUnits.Carrier) (p : K.P.ab.Carrier) :
    K.M.norm (K.M.ab.add (K.M.ab.zsmul m K.u) (K.M.ab.add (K.inclA.toFun a) (K.inclP.toFun p))) =
      K.M.ab.add (K.M.ab.zsmul ((n : Int) * m) K.u)
        (K.M.ab.add
          (K.inclA.toFun (K.AUnits.add (K.AUnits.zsmul m (K.AUnits.nsmul (tri n) K.zeta))
                                       (K.AUnits.nsmul n a)))
          (K.inclP.toFun (K.P.norm p))) := by
  dsimp only [CyclicModule.norm]
  rw [cm_normSum_add, cm_normSum_add, cm_normSum_zsmul, kummer_normSum_u,
      kummer_normSum_inclA, kummer_normSum_inclP, ab_zsmul_add, ← abHom_map_zsmul]
  have hu : K.M.ab.zsmul m (K.M.ab.nsmul n K.u) = K.M.ab.zsmul ((n : Int) * m) K.u := by
    rw [ab_zsmul_mul_nat]
    cases m with
    | ofNat k =>
        dsimp only [AbGrp.zsmul]
        rw [← ab_nsmul_mul, Nat.mul_comm, ab_nsmul_mul]
    | negSucc k =>
        dsimp only [AbGrp.zsmul]
        rw [ab_nsmul_neg, ← ab_nsmul_mul, Nat.mul_comm, ab_nsmul_mul]
  rw [hu, K.M.ab.add_assoc, ← K.M.ab.add_assoc (K.inclA.toFun _), ← K.inclA.map_add]

private theorem kummer_act_decomp {n : Nat} (K : KummerLaurentUnits n)
    (m : Int) (a : K.AUnits.Carrier) (p : K.P.ab.Carrier) :
    K.M.act (K.M.ab.add (K.M.ab.zsmul m K.u) (K.M.ab.add (K.inclA.toFun a) (K.inclP.toFun p))) =
      K.M.ab.add (K.M.ab.zsmul m K.u)
        (K.M.ab.add (K.inclA.toFun (K.AUnits.add (K.AUnits.zsmul m K.zeta) a))
                    (K.inclP.toFun (K.P.act p))) := by
  rw [K.M.act_add, K.M.act_add, cm_act_zsmul, K.act_u, ab_zsmul_add, ← abHom_map_zsmul,
      K.inclA_act, K.inclP_act, K.M.ab.add_assoc, ← K.M.ab.add_assoc (K.inclA.toFun _),
      ← K.inclA.map_add]

private theorem part2_kummer_cohomology (n : Nat) (hn : 1 ≤ n) (K : KummerLaurentUnits n) :
    K.M.H1Zero ∧ K.M.H2Zero := by
  have hP := (part1_cyclic_basics n K.P).2.2 hn K.P_div K.P_tf
  have hzero_decomp : K.M.ab.zero =
      K.M.ab.add (K.M.ab.zsmul 0 K.u)
        (K.M.ab.add (K.inclA.toFun K.AUnits.zero) (K.inclP.toFun K.P.ab.zero)) := by
    dsimp only [AbGrp.zsmul, AbGrp.nsmul]
    rw [abHom_map_zero, abHom_map_zero, K.M.ab.zero_add, K.M.ab.zero_add]
  constructor
  · -- H^1(C_n, K.M) = 0 (Hilbert's Theorem 90)
    intro x hnx
    rcases K.decomp x with ⟨m, a, p, hx⟩
    rw [hx, kummer_norm_decomp, hzero_decomp] at hnx
    rcases K.decomp_unique _ _ _ _ _ _ hnx with ⟨hm, ha, hp⟩
    have hm0 : m = 0 := by
      rcases Int.mul_eq_zero.mp hm with h | h
      · omega
      · exact h
    rw [hm0] at ha
    dsimp only [AbGrp.zsmul, AbGrp.nsmul] at ha
    rw [K.AUnits.zero_add] at ha
    rcases K.AUnits_ntors a ha with ⟨r, hr⟩
    rcases hP.1 p hp with ⟨q, hq⟩
    refine ⟨K.M.ab.add (K.M.ab.zsmul r K.u) (K.inclP.toFun q), ?_⟩
    rw [cm_aug_add, cm_aug_zsmul]
    have haugu : K.M.aug K.u = K.inclA.toFun K.zeta := by
      dsimp only [CyclicModule.aug]
      rw [K.act_u, K.M.ab.add_comm K.u, K.M.ab.add_assoc, ab_add_neg, ab_add_zero]
    have haugq : K.M.aug (K.inclP.toFun q) = K.inclP.toFun (K.P.aug q) := by
      dsimp only [CyclicModule.aug]
      rw [K.inclP_act, ← abHom_map_neg, ← K.inclP.map_add]
    rw [haugu, ← abHom_map_zsmul, haugq, hq, ← hr, hx, hm0]
    dsimp only [AbGrp.zsmul, AbGrp.nsmul]
    rw [K.M.ab.zero_add]
  · -- H^2(C_n, K.M) = 0 (Norm Surjectivity)
    intro x hfx
    rcases K.decomp x with ⟨m, a, p, hx⟩
    rw [hx, kummer_act_decomp] at hfx
    rcases K.decomp_unique _ _ _ _ _ _ hfx with ⟨_, ha, hp⟩
    have hmzeta : K.AUnits.zsmul m K.zeta = K.AUnits.zero := by
      apply ab_eq_of_add_left K.AUnits a
      rw [K.AUnits.add_comm a (K.AUnits.zsmul m K.zeta), ha, ab_add_zero]
    rcases (K.zeta_order m).mp hmzeta with ⟨q, hq⟩
    rcases hP.2 p hp with ⟨p', hp'⟩
    let rem := K.AUnits.add a (K.AUnits.neg (K.AUnits.zsmul q (K.AUnits.nsmul (tri n) K.zeta)))
    rcases K.AUnits_div rem with ⟨b, hb⟩
    refine ⟨K.M.ab.add (K.M.ab.zsmul q K.u) (K.M.ab.add (K.inclA.toFun b) (K.inclP.toFun p')), ?_⟩
    rw [kummer_norm_decomp, ← hq, hb, hp', hx]
    have harem : K.AUnits.add (K.AUnits.zsmul q (K.AUnits.nsmul (tri n) K.zeta)) rem = a := by
      dsimp only [rem]
      rw [K.AUnits.add_comm a, ← K.AUnits.add_assoc, ab_add_neg, K.AUnits.zero_add]
    rw [harem]

/-! ## Section 3: Split Tori and Anisotropic Norm-1 Torus -/

private theorem splitTorus_normSum {n : Nat} (M : CyclicModule n) (r k : Nat)
    (f : Fin r → M.ab.Carrier) (i : Fin r) :
    (splitTorusModule M r).normSum k f i = M.normSum k (f i) := by
  have hiter : ∀ j : Nat, iterFun (splitTorusModule M r).act j f i = iterFun M.act j (f i) := by
    intro j
    induction j with
    | zero => rfl
    | succ m ih => exact congrArg M.act ih
  induction k with
  | zero => rfl
  | succ m ih =>
      dsimp only [CyclicModule.normSum]
      change M.ab.add (iterFun (splitTorusModule M r).act m f i)
                      ((splitTorusModule M r).normSum m f i) =
             M.ab.add (iterFun M.act m (f i)) (M.normSum m (f i))
      rw [hiter m, ih]

private theorem exists_fin_fun {α : Type} {P : Nat → α → Prop} :
    ∀ (r : Nat), (∀ i : Fin r, ∃ y : α, P i.val y) →
      ∃ g : Fin r → α, ∀ i : Fin r, P i.val (g i) := by
  intro r
  induction r with
  | zero =>
      intro _
      exact ⟨fun i => False.elim (Nat.not_lt_zero i.val i.isLt), fun i => False.elim (Nat.not_lt_zero i.val i.isLt)⟩
  | succ m ih =>
      intro hall
      rcases ih (fun i => hall ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) with ⟨ginit, hginit⟩
      rcases hall ⟨m, Nat.lt_succ_self m⟩ with ⟨ylast, hylast⟩
      refine ⟨fun i => if h : i.val < m then ginit ⟨i.val, h⟩ else ylast, fun i => ?_⟩
      by_cases hi : i.val < m
      · simp only [hi, ↓reduceDIte]
        exact hginit ⟨i.val, hi⟩
      · simp only [hi, ↓reduceDIte]
        have heq : i.val = m := by have := i.isLt; omega
        rw [heq]
        exact hylast

private theorem part3_split_torus (n r : Nat) (hn : 1 ≤ n) (K : KummerLaurentUnits n) :
    (splitTorusModule K.M r).H1Zero ∧ (splitTorusModule K.M r).H2Zero := by
  rcases part2_kummer_cohomology n hn K with ⟨h1, h2⟩
  constructor
  · intro f hnf
    have hpt : ∀ i : Fin r, ∃ y : K.M.ab.Carrier, K.M.aug y = f i := fun i => by
      have hi : K.M.norm (f i) = K.M.ab.zero :=
        (splitTorus_normSum K.M r n f i).symm.trans (congrFun hnf i)
      exact h1 (f i) hi
    rcases exists_fin_fun (P := fun idx y => ∀ h : idx < r, K.M.aug y = f ⟨idx, h⟩) r
      (fun i => by
        rcases hpt i with ⟨y, hy⟩
        exact ⟨y, fun _ => hy⟩) with ⟨g, hg⟩
    exact ⟨g, funext fun i => hg i i.isLt⟩
  · intro f hff
    have hpt : ∀ i : Fin r, ∃ y : K.M.ab.Carrier, K.M.norm y = f i := fun i =>
      h2 (f i) (congrFun hff i)
    rcases exists_fin_fun (P := fun idx y => ∀ h : idx < r, K.M.norm y = f ⟨idx, h⟩) r
      (fun i => by
        rcases hpt i with ⟨y, hy⟩
        exact ⟨y, fun _ => hy⟩) with ⟨g, hg⟩
    refine ⟨g, funext fun i => (splitTorus_normSum K.M r n g i).trans (hg i i.isLt)⟩

private theorem part3_anisotropic_norm1 (K : KummerLaurentUnits 2) :
    (signTwistModule K.M).H1Zero ∧ (signTwistModule K.M).H2Zero := by
  rcases part2_kummer_cohomology 2 (by decide) K with ⟨h1, h2⟩
  constructor
  · intro (x : K.M.ab.Carrier) hnx
    have hfx : K.M.act x = x := by
      have h' : K.M.ab.add (K.M.ab.neg (K.M.act x)) x = K.M.ab.zero := by
        change K.M.ab.add (K.M.ab.neg (K.M.act x)) (K.M.ab.add x K.M.ab.zero) = K.M.ab.zero at hnx
        rw [ab_add_zero] at hnx
        exact hnx
      rw [K.M.ab.add_comm] at h'
      exact (ab_eq_of_sub_eq_zero K.M.ab x (K.M.act x) h').symm
    rcases h2 (K.M.ab.neg x) (by rw [cm_act_neg, hfx]) with ⟨y, hy⟩
    refine ⟨y, ?_⟩
    change K.M.ab.add (K.M.ab.neg (K.M.act y)) (K.M.ab.neg y) = x
    rw [← ab_neg_add_dist]
    have hny : K.M.ab.add (K.M.act y) y = K.M.ab.neg x := by
      change K.M.ab.add (K.M.act y) (K.M.ab.add y K.M.ab.zero) = K.M.ab.neg x at hy
      rw [ab_add_zero] at hy
      exact hy
    rw [hny, ab_neg_neg]
  · intro (x : K.M.ab.Carrier) hfx
    have hnx : K.M.norm x = K.M.ab.zero := by
      change K.M.ab.add (K.M.act x) (K.M.ab.add x K.M.ab.zero) = K.M.ab.zero
      rw [ab_add_zero]
      have h' : K.M.act x = K.M.ab.neg x := by
        have := congrArg K.M.ab.neg hfx
        change K.M.ab.neg (K.M.ab.neg (K.M.act x)) = K.M.ab.neg x at this
        rw [ab_neg_neg] at this
        exact this
      rw [h', K.M.ab.neg_add]
    rcases h1 (K.M.ab.neg x) (by
      change K.M.normSum 2 (K.M.ab.neg x) = K.M.ab.zero
      rw [cm_normSum_neg]
      exact (congrArg K.M.ab.neg hnx).trans (ab_neg_zero K.M.ab)) with ⟨y, hy⟩
    refine ⟨y, ?_⟩
    change K.M.ab.add (K.M.ab.neg (K.M.act y)) (K.M.ab.add y K.M.ab.zero) = x
    rw [ab_add_zero]
    have hy' : K.M.ab.add (K.M.act y) (K.M.ab.neg y) = K.M.ab.neg x := hy
    have hneg := congrArg K.M.ab.neg hy'
    rw [ab_neg_add_dist, ab_neg_neg, ab_neg_neg] at hneg
    exact hneg

/-! ## Section 4: Hochschild-Serre Reduction & Picard Dichotomy -/

private theorem part4_hs_reduction {H1Gal H1Et PicInv H2Gal : AbGrp}
    (S : HSExactSeq H1Gal H1Et PicInv H2Gal)
    (h1 : H1Gal.IsTrivial) (h2 : H2Gal.IsTrivial) :
    S.res.IsIso ∧ (PicInv.IsTrivial → H1Et.IsTrivial) := by
  have hinj : ∀ x y : H1Et.Carrier, S.res.toFun x = S.res.toFun y → x = y := by
    intro x y hxy
    have hsub : S.res.toFun (H1Et.add x (H1Et.neg y)) = PicInv.zero := by
      rw [S.res.map_add, abHom_map_neg, hxy, ab_add_neg]
    rcases (S.exact_at_H1Et _).mp hsub with ⟨a, ha⟩
    rw [h1 a, abHom_map_zero] at ha
    exact ab_eq_of_sub_eq_zero H1Et x y ha.symm
  have hsurj : ∀ b : PicInv.Carrier, ∃ x : H1Et.Carrier, S.res.toFun x = b := by
    intro b
    exact (S.exact_at_PicInv b).mp (h2 (S.d2.toFun b))
  refine ⟨⟨hinj, hsurj⟩, fun hpic x => ?_⟩
  apply hinj x H1Et.zero
  rw [abHom_map_zero]
  exact hpic (S.res.toFun x)

private theorem part4_pic_trivial_action_nontrivial :
    ∃ x : (fixedSubgroup intTrivialC2).Carrier, x ≠ (fixedSubgroup intTrivialC2).zero :=
  ⟨⟨(1 : Int), rfl⟩, fun h => by
    have h1 : (1 : Int) = 0 := congrArg Subtype.val h
    omega⟩

private theorem part4_pic_sign_twist_vanishes :
    (fixedSubgroup (signTwistModule intTrivialC2)).IsTrivial := by
  intro ⟨(x : Int), hx⟩
  apply Subtype.ext
  change x = (0 : Int)
  have hx' : -x = x := hx
  omega

private theorem part4_pic_sign_twist_nontrivial :
    ∃ x : (fixedSubgroup (signTwistModule intSignC2)).Carrier,
      x ≠ (fixedSubgroup (signTwistModule intSignC2)).zero :=
  ⟨⟨(1 : Int), rfl⟩, fun h => by
    have h1 : (1 : Int) = 0 := congrArg Subtype.val h
    omega⟩

/-! ## Section 5: Constructive Concrete `KummerLaurentUnits n` (`Z x (Q/Z) x Q`) -/

private abbrev QRaw : Type := { p : Int × Nat // 0 < p.2 }

private def qRel (x y : QRaw) : Prop :=
  x.1.1 * (y.1.2 : Int) = y.1.1 * (x.1.2 : Int)

private abbrev QAbCarrier : Type := Quot qRel

private abbrev qZero : QAbCarrier := Quot.mk qRel ⟨(0, 1), by decide⟩
private abbrev qOne : QAbCarrier := Quot.mk qRel ⟨(1, 1), by decide⟩

private def qAdd : QAbCarrier → QAbCarrier → QAbCarrier :=
  Quot.lift
    (fun x => Quot.lift
      (fun y => Quot.mk qRel ⟨(x.1.1 * (y.1.2 : Int) + y.1.1 * (x.1.2 : Int), x.1.2 * y.1.2),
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

private def qNeg : QAbCarrier → QAbCarrier :=
  Quot.lift (fun x => Quot.mk qRel ⟨(-x.1.1, x.1.2), x.2⟩)
    (fun x1 x2 hx => Quot.sound (by
      show (-x1.1.1) * (x2.1.2 : Int) = (-x2.1.1) * (x1.1.2 : Int)
      rw [Int.neg_mul, Int.neg_mul]; exact congrArg Neg.neg hx))

private abbrev qAbGrp : AbGrp where
  Carrier := QAbCarrier
  zero := qZero
  add := qAdd
  neg := qNeg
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
            Int.mul_comm (y.1.2 : Int) (x.1.2 : Int), Int.add_assoc])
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
  neg_add := fun a =>
    Quot.inductionOn a fun x =>
      Quot.sound (by
        show ((-x.1.1) * (x.1.2 : Int) + x.1.1 * (x.1.2 : Int)) * (1 : Int) =
             (0 : Int) * ((x.1.2 * x.1.2 : Nat) : Int)
        rw [Int.neg_mul, Int.add_left_neg, Int.zero_mul, Int.zero_mul])

private theorem q_nsmul_mk (k : Nat) (x : QRaw) :
    qAbGrp.nsmul k (Quot.mk qRel x) = Quot.mk qRel ⟨((k : Int) * x.1.1, x.1.2), x.2⟩ := by
  induction k with
  | zero =>
      exact Quot.sound (by
        show (0 : Int) * (x.1.2 : Int) = ((0 : Nat) : Int) * x.1.1 * (1 : Int)
        rw [Int.zero_mul, Int.natCast_zero, Int.zero_mul, Int.zero_mul])
  | succ m ih =>
      dsimp only [AbGrp.nsmul]
      rw [ih]
      exact Quot.sound (by
        show (x.1.1 * (x.1.2 : Int) + (m : Int) * x.1.1 * (x.1.2 : Int)) * (x.1.2 : Int) =
             ((m + 1 : Nat) : Int) * x.1.1 * ((x.1.2 * x.1.2 : Nat) : Int)
        have h1 : x.1.1 * (x.1.2 : Int) + (m : Int) * x.1.1 * (x.1.2 : Int) =
                  ((m + 1 : Nat) : Int) * x.1.1 * (x.1.2 : Int) := by
          rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul, Int.add_mul, Int.add_comm]
        rw [h1, Int.natCast_mul, Int.mul_assoc])

private theorem q_eq_zero_iff (x : QRaw) : Quot.mk qRel x = qZero ↔ x.1.1 = 0 := by
  constructor
  · intro h
    let isZ : QAbCarrier → Prop := Quot.lift (fun y => y.1.1 = 0) (fun a b hab => propext (by
      have ha : (0 : Int) < (a.1.2 : Int) := by have := a.2; omega
      have hb : (0 : Int) < (b.1.2 : Int) := by have := b.2; omega
      have hab' : a.1.1 * (b.1.2 : Int) = b.1.1 * (a.1.2 : Int) := hab
      constructor
      · intro h0; rw [h0, Int.zero_mul] at hab'
        rcases Int.mul_eq_zero.mp hab'.symm with h' | h' <;> omega
      · intro h0; rw [h0, Int.zero_mul] at hab'
        rcases Int.mul_eq_zero.mp hab' with h' | h' <;> omega))
    have h0 : isZ qZero := rfl
    rw [← h] at h0
    exact h0
  · intro h0
    exact Quot.sound (by show x.1.1 * (1 : Int) = (0 : Int) * (x.1.2 : Int); rw [h0, Int.zero_mul, Int.zero_mul])

private theorem qAbGrp_div (n : Nat) (hn : 1 ≤ n) : qAbGrp.IsDivisible n := by
  intro a
  refine Quot.inductionOn a fun x => ?_
  refine ⟨Quot.mk qRel ⟨(x.1.1, n * x.1.2), Nat.mul_pos (by omega) x.2⟩, ?_⟩
  rw [q_nsmul_mk]
  exact Quot.sound (by
    show (n : Int) * x.1.1 * (x.1.2 : Int) = x.1.1 * ((n * x.1.2 : Nat) : Int)
    rw [Int.natCast_mul, Int.mul_comm (n : Int) x.1.1, Int.mul_assoc])

private theorem qAbGrp_tf (n : Nat) (hn : 1 ≤ n) : qAbGrp.IsTorsionFree n := by
  intro a ha
  refine Quot.inductionOn a (fun x hx => ?_) ha
  rw [q_nsmul_mk] at hx
  have h0 := (q_eq_zero_iff _).mp hx
  have hx0 : x.1.1 = 0 := by
    rcases Int.mul_eq_zero.mp h0 with h | h
    · omega
    · exact h
  exact (q_eq_zero_iff x).mpr hx0

/-- Quotient `Q / Z` constructed directly from `QRaw`. -/
private def qmzRel (x y : QRaw) : Prop :=
  ∃ k : Int, x.1.1 * (y.1.2 : Int) - y.1.1 * (x.1.2 : Int) = k * ((x.1.2 : Int) * (y.1.2 : Int))

private abbrev QModZ : Type := Quot qmzRel

private abbrev qmzZero : QModZ := Quot.mk qmzRel ⟨(0, 1), by decide⟩

private def qmzAdd : QModZ → QModZ → QModZ :=
  Quot.lift
    (fun x => Quot.lift
      (fun y => Quot.mk qmzRel ⟨(x.1.1 * (y.1.2 : Int) + y.1.1 * (x.1.2 : Int), x.1.2 * y.1.2),
        Nat.mul_pos x.2 y.2⟩)
      (fun y1 y2 ⟨k, hk⟩ => Quot.sound ⟨k, by
        show (x.1.1 * (y1.1.2 : Int) + y1.1.1 * (x.1.2 : Int)) * ((x.1.2 * y2.1.2 : Nat) : Int) -
             (x.1.1 * (y2.1.2 : Int) + y2.1.1 * (x.1.2 : Int)) * ((x.1.2 * y1.1.2 : Nat) : Int) =
             k * (((x.1.2 * y1.1.2 : Nat) : Int) * ((x.1.2 * y2.1.2 : Nat) : Int))
        rw [Int.natCast_mul, Int.natCast_mul, Int.add_mul, Int.add_mul]
        have h1 : x.1.1 * (y1.1.2 : Int) * ((x.1.2 : Int) * (y2.1.2 : Int)) =
                  x.1.1 * (y2.1.2 : Int) * ((x.1.2 : Int) * (y1.1.2 : Int)) := by
          rw [Int.mul_assoc, Int.mul_assoc, ← Int.mul_assoc (y1.1.2 : Int),
              Int.mul_comm (y1.1.2 : Int) (x.1.2 : Int), Int.mul_assoc (x.1.2 : Int),
              Int.mul_comm (y1.1.2 : Int) (y2.1.2 : Int), ← Int.mul_assoc (x.1.2 : Int),
              Int.mul_comm (x.1.2 : Int) (y2.1.2 : Int), Int.mul_assoc (y2.1.2 : Int)]
        have h2a : y1.1.1 * (x.1.2 : Int) * ((x.1.2 : Int) * (y2.1.2 : Int)) =
                   (y1.1.1 * (y2.1.2 : Int)) * ((x.1.2 : Int) * (x.1.2 : Int)) := by
          rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (x.1.2 : Int) (y2.1.2 : Int),
              ← Int.mul_assoc (x.1.2 : Int) (y2.1.2 : Int), Int.mul_comm (x.1.2 : Int) (y2.1.2 : Int),
              Int.mul_assoc (y2.1.2 : Int), ← Int.mul_assoc y1.1.1]
        have h2b : y2.1.1 * (x.1.2 : Int) * ((x.1.2 : Int) * (y1.1.2 : Int)) =
                   (y2.1.1 * (y1.1.2 : Int)) * ((x.1.2 : Int) * (x.1.2 : Int)) := by
          rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (x.1.2 : Int) (y1.1.2 : Int),
              ← Int.mul_assoc (x.1.2 : Int) (y1.1.2 : Int), Int.mul_comm (x.1.2 : Int) (y1.1.2 : Int),
              Int.mul_assoc (y1.1.2 : Int), ← Int.mul_assoc y2.1.1]
        have hden : ((x.1.2 : Int) * (y1.1.2 : Int)) * ((x.1.2 : Int) * (y2.1.2 : Int)) =
                    ((y1.1.2 : Int) * (y2.1.2 : Int)) * ((x.1.2 : Int) * (x.1.2 : Int)) := by
          rw [Int.mul_assoc, ← Int.mul_assoc (y1.1.2 : Int), Int.mul_comm (y1.1.2 : Int) (x.1.2 : Int),
              Int.mul_assoc (x.1.2 : Int), ← Int.mul_assoc (x.1.2 : Int), Int.mul_comm ((x.1.2 : Int) * (x.1.2 : Int))]
        rw [h1, h2a, h2b, hden, ← Int.mul_assoc k, ← hk, Int.sub_mul]
        omega⟩))
    (fun x1 x2 ⟨k, hk⟩ => funext fun q => Quot.inductionOn q fun y => Quot.sound ⟨k, by
      show (x1.1.1 * (y.1.2 : Int) + y.1.1 * (x1.1.2 : Int)) * ((x2.1.2 * y.1.2 : Nat) : Int) -
           (x2.1.1 * (y.1.2 : Int) + y.1.1 * (x2.1.2 : Int)) * ((x1.1.2 * y.1.2 : Nat) : Int) =
           k * (((x1.1.2 * y.1.2 : Nat) : Int) * ((x2.1.2 * y.1.2 : Nat) : Int))
      rw [Int.natCast_mul, Int.natCast_mul, Int.add_mul, Int.add_mul]
      have h1a : x1.1.1 * (y.1.2 : Int) * ((x2.1.2 : Int) * (y.1.2 : Int)) =
                 (x1.1.1 * (x2.1.2 : Int)) * ((y.1.2 : Int) * (y.1.2 : Int)) := by
        rw [Int.mul_assoc, ← Int.mul_assoc (y.1.2 : Int), Int.mul_comm (y.1.2 : Int) (x2.1.2 : Int),
            Int.mul_assoc (x2.1.2 : Int), ← Int.mul_assoc x1.1.1]
      have h1b : x2.1.1 * (y.1.2 : Int) * ((x1.1.2 : Int) * (y.1.2 : Int)) =
                 (x2.1.1 * (x1.1.2 : Int)) * ((y.1.2 : Int) * (y.1.2 : Int)) := by
        rw [Int.mul_assoc, ← Int.mul_assoc (y.1.2 : Int), Int.mul_comm (y.1.2 : Int) (x1.1.2 : Int),
            Int.mul_assoc (x1.1.2 : Int), ← Int.mul_assoc x2.1.1]
      have h2 : y.1.1 * (x1.1.2 : Int) * ((x2.1.2 : Int) * (y.1.2 : Int)) =
                y.1.1 * (x2.1.2 : Int) * ((x1.1.2 : Int) * (y.1.2 : Int)) := by
        rw [Int.mul_assoc, Int.mul_assoc, ← Int.mul_assoc (x1.1.2 : Int),
            Int.mul_comm (x1.1.2 : Int) (x2.1.2 : Int), Int.mul_assoc (x2.1.2 : Int)]
      have hden : ((x1.1.2 : Int) * (y.1.2 : Int)) * ((x2.1.2 : Int) * (y.1.2 : Int)) =
                  ((x1.1.2 : Int) * (x2.1.2 : Int)) * ((y.1.2 : Int) * (y.1.2 : Int)) := by
        rw [Int.mul_assoc, ← Int.mul_assoc (y.1.2 : Int), Int.mul_comm (y.1.2 : Int) (x2.1.2 : Int),
            Int.mul_assoc (x2.1.2 : Int), ← Int.mul_assoc (x1.1.2 : Int)]
      rw [h1a, h1b, h2, hden, ← Int.mul_assoc k, ← hk, Int.sub_mul]
      omega⟩)

private def qmzNeg : QModZ → QModZ :=
  Quot.lift (fun x => Quot.mk qmzRel ⟨(-x.1.1, x.1.2), x.2⟩)
    (fun x1 x2 ⟨k, hk⟩ => Quot.sound ⟨-k, by
      show (-x1.1.1) * (x2.1.2 : Int) - (-x2.1.1) * (x1.1.2 : Int) =
           (-k) * ((x1.1.2 : Int) * (x2.1.2 : Int))
      rw [Int.neg_mul, Int.neg_mul, Int.neg_mul]
      omega⟩)

private abbrev qmzAbGrp : AbGrp where
  Carrier := QModZ
  zero := qmzZero
  add := qmzAdd
  neg := qmzNeg
  add_assoc := fun a b c =>
    Quot.inductionOn a fun x => Quot.inductionOn b fun y => Quot.inductionOn c fun z =>
      Quot.sound ⟨0, by
        show ((x.1.1 * (y.1.2 : Int) + y.1.1 * (x.1.2 : Int)) * (z.1.2 : Int) +
              z.1.1 * ((x.1.2 * y.1.2 : Nat) : Int)) * ((x.1.2 * (y.1.2 * z.1.2) : Nat) : Int) -
             (x.1.1 * ((y.1.2 * z.1.2 : Nat) : Int) +
              (y.1.1 * (z.1.2 : Int) + z.1.1 * (y.1.2 : Int)) * (x.1.2 : Int)) *
             (((x.1.2 * y.1.2) * z.1.2 : Nat) : Int) =
             0 * ((((x.1.2 * y.1.2) * z.1.2 : Nat) : Int) * ((x.1.2 * (y.1.2 * z.1.2) : Nat) : Int))
        have hden : ((x.1.2 * (y.1.2 * z.1.2) : Nat) : Int) = (((x.1.2 * y.1.2) * z.1.2 : Nat) : Int) := by
          rw [Nat.mul_assoc]
        have hnum : (x.1.1 * (y.1.2 : Int) + y.1.1 * (x.1.2 : Int)) * (z.1.2 : Int) +
                    z.1.1 * ((x.1.2 * y.1.2 : Nat) : Int) =
                    x.1.1 * ((y.1.2 * z.1.2 : Nat) : Int) +
                    (y.1.1 * (z.1.2 : Int) + z.1.1 * (y.1.2 : Int)) * (x.1.2 : Int) := by
          rw [Int.natCast_mul, Int.natCast_mul, Int.add_mul, Int.add_mul,
              Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc,
              Int.mul_comm (z.1.2 : Int) (x.1.2 : Int), ← Int.mul_assoc (y.1.1),
              Int.mul_assoc (y.1.1), Int.mul_comm (x.1.2 : Int) (z.1.2 : Int),
              Int.mul_comm (y.1.2 : Int) (x.1.2 : Int), Int.add_assoc]
        rw [hden, hnum, Int.zero_mul]; omega⟩
  add_comm := fun a b =>
    Quot.inductionOn a fun x => Quot.inductionOn b fun y =>
      Quot.sound ⟨0, by
        show (x.1.1 * (y.1.2 : Int) + y.1.1 * (x.1.2 : Int)) * ((y.1.2 * x.1.2 : Nat) : Int) -
             (y.1.1 * (x.1.2 : Int) + x.1.1 * (y.1.2 : Int)) * ((x.1.2 * y.1.2 : Nat) : Int) =
             0 * (((x.1.2 * y.1.2 : Nat) : Int) * ((y.1.2 * x.1.2 : Nat) : Int))
        rw [Int.add_comm (x.1.1 * (y.1.2 : Int)), Nat.mul_comm x.1.2 y.1.2, Int.zero_mul]; omega⟩
  zero_add := fun a =>
    Quot.inductionOn a fun x =>
      Quot.sound ⟨0, by
        show ((0 : Int) * (x.1.2 : Int) + x.1.1 * (1 : Int)) * (x.1.2 : Int) -
             x.1.1 * ((1 * x.1.2 : Nat) : Int) =
             0 * (((1 * x.1.2 : Nat) : Int) * (x.1.2 : Int))
        rw [Int.zero_mul, Int.zero_add, Int.mul_one, Nat.one_mul, Int.zero_mul]; omega⟩
  neg_add := fun a =>
    Quot.inductionOn a fun x =>
      Quot.sound ⟨0, by
        show ((-x.1.1) * (x.1.2 : Int) + x.1.1 * (x.1.2 : Int)) * (1 : Int) -
             (0 : Int) * ((x.1.2 * x.1.2 : Nat) : Int) =
             0 * (((x.1.2 * x.1.2 : Nat) : Int) * (1 : Int))
        rw [Int.neg_mul, Int.add_left_neg, Int.zero_mul, Int.zero_mul, Int.zero_mul]; omega⟩

private theorem qmz_nsmul_mk (k : Nat) (x : QRaw) :
    qmzAbGrp.nsmul k (Quot.mk qmzRel x) = Quot.mk qmzRel ⟨((k : Int) * x.1.1, x.1.2), x.2⟩ := by
  induction k with
  | zero =>
      exact Quot.sound ⟨0, by
        show (0 : Int) * (x.1.2 : Int) - ((0 : Nat) : Int) * x.1.1 * (1 : Int) = 0 * ((1 : Int) * (x.1.2 : Int))
        rw [Int.natCast_zero, Int.zero_mul, Int.zero_mul, Int.zero_mul, Int.zero_mul]; omega⟩
  | succ m ih =>
      dsimp only [AbGrp.nsmul]
      rw [ih]
      exact Quot.sound ⟨0, by
        show (x.1.1 * (x.1.2 : Int) + (m : Int) * x.1.1 * (x.1.2 : Int)) * (x.1.2 : Int) -
             ((m + 1 : Nat) : Int) * x.1.1 * ((x.1.2 * x.1.2 : Nat) : Int) =
             0 * (((x.1.2 * x.1.2 : Nat) : Int) * (x.1.2 : Int))
        have h1 : x.1.1 * (x.1.2 : Int) + (m : Int) * x.1.1 * (x.1.2 : Int) =
                  ((m + 1 : Nat) : Int) * x.1.1 * (x.1.2 : Int) := by
          rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul, Int.add_mul, Int.add_comm]
        rw [h1, Int.natCast_mul, Int.mul_assoc, Int.zero_mul]; omega⟩

private theorem qmz_zsmul_mk (z : Int) (x : QRaw) :
    qmzAbGrp.zsmul z (Quot.mk qmzRel x) = Quot.mk qmzRel ⟨(z * x.1.1, x.1.2), x.2⟩ := by
  cases z with
  | ofNat k => exact qmz_nsmul_mk k x
  | negSucc k =>
      dsimp only [AbGrp.zsmul]
      rw [qmz_nsmul_mk]
      exact Quot.sound ⟨0, by
        show (-(((k + 1 : Nat) : Int) * x.1.1)) * (x.1.2 : Int) -
             (Int.negSucc k * x.1.1) * (x.1.2 : Int) =
             0 * ((x.1.2 : Int) * (x.1.2 : Int))
        have h : Int.negSucc k = -((k + 1 : Nat) : Int) := by omega
        rw [h, Int.neg_mul, Int.neg_mul, Int.neg_mul, Int.sub_self, Int.zero_mul]⟩

private theorem qmz_eq_zero_iff (x : QRaw) :
    Quot.mk qmzRel x = qmzZero ↔ ∃ k : Int, x.1.1 = k * (x.1.2 : Int) := by
  constructor
  · intro h
    let isInt : QModZ → Prop := Quot.lift (fun y => ∃ k : Int, y.1.1 = k * (y.1.2 : Int))
      (fun a b ⟨m, hm⟩ => propext (by
        have ha : (0 : Int) < (a.1.2 : Int) := by have := a.2; omega
        have hb : (0 : Int) < (b.1.2 : Int) := by have := b.2; omega
        constructor
        · rintro ⟨k, hk⟩
          refine ⟨k - m, ?_⟩
          have h1 : (b.1.1 - (k - m) * (b.1.2 : Int)) * (a.1.2 : Int) = 0 := by
            rw [hk] at hm
            rw [Int.sub_mul, Int.sub_mul, Int.sub_mul, Int.mul_assoc k, Int.mul_comm (b.1.2 : Int) (a.1.2 : Int),
                Int.mul_assoc m, Int.mul_comm (b.1.2 : Int) (a.1.2 : Int)]
            rw [Int.mul_assoc k] at hm
            omega
          rcases Int.mul_eq_zero.mp h1 with h2 | h2
          · omega
          · omega
        · rintro ⟨k, hk⟩
          refine ⟨k + m, ?_⟩
          have h1 : (a.1.1 - (k + m) * (a.1.2 : Int)) * (b.1.2 : Int) = 0 := by
            rw [hk] at hm
            rw [Int.sub_mul, Int.add_mul, Int.add_mul, Int.mul_assoc (k : Int), Int.mul_assoc (m : Int)]
            rw [Int.mul_assoc (k : Int), Int.mul_comm (b.1.2 : Int) (a.1.2 : Int)] at hm
            omega
          rcases Int.mul_eq_zero.mp h1 with h2 | h2
          · omega
          · omega))
    have h0 : isInt qmzZero := ⟨0, by decide⟩
    rw [← h] at h0
    exact h0
  · rintro ⟨k, hk⟩
    exact Quot.sound ⟨k, by
      show x.1.1 * (1 : Int) - (0 : Int) * (x.1.2 : Int) = k * ((x.1.2 : Int) * (1 : Int))
      rw [hk, Int.mul_one, Int.mul_one, Int.zero_mul]; omega⟩

private theorem qmzAbGrp_div (n : Nat) (hn : 1 ≤ n) : qmzAbGrp.IsDivisible n := by
  intro a
  refine Quot.inductionOn a fun x => ?_
  refine ⟨Quot.mk qmzRel ⟨(x.1.1, n * x.1.2), Nat.mul_pos (by omega) x.2⟩, ?_⟩
  rw [qmz_nsmul_mk]
  exact Quot.sound ⟨0, by
    show (n : Int) * x.1.1 * (x.1.2 : Int) - x.1.1 * ((n * x.1.2 : Nat) : Int) =
         0 * (((n * x.1.2 : Nat) : Int) * (x.1.2 : Int))
    rw [Int.natCast_mul, Int.mul_comm (n : Int) x.1.1, Int.mul_assoc, Int.sub_self, Int.zero_mul]⟩

private abbrev concreteP (n : Nat) (flipP : Bool) (hflip : flipP = true → n = 2) : CyclicModule n where
  ab := qAbGrp
  act := fun p => if flipP then qAbGrp.neg p else p
  act_add := fun x y => by
    cases flipP
    · rfl
    · exact ab_neg_add_dist qAbGrp x y
  act_pow_n := fun x => by
    cases hf : flipP
    · have hiter : ∀ k : Nat, iterFun (fun p => if false then qAbGrp.neg p else p) k x = x := by
        intro k; induction k with | zero => rfl | succ m ih => exact ih
      exact hiter n
    · have hn2 := hflip hf
      subst hn2
      exact ab_neg_neg qAbGrp x

private def concreteM (n : Nat) (hn : 1 ≤ n) (flipP : Bool) (hflip : flipP = true → n = 2) :
    CyclicModule n where
  ab :=
    { Carrier := Int × QModZ × QAbCarrier
      zero := (0, qmzZero, qZero)
      add := fun x y => (x.1 + y.1, qmzAdd x.2.1 y.2.1, qAdd x.2.2 y.2.2)
      neg := fun x => (-x.1, qmzNeg x.2.1, qNeg x.2.2)
      add_assoc := fun a b c => Prod.ext (Int.add_assoc a.1 b.1 c.1)
        (Prod.ext (qmzAbGrp.add_assoc a.2.1 b.2.1 c.2.1) (qAbGrp.add_assoc a.2.2 b.2.2 c.2.2))
      add_comm := fun a b => Prod.ext (Int.add_comm a.1 b.1)
        (Prod.ext (qmzAbGrp.add_comm a.2.1 b.2.1) (qAbGrp.add_comm a.2.2 b.2.2))
      zero_add := fun a => Prod.ext (Int.zero_add a.1)
        (Prod.ext (qmzAbGrp.zero_add a.2.1) (qAbGrp.zero_add a.2.2))
      neg_add := fun a => Prod.ext (Int.add_left_neg a.1)
        (Prod.ext (qmzAbGrp.neg_add a.2.1) (qAbGrp.neg_add a.2.2)) }
  act := fun x =>
    (x.1,
     qmzAdd x.2.1 (qmzAbGrp.zsmul x.1 (Quot.mk qmzRel ⟨(1, n), by omega⟩)),
     (concreteP n flipP hflip).act x.2.2)
  act_add := fun x y => by
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · change qmzAbGrp.add (qmzAbGrp.add x.2.1 y.2.1)
                            (qmzAbGrp.zsmul (x.1 + y.1) _) =
               qmzAbGrp.add (qmzAbGrp.add x.2.1 (qmzAbGrp.zsmul x.1 _))
                            (qmzAbGrp.add y.2.1 (qmzAbGrp.zsmul y.1 _))
        rw [ab_zsmul_add_int, ab_add4]
      · exact (concreteP n flipP hflip).act_add x.2.2 y.2.2
  act_pow_n := fun x => by
    let zeta : QModZ := Quot.mk qmzRel ⟨(1, n), by omega⟩
    let step : Int × QModZ × QAbCarrier → Int × QModZ × QAbCarrier :=
      fun y => (y.1, qmzAdd y.2.1 (qmzAbGrp.zsmul y.1 zeta), (concreteP n flipP hflip).act y.2.2)
    have hiter : ∀ k : Nat, iterFun step k x =
        (x.1,
         qmzAbGrp.add x.2.1 (qmzAbGrp.nsmul k (qmzAbGrp.zsmul x.1 zeta)),
         iterFun (concreteP n flipP hflip).act k x.2.2) := by
      intro k
      induction k with
      | zero =>
          exact Prod.ext rfl (Prod.ext (ab_add_zero qmzAbGrp x.2.1).symm rfl)
      | succ m ih =>
          dsimp only [iterFun]
          rw [ih]
          apply Prod.ext
          · rfl
          · apply Prod.ext
            · change qmzAbGrp.add (qmzAbGrp.add x.2.1 (qmzAbGrp.nsmul m (qmzAbGrp.zsmul x.1 zeta)))
                                  (qmzAbGrp.zsmul x.1 zeta) =
                     qmzAbGrp.add x.2.1 (qmzAbGrp.add (qmzAbGrp.zsmul x.1 zeta)
                                                      (qmzAbGrp.nsmul m (qmzAbGrp.zsmul x.1 zeta)))
              rw [qmzAbGrp.add_assoc, qmzAbGrp.add_comm (qmzAbGrp.nsmul m _)]
            · rfl
    change iterFun step n x = x
    rw [hiter n]
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · have hnz : qmzAbGrp.nsmul n (qmzAbGrp.zsmul x.1 zeta) = qmzZero := by
          rw [← ab_zsmul_mul_nat, qmz_zsmul_mk]
          apply (qmz_eq_zero_iff _).mpr
          exact ⟨x.1, by rw [Int.mul_one, Int.mul_comm]⟩
        change qmzAbGrp.add x.2.1 (qmzAbGrp.nsmul n (qmzAbGrp.zsmul x.1 zeta)) = x.2.1
        rw [hnz]; exact ab_add_zero qmzAbGrp x.2.1
      · exact (concreteP n flipP hflip).act_pow_n x.2.2

private def concreteKummerUnits (n : Nat) (hn : 1 ≤ n) (flipP : Bool) (hflip : flipP = true → n = 2) :
    KummerLaurentUnits n where
  M := concreteM n hn flipP hflip
  AUnits := qmzAbGrp
  P := concreteP n flipP hflip
  inclA :=
    { toFun := fun a => (0, a, qZero)
      map_add := fun a b => Prod.ext rfl (Prod.ext rfl (qAbGrp.zero_add qZero).symm) }
  inclP :=
    { toFun := fun p => (0, qmzZero, p)
      map_add := fun p q => Prod.ext rfl (Prod.ext (qmzAbGrp.zero_add qmzZero).symm rfl) }
  inclA_act := fun a => by
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · exact ab_add_zero qmzAbGrp a
      · exact cm_act_zero (concreteP n flipP hflip)
  inclP_act := fun p => by
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · exact qmzAbGrp.zero_add qmzZero
      · rfl
  u := (1, qmzZero, qZero)
  zeta := Quot.mk qmzRel ⟨(1, n), by omega⟩
  zeta_order := fun k => by
    rw [qmz_zsmul_mk, qmz_eq_zero_iff]
    constructor
    · rintro ⟨q, hq⟩
      exact ⟨q, by dsimp only at hq; rw [Int.mul_one] at hq; rw [hq, Int.mul_comm]⟩
    · rintro ⟨q, hq⟩
      exact ⟨q, by rw [Int.mul_one, hq, Int.mul_comm]⟩
  act_u := by
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · change qmzAbGrp.add qmzAbGrp.zero (qmzAbGrp.add (Quot.mk qmzRel ⟨(1, n), by omega⟩) qmzAbGrp.zero) =
               qmzAbGrp.add qmzAbGrp.zero (Quot.mk qmzRel ⟨(1, n), by omega⟩)
        rw [ab_add_zero]
      · change (concreteP n flipP hflip).act (concreteP n flipP hflip).ab.zero = qAbGrp.add qAbGrp.zero qAbGrp.zero
        rw [cm_act_zero, qAbGrp.zero_add]
  AUnits_div := qmzAbGrp_div n hn
  AUnits_ntors := fun a ha => by
    refine Quot.inductionOn a (fun x hx => ?_) ha
    rw [qmz_nsmul_mk] at hx
    rcases (qmz_eq_zero_iff _).mp hx with ⟨r, hr⟩
    refine ⟨r, ?_⟩
    rw [qmz_zsmul_mk]
    exact Quot.sound ⟨0, by
      show x.1.1 * (n : Int) - (r * 1) * (x.1.2 : Int) = 0 * ((x.1.2 : Int) * (n : Int))
      dsimp only at hr
      rw [Int.mul_one, Int.mul_comm x.1.1 (n : Int), hr, Int.sub_self, Int.zero_mul]⟩
  P_div := qAbGrp_div n hn
  P_tf := qAbGrp_tf n hn
  decomp := fun ⟨m, a, p⟩ => by
    have hzu : (concreteM n hn flipP hflip).ab.zsmul m (1, qmzZero, qZero) = (m, qmzZero, qZero) := by
      have hnu : ∀ k : Nat, (concreteM n hn flipP hflip).ab.nsmul k (1, qmzZero, qZero) =
          ((k : Int), qmzZero, qZero) := by
        intro k
        induction k with
        | zero => rfl
        | succ j ih =>
            dsimp only [AbGrp.nsmul]
            rw [ih]
            apply Prod.ext
            · show 1 + (j : Int) = ((j + 1 : Nat) : Int); omega
            · exact Prod.ext (qmzAbGrp.zero_add qmzZero) (qAbGrp.zero_add qZero)
      cases m with
      | ofNat k => exact hnu k
      | negSucc k =>
          dsimp only [AbGrp.zsmul]
          rw [hnu (k + 1)]
          apply Prod.ext
          · show -((k + 1 : Nat) : Int) = Int.negSucc k; omega
          · exact Prod.ext (ab_neg_zero qmzAbGrp) (ab_neg_zero qAbGrp)
    refine ⟨m, a, p, ?_⟩
    rw [hzu]
    apply Prod.ext
    · show m = m + (0 + 0); omega
    · exact Prod.ext
        (by show a = qmzAbGrp.add qmzAbGrp.zero (qmzAbGrp.add a qmzAbGrp.zero); rw [qmzAbGrp.zero_add, ab_add_zero])
        (by show p = qAbGrp.add qAbGrp.zero (qAbGrp.add qAbGrp.zero p); rw [qAbGrp.zero_add, qAbGrp.zero_add])
  decomp_unique := fun m1 m2 a1 a2 p1 p2 heq => by
    have hzu : ∀ m : Int, (concreteM n hn flipP hflip).ab.zsmul m (1, qmzZero, qZero) = (m, qmzZero, qZero) := by
      intro m
      have hnu : ∀ k : Nat, (concreteM n hn flipP hflip).ab.nsmul k (1, qmzZero, qZero) =
          ((k : Int), qmzZero, qZero) := by
        intro k
        induction k with
        | zero => rfl
        | succ j ih =>
            dsimp only [AbGrp.nsmul]
            rw [ih]
            apply Prod.ext
            · show 1 + (j : Int) = ((j + 1 : Nat) : Int); omega
            · exact Prod.ext (qmzAbGrp.zero_add qmzZero) (qAbGrp.zero_add qZero)
      cases m with
      | ofNat k => exact hnu k
      | negSucc k =>
          dsimp only [AbGrp.zsmul]
          rw [hnu (k + 1)]
          apply Prod.ext
          · show -((k + 1 : Nat) : Int) = Int.negSucc k; omega
          · exact Prod.ext (ab_neg_zero qmzAbGrp) (ab_neg_zero qAbGrp)
    rw [hzu m1, hzu m2] at heq
    have h1 : m1 + (0 + 0) = m2 + (0 + 0) := congrArg Prod.fst heq
    have h2 : qmzAbGrp.add qmzAbGrp.zero (qmzAbGrp.add a1 qmzAbGrp.zero) =
              qmzAbGrp.add qmzAbGrp.zero (qmzAbGrp.add a2 qmzAbGrp.zero) := congrArg (fun t => t.2.1) heq
    have h3 : qAbGrp.add qAbGrp.zero (qAbGrp.add qAbGrp.zero p1) =
              qAbGrp.add qAbGrp.zero (qAbGrp.add qAbGrp.zero p2) := congrArg (fun t => t.2.2) heq
    rw [qmzAbGrp.zero_add, ab_add_zero, qmzAbGrp.zero_add, ab_add_zero] at h2
    rw [qAbGrp.zero_add, qAbGrp.zero_add, qAbGrp.zero_add, qAbGrp.zero_add] at h3
    exact ⟨by omega, h2, h3⟩

private theorem part5_nonempty (n : Nat) (hn : 1 ≤ n) : Nonempty (KummerLaurentUnits n) :=
  ⟨concreteKummerUnits n hn false (fun h => nomatch h)⟩

private theorem part5_nontrivial_P :
    ∃ K : KummerLaurentUnits 2, ∃ p : K.P.ab.Carrier, K.P.act p ≠ p := by
  refine ⟨concreteKummerUnits 2 (by decide) true (fun _ => rfl), qOne, fun h => ?_⟩
  have h0 : qAbGrp.add qOne qOne = qZero := by
    have h1 := congrArg (fun t => qAbGrp.add t qOne) h
    change qAbGrp.add (qAbGrp.neg qOne) qOne = qAbGrp.add qOne qOne at h1
    rw [qAbGrp.neg_add] at h1
    exact h1.symm
  have h2 : qAbGrp.nsmul 2 qOne = qZero :=
    (congrArg (qAdd qOne) (ab_add_zero qAbGrp qOne)).trans h0
  have h1z : qOne = qZero := qAbGrp_tf 2 (by decide) qOne h2
  have h10 : (1 : Int) = 0 := (q_eq_zero_iff ⟨(1, 1), by decide⟩).mp h1z
  omega

end OMA.P_mo_282163

theorem OMA.solution : type_of% @OMA.S_mo_282163.main :=
  ⟨OMA.P_mo_282163.part1_cyclic_basics,
   OMA.P_mo_282163.part2_kummer_cohomology,
   OMA.P_mo_282163.part3_split_torus,
   OMA.P_mo_282163.part3_anisotropic_norm1,
   OMA.P_mo_282163.part4_hs_reduction,
   OMA.P_mo_282163.part4_pic_trivial_action_nontrivial,
   OMA.P_mo_282163.part4_pic_sign_twist_vanishes,
   OMA.P_mo_282163.part4_pic_sign_twist_nontrivial,
   OMA.P_mo_282163.part5_nonempty,
   OMA.P_mo_282163.part5_nontrivial_P⟩
