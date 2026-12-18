import OMAStatements.S_mo_463204

/-!
# Proof of MathOverflow 463204: Representing odd multiples of integral homology classes by embedded submanifolds

This file provides a complete, constructive (zero `Classical.choice`) first-principles proof of
`OMA.S_mo_463204.main`:
1. Universal Wu–Thom computation `Sq⁴(Sq² U) = (w₂³ + w₃²) U` and vanishing `Θ(U) = 0` in any
   `GradedF2SteenrodAlg` carrying `WuThomMSO3` data.
2. Parity invariance of `red₂(ν • c)` and `Θ(red₂(ν • c))` for odd vs even integers `ν`.
3. Naturality of `Θ` under `SteenrodHom` and the universal obstruction to odd-multiple
   codimension-3 smooth submanifold realization.
4. Generic finite-basis graded `𝔽₂`-Steenrod algebra constructor (`mkFinSteenrodAlg`) and
   explicit non-vacuity / refutation witnesses `kz3Alg` (`𝔽₂[x₃, x₅, x₉]≤₁₅`) and `mso3Alg`
   (`(𝔽₂[w₂, w₃, U]/(U² - w₃ U))≤₆`).
-/

namespace OMA.P_mo_463204

open OMA.S_mo_463204

/-! ### Part 1: Universal Wu–Thom Computation & Vanishing of `Θ(U)` on `MSO(3)` -/

private theorem add_zero (A : GradedF2SteenrodAlg) (x : A.Carrier) :
    A.add x A.zero = x := by
  rw [A.add_comm, A.zero_add]

private theorem zero_mul (A : GradedF2SteenrodAlg) (x : A.Carrier) :
    A.mul A.zero x = A.zero := by
  rw [A.mul_comm, A.mul_zero]

private theorem right_distrib (A : GradedF2SteenrodAlg) (x y z : A.Carrier) :
    A.mul (A.add x y) z = A.add (A.mul x z) (A.mul y z) := by
  rw [A.mul_comm, A.left_distrib, A.mul_comm z x, A.mul_comm z y]

private theorem Sq_zero_elem (A : GradedF2SteenrodAlg) (k : Nat) :
    A.Sq k A.zero = A.zero := by
  have h1 : A.Sq k (A.add A.zero A.zero) = A.add (A.Sq k A.zero) (A.Sq k A.zero) :=
    A.Sq_add k A.zero A.zero
  rw [A.zero_add, A.add_self] at h1
  exact h1

private theorem mul_self_U (A : GradedF2SteenrodAlg) (W : WuThomMSO3 A) :
    A.mul W.U W.U = A.mul W.w3 W.U :=
  (A.Sq_top W.U_deg).symm.trans W.Sq3_U

private theorem powA_U_succ (A : GradedF2SteenrodAlg) (W : WuThomMSO3 A) :
    ∀ n : Nat, powA A W.U (n + 2) = A.mul (powA A W.w3 (n + 1)) W.U
  | 0 => by
    dsimp [powA]
    exact mul_self_U A W
  | n + 1 => by
    change A.mul (powA A W.U (n + 2)) W.U = A.mul (A.mul (powA A W.w3 (n + 1)) W.w3) W.U
    rw [powA_U_succ A W n, A.mul_assoc, mul_self_U A W, A.mul_assoc]

private theorem part1_wu_thom_vanishing (A : GradedF2SteenrodAlg) (W : WuThomMSO3 A) :
    A.Sq 4 (A.Sq 2 W.U) = A.mul (A.add (powA A W.w2 3) (powA A W.w3 2)) W.U ∧
    thomObstruction A W.U = A.zero := by
  have hSq2w2 : A.Sq 2 W.w2 = A.mul W.w2 W.w2 := A.Sq_top W.w2_deg
  have hSq3w2 : A.Sq 3 W.w2 = A.zero := A.Sq_gt W.w2_deg (by decide)
  have hSq4w2 : A.Sq 4 W.w2 = A.zero := A.Sq_gt W.w2_deg (by decide)
  have hSq4U : A.Sq 4 W.U = A.zero := A.Sq_gt W.U_deg (by decide)
  have hSq4Sq2 :
      A.Sq 4 (A.Sq 2 W.U) = A.mul (A.add (powA A W.w2 3) (powA A W.w3 2)) W.U := by
    rw [W.Sq2_U, A.Sq_mul W.w2_deg W.U_deg]
    dsimp only [f2Sum]
    rw [A.Sq_zero, A.Sq_zero, hSq4U, W.Sq1_w2, W.Sq3_U, hSq2w2, W.Sq2_U,
        hSq3w2, W.Sq1_U, hSq4w2]
    rw [A.mul_zero, zero_mul, zero_mul, A.zero_add, A.zero_add, add_zero, add_zero]
    rw [A.add_comm, right_distrib]
    dsimp only [powA]
    rw [A.mul_assoc (A.mul W.w2 W.w2) W.w2 W.U, A.mul_assoc W.w3 W.w3 W.U]
  refine ⟨hSq4Sq2, ?_⟩
  unfold thomObstruction
  rw [hSq4Sq2, W.Sq2_U]
  have hU5 : powA A W.U 5 = A.mul (powA A W.w3 4) W.U := powA_U_succ A W 3
  have hU2 : powA A W.U 2 = A.mul W.w3 W.U := powA_U_succ A W 0
  have hU3 : powA A W.U 3 = A.mul (powA A W.w3 2) W.U := powA_U_succ A W 1
  have hU2_mul_U : ∀ c : A.Carrier,
      A.mul (powA A W.U 2) (A.mul c W.U) = A.mul (A.mul c (powA A W.w3 2)) W.U := by
    intro c
    rw [hU2, A.mul_assoc, A.mul_comm W.U (A.mul c W.U), A.mul_assoc, mul_self_U A W]
    dsimp only [powA]
    rw [A.mul_comm W.w3 (A.mul c (A.mul W.w3 W.U)), A.mul_assoc, A.mul_assoc,
        A.mul_comm W.U W.w3, ← A.mul_assoc W.w3 W.w3 W.U, ← A.mul_assoc c (A.mul W.w3 W.w3) W.U]
  have hTerm2 :
      A.mul (powA A W.U 2) (A.mul (A.add (powA A W.w2 3) (powA A W.w3 2)) W.U) =
      A.add (A.mul (A.mul (powA A W.w2 3) (powA A W.w3 2)) W.U)
            (A.mul (powA A W.w3 4) W.U) := by
    rw [hU2_mul_U, right_distrib, right_distrib]
    have hw34 : A.mul (powA A W.w3 2) (powA A W.w3 2) = powA A W.w3 4 := by
      dsimp only [powA]
      rw [← A.mul_assoc]
    rw [hw34]
  have hTerm3 :
      powA A (A.mul W.w2 W.U) 3 =
      A.mul (A.mul (powA A W.w2 3) (powA A W.w3 2)) W.U := by
    have hmul4 : ∀ a b c d : A.Carrier,
        A.mul (A.mul a b) (A.mul c d) = A.mul (A.mul a c) (A.mul b d) := by
      intro a b c d
      rw [A.mul_assoc a b (A.mul c d), ← A.mul_assoc b c d, A.mul_comm b c,
          A.mul_assoc c b d, ← A.mul_assoc a c (A.mul b d)]
    have h1 : powA A (A.mul W.w2 W.U) 3 = A.mul (powA A W.w2 3) (powA A W.U 3) := by
      dsimp only [powA]
      rw [hmul4 W.w2 W.U W.w2 W.U, hmul4 (A.mul W.w2 W.w2) (A.mul W.U W.U) W.w2 W.U]
    rw [h1, hU3, ← A.mul_assoc]
  rw [hU5, hTerm2, hTerm3]
  let X := A.mul (powA A W.w3 4) W.U
  let Y := A.mul (A.mul (powA A W.w2 3) (powA A W.w3 2)) W.U
  change A.add (A.add X (A.add Y X)) Y = A.zero
  rw [A.add_comm Y X, ← A.add_assoc X X Y, A.add_self, A.zero_add, A.add_self]

/-! ### Part 2: Parity Invariance of `red₂` and `Θ` -/

private theorem red2_nsmul (G : AbGrp) (A : GradedF2SteenrodAlg)
    (R : Mod2Reduction G A 3) (c : G.Carrier) :
    ∀ n : Nat, R.red2 (nsmul G n c) = if n % 2 = 0 then A.zero else R.red2 c
  | 0 => by
    dsimp [nsmul]
    exact R.map_zero
  | n + 1 => by
    dsimp [nsmul]
    rw [R.map_add, red2_nsmul G A R c n]
    if h : n % 2 = 0 then
      have h1 : ¬ ((n + 1) % 2 = 0) := by omega
      rw [if_pos h, if_neg h1, A.zero_add]
    else
      have h1 : (n + 1) % 2 = 0 := by omega
      rw [if_neg h, if_pos h1, A.add_self]

private theorem thomObstruction_zero (A : GradedF2SteenrodAlg) :
    thomObstruction A A.zero = A.zero := by
  unfold thomObstruction
  dsimp only [powA]
  simp only [Sq_zero_elem, A.mul_zero, A.zero_add]

private theorem part2_parity_invariance (G : AbGrp) (A : GradedF2SteenrodAlg)
    (R : Mod2Reduction G A 3) (c : G.Carrier) (ν : Int) :
    (ν % 2 ≠ 0 →
      R.red2 (zsmul G ν c) = R.red2 c ∧
      thomObstruction A (R.red2 (zsmul G ν c)) = thomObstruction A (R.red2 c)) ∧
    (ν % 2 = 0 →
      R.red2 (zsmul G ν c) = A.zero ∧
      thomObstruction A (R.red2 (zsmul G ν c)) = A.zero) := by
  have hred : R.red2 (zsmul G ν c) = if ν % 2 = 0 then A.zero else R.red2 c := by
    cases ν with
    | ofNat n =>
      dsimp only [zsmul]
      rw [red2_nsmul G A R c n]
      have hmod : (Int.ofNat n) % 2 = Int.ofNat (n % 2) := rfl
      if h : n % 2 = 0 then
        have hi : (Int.ofNat n) % 2 = 0 := by rw [hmod, h]; rfl
        rw [if_pos h, if_pos hi]
      else
        have hi : ¬ ((Int.ofNat n) % 2 = 0) := by
          intro h0; rw [hmod] at h0
          have h1 : n % 2 = 0 := Int.ofNat.inj h0
          exact h h1
        rw [if_neg h, if_neg hi]
    | negSucc n =>
      dsimp only [zsmul]
      rw [R.map_neg, red2_nsmul G A R c (n + 1)]
      if h : (n + 1) % 2 = 0 then
        have hi : (Int.negSucc n) % 2 = 0 := by omega
        rw [if_pos h, if_pos hi]
      else
        have hi : ¬ ((Int.negSucc n) % 2 = 0) := by omega
        rw [if_neg h, if_neg hi]
  constructor
  · intro hodd
    have h1 : R.red2 (zsmul G ν c) = R.red2 c := by rw [hred, if_neg hodd]
    exact ⟨h1, by rw [h1]⟩
  · intro heven
    have h1 : R.red2 (zsmul G ν c) = A.zero := by rw [hred, if_pos heven]
    exact ⟨h1, by rw [h1, thomObstruction_zero]⟩

/-! ### Part 3: Naturality & Universal Obstruction Theorem -/

private theorem map_powA {A B : GradedF2SteenrodAlg} (f : SteenrodHom A B) (x : A.Carrier) :
    ∀ n : Nat, f.toFun (powA A x n) = powA B (f.toFun x) n
  | 0 => f.map_zero
  | 1 => rfl
  | n + 2 => by
    dsimp only [powA]
    rw [f.map_mul, map_powA f x (n + 1)]

private theorem map_thomObstruction {A B : GradedF2SteenrodAlg}
    (f : SteenrodHom A B) (x : A.Carrier) :
    f.toFun (thomObstruction A x) = thomObstruction B (f.toFun x) := by
  unfold thomObstruction
  rw [f.map_add, f.map_add, map_powA, f.map_mul, map_powA, f.map_Sq, f.map_Sq,
      map_powA, f.map_Sq]

private theorem part3_obstruction (G : AbGrp) (A : GradedF2SteenrodAlg)
    (R : Mod2Reduction G A 3) (c : G.Carrier)
    (hne : thomObstruction A (R.red2 c) ≠ A.zero)
    (ν : Int) (hodd : ν % 2 ≠ 0) :
    ¬ AdmitsCodim3Lift G A R (zsmul G ν c) := by
  rintro ⟨M, W, f, hf⟩
  have h1 : thomObstruction A (R.red2 c) = thomObstruction A (R.red2 (zsmul G ν c)) :=
    ((part2_parity_invariance G A R c ν).1 hodd).2.symm
  have h2 : thomObstruction A (R.red2 (zsmul G ν c)) = A.zero := by
    rw [← hf, ← map_thomObstruction f W.U, (part1_wu_thom_vanishing M W).2, f.map_zero]
  exact hne (h1.trans h2)

/-! ### Part 4: Generic Finite-Basis Graded `𝔽₂`-Steenrod Algebras & Concrete Witnesses -/

private abbrev VecF2 (N : Nat) : Type := Fin N → Bool

private def vecZero {N : Nat} : VecF2 N := fun _ => false

private def vecAdd {N : Nat} (u v : VecF2 N) : VecF2 N := fun i => xor (u i) (v i)

private def vecBasis {N : Nat} (i : Fin N) : VecF2 N := fun j => decide (i = j)

private theorem vecAdd_assoc {N : Nat} (u v w : VecF2 N) :
    vecAdd (vecAdd u v) w = vecAdd u (vecAdd v w) := by
  funext i; dsimp [vecAdd]; cases u i <;> cases v i <;> cases w i <;> rfl

private theorem vecAdd_comm {N : Nat} (u v : VecF2 N) :
    vecAdd u v = vecAdd v u := by
  funext i; dsimp [vecAdd]; cases u i <;> cases v i <;> rfl

private theorem vecZero_add {N : Nat} (u : VecF2 N) :
    vecAdd vecZero u = u := by
  funext i; dsimp [vecAdd, vecZero]; cases u i <;> rfl

private theorem vecAdd_zero {N : Nat} (u : VecF2 N) :
    vecAdd u vecZero = u := by
  rw [vecAdd_comm, vecZero_add]

private theorem vecAdd_self {N : Nat} (u : VecF2 N) :
    vecAdd u u = vecZero := by
  funext i; dsimp [vecAdd, vecZero]; cases u i <;> rfl

private def finFoldXor : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, f => xor (finFoldXor n (fun i => f i.castSucc)) (f ⟨n, Nat.lt_succ_self n⟩)

private theorem finFoldXor_false : ∀ (n : Nat), finFoldXor n (fun _ => false) = false
  | 0 => rfl
  | n + 1 => by
    dsimp [finFoldXor]
    rw [finFoldXor_false n]
    rfl

private theorem finFoldXor_xor :
    ∀ (n : Nat) (f g : Fin n → Bool),
      finFoldXor n (fun i => xor (f i) (g i)) = xor (finFoldXor n f) (finFoldXor n g)
  | 0, _, _ => rfl
  | n + 1, f, g => by
    dsimp [finFoldXor]
    rw [finFoldXor_xor n (fun i => f i.castSucc) (fun i => g i.castSucc)]
    cases finFoldXor n (fun i => f i.castSucc) <;>
    cases finFoldXor n (fun i => g i.castSucc) <;>
    cases f ⟨n, Nat.lt_succ_self n⟩ <;>
    cases g ⟨n, Nat.lt_succ_self n⟩ <;> rfl

private theorem finFoldXor_swap :
    ∀ (m n : Nat) (f : Fin m → Fin n → Bool),
      finFoldXor m (fun i => finFoldXor n (fun j => f i j)) =
      finFoldXor n (fun j => finFoldXor m (fun i => f i j))
  | 0, n, _ => (finFoldXor_false n).symm
  | m + 1, n, f => by
    dsimp [finFoldXor]
    rw [finFoldXor_swap m n (fun i j => f i.castSucc j)]
    exact (finFoldXor_xor n _ _).symm

private theorem finFoldXor_eq_of_imp {N : Nat} (f g : Fin N → Bool)
    (h : ∀ i, f i = g i) : finFoldXor N f = finFoldXor N g := by
  congr 1; funext i; exact h i

private theorem finFoldXor_zero_of {N : Nat} (f : Fin N → Bool)
    (h : ∀ i, f i = false) : finFoldXor N f = false := by
  rw [finFoldXor_eq_of_imp f (fun _ => false) h, finFoldXor_false]

private theorem finFoldXor_and_left {N : Nat} (b : Bool) (f : Fin N → Bool) :
    (b && finFoldXor N f) = finFoldXor N (fun i => b && f i) := by
  cases b
  · exact (finFoldXor_false N).symm
  · rfl

private theorem finFoldXor_and_right {N : Nat} (f : Fin N → Bool) (b : Bool) :
    (finFoldXor N f && b) = finFoldXor N (fun i => f i && b) := by
  cases b
  · simp only [Bool.and_false]
    exact (finFoldXor_false N).symm
  · simp only [Bool.and_true]

private theorem finFoldXor_basis_gen :
    ∀ (n : Nat) (i : Fin n) (g : Fin n → Bool),
      finFoldXor n (fun j => (decide (i = j)) && g j) = g i
  | 0, i, _ => Fin.elim0 i
  | n + 1, i, g => by
    dsimp [finFoldXor]
    if h : i.val = n then
      have hi : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext h
      subst hi
      have h0 : (fun j : Fin n => (decide ((⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = j.castSucc)) && g j.castSucc) =
                (fun _ => false) := by
        funext j
        have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ j.castSucc := by
          intro heq
          have hv : n = j.val := congrArg Fin.val heq
          omega
        simp [hne]
      rw [h0, finFoldXor_false]
      simp
    else
      have hlt : i.val < n := by omega
      let i' : Fin n := ⟨i.val, hlt⟩
      have hi : i = i'.castSucc := Fin.ext rfl
      rw [hi]
      have hne : i'.castSucc ≠ (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) := by
        intro heq
        have hv : i'.val = n := congrArg Fin.val heq
        omega
      have hcast : ∀ j : Fin n, decide (i'.castSucc = j.castSucc) = decide (i' = j) := by
        intro j
        if heq : i' = j then
          subst heq; simp
        else
          have heq' : i'.castSucc ≠ j.castSucc := by
            intro h'
            have hv : i'.castSucc.val = j.castSucc.val := congrArg Fin.val h'
            exact heq (Fin.ext hv)
          simp [heq, heq']
      have hfn : (fun j : Fin n => decide (i'.castSucc = j.castSucc) && g j.castSucc) =
                 (fun j : Fin n => decide (i' = j) && g j.castSucc) := by
        funext j; rw [hcast j]
      rw [hfn, finFoldXor_basis_gen n i' (fun j => g j.castSucc)]
      simp [hne]

/-- Linear extension of a basis map `F : Fin N → VecF2 N` to `VecF2 N → VecF2 N`. -/
private def vecLin {N : Nat} (F : Fin N → VecF2 N) (u : VecF2 N) : VecF2 N :=
  fun l => finFoldXor N (fun i => u i && F i l)

private theorem vecLin_zero {N : Nat} (F : Fin N → VecF2 N) :
    vecLin F vecZero = vecZero := by
  funext l; dsimp [vecLin, vecZero]
  exact finFoldXor_zero_of _ (fun _ => rfl)

private theorem vecLin_add {N : Nat} (F : Fin N → VecF2 N) (u v : VecF2 N) :
    vecLin F (vecAdd u v) = vecAdd (vecLin F u) (vecLin F v) := by
  funext l; dsimp [vecLin, vecAdd]
  have h : (fun i : Fin N => xor (u i) (v i) && F i l) =
           (fun i : Fin N => xor (u i && F i l) (v i && F i l)) := by
    funext i; cases u i <;> cases v i <;> cases F i l <;> rfl
  rw [h, finFoldXor_xor]

private theorem vecLin_comp {N : Nat} (F G : Fin N → VecF2 N) (u : VecF2 N) :
    vecLin F (vecLin G u) = vecLin (fun i => vecLin F (G i)) u := by
  funext l; dsimp only [vecLin]
  have h1 : finFoldXor N (fun a => finFoldXor N (fun i => u i && G i a) && F a l) =
            finFoldXor N (fun a => finFoldXor N (fun i => (u i && G i a) && F a l)) :=
    finFoldXor_eq_of_imp _ _ (fun a => finFoldXor_and_right _ (F a l))
  have h2 : finFoldXor N (fun i => u i && finFoldXor N (fun a => G i a && F a l)) =
            finFoldXor N (fun i => finFoldXor N (fun a => u i && (G i a && F a l))) :=
    finFoldXor_eq_of_imp _ _ (fun i => finFoldXor_and_left (u i) _)
  rw [h1, h2, finFoldXor_swap]
  apply finFoldXor_eq_of_imp; intro i
  apply finFoldXor_eq_of_imp; intro a
  cases u i <;> cases G i a <;> cases F a l <;> rfl

/-- Bilinear extension of a basis multiplication `M : Fin N → Fin N → VecF2 N`. -/
private def vecBilin {N : Nat} (M : Fin N → Fin N → VecF2 N) (u v : VecF2 N) : VecF2 N :=
  vecLin (fun i => vecLin (M i) v) u

private theorem vecBilin_zero_right {N : Nat} (M : Fin N → Fin N → VecF2 N) (u : VecF2 N) :
    vecBilin M u vecZero = vecZero := by
  funext l; dsimp only [vecBilin, vecLin, vecZero]
  apply finFoldXor_zero_of; intro i
  rw [finFoldXor_zero_of (fun j => false && M i j l) (fun _ => rfl)]
  cases u i <;> rfl

private theorem vecBilin_add_right {N : Nat} (M : Fin N → Fin N → VecF2 N) (u v w : VecF2 N) :
    vecBilin M u (vecAdd v w) = vecAdd (vecBilin M u v) (vecBilin M u w) := by
  funext l; dsimp only [vecBilin, vecLin, vecAdd]
  have h : (fun i : Fin N => u i && finFoldXor N (fun j => xor (v j) (w j) && M i j l)) =
           (fun i : Fin N => xor (u i && finFoldXor N (fun j => v j && M i j l))
                                 (u i && finFoldXor N (fun j => w j && M i j l))) := by
    funext i
    have hi : finFoldXor N (fun j => xor (v j) (w j) && M i j l) =
              xor (finFoldXor N (fun j => v j && M i j l))
                  (finFoldXor N (fun j => w j && M i j l)) := by
      have hxor : (fun j : Fin N => xor (v j) (w j) && M i j l) =
                  (fun j : Fin N => xor (v j && M i j l) (w j && M i j l)) := by
        funext j; cases v j <;> cases w j <;> cases M i j l <;> rfl
      rw [hxor, finFoldXor_xor]
    rw [hi]
    cases u i <;> cases finFoldXor N (fun j => v j && M i j l) <;>
    cases finFoldXor N (fun j => w j && M i j l) <;> rfl
  rw [h, finFoldXor_xor]

private theorem vecBilin_comm {N : Nat} (M : Fin N → Fin N → VecF2 N)
    (hcomm : ∀ i j, M i j = M j i) (u v : VecF2 N) :
    vecBilin M u v = vecBilin M v u := by
  funext l; dsimp only [vecBilin, vecLin]
  have hL : finFoldXor N (fun i => u i && finFoldXor N (fun j => v j && M i j l)) =
            finFoldXor N (fun i => finFoldXor N (fun j => u i && (v j && M i j l))) :=
    finFoldXor_eq_of_imp _ _ (fun i => finFoldXor_and_left (u i) _)
  have hR : finFoldXor N (fun j => v j && finFoldXor N (fun i => u i && M j i l)) =
            finFoldXor N (fun j => finFoldXor N (fun i => v j && (u i && M j i l))) :=
    finFoldXor_eq_of_imp _ _ (fun j => finFoldXor_and_left (v j) _)
  rw [hL, hR, finFoldXor_swap]
  apply finFoldXor_eq_of_imp; intro j
  apply finFoldXor_eq_of_imp; intro i
  rw [hcomm i j]
  cases u i <;> cases v j <;> cases M j i l <;> rfl

private theorem vecBilin_assoc {N : Nat} (M : Fin N → Fin N → VecF2 N)
    (hassoc : ∀ i j k, vecLin (fun a => M a k) (M i j) = vecLin (fun b => M i b) (M j k))
    (u v w : VecF2 N) :
    vecBilin M (vecBilin M u v) w = vecBilin M u (vecBilin M v w) := by
  dsimp only [vecBilin]
  rw [vecLin_comp]
  have hinner : ∀ i : Fin N,
      vecLin (fun a => vecLin (M a) w) (vecLin (M i) v) =
      vecLin (M i) (vecLin (fun j => vecLin (M j) w) v) := by
    intro i
    rw [vecLin_comp, vecLin_comp]
    have hstep : ∀ j : Fin N,
        vecLin (fun a => vecLin (M a) w) (M i j) =
        vecLin (M i) (vecLin (M j) w) := by
      intro j
      funext l; dsimp only [vecLin]
      have hA : finFoldXor N (fun a => M i j a && finFoldXor N (fun k => w k && M a k l)) =
                finFoldXor N (fun a => finFoldXor N (fun k => M i j a && (w k && M a k l))) :=
        finFoldXor_eq_of_imp _ _ (fun a => finFoldXor_and_left (M i j a) _)
      have hB : finFoldXor N (fun b => finFoldXor N (fun k => w k && M j k b) && M i b l) =
                finFoldXor N (fun b => finFoldXor N (fun k => (w k && M j k b) && M i b l)) :=
        finFoldXor_eq_of_imp _ _ (fun b => finFoldXor_and_right _ (M i b l))
      rw [hA, hB, finFoldXor_swap, finFoldXor_swap (m := N) (n := N) (fun b k => (w k && M j k b) && M i b l)]
      apply finFoldXor_eq_of_imp; intro k
      have hk := congrFun (hassoc i j k) l
      dsimp only [vecLin] at hk
      have hA2 : finFoldXor N (fun a => M i j a && (w k && M a k l)) =
                 (w k && finFoldXor N (fun a => M i j a && M a k l)) := by
        rw [finFoldXor_and_left]
        apply finFoldXor_eq_of_imp; intro a
        cases w k <;> cases M i j a <;> cases M a k l <;> rfl
      have hB2 : finFoldXor N (fun b => (w k && M j k b) && M i b l) =
                 (w k && finFoldXor N (fun b => M j k b && M i b l)) := by
        rw [finFoldXor_and_left]
        apply finFoldXor_eq_of_imp; intro b
        cases w k <;> cases M j k b <;> cases M i b l <;> rfl
      rw [hA2, hB2, hk]
    congr 1; funext j; exact hstep j
  congr 1; funext i; exact hinner i

private theorem f2Sum_vec_eval {N : Nat} :
    ∀ (m : Nat) (F : Nat → VecF2 N) (l : Fin N),
      f2Sum vecZero vecAdd m F l = finFoldXor m (fun a => F a.val l)
  | 0, _, _ => rfl
  | m + 1, F, l => by
    dsimp only [f2Sum, vecAdd, finFoldXor]
    rw [f2Sum_vec_eval m F l]
    rfl

/-- Degree projection of a vector `u : VecF2 N` onto degree `d`. -/
private def vecProj {N : Nat} (deg : Fin N → Nat) (d : Nat) (u : VecF2 N) : VecF2 N :=
  fun i => decide (deg i = d) && u i

/-- Finite-basis specification of a truncated graded `𝔽₂`-Steenrod algebra, where `Sq^k` is
defined from a total Steenrod square homomorphism `sqTotB : Fin N → VecF2 N`. -/
private structure FinSteenrodSpec (N : Nat) where
  maxDeg : Nat
  deg : Fin N → Nat
  deg_le : ∀ i, deg i ≤ maxDeg
  mulB : Fin N → Fin N → VecF2 N
  mulB_deg : ∀ i j l, mulB i j l = true → deg l = deg i + deg j
  mulB_comm : ∀ i j, mulB i j = mulB j i
  mulB_assoc : ∀ i j k, vecLin (fun a => mulB a k) (mulB i j) = vecLin (fun b => mulB i b) (mulB j k)
  sqTotB : Fin N → VecF2 N
  sqTotB_minDeg : ∀ i l, sqTotB i l = true → deg i ≤ deg l
  sqTotB_maxDeg : ∀ i l, sqTotB i l = true → deg l ≤ 2 * deg i
  sqTotB_zero : ∀ i, vecProj deg (deg i) (sqTotB i) = vecBasis i
  sqTotB_top : ∀ i, vecProj deg (2 * deg i) (sqTotB i) = mulB i i
  sqTotB_mul : ∀ i j, deg i + deg j ≤ maxDeg →
    vecLin sqTotB (mulB i j) = vecBilin mulB (sqTotB i) (sqTotB j)

private def specSqB {N : Nat} (S : FinSteenrodSpec N) (k : Nat) (i : Fin N) : VecF2 N :=
  vecProj S.deg (S.deg i + k) (S.sqTotB i)

private theorem specSqTotB_mul_all {N : Nat} (S : FinSteenrodSpec N) (i j : Fin N) :
    vecLin S.sqTotB (S.mulB i j) = vecBilin S.mulB (S.sqTotB i) (S.sqTotB j) := by
  if h : S.deg i + S.deg j ≤ S.maxDeg then
    exact S.sqTotB_mul i j h
  else
    have hmul0 : S.mulB i j = vecZero := by
      funext l
      cases hval : S.mulB i j l
      · rfl
      · have hd := S.mulB_deg i j l hval
        have hle := S.deg_le l
        omega
    rw [hmul0, vecLin_zero]
    funext l; dsimp only [vecBilin, vecLin, vecZero]
    symm
    apply finFoldXor_zero_of
    intro a
    cases ha : S.sqTotB i a
    · rfl
    · simp only [Bool.true_and]
      apply finFoldXor_zero_of
      intro b
      cases hb : S.sqTotB j b
      · rfl
      · simp only [Bool.true_and]
        cases hm : S.mulB a b l
        · rfl
        · have hda := S.sqTotB_minDeg i a ha
          have hdb := S.sqTotB_minDeg j b hb
          have hdl := S.mulB_deg a b l hm
          have hle := S.deg_le l
          omega

private theorem specSqB_cartan {N : Nat} (S : FinSteenrodSpec N) (i j : Fin N) (k : Nat) :
    vecLin (specSqB S k) (S.mulB i j) =
    f2Sum vecZero vecAdd (k + 1) (fun a => vecBilin S.mulB (specSqB S a i) (specSqB S (k - a) j)) := by
  have htot := congrArg (vecProj S.deg (S.deg i + S.deg j + k)) (specSqTotB_mul_all S i j)
  funext l
  have hl := congrFun htot l
  have hLHS : vecProj S.deg (S.deg i + S.deg j + k) (vecLin S.sqTotB (S.mulB i j)) l =
              vecLin (specSqB S k) (S.mulB i j) l := by
    dsimp only [vecProj, vecLin, specSqB]
    cases hd : decide (S.deg l = S.deg i + S.deg j + k)
    · simp only [Bool.false_and]
      symm
      apply finFoldXor_zero_of
      intro c
      cases hmc : S.mulB i j c
      · rfl
      · have hdc := S.mulB_deg i j c hmc
        rw [hdc]
        simp [hd]
    · simp only [Bool.true_and]
      apply finFoldXor_eq_of_imp
      intro c
      cases hmc : S.mulB i j c
      · rfl
      · have hdc := S.mulB_deg i j c hmc
        rw [hdc, hd]
        rfl
  rw [← hLHS, hl, f2Sum_vec_eval]
  dsimp only [vecProj, vecBilin, vecLin, specSqB]
  have hR1 : ∀ r : Fin (k + 1),
      finFoldXor N (fun a => (decide (S.deg a = S.deg i + r.val) && S.sqTotB i a) &&
        finFoldXor N (fun b => (decide (S.deg b = S.deg j + (k - r.val)) && S.sqTotB j b) && S.mulB a b l)) =
      finFoldXor N (fun a => finFoldXor N (fun b =>
        (decide (S.deg a = S.deg i + r.val) && decide (S.deg b = S.deg j + (k - r.val))) &&
        (S.sqTotB i a && (S.sqTotB j b && S.mulB a b l)))) := by
    intro r
    apply finFoldXor_eq_of_imp; intro a
    rw [finFoldXor_and_left]
    apply finFoldXor_eq_of_imp; intro b
    cases decide (S.deg a = S.deg i + r.val) <;> cases S.sqTotB i a <;>
    cases decide (S.deg b = S.deg j + (k - r.val)) <;> cases S.sqTotB j b <;>
    cases S.mulB a b l <;> rfl
  have hR2 : finFoldXor (k + 1) (fun r =>
        finFoldXor N (fun a => (decide (S.deg a = S.deg i + r.val) && S.sqTotB i a) &&
          finFoldXor N (fun b => (decide (S.deg b = S.deg j + (k - r.val)) && S.sqTotB j b) && S.mulB a b l))) =
      finFoldXor N (fun a => finFoldXor N (fun b =>
        finFoldXor (k + 1) (fun r =>
          (decide (S.deg a = S.deg i + r.val) && decide (S.deg b = S.deg j + (k - r.val))) &&
          (S.sqTotB i a && (S.sqTotB j b && S.mulB a b l))))) := by
    rw [finFoldXor_eq_of_imp _ _ hR1, finFoldXor_swap]
    apply finFoldXor_eq_of_imp; intro a
    exact finFoldXor_swap (k + 1) N _
  rw [hR2]
  have hL1 : (decide (S.deg l = S.deg i + S.deg j + k) &&
        finFoldXor N (fun a => S.sqTotB i a && finFoldXor N (fun b => S.sqTotB j b && S.mulB a b l))) =
      finFoldXor N (fun a => finFoldXor N (fun b =>
        decide (S.deg l = S.deg i + S.deg j + k) &&
        (S.sqTotB i a && (S.sqTotB j b && S.mulB a b l)))) := by
    rw [finFoldXor_and_left]
    apply finFoldXor_eq_of_imp; intro a
    rw [finFoldXor_and_left, finFoldXor_and_left]
  rw [hL1]
  apply finFoldXor_eq_of_imp; intro a
  apply finFoldXor_eq_of_imp; intro b
  cases ha : S.sqTotB i a
  · simp [finFoldXor_false]
  cases hb : S.sqTotB j b
  · simp [finFoldXor_false]
  cases hm : S.mulB a b l
  · simp [finFoldXor_false]
  simp only [Bool.and_true]
  have hda : S.deg i ≤ S.deg a := S.sqTotB_minDeg i a ha
  have hdb : S.deg j ≤ S.deg b := S.sqTotB_minDeg j b hb
  have hdl : S.deg l = S.deg a + S.deg b := S.mulB_deg a b l hm
  if hsum : S.deg l = S.deg i + S.deg j + k then
    rw [decide_eq_true hsum]
    have hrlt : S.deg a - S.deg i < k + 1 := by omega
    let r0 : Fin (k + 1) := ⟨S.deg a - S.deg i, hrlt⟩
    have hfn : (fun r : Fin (k + 1) =>
        decide (S.deg a = S.deg i + r.val) && decide (S.deg b = S.deg j + (k - r.val))) =
      (fun r : Fin (k + 1) => decide (r0 = r) && true) := by
      funext r
      if heq : r0 = r then
        subst heq
        have h1 : S.deg a = S.deg i + r0.val := by dsimp [r0]; omega
        have h2 : S.deg b = S.deg j + (k - r0.val) := by dsimp [r0]; omega
        simp [h1, h2]
      else
        have hne : S.deg a ≠ S.deg i + r.val := by
          intro h1; apply heq; apply Fin.ext; dsimp [r0]; omega
        simp [heq, hne]
    rw [hfn, finFoldXor_basis_gen (k + 1) r0 (fun _ => true)]
  else
    rw [decide_eq_false hsum]
    symm
    apply finFoldXor_zero_of
    intro r
    if h1 : S.deg a = S.deg i + r.val then
      have h2 : S.deg b ≠ S.deg j + (k - r.val) := by omega
      simp [h1, h2]
    else
      simp [h1]

/-- Lift a `FinSteenrodSpec N` to a full `GradedF2SteenrodAlg`. -/
private def mkFinSteenrodAlg {N : Nat} (S : FinSteenrodSpec N) : GradedF2SteenrodAlg where
  Carrier := VecF2 N
  zero := vecZero
  add := vecAdd
  mul := vecBilin S.mulB
  add_assoc := vecAdd_assoc
  add_comm := vecAdd_comm
  zero_add := vecZero_add
  add_self := vecAdd_self
  mul_assoc := vecBilin_assoc S.mulB S.mulB_assoc
  mul_comm := vecBilin_comm S.mulB S.mulB_comm
  left_distrib := vecBilin_add_right S.mulB
  mul_zero := vecBilin_zero_right S.mulB
  InDeg d u := ∀ i : Fin N, u i = true → S.deg i = d
  zero_inDeg _ _ h := by cases h
  add_inDeg {d x y} hx hy i hi := by
    dsimp [vecAdd] at hi
    cases h1 : x i <;> cases h2 : y i
    · rw [h1, h2] at hi; cases hi
    · exact hy i h2
    · exact hx i h1
    · rw [h1, h2] at hi; cases hi
  mul_inDeg {i j x y} hx hy l hl := by
    dsimp [vecBilin, vecLin] at hl
    if hdeg : S.deg l = i + j then
      exact hdeg
    else
      exfalso
      have hz : finFoldXor N (fun a => x a && finFoldXor N (fun b => y b && S.mulB a b l)) = false := by
        apply finFoldXor_zero_of; intro a
        cases ha : x a
        · rfl
        · simp only [Bool.true_and]
          apply finFoldXor_zero_of; intro b
          cases hb : y b
          · rfl
          · simp only [Bool.true_and]
            cases hm : S.mulB a b l
            · rfl
            · exfalso
              have hda := hx a ha
              have hdb := hy b hb
              have hdl := S.mulB_deg a b l hm
              exact hdeg (by omega)
      rw [hz] at hl; cases hl
  Sq k := vecLin (specSqB S k)
  Sq_inDeg {i k x} hx l hl := by
    dsimp [vecLin] at hl
    if hdeg : S.deg l = i + k then
      exact hdeg
    else
      exfalso
      have hz : finFoldXor N (fun a => x a && specSqB S k a l) = false := by
        apply finFoldXor_zero_of; intro a
        cases ha : x a
        · rfl
        · simp only [Bool.true_and, specSqB, vecProj]
          have hda := hx a ha
          rw [hda]
          simp [hdeg]
      rw [hz] at hl; cases hl
  Sq_zero u := by
    have h : specSqB S 0 = vecBasis := by
      funext i
      dsimp only [specSqB]
      rw [Nat.add_zero]
      exact S.sqTotB_zero i
    rw [h]
    funext l; dsimp only [vecLin, vecBasis]
    have hsw : (fun i : Fin N => u i && decide (i = l)) = (fun i : Fin N => decide (l = i) && u i) := by
      funext i
      if heq : l = i then subst heq; simp else
        have heq' : i ≠ l := fun h' => heq h'.symm
        simp [heq, heq']
    rw [hsw, finFoldXor_basis_gen N l u]
  Sq_add k u v := vecLin_add (specSqB S k) u v
  Sq_top {d u} hu := by
    funext l; dsimp only [vecLin, vecBilin]
    have hdiag : ∀ a : Fin N, (u a && specSqB S d a l) = (u a && S.mulB a a l) := by
      intro a
      cases ha : u a
      · rfl
      · simp only [Bool.true_and, specSqB]
        have hda := hu a ha
        have h2 : S.deg a + d = 2 * S.deg a := by omega
        rw [h2, S.sqTotB_top a]
    rw [finFoldXor_eq_of_imp _ _ hdiag]
    let F : Fin N → Fin N → Bool := fun a b => u a && (u b && S.mulB a b l)
    have hF_symm : ∀ a b : Fin N, F a b = F b a := by
      intro a b; dsimp only [F]; rw [S.mulB_comm a b]
      cases u a <;> cases u b <;> cases S.mulB b a l <;> rfl
    have hF_diag : ∀ a : Fin N, F a a = (u a && S.mulB a a l) := by
      intro a; dsimp only [F]; cases u a <;> cases S.mulB a a l <;> rfl
    have hR : finFoldXor N (fun a => u a && finFoldXor N (fun b => u b && S.mulB a b l)) =
              finFoldXor N (fun a => finFoldXor N (fun b => F a b)) :=
      finFoldXor_eq_of_imp _ _ (fun a => finFoldXor_and_left (u a) _)
    rw [hR]
    have hsym_sum : ∀ (m : Nat) (G : Fin m → Fin m → Bool),
        (∀ a b, G a b = G b a) →
        finFoldXor m (fun a => finFoldXor m (fun b => G a b)) =
        finFoldXor m (fun a => G a a) := by
      intro m
      induction m with
      | zero => intros; rfl
      | succ m ih =>
        intro G hG
        dsimp only [finFoldXor]
        have hsplit : finFoldXor m (fun a => xor (finFoldXor m (fun b => G a.castSucc b.castSucc))
                                                 (G a.castSucc ⟨m, Nat.lt_succ_self m⟩)) =
                      xor (finFoldXor m (fun a => finFoldXor m (fun b => G a.castSucc b.castSucc)))
                          (finFoldXor m (fun a => G a.castSucc ⟨m, Nat.lt_succ_self m⟩)) :=
          finFoldXor_xor m _ _
        rw [hsplit]
        rw [ih (fun a b => G a.castSucc b.castSucc) (fun a b => hG a.castSucc b.castSucc)]
        have hrow : finFoldXor m (fun b => G ⟨m, Nat.lt_succ_self m⟩ b.castSucc) =
                    finFoldXor m (fun a => G a.castSucc ⟨m, Nat.lt_succ_self m⟩) :=
          finFoldXor_eq_of_imp _ _ (fun a => hG ⟨m, Nat.lt_succ_self m⟩ a.castSucc)
        rw [hrow]
        cases finFoldXor m (fun a => G a.castSucc a.castSucc) <;>
        cases finFoldXor m (fun a => G a.castSucc ⟨m, Nat.lt_succ_self m⟩) <;>
        cases G ⟨m, Nat.lt_succ_self m⟩ ⟨m, Nat.lt_succ_self m⟩ <;> rfl
    rw [hsym_sum N F hF_symm]
    exact finFoldXor_eq_of_imp _ _ (fun a => (hF_diag a).symm)
  Sq_gt {d k u} hu hgt := by
    funext l; dsimp only [vecLin, vecZero]
    apply finFoldXor_zero_of; intro a
    cases ha : u a
    · rfl
    · simp only [Bool.true_and, specSqB, vecProj]
      cases ht : S.sqTotB a l
      · simp
      · have hda := hu a ha
        have hmax := S.sqTotB_maxDeg a l ht
        have hne : S.deg l ≠ S.deg a + k := by omega
        simp [hne]
  Sq_mul {i j k u v} _ _ := by
    dsimp only [vecBilin]
    rw [vecLin_comp]
    have hstep : ∀ a : Fin N,
        vecLin (specSqB S k) (vecLin (S.mulB a) v) =
        f2Sum vecZero vecAdd (k + 1) (fun r => vecLin (fun b => vecBilin S.mulB (specSqB S r a) (specSqB S (k - r) b)) v) := by
      intro a
      rw [vecLin_comp]
      have hb : (fun b : Fin N => vecLin (specSqB S k) (S.mulB a b)) =
                (fun b : Fin N => f2Sum vecZero vecAdd (k + 1) (fun r => vecBilin S.mulB (specSqB S r a) (specSqB S (k - r) b))) := by
        funext b; exact specSqB_cartan S a b k
      rw [hb]
      funext l
      rw [f2Sum_vec_eval]
      dsimp only [vecLin]
      have h1 : finFoldXor N (fun b => v b && f2Sum vecZero vecAdd (k + 1)
                    (fun r => vecBilin S.mulB (specSqB S r a) (specSqB S (k - r) b)) l) =
                finFoldXor N (fun b => finFoldXor (k + 1) (fun r => v b && vecBilin S.mulB (specSqB S r.val a) (specSqB S (k - r.val) b) l)) := by
        apply finFoldXor_eq_of_imp; intro b
        rw [f2Sum_vec_eval, finFoldXor_and_left]
      rw [h1]
      exact finFoldXor_swap N (k + 1) _
    funext l
    rw [f2Sum_vec_eval]
    have h2 : finFoldXor N (fun a => u a && vecLin (specSqB S k) (vecLin (S.mulB a) v) l) =
              finFoldXor N (fun a => finFoldXor (k + 1) (fun r => u a && vecLin (fun b => vecBilin S.mulB (specSqB S r.val a) (specSqB S (k - r.val) b)) v l)) := by
      apply finFoldXor_eq_of_imp; intro a
      rw [hstep a, f2Sum_vec_eval, finFoldXor_and_left]
    change finFoldXor N (fun a => u a && vecLin (specSqB S k) (vecLin (S.mulB a) v) l) = _
    rw [h2, finFoldXor_swap]
    apply finFoldXor_eq_of_imp; intro r
    show vecLin (fun a => vecLin (fun b => vecBilin S.mulB (specSqB S r.val a) (specSqB S (k - r.val) b)) v) u l =
         vecBilin S.mulB (vecLin (specSqB S r.val) u) (vecLin (specSqB S (k - r.val)) v) l
    have hbilin_lin : ∀ (F G : Fin N → VecF2 N),
        vecBilin S.mulB (vecLin F u) (vecLin G v) =
        vecLin (fun a => vecLin (fun b => vecBilin S.mulB (F a) (G b)) v) u := by
      intro F G
      dsimp only [vecBilin]
      rw [vecLin_comp]
      congr 1; funext a
      have hcomm1 : vecLin (fun i => vecLin (S.mulB i) (vecLin G v)) (F a) =
                    vecBilin S.mulB (F a) (vecLin G v) := rfl
      rw [hcomm1, vecBilin_comm S.mulB S.mulB_comm]
      dsimp only [vecBilin]
      rw [vecLin_comp]
      congr 1; funext b
      exact vecBilin_comm S.mulB S.mulB_comm (G b) (F a)
    exact (congrFun (hbilin_lin (specSqB S r.val) (specSqB S (k - r.val))) l).symm

/-- Fast bitmask-based check helper: fold `xor` over a small list of `Fin N` indices. -/
private def listFoldXor {α : Type} (f : α → Bool) : List α → Bool
  | [] => false
  | x :: xs => xor (f x) (listFoldXor f xs)

/-- Fast equivalence between `vecLin F u` and `listFoldXor` over the support list of `u`. -/
private theorem vecLin_eq_listFold {N : Nat} (F : Fin N → VecF2 N) (xs : List (Fin N))
    (hnd : xs.Nodup) (u : VecF2 N)
    (hsupp : ∀ i : Fin N, u i = xs.any (fun k => k == i)) (l : Fin N) :
    vecLin F u l = listFoldXor (fun k => F k l) xs := by
  -- Induction on xs using vecLin_add and vecLin_basis!
  have hbase : ∀ (ys : List (Fin N)), ys.Nodup →
      ∀ (v : VecF2 N), (∀ i : Fin N, v i = ys.any (fun k => k == i)) →
      vecLin F v l = listFoldXor (fun k => F k l) ys := by
    intro ys
    induction ys with
    | nil =>
      intro _ v hv
      have hv0 : v = vecZero := funext (fun i => hv i)
      rw [hv0, vecLin_zero]; rfl
    | cons y ys ih =>
      intro hndy v hv
      have hnotmem : y ∉ ys := by
        intro hmem; cases hndy with | cons h1 _ => exact h1 y hmem rfl
      have hnd_ys : ys.Nodup := by
        cases hndy with | cons _ h2 => exact h2
      let v_ys : VecF2 N := fun i => ys.any (fun k => k == i)
      have hv_split : v = vecAdd (vecBasis y) v_ys := by
        funext i
        rw [hv i]
        dsimp only [vecAdd, vecBasis, v_ys, List.any]
        if heq : y = i then
          subst heq
          have hmem_false : ys.any (fun k => k == y) = false := by
            cases h : ys.any (fun k => k == y)
            · rfl
            · exfalso
              have ⟨k, hk1, hk2⟩ := List.any_eq_true.mp h
              have hky : k = y := eq_of_beq hk2
              subst hky
              exact hnotmem hk1
          simp [hmem_false]
        else
          have hbeq : (y == i) = false := beq_false_of_ne heq
          simp [heq, hbeq]
      rw [hv_split, vecLin_add]
      dsimp only [vecAdd, listFoldXor]
      have hbasis : vecLin F (vecBasis y) l = F y l := by
        dsimp only [vecLin, vecBasis]
        exact finFoldXor_basis_gen N y (fun j => F j l)
      rw [hbasis, ih hnd_ys v_ys (fun _ => rfl)]
  exact hbase xs hnd u hsupp

/-! #### Concrete Witness 1: `KZ3Trunc15` (`𝔽₂[x₃, x₅, x₉]≤₁₅`, 17 basis monomials) -/

private def kzExps : Fin 17 → Nat × Nat × Nat
  | ⟨0, _⟩  => (0, 0, 0)
  | ⟨1, _⟩  => (1, 0, 0)
  | ⟨2, _⟩  => (0, 1, 0)
  | ⟨3, _⟩  => (2, 0, 0)
  | ⟨4, _⟩  => (1, 1, 0)
  | ⟨5, _⟩  => (0, 0, 1)
  | ⟨6, _⟩  => (3, 0, 0)
  | ⟨7, _⟩  => (0, 2, 0)
  | ⟨8, _⟩  => (2, 1, 0)
  | ⟨9, _⟩  => (1, 0, 1)
  | ⟨10, _⟩ => (4, 0, 0)
  | ⟨11, _⟩ => (1, 2, 0)
  | ⟨12, _⟩ => (0, 1, 1)
  | ⟨13, _⟩ => (3, 1, 0)
  | ⟨14, _⟩ => (0, 3, 0)
  | ⟨15, _⟩ => (2, 0, 1)
  | ⟨16, _⟩ => (5, 0, 0)
  | ⟨_ + 17, h⟩ => absurd h (by omega)

private def kzDeg (i : Fin 17) : Nat :=
  let (a, b, c) := kzExps i
  3 * a + 5 * b + 9 * c

private def kzLookup (a b c : Nat) : VecF2 17 :=
  fun l => decide (kzExps l = (a, b, c))

private def kzMulB (i j : Fin 17) : VecF2 17 :=
  let (a1, b1, c1) := kzExps i
  let (a2, b2, c2) := kzExps j
  kzLookup (a1 + a2) (b1 + b2) (c1 + c2)

private def kzSqList : Fin 17 → List (Fin 17)
  | ⟨0, _⟩  => [⟨0, by decide⟩]
  | ⟨1, _⟩  => [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩]
  | ⟨2, _⟩  => [⟨2, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩]
  | ⟨3, _⟩  => [⟨3, by decide⟩, ⟨7, by decide⟩, ⟨10, by decide⟩]
  | ⟨4, _⟩  => [⟨4, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩,
                ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩]
  | ⟨5, _⟩  => [⟨5, by decide⟩]
  | ⟨6, _⟩  => [⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩,
                ⟨14, by decide⟩, ⟨16, by decide⟩]
  | ⟨7, _⟩  => [⟨7, by decide⟩]
  | ⟨8, _⟩  => [⟨8, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩]
  | ⟨9, _⟩  => [⟨9, by decide⟩, ⟨12, by decide⟩, ⟨15, by decide⟩]
  | ⟨10, _⟩ => [⟨10, by decide⟩]
  | ⟨11, _⟩ => [⟨11, by decide⟩, ⟨14, by decide⟩]
  | ⟨12, _⟩ => [⟨12, by decide⟩]
  | ⟨13, _⟩ => [⟨13, by decide⟩]
  | ⟨14, _⟩ => [⟨14, by decide⟩]
  | ⟨15, _⟩ => [⟨15, by decide⟩]
  | ⟨16, _⟩ => [⟨16, by decide⟩]
  | ⟨_ + 17, h⟩ => absurd h (by omega)

private def kzSqTotB (i : Fin 17) : VecF2 17 :=
  fun l => (kzSqList i).any (fun k => k == l)

private theorem kzExps_inj : ∀ i j : Fin 17, kzExps i = kzExps j → i = j := by
  decide

private theorem kzLookup_mul (a1 b1 c1 a2 b2 c2 : Nat) :
    vecLin (fun m => kzLookup ((kzExps m).1 + a2) ((kzExps m).2.1 + b2) ((kzExps m).2.2 + c2))
           (kzLookup a1 b1 c1) =
    kzLookup (a1 + a2) (b1 + b2) (c1 + c2) := by
  funext l
  dsimp only [vecLin, kzLookup]
  if h : ∃ m : Fin 17, kzExps m = (a1, b1, c1) then
    rcases h with ⟨m0, hm0⟩
    have hfn : (fun m : Fin 17 => decide (kzExps m = (a1, b1, c1)) &&
                  decide (kzExps l = ((kzExps m).1 + a2, (kzExps m).2.1 + b2, (kzExps m).2.2 + c2))) =
               (fun m : Fin 17 => decide (m0 = m) &&
                  decide (kzExps l = ((kzExps m).1 + a2, (kzExps m).2.1 + b2, (kzExps m).2.2 + c2))) := by
      funext m
      if heq : m0 = m then
        subst heq; simp [hm0]
      else
        have hne : kzExps m ≠ (a1, b1, c1) := fun h' => heq (kzExps_inj m0 m (hm0.trans h'.symm))
        simp [heq, hne]
    rw [hfn, finFoldXor_basis_gen 17 m0, hm0]
  else
    have h0 : (fun m : Fin 17 => decide (kzExps m = (a1, b1, c1)) &&
                  decide (kzExps l = ((kzExps m).1 + a2, (kzExps m).2.1 + b2, (kzExps m).2.2 + c2))) =
              (fun _ => false) := by
      funext m
      have hne : kzExps m ≠ (a1, b1, c1) := fun h' => h ⟨m, h'⟩
      simp [hne]
    rw [h0, finFoldXor_false]
    symm
    apply decide_eq_false
    intro hl
    have hdeg15 : 3 * (a1 + a2) + 5 * (b1 + b2) + 9 * (c1 + c2) ≤ 15 := by
      have hle_all : ∀ l' : Fin 17, kzDeg l' ≤ 15 := by decide
      have hle : kzDeg l ≤ 15 := hle_all l
      dsimp only [kzDeg] at hle
      rw [hl] at hle
      exact hle
    have hdeg1 : 3 * a1 + 5 * b1 + 9 * c1 ≤ 15 := by omega
    have hex : ∀ (a b c : Nat), a ≤ 5 → b ≤ 3 → c ≤ 1 →
        3 * a + 5 * b + 9 * c ≤ 15 → ∃ m : Fin 17, kzExps m = (a, b, c) := by
      intro a b c ha hb hc hsum
      have hcheck : ∀ (a' : Fin 6) (b' : Fin 4) (c' : Fin 2),
          3 * a'.val + 5 * b'.val + 9 * c'.val ≤ 15 →
          ∃ m : Fin 17, kzExps m = (a'.val, b'.val, c'.val) := by decide
      exact hcheck ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, by omega⟩ hsum
    exact h (hex a1 b1 c1 (by omega) (by omega) (by omega) hdeg1)

private theorem kzMulB_assoc (i j k : Fin 17) :
    vecLin (fun a => kzMulB a k) (kzMulB i j) = vecLin (fun b => kzMulB i b) (kzMulB j k) := by
  have hL : vecLin (fun a => kzMulB a k) (kzMulB i j) =
      kzLookup ((kzExps i).1 + (kzExps j).1 + (kzExps k).1)
               ((kzExps i).2.1 + (kzExps j).2.1 + (kzExps k).2.1)
               ((kzExps i).2.2 + (kzExps j).2.2 + (kzExps k).2.2) :=
    kzLookup_mul ((kzExps i).1 + (kzExps j).1) ((kzExps i).2.1 + (kzExps j).2.1) ((kzExps i).2.2 + (kzExps j).2.2)
                 (kzExps k).1 (kzExps k).2.1 (kzExps k).2.2
  have hcomm_i : (fun b => kzMulB i b) = (fun b => kzMulB b i) := by
    funext b; dsimp only [kzMulB]; rw [Nat.add_comm (kzExps i).1, Nat.add_comm (kzExps i).2.1, Nat.add_comm (kzExps i).2.2]
  rw [hL, hcomm_i]
  have hR : vecLin (fun b => kzMulB b i) (kzMulB j k) =
      kzLookup ((kzExps j).1 + (kzExps k).1 + (kzExps i).1)
               ((kzExps j).2.1 + (kzExps k).2.1 + (kzExps i).2.1)
               ((kzExps j).2.2 + (kzExps k).2.2 + (kzExps i).2.2) :=
    kzLookup_mul ((kzExps j).1 + (kzExps k).1) ((kzExps j).2.1 + (kzExps k).2.1) ((kzExps j).2.2 + (kzExps k).2.2)
                 (kzExps i).1 (kzExps i).2.1 (kzExps i).2.2
  rw [hR]
  have ha : (kzExps i).1 + (kzExps j).1 + (kzExps k).1 = (kzExps j).1 + (kzExps k).1 + (kzExps i).1 := by omega
  have hb : (kzExps i).2.1 + (kzExps j).2.1 + (kzExps k).2.1 = (kzExps j).2.1 + (kzExps k).2.1 + (kzExps i).2.1 := by omega
  have hc : (kzExps i).2.2 + (kzExps j).2.2 + (kzExps k).2.2 = (kzExps j).2.2 + (kzExps k).2.2 + (kzExps i).2.2 := by omega
  rw [ha, hb, hc]

private theorem kzSqList_nodup : ∀ i : Fin 17, (kzSqList i).Nodup := by
  decide

private theorem kzSqTotB_mul_fast (i j : Fin 17) (h : kzDeg i + kzDeg j ≤ 15) :
    vecLin kzSqTotB (kzMulB i j) = vecBilin kzMulB (kzSqTotB i) (kzSqTotB j) := by
  -- Express both sides via tiny listFoldXor so kernel decide runs in milliseconds!
  have hprod : ∃ m : Fin 17, kzExps m = ((kzExps i).1 + (kzExps j).1,
      (kzExps i).2.1 + (kzExps j).2.1, (kzExps i).2.2 + (kzExps j).2.2) := by
    revert i j h; decide
  rcases hprod with ⟨m, hm⟩
  have hmul_eq : kzMulB i j = vecBasis m := by
    funext l; dsimp only [kzMulB, kzLookup, vecBasis]
    if heq : m = l then
      subst heq; simp [hm]
    else
      have hne : kzExps l ≠ ((kzExps i).1 + (kzExps j).1, (kzExps i).2.1 + (kzExps j).2.1,
                             (kzExps i).2.2 + (kzExps j).2.2) :=
        fun h' => heq (kzExps_inj m l (hm.trans h'.symm))
      simp [heq, hne]
  funext l
  rw [hmul_eq]
  have hLHS : vecLin kzSqTotB (vecBasis m) l = kzSqTotB m l := by
    dsimp only [vecLin, vecBasis]
    exact finFoldXor_basis_gen 17 m (fun k => kzSqTotB k l)
  have hRHS : vecBilin kzMulB (kzSqTotB i) (kzSqTotB j) l =
      listFoldXor (fun a => listFoldXor (fun b => kzMulB a b l) (kzSqList j)) (kzSqList i) := by
    dsimp only [vecBilin]
    rw [vecLin_eq_listFold _ (kzSqList i) (kzSqList_nodup i) (kzSqTotB i) (fun _ => rfl) l]
    have hinner : ∀ a : Fin 17,
        vecLin (kzMulB a) (kzSqTotB j) l = listFoldXor (fun b => kzMulB a b l) (kzSqList j) :=
      fun a => vecLin_eq_listFold (kzMulB a) (kzSqList j) (kzSqList_nodup j) (kzSqTotB j) (fun _ => rfl) l
    have hfold : ∀ (xs : List (Fin 17)) (f g : Fin 17 → Bool),
        (∀ a, f a = g a) → listFoldXor f xs = listFoldXor g xs := by
      intro xs f g hfg
      induction xs with
      | nil => rfl
      | cons x xs ih => dsimp only [listFoldXor]; rw [hfg x, ih]
    exact hfold (kzSqList i) _ _ hinner
  rw [hLHS, hRHS]
  have hcheck : ∀ (i j m l : Fin 17),
      kzExps m = ((kzExps i).1 + (kzExps j).1, (kzExps i).2.1 + (kzExps j).2.1,
                  (kzExps i).2.2 + (kzExps j).2.2) →
      kzSqTotB m l = listFoldXor (fun a => listFoldXor (fun b => kzMulB a b l) (kzSqList j)) (kzSqList i) := by
    decide
  exact hcheck i j m l hm

private def kz3Spec : FinSteenrodSpec 17 where
  maxDeg := 15
  deg := kzDeg
  deg_le := by decide
  mulB := kzMulB
  mulB_deg := by decide
  mulB_comm i j := by
    funext l; dsimp only [kzMulB, kzLookup]
    rw [Nat.add_comm (kzExps i).1, Nat.add_comm (kzExps i).2.1, Nat.add_comm (kzExps i).2.2]
  mulB_assoc := kzMulB_assoc
  sqTotB := kzSqTotB
  sqTotB_minDeg := by decide
  sqTotB_maxDeg := by decide
  sqTotB_zero i := by funext l; revert i l; decide
  sqTotB_top i := by funext l; revert i l; decide
  sqTotB_mul := kzSqTotB_mul_fast

private def kz3Alg : GradedF2SteenrodAlg := mkFinSteenrodAlg kz3Spec

private abbrev ZGrp : AbGrp where
  Carrier := Int
  zero := 0
  add := fun a b => a + b
  neg := fun a => -a
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  neg_add_cancel := Int.add_left_neg

private def kz3Red2 : Mod2Reduction ZGrp kz3Alg 3 where
  red2 n := if n % 2 = 0 then vecZero else vecBasis ⟨1, by decide⟩
  map_zero := rfl
  map_add x y := by
    dsimp only [ZGrp, kz3Alg, mkFinSteenrodAlg] at x y ⊢
    if hx : x % 2 = 0 then
      if hy : y % 2 = 0 then
        have hxy : (x + y) % 2 = 0 := by omega
        rw [if_pos hx, if_pos hy, if_pos hxy, vecZero_add]
      else
        have hxy : ¬ ((x + y) % 2 = 0) := by omega
        rw [if_pos hx, if_neg hy, if_neg hxy, vecZero_add]
    else
      if hy : y % 2 = 0 then
        have hxy : ¬ ((x + y) % 2 = 0) := by omega
        rw [if_neg hx, if_pos hy, if_neg hxy, vecAdd_zero]
      else
        have hxy : (x + y) % 2 = 0 := by omega
        rw [if_neg hx, if_neg hy, if_pos hxy, vecAdd_self]
  map_neg x := by
    dsimp only [ZGrp, kz3Alg, mkFinSteenrodAlg] at x ⊢
    if hx : x % 2 = 0 then
      have hn : (-x) % 2 = 0 := by omega
      rw [if_pos hx, if_pos hn]
    else
      have hn : ¬ ((-x) % 2 = 0) := by omega
      rw [if_neg hx, if_neg hn]
  map_deg x i hi := by
    dsimp only [ZGrp, kz3Alg, mkFinSteenrodAlg] at x hi ⊢
    if hx : x % 2 = 0 then
      rw [if_pos hx] at hi; cases hi
    else
      rw [if_neg hx] at hi
      dsimp only [vecBasis] at hi
      have h1 : (⟨1, by decide⟩ : Fin 17) = i := of_decide_eq_true hi
      rw [← h1]; rfl

private theorem kz3_obstruction_nontrivial :
    kz3Alg.InDeg 15 (thomObstruction kz3Alg (kz3Red2.red2 1)) ∧
    thomObstruction kz3Alg (kz3Red2.red2 1) ≠ kz3Alg.zero := by
  have hx3 : kz3Red2.red2 1 = vecBasis ⟨1, by decide⟩ := rfl
  have hdeg : kz3Alg.InDeg 15 (thomObstruction kz3Alg (kz3Red2.red2 1)) := by
    have h3 : kz3Alg.InDeg 3 (kz3Red2.red2 1) := kz3Red2.map_deg 1
    have h5 : kz3Alg.InDeg 5 (kz3Alg.Sq 2 (kz3Red2.red2 1)) := kz3Alg.Sq_inDeg h3
    have h9 : kz3Alg.InDeg 9 (kz3Alg.Sq 4 (kz3Alg.Sq 2 (kz3Red2.red2 1))) := kz3Alg.Sq_inDeg h5
    have h6 : kz3Alg.InDeg 6 (powA kz3Alg (kz3Red2.red2 1) 2) := kz3Alg.mul_inDeg h3 h3
    have h15_1 : kz3Alg.InDeg 15 (powA kz3Alg (kz3Red2.red2 1) 5) :=
      kz3Alg.mul_inDeg (kz3Alg.mul_inDeg (kz3Alg.mul_inDeg h6 h3) h3) h3
    have h15_2 : kz3Alg.InDeg 15 (kz3Alg.mul (powA kz3Alg (kz3Red2.red2 1) 2)
        (kz3Alg.Sq 4 (kz3Alg.Sq 2 (kz3Red2.red2 1)))) :=
      kz3Alg.mul_inDeg h6 h9
    have h15_3 : kz3Alg.InDeg 15 (powA kz3Alg (kz3Alg.Sq 2 (kz3Red2.red2 1)) 3) :=
      kz3Alg.mul_inDeg (kz3Alg.mul_inDeg h5 h5) h5
    exact kz3Alg.add_inDeg (kz3Alg.add_inDeg h15_1 h15_2) h15_3
  refine ⟨hdeg, ?_⟩
  intro heq
  have hb_mul : ∀ i j m : Fin 17, kzMulB i j = vecBasis m →
      kz3Alg.mul (vecBasis i) (vecBasis j) = vecBasis m := by
    intro i j m hm
    funext l
    dsimp only [kz3Alg, mkFinSteenrodAlg, kz3Spec, vecBilin, vecLin, vecBasis]
    rw [finFoldXor_basis_gen 17 i]
    have hinner : finFoldXor 17 (fun k => decide (j = k) && kzMulB i k l) = kzMulB i j l :=
      finFoldXor_basis_gen 17 j (fun k => kzMulB i k l)
    rw [hinner, hm]
    rfl
  have hSq2_1 : kz3Alg.Sq 2 (vecBasis ⟨1, by decide⟩) = vecBasis ⟨2, by decide⟩ := by
    funext l; dsimp only [kz3Alg, mkFinSteenrodAlg, kz3Spec]; revert l; decide
  have hSq4_2 : kz3Alg.Sq 4 (vecBasis ⟨2, by decide⟩) = vecBasis ⟨5, by decide⟩ := by
    funext l; dsimp only [kz3Alg, mkFinSteenrodAlg, kz3Spec]; revert l; decide
  have hx3_2 : powA kz3Alg (vecBasis ⟨1, by decide⟩) 2 = vecBasis ⟨3, by decide⟩ :=
    hb_mul ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ (by funext l; revert l; decide)
  have hx3_3 : powA kz3Alg (vecBasis ⟨1, by decide⟩) 3 = vecBasis ⟨6, by decide⟩ := by
    change kz3Alg.mul (powA kz3Alg (vecBasis ⟨1, by decide⟩) 2) (vecBasis ⟨1, by decide⟩) = _
    rw [hx3_2]; exact hb_mul ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨6, by decide⟩ (by funext l; revert l; decide)
  have hx3_4 : powA kz3Alg (vecBasis ⟨1, by decide⟩) 4 = vecBasis ⟨10, by decide⟩ := by
    change kz3Alg.mul (powA kz3Alg (vecBasis ⟨1, by decide⟩) 3) (vecBasis ⟨1, by decide⟩) = _
    rw [hx3_3]; exact hb_mul ⟨6, by decide⟩ ⟨1, by decide⟩ ⟨10, by decide⟩ (by funext l; revert l; decide)
  have hx3_5 : powA kz3Alg (vecBasis ⟨1, by decide⟩) 5 = vecBasis ⟨16, by decide⟩ := by
    change kz3Alg.mul (powA kz3Alg (vecBasis ⟨1, by decide⟩) 4) (vecBasis ⟨1, by decide⟩) = _
    rw [hx3_4]; exact hb_mul ⟨10, by decide⟩ ⟨1, by decide⟩ ⟨16, by decide⟩ (by funext l; revert l; decide)
  have hterm2 : kz3Alg.mul (powA kz3Alg (vecBasis ⟨1, by decide⟩) 2) (vecBasis ⟨5, by decide⟩) =
      vecBasis ⟨15, by decide⟩ := by
    rw [hx3_2]; exact hb_mul ⟨3, by decide⟩ ⟨5, by decide⟩ ⟨15, by decide⟩ (by funext l; revert l; decide)
  have hx5_2 : powA kz3Alg (vecBasis ⟨2, by decide⟩) 2 = vecBasis ⟨7, by decide⟩ :=
    hb_mul ⟨2, by decide⟩ ⟨2, by decide⟩ ⟨7, by decide⟩ (by funext l; revert l; decide)
  have hx5_3 : powA kz3Alg (vecBasis ⟨2, by decide⟩) 3 = vecBasis ⟨14, by decide⟩ := by
    change kz3Alg.mul (powA kz3Alg (vecBasis ⟨2, by decide⟩) 2) (vecBasis ⟨2, by decide⟩) = _
    rw [hx5_2]; exact hb_mul ⟨7, by decide⟩ ⟨2, by decide⟩ ⟨14, by decide⟩ (by funext l; revert l; decide)
  have heval : thomObstruction kz3Alg (vecBasis ⟨1, by decide⟩) =
      vecAdd (vecAdd (vecBasis ⟨16, by decide⟩) (vecBasis ⟨15, by decide⟩)) (vecBasis ⟨14, by decide⟩) := by
    unfold thomObstruction
    rw [hSq2_1, hSq4_2, hx3_5, hterm2, hx5_3]
    rfl
  rw [hx3, heval] at heq
  have h14 := congrFun heq ⟨14, by decide⟩
  cases h14

/-! #### Concrete Witness 2: `MSO3Trunc6` (`(𝔽₂[w₂, w₃, U]/(U² - w₃ U))≤₆`, 10 basis monomials) -/

private def msoExps : Fin 10 → Nat × Nat × Nat
  | ⟨0, _⟩ => (0, 0, 0)
  | ⟨1, _⟩ => (1, 0, 0)
  | ⟨2, _⟩ => (0, 0, 1)
  | ⟨3, _⟩ => (0, 1, 0)
  | ⟨4, _⟩ => (2, 0, 0)
  | ⟨5, _⟩ => (1, 0, 1)
  | ⟨6, _⟩ => (1, 1, 0)
  | ⟨7, _⟩ => (0, 1, 1)
  | ⟨8, _⟩ => (0, 2, 0)
  | ⟨9, _⟩ => (3, 0, 0)
  | ⟨_ + 10, h⟩ => absurd h (by omega)

private def msoDeg (i : Fin 10) : Nat :=
  let (a, b, u) := msoExps i
  2 * a + 3 * b + 3 * u

private def msoMulExp (e1 e2 : Nat × Nat × Nat) : Nat × Nat × Nat :=
  let (a1, b1, u1) := e1
  let (a2, b2, u2) := e2
  let b := if u1 + u2 = 2 then b1 + b2 + 1 else b1 + b2
  let u := if u1 + u2 = 2 then 1 else u1 + u2
  (a1 + a2, b, u)

private def msoLookup (e : Nat × Nat × Nat) : VecF2 10 :=
  fun l => decide (msoExps l = e)

private def msoMulB (i j : Fin 10) : VecF2 10 :=
  msoLookup (msoMulExp (msoExps i) (msoExps j))

private def msoSqList : Fin 10 → List (Fin 10)
  | ⟨0, _⟩ => [⟨0, by decide⟩]
  | ⟨1, _⟩ => [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩]
  | ⟨2, _⟩ => [⟨2, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩]
  | ⟨3, _⟩ => [⟨3, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩]
  | ⟨4, _⟩ => [⟨4, by decide⟩, ⟨8, by decide⟩]
  | ⟨5, _⟩ => [⟨5, by decide⟩, ⟨7, by decide⟩]
  | ⟨6, _⟩ => [⟨6, by decide⟩, ⟨8, by decide⟩]
  | ⟨7, _⟩ => [⟨7, by decide⟩]
  | ⟨8, _⟩ => [⟨8, by decide⟩]
  | ⟨9, _⟩ => [⟨9, by decide⟩]
  | ⟨_ + 10, h⟩ => absurd h (by omega)

private def msoSqTotB (i : Fin 10) : VecF2 10 :=
  fun l => (msoSqList i).any (fun k => k == l)

private theorem msoExps_inj : ∀ i j : Fin 10, msoExps i = msoExps j → i = j := by
  decide

private theorem msoMulB_assoc (i j k : Fin 10) :
    vecLin (fun a => msoMulB a k) (msoMulB i j) = vecLin (fun b => msoMulB i b) (msoMulB j k) := by
  have h1 : ∀ x y : Fin 10,
      vecLin (fun a => msoMulB a k) (msoMulB x y) =
      msoLookup (msoMulExp (msoMulExp (msoExps x) (msoExps y)) (msoExps k)) := by
    intro x y
    funext l; dsimp only [vecLin, msoMulB, msoLookup]
    if h : ∃ m : Fin 10, msoExps m = msoMulExp (msoExps x) (msoExps y) then
      rcases h with ⟨m0, hm0⟩
      have hfn : (fun a : Fin 10 => decide (msoExps a = msoMulExp (msoExps x) (msoExps y)) &&
                    decide (msoExps l = msoMulExp (msoExps a) (msoExps k))) =
                 (fun a : Fin 10 => decide (m0 = a) &&
                    decide (msoExps l = msoMulExp (msoExps a) (msoExps k))) := by
        funext a
        if heq : m0 = a then subst heq; simp [hm0]
        else
          have hne : msoExps a ≠ msoMulExp (msoExps x) (msoExps y) :=
            fun h' => heq (msoExps_inj m0 a (hm0.trans h'.symm))
          simp [heq, hne]
      rw [hfn, finFoldXor_basis_gen 10 m0, hm0]
    else
      have h0 : (fun a : Fin 10 => decide (msoExps a = msoMulExp (msoExps x) (msoExps y)) &&
                    decide (msoExps l = msoMulExp (msoExps a) (msoExps k))) =
                (fun _ => false) := by
        funext a
        have hne : msoExps a ≠ msoMulExp (msoExps x) (msoExps y) := fun h' => h ⟨a, h'⟩
        simp [hne]
      rw [h0, finFoldXor_false]
      symm
      apply decide_eq_false
      intro hl
      have hdl_all : ∀ l' : Fin 10, msoDeg l' ≤ 6 := by decide
      have hsum : ∀ (x' y' k' : Fin 10),
          2 * (msoMulExp (msoMulExp (msoExps x') (msoExps y')) (msoExps k')).1 +
          3 * (msoMulExp (msoMulExp (msoExps x') (msoExps y')) (msoExps k')).2.1 +
          3 * (msoMulExp (msoMulExp (msoExps x') (msoExps y')) (msoExps k')).2.2 =
          msoDeg x' + msoDeg y' + msoDeg k' := by decide
      have hex : ∀ (x' y' : Fin 10), msoDeg x' + msoDeg y' ≤ 6 →
          ∃ m : Fin 10, msoExps m = msoMulExp (msoExps x') (msoExps y') := by decide
      have hdl := hdl_all l
      have hs := hsum x y k
      have hdl' : 2 * (msoExps l).1 + 3 * (msoExps l).2.1 + 3 * (msoExps l).2.2 ≤ 6 := hdl
      rw [hl] at hdl'
      exact h (hex x y (by omega))
  have hcomm_i : (fun b => msoMulB i b) = (fun b => msoMulB b i) := by
    funext b l; revert i b l; decide
  rw [h1 i j, hcomm_i]
  have h2 : vecLin (fun b => msoMulB b i) (msoMulB j k) =
      msoLookup (msoMulExp (msoMulExp (msoExps j) (msoExps k)) (msoExps i)) := by
    -- same argument with (j, k, i)
    funext l; dsimp only [vecLin, msoMulB, msoLookup]
    if h : ∃ m : Fin 10, msoExps m = msoMulExp (msoExps j) (msoExps k) then
      rcases h with ⟨m0, hm0⟩
      have hfn : (fun a : Fin 10 => decide (msoExps a = msoMulExp (msoExps j) (msoExps k)) &&
                    decide (msoExps l = msoMulExp (msoExps a) (msoExps i))) =
                 (fun a : Fin 10 => decide (m0 = a) &&
                    decide (msoExps l = msoMulExp (msoExps a) (msoExps i))) := by
        funext a
        if heq : m0 = a then subst heq; simp [hm0]
        else
          have hne : msoExps a ≠ msoMulExp (msoExps j) (msoExps k) :=
            fun h' => heq (msoExps_inj m0 a (hm0.trans h'.symm))
          simp [heq, hne]
      rw [hfn, finFoldXor_basis_gen 10 m0, hm0]
    else
      have h0 : (fun a : Fin 10 => decide (msoExps a = msoMulExp (msoExps j) (msoExps k)) &&
                    decide (msoExps l = msoMulExp (msoExps a) (msoExps i))) =
                (fun _ => false) := by
        funext a
        have hne : msoExps a ≠ msoMulExp (msoExps j) (msoExps k) := fun h' => h ⟨a, h'⟩
        simp [hne]
      rw [h0, finFoldXor_false]
      symm
      apply decide_eq_false
      intro hl
      have hdl_all : ∀ l' : Fin 10, msoDeg l' ≤ 6 := by decide
      have hsum : ∀ (j' k' i' : Fin 10),
          2 * (msoMulExp (msoMulExp (msoExps j') (msoExps k')) (msoExps i')).1 +
          3 * (msoMulExp (msoMulExp (msoExps j') (msoExps k')) (msoExps i')).2.1 +
          3 * (msoMulExp (msoMulExp (msoExps j') (msoExps k')) (msoExps i')).2.2 =
          msoDeg j' + msoDeg k' + msoDeg i' := by decide
      have hex : ∀ (j' k' : Fin 10), msoDeg j' + msoDeg k' ≤ 6 →
          ∃ m : Fin 10, msoExps m = msoMulExp (msoExps j') (msoExps k') := by decide
      have hdl := hdl_all l
      have hs := hsum j k i
      have hdl' : 2 * (msoExps l).1 + 3 * (msoExps l).2.1 + 3 * (msoExps l).2.2 ≤ 6 := hdl
      rw [hl] at hdl'
      exact h (hex j k (by omega))
  rw [h2]
  have heq_exp : ∀ i' j' k' : Fin 10,
      msoMulExp (msoMulExp (msoExps i') (msoExps j')) (msoExps k') =
      msoMulExp (msoMulExp (msoExps j') (msoExps k')) (msoExps i') := by decide
  rw [heq_exp i j k]

private theorem msoSqList_nodup : ∀ i : Fin 10, (msoSqList i).Nodup := by
  decide

private theorem msoSqTotB_mul_fast (i j : Fin 10) (h : msoDeg i + msoDeg j ≤ 6) :
    vecLin msoSqTotB (msoMulB i j) = vecBilin msoMulB (msoSqTotB i) (msoSqTotB j) := by
  have hprod : ∃ m : Fin 10, msoExps m = msoMulExp (msoExps i) (msoExps j) := by
    revert i j h; decide
  rcases hprod with ⟨m, hm⟩
  have hmul_eq : msoMulB i j = vecBasis m := by
    funext l; dsimp only [msoMulB, msoLookup, vecBasis]
    if heq : m = l then subst heq; simp [hm]
    else
      have hne : msoExps l ≠ msoMulExp (msoExps i) (msoExps j) :=
        fun h' => heq (msoExps_inj m l (hm.trans h'.symm))
      simp [heq, hne]
  funext l
  rw [hmul_eq]
  have hLHS : vecLin msoSqTotB (vecBasis m) l = msoSqTotB m l := by
    dsimp only [vecLin, vecBasis]
    exact finFoldXor_basis_gen 10 m (fun k => msoSqTotB k l)
  have hRHS : vecBilin msoMulB (msoSqTotB i) (msoSqTotB j) l =
      listFoldXor (fun a => listFoldXor (fun b => msoMulB a b l) (msoSqList j)) (msoSqList i) := by
    dsimp only [vecBilin]
    rw [vecLin_eq_listFold _ (msoSqList i) (msoSqList_nodup i) (msoSqTotB i) (fun _ => rfl) l]
    have hinner : ∀ a : Fin 10,
        vecLin (msoMulB a) (msoSqTotB j) l = listFoldXor (fun b => msoMulB a b l) (msoSqList j) :=
      fun a => vecLin_eq_listFold (msoMulB a) (msoSqList j) (msoSqList_nodup j) (msoSqTotB j) (fun _ => rfl) l
    have hfold : ∀ (xs : List (Fin 10)) (f g : Fin 10 → Bool),
        (∀ a, f a = g a) → listFoldXor f xs = listFoldXor g xs := by
      intro xs f g hfg
      induction xs with
      | nil => rfl
      | cons x xs ih => dsimp only [listFoldXor]; rw [hfg x, ih]
    exact hfold (msoSqList i) _ _ hinner
  rw [hLHS, hRHS]
  have hcheck : ∀ (i j m l : Fin 10),
      msoExps m = msoMulExp (msoExps i) (msoExps j) →
      msoSqTotB m l = listFoldXor (fun a => listFoldXor (fun b => msoMulB a b l) (msoSqList j)) (msoSqList i) := by
    decide
  exact hcheck i j m l hm

private def mso3Spec : FinSteenrodSpec 10 where
  maxDeg := 6
  deg := msoDeg
  deg_le := by decide
  mulB := msoMulB
  mulB_deg := by decide
  mulB_comm i j := by funext l; revert i j l; decide
  mulB_assoc := msoMulB_assoc
  sqTotB := msoSqTotB
  sqTotB_minDeg := by decide
  sqTotB_maxDeg := by decide
  sqTotB_zero i := by funext l; revert i l; decide
  sqTotB_top i := by funext l; revert i l; decide
  sqTotB_mul := msoSqTotB_mul_fast

private def mso3Alg : GradedF2SteenrodAlg := mkFinSteenrodAlg mso3Spec

private def mso3WuThom : WuThomMSO3 mso3Alg where
  U := vecBasis ⟨2, by decide⟩
  w2 := vecBasis ⟨1, by decide⟩
  w3 := vecBasis ⟨3, by decide⟩
  U_deg i hi := by
    have h : (⟨2, by decide⟩ : Fin 10) = i := of_decide_eq_true hi
    rw [← h]; rfl
  w2_deg i hi := by
    have h : (⟨1, by decide⟩ : Fin 10) = i := of_decide_eq_true hi
    rw [← h]; rfl
  w3_deg i hi := by
    have h : (⟨3, by decide⟩ : Fin 10) = i := of_decide_eq_true hi
    rw [← h]; rfl
  Sq1_U := by funext l; dsimp only [mso3Alg, mkFinSteenrodAlg, mso3Spec]; revert l; decide
  Sq2_U := by funext l; dsimp only [mso3Alg, mkFinSteenrodAlg, mso3Spec]; revert l; decide
  Sq3_U := by funext l; dsimp only [mso3Alg, mkFinSteenrodAlg, mso3Spec]; revert l; decide
  Sq1_w2 := by funext l; dsimp only [mso3Alg, mkFinSteenrodAlg, mso3Spec]; revert l; decide

private theorem mso3_nontrivial :
    mso3WuThom.U ≠ mso3Alg.zero ∧
    mso3Alg.Sq 2 mso3WuThom.U ≠ mso3Alg.zero ∧
    mso3Alg.Sq 3 mso3WuThom.U ≠ mso3Alg.zero ∧
    thomObstruction mso3Alg mso3WuThom.U = mso3Alg.zero := by
  refine ⟨?_, ?_, ?_, (part1_wu_thom_vanishing mso3Alg mso3WuThom).2⟩
  · intro h
    have h2 := congrFun h ⟨2, by decide⟩
    have ht : mso3WuThom.U ⟨2, by decide⟩ = true := by decide
    rw [ht] at h2; cases h2
  · intro h
    have h5 := congrFun h ⟨5, by decide⟩
    have ht : mso3Alg.Sq 2 mso3WuThom.U ⟨5, by decide⟩ = true := by decide
    rw [ht] at h5; cases h5
  · intro h
    have h7 := congrFun h ⟨7, by decide⟩
    have ht : mso3Alg.Sq 3 mso3WuThom.U ⟨7, by decide⟩ = true := by decide
    rw [ht] at h7; cases h7

end OMA.P_mo_463204

/-- Complete constructive proof of `OMA.S_mo_463204.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_463204.main := by
  refine ⟨OMA.P_mo_463204.part1_wu_thom_vanishing,
          OMA.P_mo_463204.part2_parity_invariance,
          OMA.P_mo_463204.part3_obstruction, ?_⟩
  constructor
  · refine ⟨OMA.P_mo_463204.ZGrp, OMA.P_mo_463204.kz3Alg, OMA.P_mo_463204.kz3Red2, (1 : Int),
            OMA.P_mo_463204.kz3_obstruction_nontrivial.1,
            OMA.P_mo_463204.kz3_obstruction_nontrivial.2, ?_⟩
    exact OMA.P_mo_463204.part3_obstruction
      OMA.P_mo_463204.ZGrp OMA.P_mo_463204.kz3Alg OMA.P_mo_463204.kz3Red2 (1 : Int)
      OMA.P_mo_463204.kz3_obstruction_nontrivial.2
  · exact ⟨OMA.P_mo_463204.mso3Alg, OMA.P_mo_463204.mso3WuThom, OMA.P_mo_463204.mso3_nontrivial⟩
