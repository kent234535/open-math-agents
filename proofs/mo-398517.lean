import OMAStatements.S_mo_398517

/-!
# Proof of mo-398517: Character stack and character variety

Purely constructive proof (axioms `[propext, Quot.sound]`, zero custom structures) of
the main theorem for mo-398517.
-/

namespace OMA.P_mo_398517

open OMA.S_mo_398517

section RingAndMatrixHelpers

variable {K : Type*} [CommRing K]

private lemma neg_mul_r (a b : K) : (-a) * b = -(a * b) := by
  have h : (-a) * b + a * b = 0 := by
    rw [← add_mul, neg_add_cancel, zero_mul]
  calc (-a) * b = (-a) * b + 0 := (add_zero _).symm
    _ = (-a) * b + (a * b + -(a * b)) := by rw [add_neg_cancel]
    _ = ((-a) * b + a * b) + -(a * b) := (add_assoc _ _ _).symm
    _ = 0 + -(a * b) := by rw [h]
    _ = -(a * b) := zero_add _

private lemma mul_neg_r (a b : K) : a * (-b) = -(a * b) := by
  rw [mul_comm, neg_mul_r, mul_comm]

private lemma neg_add_r (a b : K) : -(a + b) = -a + -b := by
  have h : (a + b) + (-a + -b) = 0 := by
    calc (a + b) + (-a + -b) = (a + -a) + (b + -b) := by
          rw [add_assoc, ← add_assoc b (-a), add_comm b (-a), add_assoc (-a) b, ← add_assoc]
      _ = 0 + 0 := by rw [add_neg_cancel, add_neg_cancel]
      _ = 0 := add_zero 0
  calc -(a + b) = -(a + b) + 0 := (add_zero _).symm
    _ = -(a + b) + ((a + b) + (-a + -b)) := by rw [h]
    _ = (-(a + b) + (a + b)) + (-a + -b) := (add_assoc _ _ _).symm
    _ = 0 + (-a + -b) := by rw [neg_add_cancel]
    _ = -a + -b := zero_add _

private lemma neg_neg_r (a : K) : -(-a) = a := by
  calc -(-a) = -(-a) + 0 := (add_zero _).symm
    _ = -(-a) + (-a + a) := by rw [neg_add_cancel]
    _ = (-(-a) + -a) + a := (add_assoc _ _ _).symm
    _ = 0 + a := by rw [neg_add_cancel]
    _ = a := zero_add _

private lemma neg_zero_r : -(0 : K) = 0 := by
  calc -(0 : K) = -0 + 0 := (add_zero _).symm
    _ = 0 := neg_add_cancel 0

private lemma sub_self_r (a : K) : a - a = 0 := by
  rw [sub_eq_add_neg, add_neg_cancel]

private lemma sub_zero_r (a : K) : a - 0 = a := by
  rw [sub_eq_add_neg, neg_zero_r, add_zero]

private lemma sub_eq_zero_iff_eq_r (a b : K) (h : a - b = 0) : a = b := by
  calc a = a + 0 := (add_zero a).symm
    _ = a + (-b + b) := by rw [neg_add_cancel]
    _ = (a + -b) + b := (add_assoc a (-b) b).symm
    _ = (a - b) + b := by rw [sub_eq_add_neg]
    _ = 0 + b := by rw [h]
    _ = b := zero_add b

private lemma add_left_cancel_r {a b c : K} (h : a + b = a + c) : b = c := by
  calc b = (-a + a) + b := by rw [neg_add_cancel, zero_add]
    _ = -a + (a + b) := add_assoc _ _ _
    _ = -a + (a + c) := by rw [h]
    _ = (-a + a) + c := (add_assoc _ _ _).symm
    _ = c := by rw [neg_add_cancel, zero_add]

private lemma add_swap4 (a b c d : K) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [add_assoc, ← add_assoc b c d, add_comm b c, add_assoc c b d, ← add_assoc]

omit [CommRing K] in
private lemma mat2_ext {M N : Fin 2 → Fin 2 → K}
    (h00 : M ⟨0, Nat.zero_lt_two⟩ ⟨0, Nat.zero_lt_two⟩ = N ⟨0, Nat.zero_lt_two⟩ ⟨0, Nat.zero_lt_two⟩)
    (h01 : M ⟨0, Nat.zero_lt_two⟩ ⟨1, Nat.one_lt_two⟩ = N ⟨0, Nat.zero_lt_two⟩ ⟨1, Nat.one_lt_two⟩)
    (h10 : M ⟨1, Nat.one_lt_two⟩ ⟨0, Nat.zero_lt_two⟩ = N ⟨1, Nat.one_lt_two⟩ ⟨0, Nat.zero_lt_two⟩)
    (h11 : M ⟨1, Nat.one_lt_two⟩ ⟨1, Nat.one_lt_two⟩ = N ⟨1, Nat.one_lt_two⟩ ⟨1, Nat.one_lt_two⟩) :
    M = N := by
  funext i j
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => exact h00
  | ⟨0, _⟩, ⟨1, _⟩ => exact h01
  | ⟨1, _⟩, ⟨0, _⟩ => exact h10
  | ⟨1, _⟩, ⟨1, _⟩ => exact h11

private lemma mat2Mul_assoc (M N P : Fin 2 → Fin 2 → K) :
    mat2Mul (mat2Mul M N) P = mat2Mul M (mat2Mul N P) := by
  funext i j
  simp only [mat2Mul, add_mul, mul_add, mul_assoc]
  exact add_swap4 _ _ _ _

private lemma mat2Mul_one_left (M : Fin 2 → Fin 2 → K) : mat2Mul mat2One M = M := by
  refine mat2_ext ?_ ?_ ?_ ?_ <;>
    simp only [mat2Mul, mat2One, mat2, ↓reduceIte, Nat.one_ne_zero, one_mul, zero_mul,
      add_zero, zero_add]

private lemma mat2Mul_one_right (M : Fin 2 → Fin 2 → K) : mat2Mul M mat2One = M := by
  refine mat2_ext ?_ ?_ ?_ ?_ <;>
    simp only [mat2Mul, mat2One, mat2, ↓reduceIte, Nat.one_ne_zero, mul_one, mul_zero,
      add_zero, zero_add]

private lemma mat2Tr_mul_comm (M N : Fin 2 → Fin 2 → K) :
    mat2Tr (mat2Mul M N) = mat2Tr (mat2Mul N M) := by
  simp only [mat2Tr, mat2Mul]
  rw [mul_comm (M ⟨0, _⟩ ⟨0, _⟩) (N ⟨0, _⟩ ⟨0, _⟩),
    mul_comm (M ⟨0, _⟩ ⟨1, _⟩) (N ⟨1, _⟩ ⟨0, _⟩),
    mul_comm (M ⟨1, _⟩ ⟨0, _⟩) (N ⟨0, _⟩ ⟨1, _⟩),
    mul_comm (M ⟨1, _⟩ ⟨1, _⟩) (N ⟨1, _⟩ ⟨1, _⟩)]
  exact add_swap4 _ _ _ _

private lemma mat2Det_one : mat2Det (mat2One : Fin 2 → Fin 2 → K) = 1 := by
  simp only [mat2Det, mat2One, mat2, ↓reduceIte, Nat.one_ne_zero, mul_one, mul_zero, sub_zero_r]

private lemma mat2Det_mul (M N : Fin 2 → Fin 2 → K) :
    mat2Det (mat2Mul M N) = mat2Det M * mat2Det N := by
  let a := M ⟨0, Nat.zero_lt_two⟩ ⟨0, Nat.zero_lt_two⟩
  let b := M ⟨0, Nat.zero_lt_two⟩ ⟨1, Nat.one_lt_two⟩
  let c := M ⟨1, Nat.one_lt_two⟩ ⟨0, Nat.zero_lt_two⟩
  let d := M ⟨1, Nat.one_lt_two⟩ ⟨1, Nat.one_lt_two⟩
  let p := N ⟨0, Nat.zero_lt_two⟩ ⟨0, Nat.zero_lt_two⟩
  let q := N ⟨0, Nat.zero_lt_two⟩ ⟨1, Nat.one_lt_two⟩
  let r := N ⟨1, Nat.one_lt_two⟩ ⟨0, Nat.zero_lt_two⟩
  let s := N ⟨1, Nat.one_lt_two⟩ ⟨1, Nat.one_lt_two⟩
  change (a * p + b * r) * (c * q + d * s) - (a * q + b * s) * (c * p + d * r) =
    (a * d - b * c) * (p * s - q * r)
  have h1 : (a * p) * (c * q) = (a * q) * (c * p) := by
    rw [mul_assoc, ← mul_assoc p c q, mul_comm p c, mul_assoc c p q, mul_comm p q,
      ← mul_assoc c q p, mul_comm c q, mul_assoc q c p, ← mul_assoc]
  have h2 : (b * r) * (d * s) = (b * s) * (d * r) := by
    rw [mul_assoc, ← mul_assoc r d s, mul_comm r d, mul_assoc d r s, mul_comm r s,
      ← mul_assoc d s r, mul_comm d s, mul_assoc s d r, ← mul_assoc]
  have h3 : (a * p) * (d * s) = (a * d) * (p * s) := by
    rw [mul_assoc, ← mul_assoc p d s, mul_comm p d, mul_assoc d p s, ← mul_assoc]
  have h4 : (b * r) * (c * q) = (b * c) * (q * r) := by
    rw [mul_assoc, ← mul_assoc r c q, mul_comm r c, mul_assoc c r q, mul_comm r q, ← mul_assoc]
  have h5 : (a * q) * (d * r) = (a * d) * (q * r) := by
    rw [mul_assoc, ← mul_assoc q d r, mul_comm q d, mul_assoc d q r, ← mul_assoc]
  have h6 : (b * s) * (c * p) = (b * c) * (p * s) := by
    rw [mul_assoc, ← mul_assoc s c p, mul_comm s c, mul_assoc c s p, mul_comm s p, ← mul_assoc]
  simp only [sub_eq_add_neg, add_mul, mul_add, neg_mul_r, mul_neg_r, neg_neg_r, neg_add_r]
  rw [h1, h2, h3, h4, h5, h6]
  have hcancel : ∀ x y u v w z : K,
      ((x + y) + (u + v)) + ((-(x) + -(w)) + (-(z) + -(v))) =
      (u + -(w)) + (-(z) + y) := by
    intro x y u v w z
    calc ((x + y) + (u + v)) + ((-(x) + -(w)) + (-(z) + -(v)))
        = ((x + -(x)) + (y + -(w))) + ((u + -(z)) + (v + -(v))) := by
          rw [add_swap4 (x + y) (u + v) (-x + -w) (-z + -v),
            add_swap4 x y (-x) (-w), add_swap4 u v (-z) (-v)]
      _ = (0 + (y + -(w))) + ((u + -(z)) + 0) := by
          rw [add_neg_cancel, add_neg_cancel]
      _ = (y + -(w)) + (-(z) + u) := by
          rw [zero_add, add_zero, add_comm u (-z)]
      _ = (u + -(w)) + (-(z) + y) := by
          rw [add_swap4 y (-w) (-z) u, add_comm (y + -z) (-w + u), add_comm (-w) u, add_comm y (-z)]
  rw [hcancel]

end RingAndMatrixHelpers

section Part1_ConjugationAndInvariants

variable {K : Type*} [CommRing K]

private lemma mat2Conj_one {P PInv : Fin 2 → Fin 2 → K} (hP : isInvPair P PInv) :
    mat2Conj P PInv mat2One = mat2One := by
  unfold mat2Conj
  rw [mat2Mul_one_right, hP.1]

private lemma mat2Conj_mul {P PInv : Fin 2 → Fin 2 → K} (hP : isInvPair P PInv)
    (M N : Fin 2 → Fin 2 → K) :
    mat2Conj P PInv (mat2Mul M N) = mat2Mul (mat2Conj P PInv M) (mat2Conj P PInv N) := by
  unfold mat2Conj
  calc mat2Mul (mat2Mul P (mat2Mul M N)) PInv
      = mat2Mul (mat2Mul P (mat2Mul M (mat2Mul mat2One N))) PInv := by rw [mat2Mul_one_left]
    _ = mat2Mul (mat2Mul P (mat2Mul M (mat2Mul (mat2Mul PInv P) N))) PInv := by rw [hP.2]
    _ = mat2Mul (mat2Mul (mat2Mul P M) PInv) (mat2Mul (mat2Mul P N) PInv) := by
        simp only [mat2Mul_assoc]

private lemma mat2Conj_invPair {P PInv M MInv : Fin 2 → Fin 2 → K}
    (hP : isInvPair P PInv) (hM : isInvPair M MInv) :
    isInvPair (mat2Conj P PInv M) (mat2Conj P PInv MInv) := by
  refine ⟨?_, ?_⟩
  · rw [← mat2Conj_mul hP, hM.1, mat2Conj_one hP]
  · rw [← mat2Conj_mul hP, hM.2, mat2Conj_one hP]

private lemma mat2Conj_comm {P PInv A AInv B BInv : Fin 2 → Fin 2 → K}
    (hP : isInvPair P PInv) :
    mat2Conj P PInv (mat2Comm A AInv B BInv) =
    mat2Comm (mat2Conj P PInv A) (mat2Conj P PInv AInv)
             (mat2Conj P PInv B) (mat2Conj P PInv BInv) := by
  unfold mat2Comm
  rw [mat2Conj_mul hP, mat2Conj_mul hP, mat2Conj_mul hP]

private lemma mat2Prod_conj {P PInv : Fin 2 → Fin 2 → K} (hP : isInvPair P PInv)
    (g : ℕ) (f : ℕ → Fin 2 → Fin 2 → K) :
    mat2Prod g (fun k => mat2Conj P PInv (f k)) = mat2Conj P PInv (mat2Prod g f) := by
  induction g with
  | zero => exact (mat2Conj_one hP).symm
  | succ m ih =>
    simp only [mat2Prod, ih, ← mat2Conj_mul hP]

private lemma part1_conj (P PInv : Fin 2 → Fin 2 → K) (hP : isInvPair P PInv) :
    (∀ (g : ℕ) (A AInv B BInv : ℕ → Fin 2 → Fin 2 → K),
      isSurfaceRep g A AInv B BInv →
      isSurfaceRep g
        (fun k => mat2Conj P PInv (A k))
        (fun k => mat2Conj P PInv (AInv k))
        (fun k => mat2Conj P PInv (B k))
        (fun k => mat2Conj P PInv (BInv k))) ∧
    (∀ (M N : Fin 2 → Fin 2 → K),
      mat2Tr (mat2Conj P PInv M) = mat2Tr M ∧
      mat2Det (mat2Conj P PInv M) = mat2Det M ∧
      mat2Tr (mat2Mul (mat2Conj P PInv M) (mat2Conj P PInv N)) = mat2Tr (mat2Mul M N)) := by
  refine ⟨?_, ?_⟩
  · intro g A AInv B BInv ⟨hinv, hprod⟩
    refine ⟨?_, ?_⟩
    · intro k hk
      exact ⟨mat2Conj_invPair hP (hinv k hk).1, mat2Conj_invPair hP (hinv k hk).2⟩
    · have hfun :
          (fun k => mat2Comm (mat2Conj P PInv (A k)) (mat2Conj P PInv (AInv k))
                             (mat2Conj P PInv (B k)) (mat2Conj P PInv (BInv k))) =
          (fun k => mat2Conj P PInv (mat2Comm (A k) (AInv k) (B k) (BInv k))) := by
        funext k
        exact (mat2Conj_comm hP).symm
      rw [hfun, mat2Prod_conj hP, hprod, mat2Conj_one hP]
  · intro M N
    have htr : ∀ X : Fin 2 → Fin 2 → K, mat2Tr (mat2Conj P PInv X) = mat2Tr X := by
      intro X
      unfold mat2Conj
      rw [mat2Tr_mul_comm, ← mat2Mul_assoc, hP.2, mat2Mul_one_left]
    refine ⟨htr M, ?_, ?_⟩
    · unfold mat2Conj
      rw [mat2Det_mul, mat2Det_mul, mul_comm (mat2Det P) (mat2Det M), mul_assoc,
        ← mat2Det_mul, hP.1, mat2Det_one, mul_one]
    · rw [← mat2Conj_mul hP, htr]

end Part1_ConjugationAndInvariants

section Part2_NonClosedOrbits

variable {K : Type*} [CommRing K]

private lemma unipShear_inv (t : K) : isInvPair (unipShear t) (unipShear (-t)) := by
  refine ⟨?_, ?_⟩
  · refine mat2_ext ?_ ?_ ?_ ?_ <;>
      simp only [mat2Mul, unipShear, mat2One, mat2, ↓reduceIte, Nat.one_ne_zero,
        one_mul, mul_one, mul_zero, zero_mul, add_zero, zero_add, neg_add_cancel]
  · refine mat2_ext ?_ ?_ ?_ ?_ <;>
      simp only [mat2Mul, unipShear, mat2One, mat2, ↓reduceIte, Nat.one_ne_zero,
        one_mul, mul_one, mul_zero, zero_mul, add_zero, zero_add, add_neg_cancel]

private lemma mat2Comm_one_right {A AInv : Fin 2 → Fin 2 → K} (hA : isInvPair A AInv) :
    mat2Comm A AInv mat2One mat2One = mat2One := by
  unfold mat2Comm
  rw [mat2Mul_one_right, mat2Mul_one_right, hA.1]

private lemma part2_genus1 (h10 : (1 : K) ≠ 0) :
    isSurfaceRep 1 (fun _ => (mat2One : Fin 2 → Fin 2 → K)) (fun _ => mat2One)
                   (fun _ => mat2One) (fun _ => mat2One) ∧
    isSurfaceRep 1 (fun _ => unipShear (1 : K)) (fun _ => unipShear (-1 : K))
                   (fun _ => mat2One) (fun _ => mat2One) ∧
    mat2Tr (unipShear (1 : K)) = mat2Tr (mat2One : Fin 2 → Fin 2 → K) ∧
    mat2Det (unipShear (1 : K)) = mat2Det (mat2One : Fin 2 → Fin 2 → K) ∧
    (∀ t tInv : K, t * tInv = 1 →
      mat2Conj (diag2 t 1) (diag2 tInv 1) (unipShear 1) = unipShear t) ∧
    (∀ P PInv : Fin 2 → Fin 2 → K, isInvPair P PInv →
      mat2Conj P PInv mat2One ≠ unipShear 1) ∧
    (∀ P : Fin 2 → Fin 2 → K,
      (mat2Mul P (unipShear 1) = mat2Mul (unipShear 1) P) ↔
        (P ⟨1, Nat.one_lt_two⟩ ⟨0, Nat.zero_lt_two⟩ = 0 ∧
         P ⟨0, Nat.zero_lt_two⟩ ⟨0, Nat.zero_lt_two⟩ = P ⟨1, Nat.one_lt_two⟩ ⟨1, Nat.one_lt_two⟩)) ∧
    (∀ a d : K, a ≠ d →
      mat2Mul (diag2 a d) mat2One = mat2Mul mat2One (diag2 a d) ∧
      mat2Mul (diag2 a d) (unipShear 1) ≠ mat2Mul (unipShear 1) (diag2 a d)) := by
  have h1inv : isInvPair (mat2One : Fin 2 → Fin 2 → K) mat2One :=
    ⟨mat2Mul_one_left _, mat2Mul_one_left _⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ _ => ⟨h1inv, h1inv⟩, ?_⟩
    simp only [mat2Prod, mat2Comm_one_right h1inv, mat2Mul_one_left]
  · refine ⟨fun _ _ => ⟨unipShear_inv 1, h1inv⟩, ?_⟩
    simp only [mat2Prod, mat2Mul_one_left]
    exact mat2Comm_one_right (unipShear_inv 1)
  · rfl
  · simp only [mat2Det, unipShear, mat2One, mat2, ↓reduceIte, Nat.one_ne_zero, mul_zero]
  · intro t tInv ht
    refine mat2_ext ?_ ?_ ?_ ?_ <;>
      simp only [mat2Conj, mat2Mul, diag2, unipShear, mat2, ↓reduceIte, Nat.one_ne_zero,
        mul_one, zero_mul, mul_zero, add_zero, zero_add, ht]
  · intro P PInv hP heq
    rw [mat2Conj_one hP] at heq
    have h01 := congrFun (congrFun heq ⟨0, Nat.zero_lt_two⟩) ⟨1, Nat.one_lt_two⟩
    simp only [mat2One, unipShear, mat2, ↓reduceIte, Nat.one_ne_zero] at h01
    exact h10 h01.symm
  · intro P
    constructor
    · intro hcomm
      have h00 := congrFun (congrFun hcomm ⟨0, Nat.zero_lt_two⟩) ⟨0, Nat.zero_lt_two⟩
      have h01 := congrFun (congrFun hcomm ⟨0, Nat.zero_lt_two⟩) ⟨1, Nat.one_lt_two⟩
      simp only [mat2Mul, unipShear, mat2, ↓reduceIte, Nat.one_ne_zero,
        mul_one, one_mul, mul_zero, add_zero] at h00 h01
      have hp10 : P ⟨1, Nat.one_lt_two⟩ ⟨0, Nat.zero_lt_two⟩ = 0 := by
        have h' : P ⟨0, Nat.zero_lt_two⟩ ⟨0, Nat.zero_lt_two⟩ + 0 =
            P ⟨0, Nat.zero_lt_two⟩ ⟨0, Nat.zero_lt_two⟩ + P ⟨1, Nat.one_lt_two⟩ ⟨0, Nat.zero_lt_two⟩ := by
          rw [add_zero]; exact h00
        exact (add_left_cancel_r h').symm
      have hp00 : P ⟨0, Nat.zero_lt_two⟩ ⟨0, Nat.zero_lt_two⟩ =
          P ⟨1, Nat.one_lt_two⟩ ⟨1, Nat.one_lt_two⟩ := by
        rw [add_comm (P ⟨0, Nat.zero_lt_two⟩ ⟨0, Nat.zero_lt_two⟩) (P ⟨0, Nat.zero_lt_two⟩ ⟨1, Nat.one_lt_two⟩)] at h01
        exact add_left_cancel_r h01
      exact ⟨hp10, hp00⟩
    · rintro ⟨hp10, hp00⟩
      refine mat2_ext ?_ ?_ ?_ ?_
      · simp only [mat2Mul, unipShear, mat2, ↓reduceIte, Nat.one_ne_zero,
          mul_one, one_mul, mul_zero, hp10, add_zero]
      · simp only [mat2Mul, unipShear, mat2, ↓reduceIte, Nat.one_ne_zero,
          mul_one, one_mul, hp00, add_comm]
      · simp only [mat2Mul, unipShear, mat2, ↓reduceIte, Nat.one_ne_zero,
          mul_one, mul_zero, zero_mul, hp10, add_zero]
      · simp only [mat2Mul, unipShear, mat2, ↓reduceIte, Nat.one_ne_zero,
          mul_one, one_mul, zero_mul, hp10, zero_add]
  · intro a d hne
    refine ⟨?_, ?_⟩
    · rw [mat2Mul_one_right, mat2Mul_one_left]
    · intro hcomm
      have h01 := congrFun (congrFun hcomm ⟨0, Nat.zero_lt_two⟩) ⟨1, Nat.one_lt_two⟩
      simp only [mat2Mul, diag2, unipShear, mat2, ↓reduceIte, Nat.one_ne_zero,
        mul_one, one_mul, mul_zero, add_zero, zero_add] at h01
      exact hne h01

end Part2_NonClosedOrbits

section Part3_CentralGerbe

variable {K : Type*} [CommRing K]

private lemma reg_cancel_dir {u v x : K} (hreg : ∀ z : K, (u - v) * z = 0 → z = 0)
    (heq : x * v = u * x) : x = 0 := by
  apply hreg
  rw [sub_eq_add_neg, add_mul, neg_mul_r, mul_comm v x, heq, add_neg_cancel]

private lemma reg_cancel_symm {u v x : K} (hreg : ∀ z : K, (u - v) * z = 0 → z = 0)
    (heq : x * u = v * x) : x = 0 := by
  apply hreg
  rw [sub_eq_add_neg, add_mul, neg_mul_r, mul_comm u x, heq, add_neg_cancel]

private lemma part3_gerbe (a aInv d dInv : K)
    (ha : a * aInv = 1) (hd : d * dInv = 1)
    (hreg : ∀ x : K, (a - d) * x = 0 → x = 0) :
    let A : ℕ → Fin 2 → Fin 2 → K := fun k => if k = 0 then diag2 a d else swapMat
    let AInv : ℕ → Fin 2 → Fin 2 → K := fun k => if k = 0 then diag2 aInv dInv else swapMat
    isSurfaceRep 2 A AInv (fun _ => mat2One) (fun _ => mat2One) ∧
    (∀ P : Fin 2 → Fin 2 → K,
      (mat2Mul P (diag2 a d) = mat2Mul (diag2 a d) P ∧
       mat2Mul P swapMat = mat2Mul swapMat P) ↔
      (∃ c : K, P = diag2 c c)) := by
  dsimp only
  have h1inv : isInvPair (mat2One : Fin 2 → Fin 2 → K) mat2One :=
    ⟨mat2Mul_one_left _, mat2Mul_one_left _⟩
  have hdiag : isInvPair (diag2 a d) (diag2 aInv dInv) := by
    refine ⟨?_, ?_⟩
    · refine mat2_ext ?_ ?_ ?_ ?_ <;>
        simp only [mat2Mul, diag2, mat2One, mat2, ↓reduceIte, Nat.one_ne_zero,
          zero_mul, mul_zero, add_zero, zero_add, ha, hd]
    · refine mat2_ext ?_ ?_ ?_ ?_ <;>
        simp only [mat2Mul, diag2, mat2One, mat2, ↓reduceIte, Nat.one_ne_zero,
          zero_mul, mul_zero, add_zero, zero_add, mul_comm aInv a, mul_comm dInv d, ha, hd]
  have hswap : isInvPair (swapMat : Fin 2 → Fin 2 → K) swapMat := by
    refine ⟨?_, ?_⟩ <;>
    · refine mat2_ext ?_ ?_ ?_ ?_ <;>
        simp only [mat2Mul, swapMat, mat2One, mat2, ↓reduceIte, Nat.one_ne_zero,
          one_mul, zero_mul, add_zero, zero_add]
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro k _
      by_cases hk : k = 0
      · simp only [hk, ↓reduceIte]; exact ⟨hdiag, h1inv⟩
      · simp only [hk, ↓reduceIte]; exact ⟨hswap, h1inv⟩
    · simp only [mat2Prod, ↓reduceIte, Nat.one_ne_zero,
        mat2Comm_one_right hdiag, mat2Comm_one_right hswap, mat2Mul_one_left]
  · intro P
    constructor
    · rintro ⟨hD, hS⟩
      have h01 := congrFun (congrFun hD ⟨0, Nat.zero_lt_two⟩) ⟨1, Nat.one_lt_two⟩
      have h10 := congrFun (congrFun hD ⟨1, Nat.one_lt_two⟩) ⟨0, Nat.zero_lt_two⟩
      simp only [mat2Mul, diag2, mat2, ↓reduceIte, Nat.one_ne_zero,
        zero_mul, mul_zero, add_zero, zero_add] at h01 h10
      have hp01 : P ⟨0, Nat.zero_lt_two⟩ ⟨1, Nat.one_lt_two⟩ = 0 := reg_cancel_dir hreg h01
      have hp10 : P ⟨1, Nat.one_lt_two⟩ ⟨0, Nat.zero_lt_two⟩ = 0 := reg_cancel_symm hreg h10
      have hs01 := congrFun (congrFun hS ⟨0, Nat.zero_lt_two⟩) ⟨1, Nat.one_lt_two⟩
      simp only [mat2Mul, swapMat, mat2, ↓reduceIte, Nat.one_ne_zero,
        mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add] at hs01
      refine ⟨P ⟨0, Nat.zero_lt_two⟩ ⟨0, Nat.zero_lt_two⟩, ?_⟩
      refine mat2_ext ?_ ?_ ?_ ?_
      · rfl
      · exact hp01
      · exact hp10
      · exact hs01.symm
    · rintro ⟨c, rfl⟩
      refine ⟨?_, ?_⟩
      · refine mat2_ext ?_ ?_ ?_ ?_ <;>
          simp only [mat2Mul, diag2, mat2, ↓reduceIte, Nat.one_ne_zero,
            mul_zero, add_zero, zero_add, mul_comm]
      · refine mat2_ext ?_ ?_ ?_ ?_ <;>
          simp only [mat2Mul, diag2, swapMat, mat2, ↓reduceIte, Nat.one_ne_zero,
            mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add]

end Part3_CentralGerbe

section Part4_EPolynomials

variable {K : Type*} [CommRing K]

private lemma part4_gl1 (q : K) (g : ℕ) (hg : 1 ≤ g) :
    (q - 1) * ePolyStackGL1 g q = ePolyGitGL1 g q := by
  unfold ePolyStackGL1 ePolyGitGL1
  have hdeg : 2 * g = (2 * g - 1) + 1 := by omega
  have h : (q - 1) * powNat (q - 1) (2 * g - 1) = powNat (q - 1) ((2 * g - 1) + 1) := by
    simp only [powNat, mul_comm]
  rw [h, ← hdeg]

private lemma part4_gl2 (q : K) :
    ePolyGL2 q = (q - 1) * ePolyPGL2 q ∧
    (1 + 1) * ((q - 1) + (q - 1)) + (q - 1) * (q - (1 + 1)) + (q * q - q) =
      (1 + 1) * ePolyStackGL2G1 q ∧
    ePolyGitGL2G1 q - (q - 1) * ePolyStackGL2G1 q = q * powNat (q - 1) 3 := by
  have hsub_add : ∀ x y : K, (x + y) - x = y := by
    intro x y
    rw [sub_eq_add_neg, add_comm x y, add_assoc, add_neg_cancel, add_zero]
  refine ⟨?_, ?_, ?_⟩
  · unfold ePolyGL2 ePolyPGL2
    have hq : q * q - q = q * (q - 1) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, mul_add, mul_neg_r, mul_one]
    rw [hq, mul_comm (q - 1), mul_assoc, mul_comm (q * q - 1), ← mul_assoc,
      mul_assoc, mul_comm (q - 1) (q * q - 1), ← mul_assoc]
  · unfold ePolyStackGL2G1
    -- Substitute t = q - 1, so q = t + 1
    let t : K := q - 1
    have hq : q = t + 1 := by
      dsimp only [t]; rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
    have hq2 : q - (1 + 1) = t - 1 := by
      rw [hq, sub_eq_add_neg, sub_eq_add_neg, neg_add_r, add_assoc,
        ← add_assoc (1 : K) (-1) (-1), add_neg_cancel, zero_add]
    have hqq : q * q - q = t * t + t := by
      have h1 : q * q - q = q * t := by
        dsimp only [t]; rw [sub_eq_add_neg, sub_eq_add_neg, mul_add, mul_neg_r, mul_one]
      rw [h1, hq, add_mul, one_mul]
    have hqq1 : q * q - 1 = t * t + (t + t) := by
      rw [hq, add_mul, mul_add, mul_add, one_mul, mul_one, mul_one,
        add_assoc (t * t) t (t + 1), ← add_assoc t t 1, add_comm (t + t) 1,
        ← add_assoc (t * t) 1 (t + t), add_comm (t * t) 1, add_assoc 1 (t * t) (t + t),
        hsub_add]
    have ht1 : t * (t - 1) + (t * t + t) = t * t + t * t := by
      rw [sub_eq_add_neg, mul_add, mul_neg_r, mul_one,
        add_swap4 (t * t) (-t) (t * t) t, neg_add_cancel, add_zero]
    change (1 + 1) * (t + t) + t * (q - (1 + 1)) + (q * q - q) = (1 + 1) * (q * q - 1)
    rw [hq2, hqq, hqq1, add_assoc ((1 + 1) * (t + t)), ht1,
      mul_add (1 + 1) (t * t) (t + t), add_comm ((1 + 1) * (t + t)),
      add_mul 1 1 (t * t), one_mul]
  · unfold ePolyGitGL2G1 ePolyStackGL2G1
    -- Factor ePolyGitGL2G1 q = (q - 1) * (q^2 - 1) + q * (q - 1)^3
    have hcube : q * powNat (q - 1) 3 = (q - 1) * (q * ((q - 1) * (q - 1))) := by
      simp only [powNat, one_mul]
      rw [mul_comm ((q - 1) * (q - 1)) (q - 1), ← mul_assoc, mul_comm q (q - 1), mul_assoc]
    have hinner : (q * q - 1) + q * ((q - 1) * (q - 1)) = (powNat q 3 - powNat q 2) + (q - 1) := by
      simp only [powNat, one_mul, sub_eq_add_neg, add_mul, mul_add, neg_mul_r, mul_neg_r,
        neg_neg_r, neg_add_r, mul_one, mul_assoc]
      calc (q * q + -1) + ((q * (q * q) + -(q * q)) + (-(q * q) + q))
          = (q * (q * q) + -(q * q)) + ((q * q + -(q * q)) + (q + -1)) := by
            rw [add_comm (q * q + -1), add_assoc (q * (q * q) + -(q * q)),
              add_comm (-(q * q) + q) (q * q + -1),
              add_swap4 (q * q) (-1) (-(q * q)) q, add_comm (-1) q]
        _ = (q * (q * q) + -(q * q)) + (q + -1) := by
            rw [add_neg_cancel, zero_add]
    have hgit :
        (q - 1) * ((powNat q 3 - powNat q 2) + (q - 1)) =
        powNat q 4 - (1 + 1) * powNat q 3 + (1 + 1) * powNat q 2 - (1 + 1) * q + 1 := by
      simp only [powNat, one_mul, sub_eq_add_neg, add_mul, mul_add, neg_mul_r, mul_neg_r,
        neg_neg_r, neg_add_r, mul_one, mul_assoc]
      let q2 := q * q
      let q3 := q * (q * q)
      let q4 := q * (q * (q * q))
      change ((q4 + -q3) + (-q3 + q2)) + ((q2 + -q) + (-q + 1)) =
        (((q4 + (-q3 + -q3)) + (q2 + q2)) + (-q + -q)) + 1
      calc ((q4 + -q3) + (-q3 + q2)) + ((q2 + -q) + (-q + 1))
          = ((q4 + (-q3 + -q3)) + q2) + (q2 + ((-q + -q) + 1)) := by
            rw [← add_assoc (q4 + -q3) (-q3) q2, add_assoc q4 (-q3) (-q3),
              add_assoc q2 (-q) (-q + 1), ← add_assoc (-q) (-q) 1]
        _ = ((q4 + (-q3 + -q3)) + (q2 + q2)) + ((-q + -q) + 1) := by
            rw [← add_assoc ((q4 + (-q3 + -q3)) + q2) q2 ((-q + -q) + 1),
              add_assoc (q4 + (-q3 + -q3)) q2 q2]
        _ = (((q4 + (-q3 + -q3)) + (q2 + q2)) + (-q + -q)) + 1 := by
            rw [← add_assoc]
    have hmain :
        powNat q 4 - (1 + 1) * powNat q 3 + (1 + 1) * powNat q 2 - (1 + 1) * q + 1 =
        (q - 1) * (q * q - 1) + q * powNat (q - 1) 3 := by
      rw [hcube, ← mul_add, hinner, hgit]
    rw [hmain, hsub_add]

private lemma part4_gl2_ne (hdom : ∀ x y : K, x * y = 0 → x = 0 ∨ y = 0)
    (q : K) (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    (q - 1) * ePolyStackGL2G1 q ≠ ePolyGitGL2G1 q := by
  intro heq
  have hdiff := (part4_gl2 q).2.2
  rw [← heq, sub_self_r] at hdiff
  have hprod : q * powNat (q - 1) 3 = 0 := hdiff.symm
  cases hdom q (powNat (q - 1) 3) hprod with
  | inl h0 => exact hq0 h0
  | inr h3 =>
    simp only [powNat, one_mul] at h3
    cases hdom ((q - 1) * (q - 1)) (q - 1) h3 with
    | inr h1 => exact hq1 (sub_eq_zero_iff_eq_r q 1 h1)
    | inl h2 =>
      cases hdom (q - 1) (q - 1) h2 with
      | inl h1 => exact hq1 (sub_eq_zero_iff_eq_r q 1 h1)
      | inr h1 => exact hq1 (sub_eq_zero_iff_eq_r q 1 h1)

end Part4_EPolynomials

end OMA.P_mo_398517

theorem OMA.solution : type_of% @OMA.S_mo_398517.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ P PInv hP
    exact OMA.P_mo_398517.part1_conj P PInv hP
  · intro K _ h10
    exact OMA.P_mo_398517.part2_genus1 h10
  · intro K _ a aInv d dInv ha hd hreg
    exact OMA.P_mo_398517.part3_gerbe a aInv d dInv ha hd hreg
  · exact ⟨fun K _ q g hg => OMA.P_mo_398517.part4_gl1 q g hg,
      fun K _ q => OMA.P_mo_398517.part4_gl2 q,
      fun K _ hdom q hq0 hq1 => OMA.P_mo_398517.part4_gl2_ne hdom q hq0 hq1⟩
