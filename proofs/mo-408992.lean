import OMAStatements.S_mo_408992

open OMA.S_mo_408992

namespace OMA_Proof_mo_408992

/-! ## Section 0: Basic `PoissonAlg` Identities -/

private theorem alg_add_left_cancel {R : Type} [CommRing R] (A : PoissonAlg R)
    {a b c : A.carrier} (h : A.add a b = A.add a c) : b = c := by
  have h1 := congrArg (A.add (A.neg a)) h
  rw [← A.add_assoc, ← A.add_assoc, A.add_comm (A.neg a) a, A.add_neg_cancel,
      A.zero_add, A.zero_add] at h1
  exact h1

private theorem alg_neg_eq {R : Type} [CommRing R] (A : PoissonAlg R)
    {a b : A.carrier} (h : A.add a b = A.zero) : b = A.neg a :=
  alg_add_left_cancel A (by rw [h, A.add_neg_cancel])

private theorem alg_neg_zero {R : Type} [CommRing R] (A : PoissonAlg R) :
    A.neg A.zero = A.zero :=
  (alg_neg_eq A (A.zero_add A.zero)).symm

private theorem alg_neg_neg {R : Type} [CommRing R] (A : PoissonAlg R) (a : A.carrier) :
    A.neg (A.neg a) = a :=
  (alg_neg_eq A (by rw [A.add_comm, A.add_neg_cancel])).symm

private theorem alg_neg_add {R : Type} [CommRing R] (A : PoissonAlg R) (a b : A.carrier) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  symm
  apply alg_neg_eq A
  calc A.add (A.add a b) (A.add (A.neg a) (A.neg b))
      = A.add (A.add a (A.neg a)) (A.add b (A.neg b)) := by
          rw [A.add_assoc, ← A.add_assoc b (A.neg a), A.add_comm b (A.neg a),
              A.add_assoc (A.neg a) b, ← A.add_assoc]
    _ = A.zero := by rw [A.add_neg_cancel, A.add_neg_cancel, A.zero_add]

private theorem alg_sub_eq_zero {R : Type} [CommRing R] (A : PoissonAlg R)
    {a b : A.carrier} (h : A.add a (A.neg b) = A.zero) : a = b := by
  have h1 := alg_neg_eq A (by rw [A.add_comm]; exact h)
  rw [alg_neg_neg] at h1
  exact h1

private theorem alg_add4 {R : Type} [CommRing R] (A : PoissonAlg R)
    (a b c d : A.carrier) :
    A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
  rw [A.add_assoc, ← A.add_assoc b c d, A.add_comm b c, A.add_assoc c b d, ← A.add_assoc]

private theorem alg_right_distrib {R : Type} [CommRing R] (A : PoissonAlg R)
    (a b c : A.carrier) : A.mul (A.add a b) c = A.add (A.mul a c) (A.mul b c) := by
  rw [A.mul_comm, A.left_distrib, A.mul_comm c a, A.mul_comm c b]

private theorem alg_mul_zero {R : Type} [CommRing R] (A : PoissonAlg R) (a : A.carrier) :
    A.mul a A.zero = A.zero := by
  apply alg_add_left_cancel A (a := A.mul a A.zero)
  rw [← A.left_distrib, A.add_zero, A.add_zero]

private theorem alg_mul_neg {R : Type} [CommRing R] (A : PoissonAlg R) (a b : A.carrier) :
    A.mul a (A.neg b) = A.neg (A.mul a b) :=
  alg_neg_eq A (by rw [← A.left_distrib, A.add_neg_cancel, alg_mul_zero])

private theorem alg_neg_mul {R : Type} [CommRing R] (A : PoissonAlg R) (a b : A.carrier) :
    A.mul (A.neg a) b = A.neg (A.mul a b) := by
  rw [A.mul_comm, alg_mul_neg, A.mul_comm]

private theorem alg_smul_zero {R : Type} [CommRing R] (A : PoissonAlg R) (r : R) :
    A.smul r A.zero = A.zero := by
  apply alg_add_left_cancel A (a := A.smul r A.zero)
  rw [← A.smul_add, A.add_zero, A.add_zero]

private theorem alg_smul_neg {R : Type} [CommRing R] (A : PoissonAlg R) (r : R) (a : A.carrier) :
    A.smul r (A.neg a) = A.neg (A.smul r a) :=
  alg_neg_eq A (by rw [← A.smul_add, A.add_neg_cancel, alg_smul_zero])

private theorem alg_mul_smul_right {R : Type} [CommRing R] (A : PoissonAlg R)
    (r : R) (a b : A.carrier) : A.mul a (A.smul r b) = A.smul r (A.mul a b) := by
  rw [A.mul_comm, A.smul_mul_assoc, A.mul_comm]

private theorem bracket_add_right {R : Type} [CommRing R] (A : PoissonAlg R)
    (a b c : A.carrier) :
    A.bracket a (A.add b c) = A.add (A.bracket a b) (A.bracket a c) := by
  rw [A.bracket_skew (A.add b c) a, A.bracket_add_left, alg_neg_add,
      ← A.bracket_skew b a, ← A.bracket_skew c a]

private theorem bracket_smul_right {R : Type} [CommRing R] (A : PoissonAlg R)
    (r : R) (a b : A.carrier) :
    A.bracket a (A.smul r b) = A.smul r (A.bracket a b) := by
  rw [A.bracket_skew (A.smul r b) a, A.bracket_smul_left, ← alg_smul_neg,
      ← A.bracket_skew b a]

private theorem bracket_zero_left {R : Type} [CommRing R] (A : PoissonAlg R) (a : A.carrier) :
    A.bracket A.zero a = A.zero := by
  apply alg_add_left_cancel A (a := A.bracket A.zero a)
  rw [← A.bracket_add_left, A.add_zero, A.add_zero]

private theorem bracket_zero_right {R : Type} [CommRing R] (A : PoissonAlg R) (a : A.carrier) :
    A.bracket a A.zero = A.zero := by
  rw [A.bracket_skew, bracket_zero_left, alg_neg_zero]

private theorem bracket_neg_left {R : Type} [CommRing R] (A : PoissonAlg R) (a b : A.carrier) :
    A.bracket (A.neg a) b = A.neg (A.bracket a b) :=
  alg_neg_eq A (by rw [← A.bracket_add_left, A.add_neg_cancel, bracket_zero_left])

private theorem bracket_neg_right {R : Type} [CommRing R] (A : PoissonAlg R) (a b : A.carrier) :
    A.bracket a (A.neg b) = A.neg (A.bracket a b) :=
  alg_neg_eq A (by rw [← bracket_add_right, A.add_neg_cancel, bracket_zero_right])

private theorem bracket_one_right {R : Type} [CommRing R] (A : PoissonAlg R) (a : A.carrier) :
    A.bracket a A.one = A.zero := by
  have h := A.bracket_leibniz a A.one A.one
  rw [A.one_mul, A.mul_one, A.one_mul] at h
  apply alg_add_left_cancel A (a := A.bracket a A.one)
  rw [A.add_zero]
  exact h.symm

private theorem bracket_one_left {R : Type} [CommRing R] (A : PoissonAlg R) (a : A.carrier) :
    A.bracket A.one a = A.zero := by
  rw [A.bracket_skew, bracket_one_right, alg_neg_zero]

private theorem lin_map_zero {R : Type} [CommRing R] (A : PoissonAlg R)
    {D : A.carrier → A.carrier} (hD : IsRLinear A D) : D A.zero = A.zero := by
  have h := hD.2 0 A.zero
  rw [A.zero_smul, A.zero_smul] at h
  exact h

private theorem lin_map_neg {R : Type} [CommRing R] (A : PoissonAlg R)
    {D : A.carrier → A.carrier} (hD : IsRLinear A D) (a : A.carrier) :
    D (A.neg a) = A.neg (D a) :=
  alg_neg_eq A (by rw [← hD.1, A.add_neg_cancel, lin_map_zero A hD])

private theorem assocDer_one {R : Type} [CommRing R] (A : PoissonAlg R)
    {D : A.carrier → A.carrier} (hD : IsAssocDer A D) : D A.one = A.zero := by
  have h := hD.2 A.one A.one
  rw [A.one_mul, A.mul_one, A.one_mul] at h
  apply alg_add_left_cancel A (a := D A.one)
  rw [A.add_zero]
  exact h.symm

private theorem bracket_jacobi_der {R : Type} [CommRing R] (A : PoissonAlg R)
    (a b c : A.carrier) :
    A.bracket a (A.bracket b c) =
      A.add (A.bracket (A.bracket a b) c) (A.bracket b (A.bracket a c)) := by
  have hj := A.bracket_jacobi a b c
  have h1 : A.bracket c (A.bracket a b) = A.neg (A.bracket (A.bracket a b) c) :=
    A.bracket_skew (A.bracket a b) c
  have h2 : A.bracket b (A.bracket c a) = A.neg (A.bracket b (A.bracket a c)) := by
    rw [A.bracket_skew a c, bracket_neg_right]
  rw [h1, h2, A.add_assoc, ← alg_neg_add, A.add_comm (A.bracket b (A.bracket a c))] at hj
  exact alg_sub_eq_zero A hj

/-! ## Section 1: Part 1 — Lie Algebra Structure, Ideal Property of `Ham(A)`, Center Preservation -/

private theorem commDer_isRLinear {R : Type} [CommRing R] (A : PoissonAlg R)
    {D1 D2 : A.carrier → A.carrier} (h1 : IsRLinear A D1) (h2 : IsRLinear A D2) :
    IsRLinear A (commDer A D1 D2) := by
  refine ⟨fun a b => ?_, fun r a => ?_⟩
  · simp only [commDer]
    rw [h2.1, h1.1, h1.1, h2.1, alg_neg_add, alg_add4]
  · simp only [commDer]
    rw [h2.2, h1.2, h1.2, h2.2, A.smul_add, alg_smul_neg]

private theorem commDer_isLieDer {R : Type} [CommRing R] (A : PoissonAlg R)
    {D1 D2 : A.carrier → A.carrier} (h1 : IsLieDer A D1) (h2 : IsLieDer A D2) :
    IsLieDer A (commDer A D1 D2) := by
  refine ⟨commDer_isRLinear A h1.1 h2.1, fun a b => ?_⟩
  simp only [commDer]
  rw [h2.2, h1.1.1, h1.2, h1.2, h1.2, h2.1.1, h2.2, h2.2,
      A.bracket_add_left, bracket_add_right, bracket_neg_left, bracket_neg_right,
      alg_neg_add, alg_neg_add, alg_neg_add]
  -- Cancel the cross terms `{D1 a, D2 b}` and `{D2 a, D1 b}`.
  let t1 := A.bracket (D1 (D2 a)) b
  let t2 := A.bracket (D2 a) (D1 b)
  let t3 := A.bracket (D1 a) (D2 b)
  let t4 := A.bracket a (D1 (D2 b))
  let s1 := A.bracket (D2 (D1 a)) b
  let s4 := A.bracket a (D2 (D1 b))
  change A.add (A.add (A.add t1 t2) (A.add t3 t4))
      (A.add (A.add (A.neg s1) (A.neg t3)) (A.add (A.neg t2) (A.neg s4))) =
    A.add (A.add t1 (A.neg s1)) (A.add t4 (A.neg s4))
  have hcross : A.add (A.add t2 t3) (A.add (A.neg t3) (A.neg t2)) = A.zero := by
    rw [A.add_comm (A.neg t3) (A.neg t2), alg_add4, A.add_neg_cancel, A.add_neg_cancel, A.zero_add]
  calc A.add (A.add (A.add t1 t2) (A.add t3 t4))
        (A.add (A.add (A.neg s1) (A.neg t3)) (A.add (A.neg t2) (A.neg s4)))
      = A.add (A.add (A.add t1 t4) (A.add t2 t3))
          (A.add (A.add (A.neg s1) (A.neg s4)) (A.add (A.neg t3) (A.neg t2))) := by
          rw [A.add_comm t3 t4, alg_add4 A t1 t2 t4 t3, A.add_comm t2 t3,
              A.add_comm (A.neg t2) (A.neg s4), alg_add4 A (A.neg s1) (A.neg t3) (A.neg s4) (A.neg t2),
              A.add_comm (A.neg t3) (A.neg t2)]
    _ = A.add (A.add (A.add t1 t4) (A.add (A.neg s1) (A.neg s4)))
          (A.add (A.add t2 t3) (A.add (A.neg t3) (A.neg t2))) := alg_add4 A _ _ _ _
    _ = A.add (A.add t1 (A.neg s1)) (A.add t4 (A.neg s4)) := by
          rw [hcross, A.add_zero, alg_add4 A t1 t4 (A.neg s1) (A.neg s4)]

private theorem commDer_isAssocDer {R : Type} [CommRing R] (A : PoissonAlg R)
    {D1 D2 : A.carrier → A.carrier} (h1 : IsAssocDer A D1) (h2 : IsAssocDer A D2) :
    IsAssocDer A (commDer A D1 D2) := by
  refine ⟨commDer_isRLinear A h1.1 h2.1, fun a b => ?_⟩
  simp only [commDer]
  rw [h2.2, h1.1.1, h1.2, h1.2, h1.2, h2.1.1, h2.2, h2.2,
      alg_right_distrib, A.left_distrib, alg_neg_mul, alg_mul_neg,
      alg_neg_add, alg_neg_add, alg_neg_add]
  let t1 := A.mul (D1 (D2 a)) b
  let t2 := A.mul (D2 a) (D1 b)
  let t3 := A.mul (D1 a) (D2 b)
  let t4 := A.mul a (D1 (D2 b))
  let s1 := A.mul (D2 (D1 a)) b
  let s4 := A.mul a (D2 (D1 b))
  change A.add (A.add (A.add t1 t2) (A.add t3 t4))
      (A.add (A.add (A.neg s1) (A.neg t3)) (A.add (A.neg t2) (A.neg s4))) =
    A.add (A.add t1 (A.neg s1)) (A.add t4 (A.neg s4))
  have hcross : A.add (A.add t2 t3) (A.add (A.neg t3) (A.neg t2)) = A.zero := by
    rw [A.add_comm (A.neg t3) (A.neg t2), alg_add4, A.add_neg_cancel, A.add_neg_cancel, A.zero_add]
  calc A.add (A.add (A.add t1 t2) (A.add t3 t4))
        (A.add (A.add (A.neg s1) (A.neg t3)) (A.add (A.neg t2) (A.neg s4)))
      = A.add (A.add (A.add t1 t4) (A.add t2 t3))
          (A.add (A.add (A.neg s1) (A.neg s4)) (A.add (A.neg t3) (A.neg t2))) := by
          rw [A.add_comm t3 t4, alg_add4 A t1 t2 t4 t3, A.add_comm t2 t3,
              A.add_comm (A.neg t2) (A.neg s4), alg_add4 A (A.neg s1) (A.neg t3) (A.neg s4) (A.neg t2),
              A.add_comm (A.neg t3) (A.neg t2)]
    _ = A.add (A.add (A.add t1 t4) (A.add (A.neg s1) (A.neg s4)))
          (A.add (A.add t2 t3) (A.add (A.neg t3) (A.neg t2))) := alg_add4 A _ _ _ _
    _ = A.add (A.add t1 (A.neg s1)) (A.add t4 (A.neg s4)) := by
          rw [hcross, A.add_zero, alg_add4 A t1 t4 (A.neg s1) (A.neg s4)]

private theorem hamDer_isPoisDer {R : Type} [CommRing R] (A : PoissonAlg R) (h : A.carrier) :
    IsPoisDer A (hamDer A h) := by
  have hlin : IsRLinear A (hamDer A h) :=
    ⟨fun a b => bracket_add_right A h a b, fun r a => bracket_smul_right A r h a⟩
  exact ⟨⟨hlin, fun a b => A.bracket_leibniz h a b⟩,
    ⟨hlin, fun a b => bracket_jacobi_der A h a b⟩⟩

private theorem commDer_hamDer {R : Type} [CommRing R] (A : PoissonAlg R)
    {D : A.carrier → A.carrier} (hD : IsLieDer A D) (h : A.carrier) :
    commDer A D (hamDer A h) = hamDer A (D h) := by
  funext f
  simp only [commDer, hamDer]
  rw [hD.2 h f, A.add_assoc, A.add_neg_cancel, A.add_zero]

private theorem lieDer_preserves_center {R : Type} [CommRing R] (A : PoissonAlg R)
    {D : A.carrier → A.carrier} (hD : IsLieDer A D) {h : A.carrier}
    (hh : IsPoissonCentral A h) : IsPoissonCentral A (D h) := by
  intro g
  have h1 := hD.2 h g
  rw [hh g, hh (D g), lin_map_zero A hD.1, A.add_zero] at h1
  exact h1.symm

private theorem part1 (R : Type) [CommRing R] (A : PoissonAlg R) :
    (∀ D1 D2, IsLieDer A D1 → IsLieDer A D2 → IsLieDer A (commDer A D1 D2)) ∧
    (∀ D1 D2, IsPoisDer A D1 → IsPoisDer A D2 → IsPoisDer A (commDer A D1 D2)) ∧
    (∀ h, IsPoisDer A (hamDer A h)) ∧
    (∀ D h, IsLieDer A D → commDer A D (hamDer A h) = hamDer A (D h)) ∧
    (∀ D h, IsLieDer A D → IsPoissonCentral A h → IsPoissonCentral A (D h)) :=
  ⟨fun _ _ h1 h2 => commDer_isLieDer A h1 h2,
   fun _ _ h1 h2 => ⟨commDer_isAssocDer A h1.1 h2.1, commDer_isLieDer A h1.2 h2.2⟩,
   fun h => hamDer_isPoisDer A h,
   fun _ h hD => commDer_hamDer A hD h,
   fun _ _ hD hh => lieDer_preserves_center A hD hh⟩

/-! ## Section 2: Part 2 — Avez-Lichnerowicz-Diaz-Miranda Mechanisms -/

private theorem conformal_plus_central_isLieDer {R : Type} [CommRing R] (A : PoissonAlg R)
    (c : R) (X : A.carrier → A.carrier) (lam : A.carrier → R)
    (hX : IsConformalPoisDer A c X) (hlam : IsRFunctional A lam)
    (hvan : ∀ f g, lam (A.bracket f g) = 0) :
    IsLieDer A (fun f => A.add (A.add (X f) (A.smul c f)) (A.smul (lam f) A.one)) := by
  refine ⟨⟨fun a b => ?_, fun r a => ?_⟩, fun a b => ?_⟩
  · dsimp only
    rw [hX.1.1.1, A.smul_add, hlam.1, A.add_smul,
        alg_add4 A (X a) (X b) (A.smul c a) (A.smul c b),
        alg_add4 A (A.add (X a) (A.smul c a)) (A.add (X b) (A.smul c b))
          (A.smul (lam a) A.one) (A.smul (lam b) A.one)]
  · dsimp only; rw [hX.1.1.2, ← A.mul_smul, mul_comm c r, A.mul_smul, hlam.2, A.mul_smul,
        A.smul_add, A.smul_add]
  · dsimp only; rw [hX.2, hvan, A.zero_smul, A.add_zero,
        A.bracket_add_left, A.bracket_add_left, bracket_add_right, bracket_add_right,
        A.bracket_smul_left, A.bracket_smul_left, bracket_smul_right, bracket_smul_right,
        bracket_one_left, bracket_one_right, alg_smul_zero, alg_smul_zero,
        A.add_zero, A.add_zero]
    rw [alg_add4 A (A.bracket (X a) b) (A.smul c (A.bracket a b))
          (A.bracket a (X b)) (A.smul c (A.bracket a b)),
        ← A.add_assoc]

private theorem conformal_leibnizDefect {R : Type} [CommRing R] (A : PoissonAlg R)
    (c : R) (X : A.carrier → A.carrier) (hX : IsConformalPoisDer A c X) (f g : A.carrier) :
    leibnizDefect A (fun u => A.add (X u) (A.smul c u)) f g =
      A.neg (A.smul c (A.mul f g)) := by
  simp only [leibnizDefect]
  rw [hX.1.2, alg_right_distrib, A.left_distrib, A.smul_mul_assoc, alg_mul_smul_right]
  let p := A.mul (X f) g
  let q := A.mul f (X g)
  let s := A.smul c (A.mul f g)
  change A.add (A.add (A.add p q) s) (A.neg (A.add (A.add p s) (A.add q s))) = A.neg s
  rw [alg_add4 A p s q s, alg_neg_add A (A.add p q) (A.add s s), alg_neg_add A s s,
      alg_add4 A (A.add p q) s (A.neg (A.add p q)) (A.add (A.neg s) (A.neg s)),
      A.add_neg_cancel, A.zero_add, ← A.add_assoc, A.add_neg_cancel, A.zero_add]

private theorem conformal_isAssocDer_iff {R : Type} [CommRing R] (A : PoissonAlg R)
    (c : R) (X : A.carrier → A.carrier) (hX : IsConformalPoisDer A c X) :
    IsAssocDer A (fun u => A.add (X u) (A.smul c u)) ↔ A.smul c A.one = A.zero := by
  constructor
  · intro hD
    have h1 := assocDer_one A hD
    rw [assocDer_one A hX.1, A.zero_add] at h1
    exact h1
  · intro hc
    refine ⟨⟨fun a b => by dsimp only; rw [hX.1.1.1, A.smul_add, alg_add4],
             fun r a => by dsimp only; rw [hX.1.1.2, ← A.mul_smul, mul_comm c r, A.mul_smul, A.smul_add]⟩,
            fun a b => ?_⟩
    have hd := conformal_leibnizDefect A c X hX a b
    have hsm : A.smul c (A.mul a b) = A.zero := by
      rw [← A.one_mul (A.mul a b), ← A.smul_mul_assoc, hc, A.mul_comm, alg_mul_zero]
    rw [hsm, alg_neg_zero] at hd
    exact alg_sub_eq_zero A hd

private theorem central_isLieDer_iff {R : Type} [CommRing R] (A : PoissonAlg R)
    (lam : A.carrier → R) (hlam : IsRFunctional A lam) :
    IsLieDer A (fun f => A.smul (lam f) A.one) ↔
      ∀ f g, A.smul (lam (A.bracket f g)) A.one = A.zero := by
  have hlin : IsRLinear A (fun f => A.smul (lam f) A.one) :=
    ⟨fun a b => by dsimp only; rw [hlam.1, A.add_smul],
     fun r a => by dsimp only; rw [hlam.2, A.mul_smul]⟩
  constructor
  · intro hL f g
    have h := hL.2 f g
    rw [A.bracket_smul_left, bracket_one_left, alg_smul_zero,
        bracket_smul_right, bracket_one_right, alg_smul_zero, A.add_zero] at h
    exact h
  · intro hvan
    refine ⟨hlin, fun f g => ?_⟩
    rw [A.bracket_smul_left, bracket_one_left, alg_smul_zero,
        bracket_smul_right, bracket_one_right, alg_smul_zero, A.add_zero]
    exact hvan f g

private theorem central_not_isAssocDer {R : Type} [CommRing R] (A : PoissonAlg R)
    (lam : A.carrier → R) (hne : A.smul (lam A.one) A.one ≠ A.zero) :
    ¬ IsAssocDer A (fun f => A.smul (lam f) A.one) := by
  intro hD
  exact hne (assocDer_one A (D := fun f => A.smul (lam f) A.one) hD)

private theorem part2 (R : Type) [CommRing R] (A : PoissonAlg R) :
    (∀ (c : R) (X : A.carrier → A.carrier) (lam : A.carrier → R),
      IsConformalPoisDer A c X →
      IsRFunctional A lam →
      (∀ f g, lam (A.bracket f g) = 0) →
      IsLieDer A (fun f => A.add (A.add (X f) (A.smul c f)) (A.smul (lam f) A.one))) ∧
    (∀ (c : R) (X : A.carrier → A.carrier),
      IsConformalPoisDer A c X →
      (∀ f g, leibnizDefect A (fun u => A.add (X u) (A.smul c u)) f g =
        A.neg (A.smul c (A.mul f g))) ∧
      (IsAssocDer A (fun u => A.add (X u) (A.smul c u)) ↔ A.smul c A.one = A.zero)) ∧
    (∀ (lam : A.carrier → R), IsRFunctional A lam →
      (IsLieDer A (fun f => A.smul (lam f) A.one) ↔ ∀ f g, A.smul (lam (A.bracket f g)) A.one = A.zero) ∧
      (A.smul (lam A.one) A.one ≠ A.zero → ¬ IsAssocDer A (fun f => A.smul (lam f) A.one))) :=
  ⟨fun c X lam hX hlam hvan => conformal_plus_central_isLieDer A c X lam hX hlam hvan,
   fun c X hX => ⟨fun f g => conformal_leibnizDefect A c X hX f g, conformal_isAssocDer_iff A c X hX⟩,
   fun lam hlam => ⟨central_isLieDer_iff A lam hlam, fun hne => central_not_isAssocDer A lam hne⟩⟩

/-! ## Section 2.5: Abstract Commuting-Derivations Poisson Bracket Constructor -/

private def mkCommDerPoisson {C : Type} (zero one : C) (add : C → C → C) (neg : C → C)
    (mul : C → C → C) (smul : Int → C → C)
    (add_assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (zero_add : ∀ a, add zero a = a)
    (add_zero : ∀ a, add a zero = a)
    (add_neg_cancel : ∀ a, add a (neg a) = zero)
    (add_comm : ∀ a b, add a b = add b a)
    (mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (one_mul : ∀ a, mul one a = a)
    (mul_one : ∀ a, mul a one = a)
    (mul_comm : ∀ a b, mul a b = mul b a)
    (left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c))
    (smul_add : ∀ r a b, smul r (add a b) = add (smul r a) (smul r b))
    (add_smul : ∀ r s a, smul (r + s) a = add (smul r a) (smul s a))
    (mul_smul : ∀ r s a, smul (r * s) a = smul r (smul s a))
    (one_smul : ∀ a, smul 1 a = a)
    (zero_smul : ∀ a, smul 0 a = zero)
    (smul_mul_assoc : ∀ r a b, mul (smul r a) b = smul r (mul a b))
    (D1 D2 : C → C)
    (D1_add : ∀ a b, D1 (add a b) = add (D1 a) (D1 b))
    (D1_smul : ∀ r a, D1 (smul r a) = smul r (D1 a))
    (D1_mul : ∀ a b, D1 (mul a b) = add (mul (D1 a) b) (mul a (D1 b)))
    (D2_add : ∀ a b, D2 (add a b) = add (D2 a) (D2 b))
    (D2_smul : ∀ r a, D2 (smul r a) = smul r (D2 a))
    (D2_mul : ∀ a b, D2 (mul a b) = add (mul (D2 a) b) (mul a (D2 b)))
    (D12_comm : ∀ a, D1 (D2 a) = D2 (D1 a)) : PoissonAlg Int := by
  have add_left_cancel : ∀ {a b c}, add a b = add a c → b = c := by
    intro a b c h
    have h1 := congrArg (add (neg a)) h
    rw [← add_assoc, ← add_assoc, add_comm (neg a) a, add_neg_cancel, zero_add, zero_add] at h1
    exact h1
  have neg_eq : ∀ {a b}, add a b = zero → b = neg a :=
    fun h => add_left_cancel (by rw [h, add_neg_cancel])
  have neg_neg : ∀ a, neg (neg a) = a :=
    fun a => (neg_eq (by rw [add_comm, add_neg_cancel])).symm
  have neg_add : ∀ a b, neg (add a b) = add (neg a) (neg b) := by
    intro a b; symm; apply neg_eq
    rw [add_assoc, ← add_assoc b (neg a), add_comm b (neg a), add_assoc (neg a) b,
        ← add_assoc, add_neg_cancel, add_neg_cancel, zero_add]
  have add4 : ∀ a b c d, add (add a b) (add c d) = add (add a c) (add b d) := by
    intro a b c d
    rw [add_assoc, ← add_assoc b c d, add_comm b c, add_assoc c b d, ← add_assoc]
  have right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c) := by
    intro a b c; rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]
  have mul_zero : ∀ a, mul a zero = zero := fun a =>
    add_left_cancel (a := mul a zero) (by rw [← left_distrib, add_zero, add_zero])
  have mul_neg : ∀ a b, mul a (neg b) = neg (mul a b) :=
    fun a b => neg_eq (by rw [← left_distrib, add_neg_cancel, mul_zero])
  have neg_mul : ∀ a b, mul (neg a) b = neg (mul a b) :=
    fun a b => by rw [mul_comm, mul_neg, mul_comm]
  have smul_zero : ∀ r, smul r zero = zero := fun r =>
    add_left_cancel (a := smul r zero) (by rw [← smul_add, add_zero, add_zero])
  have smul_neg : ∀ r a, smul r (neg a) = neg (smul r a) :=
    fun r a => neg_eq (by rw [← smul_add, add_neg_cancel, smul_zero])
  have mul_smul_right : ∀ r a b, mul a (smul r b) = smul r (mul a b) :=
    fun r a b => by rw [mul_comm, smul_mul_assoc, mul_comm]
  have D1_zero : D1 zero = zero := by
    have h := D1_smul 0 zero; rw [zero_smul, zero_smul] at h; exact h
  have D2_zero : D2 zero = zero := by
    have h := D2_smul 0 zero; rw [zero_smul, zero_smul] at h; exact h
  have D1_neg : ∀ a, D1 (neg a) = neg (D1 a) :=
    fun a => neg_eq (by rw [← D1_add, add_neg_cancel, D1_zero])
  have D2_neg : ∀ a, D2 (neg a) = neg (D2 a) :=
    fun a => neg_eq (by rw [← D2_add, add_neg_cancel, D2_zero])
  let brk : C → C → C := fun a b => add (mul (D1 a) (D2 b)) (neg (mul (D2 a) (D1 b)))
  have brk_leibniz : ∀ a b c, brk a (mul b c) = add (mul (brk a b) c) (mul b (brk a c)) := by
    intro a b c
    show add (mul (D1 a) (D2 (mul b c))) (neg (mul (D2 a) (D1 (mul b c)))) =
      add (mul (add (mul (D1 a) (D2 b)) (neg (mul (D2 a) (D1 b)))) c)
          (mul b (add (mul (D1 a) (D2 c)) (neg (mul (D2 a) (D1 c)))))
    rw [D2_mul, D1_mul, left_distrib, left_distrib, neg_add,
        right_distrib, left_distrib, neg_mul, mul_neg,
        add4 (mul (D1 a) (mul (D2 b) c)) (mul (D1 a) (mul b (D2 c)))
             (neg (mul (D2 a) (mul (D1 b) c))) (neg (mul (D2 a) (mul b (D1 c))))]
    congr 1
    · rw [mul_assoc, mul_assoc]
    · rw [← mul_assoc (D1 a) b, mul_comm (D1 a) b, mul_assoc b (D1 a),
          ← mul_assoc (D2 a) b, mul_comm (D2 a) b, mul_assoc b (D2 a)]
  have brk_jacobi : ∀ a b c, add (add (brk a (brk b c)) (brk b (brk c a))) (brk c (brk a b)) = zero := by
    intro a b c
    -- Expand `brk x (brk y z)` into 4 terms: 2 with 2nd-order derivatives on `y` and 2 on `z`.
    have expand : ∀ x y z,
        brk x (brk y z) =
          add
            (add (mul (D1 x) (add (mul (D2 (D1 y)) (D2 z)) (neg (mul (D2 (D2 y)) (D1 z)))))
                 (mul (D2 x) (add (mul (D1 (D2 y)) (D1 z)) (neg (mul (D1 (D1 y)) (D2 z))))))
            (add (mul (D1 x) (add (mul (D1 y) (D2 (D2 z))) (neg (mul (D2 y) (D2 (D1 z))))))
                 (mul (D2 x) (add (mul (D2 y) (D1 (D1 z))) (neg (mul (D1 y) (D1 (D2 z))))))) := by
      intro x y z
      show add (mul (D1 x) (D2 (add (mul (D1 y) (D2 z)) (neg (mul (D2 y) (D1 z))))))
               (neg (mul (D2 x) (D1 (add (mul (D1 y) (D2 z)) (neg (mul (D2 y) (D1 z))))))) = _
      rw [D2_add, D2_neg, D2_mul, D2_mul, neg_add,
          D1_add, D1_neg, D1_mul, D1_mul, neg_add,
          left_distrib, left_distrib, left_distrib, left_distrib, left_distrib, left_distrib,
          mul_neg, mul_neg, mul_neg, mul_neg,
          neg_add, neg_add, neg_add, neg_neg, neg_neg]
      rw [add4 (mul (D1 x) (mul (D2 (D1 y)) (D2 z))) (mul (D1 x) (mul (D1 y) (D2 (D2 z))))
               (neg (mul (D1 x) (mul (D2 (D2 y)) (D1 z)))) (neg (mul (D1 x) (mul (D2 y) (D2 (D1 z))))),
          add4 (neg (mul (D2 x) (mul (D1 (D1 y)) (D2 z)))) (neg (mul (D2 x) (mul (D1 y) (D1 (D2 z)))))
               (mul (D2 x) (mul (D1 (D2 y)) (D1 z))) (mul (D2 x) (mul (D2 y) (D1 (D1 z)))),
          add4,
          add_comm (neg (mul (D2 x) (mul (D1 (D1 y)) (D2 z)))) (mul (D2 x) (mul (D1 (D2 y)) (D1 z))),
          add_comm (neg (mul (D2 x) (mul (D1 y) (D1 (D2 z))))) (mul (D2 x) (mul (D2 y) (D1 (D1 z)))),
          left_distrib, left_distrib, left_distrib, left_distrib,
          mul_neg, mul_neg, mul_neg, mul_neg]
    -- The pair `(y-part of brk x (brk y z)) + (z-part of brk z (brk x y))` vanishes identically
    -- by `D12_comm`!
    let P : C → C → C → C := fun x y z =>
      add (mul (D1 x) (add (mul (D2 (D1 y)) (D2 z)) (neg (mul (D2 (D2 y)) (D1 z)))))
          (mul (D2 x) (add (mul (D1 (D2 y)) (D1 z)) (neg (mul (D1 (D1 y)) (D2 z)))))
    let Q : C → C → C → C := fun x y z =>
      add (mul (D1 x) (add (mul (D1 y) (D2 (D2 z))) (neg (mul (D2 y) (D2 (D1 z))))))
          (mul (D2 x) (add (mul (D2 y) (D1 (D1 z))) (neg (mul (D1 y) (D1 (D2 z))))))
    have cancelPQ : ∀ x y z, add (P x y z) (Q z x y) = zero := by
      intro x y z
      simp only [P, Q, left_distrib, mul_neg]
      have h1 : mul (D1 x) (mul (D2 (D1 y)) (D2 z)) = mul (D2 z) (mul (D1 x) (D1 (D2 y))) := by
        rw [D12_comm y, ← mul_assoc, mul_comm (mul (D1 x) (D2 (D1 y))) (D2 z)]
      have h2 : mul (D1 x) (mul (D2 (D2 y)) (D1 z)) = mul (D1 z) (mul (D1 x) (D2 (D2 y))) := by
        rw [← mul_assoc, mul_comm (mul (D1 x) (D2 (D2 y))) (D1 z)]
      have h3 : mul (D2 x) (mul (D1 (D2 y)) (D1 z)) = mul (D1 z) (mul (D2 x) (D2 (D1 y))) := by
        rw [D12_comm y, ← mul_assoc, mul_comm (mul (D2 x) (D2 (D1 y))) (D1 z)]
      have h4 : mul (D2 x) (mul (D1 (D1 y)) (D2 z)) = mul (D2 z) (mul (D2 x) (D1 (D1 y))) := by
        rw [← mul_assoc, mul_comm (mul (D2 x) (D1 (D1 y))) (D2 z)]
      rw [h1, h2, h3, h4]
      let u1 := mul (D2 z) (mul (D1 x) (D1 (D2 y)))
      let u2 := mul (D1 z) (mul (D1 x) (D2 (D2 y)))
      let u3 := mul (D1 z) (mul (D2 x) (D2 (D1 y)))
      let u4 := mul (D2 z) (mul (D2 x) (D1 (D1 y)))
      change add (add (add u1 (neg u2)) (add u3 (neg u4)))
                 (add (add u2 (neg u3)) (add u4 (neg u1))) = zero
      calc add (add (add u1 (neg u2)) (add u3 (neg u4)))
               (add (add u2 (neg u3)) (add u4 (neg u1)))
          = add (add (add u1 (neg u2)) (add u2 (neg u3)))
                (add (add u3 (neg u4)) (add u4 (neg u1))) := add4 _ _ _ _
        _ = add (add u1 (add (neg u2) (add u2 (neg u3))))
                (add u3 (add (neg u4) (add u4 (neg u1)))) := by
                rw [add_assoc u1, add_assoc u3]
        _ = add (add u1 (neg u3)) (add u3 (neg u1)) := by
                rw [← add_assoc (neg u2) u2, add_comm (neg u2) u2, add_neg_cancel, zero_add,
                    ← add_assoc (neg u4) u4, add_comm (neg u4) u4, add_neg_cancel, zero_add]
        _ = zero := by
                rw [add_assoc u1, ← add_assoc (neg u3) u3, add_comm (neg u3) u3,
                    add_neg_cancel, zero_add, add_neg_cancel]
    rw [expand a b c, expand b c a, expand c a b]
    change add (add (add (P a b c) (Q a b c)) (add (P b c a) (Q b c a)))
               (add (P c a b) (Q c a b)) = zero
    calc add (add (add (P a b c) (Q a b c)) (add (P b c a) (Q b c a)))
             (add (P c a b) (Q c a b))
        = add (add (add (P a b c) (Q b c a)) (add (P b c a) (Q a b c)))
              (add (P c a b) (Q c a b)) := by
              rw [add_comm (P b c a) (Q b c a),
                  add4 (P a b c) (Q a b c) (Q b c a) (P b c a),
                  add_comm (Q a b c) (P b c a)]
      _ = add (add (P b c a) (Q a b c))
              (add (add (P a b c) (Q b c a)) (add (P c a b) (Q c a b))) := by
              rw [add_comm (add (P a b c) (Q b c a)) (add (P b c a) (Q a b c)),
                  add_assoc]
      _ = add (add (P b c a) (Q a b c))
              (add (add (P a b c) (Q c a b)) (add (P c a b) (Q b c a))) := by
              rw [add_comm (P c a b) (Q c a b),
                  add4 (P a b c) (Q b c a) (Q c a b) (P c a b),
                  add_comm (Q b c a) (P c a b)]
      _ = zero := by rw [cancelPQ b c a, cancelPQ a b c, cancelPQ c a b, zero_add, zero_add]
  exact
    { carrier := C
      zero := zero
      one := one
      add := add
      neg := neg
      mul := mul
      smul := smul
      bracket := brk
      add_assoc := add_assoc
      zero_add := zero_add
      add_zero := add_zero
      add_neg_cancel := add_neg_cancel
      add_comm := add_comm
      mul_assoc := mul_assoc
      one_mul := one_mul
      mul_one := mul_one
      mul_comm := mul_comm
      left_distrib := left_distrib
      smul_add := smul_add
      add_smul := add_smul
      mul_smul := mul_smul
      one_smul := one_smul
      zero_smul := zero_smul
      smul_mul_assoc := smul_mul_assoc
      bracket_add_left := fun a b c => by
        show add (mul (D1 (add a b)) (D2 c)) (neg (mul (D2 (add a b)) (D1 c))) =
          add (add (mul (D1 a) (D2 c)) (neg (mul (D2 a) (D1 c))))
              (add (mul (D1 b) (D2 c)) (neg (mul (D2 b) (D1 c))))
        rw [D1_add, D2_add, right_distrib, right_distrib, neg_add, add4]
      bracket_smul_left := fun r a b => by
        show add (mul (D1 (smul r a)) (D2 b)) (neg (mul (D2 (smul r a)) (D1 b))) =
          smul r (add (mul (D1 a) (D2 b)) (neg (mul (D2 a) (D1 b))))
        rw [D1_smul, D2_smul, smul_mul_assoc, smul_mul_assoc, smul_add, smul_neg]
      bracket_skew := fun a b => by
        show add (mul (D1 b) (D2 a)) (neg (mul (D2 b) (D1 a))) =
          neg (add (mul (D1 a) (D2 b)) (neg (mul (D2 a) (D1 b))))
        rw [neg_add, neg_neg, add_comm, mul_comm (D1 b) (D2 a), mul_comm (D2 b) (D1 a)]
      bracket_self := fun a => by
        show add (mul (D1 a) (D2 a)) (neg (mul (D2 a) (D1 a))) = zero
        rw [mul_comm (D2 a) (D1 a), add_neg_cancel]
      bracket_jacobi := brk_jacobi
      bracket_leibniz := brk_leibniz }

/-! ## Section 3: Part 3 — Concrete Non-Compact Symplectic Model `Z[q, p]` (`Poly2`) -/

private theorem poly2_ext {f g : Poly2} (h : ∀ i j, f.coeff i j = g.coeff i j) : f = g := by
  cases f with
  | mk cf hf =>
    cases g with
    | mk cg hg =>
      have hfun : cf = cg := funext fun i => funext fun j => h i j
      subst hfun
      rfl

private theorem sumInt_zero (n : Nat) : sumInt n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [sumInt, ih, add_zero]

private theorem sumInt_congr {n : Nat} {f g : Nat → Int} (h : ∀ k, k < n → f k = g k) :
    sumInt n f = sumInt n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumInt]
    rw [ih (fun k hk => h k (by omega)), h m (by omega)]

private theorem sumInt_add (n : Nat) (f g : Nat → Int) :
    sumInt n (fun k => f k + g k) = sumInt n f + sumInt n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumInt, ih]
    omega

private theorem sumInt_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumInt n (fun k => c * f k) = c * sumInt n f := by
  induction n with
  | zero => simp only [sumInt, mul_zero]
  | succ m ih =>
    simp only [sumInt, ih, mul_add]

private theorem sumInt_mul_right (n : Nat) (f : Nat → Int) (c : Int) :
    sumInt n (fun k => f k * c) = sumInt n f * c := by
  induction n with
  | zero => simp only [sumInt, zero_mul]
  | succ m ih =>
    simp only [sumInt, ih, add_mul]

private theorem sumInt_swap (m n : Nat) (f : Nat → Nat → Int) :
    sumInt m (fun i => sumInt n (fun j => f i j)) =
      sumInt n (fun j => sumInt m (fun i => f i j)) := by
  induction m with
  | zero => simp only [sumInt, sumInt_zero]
  | succ k ih =>
    simp only [sumInt, ih, sumInt_add]

private theorem sumInt_rev (n : Nat) (f : Nat → Int) :
    sumInt (n + 1) (fun k => f (n - k)) = sumInt (n + 1) f := by
  induction n with
  | zero => simp only [sumInt, Nat.sub_self]
  | succ m ih =>
    have hsplit : ∀ (r : Nat) (g : Nat → Int),
        sumInt (r + 1) g = g 0 + sumInt r (fun k => g (k + 1)) := by
      intro r g
      induction r with
      | zero => simp only [sumInt, zero_add, add_zero]
      | succ s ihs =>
        simp only [sumInt] at ihs ⊢
        rw [ihs, Int.add_assoc]
    rw [hsplit (m + 1) (fun k => f (m + 1 - k))]
    simp only [Nat.sub_zero]
    have hsub : sumInt (m + 1) (fun k => f (m + 1 - (k + 1))) = sumInt (m + 1) (fun k => f (m - k)) :=
      sumInt_congr (fun k _ => by congr 1; omega)
    rw [hsub, ih, sumInt, Int.add_comm]; rfl

private theorem sumInt_cauchy_assoc (n : Nat) (f : Nat → Nat → Nat → Int) :
    sumInt (n + 1) (fun a => sumInt (a + 1) (fun b => f b (a - b) (n - a))) =
      sumInt (n + 1) (fun b => sumInt (n - b + 1) (fun c => f b c (n - b - c))) := by
  induction n generalizing f with
  | zero => simp only [sumInt, Nat.sub_self, zero_add]
  | succ m ih =>
    -- Split off `a = m + 1` on LHS and `b = m + 1` + `c = m + 1 - b` on RHS.
    have hlhs : sumInt (m + 2) (fun a => sumInt (a + 1) (fun b => f b (a - b) (m + 1 - a))) =
        sumInt (m + 1) (fun a => sumInt (a + 1) (fun b => f b (a - b) (m + 1 - a))) +
          sumInt (m + 2) (fun b => f b (m + 1 - b) 0) := by
      simp only [sumInt, Nat.sub_self]
    rw [hlhs]
    have hih := ih (fun b c d => f b c (d + 1))
    have h1 : sumInt (m + 1) (fun a => sumInt (a + 1) (fun b => f b (a - b) (m + 1 - a))) =
        sumInt (m + 1) (fun a => sumInt (a + 1) (fun b => f b (a - b) (m - a + 1))) :=
      sumInt_congr (fun a ha => sumInt_congr (fun b _ => by congr 1; omega))
    rw [h1, hih]
    have hrhs : sumInt (m + 2) (fun b => sumInt (m + 1 - b + 1) (fun c => f b c (m + 1 - b - c))) =
        sumInt (m + 1) (fun b => sumInt (m + 1 - b + 1) (fun c => f b c (m + 1 - b - c))) +
          f (m + 1) 0 0 := by
      simp only [sumInt, Nat.sub_self, zero_add]
    rw [hrhs]
    have hstep : sumInt (m + 1) (fun b => sumInt (m + 1 - b + 1) (fun c => f b c (m + 1 - b - c))) =
        sumInt (m + 1) (fun b => sumInt (m - b + 1) (fun c => f b c (m - b - c + 1)) + f b (m + 1 - b) 0) := by
      apply sumInt_congr
      intro b hb
      have heq : m + 1 - b = (m - b) + 1 := by omega
      rw [heq, sumInt]
      congr 1
      · apply sumInt_congr
        intro c hc
        congr 1; omega
      · congr 1; omega
    rw [hstep, sumInt_add]
    simp only [sumInt, Nat.sub_self]
    omega

private theorem sumInt_single {n k : Nat} (hk : k < n) (v : Int) :
    sumInt n (fun i => if i = k then v else 0) = v := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [sumInt]
    cases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with
    | inl hmk =>
      subst hmk
      have h0 : sumInt k (fun i => if i = k then v else 0) = 0 := by
        rw [sumInt_congr (g := fun _ => 0) (fun i hi => by
          have hne : i ≠ k := by omega
          simp [hne]), sumInt_zero]
      rw [h0, zero_add, if_pos rfl]
    | inr hlt =>
      have hne : m ≠ k := by omega
      rw [ih hlt, if_neg hne, add_zero]

private theorem poly2Mul_assoc (f g h : Poly2) :
    poly2Mul (poly2Mul f g) h = poly2Mul f (poly2Mul g h) := by
  apply poly2_ext
  intro i j
  simp only [poly2Mul]
  -- Expand LHS: `∑_a ∑_b (∑_x ∑_y f x y * g (a-x) (b-y)) * h (i-a) (j-b)`
  have hL : sumInt (i + 1) (fun a => sumInt (j + 1) (fun b =>
      sumInt (a + 1) (fun x => sumInt (b + 1) (fun y => f.coeff x y * g.coeff (a - x) (b - y))) *
        h.coeff (i - a) (j - b))) =
      sumInt (i + 1) (fun a => sumInt (a + 1) (fun x =>
        sumInt (j + 1) (fun b => sumInt (b + 1) (fun y =>
          f.coeff x y * g.coeff (a - x) (b - y) * h.coeff (i - a) (j - b))))) := by
    apply sumInt_congr; intro a _
    rw [← sumInt_swap]
    apply sumInt_congr; intro b _
    rw [← sumInt_mul_right]
    apply sumInt_congr; intro x _
    rw [← sumInt_mul_right]
  have hR : sumInt (i + 1) (fun x => sumInt (j + 1) (fun y =>
      f.coeff x y * sumInt (i - x + 1) (fun u => sumInt (j - y + 1) (fun v =>
        g.coeff u v * h.coeff (i - x - u) (j - y - v))))) =
      sumInt (i + 1) (fun x => sumInt (i - x + 1) (fun u =>
        sumInt (j + 1) (fun y => sumInt (j - y + 1) (fun v =>
          f.coeff x y * g.coeff u v * h.coeff (i - x - u) (j - y - v))))) := by
    apply sumInt_congr; intro x _
    rw [← sumInt_swap]
    apply sumInt_congr; intro y _
    rw [← sumInt_mul_left]
    apply sumInt_congr; intro u _
    rw [← sumInt_mul_left]
    apply sumInt_congr; intro v _
    exact (Int.mul_assoc _ _ _).symm
  rw [hL, hR]
  rw [sumInt_cauchy_assoc i (fun x u w =>
    sumInt (j + 1) (fun b => sumInt (b + 1) (fun y =>
      f.coeff x y * g.coeff u (b - y) * h.coeff w (j - b))))]
  apply sumInt_congr; intro x _
  apply sumInt_congr; intro u _
  exact sumInt_cauchy_assoc j (fun y v w => f.coeff x y * g.coeff u v * h.coeff (i - x - u) w)

private theorem poly2Mul_comm (f g : Poly2) : poly2Mul f g = poly2Mul g f := by
  apply poly2_ext
  intro i j
  simp only [poly2Mul]
  rw [← sumInt_rev i]
  apply sumInt_congr; intro a ha
  rw [← sumInt_rev j]
  apply sumInt_congr; intro b hb
  have hi : i - (i - a) = a := by omega
  have hj : j - (j - b) = b := by omega
  rw [hi, hj, Int.mul_comm]

private theorem poly2Mul_one_left (f : Poly2) : poly2Mul (poly2Const 1) f = f := by
  apply poly2_ext
  intro i j
  simp only [poly2Mul, poly2Const]
  have h1 : sumInt (i + 1) (fun a => sumInt (j + 1) (fun b =>
      (if a = 0 ∧ b = 0 then (1 : Int) else 0) * f.coeff (i - a) (j - b))) =
      sumInt (i + 1) (fun a => if a = 0 then f.coeff i j else 0) := by
    apply sumInt_congr; intro a _
    cases a with
    | zero =>
      rw [if_pos rfl]
      have h2 : sumInt (j + 1) (fun b =>
          (if 0 = 0 ∧ b = 0 then (1 : Int) else 0) * f.coeff (i - 0) (j - b)) =
          sumInt (j + 1) (fun b => if b = 0 then f.coeff i j else 0) := by
        apply sumInt_congr; intro b _
        cases b with
        | zero => simp [Nat.sub_zero, one_mul]
        | succ k => simp
      rw [h2, sumInt_single (Nat.zero_lt_succ j)]
    | succ k =>
      rw [if_neg (Nat.succ_ne_zero k)]
      rw [sumInt_congr (g := fun _ => 0) (fun b _ => by simp), sumInt_zero]
  rw [h1, sumInt_single (Nat.zero_lt_succ i)]

private theorem poly2Mul_left_distrib (f g h : Poly2) :
    poly2Mul f (poly2Add g h) = poly2Add (poly2Mul f g) (poly2Mul f h) := by
  apply poly2_ext
  intro i j
  simp only [poly2Mul, poly2Add]
  rw [← sumInt_add]
  apply sumInt_congr; intro a _
  rw [← sumInt_add]
  apply sumInt_congr; intro b _
  exact Int.mul_add _ _ _

private theorem poly2Dq_mul (f g : Poly2) :
    poly2Dq (poly2Mul f g) = poly2Add (poly2Mul (poly2Dq f) g) (poly2Mul f (poly2Dq g)) := by
  apply poly2_ext
  intro i j
  simp only [poly2Dq, poly2Mul, poly2Add]
  rw [← sumInt_mul_left]
  -- Split `((i + 1) : Int) * (f.coeff a b * g.coeff (i + 1 - a) (j - b))`
  -- into `(a : Int) * ... + ((i + 1 - a) : Int) * ...`
  have hsplit : sumInt (i + 2) (fun a =>
      ((i + 1 : Nat) : Int) * sumInt (j + 1) (fun b => f.coeff a b * g.coeff (i + 1 - a) (j - b))) =
      sumInt (i + 2) (fun a =>
        (a : Int) * sumInt (j + 1) (fun b => f.coeff a b * g.coeff (i + 1 - a) (j - b)) +
        ((i + 1 - a : Nat) : Int) * sumInt (j + 1) (fun b => f.coeff a b * g.coeff (i + 1 - a) (j - b))) := by
    apply sumInt_congr; intro a ha
    rw [← Int.add_mul]
    congr 1; omega
  rw [hsplit, sumInt_add]
  congr 1
  · -- First sum: drop `a = 0` term and shift `a = k + 1`
    have hdrop0 : ∀ (n : Nat) (F : Nat → Int), F 0 = 0 →
        sumInt (n + 1) F = sumInt n (fun k => F (k + 1)) := by
      intro n F h0
      induction n with
      | zero => simp only [sumInt, zero_add, h0]
      | succ m ihm =>
        simp only [sumInt] at ihm ⊢
        rw [ihm]
    rw [hdrop0 (i + 1) _ (by simp)]
    apply sumInt_congr; intro a _
    rw [← sumInt_mul_left]
    apply sumInt_congr; intro b _
    have hs : i + 1 - (a + 1) = i - a := by omega
    rw [hs, Int.mul_assoc]
  · -- Second sum: drop `a = i + 1` term
    have hdropLast : ∀ (n : Nat) (F : Nat → Int), F n = 0 → sumInt (n + 1) F = sumInt n F :=
      fun n F h => by simp only [sumInt, h, add_zero]
    rw [hdropLast (i + 1) _ (by simp)]
    apply sumInt_congr; intro a ha
    rw [← sumInt_mul_left]
    apply sumInt_congr; intro b _
    have hs : i + 1 - a = (i - a) + 1 := by omega
    rw [hs, ← Int.mul_assoc, Int.mul_comm (((i - a + 1 : Nat) : Int)), Int.mul_assoc]

private theorem poly2Dp_mul (f g : Poly2) :
    poly2Dp (poly2Mul f g) = poly2Add (poly2Mul (poly2Dp f) g) (poly2Mul f (poly2Dp g)) := by
  apply poly2_ext
  intro i j
  simp only [poly2Dp, poly2Mul, poly2Add]
  rw [← sumInt_mul_left, ← sumInt_add]
  apply sumInt_congr; intro a _
  rw [← sumInt_mul_left]
  have hsplit : sumInt (j + 2) (fun b =>
      ((j + 1 : Nat) : Int) * (f.coeff a b * g.coeff (i - a) (j + 1 - b))) =
      sumInt (j + 2) (fun b =>
        (b : Int) * (f.coeff a b * g.coeff (i - a) (j + 1 - b)) +
        ((j + 1 - b : Nat) : Int) * (f.coeff a b * g.coeff (i - a) (j + 1 - b))) := by
    apply sumInt_congr; intro b hb
    rw [← Int.add_mul]
    congr 1; omega
  rw [hsplit, sumInt_add]
  congr 1
  · have hdrop0 : ∀ (n : Nat) (F : Nat → Int), F 0 = 0 →
        sumInt (n + 1) F = sumInt n (fun k => F (k + 1)) := by
      intro n F h0
      induction n with
      | zero => simp only [sumInt, zero_add, h0]
      | succ m ihm =>
        simp only [sumInt] at ihm ⊢
        rw [ihm]
    rw [hdrop0 (j + 1) _ (by simp)]
    apply sumInt_congr; intro b _
    have hs : j + 1 - (b + 1) = j - b := by omega
    rw [hs, Int.mul_assoc]
  · have hdropLast : ∀ (n : Nat) (F : Nat → Int), F n = 0 → sumInt (n + 1) F = sumInt n F :=
      fun n F h => by simp only [sumInt, h, add_zero]
    rw [hdropLast (j + 1) _ (by simp)]
    apply sumInt_congr; intro b hb
    have hs : j + 1 - b = (j - b) + 1 := by omega
    rw [hs, ← Int.mul_assoc, Int.mul_comm (((j - b + 1 : Nat) : Int)), Int.mul_assoc]

private def poly2Poisson : PoissonAlg Int :=
  mkCommDerPoisson (poly2Const 0) (poly2Const 1) poly2Add poly2Neg poly2Mul poly2Smul
    (fun a b c => poly2_ext fun i j => Int.add_assoc _ _ _)
    (fun a => poly2_ext fun i j => by simp [poly2Add, poly2Const])
    (fun a => poly2_ext fun i j => by simp [poly2Add, poly2Const])
    (fun a => poly2_ext fun i j => by simp [poly2Add, poly2Neg, poly2Const])
    (fun a b => poly2_ext fun i j => Int.add_comm _ _)
    poly2Mul_assoc
    poly2Mul_one_left
    (fun a => by rw [poly2Mul_comm, poly2Mul_one_left])
    poly2Mul_comm
    poly2Mul_left_distrib
    (fun r a b => poly2_ext fun i j => Int.mul_add _ _ _)
    (fun r s a => poly2_ext fun i j => Int.add_mul _ _ _)
    (fun r s a => poly2_ext fun i j => Int.mul_assoc _ _ _)
    (fun a => poly2_ext fun i j => Int.one_mul _)
    (fun a => poly2_ext fun i j => by simp [poly2Smul, poly2Const])
    (fun r a b => poly2_ext fun i j => by
      simp only [poly2Mul, poly2Smul]
      rw [← sumInt_mul_left]
      apply sumInt_congr; intro x _
      rw [← sumInt_mul_left]
      apply sumInt_congr; intro y _
      exact Int.mul_assoc _ _ _)
    poly2Dq poly2Dp
    (fun a b => poly2_ext fun i j => Int.mul_add _ _ _)
    (fun r a => poly2_ext fun i j => by
      simp only [poly2Dq, poly2Smul]
      rw [← Int.mul_assoc, Int.mul_comm (((i + 1 : Nat) : Int)) r, Int.mul_assoc])
    poly2Dq_mul
    (fun a b => poly2_ext fun i j => Int.mul_add _ _ _)
    (fun r a => poly2_ext fun i j => by
      simp only [poly2Dp, poly2Smul]
      rw [← Int.mul_assoc, Int.mul_comm (((j + 1 : Nat) : Int)) r, Int.mul_assoc])
    poly2Dp_mul
    (fun a => poly2_ext fun i j => by
      simp only [poly2Dq, poly2Dp]
      rw [← Int.mul_assoc, Int.mul_comm (((i + 1 : Nat) : Int)), Int.mul_assoc])

private theorem poly2Dq_Q : poly2Dq poly2Q = poly2Const 1 := by
  apply poly2_ext; intro i j
  simp only [poly2Dq, poly2Q, poly2Const]
  cases i with
  | zero => cases j <;> simp
  | succ k => simp

private theorem poly2Dp_Q : poly2Dp poly2Q = poly2Const 0 := by
  apply poly2_ext; intro i j
  simp only [poly2Dp, poly2Q, poly2Const]
  simp

private theorem poly2Dq_P : poly2Dq poly2P = poly2Const 0 := by
  apply poly2_ext; intro i j
  simp only [poly2Dq, poly2P, poly2Const]
  simp

private theorem poly2Dp_P : poly2Dp poly2P = poly2Const 1 := by
  apply poly2_ext; intro i j
  simp only [poly2Dp, poly2P, poly2Const]
  cases j with
  | zero => cases i <;> simp
  | succ k => simp

private theorem poly2Bracket_Q_P : poly2Bracket poly2Q poly2P = poly2Const 1 := by
  simp only [poly2Bracket, poly2Dq_Q, poly2Dp_P, poly2Dp_Q, poly2Dq_P]
  rw [poly2Mul_one_left]
  have h0 : poly2Mul (poly2Const 0) (poly2Const 0) = poly2Const 0 :=
    alg_mul_zero poly2Poisson (poly2Const 0)
  rw [h0]
  apply poly2_ext; intro i j
  simp [poly2Add, poly2Neg, poly2Const]

private theorem poly2_center_iff (h : Poly2) :
    IsPoissonCentral poly2Poisson h ↔ ∃ c : Int, h = poly2Const c := by
  constructor
  · intro hc
    have hp := hc poly2P
    have hq := hc poly2Q
    have hdq : poly2Dq h = poly2Const 0 := by
      have h1 : poly2Bracket h poly2P = poly2Dq h := by
        simp only [poly2Bracket, poly2Dp_P, poly2Dq_P]
        have hm1 : poly2Mul (poly2Dq h) (poly2Const 1) = poly2Dq h :=
          poly2Poisson.mul_one (poly2Dq h)
        have hm0 : poly2Mul (poly2Dp h) (poly2Const 0) = poly2Const 0 :=
          alg_mul_zero poly2Poisson (poly2Dp h)
        have hn0 : poly2Neg (poly2Const 0) = poly2Const 0 := alg_neg_zero poly2Poisson
        rw [hm1, hm0, hn0]
        exact poly2Poisson.add_zero (poly2Dq h)
      rw [← h1]; exact hp
    have hdp : poly2Dp h = poly2Const 0 := by
      have h1 : poly2Bracket h poly2Q = poly2Neg (poly2Dp h) := by
        simp only [poly2Bracket, poly2Dp_Q, poly2Dq_Q]
        have hm1 : poly2Mul (poly2Dp h) (poly2Const 1) = poly2Dp h :=
          poly2Poisson.mul_one (poly2Dp h)
        have hm0 : poly2Mul (poly2Dq h) (poly2Const 0) = poly2Const 0 :=
          alg_mul_zero poly2Poisson (poly2Dq h)
        rw [hm1, hm0]
        exact poly2Poisson.zero_add (poly2Neg (poly2Dp h))
      have hneg : poly2Neg (poly2Dp h) = poly2Const 0 := by rw [← h1]; exact hq
      apply poly2_ext; intro i j
      have h2 := congrArg (fun p : Poly2 => p.coeff i j) hneg
      simp only [poly2Neg, poly2Const] at h2 ⊢
      omega
    refine ⟨h.coeff 0 0, poly2_ext fun i j => ?_⟩
    cases i with
    | zero =>
      cases j with
      | zero => simp [poly2Const]
      | succ k =>
        have hkj := congrArg (fun p : Poly2 => p.coeff 0 k) hdp
        simp only [poly2Dp, poly2Const] at hkj ⊢
        have hne : ((k + 1 : Nat) : Int) ≠ 0 := by omega
        have h0 : ((k + 1 : Nat) : Int) * h.coeff 0 (k + 1) = 0 := by
          simpa using hkj
        rcases Int.mul_eq_zero.mp h0 with hbad | hres
        · exact absurd hbad hne
        · exact hres
    | succ k =>
      have hkj := congrArg (fun p : Poly2 => p.coeff k j) hdq
      simp only [poly2Dq, poly2Const] at hkj ⊢
      have hne : ((k + 1 : Nat) : Int) ≠ 0 := by omega
      have h0 : ((k + 1 : Nat) : Int) * h.coeff (k + 1) j = 0 := by
        simpa using hkj
      rcases Int.mul_eq_zero.mp h0 with hbad | hres
      · exact absurd hbad hne
      · exact hres
  · rintro ⟨c, rfl⟩ g
    have hsm : poly2Const c = poly2Poisson.smul c poly2Poisson.one := by
      apply poly2_ext; intro i j
      show (if i = 0 ∧ j = 0 then c else 0) = c * (if i = 0 ∧ j = 0 then 1 else 0)
      cases i with
      | zero => cases j <;> simp
      | succ k => simp
    rw [hsm, poly2Poisson.bracket_smul_left, bracket_one_left, alg_smul_zero]

private def poly2EulerP (f : Poly2) : Poly2 :=
  poly2Neg (poly2Mul poly2P (poly2Dp f))

private theorem poly2EulerP_conformal : IsConformalPoisDer poly2Poisson 1 poly2EulerP := by

  have hmulP' : ∀ (f : Poly2) (i j : Nat),
      (poly2Mul poly2P f).coeff i j = match j with | 0 => 0 | k + 1 => f.coeff i k := by
    intro f i j
    simp only [poly2Mul, poly2P]
    have h1 : sumInt (i + 1) (fun a => sumInt (j + 1) (fun b =>
        (if a = 0 ∧ b = 1 then (1 : Int) else 0) * f.coeff (i - a) (j - b))) =
        sumInt (i + 1) (fun a => if a = 0 then
          (match j with | 0 => 0 | k + 1 => f.coeff i k) else 0) := by
      apply sumInt_congr; intro a _
      cases a with
      | zero =>
        rw [if_pos rfl]
        cases j with
        | zero =>
          simp only [sumInt, zero_add]
          simp
        | succ k =>
          have h2 : sumInt (k + 2) (fun b =>
              (if 0 = 0 ∧ b = 1 then (1 : Int) else 0) * f.coeff (i - 0) (k + 1 - b)) =
              sumInt (k + 2) (fun b => if b = 1 then f.coeff i k else 0) := by
            apply sumInt_congr; intro b _
            cases b with
            | zero => simp
            | succ m =>
              cases m with
              | zero => simp [Nat.sub_zero]
              | succ r => simp
          rw [h2, sumInt_single (show 1 < k + 2 by omega)]
      | succ r =>
        rw [if_neg (Nat.succ_ne_zero r)]
        rw [sumInt_congr (g := fun _ => 0) (fun b _ => by simp), sumInt_zero]
    rw [h1, sumInt_single (Nat.zero_lt_succ i)]
  have heuler_coeff : ∀ (f : Poly2) (i j : Nat),
      (poly2EulerP f).coeff i j = -((j : Int) * f.coeff i j) := by
    intro f i j
    simp only [poly2EulerP, poly2Neg, hmulP', poly2Dp]
    cases j with
    | zero => simp
    | succ k => rfl
  have hlin_add : ∀ a b : Poly2, poly2EulerP (poly2Add a b) = poly2Add (poly2EulerP a) (poly2EulerP b) := by
    intro a b; apply poly2_ext; intro i j
    simp only [heuler_coeff, poly2Add]
    rw [Int.mul_add, Int.neg_add]
  have hlin_smul : ∀ (r : Int) (a : Poly2), poly2EulerP (poly2Smul r a) = poly2Smul r (poly2EulerP a) := by
    intro r a; apply poly2_ext; intro i j
    simp only [heuler_coeff, poly2Smul]
    rw [← Int.mul_assoc, Int.mul_comm (j : Int) r, Int.mul_assoc, Int.mul_neg]
  have hlin : IsRLinear poly2Poisson poly2EulerP := ⟨hlin_add, hlin_smul⟩
  have hlin_neg : ∀ a : Poly2, poly2EulerP (poly2Neg a) = poly2Neg (poly2EulerP a) :=
    lin_map_neg poly2Poisson hlin
  have hassoc_mul : ∀ a b : Poly2,
      poly2EulerP (poly2Mul a b) = poly2Add (poly2Mul (poly2EulerP a) b) (poly2Mul a (poly2EulerP b)) := by
    intro a b
    have hna : ∀ x y : Poly2, poly2Neg (poly2Add x y) = poly2Add (poly2Neg x) (poly2Neg y) :=
      alg_neg_add poly2Poisson
    have hnm : ∀ x y : Poly2, poly2Mul (poly2Neg x) y = poly2Neg (poly2Mul x y) :=
      alg_neg_mul poly2Poisson
    have hmn : ∀ x y : Poly2, poly2Mul x (poly2Neg y) = poly2Neg (poly2Mul x y) :=
      alg_mul_neg poly2Poisson
    show poly2Neg (poly2Mul poly2P (poly2Dp (poly2Mul a b))) =
      poly2Add (poly2Mul (poly2Neg (poly2Mul poly2P (poly2Dp a))) b)
        (poly2Mul a (poly2Neg (poly2Mul poly2P (poly2Dp b))))
    rw [poly2Dp_mul, poly2Mul_left_distrib, hna, hnm, hmn,
        poly2Mul_assoc poly2P (poly2Dp a) b,
        ← poly2Mul_assoc a poly2P (poly2Dp b),
        poly2Mul_comm a poly2P,
        poly2Mul_assoc poly2P a (poly2Dp b)]
  have hassoc : IsAssocDer poly2Poisson poly2EulerP := ⟨hlin, hassoc_mul⟩
  refine ⟨hassoc, fun a b => ?_⟩
  -- Check `E{a, b} = {E a, b} + {a, E b} + 1 • {a, b}` using `E(dq f) = dq(E f)` and `E(dp f) = dp(E f) + dp f`!
  have hEdq : ∀ f : Poly2, poly2EulerP (poly2Dq f) = poly2Dq (poly2EulerP f) := by
    intro f; apply poly2_ext; intro i j
    simp only [heuler_coeff, poly2Dq]
    rw [Int.mul_neg, ← Int.mul_assoc, Int.mul_comm (j : Int), Int.mul_assoc]
  have hEdp : ∀ f : Poly2, poly2EulerP (poly2Dp f) =
      poly2Add (poly2Dp (poly2EulerP f)) (poly2Dp f) := by
    intro f; apply poly2_ext; intro i j
    simp only [heuler_coeff, poly2Dp, poly2Add]
    have h1 : -(((j : Int) * (((j + 1 : Nat) : Int) * f.coeff i (j + 1)))) =
        (((j + 1 : Nat) : Int) * -(((j + 1 : Nat) : Int) * f.coeff i (j + 1))) +
          (((j + 1 : Nat) : Int) * f.coeff i (j + 1)) := by
      have hj : ((j + 1 : Nat) : Int) = (j : Int) + 1 := by omega
      rw [hj, Int.mul_neg, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.neg_mul,
          ← Int.neg_mul (((j : Int) + 1) * ((j : Int) + 1)), ← Int.add_mul]
      congr 1
      have : -((j : Int) * ((j : Int) + 1)) = -(((j : Int) + 1) * ((j : Int) + 1)) + ((j : Int) + 1) := by
        rw [Int.add_mul, Int.mul_add, Int.mul_one, Int.one_mul]
        omega
      exact this
    exact h1
  dsimp only [poly2Poisson, mkCommDerPoisson] at a b ⊢
  show poly2EulerP (poly2Bracket a b) =
    poly2Add (poly2Add (poly2Bracket (poly2EulerP a) b) (poly2Bracket a (poly2EulerP b)))
      (poly2Smul 1 (poly2Bracket a b))
  have hone : poly2Smul 1 (poly2Bracket a b) = poly2Bracket a b :=
    poly2Poisson.one_smul (poly2Bracket a b)
  rw [hone]
  simp only [poly2Bracket]
  have hrd : ∀ x y z : Poly2, poly2Mul (poly2Add x y) z = poly2Add (poly2Mul x z) (poly2Mul y z) :=
    alg_right_distrib poly2Poisson
  have hna : ∀ x y : Poly2, poly2Neg (poly2Add x y) = poly2Add (poly2Neg x) (poly2Neg y) :=
    alg_neg_add poly2Poisson
  rw [hlin_add, hlin_neg, hassoc_mul, hassoc_mul,
      hEdq, hEdp, hEdq, hEdp,
      poly2Mul_left_distrib, hrd, hna, hna]
  let A1 := poly2Mul (poly2Dq (poly2EulerP a)) (poly2Dp b)
  let A2 := poly2Mul (poly2Dq a) (poly2Dp (poly2EulerP b))
  let A3 := poly2Mul (poly2Dq a) (poly2Dp b)
  let B1 := poly2Mul (poly2Dp (poly2EulerP a)) (poly2Dq b)
  let B2 := poly2Mul (poly2Dp a) (poly2Dq (poly2EulerP b))
  let B3 := poly2Mul (poly2Dp a) (poly2Dq b)
  change poly2Add (poly2Add A1 (poly2Add A2 A3))
      (poly2Add (poly2Add (poly2Neg B1) (poly2Neg B3)) (poly2Neg B2)) =
    poly2Add (poly2Add (poly2Add A1 (poly2Neg B1)) (poly2Add A2 (poly2Neg B2)))
      (poly2Add A3 (poly2Neg B3))
  have hac : ∀ x y : Poly2, poly2Add x y = poly2Add y x := poly2Poisson.add_comm
  have haa : ∀ x y z : Poly2, poly2Add (poly2Add x y) z = poly2Add x (poly2Add y z) := poly2Poisson.add_assoc
  have ha4 : ∀ x y z w : Poly2, poly2Add (poly2Add x y) (poly2Add z w) = poly2Add (poly2Add x z) (poly2Add y w) :=
    alg_add4 poly2Poisson
  rw [hac (poly2Neg B1) (poly2Neg B3), haa (poly2Neg B3), hac (poly2Neg B3),
      ← haa A1 A2 A3,
      ha4 (poly2Add A1 A2) A3 (poly2Add (poly2Neg B1) (poly2Neg B2)) (poly2Neg B3),
      ha4 A1 A2 (poly2Neg B1) (poly2Neg B2)]

private theorem part3 :
    ∃ A : PoissonAlg Int,
      ∃ hEq : A.carrier = Poly2,
        hEq ▸ A.zero = poly2Const 0 ∧
        hEq ▸ A.one = poly2Const 1 ∧
        (∀ f g, hEq ▸ A.add (hEq.symm ▸ f) (hEq.symm ▸ g) = poly2Add f g) ∧
        (∀ r f, hEq ▸ A.smul r (hEq.symm ▸ f) = poly2Smul r f) ∧
        (∀ f g, hEq ▸ A.mul (hEq.symm ▸ f) (hEq.symm ▸ g) = poly2Mul f g) ∧
        (∀ f g, hEq ▸ A.bracket (hEq.symm ▸ f) (hEq.symm ▸ g) = poly2Bracket f g) ∧
        poly2Bracket poly2Q poly2P = poly2Const 1 ∧
        (∀ h, IsPoissonCentral A (hEq.symm ▸ h) ↔ ∃ c : Int, h = poly2Const c) ∧
        (∀ D, IsLieDer A D → ∃! c : Int, D A.one = A.smul c A.one) ∧
        (∃ Dconf : A.carrier → A.carrier,
          IsLieDer A Dconf ∧
          ¬ IsAssocDer A Dconf ∧
          Dconf A.one = A.one ∧
          ∀ D, IsLieDer A D →
            ∃! c : Int,
              let D0 := fun f => A.add (D f) (A.neg (A.smul c (Dconf f)))
              IsLieDer A D0 ∧ D0 A.one = A.zero) := by
  refine ⟨poly2Poisson, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, poly2Bracket_Q_P, poly2_center_iff, ?_, ?_⟩
  · intro D hD
    have h1cent : IsPoissonCentral poly2Poisson poly2Poisson.one :=
      fun g => bracket_one_left poly2Poisson g
    have hD1cent : IsPoissonCentral poly2Poisson (D poly2Poisson.one) :=
      lieDer_preserves_center poly2Poisson hD h1cent
    rcases (poly2_center_iff (D poly2Poisson.one)).mp hD1cent with ⟨c, hc⟩
    refine ⟨c, ?_, ?_⟩
    · rw [hc]
      apply poly2_ext; intro i j
      show (if i = 0 ∧ j = 0 then c else 0) = c * (if i = 0 ∧ j = 0 then 1 else 0)
      cases i with
      | zero => cases j <;> simp
      | succ k => simp
    · intro c' hc'
      have h00 := congrArg (fun p : Poly2 => p.coeff 0 0) (hc'.symm.trans hc)
      simp only [poly2Poisson, mkCommDerPoisson, poly2Smul, poly2Const] at h00
      simpa using h00
  · let Dconf : poly2Poisson.carrier → poly2Poisson.carrier := fun f => poly2Poisson.add (poly2EulerP f) (poly2Poisson.smul 1 f)
    have hDconf_lie : IsLieDer poly2Poisson Dconf := by
      have h0 := conformal_plus_central_isLieDer poly2Poisson 1 poly2EulerP (fun _ => 0)
        poly2EulerP_conformal ⟨fun _ _ => rfl, fun _ _ => (Int.mul_zero _).symm⟩ (fun _ _ => rfl)
      have heq : (fun f => poly2Poisson.add (poly2Poisson.add (poly2EulerP f) (poly2Poisson.smul 1 f))
          (poly2Poisson.smul 0 poly2Poisson.one)) = Dconf := by
        funext f; rw [poly2Poisson.zero_smul, poly2Poisson.add_zero]
      exact heq ▸ h0
    have hDconf_not_assoc : ¬ IsAssocDer poly2Poisson Dconf := by
      intro ha
      have h1 := (conformal_isAssocDer_iff poly2Poisson 1 poly2EulerP poly2EulerP_conformal).mp ha
      have h00 := congrArg (fun p : Poly2 => p.coeff 0 0) h1
      simp only [poly2Poisson, mkCommDerPoisson, poly2Smul, poly2Const] at h00
      simp at h00
    have hDconf_one : Dconf poly2Poisson.one = poly2Poisson.one := by
      show poly2Poisson.add (poly2EulerP poly2Poisson.one) (poly2Poisson.smul 1 poly2Poisson.one) =
        poly2Poisson.one
      rw [assocDer_one poly2Poisson poly2EulerP_conformal.1, poly2Poisson.zero_add,
          poly2Poisson.one_smul]
    refine ⟨Dconf, hDconf_lie, hDconf_not_assoc, hDconf_one, fun D hD => ?_⟩
    have h1cent : IsPoissonCentral poly2Poisson poly2Poisson.one :=
      fun g => bracket_one_left poly2Poisson g
    rcases (poly2_center_iff (D poly2Poisson.one)).mp
      (lieDer_preserves_center poly2Poisson hD h1cent) with ⟨c, hc⟩
    have hD1 : D poly2Poisson.one = poly2Poisson.smul c poly2Poisson.one := by
      rw [hc]
      apply poly2_ext; intro i j
      show (if i = 0 ∧ j = 0 then c else 0) = c * (if i = 0 ∧ j = 0 then 1 else 0)
      cases i with
      | zero => cases j <;> simp
      | succ k => simp
    refine ⟨c, ?_, ?_⟩
    · refine ⟨⟨⟨fun a b => ?_, fun r a => ?_⟩, fun a b => ?_⟩, ?_⟩
      · dsimp only
        rw [hD.1.1, hDconf_lie.1.1, poly2Poisson.smul_add, alg_neg_add, alg_add4]
      · dsimp only
        rw [hD.1.2, hDconf_lie.1.2, ← poly2Poisson.mul_smul, Int.mul_comm c r,
            poly2Poisson.mul_smul, poly2Poisson.smul_add, alg_smul_neg]
      · dsimp only
        rw [hD.2, hDconf_lie.2, poly2Poisson.smul_add, alg_neg_add,
            poly2Poisson.bracket_add_left, bracket_add_right,
            bracket_neg_left, bracket_neg_right,
            poly2Poisson.bracket_smul_left, bracket_smul_right, alg_add4]
      · dsimp only
        rw [hDconf_one, hD1, poly2Poisson.add_neg_cancel]
    · intro c' ⟨_, hc'⟩
      dsimp only at hc'
      rw [hDconf_one, hD1] at hc'
      have heq := alg_sub_eq_zero poly2Poisson hc'
      have h00 := congrArg (fun p : Poly2 => p.coeff 0 0) heq
      simp only [poly2Poisson, mkCommDerPoisson, poly2Smul, poly2Const] at h00
      simpa using h00.symm

/-! ## Section 4: Part 4 — Concrete Compact Symplectic 2-Torus Model `Z[u^{+-1}, v^{+-1}]` (`Torus2`) -/

private theorem torus2Eval_append (L1 L2 : List (Int × Int × Int)) (i j : Int) :
    torus2Eval (L1 ++ L2) i j = torus2Eval L1 i j + torus2Eval L2 i j := by
  induction L1 with
  | nil => simp [torus2Eval]
  | cons hd tl ih =>
    rcases hd with ⟨m, n, c⟩
    simp only [List.cons_append, torus2Eval, ih, Int.add_assoc]

private abbrev torus2NegList (L : List (Int × Int × Int)) : List (Int × Int × Int) :=
  L.map (fun t => (t.1, t.2.1, -t.2.2))

private theorem torus2Eval_neg (L : List (Int × Int × Int)) (i j : Int) :
    torus2Eval (torus2NegList L) i j = -torus2Eval L i j := by
  induction L with
  | nil => simp [torus2NegList, torus2Eval]
  | cons hd tl ih =>
    rcases hd with ⟨m, n, c⟩
    simp only [torus2NegList, List.map_cons, torus2Eval] at ih ⊢
    rw [ih, Int.neg_add]
    congr 1
    cases (inferInstance : Decidable (m = i ∧ n = j)) with
    | isTrue h => simp [h]
    | isFalse h => simp [h]

private abbrev torus2SmulList (r : Int) (L : List (Int × Int × Int)) : List (Int × Int × Int) :=
  L.map (fun t => (t.1, t.2.1, r * t.2.2))

private theorem torus2Eval_smul (r : Int) (L : List (Int × Int × Int)) (i j : Int) :
    torus2Eval (torus2SmulList r L) i j = r * torus2Eval L i j := by
  induction L with
  | nil => simp [torus2SmulList, torus2Eval]
  | cons hd tl ih =>
    rcases hd with ⟨m, n, c⟩
    simp only [torus2SmulList, List.map_cons, torus2Eval] at ih ⊢
    rw [ih, Int.mul_add]
    congr 1
    cases (inferInstance : Decidable (m = i ∧ n = j)) with
    | isTrue h => simp [h]
    | isFalse h => simp [h]

private abbrev torus2MulTerm (m n c : Int) (L : List (Int × Int × Int)) : List (Int × Int × Int) :=
  L.map (fun t => (m + t.1, n + t.2.1, c * t.2.2))

private theorem torus2Eval_mulTerm (m n c : Int) (L : List (Int × Int × Int)) (i j : Int) :
    torus2Eval (torus2MulTerm m n c L) i j = c * torus2Eval L (i - m) (j - n) := by
  induction L with
  | nil => simp [torus2MulTerm, torus2Eval]
  | cons hd tl ih =>
    rcases hd with ⟨r, s, d⟩
    simp only [torus2MulTerm, List.map_cons, torus2Eval] at ih ⊢
    rw [ih, Int.mul_add]
    congr 1
    have hiff : (m + r = i ∧ n + s = j) ↔ (r = i - m ∧ s = j - n) := by omega
    cases (inferInstance : Decidable (r = i - m ∧ s = j - n)) with
    | isTrue h => rw [if_pos (hiff.mpr h), if_pos h]
    | isFalse h => rw [if_neg (fun hm => h (hiff.mp hm)), if_neg h, Int.mul_zero]

private abbrev torus2MulList : List (Int × Int × Int) → List (Int × Int × Int) → List (Int × Int × Int)
  | [], _ => []
  | (m, n, c) :: tl, L2 => torus2MulTerm m n c L2 ++ torus2MulList tl L2

private theorem torus2Eval_mulList_cons_right (L1 : List (Int × Int × Int))
    (m n c : Int) (L2 : List (Int × Int × Int)) (i j : Int) :
    torus2Eval (torus2MulList L1 ((m, n, c) :: L2)) i j =
      c * torus2Eval L1 (i - m) (j - n) + torus2Eval (torus2MulList L1 L2) i j := by
  induction L1 with
  | nil => simp [torus2Eval]
  | cons hd tl ih =>
    rcases hd with ⟨r, s, d⟩
    simp only [torus2MulList, torus2Eval_append, torus2Eval_mulTerm, torus2Eval] at ih ⊢
    rw [ih, Int.mul_add, Int.mul_add]
    have hterm : d * (if m = i - r ∧ n = j - s then c else 0) =
        c * (if r = i - m ∧ s = j - n then d else 0) := by
      have hiff : (m = i - r ∧ n = j - s) ↔ (r = i - m ∧ s = j - n) := by omega
      cases (inferInstance : Decidable (r = i - m ∧ s = j - n)) with
      | isTrue h => rw [if_pos (hiff.mpr h), if_pos h, Int.mul_comm]
      | isFalse h => rw [if_neg (fun hm => h (hiff.mp hm)), if_neg h, Int.mul_zero, Int.mul_zero]
    rw [hterm]
    omega

private theorem torus2Eval_mulList_comm (L1 L2 : List (Int × Int × Int)) (i j : Int) :
    torus2Eval (torus2MulList L1 L2) i j = torus2Eval (torus2MulList L2 L1) i j := by
  induction L1 with
  | nil =>
    induction L2 with
    | nil => rfl
    | cons hd2 tl2 ih2 =>
      rcases hd2 with ⟨r, s, d⟩
      simp only [torus2MulList, torus2Eval_append, torus2Eval_mulTerm, torus2Eval,
        Int.mul_zero, Int.zero_add]
      exact ih2
  | cons hd1 tl1 ih1 =>
    rcases hd1 with ⟨m, n, c⟩
    simp only [torus2MulList, torus2Eval_append, torus2Eval_mulTerm, ih1]
    rw [torus2Eval_mulList_cons_right]

private theorem torus2Eval_mulList_congr_right {L1 L2 L2' : List (Int × Int × Int)}
    (h : torus2Rel L2 L2') : torus2Rel (torus2MulList L1 L2) (torus2MulList L1 L2') := by
  intro i j
  induction L1 with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨m, n, c⟩
    simp only [torus2MulList, torus2Eval_append, torus2Eval_mulTerm, h (i - m) (j - n), ih]

private theorem torus2Eval_mulList_congr {L1 L1' L2 L2' : List (Int × Int × Int)}
    (h1 : torus2Rel L1 L1') (h2 : torus2Rel L2 L2') :
    torus2Rel (torus2MulList L1 L2) (torus2MulList L1' L2') := by
  intro i j
  calc torus2Eval (torus2MulList L1 L2) i j
      = torus2Eval (torus2MulList L1 L2') i j := torus2Eval_mulList_congr_right h2 i j
    _ = torus2Eval (torus2MulList L2' L1) i j := torus2Eval_mulList_comm L1 L2' i j
    _ = torus2Eval (torus2MulList L2' L1') i j := torus2Eval_mulList_congr_right h1 i j
    _ = torus2Eval (torus2MulList L1' L2') i j := torus2Eval_mulList_comm L2' L1' i j

private abbrev torus2D1List (L : List (Int × Int × Int)) : List (Int × Int × Int) :=
  L.map (fun t => (t.1, t.2.1, t.1 * t.2.2))

private abbrev torus2D2List (L : List (Int × Int × Int)) : List (Int × Int × Int) :=
  L.map (fun t => (t.1, t.2.1, t.2.1 * t.2.2))

private theorem torus2Eval_D1 (L : List (Int × Int × Int)) (i j : Int) :
    torus2Eval (torus2D1List L) i j = i * torus2Eval L i j := by
  induction L with
  | nil => simp [torus2D1List, torus2Eval]
  | cons hd tl ih =>
    rcases hd with ⟨m, n, c⟩
    simp only [torus2D1List, List.map_cons, torus2Eval] at ih ⊢
    rw [ih, Int.mul_add]
    congr 1
    cases (inferInstance : Decidable (m = i ∧ n = j)) with
    | isTrue h => rcases h with ⟨rfl, rfl⟩; simp
    | isFalse h => simp [h]

private theorem torus2Eval_D2 (L : List (Int × Int × Int)) (i j : Int) :
    torus2Eval (torus2D2List L) i j = j * torus2Eval L i j := by
  induction L with
  | nil => simp [torus2D2List, torus2Eval]
  | cons hd tl ih =>
    rcases hd with ⟨m, n, c⟩
    simp only [torus2D2List, List.map_cons, torus2Eval] at ih ⊢
    rw [ih, Int.mul_add]
    congr 1
    cases (inferInstance : Decidable (m = i ∧ n = j)) with
    | isTrue h => rcases h with ⟨rfl, rfl⟩; simp
    | isFalse h => simp [h]

private abbrev torus2Zero : Torus2 := Quot.mk torus2Rel []
private abbrev torus2One : Torus2 := torus2Mono 0 0 1

private abbrev torus2Add (a b : Torus2) : Torus2 :=
  Quot.lift (fun L1 => Quot.lift (fun L2 => Quot.mk torus2Rel (L1 ++ L2))
    (fun L2 L2' h2 => Quot.sound fun i j => by
      rw [torus2Eval_append, torus2Eval_append, h2 i j]) b)
    (fun L1 L1' h1 => by
      induction b using Quot.ind with | _ L2 =>
      exact Quot.sound fun i j => by
        rw [torus2Eval_append, torus2Eval_append, h1 i j]) a

private abbrev torus2Neg : Torus2 → Torus2 :=
  Quot.lift (fun L => Quot.mk torus2Rel (torus2NegList L))
    (fun L1 L2 h => Quot.sound fun i j => by
      rw [torus2Eval_neg, torus2Eval_neg, h i j])

private abbrev torus2Smul (r : Int) : Torus2 → Torus2 :=
  Quot.lift (fun L => Quot.mk torus2Rel (torus2SmulList r L))
    (fun L1 L2 h => Quot.sound fun i j => by
      rw [torus2Eval_smul, torus2Eval_smul, h i j])

private abbrev torus2Mul (a b : Torus2) : Torus2 :=
  Quot.lift (fun L1 => Quot.lift (fun L2 => Quot.mk torus2Rel (torus2MulList L1 L2))
    (fun _ _ h2 => Quot.sound (torus2Eval_mulList_congr (fun _ _ => rfl) h2)) b)
    (fun _ _ h1 => by
      induction b using Quot.ind with | _ L2 =>
      exact Quot.sound (torus2Eval_mulList_congr h1 (fun _ _ => rfl))) a

private abbrev torus2D1 : Torus2 → Torus2 :=
  Quot.lift (fun L => Quot.mk torus2Rel (torus2D1List L))
    (fun L1 L2 h => Quot.sound fun i j => by
      rw [torus2Eval_D1, torus2Eval_D1, h i j])

private abbrev torus2D2 : Torus2 → Torus2 :=
  Quot.lift (fun L => Quot.mk torus2Rel (torus2D2List L))
    (fun L1 L2 h => Quot.sound fun i j => by
      rw [torus2Eval_D2, torus2Eval_D2, h i j])

private theorem torus2MulList_append_left (L1 L2 L3 : List (Int × Int × Int)) :
    torus2MulList (L1 ++ L2) L3 = torus2MulList L1 L3 ++ torus2MulList L2 L3 := by
  induction L1 with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨m, n, c⟩
    simp only [List.cons_append, torus2MulList, ih, List.append_assoc]

private theorem torus2MulList_assoc (L1 L2 L3 : List (Int × Int × Int)) (i j : Int) :
    torus2Eval (torus2MulList (torus2MulList L1 L2) L3) i j =
      torus2Eval (torus2MulList L1 (torus2MulList L2 L3)) i j := by
  induction L1 with
  | nil => rfl
  | cons hd1 tl1 ih1 =>
    rcases hd1 with ⟨m, n, c⟩
    simp only [torus2MulList, torus2MulList_append_left, torus2Eval_append,
      torus2Eval_mulTerm, ih1]
    congr 1
    clear ih1
    induction L2 with
    | nil => simp [torus2MulTerm, torus2MulList, torus2Eval]
    | cons hd2 tl2 ih2 =>
      rcases hd2 with ⟨r, s, d⟩
      simp only [torus2MulTerm, List.map_cons, torus2MulList, torus2Eval_append,
        torus2Eval_mulTerm] at ih2 ⊢
      rw [ih2, Int.mul_add, Int.mul_assoc]
      congr 1
      have hi : i - (m + r) = i - m - r := by omega
      have hj : j - (n + s) = j - n - s := by omega
      rw [hi, hj]

private theorem torus2D1_mulList (L1 L2 : List (Int × Int × Int)) (i j : Int) :
    torus2Eval (torus2D1List (torus2MulList L1 L2)) i j =
      torus2Eval (torus2MulList (torus2D1List L1) L2 ++ torus2MulList L1 (torus2D1List L2)) i j := by
  rw [torus2Eval_D1, torus2Eval_append]
  induction L1 with
  | nil => simp [torus2D1List, torus2MulList, torus2Eval]
  | cons hd tl ih =>
    rcases hd with ⟨m, n, c⟩
    have hcons : torus2D1List ((m, n, c) :: tl) = (m, n, m * c) :: torus2D1List tl := rfl
    rw [hcons]
    simp only [torus2MulList, torus2Eval_append, torus2Eval_mulTerm]
    rw [Int.mul_add, ih, torus2Eval_D1]
    have hsplit : ∀ v : Int, i * (c * v) = m * c * v + c * ((i - m) * v) := by
      intro v
      have hi : i = m + (i - m) := by omega
      rw [← Int.mul_assoc, ← Int.mul_assoc c (i - m) v, Int.mul_comm c (i - m),
          ← Int.add_mul, ← Int.add_mul, ← hi]
    rw [hsplit (torus2Eval L2 (i - m) (j - n))]
    omega

private theorem torus2D2_mulList (L1 L2 : List (Int × Int × Int)) (i j : Int) :
    torus2Eval (torus2D2List (torus2MulList L1 L2)) i j =
      torus2Eval (torus2MulList (torus2D2List L1) L2 ++ torus2MulList L1 (torus2D2List L2)) i j := by
  rw [torus2Eval_D2, torus2Eval_append]
  induction L1 with
  | nil => simp [torus2D2List, torus2MulList, torus2Eval]
  | cons hd tl ih =>
    rcases hd with ⟨m, n, c⟩
    have hcons : torus2D2List ((m, n, c) :: tl) = (m, n, n * c) :: torus2D2List tl := rfl
    rw [hcons]
    simp only [torus2MulList, torus2Eval_append, torus2Eval_mulTerm]
    rw [Int.mul_add, ih, torus2Eval_D2]
    have hsplit : ∀ v : Int, j * (c * v) = n * c * v + c * ((j - n) * v) := by
      intro v
      have hj : j = n + (j - n) := by omega
      rw [← Int.mul_assoc, ← Int.mul_assoc c (j - n) v, Int.mul_comm c (j - n),
          ← Int.add_mul, ← Int.add_mul, ← hj]
    rw [hsplit (torus2Eval L2 (i - m) (j - n))]
    omega

private def torus2Poisson : PoissonAlg Int :=
  mkCommDerPoisson torus2Zero torus2One torus2Add torus2Neg torus2Mul torus2Smul
    (fun a b c => by
      induction a using Quot.ind with | _ L1 =>
      induction b using Quot.ind with | _ L2 =>
      induction c using Quot.ind with | _ L3 =>
      exact Quot.sound fun i j => by simp only [torus2Eval_append, Int.add_assoc])
    (fun a => by
      induction a using Quot.ind with | _ L =>
      exact Quot.sound fun i j => by simp only [torus2Eval_append, torus2Eval, Int.zero_add])
    (fun a => by
      induction a using Quot.ind with | _ L =>
      exact Quot.sound fun i j => by simp only [torus2Eval_append, torus2Eval, Int.add_zero])
    (fun a => by
      induction a using Quot.ind with | _ L =>
      exact Quot.sound fun i j => by simp only [torus2Eval_append, torus2Eval_neg, torus2Eval, Int.add_right_neg])
    (fun a b => by
      induction a using Quot.ind with | _ L1 =>
      induction b using Quot.ind with | _ L2 =>
      exact Quot.sound fun i j => by simp only [torus2Eval_append, Int.add_comm])
    (fun a b c => by
      induction a using Quot.ind with | _ L1 =>
      induction b using Quot.ind with | _ L2 =>
      induction c using Quot.ind with | _ L3 =>
      exact Quot.sound (torus2MulList_assoc L1 L2 L3))
    (fun a => by
      induction a using Quot.ind with | _ L =>
      exact Quot.sound fun i j => by
        simp only [torus2MulList, torus2Eval_append, torus2Eval_mulTerm, torus2Eval,
          Int.one_mul, Int.sub_zero, Int.add_zero])
    (fun a => by
      induction a using Quot.ind with | _ L =>
      exact Quot.sound fun i j => by
        rw [torus2Eval_mulList_comm]
        simp only [torus2MulList, torus2Eval_append, torus2Eval_mulTerm, torus2Eval,
          Int.one_mul, Int.sub_zero, Int.add_zero])
    (fun a b => by
      induction a using Quot.ind with | _ L1 =>
      induction b using Quot.ind with | _ L2 =>
      exact Quot.sound (torus2Eval_mulList_comm L1 L2))
    (fun a b c => by
      induction a using Quot.ind with | _ L1 =>
      induction b using Quot.ind with | _ L2 =>
      induction c using Quot.ind with | _ L3 =>
      exact Quot.sound fun i j => by
        rw [torus2Eval_mulList_comm, torus2MulList_append_left, torus2Eval_append,
            torus2Eval_mulList_comm L2 L1, torus2Eval_mulList_comm L3 L1, ← torus2Eval_append])
    (fun r a b => by
      induction a using Quot.ind with | _ L1 =>
      induction b using Quot.ind with | _ L2 =>
      exact Quot.sound fun i j => by simp only [torus2Eval_smul, torus2Eval_append, Int.mul_add])
    (fun r s a => by
      induction a using Quot.ind with | _ L =>
      exact Quot.sound fun i j => by simp only [torus2Eval_smul, torus2Eval_append, Int.add_mul])
    (fun r s a => by
      induction a using Quot.ind with | _ L =>
      exact Quot.sound fun i j => by simp only [torus2Eval_smul, Int.mul_assoc])
    (fun a => by
      induction a using Quot.ind with | _ L =>
      exact Quot.sound fun i j => by simp only [torus2Eval_smul, Int.one_mul])
    (fun a => by
      induction a using Quot.ind with | _ L =>
      exact Quot.sound fun i j => by simp only [torus2Eval_smul, torus2Eval, Int.zero_mul])
    (fun r a b => by
      induction a using Quot.ind with | _ L1 =>
      induction b using Quot.ind with | _ L2 =>
      exact Quot.sound fun i j => by
        induction L1 with
        | nil => simp [torus2SmulList, torus2MulList, torus2Eval]
        | cons hd tl ih =>
          rcases hd with ⟨m, n, c⟩
          simp only [torus2SmulList, List.map_cons, torus2MulList, torus2Eval_append,
            torus2Eval_mulTerm, torus2Eval_smul] at ih ⊢
          rw [ih, Int.mul_add, Int.mul_assoc])
    torus2D1 torus2D2
    (fun a b => by
      induction a using Quot.ind with | _ L1 =>
      induction b using Quot.ind with | _ L2 =>
      exact Quot.sound fun i j => by simp only [torus2Eval_D1, torus2Eval_append, Int.mul_add])
    (fun r a => by
      induction a using Quot.ind with | _ L =>
      exact Quot.sound fun i j => by
        simp only [torus2Eval_D1, torus2Eval_smul]
        rw [← Int.mul_assoc, Int.mul_comm i r, Int.mul_assoc])
    (fun a b => by
      induction a using Quot.ind with | _ L1 =>
      induction b using Quot.ind with | _ L2 =>
      exact Quot.sound (torus2D1_mulList L1 L2))
    (fun a b => by
      induction a using Quot.ind with | _ L1 =>
      induction b using Quot.ind with | _ L2 =>
      exact Quot.sound fun i j => by simp only [torus2Eval_D2, torus2Eval_append, Int.mul_add])
    (fun r a => by
      induction a using Quot.ind with | _ L =>
      exact Quot.sound fun i j => by
        simp only [torus2Eval_D2, torus2Eval_smul]
        rw [← Int.mul_assoc, Int.mul_comm j r, Int.mul_assoc])
    (fun a b => by
      induction a using Quot.ind with | _ L1 =>
      induction b using Quot.ind with | _ L2 =>
      exact Quot.sound (torus2D2_mulList L1 L2))
    (fun a => by
      induction a using Quot.ind with | _ L =>
      exact Quot.sound fun i j => by
        simp only [torus2Eval_D1, torus2Eval_D2]
        rw [← Int.mul_assoc, Int.mul_comm i j, Int.mul_assoc])
private theorem torus2Trace_bracket_zero (f g : torus2Poisson.carrier) :
    torus2Trace (torus2Poisson.bracket f g) = 0 := by
  induction f using Quot.ind with | _ L1 =>
  induction g using Quot.ind with | _ L2 =>
  show torus2Eval (torus2MulList (torus2D1List L1) (torus2D2List L2) ++
      torus2NegList (torus2MulList (torus2D2List L1) (torus2D1List L2))) 0 0 = 0
  rw [torus2Eval_append, torus2Eval_neg]
  induction L1 with
  | nil => simp [torus2D1List, torus2D2List, torus2MulList, torus2Eval]
  | cons hd tl ih =>
    rcases hd with ⟨m, n, c⟩
    simp only [torus2D1List, torus2D2List, List.map_cons, torus2MulList, torus2Eval_append,
      torus2Eval_mulTerm, torus2Eval_D1, torus2Eval_D2, Int.zero_sub] at ih ⊢
    have hterm : m * c * (-n * torus2Eval L2 (-m) (-n)) +
        -(n * c * (-m * torus2Eval L2 (-m) (-n))) = 0 := by
      have h1 : m * c * (-n * torus2Eval L2 (-m) (-n)) =
          -(m * n * c * torus2Eval L2 (-m) (-n)) := by
        rw [Int.neg_mul, Int.mul_neg, ← Int.mul_assoc (m * c),
            Int.mul_assoc m c n, Int.mul_comm c n, ← Int.mul_assoc m n c]
      have h2 : n * c * (-m * torus2Eval L2 (-m) (-n)) =
          -(m * n * c * torus2Eval L2 (-m) (-n)) := by
        rw [Int.neg_mul, Int.mul_neg, ← Int.mul_assoc (n * c),
            Int.mul_assoc n c m, Int.mul_comm c m, ← Int.mul_assoc n m c, Int.mul_comm n m]
      rw [h1, h2, Int.neg_neg, Int.add_left_neg]
    rw [Int.neg_add]
    omega

private theorem part4 :
    ∃ B : PoissonAlg Int,
      ∃ hEq : B.carrier = Torus2,
        hEq ▸ B.one = torus2Mono 0 0 1 ∧
        (let tau : B.carrier → Int := fun x => torus2Trace (hEq ▸ x)
         IsRFunctional B tau ∧
         tau B.one = 1 ∧
         (∀ f g, tau (B.bracket f g) = 0) ∧
         (let Dtau : B.carrier → B.carrier := fun f => B.smul (tau f) B.one
          IsLieDer B Dtau ∧
          ¬ IsAssocDer B Dtau ∧
          ∀ (X : B.carrier → B.carrier) (c : Int),
            IsAssocDer B X → Dtau ≠ fun f => B.add (X f) (B.smul c f))) := by
  refine ⟨torus2Poisson, rfl, rfl, ?_⟩
  have htau_lin : IsRFunctional torus2Poisson torus2Trace := by
    refine ⟨fun a b => by
              induction a using Quot.ind with | _ L1 =>
              induction b using Quot.ind with | _ L2 =>
              exact torus2Eval_append L1 L2 0 0,
            fun r a => by
              induction a using Quot.ind with | _ L =>
              exact torus2Eval_smul r L 0 0⟩
  have htau_one : torus2Trace torus2Poisson.one = 1 := by
    show torus2Eval [(0, 0, 1)] 0 0 = 1
    simp [torus2Eval]
  have hDtau_lie : IsLieDer torus2Poisson (fun f => torus2Poisson.smul (torus2Trace f) torus2Poisson.one) :=
    (central_isLieDer_iff torus2Poisson torus2Trace htau_lin).mpr (fun f g => by
      rw [torus2Trace_bracket_zero, torus2Poisson.zero_smul])
  have hDtau_not_assoc : ¬ IsAssocDer torus2Poisson (fun f => torus2Poisson.smul (torus2Trace f) torus2Poisson.one) := by
    apply central_not_isAssocDer
    intro h0
    have htr := congrArg torus2Trace h0
    rw [htau_one, torus2Poisson.one_smul, htau_one] at htr
    have htr0 : torus2Trace torus2Poisson.zero = 0 := rfl
    rw [htr0] at htr
    omega
  refine ⟨htau_lin, htau_one, torus2Trace_bracket_zero, hDtau_lie, hDtau_not_assoc, ?_⟩
  intro X c hX heq
  dsimp only at heq
  -- Evaluate at `1`: `1 • 1 = X(1) + c • 1 = c • 1`, so `c = 1`.
  have h1 := congrFun heq torus2Poisson.one
  rw [htau_one, assocDer_one torus2Poisson hX, torus2Poisson.zero_add] at h1
  have hc : c = 1 := by
    have htr := congrArg torus2Trace h1
    rw [htau_lin.2, htau_lin.2, htau_one, Int.mul_one, Int.mul_one] at htr
    exact htr.symm
  subst hc
  -- Evaluate at `u = torus2Mono 1 0 1` and `v = torus2Mono (-1) 0 1`: `u * v = 1`, `tau(u) = tau(v) = 0`.
  let u : torus2Poisson.carrier := torus2Mono 1 0 1
  let v : torus2Poisson.carrier := torus2Mono (-1) 0 1
  have huv : torus2Poisson.mul u v = torus2Poisson.one := Quot.sound fun i j => by
    simp only [torus2MulList, torus2Eval_append, torus2Eval_mulTerm, torus2Eval,
      Int.one_mul, Int.add_zero]
    have hiff : (-1 = i - 1 ∧ 0 = j - 0) ↔ (0 = i ∧ 0 = j) := by omega
    cases (inferInstance : Decidable (0 = i ∧ 0 = j)) with
    | isTrue h => rw [if_pos (hiff.mpr h), if_pos h]
    | isFalse h => rw [if_neg (fun hm => h (hiff.mp hm)), if_neg h]
  have htu : torus2Trace u = 0 := by simp [u, torus2Mono, torus2Trace, torus2Eval]
  have htv : torus2Trace v = 0 := by simp [v, torus2Mono, torus2Trace, torus2Eval]
  have hXu : X u = torus2Poisson.neg u := by
    have hu := congrFun heq u
    rw [htu, torus2Poisson.zero_smul, torus2Poisson.one_smul] at hu
    exact (alg_neg_eq torus2Poisson (by rw [torus2Poisson.add_comm]; exact hu.symm))
  have hXv : X v = torus2Poisson.neg v := by
    have hv := congrFun heq v
    rw [htv, torus2Poisson.zero_smul, torus2Poisson.one_smul] at hv
    exact (alg_neg_eq torus2Poisson (by rw [torus2Poisson.add_comm]; exact hv.symm))
  have hX1 : X (torus2Poisson.mul u v) = torus2Poisson.zero := by
    rw [huv]; exact assocDer_one torus2Poisson hX
  rw [hX.2 u v, hXu, hXv, alg_neg_mul torus2Poisson, alg_mul_neg torus2Poisson, huv] at hX1
  have htr := congrArg torus2Trace hX1
  have htr_neg : torus2Trace (torus2Poisson.neg torus2Poisson.one) = -1 := by
    show torus2Eval (torus2NegList [(0, 0, 1)]) 0 0 = -1
    rw [torus2Eval_neg]; simp [torus2Eval]
  have htr0 : torus2Trace torus2Poisson.zero = 0 := rfl
  rw [htau_lin.1, htr_neg, htr0] at htr
  omega

end OMA_Proof_mo_408992

theorem OMA.solution : type_of% @OMA.S_mo_408992.main :=
  ⟨OMA_Proof_mo_408992.part1,
   OMA_Proof_mo_408992.part2,
   OMA_Proof_mo_408992.part3,
   OMA_Proof_mo_408992.part4⟩
