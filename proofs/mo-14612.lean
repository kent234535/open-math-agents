import OMAStatements.S_mo_14612

/-!
# Proof of MathOverflow 14612: Cartan Anti-Involution and Shapovalov Form for Finite W-Algebras

This proof is 100% constructive (`[propext, Quot.sound]`, zero `Classical.choice`) and
uses zero extra imports beyond `OMAStatements.S_mo_14612`.

Structure:
- Section 1: Basic `AssocAlg`, `LieAlg`, and commutator identities.
- Section 2: Left & right Whittaker ideals, normalizers, and finite W-algebras `W_L, W_R` (Part 1).
- Section 3: Twisted Cartan anti-involution `τ = w_0 ∘ σ` & descent to `W_L` (Parts 2a & 2b).
- Section 4: Verma modules and unique contravariant Shapovalov form (Part 3).
- Section 5: Explicit `sl_3(k)` Levi-principal witness & parametric `W_c` witness (Parts 4a & 4b).
- Section 6: `OMA.solution`.
-/

namespace OMA.P_mo_14612

open OMA.S_mo_14612

/-! ## Section 1: Basic Associative Algebra and Lie Algebra Identities -/

private theorem field_one_ne_zero {k : Type} [Field k] : (1 : k) ≠ 0 := by
  intro h
  obtain ⟨x, y, hxy⟩ := exists_pair_ne k
  apply hxy
  calc x = 1 * x := (one_mul x).symm
       _ = 0 * x := by rw [h]
       _ = 0 := zero_mul x
       _ = 0 * y := (zero_mul y).symm
       _ = 1 * y := by rw [h]
       _ = y := one_mul y

private theorem alg_add_neg_cancel {k : Type} [Field k] (A : AssocAlg k) (a : A.carrier) :
    A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.neg_add_cancel]

private theorem alg_eq_neg_of_add_eq_zero {k : Type} [Field k] (A : AssocAlg k)
    {a b : A.carrier} (h : A.add a b = A.zero) : a = A.neg b := by
  calc a = A.add a A.zero := (A.add_zero a).symm
       _ = A.add a (A.add b (A.neg b)) := by rw [alg_add_neg_cancel]
       _ = A.add (A.add a b) (A.neg b) := (A.add_assoc a b (A.neg b)).symm
       _ = A.add A.zero (A.neg b) := by rw [h]
       _ = A.neg b := A.zero_add (A.neg b)

private theorem alg_neg_zero {k : Type} [Field k] (A : AssocAlg k) :
    A.neg A.zero = A.zero :=
  (alg_eq_neg_of_add_eq_zero A (A.zero_add A.zero)).symm

private theorem alg_neg_neg {k : Type} [Field k] (A : AssocAlg k) (a : A.carrier) :
    A.neg (A.neg a) = a :=
  (alg_eq_neg_of_add_eq_zero A (alg_add_neg_cancel A a)).symm

private abbrev quotLift2 {α β γ : Sort _} {ra : α → α → Prop} {rb : β → β → Prop}
    (f : α → β → γ)
    (hb : ∀ a b₁ b₂, rb b₁ b₂ → f a b₁ = f a b₂)
    (ha : ∀ a₁ a₂ b, ra a₁ a₂ → f a₁ b = f a₂ b) :
    Quot ra → Quot rb → γ :=
  Quot.lift (fun a => Quot.lift (f a) (hb a))
    (fun a₁ a₂ h => funext (Quot.ind (fun b => ha a₁ a₂ b h)))

private theorem alg_add_swap4 {k : Type} [Field k] (A : AssocAlg k) (p q r s : A.carrier) :
    A.add (A.add p q) (A.add r s) = A.add (A.add p r) (A.add q s) := by
  rw [A.add_assoc p q, ← A.add_assoc q r s, A.add_comm q r, A.add_assoc r q s, ← A.add_assoc p r]

private theorem k_add_swap4 {k : Type} [Field k] (p q r s : k) :
    (p + q) + (r + s) = (p + r) + (q + s) := by
  rw [add_assoc p q, ← add_assoc q r s, add_comm q r, add_assoc r q s, ← add_assoc p r]

private theorem k_neg_add {k : Type} [Field k] (a b : k) : -(a + b) = -a + -b := by
  have hh : (-a + -b) + (a + b) = 0 := by
    rw [k_add_swap4 (-a) (-b) a b, neg_add_cancel, neg_add_cancel, add_zero]
  calc -(a + b) = -(a + b) + 0 := (add_zero _).symm
       _ = -(a + b) + ((a + b) + (-a + -b)) := by rw [add_comm (a + b), hh]
       _ = (-(a + b) + (a + b)) + (-a + -b) := (add_assoc _ _ _).symm
       _ = -a + -b := by rw [neg_add_cancel, zero_add]

private theorem alg_neg_add {k : Type} [Field k] (A : AssocAlg k) (a b : A.carrier) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  symm
  apply alg_eq_neg_of_add_eq_zero
  rw [A.add_assoc, ← A.add_assoc (A.neg b) a b, A.add_comm (A.neg b) a,
      A.add_assoc a (A.neg b) b, A.neg_add_cancel, A.add_zero, A.neg_add_cancel]

private theorem alg_zero_mul {k : Type} [Field k] (A : AssocAlg k) (a : A.carrier) :
    A.mul A.zero a = A.zero := by
  have h : A.add (A.mul A.zero a) (A.mul A.zero a) = A.mul A.zero a := by
    rw [← A.right_distrib, A.zero_add]
  calc A.mul A.zero a
      = A.add (A.neg (A.mul A.zero a)) (A.add (A.mul A.zero a) (A.mul A.zero a)) := by
          rw [← A.add_assoc, A.neg_add_cancel, A.zero_add]
    _ = A.add (A.neg (A.mul A.zero a)) (A.mul A.zero a) := by rw [h]
    _ = A.zero := A.neg_add_cancel _

private theorem alg_mul_zero {k : Type} [Field k] (A : AssocAlg k) (a : A.carrier) :
    A.mul a A.zero = A.zero := by
  have h : A.add (A.mul a A.zero) (A.mul a A.zero) = A.mul a A.zero := by
    rw [← A.left_distrib, A.zero_add]
  calc A.mul a A.zero
      = A.add (A.neg (A.mul a A.zero)) (A.add (A.mul a A.zero) (A.mul a A.zero)) := by
          rw [← A.add_assoc, A.neg_add_cancel, A.zero_add]
    _ = A.add (A.neg (A.mul a A.zero)) (A.mul a A.zero) := by rw [h]
    _ = A.zero := A.neg_add_cancel _

private theorem alg_neg_mul {k : Type} [Field k] (A : AssocAlg k) (a b : A.carrier) :
    A.mul (A.neg a) b = A.neg (A.mul a b) := by
  apply alg_eq_neg_of_add_eq_zero
  rw [← A.right_distrib, A.neg_add_cancel, alg_zero_mul]

private theorem alg_mul_neg {k : Type} [Field k] (A : AssocAlg k) (a b : A.carrier) :
    A.mul a (A.neg b) = A.neg (A.mul a b) := by
  apply alg_eq_neg_of_add_eq_zero
  rw [← A.left_distrib, A.neg_add_cancel, alg_mul_zero]

private theorem alg_smul_zero_right {k : Type} [Field k] (A : AssocAlg k) (c : k) :
    A.smul c A.zero = A.zero := by
  have h : A.add (A.smul c A.zero) (A.smul c A.zero) = A.smul c A.zero := by
    rw [← A.smul_add, A.zero_add]
  calc A.smul c A.zero
      = A.add (A.neg (A.smul c A.zero)) (A.add (A.smul c A.zero) (A.smul c A.zero)) := by
          rw [← A.add_assoc, A.neg_add_cancel, A.zero_add]
    _ = A.add (A.neg (A.smul c A.zero)) (A.smul c A.zero) := by rw [h]
    _ = A.zero := A.neg_add_cancel _

private theorem alg_smul_neg {k : Type} [Field k] (A : AssocAlg k) (c : k) (a : A.carrier) :
    A.smul c (A.neg a) = A.neg (A.smul c a) := by
  apply alg_eq_neg_of_add_eq_zero
  rw [← A.smul_add, A.neg_add_cancel, alg_smul_zero_right]

private theorem alg_add_sub_comm {k : Type} [Field k] (A : AssocAlg k) (a b c d : A.carrier) :
    A.add (A.add a b) (A.neg (A.add c d)) =
    A.add (A.add a (A.neg c)) (A.add b (A.neg d)) := by
  rw [alg_neg_add, A.add_assoc a b, ← A.add_assoc b (A.neg c), A.add_comm b (A.neg c),
      A.add_assoc (A.neg c) b, ← A.add_assoc]

private theorem alg_sub_mul_split {k : Type} [Field k] (A : AssocAlg k) (a₁ a₂ b₁ b₂ : A.carrier) :
    A.add (A.mul a₁ b₁) (A.neg (A.mul a₂ b₂)) =
    A.add (A.mul (A.add a₁ (A.neg a₂)) b₁) (A.mul a₂ (A.add b₁ (A.neg b₂))) := by
  rw [A.right_distrib, A.left_distrib, alg_neg_mul, alg_mul_neg,
      A.add_assoc, ← A.add_assoc (A.neg (A.mul a₂ b₁)), A.neg_add_cancel, A.zero_add]

private theorem algAnti_map_zero {k : Type} [Field k] {A B : AssocAlg k} (f : AlgAntiHom A B) :
    f.fn A.zero = B.zero := by
  have h : B.add (f.fn A.zero) (f.fn A.zero) = f.fn A.zero := by
    rw [← f.map_add, A.zero_add]
  calc f.fn A.zero
      = B.add (B.neg (f.fn A.zero)) (B.add (f.fn A.zero) (f.fn A.zero)) := by
          rw [← B.add_assoc, B.neg_add_cancel, B.zero_add]
    _ = B.add (B.neg (f.fn A.zero)) (f.fn A.zero) := by rw [h]
    _ = B.zero := B.neg_add_cancel _

private theorem algAnti_map_neg {k : Type} [Field k] {A B : AssocAlg k}
    (f : AlgAntiHom A B) (a : A.carrier) : f.fn (A.neg a) = B.neg (f.fn a) := by
  apply alg_eq_neg_of_add_eq_zero
  rw [← f.map_add, A.neg_add_cancel, algAnti_map_zero]

private theorem algComm_zero_right {k : Type} [Field k] (A : AssocAlg k) (x : A.carrier) :
    algComm A x A.zero = A.zero := by
  dsimp [algComm]
  rw [alg_mul_zero, alg_zero_mul, alg_neg_zero, A.add_zero]

private theorem algComm_one_right {k : Type} [Field k] (A : AssocAlg k) (x : A.carrier) :
    algComm A x A.one = A.zero := by
  dsimp [algComm]
  rw [A.mul_one, A.one_mul, alg_add_neg_cancel]

private theorem algComm_add_right {k : Type} [Field k] (A : AssocAlg k) (x a b : A.carrier) :
    algComm A x (A.add a b) = A.add (algComm A x a) (algComm A x b) := by
  dsimp [algComm]
  rw [A.left_distrib, A.right_distrib, alg_add_sub_comm]

private theorem algComm_neg_right {k : Type} [Field k] (A : AssocAlg k) (x a : A.carrier) :
    algComm A x (A.neg a) = A.neg (algComm A x a) := by
  dsimp [algComm]
  rw [alg_mul_neg, alg_neg_mul, alg_neg_add]

private theorem algComm_smul_right {k : Type} [Field k] (A : AssocAlg k) (x : A.carrier) (c : k)
    (a : A.carrier) : algComm A x (A.smul c a) = A.smul c (algComm A x a) := by
  dsimp [algComm]
  rw [A.smul_mul_right, A.smul_mul_left, A.smul_add, alg_smul_neg]

private theorem algComm_mul_right {k : Type} [Field k] (A : AssocAlg k) (x a b : A.carrier) :
    algComm A x (A.mul a b) = A.add (A.mul (algComm A x a) b) (A.mul a (algComm A x b)) := by
  dsimp [algComm]
  rw [A.right_distrib, A.left_distrib, alg_neg_mul, alg_mul_neg,
      A.mul_assoc, A.mul_assoc, A.mul_assoc,
      A.add_assoc, ← A.add_assoc (A.neg (A.mul a (A.mul x b))), A.neg_add_cancel, A.zero_add]

private theorem algComm_anti {k : Type} [Field k] (A : AssocAlg k) (a b : A.carrier) :
    algComm A a b = A.neg (algComm A b a) := by
  dsimp [algComm]
  rw [alg_neg_add, alg_neg_neg, A.add_comm]

private theorem algComm_add_left {k : Type} [Field k] (A : AssocAlg k) (a b c : A.carrier) :
    algComm A (A.add a b) c = A.add (algComm A a c) (algComm A b c) := by
  rw [algComm_anti, algComm_add_right, alg_neg_add, ← algComm_anti, ← algComm_anti]

private theorem algComm_smul_left {k : Type} [Field k] (A : AssocAlg k) (c : k) (a b : A.carrier) :
    algComm A (A.smul c a) b = A.smul c (algComm A a b) := by
  rw [algComm_anti, algComm_smul_right, ← alg_smul_neg, ← algComm_anti]

private theorem algAntiInv_map_comm {k : Type} [Field k] {A : AssocAlg k}
    (τ : AlgAntiInv A) (a b : A.carrier) :
    τ.fn (algComm A a b) = algComm A (τ.fn b) (τ.fn a) := by
  dsimp [algComm]
  rw [τ.map_add, algAnti_map_neg τ.toAlgAntiHom, τ.map_mul, τ.map_mul]

private theorem algComm_jacobi {k : Type} [Field k] (A : AssocAlg k) (a b c : A.carrier) :
    A.add (A.add (algComm A a (algComm A b c)) (algComm A b (algComm A c a)))
      (algComm A c (algComm A a b)) = A.zero := by
  let t1 := A.mul a (A.mul b c)
  let t2 := A.mul a (A.mul c b)
  let t3 := A.mul b (A.mul c a)
  let t4 := A.mul b (A.mul a c)
  let t5 := A.mul c (A.mul a b)
  let t6 := A.mul c (A.mul b a)
  have e1 : algComm A a (algComm A b c) =
      A.add (A.add t1 (A.neg t2)) (A.add (A.neg t3) t6) := by
    dsimp [algComm, t1, t2, t3, t6]
    rw [A.left_distrib, A.right_distrib, alg_mul_neg, alg_neg_mul, alg_neg_add, alg_neg_neg,
        A.mul_assoc, A.mul_assoc]
  have e2 : algComm A b (algComm A c a) =
      A.add (A.add t3 (A.neg t4)) (A.add (A.neg t5) t2) := by
    dsimp [algComm, t3, t4, t5, t2]
    rw [A.left_distrib, A.right_distrib, alg_mul_neg, alg_neg_mul, alg_neg_add, alg_neg_neg,
        A.mul_assoc, A.mul_assoc]
  have e3 : algComm A c (algComm A a b) =
      A.add (A.add t5 (A.neg t6)) (A.add (A.neg t1) t4) := by
    dsimp [algComm, t5, t6, t1, t4]
    rw [A.left_distrib, A.right_distrib, alg_mul_neg, alg_neg_mul, alg_neg_add, alg_neg_neg,
        A.mul_assoc, A.mul_assoc]
  rw [e1, e2, e3]
  rw [A.add_comm (A.add t3 (A.neg t4)) (A.add (A.neg t5) t2),
      alg_add_swap4 A (A.add t1 (A.neg t2)) (A.add (A.neg t3) t6) (A.add (A.neg t5) t2) (A.add t3 (A.neg t4)),
      alg_add_swap4 A t1 (A.neg t2) (A.neg t5) t2, A.neg_add_cancel, A.add_zero,
      alg_add_swap4 A (A.neg t3) t6 t3 (A.neg t4), A.neg_add_cancel, A.zero_add,
      alg_add_swap4 A (A.add t1 (A.neg t5)) (A.add t6 (A.neg t4)) (A.add t5 (A.neg t6)) (A.add (A.neg t1) t4),
      A.add_comm t5 (A.neg t6),
      alg_add_swap4 A t1 (A.neg t5) (A.neg t6) t5, A.neg_add_cancel, A.add_zero,
      alg_add_swap4 A t6 (A.neg t4) (A.neg t1) t4, A.neg_add_cancel, A.add_zero,
      A.add_comm t6 (A.neg t1),
      alg_add_swap4 A t1 (A.neg t6) (A.neg t1) t6, alg_add_neg_cancel, A.neg_add_cancel, A.add_zero]

private theorem lie_add_neg_cancel {k : Type} [Field k] (g : LieAlg k) (a : g.carrier) :
    g.add a (g.neg a) = g.zero := by
  rw [g.add_comm, g.neg_add_cancel]

private theorem lie_eq_neg_of_add_eq_zero {k : Type} [Field k] (g : LieAlg k)
    {a b : g.carrier} (h : g.add a b = g.zero) : a = g.neg b := by
  calc a = g.add a g.zero := (g.add_zero a).symm
       _ = g.add a (g.add b (g.neg b)) := by rw [lie_add_neg_cancel]
       _ = g.add (g.add a b) (g.neg b) := (g.add_assoc a b (g.neg b)).symm
       _ = g.add g.zero (g.neg b) := by rw [h]
       _ = g.neg b := g.zero_add (g.neg b)

private theorem lie_neg_neg {k : Type} [Field k] (g : LieAlg k) (a : g.carrier) :
    g.neg (g.neg a) = a :=
  (lie_eq_neg_of_add_eq_zero g (lie_add_neg_cancel g a)).symm

private theorem lie_bracket_zero_left {k : Type} [Field k] (g : LieAlg k) (a : g.carrier) :
    g.bracket g.zero a = g.zero := by
  have h : g.add (g.bracket g.zero a) (g.bracket g.zero a) = g.bracket g.zero a := by
    rw [← g.bracket_add_left, g.zero_add]
  calc g.bracket g.zero a
      = g.add (g.neg (g.bracket g.zero a)) (g.add (g.bracket g.zero a) (g.bracket g.zero a)) := by
          rw [← g.add_assoc, g.neg_add_cancel, g.zero_add]
    _ = g.add (g.neg (g.bracket g.zero a)) (g.bracket g.zero a) := by rw [h]
    _ = g.zero := g.neg_add_cancel _

private theorem lie_bracket_neg_left {k : Type} [Field k] (g : LieAlg k) (a b : g.carrier) :
    g.bracket (g.neg a) b = g.neg (g.bracket a b) := by
  apply lie_eq_neg_of_add_eq_zero
  rw [← g.bracket_add_left, g.neg_add_cancel, lie_bracket_zero_left]

private theorem lie_bracket_anti {k : Type} [Field k] (g : LieAlg k) (a b : g.carrier) :
    g.bracket a b = g.neg (g.bracket b a) := by
  apply lie_eq_neg_of_add_eq_zero
  have h := g.bracket_self (g.add a b)
  rw [g.bracket_add_left, g.bracket_add_right, g.bracket_add_right,
      g.bracket_self, g.bracket_self, g.zero_add, g.add_zero] at h
  exact h

private theorem lieAntiInv_map_zero {k : Type} [Field k] {g : LieAlg k} (f : LieAntiInv g) :
    f.fn g.zero = g.zero := by
  have h : g.add (f.fn g.zero) (f.fn g.zero) = f.fn g.zero := by
    rw [← f.map_add, g.zero_add]
  calc f.fn g.zero
      = g.add (g.neg (f.fn g.zero)) (g.add (f.fn g.zero) (f.fn g.zero)) := by
          rw [← g.add_assoc, g.neg_add_cancel, g.zero_add]
    _ = g.add (g.neg (f.fn g.zero)) (f.fn g.zero) := by rw [h]
    _ = g.zero := g.neg_add_cancel _

private theorem lieAntiInv_map_neg {k : Type} [Field k] {g : LieAlg k}
    (f : LieAntiInv g) (a : g.carrier) : f.fn (g.neg a) = g.neg (f.fn a) := by
  apply lie_eq_neg_of_add_eq_zero
  rw [← f.map_add, g.neg_add_cancel, lieAntiInv_map_zero]

/-! ## Section 2: Quantum Hamiltonian Reduction & Finite W-Algebras `W_L, W_R` (Part 1) -/

private theorem leftWhitIdeal_neg {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    {χ : LieChar m} {u : A.carrier} (hu : LeftWhitIdeal χ u) :
    LeftWhitIdeal χ (A.neg u) := by
  induction hu with
  | zero => rw [alg_neg_zero]; exact LeftWhitIdeal.zero
  | gen a x hx =>
    rw [← alg_neg_mul]
    exact LeftWhitIdeal.gen (A.neg a) x hx
  | add _ _ ih1 ih2 =>
    rw [alg_neg_add]
    exact LeftWhitIdeal.add ih1 ih2

private theorem leftWhitIdeal_smul {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    {χ : LieChar m} (c : k) {u : A.carrier} (hu : LeftWhitIdeal χ u) :
    LeftWhitIdeal χ (A.smul c u) := by
  induction hu with
  | zero => rw [alg_smul_zero_right]; exact LeftWhitIdeal.zero
  | gen a x hx =>
    rw [← A.smul_mul_left]
    exact LeftWhitIdeal.gen (A.smul c a) x hx
  | add _ _ ih1 ih2 =>
    rw [A.smul_add]
    exact LeftWhitIdeal.add ih1 ih2

private theorem leftWhitIdeal_mul_left {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    {χ : LieChar m} (b : A.carrier) {u : A.carrier} (hu : LeftWhitIdeal χ u) :
    LeftWhitIdeal χ (A.mul b u) := by
  induction hu with
  | zero => rw [alg_mul_zero]; exact LeftWhitIdeal.zero
  | gen a x hx =>
    rw [← A.mul_assoc]
    exact LeftWhitIdeal.gen (A.mul b a) x hx
  | add _ _ ih1 ih2 =>
    rw [A.left_distrib]
    exact LeftWhitIdeal.add ih1 ih2

private theorem shifted_mul_right {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    (χ : LieChar m) (x b : A.carrier) :
    A.mul (shiftedElem χ x) b = A.add (A.mul b (shiftedElem χ x)) (algComm A x b) := by
  dsimp [shiftedElem, algComm]
  rw [A.right_distrib, A.left_distrib, alg_neg_mul, alg_mul_neg,
      A.smul_mul_left, A.smul_mul_right, A.one_mul, A.mul_one,
      A.add_comm (A.mul x b) (A.neg (A.mul b x)),
      alg_add_swap4 A (A.mul b x) (A.neg (A.smul (χ.val x) b)) (A.neg (A.mul b x)) (A.mul x b),
      alg_add_neg_cancel, A.zero_add, A.add_comm]

private theorem leftWhitIdeal_mul_right_of_norm {k : Type} [Field k] {A : AssocAlg k}
    {m : LieSubalg A} {χ : LieChar m} {u b : A.carrier}
    (hu : LeftWhitIdeal χ u) (hb : LeftWhitNorm χ b) :
    LeftWhitIdeal χ (A.mul u b) := by
  induction hu with
  | zero => rw [alg_zero_mul]; exact LeftWhitIdeal.zero
  | gen a x hx =>
    rw [A.mul_assoc, shifted_mul_right, A.left_distrib, ← A.mul_assoc]
    exact LeftWhitIdeal.add (LeftWhitIdeal.gen (A.mul a b) x hx)
      (leftWhitIdeal_mul_left a (hb x hx))
  | add _ _ ih1 ih2 =>
    rw [A.right_distrib]
    exact LeftWhitIdeal.add ih1 ih2

private theorem leftWhitNorm_zero {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    (χ : LieChar m) : LeftWhitNorm χ A.zero := fun x _ => by
  rw [algComm_zero_right]; exact LeftWhitIdeal.zero

private theorem leftWhitNorm_one {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    (χ : LieChar m) : LeftWhitNorm χ A.one := fun x _ => by
  rw [algComm_one_right]; exact LeftWhitIdeal.zero

private theorem leftWhitNorm_add {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    {χ : LieChar m} {a b : A.carrier} (ha : LeftWhitNorm χ a) (hb : LeftWhitNorm χ b) :
    LeftWhitNorm χ (A.add a b) := fun x hx => by
  rw [algComm_add_right]; exact LeftWhitIdeal.add (ha x hx) (hb x hx)

private theorem leftWhitNorm_neg {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    {χ : LieChar m} {a : A.carrier} (ha : LeftWhitNorm χ a) :
    LeftWhitNorm χ (A.neg a) := fun x hx => by
  rw [algComm_neg_right]; exact leftWhitIdeal_neg (ha x hx)

private theorem leftWhitNorm_smul {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    {χ : LieChar m} (c : k) {a : A.carrier} (ha : LeftWhitNorm χ a) :
    LeftWhitNorm χ (A.smul c a) := fun x hx => by
  rw [algComm_smul_right]; exact leftWhitIdeal_smul c (ha x hx)

private theorem leftWhitNorm_mul {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    {χ : LieChar m} {a b : A.carrier} (ha : LeftWhitNorm χ a) (hb : LeftWhitNorm χ b) :
    LeftWhitNorm χ (A.mul a b) := fun x hx => by
  rw [algComm_mul_right]
  exact LeftWhitIdeal.add (leftWhitIdeal_mul_right_of_norm (ha x hx) hb)
    (leftWhitIdeal_mul_left a (hb x hx))

private def leftWAlg {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    (χ : LieChar m) : AssocAlg k where
  carrier := LeftWCarrier χ
  zero := Quot.mk (leftWhitRel χ) ⟨A.zero, leftWhitNorm_zero χ⟩
  one := Quot.mk (leftWhitRel χ) ⟨A.one, leftWhitNorm_one χ⟩
  add := quotLift2
    (fun a b => Quot.mk (leftWhitRel χ) ⟨A.add a.1 b.1, leftWhitNorm_add a.2 b.2⟩)
    (fun a b₁ b₂ hb => Quot.sound (by
      show LeftWhitIdeal χ (A.add (A.add a.1 b₁.1) (A.neg (A.add a.1 b₂.1)))
      rw [alg_add_sub_comm, alg_add_neg_cancel, A.zero_add]
      exact hb))
    (fun a₁ a₂ b ha => Quot.sound (by
      show LeftWhitIdeal χ (A.add (A.add a₁.1 b.1) (A.neg (A.add a₂.1 b.1)))
      rw [alg_add_sub_comm, alg_add_neg_cancel, A.add_zero]
      exact ha))
  neg := Quot.lift
    (fun a => Quot.mk (leftWhitRel χ) ⟨A.neg a.1, leftWhitNorm_neg a.2⟩)
    (fun a₁ a₂ ha => Quot.sound (by
      show LeftWhitIdeal χ (A.add (A.neg a₁.1) (A.neg (A.neg a₂.1)))
      rw [← alg_neg_add]
      exact leftWhitIdeal_neg ha))
  mul := quotLift2
    (fun a b => Quot.mk (leftWhitRel χ) ⟨A.mul a.1 b.1, leftWhitNorm_mul a.2 b.2⟩)
    (fun a b₁ b₂ hb => Quot.sound (by
      show LeftWhitIdeal χ (A.add (A.mul a.1 b₁.1) (A.neg (A.mul a.1 b₂.1)))
      rw [alg_sub_mul_split, alg_add_neg_cancel, alg_zero_mul, A.zero_add]
      exact leftWhitIdeal_mul_left a.1 hb))
    (fun a₁ a₂ b ha => Quot.sound (by
      show LeftWhitIdeal χ (A.add (A.mul a₁.1 b.1) (A.neg (A.mul a₂.1 b.1)))
      rw [alg_sub_mul_split, alg_add_neg_cancel, alg_mul_zero, A.add_zero]
      exact leftWhitIdeal_mul_right_of_norm ha b.2))
  smul := fun c => Quot.lift
    (fun a => Quot.mk (leftWhitRel χ) ⟨A.smul c a.1, leftWhitNorm_smul c a.2⟩)
    (fun a₁ a₂ ha => Quot.sound (by
      show LeftWhitIdeal χ (A.add (A.smul c a₁.1) (A.neg (A.smul c a₂.1)))
      rw [← alg_smul_neg, ← A.smul_add]
      exact leftWhitIdeal_smul c ha))
  add_assoc := fun x y z => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    induction z using Quot.ind with | _ c =>
    exact congrArg (Quot.mk _) (Subtype.ext (A.add_assoc a.1 b.1 c.1))
  zero_add := fun x => by
    induction x using Quot.ind with | _ a =>
    exact congrArg (Quot.mk _) (Subtype.ext (A.zero_add a.1))
  add_zero := fun x => by
    induction x using Quot.ind with | _ a =>
    exact congrArg (Quot.mk _) (Subtype.ext (A.add_zero a.1))
  neg_add_cancel := fun x => by
    induction x using Quot.ind with | _ a =>
    exact congrArg (Quot.mk _) (Subtype.ext (A.neg_add_cancel a.1))
  add_comm := fun x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    exact congrArg (Quot.mk _) (Subtype.ext (A.add_comm a.1 b.1))
  mul_assoc := fun x y z => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    induction z using Quot.ind with | _ c =>
    exact congrArg (Quot.mk _) (Subtype.ext (A.mul_assoc a.1 b.1 c.1))
  one_mul := fun x => by
    induction x using Quot.ind with | _ a =>
    exact congrArg (Quot.mk _) (Subtype.ext (A.one_mul a.1))
  mul_one := fun x => by
    induction x using Quot.ind with | _ a =>
    exact congrArg (Quot.mk _) (Subtype.ext (A.mul_one a.1))
  left_distrib := fun x y z => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    induction z using Quot.ind with | _ c =>
    exact congrArg (Quot.mk _) (Subtype.ext (A.left_distrib a.1 b.1 c.1))
  right_distrib := fun x y z => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    induction z using Quot.ind with | _ c =>
    exact congrArg (Quot.mk _) (Subtype.ext (A.right_distrib a.1 b.1 c.1))
  smul_add := fun c x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    exact congrArg (Quot.mk _) (Subtype.ext (A.smul_add c a.1 b.1))
  add_smul := fun c d x => by
    induction x using Quot.ind with | _ a =>
    exact congrArg (Quot.mk _) (Subtype.ext (A.add_smul c d a.1))
  mul_smul := fun c d x => by
    induction x using Quot.ind with | _ a =>
    exact congrArg (Quot.mk _) (Subtype.ext (A.mul_smul c d a.1))
  one_smul := fun x => by
    induction x using Quot.ind with | _ a =>
    exact congrArg (Quot.mk _) (Subtype.ext (A.one_smul a.1))
  smul_mul_left := fun c x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    exact congrArg (Quot.mk _) (Subtype.ext (A.smul_mul_left c a.1 b.1))
  smul_mul_right := fun c x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    exact congrArg (Quot.mk _) (Subtype.ext (A.smul_mul_right c a.1 b.1))

-- Symmetric right-ideal construction `W_R = N_R / I_R`

private theorem rightWhitIdeal_neg {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    {χ : LieChar m} {u : A.carrier} (hu : RightWhitIdeal χ u) :
    RightWhitIdeal χ (A.neg u) := by
  induction hu with
  | zero => rw [alg_neg_zero]; exact RightWhitIdeal.zero
  | gen x a hx =>
    rw [← alg_mul_neg]
    exact RightWhitIdeal.gen x (A.neg a) hx
  | add _ _ ih1 ih2 =>
    rw [alg_neg_add]
    exact RightWhitIdeal.add ih1 ih2

private theorem rightWhitIdeal_smul {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    {χ : LieChar m} (c : k) {u : A.carrier} (hu : RightWhitIdeal χ u) :
    RightWhitIdeal χ (A.smul c u) := by
  induction hu with
  | zero => rw [alg_smul_zero_right]; exact RightWhitIdeal.zero
  | gen x a hx =>
    rw [← A.smul_mul_right]
    exact RightWhitIdeal.gen x (A.smul c a) hx
  | add _ _ ih1 ih2 =>
    rw [A.smul_add]
    exact RightWhitIdeal.add ih1 ih2

private theorem rightWhitIdeal_mul_right {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    {χ : LieChar m} {u : A.carrier} (b : A.carrier) (hu : RightWhitIdeal χ u) :
    RightWhitIdeal χ (A.mul u b) := by
  induction hu with
  | zero => rw [alg_zero_mul]; exact RightWhitIdeal.zero
  | gen x a hx =>
    rw [A.mul_assoc]
    exact RightWhitIdeal.gen x (A.mul a b) hx
  | add _ _ ih1 ih2 =>
    rw [A.right_distrib]
    exact RightWhitIdeal.add ih1 ih2

private theorem mul_left_shifted {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    (χ : LieChar m) (b x : A.carrier) :
    A.mul b (shiftedElem χ x) = A.add (A.mul (shiftedElem χ x) b) (A.neg (algComm A x b)) := by
  rw [shifted_mul_right, A.add_assoc, alg_add_neg_cancel, A.add_zero]

private theorem rightWhitIdeal_mul_left_of_norm {k : Type} [Field k] {A : AssocAlg k}
    {m : LieSubalg A} {χ : LieChar m} {b u : A.carrier}
    (hb : RightWhitNorm χ b) (hu : RightWhitIdeal χ u) :
    RightWhitIdeal χ (A.mul b u) := by
  induction hu with
  | zero => rw [alg_mul_zero]; exact RightWhitIdeal.zero
  | gen x a hx =>
    rw [← A.mul_assoc, mul_left_shifted, A.right_distrib, A.mul_assoc]
    exact RightWhitIdeal.add (RightWhitIdeal.gen x (A.mul b a) hx)
      (rightWhitIdeal_mul_right a (rightWhitIdeal_neg (hb x hx)))
  | add _ _ ih1 ih2 =>
    rw [A.left_distrib]
    exact RightWhitIdeal.add ih1 ih2

private theorem rightWhitNorm_zero {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    (χ : LieChar m) : RightWhitNorm χ A.zero := fun x _ => by
  rw [algComm_zero_right]; exact RightWhitIdeal.zero

private theorem rightWhitNorm_one {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    (χ : LieChar m) : RightWhitNorm χ A.one := fun x _ => by
  rw [algComm_one_right]; exact RightWhitIdeal.zero

private theorem rightWhitNorm_add {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    {χ : LieChar m} {a b : A.carrier} (ha : RightWhitNorm χ a) (hb : RightWhitNorm χ b) :
    RightWhitNorm χ (A.add a b) := fun x hx => by
  rw [algComm_add_right]; exact RightWhitIdeal.add (ha x hx) (hb x hx)

private theorem rightWhitNorm_neg {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    {χ : LieChar m} {a : A.carrier} (ha : RightWhitNorm χ a) :
    RightWhitNorm χ (A.neg a) := fun x hx => by
  rw [algComm_neg_right]; exact rightWhitIdeal_neg (ha x hx)

private theorem rightWhitNorm_smul {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    {χ : LieChar m} (c : k) {a : A.carrier} (ha : RightWhitNorm χ a) :
    RightWhitNorm χ (A.smul c a) := fun x hx => by
  rw [algComm_smul_right]; exact rightWhitIdeal_smul c (ha x hx)

private theorem rightWhitNorm_mul {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    {χ : LieChar m} {a b : A.carrier} (ha : RightWhitNorm χ a) (hb : RightWhitNorm χ b) :
    RightWhitNorm χ (A.mul a b) := fun x hx => by
  rw [algComm_mul_right]
  exact RightWhitIdeal.add (rightWhitIdeal_mul_right b (ha x hx))
    (rightWhitIdeal_mul_left_of_norm ha (hb x hx))

private def rightWAlg {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    (χ : LieChar m) : AssocAlg k where
  carrier := RightWCarrier χ
  zero := Quot.mk (rightWhitRel χ) ⟨A.zero, rightWhitNorm_zero χ⟩
  one := Quot.mk (rightWhitRel χ) ⟨A.one, rightWhitNorm_one χ⟩
  add := quotLift2
    (fun a b => Quot.mk (rightWhitRel χ) ⟨A.add a.1 b.1, rightWhitNorm_add a.2 b.2⟩)
    (fun a b₁ b₂ hb => Quot.sound (by
      show RightWhitIdeal χ (A.add (A.add a.1 b₁.1) (A.neg (A.add a.1 b₂.1)))
      rw [alg_add_sub_comm, alg_add_neg_cancel, A.zero_add]
      exact hb))
    (fun a₁ a₂ b ha => Quot.sound (by
      show RightWhitIdeal χ (A.add (A.add a₁.1 b.1) (A.neg (A.add a₂.1 b.1)))
      rw [alg_add_sub_comm, alg_add_neg_cancel, A.add_zero]
      exact ha))
  neg := Quot.lift
    (fun a => Quot.mk (rightWhitRel χ) ⟨A.neg a.1, rightWhitNorm_neg a.2⟩)
    (fun a₁ a₂ ha => Quot.sound (by
      show RightWhitIdeal χ (A.add (A.neg a₁.1) (A.neg (A.neg a₂.1)))
      rw [← alg_neg_add]
      exact rightWhitIdeal_neg ha))
  mul := quotLift2
    (fun a b => Quot.mk (rightWhitRel χ) ⟨A.mul a.1 b.1, rightWhitNorm_mul a.2 b.2⟩)
    (fun a b₁ b₂ hb => Quot.sound (by
      show RightWhitIdeal χ (A.add (A.mul a.1 b₁.1) (A.neg (A.mul a.1 b₂.1)))
      rw [alg_sub_mul_split, alg_add_neg_cancel, alg_zero_mul, A.zero_add]
      exact rightWhitIdeal_mul_left_of_norm a.2 hb))
    (fun a₁ a₂ b ha => Quot.sound (by
      show RightWhitIdeal χ (A.add (A.mul a₁.1 b.1) (A.neg (A.mul a₂.1 b.1)))
      rw [alg_sub_mul_split, alg_add_neg_cancel, alg_mul_zero, A.add_zero]
      exact rightWhitIdeal_mul_right b.1 ha))
  smul := fun c => Quot.lift
    (fun a => Quot.mk (rightWhitRel χ) ⟨A.smul c a.1, rightWhitNorm_smul c a.2⟩)
    (fun a₁ a₂ ha => Quot.sound (by
      show RightWhitIdeal χ (A.add (A.smul c a₁.1) (A.neg (A.smul c a₂.1)))
      rw [← alg_smul_neg, ← A.smul_add]
      exact rightWhitIdeal_smul c ha))
  add_assoc := fun x y z => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    induction z using Quot.ind with | _ c =>
    exact congrArg (Quot.mk _) (Subtype.ext (A.add_assoc a.1 b.1 c.1))
  zero_add := fun x => by
    induction x using Quot.ind with | _ a =>
    exact congrArg (Quot.mk _) (Subtype.ext (A.zero_add a.1))
  add_zero := fun x => by
    induction x using Quot.ind with | _ a =>
    exact congrArg (Quot.mk _) (Subtype.ext (A.add_zero a.1))
  neg_add_cancel := fun x => by
    induction x using Quot.ind with | _ a =>
    exact congrArg (Quot.mk _) (Subtype.ext (A.neg_add_cancel a.1))
  add_comm := fun x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    exact congrArg (Quot.mk _) (Subtype.ext (A.add_comm a.1 b.1))
  mul_assoc := fun x y z => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    induction z using Quot.ind with | _ c =>
    exact congrArg (Quot.mk _) (Subtype.ext (A.mul_assoc a.1 b.1 c.1))
  one_mul := fun x => by
    induction x using Quot.ind with | _ a =>
    exact congrArg (Quot.mk _) (Subtype.ext (A.one_mul a.1))
  mul_one := fun x => by
    induction x using Quot.ind with | _ a =>
    exact congrArg (Quot.mk _) (Subtype.ext (A.mul_one a.1))
  left_distrib := fun x y z => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    induction z using Quot.ind with | _ c =>
    exact congrArg (Quot.mk _) (Subtype.ext (A.left_distrib a.1 b.1 c.1))
  right_distrib := fun x y z => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    induction z using Quot.ind with | _ c =>
    exact congrArg (Quot.mk _) (Subtype.ext (A.right_distrib a.1 b.1 c.1))
  smul_add := fun c x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    exact congrArg (Quot.mk _) (Subtype.ext (A.smul_add c a.1 b.1))
  add_smul := fun c d x => by
    induction x using Quot.ind with | _ a =>
    exact congrArg (Quot.mk _) (Subtype.ext (A.add_smul c d a.1))
  mul_smul := fun c d x => by
    induction x using Quot.ind with | _ a =>
    exact congrArg (Quot.mk _) (Subtype.ext (A.mul_smul c d a.1))
  one_smul := fun x => by
    induction x using Quot.ind with | _ a =>
    exact congrArg (Quot.mk _) (Subtype.ext (A.one_smul a.1))
  smul_mul_left := fun c x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    exact congrArg (Quot.mk _) (Subtype.ext (A.smul_mul_left c a.1 b.1))
  smul_mul_right := fun c x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    exact congrArg (Quot.mk _) (Subtype.ext (A.smul_mul_right c a.1 b.1))

/-! ## Section 3: Twisted Cartan Anti-Involution `τ = w_0 ∘ σ` & Descent to `W_L` (Parts 2a & 2b) -/

private def twistedCartan {k : Type} [Field k] {g : LieAlg k} {T : Sl2Triple g}
    (C : CartanWeylData g T) : LieAntiInv g where
  fn := fun x => C.w0.fn (C.sigma.fn x)
  map_add := fun a b => by rw [C.sigma.map_add, C.w0.map_add]
  map_smul := fun c a => by rw [C.sigma.map_smul, C.w0.map_smul]
  map_bracket := fun a b => by rw [C.sigma.map_bracket, C.w0.map_bracket]
  invol := fun x => by rw [C.comm_w0_sigma, C.w0_invol, C.sigma.invol]

private theorem tau_shifted {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    {χ : LieChar m} (τ : AlgAntiInv A)
    (hχ : ∀ {x}, m.mem x → χ.val (τ.fn x) = χ.val x)
    {x : A.carrier} (hx : m.mem x) :
    τ.fn (shiftedElem χ x) = shiftedElem χ (τ.fn x) := by
  dsimp [shiftedElem]
  rw [τ.map_add, algAnti_map_neg, τ.map_smul, τ.map_one, hχ hx]

private theorem tau_leftIdeal_to_right {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    {χ : LieChar m} (τ : AlgAntiInv A)
    (hm : ∀ {x}, m.mem x → m.mem (τ.fn x))
    (hχ : ∀ {x}, m.mem x → χ.val (τ.fn x) = χ.val x)
    {u : A.carrier} (hu : LeftWhitIdeal χ u) :
    RightWhitIdeal χ (τ.fn u) := by
  induction hu with
  | zero => rw [algAnti_map_zero]; exact RightWhitIdeal.zero
  | gen a x hx =>
    rw [τ.map_mul, tau_shifted τ hχ hx]
    exact RightWhitIdeal.gen (τ.fn x) (τ.fn a) (hm hx)
  | add _ _ ih1 ih2 =>
    rw [τ.map_add]
    exact RightWhitIdeal.add ih1 ih2

private theorem tau_rightIdeal_to_left {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    {χ : LieChar m} (τ : AlgAntiInv A)
    (hm : ∀ {x}, m.mem x → m.mem (τ.fn x))
    (hχ : ∀ {x}, m.mem x → χ.val (τ.fn x) = χ.val x)
    {u : A.carrier} (hu : RightWhitIdeal χ u) :
    LeftWhitIdeal χ (τ.fn u) := by
  induction hu with
  | zero => rw [algAnti_map_zero]; exact LeftWhitIdeal.zero
  | gen x a hx =>
    rw [τ.map_mul, tau_shifted τ hχ hx]
    exact LeftWhitIdeal.gen (τ.fn a) (τ.fn x) (hm hx)
  | add _ _ ih1 ih2 =>
    rw [τ.map_add]
    exact LeftWhitIdeal.add ih1 ih2

private theorem tau_leftNorm_to_right {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    {χ : LieChar m} (τ : AlgAntiInv A)
    (hm : ∀ {x}, m.mem x → m.mem (τ.fn x))
    (hχ : ∀ {x}, m.mem x → χ.val (τ.fn x) = χ.val x)
    {a : A.carrier} (ha : LeftWhitNorm χ a) :
    RightWhitNorm χ (τ.fn a) := by
  intro x hx
  have h1 : algComm A x (τ.fn a) = A.neg (τ.fn (algComm A (τ.fn x) a)) := by
    rw [algAntiInv_map_comm τ, τ.invol, algComm_anti]
  rw [h1]
  exact rightWhitIdeal_neg (tau_leftIdeal_to_right τ hm hχ (ha (τ.fn x) (hm hx)))

private theorem tau_rightNorm_to_left {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    {χ : LieChar m} (τ : AlgAntiInv A)
    (hm : ∀ {x}, m.mem x → m.mem (τ.fn x))
    (hχ : ∀ {x}, m.mem x → χ.val (τ.fn x) = χ.val x)
    {a : A.carrier} (ha : RightWhitNorm χ a) :
    LeftWhitNorm χ (τ.fn a) := by
  intro x hx
  have h1 : algComm A x (τ.fn a) = A.neg (τ.fn (algComm A (τ.fn x) a)) := by
    rw [algAntiInv_map_comm τ, τ.invol, algComm_anti]
  rw [h1]
  exact leftWhitIdeal_neg (tau_rightIdeal_to_left τ hm hχ (ha (τ.fn x) (hm hx)))

private def tauLeftToRight {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    (χ : LieChar m) (τ : AlgAntiInv A)
    (hm : ∀ {x}, m.mem x → m.mem (τ.fn x))
    (hχ : ∀ {x}, m.mem x → χ.val (τ.fn x) = χ.val x) :
    AlgAntiHom (leftWAlg χ) (rightWAlg χ) where
  fn := Quot.lift
    (fun a => Quot.mk (rightWhitRel χ) ⟨τ.fn a.1, tau_leftNorm_to_right τ hm hχ a.2⟩)
    (fun a₁ a₂ ha => Quot.sound (by
      show RightWhitIdeal χ (A.add (τ.fn a₁.1) (A.neg (τ.fn a₂.1)))
      rw [← algAnti_map_neg, ← τ.map_add]
      exact tau_leftIdeal_to_right τ hm hχ ha))
  map_one := congrArg (Quot.mk _) (Subtype.ext τ.map_one)
  map_add := fun x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    exact congrArg (Quot.mk _) (Subtype.ext (τ.map_add a.1 b.1))
  map_mul := fun x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    exact congrArg (Quot.mk _) (Subtype.ext (τ.map_mul a.1 b.1))
  map_smul := fun c x => by
    induction x using Quot.ind with | _ a =>
    exact congrArg (Quot.mk _) (Subtype.ext (τ.map_smul c a.1))

private def tauRightToLeft {k : Type} [Field k] {A : AssocAlg k} {m : LieSubalg A}
    (χ : LieChar m) (τ : AlgAntiInv A)
    (hm : ∀ {x}, m.mem x → m.mem (τ.fn x))
    (hχ : ∀ {x}, m.mem x → χ.val (τ.fn x) = χ.val x) :
    AlgAntiHom (rightWAlg χ) (leftWAlg χ) where
  fn := Quot.lift
    (fun a => Quot.mk (leftWhitRel χ) ⟨τ.fn a.1, tau_rightNorm_to_left τ hm hχ a.2⟩)
    (fun a₁ a₂ ha => Quot.sound (by
      show LeftWhitIdeal χ (A.add (τ.fn a₁.1) (A.neg (τ.fn a₂.1)))
      rw [← algAnti_map_neg, ← τ.map_add]
      exact tau_rightIdeal_to_left τ hm hχ ha))
  map_one := congrArg (Quot.mk _) (Subtype.ext τ.map_one)
  map_add := fun x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    exact congrArg (Quot.mk _) (Subtype.ext (τ.map_add a.1 b.1))
  map_mul := fun x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    exact congrArg (Quot.mk _) (Subtype.ext (τ.map_mul a.1 b.1))
  map_smul := fun c x => by
    induction x using Quot.ind with | _ a =>
    exact congrArg (Quot.mk _) (Subtype.ext (τ.map_smul c a.1))

/-! ## Section 4: Verma Modules and Unique Contravariant Shapovalov Form (Part 3) -/

private theorem hc_zero {k : Type} [Field k] {W : AssocAlg k} {ς : AlgAntiInv W}
    (D : VermaHCData W ς) : D.hc W.zero = 0 :=
  D.hc_ideal D.ideal_zero

private theorem hc_neg {k : Type} [Field k] {W : AssocAlg k} {ς : AlgAntiInv W}
    (D : VermaHCData W ς) (a : W.carrier) : D.hc (W.neg a) = -(D.hc a) := by
  have h : D.hc (W.neg a) + D.hc a = 0 := by
    rw [← D.hc_add, W.neg_add_cancel, hc_zero]
  calc D.hc (W.neg a) = D.hc (W.neg a) + 0 := (add_zero _).symm
       _ = D.hc (W.neg a) + (D.hc a + -(D.hc a)) := by rw [add_comm (D.hc a), neg_add_cancel]
       _ = (D.hc (W.neg a) + D.hc a) + -(D.hc a) := (add_assoc _ _ _).symm
       _ = 0 + -(D.hc a) := by rw [h]
       _ = -(D.hc a) := zero_add _

private theorem eq_of_sub_eq_zero {k : Type} [Field k] {a b : k} (h : a + -b = 0) : a = b := by
  calc a = a + 0 := (add_zero a).symm
       _ = a + (-b + b) := by rw [neg_add_cancel]
       _ = (a + -b) + b := (add_assoc a (-b) b).symm
       _ = 0 + b := by rw [h]
       _ = b := zero_add b

private def vermaAct {k : Type} [Field k] {W : AssocAlg k} {ς : AlgAntiInv W}
    (D : VermaHCData W ς) (a : W.carrier) : VermaMod D → VermaMod D :=
  Quot.lift (fun u => Quot.mk (vermaRel D) (W.mul a u)) (fun u₁ u₂ hu => Quot.sound (by
    show D.ideal (W.add (W.mul a u₁) (W.neg (W.mul a u₂)))
    rw [← alg_mul_neg, ← W.left_distrib]
    exact D.ideal_mul_left a hu))

private def vermaAdd {k : Type} [Field k] {W : AssocAlg k} {ς : AlgAntiInv W}
    (D : VermaHCData W ς) : VermaMod D → VermaMod D → VermaMod D :=
  quotLift2 (fun u v => Quot.mk (vermaRel D) (W.add u v))
    (fun u v₁ v₂ hv => Quot.sound (by
      show D.ideal (W.add (W.add u v₁) (W.neg (W.add u v₂)))
      rw [alg_add_sub_comm, alg_add_neg_cancel, W.zero_add]
      exact hv))
    (fun u₁ u₂ v hu => Quot.sound (by
      show D.ideal (W.add (W.add u₁ v) (W.neg (W.add u₂ v)))
      rw [alg_add_sub_comm, alg_add_neg_cancel, W.add_zero]
      exact hu))

private def vermaSmul {k : Type} [Field k] {W : AssocAlg k} {ς : AlgAntiInv W}
    (D : VermaHCData W ς) (c : k) : VermaMod D → VermaMod D :=
  Quot.lift (fun u => Quot.mk (vermaRel D) (W.smul c u)) (fun u₁ u₂ hu => Quot.sound (by
    show D.ideal (W.add (W.smul c u₁) (W.neg (W.smul c u₂)))
    rw [← alg_smul_neg, ← W.smul_add]
    exact D.ideal_smul c hu))

private def shapovalovForm {k : Type} [Field k] {W : AssocAlg k} {ς : AlgAntiInv W}
    (D : VermaHCData W ς) : ContravariantForm D (vermaAct D) (vermaAdd D) (vermaSmul D) where
  pair := quotLift2 (fun u v => D.hc (W.mul (ς.fn u) v))
    (fun u v₁ v₂ hv => by
      apply eq_of_sub_eq_zero
      rw [← hc_neg, ← D.hc_add, ← alg_mul_neg, ← W.left_distrib]
      exact D.hc_ideal (D.ideal_mul_left (ς.fn u) hv))
    (fun u₁ u₂ v hu => by
      apply eq_of_sub_eq_zero
      rw [← hc_neg, ← D.hc_add, ← alg_neg_mul, ← algAnti_map_neg ς.toAlgAntiHom, ← W.right_distrib, ← ς.map_add]
      rw [← D.hc_anti, ς.map_mul, ς.invol]
      exact D.hc_ideal (D.ideal_mul_left (ς.fn v) hu))
  add_left := fun x y z => by
    induction x using Quot.ind with | _ u =>
    induction y using Quot.ind with | _ v =>
    induction z using Quot.ind with | _ w =>
    show D.hc (W.mul (ς.fn (W.add u v)) w) = D.hc (W.mul (ς.fn u) w) + D.hc (W.mul (ς.fn v) w)
    rw [ς.map_add, W.right_distrib, D.hc_add]
  add_right := fun x y z => by
    induction x using Quot.ind with | _ u =>
    induction y using Quot.ind with | _ v =>
    induction z using Quot.ind with | _ w =>
    show D.hc (W.mul (ς.fn u) (W.add v w)) = D.hc (W.mul (ς.fn u) v) + D.hc (W.mul (ς.fn u) w)
    rw [W.left_distrib, D.hc_add]
  smul_left := fun c x y => by
    induction x using Quot.ind with | _ u =>
    induction y using Quot.ind with | _ v =>
    show D.hc (W.mul (ς.fn (W.smul c u)) v) = c * D.hc (W.mul (ς.fn u) v)
    rw [ς.map_smul, W.smul_mul_left, D.hc_smul]
  smul_right := fun c x y => by
    induction x using Quot.ind with | _ u =>
    induction y using Quot.ind with | _ v =>
    show D.hc (W.mul (ς.fn u) (W.smul c v)) = c * D.hc (W.mul (ς.fn u) v)
    rw [W.smul_mul_right, D.hc_smul]
  contravariant := fun w x y => by
    induction x using Quot.ind with | _ u =>
    induction y using Quot.ind with | _ v =>
    show D.hc (W.mul (ς.fn (W.mul w u)) v) = D.hc (W.mul (ς.fn u) (W.mul (ς.fn w) v))
    rw [ς.map_mul, W.mul_assoc]

private theorem shapovalov_symm {k : Type} [Field k] {W : AssocAlg k} {ς : AlgAntiInv W}
    (D : VermaHCData W ς) (x y : VermaMod D) :
    (shapovalovForm D).pair x y = (shapovalovForm D).pair y x := by
  induction x using Quot.ind with | _ u =>
  induction y using Quot.ind with | _ v =>
  show D.hc (W.mul (ς.fn u) v) = D.hc (W.mul (ς.fn v) u)
  rw [← D.hc_anti, ς.map_mul, ς.invol]

private theorem shapovalov_unique {k : Type} [Field k] {W : AssocAlg k} {ς : AlgAntiInv W}
    (D : VermaHCData W ς)
    (B' : ContravariantForm D (vermaAct D) (vermaAdd D) (vermaSmul D))
    (h1 : B'.pair (Quot.mk (vermaRel D) W.one) (Quot.mk (vermaRel D) W.one) = 1)
    (x y : VermaMod D) : B'.pair x y = (shapovalovForm D).pair x y := by
  have hzero_r : ∀ a, B'.pair a (Quot.mk (vermaRel D) W.zero) = 0 := by
    intro a
    have h0 : B'.pair a (Quot.mk (vermaRel D) W.zero) + B'.pair a (Quot.mk (vermaRel D) W.zero) =
        B'.pair a (Quot.mk (vermaRel D) W.zero) := by
      have hz : vermaAdd D (Quot.mk (vermaRel D) W.zero) (Quot.mk (vermaRel D) W.zero) =
          Quot.mk (vermaRel D) W.zero := congrArg (Quot.mk _) (W.zero_add W.zero)
      rw [← B'.add_right, hz]
    calc B'.pair a (Quot.mk (vermaRel D) W.zero)
        = -(B'.pair a (Quot.mk (vermaRel D) W.zero)) +
            (B'.pair a (Quot.mk (vermaRel D) W.zero) + B'.pair a (Quot.mk (vermaRel D) W.zero)) := by
            rw [← add_assoc, neg_add_cancel, zero_add]
      _ = -(B'.pair a (Quot.mk (vermaRel D) W.zero)) + B'.pair a (Quot.mk (vermaRel D) W.zero) := by rw [h0]
      _ = 0 := neg_add_cancel _
  have hzero_l : ∀ b, B'.pair (Quot.mk (vermaRel D) W.zero) b = 0 := by
    intro b
    have h0 : B'.pair (Quot.mk (vermaRel D) W.zero) b + B'.pair (Quot.mk (vermaRel D) W.zero) b =
        B'.pair (Quot.mk (vermaRel D) W.zero) b := by
      have hz : vermaAdd D (Quot.mk (vermaRel D) W.zero) (Quot.mk (vermaRel D) W.zero) =
          Quot.mk (vermaRel D) W.zero := congrArg (Quot.mk _) (W.zero_add W.zero)
      rw [← B'.add_left, hz]
    calc B'.pair (Quot.mk (vermaRel D) W.zero) b
        = -(B'.pair (Quot.mk (vermaRel D) W.zero) b) +
            (B'.pair (Quot.mk (vermaRel D) W.zero) b + B'.pair (Quot.mk (vermaRel D) W.zero) b) := by
            rw [← add_assoc, neg_add_cancel, zero_add]
      _ = -(B'.pair (Quot.mk (vermaRel D) W.zero) b) + B'.pair (Quot.mk (vermaRel D) W.zero) b := by rw [h0]
      _ = 0 := neg_add_cancel _
  have hideal : ∀ {u}, D.ideal u → Quot.mk (vermaRel D) u = Quot.mk (vermaRel D) W.zero := by
    intro u hu
    exact Quot.sound (by show D.ideal (W.add u (W.neg W.zero)); rw [alg_neg_zero, W.add_zero]; exact hu)
  have hhc : ∀ w, B'.pair (Quot.mk (vermaRel D) W.one) (Quot.mk (vermaRel D) w) = D.hc w := by
    intro w
    obtain ⟨u, v, hu, hv, hw⟩ := D.decomp w
    have hq : Quot.mk (vermaRel D) w =
        vermaAdd D (vermaSmul D (D.hc w) (Quot.mk (vermaRel D) W.one))
          (vermaAdd D (Quot.mk (vermaRel D) (ς.fn u)) (Quot.mk (vermaRel D) v)) :=
      congrArg (Quot.mk (vermaRel D)) hw
    rw [hq]
    change B'.pair (Quot.mk (vermaRel D) W.one)
      (vermaAdd D (vermaSmul D (D.hc w) (Quot.mk (vermaRel D) W.one))
        (vermaAdd D (Quot.mk (vermaRel D) (ς.fn u)) (Quot.mk (vermaRel D) v))) = D.hc w
    rw [B'.add_right, B'.smul_right, h1, mul_one, B'.add_right, hideal hv, hzero_r, add_zero]
    have hsu : B'.pair (Quot.mk (vermaRel D) W.one) (Quot.mk (vermaRel D) (ς.fn u)) = 0 := by
      have hact : Quot.mk (vermaRel D) (ς.fn u) =
          vermaAct D (ς.fn u) (Quot.mk (vermaRel D) W.one) := by
        change Quot.mk (vermaRel D) (ς.fn u) = Quot.mk (vermaRel D) (W.mul (ς.fn u) W.one)
        rw [W.mul_one]
      have hact2 : vermaAct D u (Quot.mk (vermaRel D) W.one) = Quot.mk (vermaRel D) u := by
        change Quot.mk (vermaRel D) (W.mul u W.one) = Quot.mk (vermaRel D) u
        rw [W.mul_one]
      have hswap := B'.contravariant u (Quot.mk (vermaRel D) W.one) (Quot.mk (vermaRel D) W.one)
      rw [hact2, hideal hu, hzero_l] at hswap
      rw [hact, ← hswap]
    rw [hsu, add_zero]
  induction x using Quot.ind with
  | _ u =>
    induction y using Quot.ind with
    | _ v =>
  have hu1 : Quot.mk (vermaRel D) u = vermaAct D u (Quot.mk (vermaRel D) W.one) := by
    change Quot.mk (vermaRel D) u = Quot.mk (vermaRel D) (W.mul u W.one)
    rw [W.mul_one]
  calc B'.pair (Quot.mk (vermaRel D) u) (Quot.mk (vermaRel D) v)
      = B'.pair (vermaAct D u (Quot.mk (vermaRel D) W.one)) (Quot.mk (vermaRel D) v) := by rw [hu1]
    _ = B'.pair (Quot.mk (vermaRel D) W.one) (vermaAct D (ς.fn u) (Quot.mk (vermaRel D) v)) :=
          B'.contravariant u _ _
    _ = D.hc (W.mul (ς.fn u) v) := hhc (W.mul (ς.fn u) v)

/-! ## Section 5: Explicit Witnesses over Every Field `k` (Parts 4a & 4b) -/

-- Witness 4a: `sl_3(k)` with `e = E_{01}` principal in Levi `s(gl_2 ⊕ gl_1)`

private abbrev Mat3 (k : Type) := Fin 3 → Fin 3 → k

private def sum3 {k : Type} [Field k] (f : Fin 3 → k) : k :=
  (f 0 + f 1) + f 2

private def mat3Mul {k : Type} [Field k] (A B : Mat3 k) : Mat3 k :=
  fun i j => sum3 (fun r => A i r * B r j)

private def mat3Alg (k : Type) [Field k] : AssocAlg k where
  carrier := Mat3 k
  zero := fun _ _ => 0
  one := fun i j => if i = j then 1 else 0
  add := fun A B i j => A i j + B i j
  neg := fun A i j => -(A i j)
  mul := mat3Mul
  smul := fun c A i j => c * A i j
  add_assoc := fun A B C => funext fun i => funext fun j => add_assoc _ _ _
  zero_add := fun A => funext fun i => funext fun j => zero_add _
  add_zero := fun A => funext fun i => funext fun j => add_zero _
  neg_add_cancel := fun A => funext fun i => funext fun j => neg_add_cancel _
  add_comm := fun A B => funext fun i => funext fun j => add_comm _ _
  mul_assoc := fun A B C => funext fun i => funext fun j => by
    dsimp [mat3Mul, sum3]
    simp only [add_mul, mul_add, mul_assoc]
    -- Reassociate 9-term sum `(a00+a10+a20)+(a01+a11+a21)+(a02+a12+a22)`
    -- vs `(a00+a01+a02)+(a10+a11+a12)+(a20+a21+a22)`
    let x00 := A i 0 * (B 0 0 * C 0 j)
    let x01 := A i 0 * (B 0 1 * C 1 j)
    let x02 := A i 0 * (B 0 2 * C 2 j)
    let x10 := A i 1 * (B 1 0 * C 0 j)
    let x11 := A i 1 * (B 1 1 * C 1 j)
    let x12 := A i 1 * (B 1 2 * C 2 j)
    let x20 := A i 2 * (B 2 0 * C 0 j)
    let x21 := A i 2 * (B 2 1 * C 1 j)
    let x22 := A i 2 * (B 2 2 * C 2 j)
    change ((x00 + x10 + x20) + (x01 + x11 + x21)) + (x02 + x12 + x22) =
           ((x00 + x01 + x02) + (x10 + x11 + x12)) + (x20 + x21 + x22)
    have hswap : ∀ p q r s : k, (p + q) + (r + s) = (p + r) + (q + s) := fun p q r s => by
      rw [add_assoc p q, ← add_assoc q r s, add_comm q r, add_assoc r q s, ← add_assoc p r]
    calc ((x00 + x10 + x20) + (x01 + x11 + x21)) + (x02 + x12 + x22)
        = (((x00 + x01) + (x10 + x11)) + (x20 + x21)) + (x02 + x12 + x22) := by
          rw [hswap (x00 + x10) x20 (x01 + x11) x21, hswap x00 x10 x01 x11]
      _ = (((x00 + x01) + (x10 + x11)) + (x02 + x12)) + ((x20 + x21) + x22) := by
          rw [hswap ((x00 + x01) + (x10 + x11)) (x20 + x21) (x02 + x12) x22]
      _ = ((x00 + x01 + x02) + (x10 + x11 + x12)) + (x20 + x21 + x22) := by
          rw [hswap (x00 + x01) (x10 + x11) x02 x12]
  one_mul := fun A => funext fun i => funext fun j => by
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ =>
      dsimp [mat3Mul, sum3]; simp only [one_mul, zero_mul, add_zero, zero_add]
  mul_one := fun A => funext fun i => funext fun j => by
    match j with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ =>
      dsimp [mat3Mul, sum3]; simp only [mul_one, mul_zero, add_zero, zero_add]
  left_distrib := fun A B C => funext fun i => funext fun j => by
    dsimp [mat3Mul, sum3]
    simp only [mul_add]
    have hswap : ∀ p q r s : k, (p + q) + (r + s) = (p + r) + (q + s) := fun p q r s => by
      rw [add_assoc p q, ← add_assoc q r s, add_comm q r, add_assoc r q s, ← add_assoc p r]
    rw [hswap (A i 0 * B 0 j) (A i 0 * C 0 j) (A i 1 * B 1 j) (A i 1 * C 1 j),
        hswap (A i 0 * B 0 j + A i 1 * B 1 j) (A i 0 * C 0 j + A i 1 * C 1 j)
          (A i 2 * B 2 j) (A i 2 * C 2 j)]
  right_distrib := fun A B C => funext fun i => funext fun j => by
    dsimp [mat3Mul, sum3]
    simp only [add_mul]
    have hswap : ∀ p q r s : k, (p + q) + (r + s) = (p + r) + (q + s) := fun p q r s => by
      rw [add_assoc p q, ← add_assoc q r s, add_comm q r, add_assoc r q s, ← add_assoc p r]
    rw [hswap (A i 0 * C 0 j) (B i 0 * C 0 j) (A i 1 * C 1 j) (B i 1 * C 1 j),
        hswap (A i 0 * C 0 j + A i 1 * C 1 j) (B i 0 * C 0 j + B i 1 * C 1 j)
          (A i 2 * C 2 j) (B i 2 * C 2 j)]
  smul_add := fun c A B => funext fun i => funext fun j => mul_add c _ _
  add_smul := fun c d A => funext fun i => funext fun j => add_mul c d _
  mul_smul := fun c d A => funext fun i => funext fun j => mul_assoc c d _
  one_smul := fun A => funext fun i => funext fun j => one_mul _
  smul_mul_left := fun c A B => funext fun i => funext fun j => by
    dsimp [mat3Mul, sum3]; simp only [mul_add, mul_assoc]
  smul_mul_right := fun c A B => funext fun i => funext fun j => by
    dsimp [mat3Mul, sum3]
    have h1 : ∀ a b : k, a * (c * b) = c * (a * b) := fun a b => by
      rw [← mul_assoc, mul_comm a c, mul_assoc]
    simp only [h1, mul_add]

private def mat3Trace {k : Type} [Field k] (A : Mat3 k) : k :=
  (A 0 0 + A 1 1) + A 2 2

private theorem mat3Trace_mul_comm {k : Type} [Field k] (A B : Mat3 k) :
    mat3Trace (mat3Mul A B) = mat3Trace (mat3Mul B A) := by
  dsimp [mat3Trace, mat3Mul, sum3]
  have mc : ∀ i j : Fin 3, A i j * B j i = B j i * A i j := fun i j => mul_comm _ _
  simp only [mc]
  let t00 := B 0 0 * A 0 0
  let t01 := B 1 0 * A 0 1
  let t02 := B 2 0 * A 0 2
  let t10 := B 0 1 * A 1 0
  let t11 := B 1 1 * A 1 1
  let t12 := B 2 1 * A 1 2
  let t20 := B 0 2 * A 2 0
  let t21 := B 1 2 * A 2 1
  let t22 := B 2 2 * A 2 2
  change ((t00 + t01 + t02) + (t10 + t11 + t12)) + (t20 + t21 + t22) =
         ((t00 + t10 + t20) + (t01 + t11 + t21)) + (t02 + t12 + t22)
  have hswap : ∀ p q r s : k, (p + q) + (r + s) = (p + r) + (q + s) := fun p q r s => by
    rw [add_assoc p q, ← add_assoc q r s, add_comm q r, add_assoc r q s, ← add_assoc p r]
  calc ((t00 + t01 + t02) + (t10 + t11 + t12)) + (t20 + t21 + t22)
      = (((t00 + t10) + (t01 + t11)) + (t02 + t12)) + (t20 + t21 + t22) := by
        rw [hswap (t00 + t01) t02 (t10 + t11) t12, hswap t00 t01 t10 t11]
    _ = (((t00 + t10) + (t01 + t11)) + (t20 + t21)) + ((t02 + t12) + t22) := by
        rw [hswap ((t00 + t10) + (t01 + t11)) (t02 + t12) (t20 + t21) t22]
    _ = ((t00 + t10 + t20) + (t01 + t11 + t21)) + (t02 + t12 + t22) := by
        rw [hswap (t00 + t10) (t01 + t11) t20 t21]

private theorem mat3Trace_comm {k : Type} [Field k] (A B : Mat3 k) :
    mat3Trace (algComm (mat3Alg k) A B) = 0 := by
  have h : mat3Trace (algComm (mat3Alg k) A B) =
      mat3Trace (mat3Mul A B) + -(mat3Trace (mat3Mul B A)) := by
    dsimp [mat3Trace, algComm, mat3Alg]
    rw [k_neg_add, k_neg_add,
        k_add_swap4 (mat3Mul A B 0 0) (-mat3Mul B A 0 0) (mat3Mul A B 1 1) (-mat3Mul B A 1 1),
        k_add_swap4 (mat3Mul A B 0 0 + mat3Mul A B 1 1) (-mat3Mul B A 0 0 + -mat3Mul B A 1 1)
          (mat3Mul A B 2 2) (-mat3Mul B A 2 2)]
  rw [h, mat3Trace_mul_comm, add_comm, neg_add_cancel]

private def sl3Lie (k : Type) [Field k] : LieAlg k where
  carrier := { A : Mat3 k // mat3Trace A = 0 }
  zero := ⟨(mat3Alg k).zero, by dsimp [mat3Trace, mat3Alg]; rw [add_zero, add_zero]⟩
  add := fun A B => ⟨(mat3Alg k).add A.1 B.1, by
    have h1 := A.2; have h2 := B.2
    dsimp [mat3Trace, mat3Alg] at h1 h2 ⊢
    have hswap : ∀ p q r s : k, (p + q) + (r + s) = (p + r) + (q + s) := fun p q r s => by
      rw [add_assoc p q, ← add_assoc q r s, add_comm q r, add_assoc r q s, ← add_assoc p r]
    rw [hswap (A.1 0 0) (B.1 0 0) (A.1 1 1) (B.1 1 1),
        hswap (A.1 0 0 + A.1 1 1) (B.1 0 0 + B.1 1 1) (A.1 2 2) (B.1 2 2), h1, h2, add_zero]⟩
  neg := fun A => ⟨(mat3Alg k).neg A.1, by
    have h1 := A.2
    dsimp [mat3Trace, mat3Alg] at h1 ⊢
    have hneg : ∀ a b : k, -(a + b) = -a + -b := fun a b => by
      have hh : (-a + -b) + (a + b) = 0 := by
        rw [add_assoc (-a) (-b), ← add_assoc (-b) a b, add_comm (-b) a, add_assoc a (-b) b,
            neg_add_cancel, add_zero, neg_add_cancel]
      calc -(a + b) = -(a + b) + 0 := (add_zero _).symm
           _ = -(a + b) + ((a + b) + (-a + -b)) := by rw [add_comm (a + b), hh]
           _ = (-(a + b) + (a + b)) + (-a + -b) := (add_assoc _ _ _).symm
           _ = -a + -b := by rw [neg_add_cancel, zero_add]
    rw [← hneg, ← hneg, h1, neg_zero]⟩
  smul := fun c A => ⟨(mat3Alg k).smul c A.1, by
    have h1 := A.2
    dsimp [mat3Trace, mat3Alg] at h1 ⊢
    rw [← mul_add, ← mul_add, h1, mul_zero]⟩
  bracket := fun A B => ⟨algComm (mat3Alg k) A.1 B.1, mat3Trace_comm A.1 B.1⟩
  add_assoc := fun A B C => Subtype.ext ((mat3Alg k).add_assoc A.1 B.1 C.1)
  zero_add := fun A => Subtype.ext ((mat3Alg k).zero_add A.1)
  add_zero := fun A => Subtype.ext ((mat3Alg k).add_zero A.1)
  neg_add_cancel := fun A => Subtype.ext ((mat3Alg k).neg_add_cancel A.1)
  add_comm := fun A B => Subtype.ext ((mat3Alg k).add_comm A.1 B.1)
  smul_add := fun c A B => Subtype.ext ((mat3Alg k).smul_add c A.1 B.1)
  add_smul := fun c d A => Subtype.ext ((mat3Alg k).add_smul c d A.1)
  mul_smul := fun c d A => Subtype.ext ((mat3Alg k).mul_smul c d A.1)
  one_smul := fun A => Subtype.ext ((mat3Alg k).one_smul A.1)
  bracket_add_left := fun A B C => Subtype.ext (algComm_add_left (mat3Alg k) A.1 B.1 C.1)
  bracket_add_right := fun A B C => Subtype.ext (algComm_add_right (mat3Alg k) A.1 B.1 C.1)
  bracket_smul_left := fun c A B => Subtype.ext (algComm_smul_left (mat3Alg k) c A.1 B.1)
  bracket_smul_right := fun c A B => Subtype.ext (algComm_smul_right (mat3Alg k) A.1 c B.1)
  bracket_self := fun A => Subtype.ext (by dsimp [algComm]; exact alg_add_neg_cancel (mat3Alg k) _)
  jacobi := fun A B C => Subtype.ext (algComm_jacobi (mat3Alg k) A.1 B.1 C.1)

private def matE {k : Type} [Field k] (r s : Fin 3) : Mat3 k :=
  fun i j => if i = r ∧ j = s then 1 else 0

private def swap01 : Fin 3 → Fin 3
  | ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩ => ⟨0, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩

private theorem swap01_invol (i : Fin 3) : swap01 (swap01 i) = i := by
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl

private def sl3Triple (k : Type) [Field k] : Sl2Triple (sl3Lie k) where
  e := ⟨matE 0 1, by dsimp [mat3Trace, matE]; rw [add_zero, add_zero]⟩
  h := ⟨fun i j => if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0, by
    dsimp [mat3Trace]; rw [add_comm (1 : k), neg_add_cancel, add_zero]⟩
  f := ⟨matE 1 0, by dsimp [mat3Trace, matE]; rw [add_zero, add_zero]⟩
  he := Subtype.ext (funext fun i => funext fun j => by
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
    | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ =>
      dsimp [sl3Lie, algComm, mat3Alg, mat3Mul, sum3, matE]
      simp only [mul_zero, mul_one, neg_zero, add_zero, zero_add, mul_neg, neg_neg])
  hf := Subtype.ext (funext fun i => funext fun j => by
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
    | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ =>
      dsimp [sl3Lie, algComm, mat3Alg, mat3Mul, sum3, matE]
      simp only [mul_zero, mul_one, neg_zero, add_zero, zero_add, mul_neg, k_neg_add])
  ef := Subtype.ext (funext fun i => funext fun j => by
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
    | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ =>
      dsimp [sl3Lie, algComm, mat3Alg, mat3Mul, sum3, matE]
      simp only [mul_zero, mul_one, neg_zero, add_zero, zero_add])

private def sl3Sigma (k : Type) [Field k] : LieAntiInv (sl3Lie k) where
  fn := fun A => ⟨fun i j => A.1 j i, A.2⟩
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl
  map_bracket := fun A B => Subtype.ext (funext fun i => funext fun j => by
    dsimp [sl3Lie, algComm, mat3Alg, mat3Mul, sum3]
    simp only [mul_comm])
  invol := fun _ => rfl

private def sl3W0 (k : Type) [Field k] : LieAut (sl3Lie k) where
  fn := fun A => ⟨fun i j => A.1 (swap01 i) (swap01 j), by
    have h := A.2
    dsimp [mat3Trace, swap01] at h ⊢
    rw [add_comm (A.1 1 1) (A.1 0 0)]; exact h⟩
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl
  map_bracket := fun A B => Subtype.ext (funext fun i => funext fun j => by
    dsimp [sl3Lie, algComm, mat3Alg, mat3Mul, sum3]
    change (A.1 (swap01 i) 0 * B.1 0 (swap01 j) + A.1 (swap01 i) 1 * B.1 1 (swap01 j)) +
        A.1 (swap01 i) 2 * B.1 2 (swap01 j) +
      -((B.1 (swap01 i) 0 * A.1 0 (swap01 j) + B.1 (swap01 i) 1 * A.1 1 (swap01 j)) +
        B.1 (swap01 i) 2 * A.1 2 (swap01 j)) =
      (A.1 (swap01 i) 1 * B.1 1 (swap01 j) + A.1 (swap01 i) 0 * B.1 0 (swap01 j)) +
        A.1 (swap01 i) 2 * B.1 2 (swap01 j) +
      -((B.1 (swap01 i) 1 * A.1 1 (swap01 j) + B.1 (swap01 i) 0 * A.1 0 (swap01 j)) +
        B.1 (swap01 i) 2 * A.1 2 (swap01 j))
    rw [add_comm (A.1 (swap01 i) 0 * B.1 0 (swap01 j)),
        add_comm (B.1 (swap01 i) 0 * A.1 0 (swap01 j))])

private def sl3CartanWeyl (k : Type) [Field k] : CartanWeylData (sl3Lie k) (sl3Triple k) where
  sigma := sl3Sigma k
  w0 := sl3W0 k
  w0_invol := fun A => Subtype.ext (funext fun i => funext fun j => by
    dsimp [sl3W0]; rw [swap01_invol, swap01_invol])
  comm_w0_sigma := fun _ => rfl
  sigma_e := Subtype.ext (funext fun i => funext fun j => by
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
    | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => rfl)
  sigma_f := Subtype.ext (funext fun i => funext fun j => by
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
    | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => rfl)
  sigma_h := Subtype.ext (funext fun i => funext fun j => by
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
    | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => rfl)
  w0_e := Subtype.ext (funext fun i => funext fun j => by
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
    | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => rfl)
  w0_f := Subtype.ext (funext fun i => funext fun j => by
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
    | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => rfl)
  w0_h := Subtype.ext (funext fun i => funext fun j => by
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
    | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ =>
      dsimp [sl3W0, sl3Triple, sl3Lie, mat3Alg, swap01]; try simp only [neg_zero, neg_neg])
  form := fun A B => mat3Trace (mat3Mul A.1 B.1)
  form_sigma := fun A B => by
    dsimp [sl3Sigma]
    rw [← mat3Trace_mul_comm]
    dsimp [mat3Trace, mat3Mul, sum3]
    simp only [mul_comm]
  form_w0 := fun A B => by
    dsimp [sl3W0, mat3Trace, mat3Mul, sum3, swap01]
    rw [add_comm (A.1 1 1 * B.1 1 1 + A.1 1 0 * B.1 0 1 + A.1 1 2 * B.1 2 1),
        add_comm (A.1 0 1 * B.1 1 0), add_comm (A.1 1 1 * B.1 1 1),
        add_comm (A.1 2 1 * B.1 1 2)]

-- Witness 4b: 4-dimensional parametric non-commutative algebra `W_c` with Cartan anti-involution & Shapovalov form

private structure W4 (k : Type) where
  x1 : k
  x2 : k
  u : k
  v : k

private theorem W4.ext {k : Type} {a b : W4 k}
    (h1 : a.x1 = b.x1) (h2 : a.x2 = b.x2) (h3 : a.u = b.u) (h4 : a.v = b.v) : a = b := by
  cases a; cases b; cases h1; cases h2; cases h3; cases h4; rfl

private def w4Alg (k : Type) [Field k] (c : k) : AssocAlg k where
  carrier := W4 k
  zero := ⟨0, 0, 0, 0⟩
  one := ⟨1, 1, 0, 0⟩
  add := fun a b => ⟨a.x1 + b.x1, a.x2 + b.x2, a.u + b.u, a.v + b.v⟩
  neg := fun a => ⟨-a.x1, -a.x2, -a.u, -a.v⟩
  mul := fun a b =>
    ⟨a.x1 * b.x1 + c * (a.u * b.v),
     a.x2 * b.x2 + c * (a.v * b.u),
     a.x1 * b.u + a.u * b.x2,
     a.v * b.x1 + a.x2 * b.v⟩
  smul := fun s a => ⟨s * a.x1, s * a.x2, s * a.u, s * a.v⟩
  add_assoc := fun a b d => W4.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add := fun a => W4.ext (zero_add _) (zero_add _) (zero_add _) (zero_add _)
  add_zero := fun a => W4.ext (add_zero _) (add_zero _) (add_zero _) (add_zero _)
  neg_add_cancel := fun a => W4.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  add_comm := fun a b => W4.ext (add_comm _ _) (add_comm _ _) (add_comm _ _) (add_comm _ _)
  mul_assoc := fun a b d => W4.ext
    (by
      dsimp; simp only [add_mul, mul_add, mul_assoc]
      have h1 : a.x1 * (c * (b.u * d.v)) = c * (a.x1 * (b.u * d.v)) := by
        rw [← mul_assoc, mul_comm a.x1 c, mul_assoc]
      rw [h1, k_add_swap4 (a.x1 * (b.x1 * d.x1)) (c * (a.u * (b.v * d.x1)))
        (c * (a.x1 * (b.u * d.v))) (c * (a.u * (b.x2 * d.v)))])
    (by
      dsimp; simp only [add_mul, mul_add, mul_assoc]
      have h1 : a.x2 * (c * (b.v * d.u)) = c * (a.x2 * (b.v * d.u)) := by
        rw [← mul_assoc, mul_comm a.x2 c, mul_assoc]
      rw [h1, add_comm (c * (a.v * (b.x1 * d.u))) (c * (a.x2 * (b.v * d.u))),
          k_add_swap4 (a.x2 * (b.x2 * d.x2)) (c * (a.v * (b.u * d.x2)))
            (c * (a.x2 * (b.v * d.u))) (c * (a.v * (b.x1 * d.u))),
          add_comm (c * (a.v * (b.u * d.x2))) (c * (a.v * (b.x1 * d.u)))])
    (by
      dsimp; simp only [add_mul, mul_add, mul_assoc]
      have h1 : a.u * (c * (b.v * d.u)) = c * (a.u * (b.v * d.u)) := by
        rw [← mul_assoc, mul_comm a.u c, mul_assoc]
      rw [h1, k_add_swap4 (a.x1 * (b.x1 * d.u)) (c * (a.u * (b.v * d.u)))
        (a.x1 * (b.u * d.x2)) (a.u * (b.x2 * d.x2)),
        add_comm (c * (a.u * (b.v * d.u))) (a.u * (b.x2 * d.x2))])
    (by
      dsimp; simp only [add_mul, mul_add, mul_assoc]
      have h1 : a.v * (c * (b.u * d.v)) = c * (a.v * (b.u * d.v)) := by
        rw [← mul_assoc, mul_comm a.v c, mul_assoc]
      rw [h1, add_comm (a.x2 * (b.x2 * d.v)) (c * (a.v * (b.u * d.v))),
          k_add_swap4 (a.v * (b.x1 * d.x1)) (a.x2 * (b.v * d.x1))
            (c * (a.v * (b.u * d.v))) (a.x2 * (b.x2 * d.v))])
  one_mul := fun a => W4.ext
    (by dsimp; rw [one_mul, zero_mul, mul_zero, add_zero])
    (by dsimp; rw [one_mul, zero_mul, mul_zero, add_zero])
    (by dsimp; rw [one_mul, zero_mul, add_zero])
    (by dsimp; rw [zero_mul, one_mul, zero_add])
  mul_one := fun a => W4.ext
    (by dsimp; rw [mul_one, mul_zero, mul_zero, add_zero])
    (by dsimp; rw [mul_one, mul_zero, mul_zero, add_zero])
    (by dsimp; rw [mul_zero, mul_one, zero_add])
    (by dsimp; rw [mul_one, mul_zero, add_zero])
  left_distrib := fun a b d => W4.ext
    (by
      dsimp; simp only [mul_add]
      rw [add_assoc (a.x1 * b.x1), ← add_assoc (a.x1 * d.x1), add_comm (a.x1 * d.x1),
          add_assoc (c * (a.u * b.v)), ← add_assoc])
    (by
      dsimp; simp only [mul_add]
      rw [add_assoc (a.x2 * b.x2), ← add_assoc (a.x2 * d.x2), add_comm (a.x2 * d.x2),
          add_assoc (c * (a.v * b.u)), ← add_assoc])
    (by
      dsimp; simp only [mul_add]
      rw [add_assoc (a.x1 * b.u), ← add_assoc (a.x1 * d.u), add_comm (a.x1 * d.u),
          add_assoc (a.u * b.x2), ← add_assoc])
    (by
      dsimp; simp only [mul_add]
      rw [add_assoc (a.v * b.x1), ← add_assoc (a.v * d.x1), add_comm (a.v * d.x1),
          add_assoc (a.x2 * b.v), ← add_assoc])
  right_distrib := fun a b d => W4.ext
    (by
      dsimp; simp only [add_mul, mul_add]
      rw [add_assoc (a.x1 * d.x1), ← add_assoc (b.x1 * d.x1), add_comm (b.x1 * d.x1),
          add_assoc (c * (a.u * d.v)), ← add_assoc])
    (by
      dsimp; simp only [add_mul, mul_add]
      rw [add_assoc (a.x2 * d.x2), ← add_assoc (b.x2 * d.x2), add_comm (b.x2 * d.x2),
          add_assoc (c * (a.v * d.u)), ← add_assoc])
    (by
      dsimp; simp only [add_mul]
      rw [add_assoc (a.x1 * d.u), ← add_assoc (b.x1 * d.u), add_comm (b.x1 * d.u),
          add_assoc (a.u * d.x2), ← add_assoc])
    (by
      dsimp; simp only [add_mul]
      rw [add_assoc (a.v * d.x1), ← add_assoc (b.v * d.x1), add_comm (b.v * d.x1),
          add_assoc (a.x2 * d.v), ← add_assoc])
  smul_add := fun s a b => W4.ext (mul_add _ _ _) (mul_add _ _ _) (mul_add _ _ _) (mul_add _ _ _)
  add_smul := fun s t a => W4.ext (add_mul _ _ _) (add_mul _ _ _) (add_mul _ _ _) (add_mul _ _ _)
  mul_smul := fun s t a => W4.ext (mul_assoc _ _ _) (mul_assoc _ _ _) (mul_assoc _ _ _) (mul_assoc _ _ _)
  one_smul := fun a => W4.ext (one_mul _) (one_mul _) (one_mul _) (one_mul _)
  smul_mul_left := fun s a b => W4.ext
    (by dsimp; rw [mul_add, mul_assoc, mul_assoc, ← mul_assoc c s, mul_comm c s, mul_assoc s c])
    (by dsimp; rw [mul_add, mul_assoc, mul_assoc, ← mul_assoc c s, mul_comm c s, mul_assoc s c])
    (by dsimp; rw [mul_add, mul_assoc, mul_assoc])
    (by dsimp; rw [mul_add, mul_assoc, mul_assoc])
  smul_mul_right := fun s a b => W4.ext
    (by
      dsimp; rw [mul_add, ← mul_assoc a.x1 s, mul_comm a.x1 s, mul_assoc s a.x1,
        ← mul_assoc a.u s, mul_comm a.u s, mul_assoc s a.u,
        ← mul_assoc c s, mul_comm c s, mul_assoc s c])
    (by
      dsimp; rw [mul_add, ← mul_assoc a.x2 s, mul_comm a.x2 s, mul_assoc s a.x2,
        ← mul_assoc a.v s, mul_comm a.v s, mul_assoc s a.v,
        ← mul_assoc c s, mul_comm c s, mul_assoc s c])
    (by
      dsimp; rw [mul_add, ← mul_assoc a.x1 s, mul_comm a.x1 s, mul_assoc s a.x1,
        ← mul_assoc a.u s, mul_comm a.u s, mul_assoc s a.u])
    (by
      dsimp; rw [mul_add, ← mul_assoc a.v s, mul_comm a.v s, mul_assoc s a.v,
        ← mul_assoc a.x2 s, mul_comm a.x2 s, mul_assoc s a.x2])

private def w4AntiInv (k : Type) [Field k] (c : k) : AlgAntiInv (w4Alg k c) where
  fn := fun a => ⟨a.x1, a.x2, a.v, a.u⟩
  map_one := rfl
  map_add := fun _ _ => rfl
  map_mul := fun a b => W4.ext
    (by dsimp [w4Alg]; rw [mul_comm a.x1 b.x1, mul_comm a.u b.v])
    (by dsimp [w4Alg]; rw [mul_comm a.x2 b.x2, mul_comm a.v b.u])
    (by dsimp [w4Alg]; rw [mul_comm a.v b.x1, mul_comm a.x2 b.v])
    (by dsimp [w4Alg]; rw [mul_comm a.x1 b.u, mul_comm a.u b.x2])
  map_smul := fun _ _ => rfl
  invol := fun _ => rfl

private def w4VermaData (k : Type) [Field k] (c : k) :
    VermaHCData (w4Alg k c) (w4AntiInv k c) where
  ideal := fun a => a.x1 = 0 ∧ a.v = 0
  ideal_zero := ⟨rfl, rfl⟩
  ideal_add := fun hu hv => ⟨by dsimp [w4Alg]; rw [hu.1, hv.1, add_zero],
                             by dsimp [w4Alg]; rw [hu.2, hv.2, add_zero]⟩
  ideal_smul := fun s _ hu => ⟨by dsimp [w4Alg]; rw [hu.1, mul_zero],
                               by dsimp [w4Alg]; rw [hu.2, mul_zero]⟩
  ideal_mul_left := fun a _ hu =>
    ⟨by dsimp [w4Alg]; rw [hu.1, hu.2, mul_zero, mul_zero, mul_zero, add_zero],
     by dsimp [w4Alg]; rw [hu.1, hu.2, mul_zero, mul_zero, add_zero]⟩
  hc := fun a => a.x1
  hc_one := rfl
  hc_add := fun _ _ => rfl
  hc_smul := fun _ _ => rfl
  hc_anti := fun _ => rfl
  hc_ideal := fun hu => hu.1
  decomp := fun w =>
    ⟨⟨0, 0, w.v, 0⟩, ⟨0, w.x2 + -w.x1, w.u, 0⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
      W4.ext
        (by dsimp [w4Alg, w4AntiInv]; rw [mul_one, add_zero, add_zero])
        (by dsimp [w4Alg, w4AntiInv]; rw [mul_one, zero_add, add_comm w.x2 (-w.x1), ← add_assoc, add_comm w.x1, neg_add_cancel, zero_add])
        (by dsimp [w4Alg, w4AntiInv]; rw [mul_zero, zero_add, zero_add])
        (by dsimp [w4Alg, w4AntiInv]; rw [mul_zero, add_zero, zero_add])⟩

end OMA.P_mo_14612

/-! ## Section 6: Main Theorem Verification -/

open OMA.S_mo_14612
open OMA.P_mo_14612

theorem OMA.solution : type_of% @OMA.S_mo_14612.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Left and right finite W-algebras `W_L = N_L / I_L` and `W_R = N_R / I_R`
    intro k _ A m χ
    exact ⟨leftWAlg χ, rightWAlg χ, rfl, rfl,
      fun _ _ _ => rfl,
      fun _ _ _ => rfl⟩
  · -- Part 2a: Twisted Cartan anti-involution `τ = w_0 ∘ σ` on Lie algebra `g`
    intro k _ g T C
    refine ⟨twistedCartan C, fun _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp [twistedCartan]; rw [C.sigma_e, C.w0_f]
    · dsimp [twistedCartan]; rw [C.sigma_f, C.w0_e]
    · dsimp [twistedCartan]; rw [C.sigma_h, C.w0_h]
    · intro j x hx
      have htau_h : (twistedCartan C).fn T.h = g.neg T.h := by
        dsimp [twistedCartan]; rw [C.sigma_h, C.w0_h]
      have h1 : g.bracket T.h ((twistedCartan C).fn x) =
          g.neg (g.bracket ((twistedCartan C).fn T.h) ((twistedCartan C).fn x)) := by
        rw [htau_h, lie_bracket_neg_left, lie_neg_neg]
      rw [h1, ← (twistedCartan C).map_bracket, lie_bracket_anti g x T.h,
          lieAntiInv_map_neg, lie_neg_neg, hx, (twistedCartan C).map_smul]
    · intro x
      have he : (twistedCartan C).fn T.e = T.e := by
        dsimp [twistedCartan]; rw [C.sigma_e, C.w0_f]
      calc C.form T.e ((twistedCartan C).fn x)
          = C.form ((twistedCartan C).fn T.e) ((twistedCartan C).fn x) := by rw [he]
        _ = C.form (C.sigma.fn T.e) (C.sigma.fn x) := C.form_w0 _ _
        _ = C.form T.e x := C.form_sigma _ _
  · -- Part 2b: Descent of `τ` to `W_L ≃ W_R^op` and Cartan anti-involution `ς` on `W_L`
    intro k _ A m χ τ hm hχ
    refine ⟨leftWAlg χ, rightWAlg χ,
      tauLeftToRight χ τ hm hχ, tauRightToLeft χ τ hm hχ, rfl, rfl, ?_, ?_, ?_⟩
    · intro u
      induction u using Quot.ind with | _ a =>
      exact congrArg (Quot.mk _) (Subtype.ext (τ.invol a.1))
    · intro v
      induction v using Quot.ind with | _ a =>
      exact congrArg (Quot.mk _) (Subtype.ext (τ.invol a.1))
    · intro ψ ψInv hL hR hcompat
      refine ⟨{
        fn := fun u => ψ.fn ((tauLeftToRight χ τ hm hχ).fn u)
        map_one := by rw [(tauLeftToRight χ τ hm hχ).map_one, ψ.map_one]
        map_add := fun a b => by rw [(tauLeftToRight χ τ hm hχ).map_add, ψ.map_add]
        map_mul := fun a b => by rw [(tauLeftToRight χ τ hm hχ).map_mul, ψ.map_mul]
        map_smul := fun c a => by rw [(tauLeftToRight χ τ hm hχ).map_smul, ψ.map_smul]
        invol := fun u => by rw [hcompat, hR]
      }, fun _ => rfl⟩
  · -- Part 3: Verma modules and unique contravariant Shapovalov form
    intro k _ W ς D
    refine ⟨vermaAct D, vermaAdd D, vermaSmul D, shapovalovForm D,
      fun _ _ => rfl, ?_, shapovalov_symm D, shapovalov_unique D, ?_⟩
    · show D.hc (W.mul (ς.fn W.one) W.one) = 1
      rw [ς.map_one, W.one_mul, D.hc_one]
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro hrad
        have h10 := hrad (Quot.mk (vermaRel D) W.one)
        change D.hc (W.mul (ς.fn W.one) W.one) = 0 at h10
        rw [ς.map_one, W.one_mul, D.hc_one] at h10
        exact field_one_ne_zero h10
      · intro x y hx hy z
        rw [(shapovalovForm D).add_left, hx z, hy z, add_zero]
      · intro c x hx z
        rw [(shapovalovForm D).smul_left, hx z, mul_zero]
      · intro w x hx z
        rw [(shapovalovForm D).contravariant, hx _]
      · intro N hNact hNhc x hx y
        induction y using Quot.ind with
        | _ v =>
        have h1 : (shapovalovForm D).pair x (Quot.mk (vermaRel D) v) =
            (shapovalovForm D).pair (vermaAct D (ς.fn v) x) (Quot.mk (vermaRel D) W.one) := by
          have hv1 : Quot.mk (vermaRel D) v = vermaAct D (ς.fn (ς.fn v)) (Quot.mk (vermaRel D) W.one) := by
            change Quot.mk (vermaRel D) v = Quot.mk (vermaRel D) (W.mul (ς.fn (ς.fn v)) W.one)
            rw [ς.invol, W.mul_one]
          rw [hv1, ← (shapovalovForm D).contravariant]
        rw [h1]
        have hNx : N (vermaAct D (ς.fn v) x) := hNact (ς.fn v) x hx
        generalize hz : vermaAct D (ς.fn v) x = z at hNx ⊢
        induction z using Quot.ind with
        | _ u =>
          show D.hc (W.mul (ς.fn u) W.one) = 0
          rw [W.mul_one, D.hc_anti]
          exact hNhc u hNx
  · -- Part 4a: Explicit `sl_3(k)` Levi-principal witness over every field `k`
    intro k _
    let x1 : (sl3Lie k).carrier := ⟨matE 0 2, by dsimp [mat3Trace, matE]; rw [add_zero, add_zero]⟩
    let x2 : (sl3Lie k).carrier := ⟨matE 2 1, by dsimp [mat3Trace, matE]; rw [add_zero, add_zero]⟩
    refine ⟨sl3Lie k, sl3Triple k, sl3CartanWeyl k, x1, x2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro heq
      have h02 := congrArg (fun M : (sl3Lie k).carrier => M.1 0 2) heq
      dsimp [x1, x2, matE] at h02
      exact field_one_ne_zero h02
    · intro heq
      have h02 := congrArg (fun M : (sl3Lie k).carrier => M.1 0 2) heq
      dsimp [x1, sl3Lie, mat3Alg, matE] at h02
      exact field_one_ne_zero h02
    · exact Subtype.ext (funext fun i => funext fun j => by
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
        | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
        | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ =>
          dsimp [sl3Lie, sl3Triple, algComm, mat3Alg, mat3Mul, sum3, x1, matE]
          simp only [mul_zero, zero_mul, mul_one, neg_zero, add_zero])
    · exact Subtype.ext (funext fun i => funext fun j => by
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
        | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
        | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ =>
          dsimp [sl3Lie, sl3Triple, algComm, mat3Alg, mat3Mul, sum3, x2, matE]
          simp only [mul_zero, mul_one, neg_zero, add_zero, zero_add, mul_neg, neg_neg])
    · exact Subtype.ext (funext fun i => funext fun j => by
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
        | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
        | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => rfl)
    · exact Subtype.ext (funext fun i => funext fun j => by
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
        | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
        | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => rfl)
  · -- Part 4b: Explicit non-commutative parametric algebra `W_c` & Shapovalov form witness
    intro k _ c
    let fElem : W4 k := ⟨0, 0, 0, 1⟩
    let aElem : W4 k := ⟨1, 0, 0, 0⟩
    let bElem : W4 k := ⟨0, 0, 1, 0⟩
    refine ⟨w4Alg k c, w4AntiInv k c, w4VermaData k c,
      vermaAct (w4VermaData k c), vermaAdd (w4VermaData k c), vermaSmul (w4VermaData k c),
      shapovalovForm (w4VermaData k c), fElem, aElem, bElem, ?_, fun _ _ => rfl, ?_, ?_, ?_, ?_⟩
    · intro hcomm
      have hu := congrArg W4.u hcomm
      dsimp [w4Alg, aElem, bElem] at hu
      simp only [one_mul, mul_zero, add_zero] at hu
      exact field_one_ne_zero hu
    · show (w4VermaData k c).hc ((w4Alg k c).mul ((w4AntiInv k c).fn (w4Alg k c).one) (w4Alg k c).one) = 1
      dsimp [w4VermaData, w4Alg, w4AntiInv]
      simp only [one_mul, mul_zero, add_zero]
    · show (w4VermaData k c).hc ((w4Alg k c).mul ((w4AntiInv k c).fn ((w4Alg k c).mul fElem (w4Alg k c).one))
        ((w4Alg k c).mul fElem (w4Alg k c).one)) = c
      dsimp [w4VermaData, w4Alg, w4AntiInv, fElem]
      simp only [mul_one, mul_zero, add_zero, zero_add]
    · intro hc1 x hrad
      induction x using Quot.ind with
      | _ u =>
        have h1 := hrad (Quot.mk (vermaRel (w4VermaData k c)) (w4Alg k c).one)
        have h2 := hrad (Quot.mk (vermaRel (w4VermaData k c)) fElem)
        change (w4VermaData k c).hc ((w4Alg k c).mul ((w4AntiInv k c).fn u) (w4Alg k c).one) = 0 at h1
        change (w4VermaData k c).hc ((w4Alg k c).mul ((w4AntiInv k c).fn u) fElem) = 0 at h2
        dsimp [w4VermaData, w4Alg, w4AntiInv, fElem] at h1 h2
        simp only [mul_one, mul_zero, add_zero, zero_add, hc1, one_mul] at h1 h2
        exact Quot.sound ⟨by dsimp [w4Alg]; rw [h1, neg_zero, add_zero],
                          by dsimp [w4Alg]; rw [h2, neg_zero, add_zero]⟩
    · intro hc0
      refine ⟨?_, ?_⟩
      · intro hzero
        let hlift : VermaMod (w4VermaData k c) → k :=
          Quot.lift (fun u => u.v) (fun u₁ u₂ hu => by
            apply eq_of_sub_eq_zero
            exact hu.2)
        have hv := congrArg hlift hzero
        dsimp [hlift, vermaAct, w4Alg, fElem] at hv
        simp only [mul_one, mul_zero, add_zero] at hv
        exact field_one_ne_zero hv
      · intro y
        induction y using Quot.ind with
        | _ u =>
          show (w4VermaData k c).hc ((w4Alg k c).mul ((w4AntiInv k c).fn ((w4Alg k c).mul fElem (w4Alg k c).one)) u) = 0
          dsimp [w4VermaData, w4Alg, w4AntiInv, fElem]
          simp only [hc0, zero_mul, mul_zero, add_zero]
