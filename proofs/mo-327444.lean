import OMAStatements.S_mo_327444

/-!
# Proof of MathOverflow 327444: Equivariant 2- and 3-Forms, Basic Forms, and Hopf $S^1$-DGA

Proves `OMA.S_mo_327444.main` purely constructively (zero axioms `[]`):
1. Basic sub-DGA closure, Cartan differential complex `d_{S¹}² = 0`, and explicit cocycle
   characterizations in degrees 2 and 3.
2. Curvature `F = dθ` basicness, horizontal projection `hor_θ`, Chern–Weil cochain maps
   `cw₁, cw₂, cw₃`, left-inverse property, and explicit chain homotopies in degrees 2 and 3.
3. Explicit Hopf $S^1$-DGA `ℤ[θ, F] / (θ², F³)` modeling $S^1 \curvearrowright S^5 \to \mathbb{CP}^2$,
   refuting the `f₁ df₂ ∧ df₃` guess and computing `H²_{S¹}(S⁵) ≠ 0` and `H³_{S¹}(S⁵) = 0`.
-/

open OMA.S_mo_327444

universe u

namespace OMA.P_mo_327444

/-! ### Section 1: Ring, Derivation, and Cartan Magic Formula Lemmas -/

section BasicAlg

variable (D : S1DGA.{u})

private theorem add_zero (x : D.A) : D.add x D.zero = x := by
  rw [D.add_comm, D.zero_add]

private theorem add_right_neg (x : D.A) : D.add x (D.neg x) = D.zero := by
  rw [D.add_comm, D.add_left_neg]

private theorem add_left_cancel {x y z : D.A} (h : D.add x y = D.add x z) : y = z := by
  calc
    y = D.add D.zero y := (D.zero_add y).symm
    _ = D.add (D.add (D.neg x) x) y := by rw [D.add_left_neg]
    _ = D.add (D.neg x) (D.add x y) := D.add_assoc _ _ _
    _ = D.add (D.neg x) (D.add x z) := by rw [h]
    _ = D.add (D.add (D.neg x) x) z := (D.add_assoc _ _ _).symm
    _ = D.add D.zero z := by rw [D.add_left_neg]
    _ = z := D.zero_add z

private theorem eq_neg_of_add_eq_zero {x y : D.A} (h : D.add x y = D.zero) : y = D.neg x :=
  add_left_cancel D (h.trans (add_right_neg D x).symm)

private theorem neg_zero : D.neg D.zero = D.zero :=
  (eq_neg_of_add_eq_zero D (D.zero_add D.zero)).symm

private theorem neg_neg (x : D.A) : D.neg (D.neg x) = x :=
  (eq_neg_of_add_eq_zero D (D.add_left_neg x)).symm

private theorem neg_add (x y : D.A) : D.neg (D.add x y) = D.add (D.neg x) (D.neg y) := by
  symm
  apply eq_neg_of_add_eq_zero D
  calc
    D.add (D.add x y) (D.add (D.neg x) (D.neg y))
        = D.add (D.add x (D.neg x)) (D.add y (D.neg y)) := by
          rw [D.add_assoc, ← D.add_assoc y (D.neg x) (D.neg y), D.add_comm y (D.neg x),
            D.add_assoc (D.neg x) y (D.neg y), ← D.add_assoc]
    _ = D.add D.zero D.zero := by rw [add_right_neg, add_right_neg]
    _ = D.zero := D.zero_add D.zero

private theorem sub_self (x : D.A) : sub D x x = D.zero :=
  add_right_neg D x

private theorem sub_zero (x : D.A) : sub D x D.zero = x := by
  unfold sub
  rw [neg_zero, add_zero]

private theorem sub_eq_zero_iff (x y : D.A) : sub D x y = D.zero ↔ x = y := by
  constructor
  · intro h
    have h1 : D.add x (D.neg y) = D.add y (D.neg y) := h.trans (add_right_neg D y).symm
    rw [D.add_comm x, D.add_comm y] at h1
    exact add_left_cancel D h1
  · intro h
    rw [h]
    exact sub_self D y

private theorem neg_eq_zero_iff (x : D.A) : D.neg x = D.zero ↔ x = D.zero := by
  constructor
  · intro h
    rw [← neg_neg D x, h, neg_zero]
  · intro h
    rw [h, neg_zero]

private theorem zero_mul (x : D.A) : D.mul D.zero x = D.zero := by
  have h : D.add (D.mul D.zero x) (D.mul D.zero x) = D.add (D.mul D.zero x) D.zero := by
    rw [← D.right_distrib, D.zero_add, add_zero]
  exact add_left_cancel D h

private theorem mul_zero (x : D.A) : D.mul x D.zero = D.zero := by
  have h : D.add (D.mul x D.zero) (D.mul x D.zero) = D.add (D.mul x D.zero) D.zero := by
    rw [← D.left_distrib, D.zero_add, add_zero]
  exact add_left_cancel D h

private theorem neg_mul (x y : D.A) : D.mul (D.neg x) y = D.neg (D.mul x y) := by
  apply eq_neg_of_add_eq_zero D
  rw [← D.right_distrib, add_right_neg, zero_mul]

private theorem mul_neg (x y : D.A) : D.mul x (D.neg y) = D.neg (D.mul x y) := by
  apply eq_neg_of_add_eq_zero D
  rw [← D.left_distrib, add_right_neg, mul_zero]

private theorem d_zero : D.d D.zero = D.zero := by
  have h : D.add (D.d D.zero) (D.d D.zero) = D.add (D.d D.zero) D.zero := by
    rw [← D.d_add, D.zero_add, add_zero]
  exact add_left_cancel D h

private theorem d_neg (x : D.A) : D.d (D.neg x) = D.neg (D.d x) := by
  apply eq_neg_of_add_eq_zero D
  rw [← D.d_add, add_right_neg, d_zero]

private theorem d_one : D.d D.one = D.zero := by
  have h1 := D.d_mul D.deg_one (y := D.one)
  simp only [Nat.zero_mod, Nat.zero_ne_one, ↓reduceIte] at h1
  rw [D.one_mul, D.mul_one, D.one_mul] at h1
  have h2 : D.add (D.d D.one) (D.d D.one) = D.add (D.d D.one) D.zero := by
    rw [← h1, add_zero]
  exact add_left_cancel D h2

private theorem iota_zero : D.iota D.zero = D.zero := by
  have h : D.add (D.iota D.zero) (D.iota D.zero) = D.add (D.iota D.zero) D.zero := by
    rw [← D.iota_add, D.zero_add, add_zero]
  exact add_left_cancel D h

private theorem iota_neg (x : D.A) : D.iota (D.neg x) = D.neg (D.iota x) := by
  apply eq_neg_of_add_eq_zero D
  rw [← D.iota_add, add_right_neg, iota_zero]

private theorem iota_sub (x y : D.A) : D.iota (sub D x y) = sub D (D.iota x) (D.iota y) := by
  unfold sub
  rw [D.iota_add, iota_neg]

private theorem lie_zero : lie D D.zero = D.zero := by
  unfold lie
  rw [iota_zero, d_zero, iota_zero, D.zero_add]

private theorem lie_add (x y : D.A) : lie D (D.add x y) = D.add (lie D x) (lie D y) := by
  unfold lie
  rw [D.iota_add, D.d_add, D.d_add, D.iota_add]
  rw [D.add_assoc, ← D.add_assoc (D.d (D.iota y)), D.add_comm (D.d (D.iota y)) (D.iota (D.d x)),
    D.add_assoc (D.iota (D.d x)), ← D.add_assoc]

private theorem lie_neg (x : D.A) : lie D (D.neg x) = D.neg (lie D x) := by
  unfold lie
  rw [iota_neg, d_neg, d_neg, iota_neg, neg_add]

private theorem lie_d (x : D.A) : lie D (D.d x) = D.d (lie D x) := by
  unfold lie
  rw [D.d_sq, iota_zero, add_zero, D.d_add, D.d_sq, D.zero_add]

private theorem lie_iota (x : D.A) : lie D (D.iota x) = D.iota (lie D x) := by
  unfold lie
  rw [D.iota_sq, d_zero, D.zero_add, D.iota_add, D.iota_sq, add_zero]

private theorem lie_mul {p : Nat} {x y : D.A} (hx : D.Deg p x) :
    lie D (D.mul x y) = D.add (D.mul (lie D x) y) (D.mul x (lie D y)) := by
  have hdx : D.Deg (p + 1) (D.d x) := D.deg_d hx
  cases p with
  | zero =>
    unfold lie
    rw [D.iota_deg0 hx]
    rw [D.iota_mul hx]
    rw [D.iota_deg0 hx, zero_mul, D.zero_add]
    simp only [Nat.zero_mod, Nat.zero_ne_one, ↓reduceIte]
    rw [D.d_mul hx, D.d_mul hx]
    simp only [Nat.zero_mod, Nat.zero_ne_one, ↓reduceIte]
    rw [D.iota_add, D.iota_mul hdx, D.iota_mul hx]
    simp only [↓reduceIte, Nat.zero_mod, Nat.zero_ne_one, D.iota_deg0 hx,
      zero_mul, D.zero_add]
    rw [d_zero, D.zero_add, D.left_distrib]
    calc
      D.add (D.add (D.mul (D.d x) (D.iota y)) (D.mul x (D.d (D.iota y))))
          (D.add (D.add (D.mul (D.iota (D.d x)) y) (D.neg (D.mul (D.d x) (D.iota y))))
            (D.mul x (D.iota (D.d y))))
          = D.add (D.add (D.mul (D.d x) (D.iota y)) (D.neg (D.mul (D.d x) (D.iota y))))
              (D.add (D.mul (D.iota (D.d x)) y)
                (D.add (D.mul x (D.d (D.iota y))) (D.mul x (D.iota (D.d y))))) := by
            let a := D.mul (D.d x) (D.iota y)
            let b := D.mul x (D.d (D.iota y))
            let c := D.mul (D.iota (D.d x)) y
            let d := D.neg (D.mul (D.d x) (D.iota y))
            let e := D.mul x (D.iota (D.d y))
            change D.add (D.add a b) (D.add (D.add c d) e) = D.add (D.add a d) (D.add c (D.add b e))
            rw [D.add_comm c d, D.add_assoc d c e, D.add_assoc a b,
              ← D.add_assoc b d, D.add_comm b d, D.add_assoc d b, ← D.add_assoc a d,
              ← D.add_assoc b c, D.add_comm b c, D.add_assoc c b]
      _ = D.add (D.mul (D.iota (D.d x)) y)
            (D.add (D.mul x (D.d (D.iota y))) (D.mul x (D.iota (D.d y)))) := by
            rw [add_right_neg, D.zero_add]
  | succ q =>
    have hiq : D.Deg q (D.iota x) := D.deg_iota hx
    have hswap : ∀ a b c d : D.A,
        D.add (D.add a b) (D.add c d) = D.add (D.add a c) (D.add b d) := by
      intro a b c d
      rw [D.add_assoc, ← D.add_assoc b c d, D.add_comm b c, D.add_assoc c b d, ← D.add_assoc]
    have h8 : ∀ t1 t2 t3 t4 t5 t6 t7 t8 : D.A,
        D.add (D.add (D.add t1 t2) (D.add t3 t4)) (D.add (D.add t5 t6) (D.add t7 t8)) =
        D.add (D.add t1 t5) (D.add (D.add t4 t8) (D.add (D.add t2 t7) (D.add t3 t6))) := by
      intro t1 t2 t3 t4 t5 t6 t7 t8
      rw [hswap (D.add t1 t2) (D.add t3 t4) (D.add t5 t6) (D.add t7 t8),
        hswap t1 t2 t5 t6, hswap t3 t4 t7 t8,
        D.add_assoc (D.add t1 t5),
        D.add_comm (D.add t3 t7) (D.add t4 t8),
        ← D.add_assoc (D.add t2 t6),
        D.add_comm (D.add t2 t6) (D.add t4 t8),
        D.add_assoc (D.add t4 t8),
        D.add_comm t3 t7,
        hswap t2 t6 t7 t3,
        D.add_comm t6 t3]
    unfold lie
    rw [D.iota_mul hx, D.d_mul hx, D.d_add, D.iota_add]
    by_cases hodd : (q + 1) % 2 = 1
    · have hqeven : q % 2 ≠ 1 := by omega
      have hq2even : (q + 1 + 1) % 2 ≠ 1 := by omega
      simp only [hodd, ↓reduceIte]
      rw [d_neg, iota_neg, D.d_mul hiq, D.d_mul hx, D.iota_mul hdx, D.iota_mul hx]
      simp only [hqeven, hq2even, hodd, ↓reduceIte]
      rw [neg_add, neg_add, neg_neg, neg_neg, D.right_distrib, D.left_distrib]
      rw [h8, add_right_neg, D.add_left_neg, D.zero_add, add_zero]
    · have hqodd : q % 2 = 1 := by omega
      have hq2odd : (q + 1 + 1) % 2 = 1 := by omega
      simp only [hodd, ↓reduceIte]
      rw [D.d_mul hiq, D.d_mul hx, D.iota_mul hdx, D.iota_mul hx]
      simp only [hqodd, hq2odd, hodd, ↓reduceIte]
      rw [D.right_distrib, D.left_distrib]
      rw [h8, D.add_left_neg, add_right_neg, D.zero_add, add_zero]

private theorem isInv_add {x y : D.A} (hx : IsInv D x) (hy : IsInv D y) :
    IsInv D (D.add x y) := by
  unfold IsInv at hx hy ⊢
  rw [lie_add, hx, hy, D.zero_add]

private theorem isInv_neg {x : D.A} (hx : IsInv D x) : IsInv D (D.neg x) := by
  unfold IsInv at hx ⊢
  rw [lie_neg, hx, neg_zero]

private theorem isInv_sub {x y : D.A} (hx : IsInv D x) (hy : IsInv D y) :
    IsInv D (sub D x y) :=
  isInv_add D hx (isInv_neg D hy)

private theorem isInv_mul {p : Nat} {x y : D.A} (hx : D.Deg p x)
    (hix : IsInv D x) (hiy : IsInv D y) : IsInv D (D.mul x y) := by
  unfold IsInv at hix hiy ⊢
  rw [lie_mul D hx, hix, hiy, zero_mul, mul_zero, D.zero_add]

private theorem isInv_d {x : D.A} (hx : IsInv D x) : IsInv D (D.d x) := by
  unfold IsInv at hx ⊢
  rw [lie_d, hx, d_zero]

private theorem isInv_iota {x : D.A} (hx : IsInv D x) : IsInv D (D.iota x) := by
  unfold IsInv at hx ⊢
  rw [lie_iota, hx, iota_zero]

private theorem d_iota_eq_neg_iota_d {x : D.A} (hx : IsInv D x) :
    D.d (D.iota x) = D.neg (D.iota (D.d x)) := by
  unfold IsInv lie at hx
  rw [D.add_comm] at hx
  exact eq_neg_of_add_eq_zero D hx

private theorem iota_d_eq_neg_d_iota {x : D.A} (hx : IsInv D x) :
    D.iota (D.d x) = D.neg (D.d (D.iota x)) := by
  unfold IsInv lie at hx
  exact eq_neg_of_add_eq_zero D hx

/-! ### Section 2: Part 1 — Basic Sub-DGA and Cartan Differential Complex -/

private theorem isBasic_zero : IsBasic D D.zero :=
  ⟨lie_zero D, iota_zero D⟩

private theorem isBasic_one : IsBasic D D.one := by
  refine ⟨?_, D.iota_deg0 D.deg_one⟩
  unfold IsInv lie
  rw [D.iota_deg0 D.deg_one, d_zero, d_one, iota_zero, D.zero_add]

private theorem isBasic_add {x y : D.A} (hx : IsBasic D x) (hy : IsBasic D y) :
    IsBasic D (D.add x y) := by
  refine ⟨isInv_add D hx.1 hy.1, ?_⟩
  unfold IsHor
  rw [D.iota_add, hx.2, hy.2, D.zero_add]

private theorem isBasic_neg {x : D.A} (hx : IsBasic D x) : IsBasic D (D.neg x) := by
  refine ⟨isInv_neg D hx.1, ?_⟩
  unfold IsHor
  rw [iota_neg, hx.2, neg_zero]

private theorem isBasic_mul {p : Nat} {x y : D.A} (hx : D.Deg p x)
    (hbx : IsBasic D x) (hby : IsBasic D y) : IsBasic D (D.mul x y) := by
  refine ⟨isInv_mul D hx hbx.1 hby.1, ?_⟩
  unfold IsHor
  rw [D.iota_mul hx, hbx.2, hby.2, zero_mul, mul_zero]
  by_cases h : p % 2 = 1
  · simp only [h, ↓reduceIte, neg_zero, D.zero_add]
  · simp only [h, ↓reduceIte, D.zero_add]

private theorem isBasic_d {x : D.A} (hx : IsBasic D x) : IsBasic D (D.d x) := by
  refine ⟨isInv_d D hx.1, ?_⟩
  unfold IsHor
  rw [iota_d_eq_neg_d_iota D hx.1, hx.2, d_zero, neg_zero]

/-! ### Section 3: Part 2 — Connection, Horizontal Projection, Chern–Weil Maps & Chain Homotopy -/

section Connection

variable (C : S1Connection D)

private theorem curv_deg : D.Deg 2 (D.d C.theta) := D.deg_d C.deg_theta

private theorem curv_basic : IsBasic D (D.d C.theta) := by
  refine ⟨isInv_d D C.inv_theta, ?_⟩
  unfold IsHor
  rw [iota_d_eq_neg_d_iota D C.inv_theta, C.iota_theta, d_one, neg_zero]

private theorem hor_deg {p : Nat} {x : D.A} (hx : D.Deg (p + 1) x) :
    D.Deg (p + 1) (hor D C x) := by
  unfold hor sub
  apply D.deg_add hx
  apply D.deg_neg
  have hmul : D.Deg (1 + p) (D.mul C.theta (D.iota x)) := D.deg_mul C.deg_theta (D.deg_iota hx)
  rw [Nat.add_comm] at hmul
  exact hmul

private theorem hor_hor (x : D.A) : IsHor D (hor D C x) := by
  unfold IsHor hor
  rw [iota_sub, D.iota_mul C.deg_theta]
  simp only [Nat.reduceMod, ↓reduceIte, C.iota_theta, D.one_mul, D.iota_sq, mul_zero,
    neg_zero, add_zero, sub_self]

private theorem hor_inv {x : D.A} (hx : IsInv D x) : IsInv D (hor D C x) := by
  unfold hor
  exact isInv_sub D hx (isInv_mul D C.deg_theta C.inv_theta (isInv_iota D hx))

private theorem hor_basic {x : D.A} (hx : IsInv D x) : IsBasic D (hor D C x) :=
  ⟨hor_inv D C hx, hor_hor D C x⟩

private theorem hor_of_hor {x : D.A} (hx : IsHor D x) : hor D C x = x := by
  unfold hor
  rw [hx, mul_zero, sub_zero]

private theorem hor_sub (x y : D.A) : hor D C (sub D x y) = sub D (hor D C x) (hor D C y) := by
  unfold hor sub
  calc
    D.add (D.add x (D.neg y)) (D.neg (D.mul C.theta (D.iota (D.add x (D.neg y)))))
        = D.add (D.add x (D.neg y))
            (D.add (D.neg (D.mul C.theta (D.iota x))) (D.mul C.theta (D.iota y))) := by
          rw [D.iota_add, iota_neg, D.left_distrib, mul_neg, neg_add, neg_neg]
    _ = D.add (D.add x (D.neg (D.mul C.theta (D.iota x))))
          (D.add (D.neg y) (D.mul C.theta (D.iota y))) := by
          rw [D.add_assoc, ← D.add_assoc (D.neg y), D.add_comm (D.neg y) (D.neg (D.mul C.theta (D.iota x))),
            D.add_assoc (D.neg (D.mul C.theta (D.iota x))), ← D.add_assoc]
    _ = D.add (D.add x (D.neg (D.mul C.theta (D.iota x))))
          (D.neg (D.add y (D.neg (D.mul C.theta (D.iota y))))) := by
          rw [neg_add, neg_neg]

private theorem d_hor {p : Nat} {x : D.A} (hx : D.Deg (p + 1) x) (hix : IsInv D x) :
    D.d (hor D C x) = sub D (hor D C (D.d x)) (D.mul (D.iota x) (D.d C.theta)) := by
  have hFcomm : D.mul (D.d C.theta) (D.iota x) = D.mul (D.iota x) (D.d C.theta) := by
    have hgc := D.graded_comm (curv_deg D C) (D.deg_iota hx)
    simp only [Nat.reduceMod, Nat.zero_ne_one, false_and, ↓reduceIte] at hgc
    exact hgc
  unfold hor sub
  rw [D.d_add, d_neg, D.d_mul C.deg_theta]
  simp only [Nat.reduceMod, ↓reduceIte]
  rw [d_iota_eq_neg_iota_d D hix, mul_neg, neg_neg, hFcomm, neg_add]
  rw [D.add_assoc, D.add_comm (D.neg (D.mul (D.iota x) (D.d C.theta)))
    (D.neg (D.mul C.theta (D.iota (D.d x)))), ← D.add_assoc]

private theorem cw1_comm {a1 : D.A} (hd : D.Deg 1 a1) (hi : IsInv D a1) :
    D.d (cw1 D C a1) = cw2 D C (dEq1 D a1).1 (dEq1 D a1).2 := by
  unfold cw1 cw2 dEq1
  rw [d_hor D C hd hi]
  unfold sub
  rw [neg_mul]

private theorem cw2_comm {a2 a0 : D.A}
    (hd2 : D.Deg 2 a2) (hi2 : IsInv D a2) (hd0 : D.Deg 0 a0) (hi0 : IsInv D a0) :
    D.d (cw2 D C a2 a0) = cw3 D C (dEq2 D a2 a0).1 (dEq2 D a2 a0).2 := by
  have hhor_da0 : hor D C (D.d a0) = D.d a0 := by
    apply hor_of_hor D C
    unfold IsHor
    rw [iota_d_eq_neg_d_iota D hi0, D.iota_deg0 hd0, d_zero, neg_zero]
  have hhor_ia2 : hor D C (D.iota a2) = D.iota a2 := hor_of_hor D C (D.iota_sq a2)
  unfold cw2 cw3 dEq2
  rw [D.d_add, d_hor D C hd2 hi2, D.d_mul hd0]
  simp only [Nat.zero_mod, Nat.zero_ne_one, ↓reduceIte, D.d_sq, mul_zero, add_zero]
  rw [hor_sub, hhor_da0, hhor_ia2]
  unfold sub
  rw [D.right_distrib, neg_mul, D.add_assoc,
    D.add_comm (D.neg (D.mul (D.iota a2) (D.d C.theta))) (D.mul (D.d a0) (D.d C.theta))]

private theorem cw3_comm {a3 a1 : D.A}
    (hd3 : D.Deg 3 a3) (hi3 : IsInv D a3) (hd1 : D.Deg 1 a1) (hi1 : IsInv D a1) :
    D.d (cw3 D C a3 a1) = cw4 D C (dEq3 D a3 a1).1 (dEq3 D a3 a1).2.1 (dEq3 D a3 a1).2.2 := by
  have hhor_ia3 : hor D C (D.iota a3) = D.iota a3 := hor_of_hor D C (D.iota_sq a3)
  have hhor1_deg : D.Deg 1 (hor D C a1) := hor_deg D C hd1
  unfold cw3 cw4 dEq3
  rw [D.d_add, d_hor D C hd3 hi3, D.d_mul hhor1_deg]
  simp only [Nat.reduceMod, ↓reduceIte, D.d_sq, mul_zero, neg_zero, add_zero]
  rw [d_hor D C hd1 hi1, hor_sub, hhor_ia3]
  unfold sub
  rw [D.right_distrib, D.right_distrib, neg_mul, neg_mul, D.mul_assoc, neg_mul]
  rw [D.add_assoc (hor D C (D.d a3)),
    ← D.add_assoc (D.neg (D.mul (D.iota a3) (D.d C.theta))),
    D.add_comm (D.neg (D.mul (D.iota a3) (D.d C.theta))) (D.mul (hor D C (D.d a1)) (D.d C.theta)),
    ← D.add_assoc (hor D C (D.d a3))]

private theorem homotopy_deg2 {a2 a0 : D.A}
    (hd0 : D.Deg 0 a0) (hi0 : IsInv D a0)
    (hcl : dEq2 D a2 a0 = (D.zero, D.zero)) :
    ∃ b1, D.Deg 1 b1 ∧ IsInv D b1 ∧
      a2 = D.add (cw2 D C a2 a0) (dEq1 D b1).1 ∧
      a0 = (dEq1 D b1).2 := by
  have hda0 : D.d a0 = D.iota a2 := (sub_eq_zero_iff D _ _).mp (congrArg Prod.snd hcl)
  have hFcomm : D.mul (D.d C.theta) a0 = D.mul a0 (D.d C.theta) := by
    have hgc := D.graded_comm (curv_deg D C) hd0
    simp only [Nat.reduceMod, Nat.zero_ne_one, false_and, ↓reduceIte] at hgc
    exact hgc
  let b1 := D.neg (D.mul C.theta a0)
  have hb1_deg : D.Deg 1 b1 := D.deg_neg (D.deg_mul C.deg_theta hd0)
  have hb1_inv : IsInv D b1 := isInv_neg D (isInv_mul D C.deg_theta C.inv_theta hi0)
  refine ⟨b1, hb1_deg, hb1_inv, ?_, ?_⟩
  · unfold cw2 hor dEq1 sub
    dsimp only [b1]
    rw [d_neg, D.d_mul C.deg_theta]
    simp only [Nat.reduceMod, ↓reduceIte]
    rw [hFcomm, hda0, neg_add, neg_neg]
    calc
      a2 = D.add (D.add a2 (D.add (D.neg (D.mul C.theta (D.iota a2))) (D.mul C.theta (D.iota a2))))
            (D.add (D.mul a0 (D.d C.theta)) (D.neg (D.mul a0 (D.d C.theta)))) := by
          rw [D.add_left_neg, add_zero, add_right_neg, add_zero]
      _ = D.add (D.add (D.add a2 (D.neg (D.mul C.theta (D.iota a2)))) (D.mul a0 (D.d C.theta)))
            (D.add (D.neg (D.mul a0 (D.d C.theta))) (D.mul C.theta (D.iota a2))) := by
          rw [← D.add_assoc a2, D.add_assoc (D.add a2 (D.neg (D.mul C.theta (D.iota a2)))),
            D.add_comm (D.mul C.theta (D.iota a2)) (D.add (D.mul a0 (D.d C.theta)) (D.neg (D.mul a0 (D.d C.theta)))),
            D.add_assoc (D.mul a0 (D.d C.theta)),
            ← D.add_assoc (D.add a2 (D.neg (D.mul C.theta (D.iota a2))))]
  · unfold dEq1
    dsimp only [b1]
    rw [iota_neg, neg_neg, D.iota_mul C.deg_theta]
    simp only [Nat.reduceMod, ↓reduceIte, C.iota_theta, D.one_mul, D.iota_deg0 hd0,
      mul_zero, neg_zero, add_zero]

private theorem homotopy_deg3 {a3 a1 : D.A}
    (hd1 : D.Deg 1 a1) (hi1 : IsInv D a1)
    (hcl : dEq3 D a3 a1 = (D.zero, D.zero, D.zero)) :
    ∃ b2 b0, D.Deg 2 b2 ∧ IsInv D b2 ∧ D.Deg 0 b0 ∧ IsInv D b0 ∧
      a3 = D.add (cw3 D C a3 a1) (dEq2 D b2 b0).1 ∧
      a1 = (dEq2 D b2 b0).2 := by
  have hda1 : D.d a1 = D.iota a3 := (sub_eq_zero_iff D _ _).mp (congrArg (fun p => p.2.1) hcl)
  have hia1 : D.iota a1 = D.zero := (neg_eq_zero_iff D _).mp (congrArg (fun p => p.2.2) hcl)
  have hhor_a1 : hor D C a1 = a1 := hor_of_hor D C hia1
  have hFcomm : D.mul (D.d C.theta) a1 = D.mul a1 (D.d C.theta) := by
    have hgc := D.graded_comm (curv_deg D C) hd1
    simp only [Nat.reduceMod, Nat.zero_ne_one, false_and, ↓reduceIte] at hgc
    exact hgc
  let b2 := D.neg (D.mul C.theta a1)
  have hb2_deg : D.Deg 2 b2 := D.deg_neg (D.deg_mul C.deg_theta hd1)
  have hb2_inv : IsInv D b2 := isInv_neg D (isInv_mul D C.deg_theta C.inv_theta hi1)
  refine ⟨b2, D.zero, hb2_deg, hb2_inv, D.deg_zero 0, lie_zero D, ?_, ?_⟩
  · unfold cw3 hor dEq2 sub
    dsimp only [b2]
    rw [show D.add a1 (D.neg (D.mul C.theta (D.iota a1))) = a1 from hhor_a1]
    rw [d_neg, D.d_mul C.deg_theta]
    simp only [Nat.reduceMod, ↓reduceIte]
    rw [hFcomm, hda1, neg_add, neg_neg]
    calc
      a3 = D.add (D.add a3 (D.add (D.neg (D.mul C.theta (D.iota a3))) (D.mul C.theta (D.iota a3))))
            (D.add (D.mul a1 (D.d C.theta)) (D.neg (D.mul a1 (D.d C.theta)))) := by
          rw [D.add_left_neg, add_zero, add_right_neg, add_zero]
      _ = D.add (D.add (D.add a3 (D.neg (D.mul C.theta (D.iota a3)))) (D.mul a1 (D.d C.theta)))
            (D.add (D.neg (D.mul a1 (D.d C.theta))) (D.mul C.theta (D.iota a3))) := by
          rw [← D.add_assoc a3, D.add_assoc (D.add a3 (D.neg (D.mul C.theta (D.iota a3)))),
            D.add_comm (D.mul C.theta (D.iota a3)) (D.add (D.mul a1 (D.d C.theta)) (D.neg (D.mul a1 (D.d C.theta)))),
            D.add_assoc (D.mul a1 (D.d C.theta)),
            ← D.add_assoc (D.add a3 (D.neg (D.mul C.theta (D.iota a3))))]
  · unfold dEq2 sub
    dsimp only [b2]
    rw [d_zero, D.zero_add, iota_neg, neg_neg, D.iota_mul C.deg_theta]
    simp only [Nat.reduceMod, ↓reduceIte, C.iota_theta, D.one_mul, hia1,
      mul_zero, neg_zero, add_zero]

end Connection

end BasicAlg

/-! ### Section 4: Part 3 — Explicit Hopf $S^1$-DGA Model of $S^1 \curvearrowright S^5 \to \mathbb{CP}^2$ -/

/-- Elements of the truncated graded-commutative algebra `ℤ[θ, F] / (θ², F³)`:
    `c0 + c1·θ + c2·F + c3·θF + c4·F² + c5·θF²`. -/
private structure HopfElem : Type 0 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int
  c5 : Int

private def hopfZero : HopfElem := ⟨0, 0, 0, 0, 0, 0⟩
private def hopfOne : HopfElem := ⟨1, 0, 0, 0, 0, 0⟩
private def hopfTheta : HopfElem := ⟨0, 1, 0, 0, 0, 0⟩

private def hopfAdd (x y : HopfElem) : HopfElem :=
  ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3, x.c4 + y.c4, x.c5 + y.c5⟩

private def hopfNeg (x : HopfElem) : HopfElem :=
  ⟨-x.c0, -x.c1, -x.c2, -x.c3, -x.c4, -x.c5⟩

private def hopfMul (x y : HopfElem) : HopfElem :=
  ⟨x.c0 * y.c0,
   x.c0 * y.c1 + x.c1 * y.c0,
   x.c0 * y.c2 + x.c2 * y.c0,
   x.c0 * y.c3 + x.c1 * y.c2 + x.c2 * y.c1 + x.c3 * y.c0,
   x.c0 * y.c4 + x.c2 * y.c2 + x.c4 * y.c0,
   x.c0 * y.c5 + x.c1 * y.c4 + x.c2 * y.c3 + x.c3 * y.c2 + x.c4 * y.c1 + x.c5 * y.c0⟩

private def hopfD (x : HopfElem) : HopfElem :=
  ⟨0, 0, x.c1, 0, x.c3, 0⟩

private def hopfIota (x : HopfElem) : HopfElem :=
  ⟨x.c1, 0, x.c3, 0, x.c5, 0⟩

private def hopfDeg : Nat → HopfElem → Prop
  | 0, x => x.c1 = 0 ∧ x.c2 = 0 ∧ x.c3 = 0 ∧ x.c4 = 0 ∧ x.c5 = 0
  | 1, x => x.c0 = 0 ∧ x.c2 = 0 ∧ x.c3 = 0 ∧ x.c4 = 0 ∧ x.c5 = 0
  | 2, x => x.c0 = 0 ∧ x.c1 = 0 ∧ x.c3 = 0 ∧ x.c4 = 0 ∧ x.c5 = 0
  | 3, x => x.c0 = 0 ∧ x.c1 = 0 ∧ x.c2 = 0 ∧ x.c4 = 0 ∧ x.c5 = 0
  | 4, x => x.c0 = 0 ∧ x.c1 = 0 ∧ x.c2 = 0 ∧ x.c3 = 0 ∧ x.c5 = 0
  | 5, x => x.c0 = 0 ∧ x.c1 = 0 ∧ x.c2 = 0 ∧ x.c3 = 0 ∧ x.c4 = 0
  | _ + 6, x => x = hopfZero

private theorem hopfElem_ext {x y : HopfElem}
    (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1) (h2 : x.c2 = y.c2)
    (h3 : x.c3 = y.c3) (h4 : x.c4 = y.c4) (h5 : x.c5 = y.c5) : x = y := by
  cases x
  cases y
  simp only at h0 h1 h2 h3 h4 h5
  subst h0; subst h1; subst h2; subst h3; subst h4; subst h5
  rfl

private theorem hopfDeg_zero (p : Nat) : hopfDeg p hopfZero := by
  match p with
  | 0 | 1 | 2 | 3 | 4 | 5 => simp [hopfDeg, hopfZero]
  | _ + 6 => rfl

private def hopfDGA : S1DGA.{0} where
  A := HopfElem
  zero := hopfZero
  one := hopfOne
  add := hopfAdd
  neg := hopfNeg
  mul := hopfMul
  add_assoc x y z := by
    apply hopfElem_ext <;> dsimp [hopfAdd] <;> first | rfl | omega
  add_comm x y := by
    apply hopfElem_ext <;> dsimp [hopfAdd] <;> first | rfl | omega
  zero_add x := by
    apply hopfElem_ext <;> dsimp [hopfAdd, hopfZero] <;> first | rfl | omega
  add_left_neg x := by
    apply hopfElem_ext <;> dsimp [hopfAdd, hopfNeg, hopfZero] <;> first | rfl | omega
  mul_assoc x y z := by
    apply hopfElem_ext <;> dsimp [hopfMul]
    · exact Int.mul_assoc _ _ _
    · simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]; omega
    · simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]; omega
    · simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]; omega
    · simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]; omega
    · simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]; omega
  one_mul x := by
    apply hopfElem_ext <;> dsimp [hopfMul, hopfOne] <;> simp
  mul_one x := by
    apply hopfElem_ext <;> dsimp [hopfMul, hopfOne] <;> simp
  left_distrib x y z := by
    apply hopfElem_ext <;> dsimp [hopfMul, hopfAdd] <;> simp only [Int.mul_add] <;> first | rfl | omega
  right_distrib x y z := by
    apply hopfElem_ext <;> dsimp [hopfMul, hopfAdd] <;> simp only [Int.add_mul] <;> first | rfl | omega
  Deg := hopfDeg
  deg_zero p := by
    match p with
    | 0 | 1 | 2 | 3 | 4 | 5 => simp [hopfDeg, hopfZero]
    | _ + 6 => rfl
  deg_one := by simp [hopfDeg, hopfOne]
  deg_add {p x y} hx hy := by
    match p with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [hopfDeg, hopfAdd] at hx hy ⊢
      omega
    | _ + 6 =>
      simp only [hopfDeg] at hx hy ⊢
      subst hx; subst hy
      apply hopfElem_ext <;> dsimp [hopfAdd, hopfZero]
  deg_neg {p x} hx := by
    match p with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [hopfDeg, hopfNeg] at hx ⊢
      omega
    | _ + 6 =>
      simp only [hopfDeg] at hx ⊢
      subst hx
      apply hopfElem_ext <;> dsimp [hopfNeg, hopfZero]
  deg_mul {p q x y} hx hy := by
    match p, q with
    | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5
    | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4
    | 2, 0 | 2, 1 | 2, 2 | 2, 3
    | 3, 0 | 3, 1 | 3, 2
    | 4, 0 | 4, 1
    | 5, 0 =>
      simp only [hopfDeg, hopfMul] at hx hy ⊢
      rcases hx with ⟨hx1, hx2, hx3, hx4, hx5⟩
      rcases hy with ⟨hy1, hy2, hy3, hy4, hy5⟩
      simp [hx1, hx2, hx3, hx4, hx5, hy1, hy2, hy3, hy4, hy5]
    | 1, 5 | 2, 4 | 2, 5 | 3, 3 | 3, 4 | 3, 5 | 4, 2 | 4, 3 | 4, 4 | 4, 5
    | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 5 =>
      simp only [hopfDeg] at hx hy ⊢
      rcases hx with ⟨hx1, hx2, hx3, hx4, hx5⟩
      rcases hy with ⟨hy1, hy2, hy3, hy4, hy5⟩
      apply hopfElem_ext <;> dsimp [hopfMul, hopfZero] <;>
        simp [hx1, hx2, hx3, hx4, hx5, hy1, hy2, hy3, hy4, hy5]
    | _ + 6, _ =>
      simp only [hopfDeg] at hx
      subst hx
      have hm : hopfMul hopfZero y = hopfZero := by
        apply hopfElem_ext <;> dsimp [hopfMul, hopfZero] <;> simp
      rw [hm]
      exact hopfDeg_zero _
    | 0, _ + 6 | 1, _ + 6 | 2, _ + 6 | 3, _ + 6 | 4, _ + 6 | 5, _ + 6 =>
      simp only [hopfDeg] at hy
      subst hy
      have hm : hopfMul x hopfZero = hopfZero := by
        apply hopfElem_ext <;> dsimp [hopfMul, hopfZero] <;> simp
      rw [hm]
      exact hopfDeg_zero _
  graded_comm {p q x y} hx hy := by
    have hcomm : hopfMul x y = hopfMul y x := by
      apply hopfElem_ext <;> dsimp [hopfMul]
      · exact Int.mul_comm _ _
      · rw [Int.mul_comm x.c0, Int.mul_comm x.c1]; omega
      · rw [Int.mul_comm x.c0, Int.mul_comm x.c2]; omega
      · rw [Int.mul_comm x.c0, Int.mul_comm x.c1, Int.mul_comm x.c2, Int.mul_comm x.c3]; omega
      · rw [Int.mul_comm x.c0, Int.mul_comm x.c2, Int.mul_comm x.c4]; omega
      · rw [Int.mul_comm x.c0, Int.mul_comm x.c1, Int.mul_comm x.c2,
          Int.mul_comm x.c3, Int.mul_comm x.c4, Int.mul_comm x.c5]; omega
    by_cases hodd : p % 2 = 1 ∧ q % 2 = 1
    · simp only [hodd, and_self, ↓reduceIte]
      have hzero : hopfMul x y = hopfZero := by
        match p, q with
        | 1, 1 | 1, 3 | 1, 5 | 3, 1 | 3, 3 | 3, 5 | 5, 1 | 5, 3 | 5, 5 =>
          simp only [hopfDeg] at hx hy
          rcases hx with ⟨hx1, hx2, hx3, hx4, hx5⟩
          rcases hy with ⟨hy1, hy2, hy3, hy4, hy5⟩
          apply hopfElem_ext <;> dsimp [hopfMul, hopfZero] <;>
            simp [hx1, hx2, hx3, hx4, hx5, hy1, hy2, hy3, hy4, hy5]
        | _ + 6, _ =>
          simp only [hopfDeg] at hx
          subst hx
          apply hopfElem_ext <;> dsimp [hopfMul, hopfZero] <;> simp
        | 0, _ | 2, _ | 4, _ | 1, 0 | 1, 2 | 1, 4 | 3, 0 | 3, 2 | 3, 4 | 5, 0 | 5, 2 | 5, 4 =>
          omega
        | 1, _ + 6 | 3, _ + 6 | 5, _ + 6 =>
          simp only [hopfDeg] at hy
          subst hy
          apply hopfElem_ext <;> dsimp [hopfMul, hopfZero] <;> simp
      rw [← hcomm, hzero]
      apply hopfElem_ext <;> dsimp [hopfNeg, hopfZero]
    · simp only [hodd, ↓reduceIte]
      exact hcomm
  odd_sq_zero {x} hx := by
    simp only [hopfDeg] at hx
    rcases hx with ⟨h0, h2, h3, h4, h5⟩
    apply hopfElem_ext <;> dsimp [hopfMul, hopfZero] <;> simp [h0, h2, h3, h4, h5]
  d := hopfD
  d_add x y := by
    apply hopfElem_ext <;> dsimp [hopfD, hopfAdd]
  d_sq x := by
    apply hopfElem_ext <;> dsimp [hopfD, hopfZero]
  deg_d {p x} hx := by
    match p with
    | 0 | 1 | 2 | 3 | 4 =>
      dsimp only [hopfDeg, hopfD] at hx ⊢
      rcases hx with ⟨h1, h2, h3, h4, h5⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | rfl | assumption
    | 5 =>
      simp only [hopfDeg] at hx ⊢
      rcases hx with ⟨_, h1, _, h3, _⟩
      apply hopfElem_ext <;> dsimp [hopfD, hopfZero] <;> first | rfl | omega
    | _ + 6 =>
      simp only [hopfDeg] at hx ⊢
      subst hx
      apply hopfElem_ext <;> dsimp [hopfD, hopfZero]
  d_mul {p x y} hx := by
    match p with
    | 0 | 2 | 4 =>
      simp only [hopfDeg] at hx
      rcases hx with ⟨h1, h2, h3, h4, h5⟩
      simp only [Nat.reduceMod, Nat.zero_ne_one, ↓reduceIte]
      apply hopfElem_ext <;> dsimp [hopfD, hopfMul, hopfAdd] <;>
        simp only [h1, h2, h3, h4, h5, Int.zero_mul, Int.mul_zero, Int.zero_add, Int.add_zero]
    | 1 | 3 | 5 =>
      simp only [hopfDeg] at hx
      rcases hx with ⟨h1, h2, h3, h4, h5⟩
      simp only [Nat.reduceMod, ↓reduceIte]
      apply hopfElem_ext <;> dsimp [hopfD, hopfMul, hopfAdd, hopfNeg] <;>
        simp only [h1, h2, h3, h4, h5, Int.zero_mul, Int.mul_zero, Int.zero_add, Int.add_zero] <;>
        omega
    | n + 6 =>
      simp only [hopfDeg] at hx
      subst hx
      by_cases hodd : ((n + 6) % 2 = 1)
      · simp only [hodd, ↓reduceIte]
        apply hopfElem_ext <;> dsimp [hopfD, hopfMul, hopfAdd, hopfNeg, hopfZero] <;> first | rfl | omega
      · simp only [hodd, ↓reduceIte]
        apply hopfElem_ext <;> dsimp [hopfD, hopfMul, hopfAdd, hopfZero] <;> first | rfl | omega
  iota := hopfIota
  iota_add x y := by
    apply hopfElem_ext <;> dsimp [hopfIota, hopfAdd]
  iota_sq x := by
    apply hopfElem_ext <;> dsimp [hopfIota, hopfZero]
  iota_deg0 {x} hx := by
    simp only [hopfDeg] at hx
    rcases hx with ⟨h1, _, h3, _, h5⟩
    apply hopfElem_ext <;> dsimp [hopfIota, hopfZero] <;> first | rfl | omega
  deg_iota {p x} hx := by
    match p with
    | 0 | 1 | 2 | 3 | 4 =>
      dsimp only [hopfDeg, hopfIota] at hx ⊢
      rcases hx with ⟨h1, h2, h3, h4, h5⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | rfl | assumption
    | _ + 5 =>
      simp only [hopfDeg] at hx
      subst hx
      have hi : hopfIota hopfZero = hopfZero := by
        apply hopfElem_ext <;> dsimp [hopfIota, hopfZero]
      rw [hi]
      exact hopfDeg_zero _
  iota_mul {p x y} hx := by
    match p with
    | 0 | 2 | 4 =>
      simp only [hopfDeg] at hx
      rcases hx with ⟨h1, h2, h3, h4, h5⟩
      simp only [Nat.reduceMod, Nat.zero_ne_one, ↓reduceIte]
      apply hopfElem_ext <;> dsimp [hopfIota, hopfMul, hopfAdd] <;>
        simp only [h1, h2, h3, h4, h5, Int.zero_mul, Int.mul_zero, Int.zero_add, Int.add_zero]
    | 1 | 3 | 5 =>
      simp only [hopfDeg] at hx
      rcases hx with ⟨h1, h2, h3, h4, h5⟩
      simp only [Nat.reduceMod, ↓reduceIte]
      apply hopfElem_ext <;> dsimp [hopfIota, hopfMul, hopfAdd, hopfNeg] <;>
        simp only [h1, h2, h3, h4, h5, Int.zero_mul, Int.mul_zero, Int.zero_add, Int.add_zero] <;>
        omega
    | n + 6 =>
      simp only [hopfDeg] at hx
      subst hx
      by_cases hodd : ((n + 6) % 2 = 1)
      · simp only [hodd, ↓reduceIte]
        apply hopfElem_ext <;> dsimp [hopfIota, hopfMul, hopfAdd, hopfNeg, hopfZero] <;> first | rfl | omega
      · simp only [hodd, ↓reduceIte]
        apply hopfElem_ext <;> dsimp [hopfIota, hopfMul, hopfAdd, hopfZero] <;> first | rfl | omega

private theorem hopf_isInv (x : HopfElem) : IsInv hopfDGA x := by
  unfold IsInv lie
  apply hopfElem_ext <;> dsimp [hopfDGA, hopfAdd, hopfD, hopfIota, hopfZero]

private def hopfConn : S1Connection hopfDGA where
  theta := hopfTheta
  deg_theta := by simp [hopfDGA, hopfDeg, hopfTheta]
  inv_theta := hopf_isInv hopfTheta
  iota_theta := by apply hopfElem_ext <;> dsimp [hopfDGA, hopfIota, hopfTheta, hopfOne]

end OMA.P_mo_327444

open OMA.P_mo_327444 in
theorem OMA.solution : type_of% @OMA.S_mo_327444.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro D
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨isBasic_zero D, isBasic_one D, fun x y hx hy => isBasic_add D hx hy,
        fun x hx => isBasic_neg D hx, fun hx _ hbx hby => isBasic_mul D hx hbx hby,
        fun x hx => isBasic_d D hx, ?_, ?_⟩
      · intro f1 f2 f3 hd1 hd2 hd3 hb1 hb2 hb3
        have hd2' : D.Deg 1 (D.d f2) := D.deg_d hd2
        have hd3' : D.Deg 1 (D.d f3) := D.deg_d hd3
        have hb2' : IsBasic D (D.d f2) := isBasic_d D hb2
        have hb3' : IsBasic D (D.d f3) := isBasic_d D hb3
        exact ⟨D.deg_mul hd1 (D.deg_mul hd2' hd3'),
          isBasic_mul D hd1 hb1 (isBasic_mul D hd2' hb2' hb3')⟩
      · intro f1 f2 f3 f4 hd1 hd2 hd3 hd4 hb1 hb2 hb3 hb4
        have hd2' : D.Deg 1 (D.d f2) := D.deg_d hd2
        have hd3' : D.Deg 1 (D.d f3) := D.deg_d hd3
        have hd4' : D.Deg 1 (D.d f4) := D.deg_d hd4
        have hb2' : IsBasic D (D.d f2) := isBasic_d D hb2
        have hb3' : IsBasic D (D.d f3) := isBasic_d D hb3
        have hb4' : IsBasic D (D.d f4) := isBasic_d D hb4
        exact ⟨D.deg_mul hd1 (D.deg_mul hd2' (D.deg_mul hd3' hd4')),
          isBasic_mul D hd1 hb1 (isBasic_mul D hd2' hb2' (isBasic_mul D hd3' hb3' hb4'))⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro a0 hd0 hi0
        refine ⟨D.deg_d hd0, isInv_d D hi0, ?_⟩
        unfold dEq1 dEq0
        rw [D.d_sq, iota_d_eq_neg_d_iota D hi0, D.iota_deg0 hd0, d_zero, neg_zero, neg_zero]
      · intro a1 hd1 hi1
        refine ⟨D.deg_d hd1, isInv_d D hi1, D.deg_neg (D.deg_iota hd1),
          isInv_neg D (isInv_iota D hi1), ?_⟩
        unfold dEq2 dEq1
        rw [D.d_sq, d_neg, iota_d_eq_neg_d_iota D hi1, sub_self]
      · intro a2 a0 hd2 hi2 hd0 hi0
        refine ⟨D.deg_d hd2, isInv_d D hi2,
          D.deg_add (D.deg_d hd0) (D.deg_neg (D.deg_iota hd2)),
          isInv_sub D (isInv_d D hi0) (isInv_iota D hi2), ?_⟩
        unfold dEq3 dEq2
        rw [D.d_sq]
        have hmid : sub D (D.d (sub D (D.d a0) (D.iota a2))) (D.iota (D.d a2)) = D.zero := by
          unfold sub
          rw [D.d_add, d_neg, D.d_sq, D.zero_add, d_iota_eq_neg_iota_d D hi2, neg_neg, add_right_neg]
        have hbot : D.neg (D.iota (sub D (D.d a0) (D.iota a2))) = D.zero := by
          rw [iota_sub, iota_d_eq_neg_d_iota D hi0, D.iota_deg0 hd0, d_zero, neg_zero,
            D.iota_sq, sub_self, neg_zero]
        rw [hmid, hbot]
    · refine ⟨?_, ?_⟩
      · intro a2 a0
        unfold dEq2
        constructor
        · intro h
          exact ⟨congrArg Prod.fst h, (sub_eq_zero_iff D _ _).mp (congrArg Prod.snd h)⟩
        · rintro ⟨h1, h2⟩
          rw [h1, h2, sub_self]
      · intro a3 a1 hi1
        unfold dEq3
        constructor
        · intro h
          exact ⟨congrArg Prod.fst h,
            (sub_eq_zero_iff D _ _).mp (congrArg (fun p => p.2.1) h),
            ⟨hi1, (neg_eq_zero_iff D _).mp (congrArg (fun p => p.2.2) h)⟩⟩
        · rintro ⟨h1, h2, h3⟩
          rw [h1, h2, sub_self, h3.2, neg_zero]
  · intro D C
    refine ⟨⟨curv_deg D C, curv_basic D C, D.d_sq C.theta⟩, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro a1 hd1 hi1
        exact ⟨hor_deg D C hd1, hor_basic D C hi1, cw1_comm D C hd1 hi1⟩
      · intro a2 a0 hd2 hi2 hd0 hi0
        have hb0 : IsBasic D a0 := ⟨hi0, D.iota_deg0 hd0⟩
        exact ⟨D.deg_add (hor_deg D C hd2) (D.deg_mul hd0 (curv_deg D C)),
          isBasic_add D (hor_basic D C hi2) (isBasic_mul D hd0 hb0 (curv_basic D C)),
          cw2_comm D C hd2 hi2 hd0 hi0⟩
      · intro a3 a1 hd3 hi3 hd1 hi1
        exact ⟨D.deg_add (hor_deg D C hd3) (D.deg_mul (hor_deg D C hd1) (curv_deg D C)),
          isBasic_add D (hor_basic D C hi3)
            (isBasic_mul D (hor_deg D C hd1) (hor_basic D C hi1) (curv_basic D C)),
          cw3_comm D C hd3 hi3 hd1 hi1⟩
    · intro β hβ
      refine ⟨?_, ?_⟩
      · unfold cw2
        rw [hor_of_hor D C hβ.2, zero_mul, add_zero]
      · unfold cw3
        rw [hor_of_hor D C hβ.2, hor_of_hor D C (iota_zero D), zero_mul, add_zero]
    · exact ⟨fun _ _ hd0 hi0 hcl => homotopy_deg2 D C hd0 hi0 hcl,
        fun _ _ hd1 hi1 hcl => homotopy_deg3 D C hd1 hi1 hcl⟩
  · refine ⟨hopfDGA, hopfConn, ?_⟩
    refine ⟨?_, curv_deg hopfDGA hopfConn, curv_basic hopfDGA hopfConn, hopfDGA.d_sq hopfTheta,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h
      have hc2 := congrArg HopfElem.c2 h
      dsimp [hopfDGA, hopfConn, hopfD, hopfTheta, hopfZero] at hc2
      omega
    · rintro ⟨β, hβ_deg, hβ_bas, hβ_d⟩
      have hβ_hor := congrArg HopfElem.c0 hβ_bas.2
      dsimp [hopfDGA, hopfIota, hopfZero] at hβ_hor
      have hc2 := congrArg HopfElem.c2 hβ_d
      dsimp [hopfDGA, hopfConn, hopfD, hopfTheta] at hc2
      omega
    · rintro ⟨f1, f2, f3, _, hf2, _, _, _, _, heq⟩
      have hdf2 : hopfDGA.d f2 = hopfDGA.zero := by
        simp only [hopfDGA, hopfDeg] at hf2
        apply hopfElem_ext <;> dsimp [hopfDGA, hopfD, hopfZero] <;> first | rfl | omega
      rw [hdf2, zero_mul, mul_zero] at heq
      have hc2 := congrArg HopfElem.c2 heq
      dsimp [hopfDGA, hopfConn, hopfD, hopfTheta, hopfZero] at hc2
      omega
    · unfold dEq2 sub
      apply Prod.ext <;> apply hopfElem_ext <;>
        dsimp [hopfDGA, hopfConn, hopfD, hopfIota, hopfAdd, hopfNeg, hopfTheta, hopfZero]
    · unfold dEq2 sub
      apply Prod.ext <;> apply hopfElem_ext <;>
        dsimp [hopfDGA, hopfD, hopfIota, hopfAdd, hopfNeg, hopfOne, hopfZero]
    · refine ⟨hopfTheta, hopfConn.deg_theta, hopfConn.inv_theta, ?_, ?_⟩
      · unfold sub dEq1
        apply hopfElem_ext <;>
          dsimp [hopfDGA, hopfConn, hopfD, hopfAdd, hopfNeg, hopfTheta, hopfZero]
      · unfold sub dEq1
        apply hopfElem_ext <;>
          dsimp [hopfDGA, hopfIota, hopfAdd, hopfNeg, hopfTheta, hopfOne, hopfZero]
    · rintro ⟨b1, _, _, hb1⟩
      have h1 := congrArg (fun p => p.1.c2) hb1
      have h2 := congrArg (fun p => p.2.c0) hb1
      dsimp [dEq1, hopfDGA, hopfConn, hopfD, hopfIota, hopfNeg, hopfTheta, hopfZero] at h1 h2
      omega
    · intro a3 a1 hd3 hd1 hcl
      have ha3_zero : a3 = hopfZero := by
        have hc4 := congrArg (fun p => p.1.c4) hcl
        dsimp [dEq3, hopfDGA, hopfD, hopfZero] at hc4
        simp only [hopfDGA, hopfDeg] at hd3
        apply hopfElem_ext <;> dsimp [hopfZero] <;> first | rfl | omega
      have ha1_zero : a1 = hopfZero := by
        have hc0 := congrArg (fun p => p.2.2.c0) hcl
        dsimp [dEq3, hopfDGA, hopfIota, hopfNeg, hopfZero] at hc0
        simp only [hopfDGA, hopfDeg] at hd1
        apply hopfElem_ext <;> dsimp [hopfZero] <;> first | rfl | omega
      refine ⟨hopfZero, hopfZero, hopfDGA.deg_zero 2, hopf_isInv hopfZero,
        hopfDGA.deg_zero 0, hopf_isInv hopfZero, ?_⟩
      rw [ha3_zero, ha1_zero]
      unfold dEq2 sub
      apply Prod.ext <;> apply hopfElem_ext <;>
        dsimp [hopfDGA, hopfD, hopfIota, hopfAdd, hopfNeg, hopfZero]
