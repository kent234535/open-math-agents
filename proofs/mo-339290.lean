import OMAStatements.S_mo_339290

namespace OMA.S_mo_339290

/-! ### Helper Lemmas for `AssocAlg` Additive & Ring Arithmetic -/

private theorem alg_add_zero (R : AssocAlg) (x : R.A) : R.add x R.zero = x := by
  rw [R.add_comm, R.zero_add]

private theorem alg_neg_add (R : AssocAlg) (x : R.A) : R.add (R.neg x) x = R.zero := by
  rw [R.add_comm, R.add_neg]

private theorem alg_neg_unique (R : AssocAlg) {x y : R.A} (h : R.add x y = R.zero) :
    x = R.neg y := by
  calc
    x = R.add x R.zero := (alg_add_zero R x).symm
    _ = R.add x (R.add y (R.neg y)) := by rw [R.add_neg]
    _ = R.add (R.add x y) (R.neg y) := (R.add_assoc x y (R.neg y)).symm
    _ = R.add R.zero (R.neg y) := by rw [h]
    _ = R.neg y := R.zero_add (R.neg y)

private theorem alg_neg_zero (R : AssocAlg) : R.neg R.zero = R.zero :=
  (alg_neg_unique R (R.zero_add R.zero)).symm

private theorem alg_neg_neg (R : AssocAlg) (x : R.A) : R.neg (R.neg x) = x :=
  (alg_neg_unique R (R.add_neg x)).symm

private theorem alg_neg_add_dist (R : AssocAlg) (x y : R.A) :
    R.neg (R.add x y) = R.add (R.neg x) (R.neg y) := by
  symm
  apply alg_neg_unique R
  calc
    R.add (R.add (R.neg x) (R.neg y)) (R.add x y)
      = R.add (R.neg x) (R.add (R.neg y) (R.add x y)) := R.add_assoc _ _ _
    _ = R.add (R.neg x) (R.add (R.neg y) (R.add y x)) := by rw [R.add_comm x y]
    _ = R.add (R.neg x) (R.add (R.add (R.neg y) y) x) := by rw [← R.add_assoc (R.neg y) y x]
    _ = R.add (R.neg x) (R.add R.zero x) := by rw [alg_neg_add]
    _ = R.add (R.neg x) x := by rw [R.zero_add]
    _ = R.zero := alg_neg_add R x

private theorem alg_zero_mul (R : AssocAlg) (x : R.A) : R.mul R.zero x = R.zero := by
  have h : R.add (R.mul R.zero x) (R.mul R.zero x) = R.mul R.zero x := by
    rw [← R.right_distrib, R.zero_add]
  have h2 : R.add (R.add (R.mul R.zero x) (R.mul R.zero x)) (R.neg (R.mul R.zero x)) =
            R.add (R.mul R.zero x) (R.neg (R.mul R.zero x)) :=
    congrArg (fun u => R.add u (R.neg (R.mul R.zero x))) h
  rw [R.add_assoc, R.add_neg, alg_add_zero] at h2
  exact h2

private theorem alg_mul_zero (R : AssocAlg) (x : R.A) : R.mul x R.zero = R.zero := by
  have h : R.add (R.mul x R.zero) (R.mul x R.zero) = R.mul x R.zero := by
    rw [← R.left_distrib, R.zero_add]
  have h2 : R.add (R.add (R.mul x R.zero) (R.mul x R.zero)) (R.neg (R.mul x R.zero)) =
            R.add (R.mul x R.zero) (R.neg (R.mul x R.zero)) :=
    congrArg (fun u => R.add u (R.neg (R.mul x R.zero))) h
  rw [R.add_assoc, R.add_neg, alg_add_zero] at h2
  exact h2

private theorem alg_mul_neg (R : AssocAlg) (x y : R.A) :
    R.mul x (R.neg y) = R.neg (R.mul x y) := by
  apply alg_neg_unique R
  rw [← R.left_distrib, alg_neg_add, alg_mul_zero]

private theorem alg_neg_mul (R : AssocAlg) (x y : R.A) :
    R.mul (R.neg x) y = R.neg (R.mul x y) := by
  apply alg_neg_unique R
  rw [← R.right_distrib, alg_neg_add, alg_zero_mul]

private theorem alg_eq_of_sub_eq_zero (R : AssocAlg) {x y : R.A}
    (h : R.sub x y = R.zero) : x = y := by
  calc
    x = R.add x R.zero := (alg_add_zero R x).symm
    _ = R.add x (R.add (R.neg y) y) := by rw [alg_neg_add]
    _ = R.add (R.add x (R.neg y)) y := (R.add_assoc x (R.neg y) y).symm
    _ = R.add R.zero y := by dsimp only [AssocAlg.sub] at h; rw [h]
    _ = y := R.zero_add y

private theorem alg_sub_self (R : AssocAlg) (x : R.A) : R.sub x x = R.zero :=
  R.add_neg x

private theorem alg_swap2 (R : AssocAlg) (a b c d : R.A) :
    R.add (R.add a b) (R.add c d) = R.add (R.add a c) (R.add b d) := by
  rw [R.add_assoc a b (R.add c d), ← R.add_assoc b c d, R.add_comm b c,
      R.add_assoc c b d, ← R.add_assoc a c (R.add b d)]

private theorem alg_chain (R : AssocAlg) (a b c : R.A) :
    R.add (R.add a (R.neg b)) (R.add b (R.neg c)) = R.add a (R.neg c) := by
  rw [R.add_assoc a (R.neg b), ← R.add_assoc (R.neg b) b, alg_neg_add, R.zero_add]

private theorem alg_der_eq (R : AssocAlg) {f : Cochain1 R} (hf : IsCocycle1 R f)
    (x y : R.A) : f.toFun (R.mul x y) = R.add (R.mul x (f.toFun y)) (R.mul (f.toFun x) y) := by
  have h := hf x y
  dsimp only [delta1Fn, AssocAlg.sub] at h
  have h2 : R.add (R.add (R.mul x (f.toFun y)) (R.mul (f.toFun x) y))
                  (R.neg (f.toFun (R.mul x y))) = R.zero := by
    rw [R.add_assoc (R.mul x (f.toFun y)), R.add_comm (R.mul (f.toFun x) y),
        ← R.add_assoc (R.mul x (f.toFun y))]
    exact h
  exact (alg_eq_of_sub_eq_zero R h2).symm

private theorem alg_isCocycle1_of_leibniz (R : AssocAlg) (f : R.A → R.A)
    (h : ∀ x y : R.A, f (R.mul x y) = R.add (R.mul x (f y)) (R.mul (f x) y)) (x y : R.A) :
    R.add (R.sub (R.mul x (f y)) (f (R.mul x y))) (R.mul (f x) y) = R.zero := by
  dsimp only [AssocAlg.sub]
  rw [h x y, alg_neg_add_dist]
  rw [R.add_assoc (R.mul x (f y)), R.add_assoc (R.neg (R.mul x (f y))),
      alg_neg_add, alg_add_zero, R.add_neg]

private theorem alg_center_comm (R : AssocAlg) {z : R.A} (hz : IsCocycle0 R z) (x : R.A) :
    R.mul z x = R.mul x z :=
  alg_eq_of_sub_eq_zero R (hz x)

private theorem alg_cancel6 (R : AssocAlg) (a b c d e g : R.A) :
    R.add
      (R.add
        (R.add
          (R.add (R.add a (R.neg b)) c)
          (R.add (R.add (R.neg a) d) (R.neg e)))
        (R.add (R.add b (R.neg d)) g))
      (R.add (R.add (R.neg c) e) (R.neg g)) = R.zero := by
  have p1 : R.add (R.add (R.add a (R.neg b)) c) (R.add (R.add (R.neg a) d) (R.neg e)) =
            R.add (R.add (R.neg b) d) (R.add c (R.neg e)) := by
    rw [alg_swap2 R (R.add a (R.neg b)) c (R.add (R.neg a) d) (R.neg e)]
    have ha : R.add (R.add a (R.neg b)) (R.add (R.neg a) d) = R.add (R.neg b) d := by
      rw [R.add_comm a (R.neg b), R.add_assoc (R.neg b) a, ← R.add_assoc a (R.neg a),
          R.add_neg, R.zero_add]
    rw [ha]
  have p2 : R.add (R.add (R.neg b) d) (R.add b (R.neg d)) = R.zero := by
    rw [alg_swap2 R (R.neg b) d b (R.neg d), alg_neg_add, R.add_neg, R.zero_add]
  have p3 : R.add (R.add c (R.neg e)) (R.add (R.neg c) e) = R.zero := by
    rw [alg_swap2 R c (R.neg e) (R.neg c) e, R.add_neg, alg_neg_add, R.zero_add]
  rw [p1, alg_swap2 R (R.add (R.neg b) d) (R.add c (R.neg e)) (R.add b (R.neg d)) g,
      p2, R.zero_add,
      alg_swap2 R (R.add c (R.neg e)) g (R.add (R.neg c) e) (R.neg g),
      p3, R.add_neg, R.zero_add]

private theorem alg_cancel_sum3 (R : AssocAlg) (a b c d e f : R.A) :
    R.add (R.add (R.add (R.add a (R.neg b)) (R.add c (R.neg d)))
                 (R.add (R.add d (R.neg e)) (R.add b (R.neg f))))
          (R.add (R.add f (R.neg c)) (R.add e (R.neg a))) = R.zero := by
  have step1 : R.add (R.add (R.add a (R.neg b)) (R.add c (R.neg d)))
                     (R.add (R.add d (R.neg e)) (R.add b (R.neg f))) =
               R.add (R.add a (R.neg f)) (R.add c (R.neg e)) := by
    rw [R.add_comm (R.add d (R.neg e)) (R.add b (R.neg f)),
        alg_swap2 R (R.add a (R.neg b)) (R.add c (R.neg d)) (R.add b (R.neg f)) (R.add d (R.neg e)),
        alg_chain R a b f, alg_chain R c d e]
  rw [step1, R.add_comm (R.add f (R.neg c)) (R.add e (R.neg a)),
      alg_swap2 R (R.add a (R.neg f)) (R.add c (R.neg e)) (R.add e (R.neg a)) (R.add f (R.neg c))]
  have hL : R.add (R.add a (R.neg f)) (R.add e (R.neg a)) = R.add e (R.neg f) := by
    rw [R.add_comm (R.add a (R.neg f)) (R.add e (R.neg a)), alg_chain R e a f]
  have hR : R.add (R.add c (R.neg e)) (R.add f (R.neg c)) = R.add f (R.neg e) := by
    rw [R.add_comm (R.add c (R.neg e)) (R.add f (R.neg c)), alg_chain R f c e]
  rw [hL, hR, alg_chain R e f e, R.add_neg]

/-! ### Part 1: Hochschild Cochain Complex & Multiplication-Bracket Identity -/

private theorem part1_hochschild (R : AssocAlg) :
    (∀ a : R.A, ∀ x y : R.A,
      R.add (R.sub (R.mul x (delta0Fn R a y)) (delta0Fn R a (R.mul x y)))
            (R.mul (delta0Fn R a x) y) = R.zero) ∧
    (∀ f : Cochain1 R, ∀ x y z : R.A,
      R.sub
        (R.add (R.sub (R.mul x (delta1Fn R f y z)) (delta1Fn R f (R.mul x y) z))
               (delta1Fn R f x (R.mul y z)))
        (R.mul (delta1Fn R f x y) z) = R.zero) ∧
    (∀ f : Cochain1 R, ∀ x y : R.A,
      delta1Fn R f x y = R.neg (gBracket12Fn R f (multCochain R) x y)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a x y
    apply alg_isCocycle1_of_leibniz R (delta0Fn R a)
    intro u v
    dsimp only [delta0Fn, AssocAlg.sub]
    rw [R.left_distrib, R.right_distrib, alg_mul_neg, alg_neg_mul,
        ← R.mul_assoc, ← R.mul_assoc, ← R.mul_assoc]
    rw [R.add_comm (R.add (R.mul (R.mul u a) v) (R.neg (R.mul (R.mul u v) a))),
        alg_chain R (R.mul (R.mul a u) v) (R.mul (R.mul u a) v) (R.mul (R.mul u v) a)]
  · intro f x y z
    dsimp only [delta1Fn, AssocAlg.sub]
    rw [R.left_distrib, R.left_distrib, alg_mul_neg,
        R.right_distrib, R.right_distrib, alg_neg_mul,
        alg_neg_add_dist, alg_neg_add_dist, alg_neg_neg,
        alg_neg_add_dist, alg_neg_add_dist, alg_neg_neg,
        ← R.mul_assoc x y (f.toFun z), ← R.mul_assoc x (f.toFun y) z,
        ← R.mul_assoc x y z, ← R.mul_assoc (f.toFun x) y z]
    exact alg_cancel6 R
      (R.mul (R.mul x y) (f.toFun z))
      (R.mul x (f.toFun (R.mul y z)))
      (R.mul (R.mul x (f.toFun y)) z)
      (f.toFun (R.mul (R.mul x y) z))
      (R.mul (f.toFun (R.mul x y)) z)
      (R.mul (R.mul (f.toFun x) y) z)
  · intro f x y
    dsimp only [delta1Fn, gBracket12Fn, multCochain, AssocAlg.sub]
    rw [alg_neg_add_dist, alg_neg_add_dist, alg_neg_neg, alg_neg_neg,
        R.add_comm (R.add (R.neg (f.toFun (R.mul x y))) (R.mul (f.toFun x) y)),
        ← R.add_assoc]

/-! ### Part 2: Derived-Hom `Hom_{A^e}(A, A) ≃ HH^0(A, A)` -/

private theorem bimodEnd_ext {R : AssocAlg} {φ ψ : BimodEnd R}
    (h : ∀ x : R.A, φ.toFun x = ψ.toFun x) : φ = ψ := by
  cases φ
  cases ψ
  have hf : _ = _ := funext h
  cases hf
  rfl

private def bimodEndEquivCenter (R : AssocAlg) :
    BimodEnd R ≃ { z : R.A // IsCocycle0 R z } where
  toFun φ := ⟨φ.toFun R.one, fun x => by
    dsimp only [delta0Fn]
    have hl : φ.toFun x = R.mul x (φ.toFun R.one) := by
      rw [← R.mul_one x, φ.map_left, R.mul_one]
    have hr : φ.toFun x = R.mul (φ.toFun R.one) x := by
      rw [← R.one_mul x, φ.map_right, R.one_mul]
    rw [← hr, ← hl, alg_sub_self]⟩
  invFun z := {
    toFun := fun x => R.mul z.val x
    map_left := fun a x => by
      rw [← R.mul_assoc, alg_center_comm R z.property a, R.mul_assoc]
    map_right := fun x b => (R.mul_assoc z.val x b).symm
  }
  left_inv φ := by
    apply bimodEnd_ext
    intro x
    dsimp only
    rw [← φ.map_right, R.one_mul]
  right_inv z := by
    apply Subtype.ext
    dsimp only
    exact R.mul_one z.val

private theorem part2_derived_hom (R : AssocAlg) :
    (∃ e : BimodEnd R ≃ { z : R.A // IsCocycle0 R z },
      (∀ φ : BimodEnd R, (e φ).val = φ.toFun R.one) ∧
      (∀ z : { z : R.A // IsCocycle0 R z }, ∀ x : R.A,
        (e.symm z).toFun x = R.mul z.val x)) ∧
    (∀ φ ψ : BimodEnd R, compBimodEnd φ ψ = compBimodEnd ψ φ) := by
  refine ⟨⟨bimodEndEquivCenter R, fun _ => rfl, fun _ _ => rfl⟩, ?_⟩
  intro φ ψ
  apply bimodEnd_ext
  intro x
  dsimp only [compBimodEnd]
  have h1 : ψ.toFun x = R.mul (ψ.toFun R.one) x := by
    rw [← R.one_mul x, ψ.map_right, R.one_mul]
  have h2 : φ.toFun x = R.mul x (φ.toFun R.one) := by
    rw [← R.mul_one x, φ.map_left, R.mul_one]
  calc
    φ.toFun (ψ.toFun x) = φ.toFun (R.mul (ψ.toFun R.one) x) := by rw [h1]
    _ = R.mul (ψ.toFun R.one) (φ.toFun x) := φ.map_left _ _
    _ = R.mul (ψ.toFun R.one) (R.mul x (φ.toFun R.one)) := by rw [h2]
    _ = R.mul (R.mul (ψ.toFun R.one) x) (φ.toFun R.one) := (R.mul_assoc _ _ _).symm
    _ = R.mul (ψ.toFun x) (φ.toFun R.one) := by rw [← h1]
    _ = ψ.toFun (R.mul x (φ.toFun R.one)) := (ψ.map_right _ _).symm
    _ = ψ.toFun (φ.toFun x) := by rw [← h2]

/-! ### Part 3: Gerstenhaber Bracket Lie Algebra & Cohomology Descent -/

private theorem part3_gerstenhaber (R : AssocAlg) :
    (∀ f : Cochain1 R, IsCocycle1 R f → ∀ z : R.A, IsCocycle0 R z →
      IsCocycle0 R (f.toFun z)) ∧
    (∀ a z : R.A, IsCocycle0 R z → delta0Fn R a z = R.zero) ∧
    (∀ f g : Cochain1 R, IsCocycle1 R f → IsCocycle1 R g →
      ∀ x y : R.A,
        R.add (R.sub (R.mul x (gBracket11Fn R f g y)) (gBracket11Fn R f g (R.mul x y)))
              (R.mul (gBracket11Fn R f g x) y) = R.zero) ∧
    (∀ f : Cochain1 R, IsCocycle1 R f → ∀ a x : R.A,
      R.sub (f.toFun (delta0Fn R a x)) (delta0Fn R a (f.toFun x)) =
        delta0Fn R (f.toFun a) x) ∧
    (∀ f g : Cochain1 R, ∀ x : R.A,
      R.add (gBracket11Fn R f g x) (gBracket11Fn R g f x) = R.zero) ∧
    (∀ f g h : Cochain1 R, ∀ x : R.A,
      R.add
        (R.add
          (R.sub (f.toFun (gBracket11Fn R g h x)) (gBracket11Fn R g h (f.toFun x)))
          (R.sub (g.toFun (gBracket11Fn R h f x)) (gBracket11Fn R h f (g.toFun x))))
        (R.sub (h.toFun (gBracket11Fn R f g x)) (gBracket11Fn R f g (h.toFun x))) = R.zero) ∧
    (∀ f : Cochain1 R, IsCocycle1 R f → ∀ μ : Cochain2 R, IsCocycle2 R μ →
      ∀ x y z : R.A,
        R.sub
          (R.add (R.sub (R.mul x (gBracket12Fn R f μ y z))
                        (gBracket12Fn R f μ (R.mul x y) z))
                 (gBracket12Fn R f μ x (R.mul y z)))
          (R.mul (gBracket12Fn R f μ x y) z) = R.zero) ∧
    (∀ f g : Cochain1 R, IsCocycle1 R f → ∀ x y : R.A,
      R.sub (R.sub (f.toFun (delta1Fn R g x y)) (delta1Fn R g (f.toFun x) y))
            (delta1Fn R g x (f.toFun y)) =
        R.add (R.sub (R.mul x (gBracket11Fn R f g y)) (gBracket11Fn R f g (R.mul x y)))
              (R.mul (gBracket11Fn R f g x) y)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 3.1: Der preserves Center
    intro f hf z hz x
    dsimp only [delta0Fn]
    have h1 : f.toFun (R.mul z x) = f.toFun (R.mul x z) :=
      congrArg f.toFun (alg_center_comm R hz x)
    rw [alg_der_eq R hf z x, alg_der_eq R hf x z,
        alg_center_comm R hz (f.toFun x)] at h1
    have h2 : R.mul (f.toFun z) x = R.mul x (f.toFun z) := by
      have hsub : R.add (R.add (R.mul (f.toFun x) z) (R.mul (f.toFun z) x))
                        (R.neg (R.mul (f.toFun x) z)) =
                  R.add (R.add (R.mul x (f.toFun z)) (R.mul (f.toFun x) z))
                        (R.neg (R.mul (f.toFun x) z)) :=
        congrArg (fun u => R.add u (R.neg (R.mul (f.toFun x) z))) h1
      rw [R.add_comm (R.mul (f.toFun x) z) (R.mul (f.toFun z) x),
          R.add_assoc, R.add_neg, alg_add_zero,
          R.add_assoc, R.add_neg, alg_add_zero] at hsub
      exact hsub
    rw [h2, alg_sub_self]
  · -- 3.2: InnDer vanishes on Center
    intro a z hz
    dsimp only [delta0Fn]
    rw [alg_center_comm R hz a, alg_sub_self]
  · -- 3.3: [f, g]_G preserves Der
    intro f g hf hg x y
    apply alg_isCocycle1_of_leibniz R (gBracket11Fn R f g)
    intro u v
    dsimp only [gBracket11Fn, AssocAlg.sub]
    rw [alg_der_eq R hg u v, f.map_add, alg_der_eq R hf u (g.toFun v), alg_der_eq R hf (g.toFun u) v,
        alg_der_eq R hf u v, g.map_add, alg_der_eq R hg u (f.toFun v), alg_der_eq R hg (f.toFun u) v,
        R.left_distrib, R.right_distrib, alg_mul_neg, alg_neg_mul,
        alg_neg_add_dist, alg_neg_add_dist, alg_neg_add_dist]
    have hcancel : ∀ a b c d e k : R.A,
        R.add (R.add (R.add a b) (R.add c d))
              (R.add (R.add (R.neg e) (R.neg c)) (R.add (R.neg b) (R.neg k))) =
        R.add (R.add a (R.neg e)) (R.add d (R.neg k)) := by
      intro a b c d e k
      rw [alg_swap2 R (R.add a b) (R.add c d) (R.add (R.neg e) (R.neg c)) (R.add (R.neg b) (R.neg k)),
          alg_swap2 R a b (R.neg e) (R.neg c),
          alg_swap2 R c d (R.neg b) (R.neg k),
          alg_swap2 R (R.add a (R.neg e)) (R.add b (R.neg c)) (R.add c (R.neg b)) (R.add d (R.neg k))]
      rw [R.add_comm (R.add b (R.neg c)) (R.add d (R.neg k)),
          alg_swap2 R (R.add a (R.neg e)) (R.add c (R.neg b)) (R.add d (R.neg k)) (R.add b (R.neg c))]
      have hbc : R.add (R.add c (R.neg b)) (R.add b (R.neg c)) = R.zero := by
        rw [alg_chain R c b c, R.add_neg]
      rw [hbc, alg_add_zero]
    exact hcancel
      (R.mul u (f.toFun (g.toFun v))) (R.mul (f.toFun u) (g.toFun v))
      (R.mul (g.toFun u) (f.toFun v)) (R.mul (f.toFun (g.toFun u)) v)
      (R.mul u (g.toFun (f.toFun v))) (R.mul (g.toFun (f.toFun u)) v)
  · -- 3.4: [f, δ^0 a]_G = δ^0 (f a)
    intro f hf a x
    dsimp only [delta0Fn, AssocAlg.sub]
    rw [f.map_add, f.map_neg, alg_der_eq R hf a x, alg_der_eq R hf x a,
        alg_neg_add_dist, alg_neg_add_dist, alg_neg_neg]
    have h4 : ∀ p q r s : R.A,
        R.add (R.add (R.add p q) (R.add (R.neg r) (R.neg s)))
              (R.add (R.neg p) s) = R.add q (R.neg r) := by
      intro p q r s
      rw [R.add_comm (R.neg p) s,
          alg_swap2 R (R.add p q) (R.add (R.neg r) (R.neg s)) s (R.neg p)]
      have hL : R.add (R.add p q) s = R.add q (R.add p s) := by
        rw [R.add_comm p q, R.add_assoc]
      have hR : R.add (R.add (R.neg r) (R.neg s)) (R.neg p) =
                R.add (R.neg r) (R.add (R.neg s) (R.neg p)) := R.add_assoc _ _ _
      rw [hL, hR, alg_swap2 R q (R.add p s) (R.neg r) (R.add (R.neg s) (R.neg p))]
      have hps : R.add (R.add p s) (R.add (R.neg s) (R.neg p)) = R.zero := by
        rw [R.add_comm (R.neg s) (R.neg p), alg_swap2 R p s (R.neg p) (R.neg s),
            R.add_neg, R.add_neg, R.zero_add]
      rw [hps, alg_add_zero]
    exact h4 (R.mul a (f.toFun x)) (R.mul (f.toFun a) x)
             (R.mul x (f.toFun a)) (R.mul (f.toFun x) a)
  · -- 3.5: Antisymmetry of [f, g]_G
    intro f g x
    dsimp only [gBracket11Fn, AssocAlg.sub]
    rw [alg_swap2 R (f.toFun (g.toFun x)) (R.neg (g.toFun (f.toFun x)))
                    (g.toFun (f.toFun x)) (R.neg (f.toFun (g.toFun x))),
        R.add_comm (f.toFun (g.toFun x)) (g.toFun (f.toFun x)),
        alg_swap2 R (g.toFun (f.toFun x)) (f.toFun (g.toFun x))
                    (R.neg (g.toFun (f.toFun x))) (R.neg (f.toFun (g.toFun x))),
        R.add_neg, R.add_neg, R.zero_add]
  · -- 3.6: Jacobi identity of [f, g]_G
    intro f g h x
    have expB : ∀ u v w : Cochain1 R,
        R.sub (u.toFun (gBracket11Fn R v w x)) (gBracket11Fn R v w (u.toFun x)) =
          R.add (R.add (u.toFun (v.toFun (w.toFun x))) (R.neg (u.toFun (w.toFun (v.toFun x)))))
                (R.add (w.toFun (v.toFun (u.toFun x))) (R.neg (v.toFun (w.toFun (u.toFun x))))) := by
      intro u v w
      dsimp only [gBracket11Fn, AssocAlg.sub]
      rw [u.map_add, u.map_neg, alg_neg_add_dist, alg_neg_neg,
          R.add_comm (R.neg (v.toFun (w.toFun (u.toFun x))))]
    rw [expB f g h, expB g h f, expB h f g]
    exact alg_cancel_sum3 R
      (f.toFun (g.toFun (h.toFun x))) (f.toFun (h.toFun (g.toFun x)))
      (h.toFun (g.toFun (f.toFun x))) (g.toFun (h.toFun (f.toFun x)))
      (g.toFun (f.toFun (h.toFun x))) (h.toFun (f.toFun (g.toFun x)))
  · -- 3.7: [f, μ]_G preserves ker δ^2
    intro f hf μ hμ x y z
    have hf0 : f.toFun (delta2Fn R μ x y z) = R.zero := by
      rw [hμ x y z, f.map_zero]
    have hfx : delta2Fn R μ (f.toFun x) y z = R.zero := hμ (f.toFun x) y z
    have hfy : delta2Fn R μ x (f.toFun y) z = R.zero := hμ x (f.toFun y) z
    have hfz : delta2Fn R μ x y (f.toFun z) = R.zero := hμ x y (f.toFun z)
    have hsum0 :
        R.add (R.add (R.add (f.toFun (delta2Fn R μ x y z)) (R.neg (delta2Fn R μ (f.toFun x) y z)))
                     (R.neg (delta2Fn R μ x (f.toFun y) z)))
              (R.neg (delta2Fn R μ x y (f.toFun z))) = R.zero := by
      rw [hf0, hfx, hfy, hfz, alg_neg_zero, R.zero_add, R.zero_add, R.zero_add]
    rw [← hsum0]
    -- Expand both sides and match all 14 terms pairwise via abelian group identities
    dsimp only [gBracket12Fn, delta2Fn, AssocAlg.sub]
    rw [alg_der_eq R hf x y, alg_der_eq R hf y z,
        μ.map_add_left, μ.map_add_right,
        f.map_add, f.map_neg, f.map_add, f.map_add, f.map_neg,
        alg_der_eq R hf x (μ.toFun y z), alg_der_eq R hf (μ.toFun x y) z,
        R.left_distrib, R.left_distrib, alg_mul_neg, alg_mul_neg,
        R.right_distrib, R.right_distrib, alg_neg_mul, alg_neg_mul,
]
    simp only [alg_neg_add_dist, alg_neg_neg]
    -- Abbreviate the 14 atomic terms
    generalize R.mul x (f.toFun (μ.toFun y z)) = a1
    generalize R.mul (f.toFun x) (μ.toFun y z) = a2
    generalize f.toFun (μ.toFun (R.mul x y) z) = a3
    generalize f.toFun (μ.toFun x (R.mul y z)) = a4
    generalize R.mul (μ.toFun x y) (f.toFun z) = a5
    generalize R.mul (f.toFun (μ.toFun x y)) z = a6
    generalize R.mul x (μ.toFun (f.toFun y) z) = b1
    generalize R.mul x (μ.toFun y (f.toFun z)) = b2
    generalize μ.toFun (R.mul x (f.toFun y)) z = b3
    generalize μ.toFun (R.mul (f.toFun x) y) z = b4
    generalize μ.toFun (R.mul x y) (f.toFun z) = b5
    generalize μ.toFun (f.toFun x) (R.mul y z) = b6
    generalize μ.toFun x (R.mul y (f.toFun z)) = b7
    generalize μ.toFun x (R.mul (f.toFun y) z) = b8
    generalize R.mul (μ.toFun (f.toFun x) y) z = b9
    generalize R.mul (μ.toFun x (f.toFun y)) z = b10
    have hcancel_mid : ∀ u v w t : R.A,
        R.add (R.add u v) (R.add (R.neg v) w) = R.add u w := by
      intro u v w _
      rw [R.add_assoc u v, ← R.add_assoc v (R.neg v) w, R.add_neg, R.zero_add]
    have hR :
        R.add
          (R.add
            (R.add
              (R.add (R.add (R.add (R.add a1 a2) (R.neg a3)) a4) (R.add (R.neg a5) (R.neg a6)))
              (R.add (R.add (R.add (R.neg a2) b4) (R.neg b6)) b9))
            (R.add (R.add (R.add (R.neg b1) b3) (R.neg b8)) b10))
          (R.add (R.add (R.add (R.neg b2) b5) (R.neg b7)) a5) =
        R.add
          (R.add
            (R.add (R.add (R.add a1 (R.neg a3)) a4) (R.neg a6))
            (R.add (R.add b4 (R.neg b6)) b9))
          (R.add
            (R.add (R.add (R.add (R.neg b1) b3) (R.neg b8)) b10)
            (R.add (R.add (R.neg b2) b5) (R.neg b7))) := by
      have h1 : R.add (R.add (R.add (R.add a1 a2) (R.neg a3)) a4) (R.add (R.neg a5) (R.neg a6)) =
                R.add (R.add (R.add (R.add (R.add a1 (R.neg a3)) a4) (R.neg a6)) (R.neg a5)) a2 := by
        rw [R.add_assoc a1 a2 (R.neg a3), R.add_comm a2 (R.neg a3), ← R.add_assoc a1 (R.neg a3) a2,
            R.add_assoc (R.add a1 (R.neg a3)) a2 a4, R.add_comm a2 a4, ← R.add_assoc (R.add a1 (R.neg a3)) a4 a2,
            R.add_comm (R.neg a5) (R.neg a6),
            alg_swap2 R (R.add (R.add a1 (R.neg a3)) a4) a2 (R.neg a6) (R.neg a5),
            R.add_comm a2 (R.neg a5), ← R.add_assoc]
      have h2 : R.add (R.add (R.add (R.neg a2) b4) (R.neg b6)) b9 =
                R.add (R.neg a2) (R.add (R.add b4 (R.neg b6)) b9) := by
        rw [R.add_assoc (R.neg a2) b4 (R.neg b6), R.add_assoc (R.neg a2)]
      rw [h1, h2, hcancel_mid _ a2 _ a2]
      have h3 : R.add (R.add (R.add (R.add (R.add a1 (R.neg a3)) a4) (R.neg a6)) (R.neg a5))
                      (R.add (R.add b4 (R.neg b6)) b9) =
                R.add (R.add (R.add (R.add (R.add a1 (R.neg a3)) a4) (R.neg a6))
                             (R.add (R.add b4 (R.neg b6)) b9)) (R.neg a5) := by
        rw [R.add_assoc (R.add (R.add (R.add a1 (R.neg a3)) a4) (R.neg a6)) (R.neg a5),
            R.add_comm (R.neg a5), ← R.add_assoc]
      rw [h3]
      let PQ := R.add (R.add (R.add (R.add a1 (R.neg a3)) a4) (R.neg a6)) (R.add (R.add b4 (R.neg b6)) b9)
      let B1 := R.add (R.add (R.add (R.neg b1) b3) (R.neg b8)) b10
      let B2 := R.add (R.add (R.neg b2) b5) (R.neg b7)
      change R.add (R.add (R.add PQ (R.neg a5)) B1) (R.add B2 a5) = R.add PQ (R.add B1 B2)
      rw [R.add_assoc PQ (R.neg a5) B1, R.add_comm (R.neg a5) B1, ← R.add_assoc PQ B1 (R.neg a5),
          R.add_assoc (R.add PQ B1) (R.neg a5) (R.add B2 a5),
          R.add_comm B2 a5, ← R.add_assoc (R.neg a5) a5 B2,
          alg_neg_add, R.zero_add, R.add_assoc PQ B1 B2]
    have hL :
        R.add
          (R.add
            (R.add
              (R.add (R.add a1 (R.neg b1)) (R.neg b2))
              (R.add (R.add (R.neg a3) (R.add b3 b4)) b5))
            (R.add (R.add a4 (R.neg b6)) (R.add (R.neg b7) (R.neg b8))))
          (R.add (R.add (R.neg a6) b9) b10) =
        R.add
          (R.add
            (R.add (R.add (R.add a1 (R.neg a3)) a4) (R.neg a6))
            (R.add (R.add b4 (R.neg b6)) b9))
          (R.add
            (R.add (R.add (R.add (R.neg b1) b3) (R.neg b8)) b10)
            (R.add (R.add (R.neg b2) b5) (R.neg b7))) := by
      have p12 : R.add (R.add (R.add a1 (R.neg b1)) (R.neg b2))
                       (R.add (R.add (R.neg a3) (R.add b3 b4)) b5) =
                 R.add (R.add (R.add a1 (R.neg a3)) b4)
                       (R.add (R.add (R.neg b1) b3) (R.add (R.neg b2) b5)) := by
        rw [alg_swap2 R (R.add a1 (R.neg b1)) (R.neg b2) (R.add (R.neg a3) (R.add b3 b4)) b5,
            alg_swap2 R a1 (R.neg b1) (R.neg a3) (R.add b3 b4),
            ← R.add_assoc (R.neg b1) b3 b4, R.add_comm (R.add (R.neg b1) b3) b4,
            ← R.add_assoc (R.add a1 (R.neg a3)) b4 (R.add (R.neg b1) b3),
            R.add_assoc (R.add (R.add a1 (R.neg a3)) b4)]
      have p34 : R.add (R.add (R.add a4 (R.neg b6)) (R.add (R.neg b7) (R.neg b8)))
                       (R.add (R.add (R.neg a6) b9) b10) =
                 R.add (R.add (R.add a4 (R.neg a6)) (R.add (R.neg b6) b9))
                       (R.add (R.add (R.neg b8) b10) (R.neg b7)) := by
        rw [alg_swap2 R (R.add a4 (R.neg b6)) (R.add (R.neg b7) (R.neg b8)) (R.add (R.neg a6) b9) b10,
            alg_swap2 R a4 (R.neg b6) (R.neg a6) b9,
            R.add_comm (R.neg b7) (R.neg b8), R.add_assoc (R.neg b8) (R.neg b7) b10,
            R.add_comm (R.neg b7) b10, ← R.add_assoc (R.neg b8) b10 (R.neg b7)]
      rw [R.add_assoc (R.add (R.add (R.add a1 (R.neg b1)) (R.neg b2))
                             (R.add (R.add (R.neg a3) (R.add b3 b4)) b5)),
          p12, p34,
          alg_swap2 R (R.add (R.add a1 (R.neg a3)) b4)
                      (R.add (R.add (R.neg b1) b3) (R.add (R.neg b2) b5))
                      (R.add (R.add a4 (R.neg a6)) (R.add (R.neg b6) b9))
                      (R.add (R.add (R.neg b8) b10) (R.neg b7))]
      apply congrArg₂ R.add
      · rw [alg_swap2 R (R.add a1 (R.neg a3)) b4 (R.add a4 (R.neg a6)) (R.add (R.neg b6) b9),
            ← R.add_assoc (R.add a1 (R.neg a3)) a4 (R.neg a6),
            ← R.add_assoc b4 (R.neg b6) b9]
      · rw [alg_swap2 R (R.add (R.neg b1) b3) (R.add (R.neg b2) b5) (R.add (R.neg b8) b10) (R.neg b7),
            ← R.add_assoc (R.add (R.neg b1) b3) (R.neg b8) b10]
    exact hL.trans hR.symm
  · -- 3.8: [f, δ^1 g]_G = δ^1 ([f, g]_G)
    intro f g hf x y
    dsimp only [delta1Fn, gBracket11Fn, AssocAlg.sub]
    rw [f.map_add, f.map_add, f.map_neg,
        alg_der_eq R hf x (g.toFun y), alg_der_eq R hf (g.toFun x) y,
        alg_der_eq R hf x y, g.map_add,
        R.left_distrib, R.right_distrib, alg_mul_neg, alg_neg_mul,
        alg_neg_add_dist, alg_neg_add_dist, alg_neg_add_dist, alg_neg_add_dist,
        alg_neg_add_dist, alg_neg_neg, alg_neg_neg]
    generalize R.mul x (f.toFun (g.toFun y)) = t1
    generalize R.mul (f.toFun x) (g.toFun y) = t2
    generalize f.toFun (g.toFun (R.mul x y)) = t3
    generalize R.mul (g.toFun x) (f.toFun y) = t4
    generalize R.mul (f.toFun (g.toFun x)) y = t5
    generalize g.toFun (R.mul (f.toFun x) y) = t6
    generalize R.mul (g.toFun (f.toFun x)) y = t7
    generalize R.mul x (g.toFun (f.toFun y)) = t8
    generalize g.toFun (R.mul x (f.toFun y)) = t9
    -- LHS has: ((((t1 + t2) + -t3) + (t4 + t5)) + ((-t2 + t6) + -t7)) + ((-t8 + t9) + -t4)
    -- RHS has: ((t1 + -t8) + (-t3 + (t9 + t6))) + (t5 + -t7)
    have hL1 : R.add (R.add (R.add (R.add t1 t2) (R.neg t3)) (R.add t4 t5))
                     (R.add (R.add (R.neg t2) t6) (R.neg t7)) =
               R.add (R.add (R.add t1 (R.neg t3)) t6) (R.add t4 (R.add t5 (R.neg t7))) := by
      rw [alg_swap2 R (R.add (R.add t1 t2) (R.neg t3)) (R.add t4 t5)
                      (R.add (R.neg t2) t6) (R.neg t7)]
      have hA : R.add (R.add (R.add t1 t2) (R.neg t3)) (R.add (R.neg t2) t6) =
                R.add (R.add t1 (R.neg t3)) t6 := by
        rw [R.add_assoc t1 t2 (R.neg t3), R.add_comm t2 (R.neg t3), ← R.add_assoc t1 (R.neg t3) t2,
            R.add_assoc (R.add t1 (R.neg t3)) t2, ← R.add_assoc t2 (R.neg t2) t6,
            R.add_neg, R.zero_add]
      rw [hA, R.add_assoc t4 t5 (R.neg t7)]
    rw [hL1, alg_swap2 R (R.add (R.add t1 (R.neg t3)) t6) (R.add t4 (R.add t5 (R.neg t7)))
                         (R.add (R.neg t8) t9) (R.neg t4)]
    have hB : R.add (R.add t4 (R.add t5 (R.neg t7))) (R.neg t4) = R.add t5 (R.neg t7) := by
      rw [R.add_comm t4 (R.add t5 (R.neg t7)), R.add_assoc, R.add_neg, alg_add_zero]
    rw [hB]
    apply congrArg (fun u => R.add u (R.add t5 (R.neg t7)))
    rw [alg_swap2 R (R.add t1 (R.neg t3)) t6 (R.neg t8) t9,
        R.add_assoc t1 (R.neg t3) (R.neg t8), R.add_comm (R.neg t3) (R.neg t8),
        ← R.add_assoc t1 (R.neg t8) (R.neg t3), R.add_assoc (R.add t1 (R.neg t8)) (R.neg t3),
        R.add_comm t6 t9, alg_neg_neg]

/-! ### Part 4: Concrete Non-Degenerate Witness `ℤ[x, y]/(x^2, xy, y^2)` -/

private structure Dual2 where
  a : Int
  b : Int
  c : Int

private theorem dual2_ext {u v : Dual2} (ha : u.a = v.a) (hb : u.b = v.b) (hc : u.c = v.c) :
    u = v := by
  cases u; cases v; cases ha; cases hb; cases hc; rfl

private def dual2Alg : AssocAlg where
  A := Dual2
  zero := ⟨0, 0, 0⟩
  one := ⟨1, 0, 0⟩
  add u v := ⟨u.a + v.a, u.b + v.b, u.c + v.c⟩
  neg u := ⟨-u.a, -u.b, -u.c⟩
  mul u v := ⟨u.a * v.a, u.a * v.b + u.b * v.a, u.a * v.c + u.c * v.a⟩
  add_assoc u v w := dual2_ext (Int.add_assoc _ _ _) (Int.add_assoc _ _ _) (Int.add_assoc _ _ _)
  add_comm u v := dual2_ext (Int.add_comm _ _) (Int.add_comm _ _) (Int.add_comm _ _)
  zero_add u := dual2_ext (Int.zero_add _) (Int.zero_add _) (Int.zero_add _)
  add_neg u := dual2_ext (Int.add_right_neg _) (Int.add_right_neg _) (Int.add_right_neg _)
  mul_assoc u v w := dual2_ext (Int.mul_assoc _ _ _)
    (by
      dsimp only
      rw [Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc,
          Int.add_assoc])
    (by
      dsimp only
      rw [Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc,
          Int.add_assoc])
  one_mul u := dual2_ext (Int.one_mul _)
    (by dsimp only; rw [Int.one_mul, Int.zero_mul, Int.add_zero])
    (by dsimp only; rw [Int.one_mul, Int.zero_mul, Int.add_zero])
  mul_one u := dual2_ext (Int.mul_one _)
    (by dsimp only; rw [Int.mul_zero, Int.mul_one, Int.zero_add])
    (by dsimp only; rw [Int.mul_zero, Int.mul_one, Int.zero_add])
  left_distrib u v w := dual2_ext (Int.mul_add _ _ _)
    (by
      dsimp only
      rw [Int.mul_add, Int.mul_add, Int.add_assoc (u.a * v.b), Int.add_assoc (u.a * v.b)]
      apply congrArg (u.a * v.b + ·)
      rw [← Int.add_assoc (u.a * w.b), Int.add_comm (u.a * w.b) (u.b * v.a), Int.add_assoc])
    (by
      dsimp only
      rw [Int.mul_add, Int.mul_add, Int.add_assoc (u.a * v.c), Int.add_assoc (u.a * v.c)]
      apply congrArg (u.a * v.c + ·)
      rw [← Int.add_assoc (u.a * w.c), Int.add_comm (u.a * w.c) (u.c * v.a), Int.add_assoc])
  right_distrib u v w := dual2_ext (Int.add_mul _ _ _)
    (by
      dsimp only
      rw [Int.add_mul, Int.add_mul, Int.add_assoc (u.a * w.b), Int.add_assoc (u.a * w.b)]
      apply congrArg (u.a * w.b + ·)
      rw [← Int.add_assoc (v.a * w.b), Int.add_comm (v.a * w.b) (u.b * w.a), Int.add_assoc])
    (by
      dsimp only
      rw [Int.add_mul, Int.add_mul, Int.add_assoc (u.a * w.c), Int.add_assoc (u.a * w.c)]
      apply congrArg (u.a * w.c + ·)
      rw [← Int.add_assoc (v.a * w.c), Int.add_comm (v.a * w.c) (u.c * w.a), Int.add_assoc])

private def deriv1 : Cochain1 dual2Alg where
  toFun u := ⟨0, u.c, 0⟩
  map_zero := rfl
  map_add _ _ := rfl
  map_neg _ := rfl

private def deriv2 : Cochain1 dual2Alg where
  toFun u := ⟨0, 0, u.b⟩
  map_zero := rfl
  map_add _ _ := rfl
  map_neg _ := rfl

private theorem dual2_comm (u v : Dual2) : dual2Alg.mul u v = dual2Alg.mul v u :=
  dual2_ext (Int.mul_comm _ _)
    (by dsimp only [dual2Alg]; rw [Int.mul_comm u.a v.b, Int.mul_comm u.b v.a, Int.add_comm])
    (by dsimp only [dual2Alg]; rw [Int.mul_comm u.a v.c, Int.mul_comm u.c v.a, Int.add_comm])

private theorem part4_witness :
    ∃ (R : AssocAlg) (D₁ D₂ : Cochain1 R) (z : R.A),
      IsCocycle1 R D₁ ∧ IsCocycle1 R D₂ ∧
      (∃ x : R.A, gBracket11Fn R D₁ D₂ x ≠ R.zero) ∧
      (¬ ∃ a : R.A, ∀ x : R.A, gBracket11Fn R D₁ D₂ x = delta0Fn R a x) ∧
      IsCocycle0 R z ∧ D₁.toFun z ≠ R.zero := by
  refine ⟨dual2Alg, deriv1, deriv2, ⟨0, 0, 1⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v
    apply alg_isCocycle1_of_leibniz dual2Alg deriv1.toFun
    intro x y
    apply dual2_ext <;>
      simp only [dual2Alg, deriv1, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add]
  · intro u v
    apply alg_isCocycle1_of_leibniz dual2Alg deriv2.toFun
    intro x y
    apply dual2_ext <;>
      simp only [dual2Alg, deriv2, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add]
  · refine ⟨⟨0, 1, 0⟩, ?_⟩
    intro h
    have hb := congrArg Dual2.b h
    cases hb
  · rintro ⟨a, ha⟩
    have h0 := ha ⟨0, 1, 0⟩
    have hdelta : delta0Fn dual2Alg a ⟨0, 1, 0⟩ = dual2Alg.zero := by
      unfold delta0Fn
      rw [dual2_comm a ⟨0, 1, 0⟩, alg_sub_self]
    rw [hdelta] at h0
    have hb := congrArg Dual2.b h0
    cases hb
  · intro x
    unfold delta0Fn
    rw [dual2_comm ⟨0, 0, 1⟩ x, alg_sub_self]
  · intro h
    have hb := congrArg Dual2.b h
    cases hb

end OMA.S_mo_339290

theorem OMA.solution : type_of% @OMA.S_mo_339290.main :=
  ⟨OMA.S_mo_339290.part1_hochschild,
   OMA.S_mo_339290.part2_derived_hom,
   OMA.S_mo_339290.part3_gerstenhaber,
   OMA.S_mo_339290.part4_witness⟩
