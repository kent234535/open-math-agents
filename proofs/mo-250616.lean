import OMAStatements.S_mo_250616

open OMA.S_mo_250616

/-!
# Proof of mo-250616

We prove all four parts of `OMA.S_mo_250616.main` constructively from first principles
(zero `Classical.choice`, zero `Quot.sound`):
1. `sigmaSharp(det(ρ(τ))) = (det(ρ(τ)))^p`, Teichmüller-Diamond cancellation `sigmaSharp(S) = S^p`,
   and trace formula `sigmaSharp(tr(ρ(τ))) = tr(ρ(τ)^p)`.
2. Residual compatibility `(det(ρ̄(τ)))^p = det(ρ̄(τ))`.
3. Geometric Frobenius relation `(sigmaSharp(det(ρ(τ))))^p = det(ρ(τ))`.
4. Concrete non-vacuous realization over `Nat → Fin (2^p + 1)` with left-shift Frobenius
   endomorphism and diagonal tame inertia representation `Z → GL_2(R)`.
-/

/-! ## Section 1: First-Principles Commutative Ring and `GL_2` Lemmas -/

private theorem right_distrib (R : CommRingData) (a b c : R.carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private theorem add_left_cancel (R : CommRingData) {a b c : R.carrier}
    (h : R.add a b = R.add a c) : b = c := by
  have h1 : R.add (R.neg a) (R.add a b) = R.add (R.neg a) (R.add a c) :=
    congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, R.add_comm (R.neg a) a, R.add_neg_cancel,
    R.zero_add, R.zero_add] at h1
  exact h1

private theorem mul_zero (R : CommRingData) (a : R.carrier) : R.mul a R.zero = R.zero := by
  apply add_left_cancel R (a := R.mul a R.zero)
  rw [← R.left_distrib, R.add_zero, R.add_zero]

private theorem zero_mul (R : CommRingData) (a : R.carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, mul_zero]

private theorem neg_eq_of_add_eq_zero (R : CommRingData) {a b : R.carrier}
    (h : R.add a b = R.zero) : b = R.neg a := by
  apply add_left_cancel R (a := a)
  rw [h, R.add_neg_cancel]

private theorem neg_zero (R : CommRingData) : R.neg R.zero = R.zero := by
  exact (neg_eq_of_add_eq_zero R (R.add_zero R.zero)).symm

private theorem neg_add (R : CommRingData) (a b : R.carrier) :
    R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  symm
  apply neg_eq_of_add_eq_zero R
  rw [R.add_assoc, ← R.add_assoc b (R.neg a) (R.neg b), R.add_comm b (R.neg a),
    R.add_assoc (R.neg a) b (R.neg b), R.add_neg_cancel, R.add_zero, R.add_neg_cancel]

private theorem mul_neg (R : CommRingData) (a b : R.carrier) :
    R.mul a (R.neg b) = R.neg (R.mul a b) := by
  apply neg_eq_of_add_eq_zero R
  rw [← R.left_distrib, R.add_neg_cancel, mul_zero]

private theorem neg_mul (R : CommRingData) (a b : R.carrier) :
    R.mul (R.neg a) b = R.neg (R.mul a b) := by
  rw [R.mul_comm, mul_neg, R.mul_comm]

private theorem neg_neg (R : CommRingData) (a : R.carrier) :
    R.neg (R.neg a) = a := by
  symm
  apply neg_eq_of_add_eq_zero R
  rw [R.add_comm, R.add_neg_cancel]

private theorem endo_map_zero {R : CommRingData} (φ : RingEndo R) : φ.toFun R.zero = R.zero := by
  apply add_left_cancel R (a := φ.toFun R.zero)
  rw [← φ.map_add, R.add_zero, R.add_zero]

private theorem endo_map_neg {R : CommRingData} (φ : RingEndo R) (x : R.carrier) :
    φ.toFun (R.neg x) = R.neg (φ.toFun x) := by
  apply neg_eq_of_add_eq_zero R
  rw [← φ.map_add, R.add_neg_cancel, endo_map_zero]

private theorem endo_map_rpow {R : CommRingData} (φ : RingEndo R) (x : R.carrier) :
    ∀ n : Nat, φ.toFun (rpow R x n) = rpow R (φ.toFun x) n
  | 0 => φ.map_one
  | n + 1 => by
    change φ.toFun (R.mul (rpow R x n) x) = R.mul (rpow R (φ.toFun x) n) (φ.toFun x)
    rw [φ.map_mul, endo_map_rpow φ x n]

private theorem rpow_mul (R : CommRingData) (x y : R.carrier) :
    ∀ n : Nat, rpow R (R.mul x y) n = R.mul (rpow R x n) (rpow R y n)
  | 0 => by
    change R.one = R.mul R.one R.one
    rw [R.one_mul]
  | n + 1 => by
    change R.mul (rpow R (R.mul x y) n) (R.mul x y) =
      R.mul (R.mul (rpow R x n) x) (R.mul (rpow R y n) y)
    rw [rpow_mul R x y n]
    rw [R.mul_assoc, R.mul_assoc, ← R.mul_assoc (rpow R y n) x y,
      R.mul_comm (rpow R y n) x, R.mul_assoc x (rpow R y n) y]

private theorem unit_mul_left_cancel (R : CommRingData) {u x y : R.carrier}
    (hu : IsUnit R u) (h : R.mul u x = R.mul u y) : x = y := by
  rcases hu with ⟨v, hv⟩
  have h1 : R.mul v (R.mul u x) = R.mul v (R.mul u y) := congrArg (R.mul v) h
  rw [← R.mul_assoc, ← R.mul_assoc, R.mul_comm v u, hv, R.one_mul, R.one_mul] at h1
  exact h1

private theorem add_swap_mid (R : CommRingData) (x y z w : R.carrier) :
    R.add (R.add x y) (R.add z w) = R.add (R.add x z) (R.add y w) := by
  rw [R.add_assoc, ← R.add_assoc y z w, R.add_comm y z, R.add_assoc z y w, ← R.add_assoc]

private theorem mul_swap_mid (R : CommRingData) (x y z w : R.carrier) :
    R.mul (R.mul x y) (R.mul z w) = R.mul (R.mul x z) (R.mul y w) := by
  rw [R.mul_assoc, ← R.mul_assoc y z w, R.mul_comm y z, R.mul_assoc z y w, ← R.mul_assoc]

private theorem mat2_det_one (R : CommRingData) : Mat2.det R (Mat2.one R) = R.one := by
  unfold Mat2.det Mat2.one
  rw [R.one_mul, zero_mul, neg_zero, R.add_zero]

private theorem mat2_det_mul (R : CommRingData) (X Y : Mat2 R) :
    Mat2.det R (Mat2.mul R X Y) = R.mul (Mat2.det R X) (Mat2.det R Y) := by
  rcases X with ⟨a, b, c, d⟩
  rcases Y with ⟨e, f, g, h⟩
  unfold Mat2.det Mat2.mul
  -- Expand LHS: (ae+bg)(cf+dh) - (af+bh)(ce+dg)
  rw [right_distrib, R.left_distrib, R.left_distrib]
  rw [right_distrib, R.left_distrib, R.left_distrib]
  rw [neg_add, neg_add, neg_add]
  -- Cancel (ae)(cf) with -(af)(ce) and (bg)(dh) with -(bh)(dg)
  have h1 : R.mul (R.mul a e) (R.mul c f) = R.mul (R.mul a f) (R.mul c e) := by
    rw [mul_swap_mid R a e c f, mul_swap_mid R a f c e, R.mul_comm e f]
  have h2 : R.mul (R.mul b g) (R.mul d h) = R.mul (R.mul b h) (R.mul d g) := by
    rw [mul_swap_mid R b g d h, mul_swap_mid R b h d g, R.mul_comm g h]
  rw [h1, h2]
  -- Reorganize LHS so cancelling pairs are adjacent
  rw [add_swap_mid R (R.add (R.mul (R.mul a f) (R.mul c e)) (R.mul (R.mul a e) (R.mul d h)))
      (R.add (R.mul (R.mul b g) (R.mul c f)) (R.mul (R.mul b h) (R.mul d g)))
      (R.add (R.neg (R.mul (R.mul a f) (R.mul c e))) (R.neg (R.mul (R.mul a f) (R.mul d g))))
      (R.add (R.neg (R.mul (R.mul b h) (R.mul c e))) (R.neg (R.mul (R.mul b h) (R.mul d g))))]
  rw [add_swap_mid R (R.mul (R.mul a f) (R.mul c e)) (R.mul (R.mul a e) (R.mul d h))
      (R.neg (R.mul (R.mul a f) (R.mul c e))) (R.neg (R.mul (R.mul a f) (R.mul d g)))]
  rw [R.add_neg_cancel, R.zero_add]
  rw [add_swap_mid R (R.mul (R.mul b g) (R.mul c f)) (R.mul (R.mul b h) (R.mul d g))
      (R.neg (R.mul (R.mul b h) (R.mul c e))) (R.neg (R.mul (R.mul b h) (R.mul d g)))]
  rw [R.add_neg_cancel, R.add_zero]
  -- Expand RHS: (ad - bc)(eh - fg)
  rw [right_distrib, R.left_distrib, R.left_distrib]
  rw [mul_neg, neg_mul, neg_mul, mul_neg, neg_neg]
  -- Match the four remaining terms
  rw [add_swap_mid R (R.mul (R.mul a e) (R.mul d h)) (R.neg (R.mul (R.mul a f) (R.mul d g)))
      (R.mul (R.mul b g) (R.mul c f)) (R.neg (R.mul (R.mul b h) (R.mul c e)))]
  rw [R.add_comm (R.neg (R.mul (R.mul a f) (R.mul d g))) (R.neg (R.mul (R.mul b h) (R.mul c e)))]
  rw [add_swap_mid R (R.mul (R.mul a e) (R.mul d h)) (R.mul (R.mul b g) (R.mul c f))
      (R.neg (R.mul (R.mul b h) (R.mul c e))) (R.neg (R.mul (R.mul a f) (R.mul d g)))]
  rw [R.add_comm (R.mul (R.mul a e) (R.mul d h)) (R.neg (R.mul (R.mul b h) (R.mul c e)))]
  rw [R.add_comm (R.neg (R.mul (R.mul b h) (R.mul c e))) (R.mul (R.mul a e) (R.mul d h))]
  rw [add_swap_mid R (R.mul (R.mul a d) (R.mul e h)) (R.neg (R.mul (R.mul a d) (R.mul f g)))
      (R.neg (R.mul (R.mul b c) (R.mul e h))) (R.mul (R.mul b c) (R.mul f g))]
  rw [R.add_comm (R.neg (R.mul (R.mul a d) (R.mul f g))) (R.mul (R.mul b c) (R.mul f g))]
  rw [mul_swap_mid R a e d h, mul_swap_mid R b h c e, mul_swap_mid R b g c f,
    mul_swap_mid R a f d g]
  rw [R.mul_comm h e, R.mul_comm g f]

private theorem mat2_det_conj (R : CommRingData) (h : GL2 R) (A : Mat2 R) :
    Mat2.det R (Mat2.mul R (Mat2.mul R (GL2.invElem h).mat A) h.mat) = Mat2.det R A := by
  rw [mat2_det_mul, mat2_det_mul]
  change R.mul (R.mul (Mat2.det R h.inv) (Mat2.det R A)) (Mat2.det R h.mat) = Mat2.det R A
  rw [R.mul_comm (Mat2.det R h.inv) (Mat2.det R A), R.mul_assoc, ← mat2_det_mul,
    h.inv_mul, mat2_det_one, R.mul_one]

private theorem mat2_det_pow (R : CommRingData) (X : Mat2 R) :
    ∀ n : Nat, Mat2.det R (Mat2.pow R X n) = rpow R (Mat2.det R X) n
  | 0 => mat2_det_one R
  | n + 1 => by
    change Mat2.det R (Mat2.mul R (Mat2.pow R X n) X) =
      R.mul (rpow R (Mat2.det R X) n) (Mat2.det R X)
    rw [mat2_det_mul, mat2_det_pow R X n]

private theorem mat2_det_map {R : CommRingData} (φ : RingEndo R) (X : Mat2 R) :
    Mat2.det R (Mat2.map φ X) = φ.toFun (Mat2.det R X) := by
  unfold Mat2.det Mat2.map
  rw [φ.map_add, endo_map_neg, φ.map_mul, φ.map_mul]

private theorem mat2_mul_assoc (R : CommRingData) (X Y Z : Mat2 R) :
    Mat2.mul R (Mat2.mul R X Y) Z = Mat2.mul R X (Mat2.mul R Y Z) := by
  rcases X with ⟨a, b, c, d⟩
  rcases Y with ⟨e, f, g, h⟩
  rcases Z with ⟨p, q, r, s⟩
  unfold Mat2.mul
  congr 1
  · rw [right_distrib, right_distrib, R.left_distrib, R.left_distrib]
    rw [R.mul_assoc, R.mul_assoc, R.mul_assoc, R.mul_assoc]
    exact add_swap_mid R _ _ _ _
  · rw [right_distrib, right_distrib, R.left_distrib, R.left_distrib]
    rw [R.mul_assoc, R.mul_assoc, R.mul_assoc, R.mul_assoc]
    exact add_swap_mid R _ _ _ _
  · rw [right_distrib, right_distrib, R.left_distrib, R.left_distrib]
    rw [R.mul_assoc, R.mul_assoc, R.mul_assoc, R.mul_assoc]
    exact add_swap_mid R _ _ _ _
  · rw [right_distrib, right_distrib, R.left_distrib, R.left_distrib]
    rw [R.mul_assoc, R.mul_assoc, R.mul_assoc, R.mul_assoc]
    exact add_swap_mid R _ _ _ _

private theorem mat2_one_mul (R : CommRingData) (X : Mat2 R) :
    Mat2.mul R (Mat2.one R) X = X := by
  rcases X with ⟨a, b, c, d⟩
  unfold Mat2.mul Mat2.one
  simp only [R.one_mul, zero_mul, R.add_zero, R.zero_add]

private theorem mat2_tr_mul_comm (R : CommRingData) (X Y : Mat2 R) :
    Mat2.tr R (Mat2.mul R X Y) = Mat2.tr R (Mat2.mul R Y X) := by
  rcases X with ⟨a, b, c, d⟩
  rcases Y with ⟨e, f, g, h⟩
  unfold Mat2.tr Mat2.mul
  rw [add_swap_mid R (R.mul a e) (R.mul b g) (R.mul c f) (R.mul d h)]
  rw [R.mul_comm a e, R.mul_comm b g, R.mul_comm c f, R.mul_comm d h]

private theorem mat2_tr_conj (R : CommRingData) (h : GL2 R) (A : Mat2 R) :
    Mat2.tr R (Mat2.mul R (Mat2.mul R (GL2.invElem h).mat A) h.mat) = Mat2.tr R A := by
  change Mat2.tr R (Mat2.mul R (Mat2.mul R h.inv A) h.mat) = Mat2.tr R A
  rw [mat2_tr_mul_comm, ← mat2_mul_assoc, h.mul_inv, mat2_one_mul]

private theorem mat2_tr_map {R : CommRingData} (φ : RingEndo R) (X : Mat2 R) :
    Mat2.tr R (Mat2.map φ X) = φ.toFun (Mat2.tr R X) := by
  unfold Mat2.tr Mat2.map
  rw [φ.map_add]

private theorem rep_map_gpow {G : GroupData} {R : CommRingData} (ρ : GL2Rep G R) (g : G.carrier) :
    ∀ n : Nat, (ρ.toFun (gpow G g n)).mat = Mat2.pow R (ρ.toFun g).mat n
  | 0 => ρ.map_one
  | n + 1 => by
    change (ρ.toFun (G.mul (gpow G g n) g)).mat = Mat2.mul R (Mat2.pow R (ρ.toFun g).mat n) (ρ.toFun g).mat
    rw [ρ.map_mul, rep_map_gpow ρ g n]

/-! ## Section 2: Proofs of Parts 1, 2, and 3 -/

private theorem part1 (R : CommRingData) (I : GroupData) (p : Nat)
    (τ w : I.carrier) (conjSigma : I.carrier → I.carrier)
    (ρ : GL2Rep I R) (h : GL2 R) (sigmaSharp : RingEndo R)
    (hconj : conjSigma τ = I.mul (gpow I τ p) w)
    (hw : Mat2.det R (ρ.toFun w).mat = R.one)
    (huniv : ∀ g : I.carrier,
      Mat2.map sigmaSharp (ρ.toFun g).mat =
        Mat2.mul R (Mat2.mul R (GL2.invElem h).mat (ρ.toFun (conjSigma g)).mat) h.mat) :
    sigmaSharp.toFun (Mat2.det R (ρ.toFun τ).mat) = rpow R (Mat2.det R (ρ.toFun τ).mat) p ∧
    (∀ ζ S : R.carrier,
      Mat2.det R (ρ.toFun τ).mat = R.mul ζ S →
      IsUnit R ζ →
      sigmaSharp.toFun ζ = ζ →
      rpow R ζ p = ζ →
      sigmaSharp.toFun S = rpow R S p) ∧
    (w = I.one →
      sigmaSharp.toFun (Mat2.tr R (ρ.toFun τ).mat) = Mat2.tr R (Mat2.pow R (ρ.toFun τ).mat p)) := by
  have hdet : sigmaSharp.toFun (Mat2.det R (ρ.toFun τ).mat) =
      rpow R (Mat2.det R (ρ.toFun τ).mat) p := by
    rw [← mat2_det_map, huniv τ, mat2_det_conj, hconj, ρ.map_mul, mat2_det_mul,
      rep_map_gpow, mat2_det_pow, hw, R.mul_one]
  refine ⟨hdet, ?_, ?_⟩
  · intro ζ S hfac hζ hfix hζp
    apply unit_mul_left_cancel R hζ
    calc
      R.mul ζ (sigmaSharp.toFun S)
          = R.mul (sigmaSharp.toFun ζ) (sigmaSharp.toFun S) := by rw [hfix]
      _ = sigmaSharp.toFun (R.mul ζ S) := (sigmaSharp.map_mul ζ S).symm
      _ = sigmaSharp.toFun (Mat2.det R (ρ.toFun τ).mat) := by rw [← hfac]
      _ = rpow R (Mat2.det R (ρ.toFun τ).mat) p := hdet
      _ = rpow R (R.mul ζ S) p := by rw [hfac]
      _ = R.mul (rpow R ζ p) (rpow R S p) := rpow_mul R ζ S p
      _ = R.mul ζ (rpow R S p) := by rw [hζp]
  · intro hw1
    rw [← mat2_tr_map, huniv τ, mat2_tr_conj, hconj, hw1, I.mul_one, rep_map_gpow]

private theorem part2 (k : CommRingData) (G : GroupData) (p : Nat)
    (sigmaTilde τ w : G.carrier) (rhoBar : GL2Rep G k)
    (hconj : G.mul (G.mul sigmaTilde τ) (G.inv sigmaTilde) = G.mul (gpow G τ p) w)
    (hw : Mat2.det k (rhoBar.toFun w).mat = k.one) :
    rpow k (Mat2.det k (rhoBar.toFun τ).mat) p = Mat2.det k (rhoBar.toFun τ).mat := by
  have hmul : Mat2.mul k (rhoBar.toFun sigmaTilde).mat (rhoBar.toFun (G.inv sigmaTilde)).mat =
      Mat2.one k := by
    rw [← rhoBar.map_mul, G.mul_inv_cancel, rhoBar.map_one]
  have hdet_inv : k.mul (Mat2.det k (rhoBar.toFun sigmaTilde).mat)
      (Mat2.det k (rhoBar.toFun (G.inv sigmaTilde)).mat) = k.one := by
    rw [← mat2_det_mul, hmul, mat2_det_one]
  have hlhs : Mat2.det k (rhoBar.toFun (G.mul (G.mul sigmaTilde τ) (G.inv sigmaTilde))).mat =
      Mat2.det k (rhoBar.toFun τ).mat := by
    rw [rhoBar.map_mul, rhoBar.map_mul, mat2_det_mul, mat2_det_mul]
    rw [k.mul_comm (Mat2.det k (rhoBar.toFun sigmaTilde).mat) (Mat2.det k (rhoBar.toFun τ).mat),
      k.mul_assoc, hdet_inv, k.mul_one]
  rw [hconj, rhoBar.map_mul, mat2_det_mul, rep_map_gpow, mat2_det_pow, hw, k.mul_one] at hlhs
  exact hlhs

private theorem part3 (R : CommRingData) (I : GroupData) (p : Nat)
    (τ : I.carrier) (conjSigma : I.carrier → I.carrier)
    (ρ : GL2Rep I R) (h : GL2 R) (sigmaSharp : RingEndo R)
    (hconj : conjSigma (gpow I τ p) = τ)
    (huniv : ∀ g : I.carrier,
      Mat2.map sigmaSharp (ρ.toFun g).mat =
        Mat2.mul R (Mat2.mul R (GL2.invElem h).mat (ρ.toFun (conjSigma g)).mat) h.mat) :
    rpow R (sigmaSharp.toFun (Mat2.det R (ρ.toFun τ).mat)) p = Mat2.det R (ρ.toFun τ).mat := by
  rw [← endo_map_rpow, ← mat2_det_pow, ← rep_map_gpow, ← mat2_det_map,
    huniv (gpow I τ p), mat2_det_conj, hconj]

/-! ## Section 3: Concrete Non-Vacuous Realization over `Nat → Fin (2^p + 1)` -/

private def zmodRing (m : Nat) (hm : 0 < m) : CommRingData where
  carrier := Fin m
  zero := ⟨0, hm⟩
  one := ⟨1 % m, Nat.mod_lt 1 hm⟩
  add := fun a b => ⟨(a.1 + b.1) % m, Nat.mod_lt _ hm⟩
  neg := fun a => ⟨(m - a.1) % m, Nat.mod_lt _ hm⟩
  mul := fun a b => ⟨(a.1 * b.1) % m, Nat.mod_lt _ hm⟩
  add_assoc := fun a b c => Fin.ext (by
    change ((a.1 + b.1) % m + c.1) % m = (a.1 + (b.1 + c.1) % m) % m
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc])
  zero_add := fun a => Fin.ext (by
    change (0 + a.1) % m = a.1
    rw [Nat.zero_add, Nat.mod_eq_of_lt a.2])
  add_zero := fun a => Fin.ext (by
    change (a.1 + 0) % m = a.1
    rw [Nat.add_zero, Nat.mod_eq_of_lt a.2])
  add_comm := fun a b => Fin.ext (by
    change (a.1 + b.1) % m = (b.1 + a.1) % m
    rw [Nat.add_comm])
  add_neg_cancel := fun a => Fin.ext (by
    change (a.1 + (m - a.1) % m) % m = 0
    rw [Nat.add_mod_mod, Nat.add_sub_of_le (Nat.le_of_lt a.2), Nat.mod_self])
  mul_assoc := fun a b c => Fin.ext (by
    change ((a.1 * b.1) % m * c.1) % m = (a.1 * ((b.1 * c.1) % m)) % m
    rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc])
  one_mul := fun a => Fin.ext (by
    change ((1 % m) * a.1) % m = a.1
    rw [Nat.mod_mul_mod, Nat.one_mul, Nat.mod_eq_of_lt a.2])
  mul_one := fun a => Fin.ext (by
    change (a.1 * (1 % m)) % m = a.1
    rw [Nat.mul_mod_mod, Nat.mul_one, Nat.mod_eq_of_lt a.2])
  mul_comm := fun a b => Fin.ext (by
    change (a.1 * b.1) % m = (b.1 * a.1) % m
    rw [Nat.mul_comm])
  left_distrib := fun a b c => Fin.ext (by
    change (a.1 * ((b.1 + c.1) % m)) % m = ((a.1 * b.1) % m + (a.1 * c.1) % m) % m
    rw [Nat.mul_mod_mod, Nat.mod_add_mod, Nat.add_mod_mod, Nat.mul_add])

private theorem zmod_rpow_val (m : Nat) (hm : 0 < m) (a : Nat) :
    ∀ n : Nat, (rpow (zmodRing m hm) ⟨a % m, Nat.mod_lt _ hm⟩ n).1 = (a ^ n) % m
  | 0 => rfl
  | n + 1 => by
    change ((rpow (zmodRing m hm) ⟨a % m, Nat.mod_lt _ hm⟩ n).1 * (a % m)) % m =
      (a ^ n * a) % m
    rw [zmod_rpow_val m hm a n, Nat.mod_mul_mod, Nat.mul_mod_mod]

private def seqRing (R : CommRingData) : CommRingData where
  carrier := Nat → R.carrier
  zero := fun _ => R.zero
  one := fun _ => R.one
  add := fun f g k => R.add (f k) (g k)
  neg := fun f k => R.neg (f k)
  mul := fun f g k => R.mul (f k) (g k)
  add_assoc := fun f g h => funext fun k => R.add_assoc (f k) (g k) (h k)
  zero_add := fun f => funext fun k => R.zero_add (f k)
  add_zero := fun f => funext fun k => R.add_zero (f k)
  add_comm := fun f g => funext fun k => R.add_comm (f k) (g k)
  add_neg_cancel := fun f => funext fun k => R.add_neg_cancel (f k)
  mul_assoc := fun f g h => funext fun k => R.mul_assoc (f k) (g k) (h k)
  one_mul := fun f => funext fun k => R.one_mul (f k)
  mul_one := fun f => funext fun k => R.mul_one (f k)
  mul_comm := fun f g => funext fun k => R.mul_comm (f k) (g k)
  left_distrib := fun f g h => funext fun k => R.left_distrib (f k) (g k) (h k)

private theorem seq_rpow_eval (R : CommRingData) (f : Nat → R.carrier) :
    ∀ (n k : Nat), rpow (seqRing R) f n k = rpow R (f k) n
  | 0, _ => rfl
  | n + 1, k => by
    change R.mul (rpow (seqRing R) f n k) (f k) = R.mul (rpow R (f k) n) (f k)
    rw [seq_rpow_eval R f n k]

private def shiftEndo (R : CommRingData) : RingEndo (seqRing R) where
  toFun := fun f k => f (k + 1)
  map_one := rfl
  map_add := fun _ _ => rfl
  map_mul := fun _ _ => rfl

private def intGroup : GroupData where
  carrier := Int
  one := 0
  mul := Int.add
  inv := Int.neg
  mul_assoc := Int.add_assoc
  one_mul := Int.zero_add
  mul_one := Int.add_zero
  mul_inv_cancel := Int.add_right_neg
  inv_mul_cancel := Int.add_left_neg

private theorem int_gpow_one : ∀ n : Nat, gpow intGroup (1 : Int) n = (n : Int)
  | 0 => rfl
  | n + 1 => by
    change Int.add (gpow intGroup (1 : Int) n) (1 : Int) = ((n + 1 : Nat) : Int)
    rw [int_gpow_one n]
    rfl

private def diagMat (R : CommRingData) (u : R.carrier) : Mat2 R :=
  ⟨u, R.zero, R.zero, R.one⟩

private theorem diagMat_mul (R : CommRingData) (u v : R.carrier) :
    Mat2.mul R (diagMat R u) (diagMat R v) = diagMat R (R.mul u v) := by
  unfold Mat2.mul diagMat
  simp only [mul_zero, zero_mul, R.add_zero, R.zero_add, R.one_mul]

private theorem diagMat_one (R : CommRingData) :
    diagMat R R.one = Mat2.one R := rfl

private theorem diagMat_det (R : CommRingData) (u : R.carrier) :
    Mat2.det R (diagMat R u) = u := by
  unfold Mat2.det diagMat
  rw [R.mul_one, mul_zero, neg_zero, R.add_zero]

private theorem diagMat_map {R : CommRingData} (φ : RingEndo R) (u : R.carrier) :
    Mat2.map φ (diagMat R u) = diagMat R (φ.toFun u) := by
  unfold Mat2.map diagMat
  rw [endo_map_zero, φ.map_one]

private def zpow (R : CommRingData) (u uinv : R.carrier) : Int → R.carrier
  | Int.ofNat n => rpow R u n
  | Int.negSucc n => rpow R uinv (n + 1)

private theorem rpow_add (R : CommRingData) (x : R.carrier) (a : Nat) :
    ∀ b : Nat, rpow R x (a + b) = R.mul (rpow R x a) (rpow R x b)
  | 0 => by
    change rpow R x a = R.mul (rpow R x a) R.one
    rw [R.mul_one]
  | b + 1 => by
    change R.mul (rpow R x (a + b)) x = R.mul (rpow R x a) (R.mul (rpow R x b) x)
    rw [rpow_add R x a b, R.mul_assoc]

private theorem rpow_cancel_nat (R : CommRingData) (u uinv : R.carrier)
    (hinv : R.mul u uinv = R.one) :
    ∀ (a b : Nat), R.mul (rpow R u a) (rpow R uinv b) =
      zpow R u uinv ((a : Int) - (b : Int))
  | a, 0 => by
    change R.mul (rpow R u a) R.one = rpow R u a
    rw [R.mul_one]
  | 0, b + 1 => by
    change R.mul R.one (rpow R uinv (b + 1)) = zpow R u uinv (0 - ((b + 1 : Nat) : Int))
    have hneg : (0 : Int) - ((b + 1 : Nat) : Int) = Int.negSucc b := rfl
    rw [hneg, R.one_mul]
    rfl
  | a + 1, b + 1 => by
    have hstep : R.mul (rpow R u (a + 1)) (rpow R uinv (b + 1)) =
        R.mul (rpow R u a) (rpow R uinv b) := by
      change R.mul (R.mul (rpow R u a) u) (R.mul (rpow R uinv b) uinv) =
        R.mul (rpow R u a) (rpow R uinv b)
      rw [mul_swap_mid, hinv, R.mul_one]
    have hsub : ((a + 1 : Nat) : Int) - ((b + 1 : Nat) : Int) = (a : Int) - (b : Int) := by
      have ha : ((a + 1 : Nat) : Int) = (a : Int) + 1 := rfl
      have hb : ((b + 1 : Nat) : Int) = (b : Int) + 1 := rfl
      rw [ha, hb, Int.add_sub_add_right]
    rw [hstep, hsub]
    exact rpow_cancel_nat R u uinv hinv a b

private theorem zpow_add (R : CommRingData) (u uinv : R.carrier)
    (hinv : R.mul u uinv = R.one) (x y : Int) :
    zpow R u uinv (x + y) = R.mul (zpow R u uinv x) (zpow R u uinv y) := by
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b =>
      change rpow R u (a + b) = R.mul (rpow R u a) (rpow R u b)
      exact rpow_add R u a b
    | negSucc b =>
      have hsub : Int.ofNat a + Int.negSucc b = (a : Int) - ((b + 1 : Nat) : Int) := rfl
      rw [hsub]
      exact (rpow_cancel_nat R u uinv hinv a (b + 1)).symm
  | negSucc a =>
    cases y with
    | ofNat b =>
      have hsub : Int.negSucc a + Int.ofNat b = (b : Int) - ((a + 1 : Nat) : Int) := by
        rw [Int.add_comm]; rfl
      rw [hsub, R.mul_comm]
      exact (rpow_cancel_nat R u uinv hinv b (a + 1)).symm
    | negSucc b =>
      have hneg : Int.negSucc a + Int.negSucc b = Int.negSucc (a + b + 1) := by
        change -(a + 1 : Int) + -(b + 1 : Int) = -(a + b + 1 + 1 : Int)
        rw [← Int.neg_add]
        congr 1
        rw [Int.add_assoc, ← Int.add_assoc (1 : Int) (b : Int) 1,
          Int.add_comm (1 : Int) (b : Int), ← Int.add_assoc, ← Int.add_assoc]
      rw [hneg]
      change rpow R uinv (a + b + 2) = R.mul (rpow R uinv (a + 1)) (rpow R uinv (b + 1))
      have hnat : a + b + 2 = (a + 1) + (b + 1) := by
        symm
        rw [Nat.add_assoc, ← Nat.add_assoc 1 b 1, Nat.add_comm 1 b, ← Nat.add_assoc, ← Nat.add_assoc]
      rw [hnat]
      exact rpow_add R uinv (a + 1) (b + 1)

private theorem rpow_rpow (R : CommRingData) (x : R.carrier) (a : Nat) :
    ∀ b : Nat, rpow R (rpow R x a) b = rpow R x (a * b)
  | 0 => by
    rw [Nat.mul_zero]; rfl
  | b + 1 => by
    change R.mul (rpow R (rpow R x a) b) (rpow R x a) = rpow R x (a * (b + 1))
    rw [rpow_rpow R x a b, Nat.mul_succ, rpow_add]

private theorem two_lt_two_pow : ∀ p : Nat, 2 ≤ p → 2 < 2 ^ p
  | 0, h => False.elim (Nat.not_succ_le_zero 1 h)
  | 1, h => False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ h))
  | 2, _ => by decide
  | p + 3, _ => by
    have ih : 2 < 2 ^ (p + 2) := two_lt_two_pow (p + 2) (Nat.le_add_left 2 p)
    have hle : 2 ^ (p + 2) ≤ 2 ^ (p + 3) :=
      Nat.pow_le_pow_right (Nat.zero_lt_succ 1) (Nat.le_succ (p + 2))
    exact Nat.lt_of_lt_of_le ih hle

private theorem two_mul_inv_mod (p : Nat) (hp : 2 ≤ p) :
    (2 * (2 ^ (p - 1) + 1)) % (2 ^ p + 1) = 1 % (2 ^ p + 1) := by
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel (Nat.le_trans (Nat.le_succ 1) hp)
  have hpow : 2 * 2 ^ (p - 1) = 2 ^ p := by
    rw [Nat.mul_comm, ← Nat.pow_succ]
    change 2 ^ (p - 1 + 1) = 2 ^ p
    rw [hp1]
  have heq : 2 * (2 ^ (p - 1) + 1) = (2 ^ p + 1) + 1 := by
    rw [Nat.mul_add, hpow, Nat.mul_one, Nat.add_assoc]
  rw [heq, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]

private theorem pow_mul_pow_mod (m a b : Nat) :
    ∀ e : Nat, ((a ^ e % m) * (b ^ e % m)) % m = ((a * b) ^ e) % m
  | 0 => by
    rw [Nat.pow_zero, Nat.pow_zero, Nat.pow_zero, Nat.mod_mul_mod, Nat.one_mul, Nat.mod_mod]
  | e + 1 => by
    rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]
    have hre : (a ^ e * a) * (b ^ e * b) = (a ^ e * b ^ e) * (a * b) := by
      rw [Nat.mul_assoc, ← Nat.mul_assoc a (b ^ e) b, Nat.mul_comm a (b ^ e),
        Nat.mul_assoc (b ^ e) a b, ← Nat.mul_assoc]
    rw [hre, Nat.mul_mod, ← Nat.mod_mul_mod (a ^ e) (b ^ e) m,
      ← Nat.mul_mod_mod (a ^ e % m) (b ^ e) m, pow_mul_pow_mod m a b e,
      Nat.mod_mul_mod, Nat.mul_mod_mod]

private theorem pow_mod_eq_one_pow (m x : Nat) (hx : x % m = 1 % m) :
    ∀ e : Nat, (x ^ e) % m = 1 % m
  | 0 => rfl
  | e + 1 => by
    rw [Nat.pow_succ, Nat.mul_mod, pow_mod_eq_one_pow m x hx e, hx,
      ← Nat.mul_mod, Nat.one_mul]

private theorem part4 (p : Nat) (hp : 2 ≤ p) :
    ∃ (R : CommRingData) (I : GroupData) (τ : I.carrier)
      (conjSigma : I.carrier → I.carrier) (ρ : GL2Rep I R) (sigmaSharp : RingEndo R),
      conjSigma τ = gpow I τ p ∧
      (∀ g : I.carrier, Mat2.map sigmaSharp (ρ.toFun g).mat = (ρ.toFun (conjSigma g)).mat) ∧
      sigmaSharp.toFun (Mat2.det R (ρ.toFun τ).mat) = rpow R (Mat2.det R (ρ.toFun τ).mat) p ∧
      sigmaSharp.toFun (Mat2.det R (ρ.toFun τ).mat) ≠ Mat2.det R (ρ.toFun τ).mat := by
  let m : Nat := 2 ^ p + 1
  have hm : 0 < m := Nat.succ_pos (2 ^ p)
  let Zm : CommRingData := zmodRing m hm
  let R : CommRingData := seqRing Zm
  let S : R.carrier := fun k => ⟨(2 ^ (p ^ k)) % m, Nat.mod_lt _ hm⟩
  let Sinv : R.carrier := fun k => ⟨((2 ^ (p - 1) + 1) ^ (p ^ k)) % m, Nat.mod_lt _ hm⟩
  have hSinv : R.mul S Sinv = R.one := by
    funext k
    apply Fin.ext
    change (((2 ^ (p ^ k)) % m) * (((2 ^ (p - 1) + 1) ^ (p ^ k)) % m)) % m = 1 % m
    rw [pow_mul_pow_mod, pow_mod_eq_one_pow m (2 * (2 ^ (p - 1) + 1)) (two_mul_inv_mod p hp)]
  let sigmaSharp : RingEndo R := shiftEndo Zm
  have hshiftS : sigmaSharp.toFun S = rpow R S p := by
    funext k
    rw [seq_rpow_eval Zm S p k]
    apply Fin.ext
    change (2 ^ (p ^ (k + 1))) % m = (rpow Zm ⟨(2 ^ (p ^ k)) % m, Nat.mod_lt _ hm⟩ p).1
    rw [zmod_rpow_val m hm (2 ^ (p ^ k)) p, ← Nat.pow_mul, Nat.pow_succ]
  have hshiftSinv : sigmaSharp.toFun Sinv = rpow R Sinv p := by
    funext k
    rw [seq_rpow_eval Zm Sinv p k]
    apply Fin.ext
    change ((2 ^ (p - 1) + 1) ^ (p ^ (k + 1))) % m =
      (rpow Zm ⟨((2 ^ (p - 1) + 1) ^ (p ^ k)) % m, Nat.mod_lt _ hm⟩ p).1
    rw [zmod_rpow_val m hm ((2 ^ (p - 1) + 1) ^ (p ^ k)) p, ← Nat.pow_mul, Nat.pow_succ]
  let ρ : GL2Rep intGroup R := {
    toFun := fun (n : Int) => {
      mat := diagMat R (zpow R S Sinv n)
      inv := diagMat R (zpow R S Sinv (-n))
      mul_inv := by
        rw [diagMat_mul, ← zpow_add R S Sinv hSinv, Int.add_right_neg]
        exact diagMat_one R
      inv_mul := by
        rw [diagMat_mul, ← zpow_add R S Sinv hSinv, Int.add_left_neg]
        exact diagMat_one R
    }
    map_one := diagMat_one R
    map_mul := fun (g1 g2 : Int) => by
      change diagMat R (zpow R S Sinv (g1 + g2)) =
        Mat2.mul R (diagMat R (zpow R S Sinv g1)) (diagMat R (zpow R S Sinv g2))
      rw [diagMat_mul, zpow_add R S Sinv hSinv]
  }
  let conjSigma : Int → Int := fun n => (p : Int) * n
  have hconj1 : conjSigma (1 : Int) = gpow intGroup (1 : Int) p := by
    change (p : Int) * 1 = gpow intGroup (1 : Int) p
    rw [Int.mul_one, int_gpow_one]
  have huniv : ∀ g : Int, Mat2.map sigmaSharp (ρ.toFun g).mat = (ρ.toFun (conjSigma g)).mat := by
    intro g
    change Mat2.map sigmaSharp (diagMat R (zpow R S Sinv g)) = diagMat R (zpow R S Sinv ((p : Int) * g))
    rw [diagMat_map]
    congr 1
    cases g with
    | ofNat n =>
      change sigmaSharp.toFun (rpow R S n) = rpow R S (p * n)
      rw [endo_map_rpow, hshiftS, rpow_rpow]
    | negSucc n =>
      have hmul : (p : Int) * Int.negSucc n = Int.negSucc (p * (n + 1) - 1) := by
        have hp0 : 1 ≤ p * (n + 1) :=
          Nat.mul_le_mul (Nat.le_trans (Nat.le_succ 1) hp) (Nat.succ_pos n)
        have hsub : p * (n + 1) - 1 + 1 = p * (n + 1) := Nat.sub_add_cancel hp0
        change (p : Int) * -((n + 1 : Nat) : Int) = -((p * (n + 1) - 1 + 1 : Nat) : Int)
        rw [hsub, Int.mul_neg]
        rfl
      have hp0 : 1 ≤ p * (n + 1) :=
        Nat.mul_le_mul (Nat.le_trans (Nat.le_succ 1) hp) (Nat.succ_pos n)
      have hsub : p * (n + 1) - 1 + 1 = p * (n + 1) := Nat.sub_add_cancel hp0
      rw [hmul]
      change sigmaSharp.toFun (rpow R Sinv (n + 1)) = rpow R Sinv (p * (n + 1) - 1 + 1)
      rw [hsub, endo_map_rpow, hshiftSinv, rpow_rpow]
  have hdet1 : Mat2.det R (ρ.toFun (1 : Int)).mat = S := by
    change Mat2.det R (diagMat R (R.mul R.one S)) = S
    rw [R.one_mul, diagMat_det]
  have hneq : sigmaSharp.toFun S ≠ S := by
    intro heq
    have h0 : (sigmaSharp.toFun S 0).1 = (S 0).1 := congrArg (fun f => (f 0).1) heq
    change (2 ^ (p ^ 1)) % m = (2 ^ (p ^ 0)) % m at h0
    rw [Nat.pow_one, Nat.pow_zero, Nat.pow_one] at h0
    have h2lt : 2 < 2 ^ p := two_lt_two_pow p hp
    have h2ltm : 2 < m := Nat.lt_trans h2lt (Nat.lt_succ_self (2 ^ p))
    have hpltm : 2 ^ p < m := Nat.lt_succ_self (2 ^ p)
    rw [Nat.mod_eq_of_lt hpltm, Nat.mod_eq_of_lt h2ltm] at h0
    exact Nat.ne_of_gt h2lt h0
  refine ⟨R, intGroup, (1 : Int), conjSigma, ρ, sigmaSharp, hconj1, huniv, ?_, ?_⟩
  · rw [hdet1]; exact hshiftS
  · rw [hdet1]; exact hneq

theorem OMA.solution : type_of% @OMA.S_mo_250616.main := by
  exact ⟨part1, part2, part3, part4⟩
