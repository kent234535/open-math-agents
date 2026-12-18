import OMAStatements.S_mo_414391

/-!
# Proof of MathOverflow 414391: Transfer of E_∞-algebra structures

We establish all four parts of the main theorem constructively over `𝔽₂`
(zero `Classical.choice`):
1. Kadeishvili `A_∞` homotopy transfer (`transM2` Leibniz rule, `transM3` exact Stasheff
   associativity identity, and strict associativity of `transM2` when `d_H = 0`).
2. Transfer of `E_∞`-level-1 (`∪₁`) structure (`transCup1` exact coboundary law and
   Steenrod square invariance up to coboundaries on cocycles).
3. Obstruction to strict commutative formality: any `Cup1QuasiIso` to a strictly
   commutative `Cup1Alg` kills all `∪₁`-squares in cohomology.
4. Explicit finite `𝔽₂`-witness on `Bool × Bool` where `transCup1` is non-zero while no
   `Cup1QuasiIso` to any strictly commutative `Cup1Alg` exists.
-/

namespace OMA.P_mo_414391

open OMA.S_mo_414391

/-! ### Elementary `𝔽₂`-vector-space algebra -/

private theorem add_zero (V : F2Vec) (a : V.Carrier) : V.add a V.zero = a := by
  rw [V.add_comm, V.zero_add]

private theorem add_left_comm (V : F2Vec) (a b c : V.Carrier) :
    V.add a (V.add b c) = V.add b (V.add a c) := by
  rw [← V.add_assoc, V.add_comm a b, V.add_assoc]

private theorem add_add_add_comm (V : F2Vec) (a b c d : V.Carrier) :
    V.add (V.add a b) (V.add c d) = V.add (V.add a c) (V.add b d) := by
  rw [V.add_assoc, add_left_comm V b c d, ← V.add_assoc]

private theorem add_cancel_left (V : F2Vec) (a b : V.Carrier) :
    V.add a (V.add a b) = b := by
  rw [← V.add_assoc, V.add_self, V.zero_add]

private theorem add_cancel_right (V : F2Vec) (a b : V.Carrier) :
    V.add (V.add a b) b = a := by
  rw [V.add_assoc, V.add_self, add_zero]

private theorem eq_of_add_eq_zero (V : F2Vec) {a b : V.Carrier} (h : V.add a b = V.zero) :
    a = b := by
  have h1 : V.add (V.add a b) b = V.add V.zero b := congrArg (fun u => V.add u b) h
  rw [add_cancel_right, V.zero_add] at h1
  exact h1

/-! ### Part 1: Kadeishvili `A_∞` Homotopy Transfer -/

private theorem transM2_leibniz (A : DGAlg) (H : DGMod) (S : SDR H A.M)
    (x y : H.V.Carrier) :
    H.d.toFun (transM2 S x y) =
      H.V.add (transM2 S (H.d.toFun x) y) (transM2 S x (H.d.toFun y)) := by
  unfold transM2
  rw [S.p.comm, A.leibniz, S.p.f.map_add, S.i.comm, S.i.comm]

private theorem stasheff_left_block (A : DGAlg) (H : DGMod) (S : SDR H A.M)
    (a b c : A.M.V.Carrier) :
    let V := A.M.V
    let d := A.M.d.toFun
    let h := S.h.toFun
    V.add
      (V.add (A.mul (d (h (A.mul a b))) c) (A.mul (h (A.mul a b)) (d c)))
      (V.add (A.mul (h (A.mul (d a) b)) c)
        (V.add (A.mul (h (A.mul a (d b))) c) (A.mul (h (A.mul a b)) (d c)))) =
    V.add (A.mul (A.mul a b) c) (A.mul (S.i.f.toFun (S.p.f.toFun (A.mul a b))) c) := by
  intro V d h
  have h_rearr :
      V.add
        (V.add (A.mul (d (h (A.mul a b))) c) (A.mul (h (A.mul a b)) (d c)))
        (V.add (A.mul (h (A.mul (d a) b)) c)
          (V.add (A.mul (h (A.mul a (d b))) c) (A.mul (h (A.mul a b)) (d c)))) =
      V.add (A.mul (d (h (A.mul a b))) c)
        (V.add (A.mul (h (A.mul (d a) b)) c) (A.mul (h (A.mul a (d b))) c)) := by
    rw [V.add_assoc (A.mul (d (h (A.mul a b))) c)]
    congr 1
    rw [add_left_comm V (A.mul (h (A.mul a b)) (d c))]
    congr 1
    rw [add_left_comm V (A.mul (h (A.mul a b)) (d c)), V.add_self, add_zero]
  rw [h_rearr]
  rw [← A.mul_add_left, ← A.mul_add_left, ← S.h.map_add, ← A.leibniz, ← S.homotopy (A.mul a b),
      A.mul_add_left]

private theorem stasheff_right_block (A : DGAlg) (H : DGMod) (S : SDR H A.M)
    (a b c : A.M.V.Carrier) :
    let V := A.M.V
    let d := A.M.d.toFun
    let h := S.h.toFun
    V.add
      (V.add (A.mul (d a) (h (A.mul b c))) (A.mul a (d (h (A.mul b c)))))
      (V.add (A.mul (d a) (h (A.mul b c)))
        (V.add (A.mul a (h (A.mul (d b) c))) (A.mul a (h (A.mul b (d c)))))) =
    V.add (A.mul a (A.mul b c)) (A.mul a (S.i.f.toFun (S.p.f.toFun (A.mul b c)))) := by
  intro V d h
  have h_rearr :
      V.add
        (V.add (A.mul (d a) (h (A.mul b c))) (A.mul a (d (h (A.mul b c)))))
        (V.add (A.mul (d a) (h (A.mul b c)))
          (V.add (A.mul a (h (A.mul (d b) c))) (A.mul a (h (A.mul b (d c)))))) =
      V.add (A.mul a (d (h (A.mul b c))))
        (V.add (A.mul a (h (A.mul (d b) c))) (A.mul a (h (A.mul b (d c))))) := by
    rw [V.add_comm (A.mul (d a) (h (A.mul b c))) (A.mul a (d (h (A.mul b c))))]
    rw [V.add_assoc (A.mul a (d (h (A.mul b c))))]
    congr 1
    rw [add_cancel_left]
  rw [h_rearr]
  rw [← A.mul_add_right, ← A.mul_add_right, ← S.h.map_add, ← A.leibniz, ← S.homotopy (A.mul b c),
      A.mul_add_right]

private theorem transM3_stasheff_inner (A : DGAlg) (H : DGMod) (S : SDR H A.M)
    (a b c : A.M.V.Carrier) :
    A.M.V.add
      (A.M.d.toFun (A.M.V.add (A.mul (S.h.toFun (A.mul a b)) c) (A.mul a (S.h.toFun (A.mul b c)))))
      (A.M.V.add
        (A.M.V.add (A.mul (S.h.toFun (A.mul (A.M.d.toFun a) b)) c)
          (A.mul (A.M.d.toFun a) (S.h.toFun (A.mul b c))))
        (A.M.V.add
          (A.M.V.add (A.mul (S.h.toFun (A.mul a (A.M.d.toFun b))) c)
            (A.mul a (S.h.toFun (A.mul (A.M.d.toFun b) c))))
          (A.M.V.add (A.mul (S.h.toFun (A.mul a b)) (A.M.d.toFun c))
            (A.mul a (S.h.toFun (A.mul b (A.M.d.toFun c))))))) =
    A.M.V.add (A.mul (S.i.f.toFun (S.p.f.toFun (A.mul a b))) c)
      (A.mul a (S.i.f.toFun (S.p.f.toFun (A.mul b c)))) := by
  rw [A.M.d.map_add, A.leibniz, A.leibniz]
  rw [add_add_add_comm A.M.V
    (A.mul (S.h.toFun (A.mul a (A.M.d.toFun b))) c)
    (A.mul a (S.h.toFun (A.mul (A.M.d.toFun b) c)))
    (A.mul (S.h.toFun (A.mul a b)) (A.M.d.toFun c))
    (A.mul a (S.h.toFun (A.mul b (A.M.d.toFun c))))]
  rw [add_add_add_comm A.M.V
    (A.mul (S.h.toFun (A.mul (A.M.d.toFun a) b)) c)
    (A.mul (A.M.d.toFun a) (S.h.toFun (A.mul b c)))
    (A.M.V.add (A.mul (S.h.toFun (A.mul a (A.M.d.toFun b))) c)
      (A.mul (S.h.toFun (A.mul a b)) (A.M.d.toFun c)))
    (A.M.V.add (A.mul a (S.h.toFun (A.mul (A.M.d.toFun b) c)))
      (A.mul a (S.h.toFun (A.mul b (A.M.d.toFun c)))))]
  rw [add_add_add_comm A.M.V
    (A.M.V.add (A.mul (A.M.d.toFun (S.h.toFun (A.mul a b))) c)
      (A.mul (S.h.toFun (A.mul a b)) (A.M.d.toFun c)))
    (A.M.V.add (A.mul (A.M.d.toFun a) (S.h.toFun (A.mul b c)))
      (A.mul a (A.M.d.toFun (S.h.toFun (A.mul b c)))))
    (A.M.V.add (A.mul (S.h.toFun (A.mul (A.M.d.toFun a) b)) c)
      (A.M.V.add (A.mul (S.h.toFun (A.mul a (A.M.d.toFun b))) c)
        (A.mul (S.h.toFun (A.mul a b)) (A.M.d.toFun c))))
    (A.M.V.add (A.mul (A.M.d.toFun a) (S.h.toFun (A.mul b c)))
      (A.M.V.add (A.mul a (S.h.toFun (A.mul (A.M.d.toFun b) c)))
        (A.mul a (S.h.toFun (A.mul b (A.M.d.toFun c))))))]
  rw [stasheff_left_block A H S a b c, stasheff_right_block A H S a b c]
  rw [add_add_add_comm A.M.V, A.mul_assoc a b c, A.M.V.add_self, A.M.V.zero_add]

private theorem transM3_stasheff (A : DGAlg) (H : DGMod) (S : SDR H A.M)
    (x y z : H.V.Carrier) :
    H.V.add (H.d.toFun (transM3 S x y z))
      (H.V.add (transM3 S (H.d.toFun x) y z)
        (H.V.add (transM3 S x (H.d.toFun y) z) (transM3 S x y (H.d.toFun z)))) =
    H.V.add (transM2 S (transM2 S x y) z) (transM2 S x (transM2 S y z)) := by
  unfold transM3 transM2
  rw [S.p.comm, ← S.p.f.map_add, ← S.p.f.map_add, ← S.p.f.map_add, ← S.p.f.map_add]
  congr 1
  rw [← S.i.comm x, ← S.i.comm y, ← S.i.comm z]
  exact transM3_stasheff_inner A H S (S.i.f.toFun x) (S.i.f.toFun y) (S.i.f.toFun z)

private theorem transM3_zero_left (A : DGAlg) (H : DGMod) (S : SDR H A.M)
    (y z : H.V.Carrier) : transM3 S H.V.zero y z = H.V.zero := by
  unfold transM3
  rw [S.i.f.map_zero, A.mul_zero_left, S.h.map_zero, A.mul_zero_left, A.mul_zero_left,
      A.M.V.zero_add, S.p.f.map_zero]

private theorem transM3_zero_mid (A : DGAlg) (H : DGMod) (S : SDR H A.M)
    (x z : H.V.Carrier) : transM3 S x H.V.zero z = H.V.zero := by
  unfold transM3
  rw [S.i.f.map_zero, A.mul_zero_right, A.mul_zero_left, S.h.map_zero,
      A.mul_zero_left, A.mul_zero_right, A.M.V.zero_add, S.p.f.map_zero]

private theorem transM3_zero_right (A : DGAlg) (H : DGMod) (S : SDR H A.M)
    (x y : H.V.Carrier) : transM3 S x y H.V.zero = H.V.zero := by
  unfold transM3
  rw [S.i.f.map_zero, A.mul_zero_right, A.mul_zero_right, S.h.map_zero, A.mul_zero_right,
      A.M.V.zero_add, S.p.f.map_zero]

private theorem transM2_assoc_of_d_zero (A : DGAlg) (H : DGMod) (S : SDR H A.M)
    (hd : ∀ u, H.d.toFun u = H.V.zero) (x y z : H.V.Carrier) :
    transM2 S (transM2 S x y) z = transM2 S x (transM2 S y z) := by
  have h := transM3_stasheff A H S x y z
  rw [hd, hd, hd, hd, transM3_zero_left, transM3_zero_mid, transM3_zero_right,
      H.V.zero_add, H.V.zero_add, H.V.zero_add] at h
  exact eq_of_add_eq_zero H.V h.symm

/-! ### Part 2: `E_∞`-level-1 (`∪₁`) Homotopy Transfer & Steenrod Square Invariance -/

private theorem transCup1_boundary_inner (C : Cup1Alg) (H : DGMod) (S : SDR H C.A.M)
    (a b : C.A.M.V.Carrier) :
    C.A.M.V.add
      (C.A.M.d.toFun
        (C.A.M.V.add (C.cup1 a b) (S.h.toFun (C.A.M.V.add (C.A.mul a b) (C.A.mul b a)))))
      (C.A.M.V.add
        (C.A.M.V.add (C.cup1 (C.A.M.d.toFun a) b)
          (S.h.toFun (C.A.M.V.add (C.A.mul (C.A.M.d.toFun a) b) (C.A.mul b (C.A.M.d.toFun a)))))
        (C.A.M.V.add (C.cup1 a (C.A.M.d.toFun b))
          (S.h.toFun (C.A.M.V.add (C.A.mul a (C.A.M.d.toFun b)) (C.A.mul (C.A.M.d.toFun b) a))))) =
    S.i.f.toFun (S.p.f.toFun (C.A.M.V.add (C.A.mul a b) (C.A.mul b a))) := by
  rw [C.A.M.d.map_add]
  rw [add_add_add_comm C.A.M.V
    (C.cup1 (C.A.M.d.toFun a) b)
    (S.h.toFun (C.A.M.V.add (C.A.mul (C.A.M.d.toFun a) b) (C.A.mul b (C.A.M.d.toFun a))))
    (C.cup1 a (C.A.M.d.toFun b))
    (S.h.toFun (C.A.M.V.add (C.A.mul a (C.A.M.d.toFun b)) (C.A.mul (C.A.M.d.toFun b) a)))]
  rw [add_add_add_comm C.A.M.V
    (C.A.M.d.toFun (C.cup1 a b))
    (C.A.M.d.toFun (S.h.toFun (C.A.M.V.add (C.A.mul a b) (C.A.mul b a))))
    (C.A.M.V.add (C.cup1 (C.A.M.d.toFun a) b) (C.cup1 a (C.A.M.d.toFun b)))
    (C.A.M.V.add
      (S.h.toFun (C.A.M.V.add (C.A.mul (C.A.M.d.toFun a) b) (C.A.mul b (C.A.M.d.toFun a))))
      (S.h.toFun (C.A.M.V.add (C.A.mul a (C.A.M.d.toFun b)) (C.A.mul (C.A.M.d.toFun b) a))))]
  rw [C.cup1_boundary a b, ← S.h.map_add]
  have h_leib :
      C.A.M.V.add
        (C.A.M.V.add (C.A.mul (C.A.M.d.toFun a) b) (C.A.mul b (C.A.M.d.toFun a)))
        (C.A.M.V.add (C.A.mul a (C.A.M.d.toFun b)) (C.A.mul (C.A.M.d.toFun b) a)) =
      C.A.M.d.toFun (C.A.M.V.add (C.A.mul a b) (C.A.mul b a)) := by
    rw [C.A.M.d.map_add, C.A.leibniz a b, C.A.leibniz b a]
    rw [add_add_add_comm C.A.M.V (C.A.mul (C.A.M.d.toFun a) b) (C.A.mul b (C.A.M.d.toFun a))
      (C.A.mul a (C.A.M.d.toFun b)) (C.A.mul (C.A.M.d.toFun b) a)]
    rw [C.A.M.V.add_comm (C.A.mul b (C.A.M.d.toFun a)) (C.A.mul (C.A.M.d.toFun b) a)]
  rw [h_leib, ← S.homotopy (C.A.M.V.add (C.A.mul a b) (C.A.mul b a)), add_cancel_left]

private theorem transCup1_boundary (C : Cup1Alg) (H : DGMod) (S : SDR H C.A.M)
    (x y : H.V.Carrier) :
    H.V.add (H.d.toFun (transCup1 S x y))
      (H.V.add (transCup1 S (H.d.toFun x) y) (transCup1 S x (H.d.toFun y))) =
    H.V.add (transM2 S x y) (transM2 S y x) := by
  unfold transCup1 transM2
  rw [S.p.comm, ← S.p.f.map_add, ← S.p.f.map_add, ← S.p.f.map_add]
  rw [← S.i.comm x, ← S.i.comm y]
  rw [transCup1_boundary_inner C H S (S.i.f.toFun x) (S.i.f.toFun y), S.pi_id]

private theorem transCup1_zero_left (C : Cup1Alg) (H : DGMod) (S : SDR H C.A.M)
    (y : H.V.Carrier) : transCup1 S H.V.zero y = H.V.zero := by
  unfold transCup1
  rw [S.i.f.map_zero, C.cup1_zero_left, C.A.mul_zero_left, C.A.mul_zero_right,
      C.A.M.V.zero_add, C.A.M.V.zero_add, S.h.map_zero, S.p.f.map_zero]

private theorem transCup1_zero_right (C : Cup1Alg) (H : DGMod) (S : SDR H C.A.M)
    (x : H.V.Carrier) : transCup1 S x H.V.zero = H.V.zero := by
  unfold transCup1
  rw [S.i.f.map_zero, C.cup1_zero_right, C.A.mul_zero_right, C.A.mul_zero_left,
      C.A.M.V.zero_add, C.A.M.V.zero_add, S.h.map_zero, S.p.f.map_zero]

private theorem cup1_sq_cocycle (C : Cup1Alg) (a : C.A.M.V.Carrier)
    (ha : IsCocycle C.A.M a) : IsCocycle C.A.M (C.cup1 a a) := by
  unfold IsCocycle at ha ⊢
  have hb := C.cup1_boundary a a
  rw [ha, C.cup1_zero_left, C.cup1_zero_right, C.A.M.V.zero_add, add_zero,
      C.A.M.V.add_self] at hb
  exact hb

private theorem transCup1_sq_cocycle_and_cohom (C : Cup1Alg) (H : DGMod) (S : SDR H C.A.M)
    (x : H.V.Carrier) (hx : IsCocycle H x) :
    IsCocycle H (transCup1 S x x) ∧
    Cohomologous C.A.M (S.i.f.toFun (transCup1 S x x))
      (C.cup1 (S.i.f.toFun x) (S.i.f.toFun x)) := by
  constructor
  · unfold IsCocycle at hx ⊢
    have hb := transCup1_boundary C H S x x
    rw [hx, transCup1_zero_left, transCup1_zero_right, H.V.zero_add, add_zero,
        H.V.add_self] at hb
    exact hb
  · have ha : IsCocycle C.A.M (S.i.f.toFun x) := by
      unfold IsCocycle at hx ⊢
      rw [S.i.comm, hx, S.i.f.map_zero]
    have hsq_cocycle : IsCocycle C.A.M (C.cup1 (S.i.f.toFun x) (S.i.f.toFun x)) :=
      cup1_sq_cocycle C (S.i.f.toFun x) ha
    have h_trans_eq : transCup1 S x x =
        S.p.f.toFun (C.cup1 (S.i.f.toFun x) (S.i.f.toFun x)) := by
      unfold transCup1
      rw [C.A.M.V.add_self, S.h.map_zero, add_zero]
    unfold Cohomologous IsCoboundary
    refine ⟨S.h.toFun (C.cup1 (S.i.f.toFun x) (S.i.f.toFun x)), ?_⟩
    rw [h_trans_eq]
    have h_hom := S.homotopy (C.cup1 (S.i.f.toFun x) (S.i.f.toFun x))
    unfold IsCocycle at hsq_cocycle
    rw [hsq_cocycle, S.h.map_zero, add_zero] at h_hom
    rw [C.A.M.V.add_comm]
    exact h_hom.symm

/-! ### Part 3: Obstruction to Strict Commutative Formality -/

private theorem strict_comm_kills_sq1 (C D : Cup1Alg) (hD : IsStrictComm D)
    (hq : Nonempty (Cup1QuasiIso C D)) (x : C.A.M.V.Carrier) (hx : IsCocycle C.A.M x) :
    IsCoboundary C.A.M (C.cup1 x x) := by
  rcases hq with ⟨f⟩
  have h_cocycle : IsCocycle C.A.M (C.cup1 x x) := cup1_sq_cocycle C x hx
  have h_pres : Cohomologous D.A.M (f.φ.f.toFun (C.cup1 x x))
      (D.cup1 (f.φ.f.toFun x) (f.φ.f.toFun x)) := f.preserves_sq1 x hx
  unfold Cohomologous at h_pres
  rw [hD (f.φ.f.toFun x) (f.φ.f.toFun x), add_zero] at h_pres
  exact f.qiso.1 (C.cup1 x x) h_cocycle h_pres

/-! ### Part 4: Concrete Non-Formal Witness over `𝔽₂` -/

private def witnessF2Vec : F2Vec where
  Carrier := Bool × Bool
  zero := (false, false)
  add a b := (xor a.1 b.1, xor a.2 b.2)
  add_assoc a b c := by
    cases a; cases b; cases c
    rename_i a1 a2 b1 b2 c1 c2
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
  add_comm a b := by
    cases a; cases b
    rename_i a1 a2 b1 b2
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
  zero_add a := by
    cases a
    rename_i a1 a2
    cases a1 <;> cases a2 <;> rfl
  add_self a := by
    cases a
    rename_i a1 a2
    cases a1 <;> cases a2 <;> rfl

private def witnessZeroLin : F2Lin witnessF2Vec witnessF2Vec where
  toFun _ := (false, false)
  map_zero := rfl
  map_add _ _ := rfl

private def witnessIdLin : F2Lin witnessF2Vec witnessF2Vec where
  toFun x := x
  map_zero := rfl
  map_add _ _ := rfl

private def witnessDGMod : DGMod where
  V := witnessF2Vec
  d := witnessZeroLin
  d_sq _ := rfl

private def witnessDGAlg : DGAlg where
  M := witnessDGMod
  mul _ _ := (false, false)
  mul_zero_left _ := rfl
  mul_zero_right _ := rfl
  mul_add_left _ _ _ := rfl
  mul_add_right _ _ _ := rfl
  mul_assoc _ _ _ := rfl
  leibniz _ _ := rfl

private def witnessCup1Alg : Cup1Alg where
  A := witnessDGAlg
  cup1 a b := (false, a.1 && b.1)
  cup1_zero_left _ := rfl
  cup1_zero_right a := by
    cases a
    rename_i a1 a2
    cases a1 <;> cases a2 <;> rfl
  cup1_add_left a1 a2 b := by
    cases a1; cases a2; cases b
    rename_i x1 x2 y1 y2 z1 z2
    cases x1 <;> cases y1 <;> cases z1 <;> rfl
  cup1_add_right a b1 b2 := by
    cases a; cases b1; cases b2
    rename_i x1 x2 y1 y2 z1 z2
    cases x1 <;> cases y1 <;> cases z1 <;> rfl
  cup1_boundary a b := by
    cases a; cases b
    rename_i a1 a2 b1 b2
    cases a1 <;> cases b1 <;> rfl

private def witnessIdDGMap : DGMap witnessDGMod witnessDGMod where
  f := witnessIdLin
  comm _ := rfl

private def witnessSDR : SDR witnessDGMod witnessCup1Alg.A.M where
  i := witnessIdDGMap
  p := witnessIdDGMap
  h := witnessZeroLin
  pi_id _ := rfl
  homotopy a := by
    cases a
    rename_i a1 a2
    cases a1 <;> cases a2 <;> rfl

private theorem witness_part :
    ∃ (C : Cup1Alg) (H : DGMod) (S : SDR H C.A.M) (x : H.V.Carrier),
      (∀ u, H.d.toFun u = H.V.zero) ∧
      IsCocycle H x ∧
      transCup1 S x x ≠ H.V.zero ∧
      ∀ D : Cup1Alg, IsStrictComm D → ¬ Nonempty (Cup1QuasiIso C D) := by
  refine ⟨witnessCup1Alg, witnessDGMod, witnessSDR, (true, false),
    (fun _ => rfl), rfl, ?_, ?_⟩
  · intro h
    cases h
  · intro D hD hq
    have hcb : IsCoboundary witnessCup1Alg.A.M
        (witnessCup1Alg.cup1 (true, false) (true, false)) :=
      strict_comm_kills_sq1 witnessCup1Alg D hD hq (true, false) rfl
    rcases hcb with ⟨_, hy⟩
    cases hy

end OMA.P_mo_414391

theorem OMA.solution : type_of% @OMA.S_mo_414391.main :=
  ⟨fun A H S =>
      ⟨OMA.P_mo_414391.transM2_leibniz A H S,
       OMA.P_mo_414391.transM3_stasheff A H S,
       OMA.P_mo_414391.transM2_assoc_of_d_zero A H S⟩,
   fun C H S =>
      ⟨OMA.P_mo_414391.transCup1_boundary C H S,
       OMA.P_mo_414391.transCup1_sq_cocycle_and_cohom C H S⟩,
   OMA.P_mo_414391.strict_comm_kills_sq1,
   OMA.P_mo_414391.witness_part⟩
