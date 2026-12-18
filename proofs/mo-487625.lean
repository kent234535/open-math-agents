import OMAStatements.S_mo_487625

/-!
# Proof of MathOverflow 487625: Existence of local section of elliptic fibration around `I_1` singular fiber

First-principles proof (zero `sorry`) of all parts of
`OMA.S_mo_487625.main`.
-/

namespace OMA.P_mo_487625

open OMA.S_mo_487625

/-! ## Section 1: Abelian Group & `I_1` Monodromy Exactness -/

private theorem ab_add_zero (A : AbGrp) (a : A.Carrier) : A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

private theorem ab_add_neg (A : AbGrp) (a : A.Carrier) : A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.neg_add]

private theorem ab_eq_of_sub_eq_zero (A : AbGrp) (a b : A.Carrier)
    (h : A.add a (A.neg b) = A.zero) : a = b := by
  have h2 := congrArg (fun t => A.add t b) h
  rw [A.zero_add, A.add_assoc, A.neg_add, ab_add_zero] at h2
  exact h2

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

private theorem part1_i1_monodromy :
    (∀ p : int2AbGrp.Carrier, i1Monodromy.toFun (i1MonodromyInv.toFun p) = p ∧
      i1MonodromyInv.toFun (i1Monodromy.toFun p) = p) ∧
    (∀ a b : Int, i1Incl.toFun a = i1Incl.toFun b → a = b) ∧
    (∀ p : int2AbGrp.Carrier, i1Delta.toFun p = int2AbGrp.zero ↔ ∃ a : Int, i1Incl.toFun a = p) ∧
    (∀ p : int2AbGrp.Carrier, i1Proj.toFun p = intAbGrp.zero ↔ ∃ q : int2AbGrp.Carrier, i1Delta.toFun q = p) ∧
    (∀ b : Int, ∃ p : int2AbGrp.Carrier, i1Proj.toFun p = b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ⟨a, b⟩
    exact ⟨Prod.ext (by dsimp only [i1Monodromy, i1MonodromyInv]; omega) rfl,
           Prod.ext (by dsimp only [i1Monodromy, i1MonodromyInv]; omega) rfl⟩
  · intro a b h
    exact congrArg Prod.fst h
  · intro ⟨a, b⟩
    constructor
    · intro h
      have hb : b = 0 := congrArg Prod.fst h
      exact ⟨a, Prod.ext rfl hb.symm⟩
    · rintro ⟨c, hc⟩
      have hb : 0 = b := congrArg Prod.snd hc
      exact Prod.ext hb.symm rfl
  · intro ⟨a, b⟩
    constructor
    · intro h
      have hb : b = 0 := h
      exact ⟨(0, a), Prod.ext rfl hb.symm⟩
    · rintro ⟨⟨q1, q2⟩, hq⟩
      exact (congrArg Prod.snd hq).symm
  · intro b
    exact ⟨(0, b), rfl⟩

/-! ## Section 2: Mayer-Vietoris & Kodaira Exponential Obstruction Vanishing -/

private theorem part2_mayer_vietoris_vanishing
    {H1BStar H1UStar H2B H2U H2BStar : AbGrp}
    (MV : MayerVietorisDisk H1BStar H1UStar H2B H2U H2BStar)
    (hsurj : ∀ y : H1UStar.Carrier, ∃ z : H1BStar.Carrier, MV.res.toFun z = y)
    (hU : H2U.IsTrivial) (hBS : H2BStar.IsTrivial) :
    H2B.IsTrivial := by
  intro x
  have h0 : MV.r1.toFun x = H2U.zero ∧ MV.r2.toFun x = H2BStar.zero :=
    ⟨hU (MV.r1.toFun x), hBS (MV.r2.toFun x)⟩
  rcases (MV.exact_at_H2B x).mp h0 with ⟨y, hy⟩
  rcases hsurj y with ⟨z, hz⟩
  rw [← hy, ← hz]
  exact MV.delta_comp_res z

private theorem part2_exp_seq_iso
    {H1O H1J H2Lam H2O : AbGrp}
    (E : ExpExactSeq H1O H1J H2Lam H2O)
    (h1 : H1O.IsTrivial) (h2 : H2O.IsTrivial) :
    E.conn.IsIso ∧ (H2Lam.IsTrivial → H1J.IsTrivial) := by
  have hinj : ∀ x y : H1J.Carrier, E.conn.toFun x = E.conn.toFun y → x = y := by
    intro x y hxy
    have hsub : E.conn.toFun (H1J.add x (H1J.neg y)) = H2Lam.zero := by
      rw [E.conn.map_add, abHom_map_neg, hxy, ab_add_neg]
    rcases (E.exact_at_H1J _).mp hsub with ⟨a, ha⟩
    rw [h1 a, abHom_map_zero] at ha
    exact ab_eq_of_sub_eq_zero H1J x y ha.symm
  have hsurj : ∀ b : H2Lam.Carrier, ∃ x : H1J.Carrier, E.conn.toFun x = b := by
    intro b
    exact (E.exact_at_H2Lam b).mp (h2 (E.incl.toFun b))
  refine ⟨⟨hinj, hsurj⟩, fun hlam x => ?_⟩
  apply hinj x H1J.zero
  rw [abHom_map_zero]
  exact hlam (E.conn.toFun x)

private def zeroAbGrp : AbGrp where
  Carrier := Unit
  zero := ()
  add := fun _ _ => ()
  neg := fun _ => ()
  add_assoc := fun _ _ _ => rfl
  add_comm := fun _ _ => rfl
  zero_add := fun _ => rfl
  neg_add := fun _ => rfl

private theorem part2_concrete_witness :
    ∃ (H2B H2U H2BStar H1O H1J H2O : AbGrp),
      Nonempty (MayerVietorisDisk intAbGrp intAbGrp H2B H2U H2BStar) ∧
      Nonempty (ExpExactSeq H1O H1J H2B H2O) ∧
      H2U.IsTrivial ∧ H2BStar.IsTrivial ∧ H1O.IsTrivial ∧ H2O.IsTrivial := by
  let mv : MayerVietorisDisk intAbGrp intAbGrp zeroAbGrp zeroAbGrp zeroAbGrp :=
    { res := { toFun := id, map_add := fun _ _ => rfl }
      delta := { toFun := fun _ => (), map_add := fun _ _ => rfl }
      r1 := { toFun := fun _ => (), map_add := fun _ _ => rfl }
      r2 := { toFun := fun _ => (), map_add := fun _ _ => rfl }
      exact_at_H2B := fun _ => ⟨fun _ => ⟨(0 : Int), rfl⟩, fun _ => ⟨rfl, rfl⟩⟩
      delta_comp_res := fun _ => rfl }
  let es : ExpExactSeq zeroAbGrp zeroAbGrp zeroAbGrp zeroAbGrp :=
    { expMap := { toFun := fun _ => (), map_add := fun _ _ => rfl }
      conn := { toFun := fun _ => (), map_add := fun _ _ => rfl }
      incl := { toFun := fun _ => (), map_add := fun _ _ => rfl }
      exact_at_H1J := fun _ => ⟨fun _ => ⟨(), rfl⟩, fun _ => rfl⟩
      exact_at_H2Lam := fun _ => ⟨fun _ => ⟨(), rfl⟩, fun _ => rfl⟩ }
  exact ⟨zeroAbGrp, zeroAbGrp, zeroAbGrp, zeroAbGrp, zeroAbGrp, zeroAbGrp,
    ⟨mv⟩, ⟨es⟩, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-! ## Section 3: Commutative Ring, Formal Power Series, and Hensel Section Lifting -/

private theorem ring_add_zero (R : CommRing0) (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem ring_add_neg (R : CommRing0) (a : R.Carrier) : R.add a (R.neg a) = R.zero := by
  rw [R.add_comm, R.neg_add]

private theorem ring_mul_one (R : CommRing0) (a : R.Carrier) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

private theorem ring_right_distrib (R : CommRing0) (a b c : R.Carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private theorem ring_mul_zero (R : CommRing0) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  have h : R.mul a (R.add R.zero R.zero) = R.add (R.mul a R.zero) (R.mul a R.zero) :=
    R.left_distrib a R.zero R.zero
  rw [R.zero_add] at h
  have h2 := congrArg (fun t => R.add (R.neg (R.mul a R.zero)) t) h
  rw [R.neg_add, ← R.add_assoc, R.neg_add, R.zero_add] at h2
  exact h2.symm

private theorem ring_zero_mul (R : CommRing0) (a : R.Carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, ring_mul_zero]

private theorem ring_mul_neg (R : CommRing0) (a b : R.Carrier) :
    R.mul a (R.neg b) = R.neg (R.mul a b) := by
  have h : R.add (R.mul a (R.neg b)) (R.mul a b) = R.zero := by
    rw [← R.left_distrib, R.neg_add, ring_mul_zero]
  have h2 := congrArg (fun t => R.add t (R.neg (R.mul a b))) h
  rw [R.zero_add, R.add_assoc, ring_add_neg, ring_add_zero] at h2
  exact h2

private theorem ring_add4 (R : CommRing0) (a b c d : R.Carrier) :
    R.add (R.add a b) (R.add c d) = R.add (R.add a c) (R.add b d) := by
  rw [R.add_assoc, ← R.add_assoc b, R.add_comm b c, R.add_assoc c, ← R.add_assoc]

private theorem ring_eq_of_add_left (R : CommRing0) (c a b : R.Carrier)
    (h : R.add c a = R.add c b) : a = b := by
  have h2 := congrArg (fun t => R.add (R.neg c) t) h
  rw [← R.add_assoc, ← R.add_assoc, R.neg_add, R.zero_add, R.zero_add] at h2
  exact h2

private theorem ringSum_congr (R : CommRing0) (n : Nat) (f g : Nat → R.Carrier)
    (h : ∀ i, i < n → f i = g i) :
    ringSum R n f = ringSum R n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
      dsimp only [ringSum]
      rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

private theorem ringSum_succ_first (R : CommRing0) (n : Nat) (f : Nat → R.Carrier) :
    ringSum R (n + 1) f = R.add (f 0) (ringSum R n (fun i => f (i + 1))) := by
  induction n with
  | zero =>
      dsimp only [ringSum]
      rw [R.zero_add, ring_add_zero]
  | succ k ih =>
      change R.add (ringSum R (k + 1) f) (f (k + 1)) =
             R.add (f 0) (R.add (ringSum R k (fun i => f (i + 1))) (f (k + 1)))
      rw [ih, R.add_assoc]

/-- Product rule for Horner form of `polyDeriv0`:
`polyDeriv0Aux R (k + 1) cs y0 = polyEval0 R cs y0` shift identity:
specifically, `polyDeriv0Aux R (k + 1) cs y0 = R.add (polyEval0_shifted) ...`.
Even cleaner: prove directly that for any `k` and `cs`,
`polyDeriv0Aux R (k + 1) cs y0 = R.add (polyEval0Aux) ...`! -/
private def polyEval0Pow (R : CommRing0) (k : Nat) : PolyFPS R → R.Carrier → R.Carrier
  | [], _ => R.zero
  | c :: cs, y0 => R.add (R.mul (c 0) (ringPow R y0 k)) (polyEval0Pow R (k + 1) cs y0)

private theorem polyEval0Pow_succ (R : CommRing0) (k : Nat) (P : PolyFPS R) (y0 : R.Carrier) :
    polyEval0Pow R (k + 1) P y0 = R.mul y0 (polyEval0Pow R k P y0) := by
  induction P generalizing k with
  | nil => exact (ring_mul_zero R y0).symm
  | cons c cs ih =>
      dsimp only [polyEval0Pow]
      rw [ih (k + 1), R.left_distrib]
      have h1 : R.mul (c 0) (ringPow R y0 (k + 1)) = R.mul y0 (R.mul (c 0) (ringPow R y0 k)) := by
        dsimp only [ringPow]
        rw [R.mul_comm (ringPow R y0 k) y0, ← R.mul_assoc, R.mul_comm (c 0) y0, R.mul_assoc]
      rw [h1]

private theorem polyEval0Pow_zero (R : CommRing0) (P : PolyFPS R) (y0 : R.Carrier) :
    polyEval0Pow R 0 P y0 = polyEval0 R P y0 := by
  induction P with
  | nil => rfl
  | cons c cs ih =>
      dsimp only [polyEval0Pow, polyEval0, ringPow]
      rw [ring_mul_one, polyEval0Pow_succ R 0 cs y0, ih]

private theorem polyDeriv0Aux_succ (R : CommRing0) (k : Nat) (P : PolyFPS R) (y0 : R.Carrier) :
    polyDeriv0Aux R (k + 1) P y0 =
      R.add (polyEval0Pow R k P y0) (R.mul y0 (polyDeriv0Aux R k P y0)) := by
  induction P generalizing k with
  | nil =>
      dsimp only [polyDeriv0Aux, polyEval0Pow]
      rw [ring_mul_zero, R.zero_add]
  | cons c cs ih =>
      dsimp only [polyDeriv0Aux, polyEval0Pow]
      rw [ih (k + 1), R.left_distrib, ring_add4]
      congr 1
      have hk1 : k + 1 - 1 = k := Nat.add_sub_cancel k 1
      rw [hk1]
      dsimp only [ringNsmul]
      rw [ring_right_distrib, R.add_comm]
      congr 1
      cases k with
      | zero =>
          dsimp only [ringNsmul, ringPow]
          rw [ring_zero_mul, ring_zero_mul, ring_mul_zero]
      | succ m =>
          have hm : m + 1 - 1 = m := Nat.add_sub_cancel m 1
          rw [hm]
          dsimp only [ringPow]
          rw [R.mul_comm (ringPow R y0 m) y0, ← R.mul_assoc, R.mul_comm _ y0, R.mul_assoc]

/-- Exact Horner product rule for `polyDeriv0`:
`polyDeriv0 R (c :: cs) y0 = polyEval0 R cs y0 + y0 * polyDeriv0 R cs y0`. -/
private theorem polyDeriv0_cons (R : CommRing0) (c : FPS R) (cs : PolyFPS R) (y0 : R.Carrier) :
    polyDeriv0 R (c :: cs) y0 = R.add (polyEval0 R cs y0) (R.mul y0 (polyDeriv0 R cs y0)) := by
  cases cs with
  | nil =>
      dsimp only [polyDeriv0, polyDeriv0Aux, polyEval0]
      rw [ring_mul_zero, R.zero_add]
  | cons d ds =>
      dsimp only [polyDeriv0, polyDeriv0Aux, polyEval0, ringNsmul]
      change R.add (R.mul (R.add R.zero (d 0)) R.one) (polyDeriv0Aux R (1 + 1) ds y0) =
             R.add (R.add (d 0) (R.mul y0 (polyEval0 R ds y0))) (R.mul y0 (polyDeriv0Aux R 1 ds y0))
      rw [R.zero_add, ring_mul_one, polyDeriv0Aux_succ R 1 ds y0, polyEval0Pow_succ R 0 ds y0,
          polyEval0Pow_zero R ds y0, R.add_assoc]

/-- Constant term of `polyEvalFPS R P y` equals `polyEval0 R P (y 0)`. -/
private theorem polyEvalFPS_zero (R : CommRing0) (P : PolyFPS R) (y : FPS R) :
    polyEvalFPS R P y 0 = polyEval0 R P (y 0) := by
  induction P with
  | nil => rfl
  | cons c cs ih =>
      dsimp only [polyEvalFPS, polyEval0, fpsAdd, fpsMul, ringSum]
      rw [R.zero_add, ih]

/-- Locality of `fpsMul`: `(f * g) k` depends only on `f 0..k` and `g 0..k`. -/
private theorem fpsMul_congr (R : CommRing0) (f1 f2 g1 g2 : FPS R) (k : Nat)
    (hf : ∀ i, i ≤ k → f1 i = f2 i) (hg : ∀ i, i ≤ k → g1 i = g2 i) :
    fpsMul R f1 g1 k = fpsMul R f2 g2 k := by
  dsimp only [fpsMul]
  apply ringSum_congr
  intro i hi
  rw [hf i (Nat.le_of_lt_succ hi), hg (k - i) (Nat.sub_le k i)]

/-- Locality of `polyEvalFPS`: `(P(y, t))_k` depends only on `y 0..k`. -/
private theorem polyEvalFPS_congr (R : CommRing0) (P : PolyFPS R) (y1 y2 : FPS R) (k : Nat)
    (hy : ∀ i, i ≤ k → y1 i = y2 i) :
    polyEvalFPS R P y1 k = polyEvalFPS R P y2 k := by
  induction P generalizing k with
  | nil => rfl
  | cons c cs ih =>
      dsimp only [polyEvalFPS, fpsAdd]
      congr 1
      apply fpsMul_congr R y1 y2 (polyEvalFPS R cs y1) (polyEvalFPS R cs y2) k hy
      intro i hi
      exact ih i (fun j hj => hy j (Nat.le_trans hj hi))

/-- Linearization of `polyEvalFPS` at degree `n ≥ 1`:
if `y` and `z` agree at all indices `< n`, and `z n = 0`, then
`(P(y, t))_n = (P(z, t))_n + ∂_y P(y 0, 0) * y n`. -/
private theorem polyEvalFPS_linearize (R : CommRing0) (P : PolyFPS R) (y z : FPS R)
    (n : Nat) (hn : 1 ≤ n)
    (hagree : ∀ i, i < n → y i = z i)
    (hz : z n = R.zero) :
    polyEvalFPS R P y n =
      R.add (polyEvalFPS R P z n) (R.mul (polyDeriv0 R P (y 0)) (y n)) := by
  induction P with
  | nil =>
      dsimp only [polyEvalFPS, fpsZero, polyDeriv0]
      rw [ring_zero_mul, R.zero_add]
  | cons c cs ih =>
      dsimp only [polyEvalFPS, fpsAdd]
      rw [polyDeriv0_cons R c cs (y 0), ring_right_distrib]
      -- Expand fpsMul at n ≥ 1: split off i = 0 and i = n
      have hmul_split : ∀ (f g : FPS R),
          fpsMul R f g n =
            R.add (R.add (R.mul (f 0) (g n))
                         (ringSum R (n - 1) (fun j => R.mul (f (j + 1)) (g (n - (j + 1))))))
                  (R.mul (f n) (g 0)) := by
        intro f g
        dsimp only [fpsMul]
        have hn1 : n + 1 = (n - 1 + 1) + 1 := by omega
        rw [hn1]
        change R.add (ringSum R (n - 1 + 1) (fun i => R.mul (f i) (g (n - i))))
                     (R.mul (f (n - 1 + 1)) (g (n - (n - 1 + 1)))) = _
        rw [ringSum_succ_first]
        have hsub : n - 0 = n := Nat.sub_zero n
        have hsubn : n - (n - 1 + 1) = 0 := by omega
        have hn' : n - 1 + 1 = n := by omega
        rw [hsub, hsubn, hn']
      rw [hmul_split y (polyEvalFPS R cs y), hmul_split z (polyEvalFPS R cs z)]
      have hmid :
          ringSum R (n - 1) (fun j => R.mul (y (j + 1)) (polyEvalFPS R cs y (n - (j + 1)))) =
          ringSum R (n - 1) (fun j => R.mul (z (j + 1)) (polyEvalFPS R cs z (n - (j + 1)))) := by
        apply ringSum_congr
        intro j hj
        have hj1 : j + 1 < n := by omega
        have hj2 : n - (j + 1) < n := by omega
        rw [hagree (j + 1) hj1]
        congr 1
        exact polyEvalFPS_congr R cs y z (n - (j + 1)) (fun i hi => hagree i (Nat.lt_of_le_of_lt hi hj2))
      rw [hmid, ih, polyEvalFPS_zero R cs y, hagree 0 (by omega), hz, ring_zero_mul, ring_add_zero,
          R.left_distrib, R.mul_comm (y n) (polyEval0 R cs (z 0)),
          ← hagree 0 (by omega), R.mul_assoc (y 0)]
      -- Now both sides are pure rearrangements of 5 terms in R!
      let A1 := c n
      let A2 := R.mul (y 0) (polyEvalFPS R cs z n)
      let A3 := R.mul (y 0) (R.mul (polyDeriv0 R cs (y 0)) (y n))
      let A4 := ringSum R (n - 1) (fun j => R.mul (z (j + 1)) (polyEvalFPS R cs z (n - (j + 1))))
      let A5 := R.mul (polyEval0 R cs (y 0)) (y n)
      show R.add A1 (R.add (R.add (R.add A2 A3) A4) A5) =
           R.add (R.add A1 (R.add A2 A4)) (R.add A5 A3)
      rw [R.add_assoc A2 A3 A4, R.add_comm A3 A4, ← R.add_assoc A2 A4 A3,
          R.add_assoc (R.add A2 A4) A3 A5, R.add_comm A3 A5,
          ← R.add_assoc A1 (R.add A2 A4) (R.add A5 A3)]

/-- Recursive Hensel lifting approximation of degree `n`: agrees with the unique formal section
on indices `≤ n` and vanishes on indices `> n`. -/
private def henselStep (R : CommRing0) (P : PolyFPS R) (y0 v : R.Carrier) : Nat → FPS R
  | 0 => fpsConst R y0
  | n + 1 =>
      let prev := henselStep R P y0 v n
      let c := R.neg (R.mul v (polyEvalFPS R P prev (n + 1)))
      fun k => if k = n + 1 then c else prev k

private theorem henselStep_gt_zero (R : CommRing0) (P : PolyFPS R) (y0 v : R.Carrier) :
    ∀ (n k : Nat), n < k → henselStep R P y0 v n k = R.zero := by
  intro n
  induction n with
  | zero =>
      intro k hk
      cases k with
      | zero => omega
      | succ m => rfl
  | succ m ih =>
      intro k hk
      dsimp only [henselStep]
      have hne : k ≠ m + 1 := by omega
      rw [if_neg hne]
      exact ih k (by omega)

private theorem henselStep_stable (R : CommRing0) (P : PolyFPS R) (y0 v : R.Carrier) :
    ∀ (m n k : Nat), k ≤ m → m ≤ n →
      henselStep R P y0 v n k = henselStep R P y0 v m k := by
  intro m n
  induction n with
  | zero =>
      intro k _ hmn
      have hm0 : m = 0 := by omega
      subst hm0; rfl
  | succ j ih =>
      intro k hkm hmj
      match Nat.decEq m (j + 1) with
      | isTrue hm => subst hm; rfl
      | isFalse hm =>
        dsimp only [henselStep]
        have hne : k ≠ j + 1 := by omega
        rw [if_neg hne]
        exact ih k hkm (by omega)

private theorem part3_hensel_lifting (R : CommRing0) (P : PolyFPS R) (y0 : R.Carrier)
    (h0 : polyEval0 R P y0 = R.zero)
    (hunit : R.IsUnit (polyDeriv0 R P y0)) :
    ∃ y : FPS R, y 0 = y0 ∧ polyEvalFPS R P y = fpsZero R ∧
      ∀ y' : FPS R, y' 0 = y0 → polyEvalFPS R P y' = fpsZero R → y' = y := by
  rcases hunit with ⟨v, hv⟩
  let y : FPS R := fun k => henselStep R P y0 v k k
  have hy_agree : ∀ (n i : Nat), i ≤ n → y i = henselStep R P y0 v n i := fun n i hi =>
    (henselStep_stable R P y0 v i n i (Nat.le_refl i) hi).symm
  have hy0 : y 0 = y0 := rfl
  have hsol : polyEvalFPS R P y = fpsZero R := by
    apply funext
    intro n
    cases n with
    | zero =>
        rw [polyEvalFPS_zero, hy0, h0]; rfl
    | succ m =>
        have hlin := polyEvalFPS_linearize R P y (henselStep R P y0 v m) (m + 1) (Nat.succ_pos m)
          (fun i hi => hy_agree m i (Nat.le_of_lt_succ hi))
          (henselStep_gt_zero R P y0 v m (m + 1) (Nat.lt_succ_self m))
        rw [hlin, hy0]
        have hyn : y (m + 1) = R.neg (R.mul v (polyEvalFPS R P (henselStep R P y0 v m) (m + 1))) := by
          dsimp only [y, henselStep]
          rw [if_pos rfl]
        rw [hyn, ring_mul_neg, ← R.mul_assoc, hv, R.one_mul, ring_add_neg]; rfl
  refine ⟨y, hy0, hsol, ?_⟩
  intro y' hy'0 hy'sol
  apply funext
  intro n
  have hstrong : ∀ k : Nat, ∀ i : Nat, i ≤ k → y' i = y i := by
    intro k
    induction k with
    | zero =>
        intro i hi
        have hi0 : i = 0 := by omega
        subst hi0
        exact hy'0.trans hy0.symm
    | succ m ih =>
        intro i hi
        match Nat.decLe i m with
        | isTrue him => exact ih i him
        | isFalse him =>
          have him1 : i = m + 1 := by omega
          subst him1
          let z : FPS R := fun j => if j < m + 1 then y j else R.zero
          have hz_eq : ∀ j, j < m + 1 → y' j = z j := by
            intro j hj
            dsimp only [z]
            rw [if_pos hj]
            exact ih j (Nat.le_of_lt_succ hj)
          have hzy : ∀ j, j < m + 1 → y j = z j := by
            intro j hj
            dsimp only [z]
            rw [if_pos hj]
          have hzn : z (m + 1) = R.zero := by
            dsimp only [z]; rw [if_neg (Nat.lt_irrefl _)]
          have h1 := polyEvalFPS_linearize R P y' z (m + 1) (Nat.succ_pos m) hz_eq hzn
          have h2 := polyEvalFPS_linearize R P y z (m + 1) (Nat.succ_pos m) hzy hzn
          have heq1 : polyEvalFPS R P y' (m + 1) = R.zero := congrFun hy'sol (m + 1)
          have heq2 : polyEvalFPS R P y (m + 1) = R.zero := congrFun hsol (m + 1)
          rw [heq1, hy'0] at h1
          rw [heq2, hy0] at h2
          have hmul_eq : R.mul (polyDeriv0 R P y0) (y' (m + 1)) =
                         R.mul (polyDeriv0 R P y0) (y (m + 1)) :=
            ring_eq_of_add_left R (polyEvalFPS R P z (m + 1)) _ _ (h1.symm.trans h2)
          have hv' : R.mul v (polyDeriv0 R P y0) = R.one := by rw [R.mul_comm, hv]
          have hfin := congrArg (R.mul v) hmul_eq
          rw [← R.mul_assoc, ← R.mul_assoc, hv', R.one_mul, R.one_mul] at hfin
          exact hfin
  exact hstrong n n (Nat.le_refl n)

/-! ## Section 4: Concrete Nodal `I_1` Cubic & Multiplicity `m ≥ 2` Obstruction -/

private theorem part4_nodal_cubic_section :
    (nodalF0 0 0 = 0 ∧ nodalFx 0 0 = 0 ∧ nodalFy 0 0 = 0 ∧ nodalHessian 0 = -5) ∧
    (nodalF0 (-1) 0 = 0 ∧ intRing.IsUnit (nodalFy (-1) 0)) ∧
    (∃ y : FPS intRing, y 0 = (0 : Int) ∧ polyEvalFPS intRing nodalSlicePoly y = fpsZero intRing ∧
      y 1 = (-1 : Int) ∧ y 2 = (1 : Int) ∧ y 3 = (-2 : Int) ∧
      ∀ y' : FPS intRing, y' 0 = (0 : Int) → polyEvalFPS intRing nodalSlicePoly y' = fpsZero intRing → y' = y) := by
  have hnode : nodalF0 0 0 = 0 ∧ nodalFx 0 0 = 0 ∧ nodalFy 0 0 = 0 ∧ nodalHessian 0 = -5 := by
    exact ⟨rfl, rfl, rfl, rfl⟩
  have hsm : nodalF0 (-1) 0 = 0 ∧ intRing.IsUnit (nodalFy (-1) 0) :=
    ⟨rfl, ⟨(-1 : Int), rfl⟩⟩
  have h0 : polyEval0 intRing nodalSlicePoly (0 : Int) = intRing.zero := rfl
  have hunit : intRing.IsUnit (polyDeriv0 intRing nodalSlicePoly (0 : Int)) :=
    ⟨(-1 : Int), rfl⟩
  rcases part3_hensel_lifting intRing nodalSlicePoly (0 : Int) h0 hunit with ⟨y, hy0, hsol, huniq⟩
  have hstep : ∀ n : Nat,
      intRing.add (fpsNeg intRing (fpsT intRing) n)
        (intRing.add (fpsMul intRing y (fpsConst intRing (-1 : Int)) n)
                     (fpsMul intRing y (fpsMul intRing y (fpsOne intRing)) n)) = intRing.zero := by
    intro n
    have hn := congrFun hsol n
    dsimp only [nodalSlicePoly, polyEvalFPS, fpsAdd, fpsZero] at hn
    have hzero : fpsMul intRing y (fpsZero intRing) = fpsZero intRing := by
      apply funext; intro k
      dsimp only [fpsMul, fpsZero]
      have hsum : ∀ m : Nat, ringSum intRing m (fun i => intRing.mul (y i) intRing.zero) = intRing.zero := by
        intro m
        induction m with
        | zero => rfl
        | succ j ih =>
            dsimp only [ringSum]
            rw [ih, ring_mul_zero, intRing.zero_add]
      exact hsum (k + 1)
    have hadd0 : fpsAdd intRing (fpsOne intRing) (fpsMul intRing y (fpsZero intRing)) = fpsOne intRing := by
      rw [hzero]; apply funext; intro k; dsimp only [fpsAdd, fpsZero]; exact ring_add_zero intRing _
    have hdist : ∀ (f g h : FPS intRing) (k : Nat),
        fpsMul intRing f (fpsAdd intRing g h) k =
        intRing.add (fpsMul intRing f g k) (fpsMul intRing f h k) := by
      intro f g h k
      dsimp only [fpsMul, fpsAdd]
      have hsum : ∀ m : Nat,
          ringSum intRing m (fun i => intRing.mul (f i) (intRing.add (g (k - i)) (h (k - i)))) =
          intRing.add (ringSum intRing m (fun i => intRing.mul (f i) (g (k - i))))
                      (ringSum intRing m (fun i => intRing.mul (f i) (h (k - i)))) := by
        intro m
        induction m with
        | zero => exact (intRing.zero_add intRing.zero).symm
        | succ j ih =>
            dsimp only [ringSum]
            rw [ih, intRing.left_distrib, ring_add4]
      exact hsum (k + 1)
    rw [hadd0, hdist] at hn
    exact hn
  have hmul_c : ∀ (c : Int) (k : Nat),
      fpsMul intRing y (fpsConst intRing c) k = intRing.mul (y k) c := by
    intro c k
    dsimp only [fpsMul, ringSum]
    have hsub : k - k = 0 := Nat.sub_self k
    rw [hsub]
    have hprev : ∀ m : Nat, m ≤ k →
        ringSum intRing m (fun i => intRing.mul (y i) (fpsConst intRing c (k - i))) = intRing.zero := by
      intro m hm
      induction m with
      | zero => rfl
      | succ j ih =>
          dsimp only [ringSum]
          rw [ih (Nat.le_of_succ_le hm)]
          have hpos : ∃ d, k - j = d + 1 := ⟨k - j - 1, by omega⟩
          rcases hpos with ⟨d, hd⟩
          rw [hd]
          dsimp only [fpsConst]
          rw [ring_mul_zero, intRing.zero_add]
    rw [hprev k (Nat.le_refl k), intRing.zero_add]
    rfl
  have hmul_one : fpsMul intRing y (fpsOne intRing) = y := by
    apply funext; intro k
    have h := hmul_c (1 : Int) k
    change fpsMul intRing y (fpsConst intRing (1 : Int)) k = y k
    rw [h]; exact ring_mul_one intRing (y k)
  have hy1 : y 1 = (-1 : Int) := by
    have h := hstep 1
    rw [hmul_c (-1 : Int) 1, hmul_one] at h
    dsimp only [fpsNeg, fpsT, fpsMul, ringSum] at h
    rw [hy0] at h
    let v1 : Int := y 1
    change (-1 : Int) + (v1 * (-1) + (0 + (0 * v1) + (v1 * 0))) = 0 at h
    change v1 = -1; omega
  have hy2 : y 2 = (1 : Int) := by
    have h := hstep 2
    rw [hmul_c (-1 : Int) 2, hmul_one] at h
    dsimp only [fpsNeg, fpsT, fpsMul, ringSum] at h
    rw [hy0, hy1] at h
    let v2 : Int := y 2
    change (0 : Int) + (v2 * (-1) + (0 + (0 * v2) + ((-1) * (-1)) + (v2 * 0))) = 0 at h
    change v2 = 1; omega
  have hy3 : y 3 = (-2 : Int) := by
    have h := hstep 3
    rw [hmul_c (-1 : Int) 3, hmul_one] at h
    dsimp only [fpsNeg, fpsT, fpsMul, ringSum] at h
    rw [hy0, hy1, hy2] at h
    let v3 : Int := y 3
    change (0 : Int) + (v3 * (-1) + (0 + (0 * v3) + ((-1) * 1) + (1 * (-1)) + (v3 * 0))) = 0 at h
    change v3 = -2; omega
  exact ⟨hnode, hsm, ⟨y, hy0, hsol, hy1, hy2, hy3, huniq⟩⟩

private theorem int_fpsPow_zero (a : FPS intRing) (m : Nat) :
    fpsPow intRing a m 0 = ringPow intRing (a 0) m := by
  induction m with
  | zero => rfl
  | succ k ih =>
      dsimp only [fpsPow, fpsMul, ringSum, ringPow]
      rw [intRing.zero_add, ih]

private theorem int_ringPow_eq_zero (c : Int) (m : Nat) (hm : 1 ≤ m)
    (h : ringPow intRing c m = intRing.zero) : c = (0 : Int) := by
  induction m with
  | zero => omega
  | succ k ih =>
      cases k with
      | zero =>
          dsimp only [ringPow] at h
          exact (intRing.one_mul c).symm.trans h
      | succ j =>
          dsimp only [ringPow] at h
          have h' : Int.mul (ringPow intRing c (j + 1)) c = (0 : Int) := h
          rcases Int.mul_eq_zero.mp h' with h1 | h2
          · exact ih (Nat.succ_pos j) h1
          · exact h2

private theorem part4_multiplicity_obstruction (m : Nat) (hm : 2 ≤ m) :
    (¬ ∃ a : FPS intRing, fpsPow intRing a m = fpsT intRing) ∧
    (¬ ∃ k : Nat, m * k = 1) := by
  constructor
  · rintro ⟨a, ha⟩
    have h0 : fpsPow intRing a m 0 = intRing.zero := congrFun ha 0
    rw [int_fpsPow_zero] at h0
    have ha0 : a 0 = (0 : Int) := int_ringPow_eq_zero (a 0) m (by omega) h0
    have hm2 : ∃ j : Nat, m = j + 2 := ⟨m - 2, by omega⟩
    rcases hm2 with ⟨j, rfl⟩
    have h1 : fpsPow intRing a (j + 2) 1 = intRing.one := congrFun ha 1
    have hpow0 : fpsPow intRing a (j + 1) 0 = intRing.zero := by
      rw [int_fpsPow_zero]
      dsimp only [ringPow]
      rw [ha0]
      exact ring_mul_zero intRing _
    change intRing.add (intRing.add intRing.zero (intRing.mul (fpsPow intRing a (j + 1) 0) (a 1)))
             (intRing.mul (fpsPow intRing a (j + 1) 1) (a 0)) = intRing.one at h1
    rw [hpow0, ha0] at h1
    let a1 : Int := a 1
    let p1 : Int := fpsPow intRing a (j + 1) 1
    change (0 : Int) + (0 * a1) + (p1 * 0) = 1 at h1
    omega
  · rintro ⟨k, hk⟩
    cases k with
    | zero => rw [Nat.mul_zero] at hk; omega
    | succ j =>
        have : 2 ≤ m * (j + 1) := by
          rw [Nat.mul_succ]; omega
        omega

end OMA.P_mo_487625

theorem OMA.solution : type_of% @OMA.S_mo_487625.main :=
  ⟨OMA.P_mo_487625.part1_i1_monodromy,
   OMA.P_mo_487625.part2_mayer_vietoris_vanishing,
   OMA.P_mo_487625.part2_exp_seq_iso,
   OMA.P_mo_487625.part2_concrete_witness,
   OMA.P_mo_487625.part3_hensel_lifting,
   OMA.P_mo_487625.part4_nodal_cubic_section,
   OMA.P_mo_487625.part4_multiplicity_obstruction⟩
