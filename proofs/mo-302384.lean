import OMAStatements.S_mo_302384
import Mathlib.Init

open OMA.S_mo_302384

/-!
# Proof of `mo-302384`
*Exceptional divisor of the Hilbert-Chow morphism of the punctual Hilbert scheme*

We prove all three parts of `OMA.S_mo_302384.main` constructively from first principles:
1. For any Čech cover `U` and any simply ramified `ℤ/2`-double cover `D : DoubleCover U`:
   - `τ_i(s) - s ∈ (t_i)` for all `s ∈ S_i`;
   - `doubleCoverNorm D i (D.t i) = -D.e i`;
   - `D.tTrans` satisfies the Čech cocycle condition (by cancelling the non-zerodivisor `t_k`
     and applying injectivity of `pi3`), giving `F ∈ CechPic U` with `F ⊗ F = [O_U(branchDiv D)]`.
2. Over any commutative ring `R` with `2 * inv2 = 1`, the trace-zero element `w = (b, 2)` in
   `R[x]/(x² + b x + c)` spans `ker(tr)` and squares to `(b² - 4c, 0)`.
3. We explicitly construct `blowupCover : DoubleCover hilb2Cover` modeling
   `π : Bl_0(𝔸²) → (𝔸²)^[2]_0` over `𝔽₃`, and prove by lexicographic leading-monomial analysis
   in `𝔽₃[e, u]` that every unit of `poly2NonnegRing` is a nonzero constant, establishing
   `F ≠ picOne hilb2Cover` and `divClass hilb2Cover (branchDiv blowupCover) ≠ picOne hilb2Cover`.
-/

/-! ### Section 1: Basic Commutative Ring Lemmas -/

private theorem ring_add_zero (R : CommRingData) (x : R.El) : R.add x R.zero = x := by
  rw [R.add_comm, R.zero_add]

private theorem ring_add_neg (R : CommRingData) (x : R.El) : R.add x (R.neg x) = R.zero := by
  rw [R.add_comm, R.add_left_neg]

private theorem ring_mul_one (R : CommRingData) (x : R.El) : R.mul x R.one = x := by
  rw [R.mul_comm, R.one_mul]

private theorem ring_right_distrib (R : CommRingData) (a b c : R.El) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private theorem ring_add_cancel_left (R : CommRingData) (a b c : R.El)
    (h : R.add a b = R.add a c) : b = c := by
  calc b = R.add R.zero b := (R.zero_add b).symm
    _ = R.add (R.add (R.neg a) a) b := by rw [R.add_left_neg]
    _ = R.add (R.neg a) (R.add a b) := R.add_assoc _ _ _
    _ = R.add (R.neg a) (R.add a c) := by rw [h]
    _ = R.add (R.add (R.neg a) a) c := (R.add_assoc _ _ _).symm
    _ = R.add R.zero c := by rw [R.add_left_neg]
    _ = c := R.zero_add c

private theorem ring_neg_unique (R : CommRingData) (a b : R.El)
    (h : R.add a b = R.zero) : b = R.neg a := by
  apply ring_add_cancel_left R a
  rw [h, ring_add_neg]

private theorem ring_zero_mul (R : CommRingData) (x : R.El) : R.mul R.zero x = R.zero := by
  apply ring_add_cancel_left R (R.mul R.zero x)
  rw [← ring_right_distrib, R.zero_add, ring_add_zero]

private theorem ring_neg_mul (R : CommRingData) (a b : R.El) :
    R.mul (R.neg a) b = R.neg (R.mul a b) := by
  apply ring_neg_unique
  rw [← ring_right_distrib, ring_add_neg, ring_zero_mul]

private theorem ring_mul_neg (R : CommRingData) (a b : R.El) :
    R.mul a (R.neg b) = R.neg (R.mul a b) := by
  rw [R.mul_comm, ring_neg_mul, R.mul_comm]

private theorem ring_neg_add (R : CommRingData) (a b : R.El) :
    R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  symm; apply ring_neg_unique
  calc R.add (R.add a b) (R.add (R.neg a) (R.neg b))
      = R.add a (R.add b (R.add (R.neg a) (R.neg b))) := R.add_assoc _ _ _
    _ = R.add a (R.add (R.add b (R.neg a)) (R.neg b)) := by rw [R.add_assoc b]
    _ = R.add a (R.add (R.add (R.neg a) b) (R.neg b)) := by rw [R.add_comm b (R.neg a)]
    _ = R.add a (R.add (R.neg a) (R.add b (R.neg b))) := by rw [R.add_assoc (R.neg a)]
    _ = R.add a (R.add (R.neg a) R.zero) := by rw [ring_add_neg]
    _ = R.add a (R.neg a) := by rw [ring_add_zero]
    _ = R.zero := ring_add_neg R a

private theorem ring_hom_zero {R S : CommRingData} (f : RingHomData R S) :
    f.toFun R.zero = S.zero := by
  apply ring_add_cancel_left S (f.toFun R.zero)
  rw [← f.map_add, R.zero_add, ring_add_zero]

/-! ### Section 2: Part 1 — General Simply Ramified `ℤ/2`-Double Cover Theorem -/

private theorem doubleCover_tau_mod_t {U : CechCover} (D : DoubleCover U) (i : U.Idx)
    (s : (D.S i).El) :
    ∃ q : (D.S i).El,
      (D.S i).add ((D.tau i).toFun s) ((D.S i).neg s) = (D.S i).mul q (D.t i) := by
  let S := D.S i
  let pa := (D.pi i).toFun (D.evenPart i s)
  let pb := (D.pi i).toFun (D.oddPart i s)
  refine ⟨S.neg (S.add pb pb), ?_⟩
  have hs : s = S.add pa (S.mul pb (D.t i)) := D.decomp i s
  have htau : (D.tau i).toFun s = S.add pa (S.neg (S.mul pb (D.t i))) := by
    have h1 : (D.tau i).toFun s = (D.tau i).toFun (S.add pa (S.mul pb (D.t i))) := congrArg (D.tau i).toFun hs
    rw [h1, (D.tau i).map_add, (D.tau i).map_mul, D.tau_pi, D.tau_pi, D.tau_t, ring_mul_neg]
  have hneg : S.neg s = S.add (S.neg pa) (S.neg (S.mul pb (D.t i))) := by
    have h1 : S.neg s = S.neg (S.add pa (S.mul pb (D.t i))) := congrArg S.neg hs
    rw [h1, ring_neg_add]
  rw [htau, hneg, ring_neg_mul, ring_right_distrib, ring_neg_add]
  generalize S.mul pb (D.t i) = x
  calc S.add (S.add pa (S.neg x)) (S.add (S.neg pa) (S.neg x))
      = S.add pa (S.add (S.neg x) (S.add (S.neg pa) (S.neg x))) := S.add_assoc _ _ _
    _ = S.add pa (S.add (S.add (S.neg x) (S.neg pa)) (S.neg x)) := by rw [S.add_assoc (S.neg x)]
    _ = S.add pa (S.add (S.add (S.neg pa) (S.neg x)) (S.neg x)) := by rw [S.add_comm (S.neg x) (S.neg pa)]
    _ = S.add pa (S.add (S.neg pa) (S.add (S.neg x) (S.neg x))) := by rw [S.add_assoc (S.neg pa)]
    _ = S.add (S.add pa (S.neg pa)) (S.add (S.neg x) (S.neg x)) := (S.add_assoc _ _ _).symm
    _ = S.add S.zero (S.add (S.neg x) (S.neg x)) := by rw [ring_add_neg]
    _ = S.add (S.neg x) (S.neg x) := S.zero_add _

private theorem doubleCover_norm_t {U : CechCover} (D : DoubleCover U) (i : U.Idx) :
    doubleCoverNorm D i (D.t i) = (U.R i).neg (D.e i) := by
  have heq : (D.S i).add ((D.pi i).toFun (D.evenPart i (D.t i)))
      ((D.S i).mul ((D.pi i).toFun (D.oddPart i (D.t i))) (D.t i)) =
      (D.S i).add ((D.pi i).toFun (U.R i).zero)
      ((D.S i).mul ((D.pi i).toFun (U.R i).one) (D.t i)) := by
    rw [← D.decomp i (D.t i), ring_hom_zero, (D.pi i).map_one, (D.S i).one_mul, (D.S i).zero_add]
  have huniq := D.decomp_unique i _ _ _ _ heq
  unfold doubleCoverNorm; dsimp only
  rw [huniq.1, huniq.2, ring_zero_mul, (U.R i).one_mul, (U.R i).one_mul, (U.R i).zero_add]

private def tCocycle {U : CechCover} (D : DoubleCover U) : CechCocycle U where
  g := D.tTrans
  cocycle i j k := by
    apply D.pi3_inj i j k
    apply D.t_nzd3 i j k
    let S := D.S3 i j k
    let tk := (D.sRes13 i j k).toFun ((D.sResR i k).toFun (D.t k))
    have hL : S.mul tk ((D.pi3 i j k).toFun
        ((U.R3 i j k).mul ((U.res12 i j k).toFun (D.tTrans i j).val)
                          ((U.res23 i j k).toFun (D.tTrans j k).val))) =
        (D.sRes13 i j k).toFun ((D.sResL i k).toFun (D.t i)) := by
      rw [(D.pi3 i j k).map_mul, ← D.pi3_compat12, ← D.pi3_compat23]
      calc S.mul tk (S.mul ((D.sRes12 i j k).toFun ((D.pi2 i j).toFun (D.tTrans i j).val))
                           ((D.sRes23 i j k).toFun ((D.pi2 j k).toFun (D.tTrans j k).val)))
          = S.mul ((D.sRes12 i j k).toFun ((D.pi2 i j).toFun (D.tTrans i j).val))
                  (S.mul ((D.sRes23 i j k).toFun ((D.pi2 j k).toFun (D.tTrans j k).val)) tk) := by
            rw [S.mul_comm tk, S.mul_assoc]
        _ = S.mul ((D.sRes12 i j k).toFun ((D.pi2 i j).toFun (D.tTrans i j).val))
                  ((D.sRes23 i j k).toFun ((D.S2 j k).mul ((D.pi2 j k).toFun (D.tTrans j k).val)
                                                           ((D.sResR j k).toFun (D.t k)))) := by
            rw [(D.sRes23 i j k).map_mul, D.s_compatR i j k (D.t k)]
        _ = S.mul ((D.sRes12 i j k).toFun ((D.pi2 i j).toFun (D.tTrans i j).val))
                  ((D.sRes23 i j k).toFun ((D.sResL j k).toFun (D.t j))) := by
            rw [← D.t_glue j k]
        _ = S.mul ((D.sRes12 i j k).toFun ((D.pi2 i j).toFun (D.tTrans i j).val))
                  ((D.sRes12 i j k).toFun ((D.sResR i j).toFun (D.t j))) := by
            rw [← D.s_compatM i j k (D.t j)]
        _ = (D.sRes12 i j k).toFun ((D.sResL i j).toFun (D.t i)) := by
            rw [← (D.sRes12 i j k).map_mul, ← D.t_glue i j]
        _ = (D.sRes13 i j k).toFun ((D.sResL i k).toFun (D.t i)) := D.s_compatL i j k (D.t i)
    have hR : S.mul tk ((D.pi3 i j k).toFun ((U.res13 i j k).toFun (D.tTrans i k).val)) =
        (D.sRes13 i j k).toFun ((D.sResL i k).toFun (D.t i)) := by
      rw [← D.pi3_compat13, S.mul_comm, ← (D.sRes13 i j k).map_mul, ← D.t_glue i k]
    rw [hL, hR]

private theorem doubleCover_pic_sq {U : CechCover} (D : DoubleCover U) :
    picMul U (Quot.mk (CechRel U) (tCocycle D)) (Quot.mk (CechRel U) (tCocycle D)) =
    divClass U (branchDiv D) := rfl

/-! ### Section 3: Part 2 — Universal Length-2 Subscheme Discriminant Theorem -/

private theorem universal_quad_disc (R : CommRingData) (inv2 b c : R.El)
    (h2 : R.mul (R.add R.one R.one) inv2 = R.one) :
    let w : R.El × R.El := (b, R.add R.one R.one)
    quadTrace R b w = R.zero ∧
    quadMul R b c w w = (quadDisc R b c, R.zero) ∧
    (∀ p : R.El × R.El, quadTrace R b p = R.zero →
      ∃ r : R.El, p = (R.mul r w.1, R.mul r w.2)) := by
  let two := R.add R.one R.one
  have htwo_mul : ∀ x : R.El, R.mul two x = R.add x x := fun x => by
    dsimp only [two]; rw [ring_right_distrib, R.one_mul]
  have hmul_two : ∀ x : R.El, R.mul x two = R.add x x := fun x => by
    rw [R.mul_comm, htwo_mul]
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [quadTrace]
    rw [hmul_two b, ring_add_neg]
  · dsimp only [quadMul, quadDisc]
    apply Prod.ext
    · dsimp only
      have h4 : R.mul c (R.mul two two) = R.mul (R.add two two) c := by
        rw [R.mul_comm c, htwo_mul two]
      rw [h4]
    · dsimp only
      have h4b : R.mul b (R.mul two two) = R.add (R.mul b two) (R.mul two b) := by
        rw [htwo_mul two, R.left_distrib, R.mul_comm b two]
      rw [h4b, ring_add_neg]
  · intro p hp
    refine ⟨R.mul p.2 inv2, ?_⟩
    apply Prod.ext
    · dsimp only
      have hbp : R.add p.1 p.1 = R.mul b p.2 := by
        have h0 := hp
        dsimp only [quadTrace] at h0
        have hneg : R.neg (R.mul b p.2) = R.neg (R.add p.1 p.1) := ring_neg_unique R _ _ h0
        apply ring_add_cancel_left R (R.neg (R.mul b p.2))
        rw [R.add_left_neg, hneg, R.add_left_neg]
      calc p.1 = R.mul R.one p.1 := (R.one_mul p.1).symm
        _ = R.mul (R.mul inv2 two) p.1 := by rw [R.mul_comm inv2 two, h2]
        _ = R.mul inv2 (R.mul two p.1) := R.mul_assoc _ _ _
        _ = R.mul inv2 (R.add p.1 p.1) := by rw [htwo_mul]
        _ = R.mul inv2 (R.mul b p.2) := by rw [hbp]
        _ = R.mul inv2 (R.mul p.2 b) := by rw [R.mul_comm b p.2]
        _ = R.mul (R.mul inv2 p.2) b := (R.mul_assoc _ _ _).symm
        _ = R.mul (R.mul p.2 inv2) b := by rw [R.mul_comm inv2 p.2]
    · dsimp only
      calc p.2 = R.mul p.2 R.one := (ring_mul_one R p.2).symm
        _ = R.mul p.2 (R.mul inv2 two) := by rw [R.mul_comm inv2 two, h2]
        _ = R.mul (R.mul p.2 inv2) two := (R.mul_assoc _ _ _).symm

/-! ### Section 4: `sumFin3` & `Poly2` Helper Lemmas for Concrete Blowup Witness -/

private theorem pSum_zero (n : Nat) (f : Nat → Fin 3)
    (h : ∀ k, k < n → f k = ⟨0, by decide⟩) : sumFin3 n f = ⟨0, by decide⟩ := by
  induction n with
  | zero => rfl
  | succ m ih =>
    apply Fin.ext; dsimp only [sumFin3]
    rw [ih (fun k hk => h k (by omega)), h m (by omega)]; rfl

private theorem pSum_congr (n : Nat) (f g : Nat → Fin 3)
    (h : ∀ k, k < n → f k = g k) : sumFin3 n f = sumFin3 n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    apply Fin.ext; dsimp only [sumFin3]
    rw [ih (fun k hk => h k (by omega)), h m (by omega)]

private theorem pSum_split (m n : Nat) (f : Nat → Fin 3) :
    sumFin3 (m + n) f =
    ⟨((sumFin3 m f).val + (sumFin3 n (fun k => f (m + k))).val) % 3, Nat.mod_lt _ (by decide)⟩ := by
  induction n with
  | zero =>
    simp only [Nat.add_zero]; apply Fin.ext; dsimp only [sumFin3]
    have := (sumFin3 m f).isLt; omega
  | succ k ih =>
    have h1 : m + (k + 1) = (m + k) + 1 := by omega
    rw [h1]; apply Fin.ext; dsimp only [sumFin3]
    have hih := congrArg Fin.val ih; dsimp only at hih; rw [hih]
    simp only [Nat.add_mod_mod, Nat.mod_add_mod]; congr 1; omega

private theorem pSum_rev (n : Nat) (f : Nat → Fin 3) :
    sumFin3 n (fun k => f (n - 1 - k)) = sumFin3 n f := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have h1 : m + 1 = 1 + m := by omega
    have hsp := pSum_split 1 m (fun k => f (m - k))
    rw [← h1] at hsp
    have h2 : sumFin3 (m + 1) (fun k => f (m + 1 - 1 - k)) =
        sumFin3 (m + 1) (fun k => f (m - k)) :=
      pSum_congr (m + 1) _ _ (fun _ _ => rfl)
    rw [h2, hsp]
    have htail : sumFin3 m (fun k => f (m - (1 + k))) = sumFin3 m f := by
      rw [← ih]
      exact pSum_congr m _ _ (fun k _ => by congr 1; omega)
    rw [htail]; apply Fin.ext; dsimp only [sumFin3]
    have hm0 : m - 0 = m := by omega
    rw [hm0]; simp only [Nat.zero_add, Nat.mod_add_mod]; congr 1; omega

private theorem pSum_single (n i : Nat) (f : Nat → Fin 3) (hi : i < n)
    (h0 : ∀ k, k < n → k ≠ i → f k = ⟨0, by decide⟩) :
    sumFin3 n f = f i := by
  have hlen : n = i + (1 + (n - i - 1)) := by omega
  rw [hlen, pSum_split, pSum_split]
  have hL : sumFin3 i f = ⟨0, by decide⟩ := pSum_zero i f (fun k hk => h0 k (by omega) (by omega))
  have hR : sumFin3 (n - i - 1) (fun k => f (i + (1 + k))) = ⟨0, by decide⟩ :=
    pSum_zero _ _ (fun k hk => h0 (i + (1 + k)) (by omega) (by omega))
  rw [hL, hR]
  apply Fin.ext; dsimp only [sumFin3]
  have hi0 : i + 0 = i := by omega
  rw [hi0]
  have hlt := (f i).isLt
  omega

private theorem pSum_even (k : Nat) (f : Nat → Fin 3)
    (hodd : ∀ a, a % 2 = 1 → f a = ⟨0, by decide⟩) :
    sumFin3 (2 * k + 1) f = sumFin3 (k + 1) (fun j => f (2 * j)) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    have h1 : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
    rw [h1]
    have hstep : sumFin3 ((2 * m + 1) + 2) f =
        ⟨((((sumFin3 (2 * m + 1) f).val + (f (2 * m + 1)).val) % 3) + (f (2 * m + 2)).val) % 3,
         Nat.mod_lt _ (by decide)⟩ := rfl
    rw [hstep, ih, hodd (2 * m + 1) (by omega)]
    apply Fin.ext; dsimp only [sumFin3]
    have hev : 2 * m + 2 = 2 * (m + 1) := by omega
    rw [hev]
    have hlt1 := (sumFin3 (m + 1) (fun j => f (2 * j))).isLt
    have hlt2 := (f (2 * (m + 1))).isLt
    omega

private theorem pSum_neg (n : Nat) (f : Nat → Fin 3) :
    sumFin3 n (fun k => ⟨(3 - (f k).val) % 3, Nat.mod_lt _ (by decide)⟩) =
    ⟨(3 - (sumFin3 n f).val) % 3, Nat.mod_lt _ (by decide)⟩ := by
  induction n with
  | zero => apply Fin.ext; dsimp only [sumFin3]
  | succ m ih =>
    apply Fin.ext; dsimp only [sumFin3]
    have hih := congrArg Fin.val ih; dsimp only at hih; rw [hih]
    have h1 := (sumFin3 m f).isLt; have h2 := (f m).isLt; omega

private theorem pSumInt_widen (B1 B2 : Nat) (f : Int → Fin 3)
    (hf : ∀ z, z < -(B1 : Int) ∨ z > (B1 : Int) → f z = ⟨0, by decide⟩)
    (hle : B1 ≤ B2) :
    sumInt3 (-(B2 : Int)) (2 * B2 + 1) f = sumInt3 (-(B1 : Int)) (2 * B1 + 1) f := by
  unfold sumInt3
  let d := B2 - B1
  have hlen : 2 * B2 + 1 = d + ((2 * B1 + 1) + d) := by omega
  rw [hlen, pSum_split, pSum_split]
  have hleft : sumFin3 d (fun k => f (-(B2 : Int) + (k : Int))) = ⟨0, by decide⟩ :=
    pSum_zero d _ (fun k hk => hf _ (Or.inl (by omega)))
  have hright : sumFin3 d (fun k => f (-(B2 : Int) + ((d + ((2 * B1 + 1) + k) : Nat) : Int))) =
      ⟨0, by decide⟩ :=
    pSum_zero d _ (fun k _ => hf _ (Or.inr (by omega)))
  have hmid : sumFin3 (2 * B1 + 1) (fun k => f (-(B2 : Int) + ((d + k : Nat) : Int))) =
      sumFin3 (2 * B1 + 1) (fun k => f (-(B1 : Int) + (k : Int))) :=
    pSum_congr (2 * B1 + 1) _ _ (fun k _ => by
      have hz : -(B2 : Int) + ((d + k : Nat) : Int) = -(B1 : Int) + (k : Int) := by omega
      rw [hz])
  rw [hleft, hright, hmid]
  apply Fin.ext; dsimp only
  have hlt := (sumFin3 (2 * B1 + 1) (fun k => f (-(B1 : Int) + (k : Int)))).isLt
  omega

private theorem pSumInt_shift (B : Nat) (s : Int) (f : Int → Fin 3)
    (hf : ∀ z, z < -(B : Int) ∨ z > (B : Int) → f z = ⟨0, by decide⟩) :
    sumInt3 (-((B + s.natAbs : Nat) : Int)) (2 * (B + s.natAbs) + 1) (fun z => f (z - s)) =
    sumInt3 (-(B : Int)) (2 * B + 1) f := by
  unfold sumInt3
  let d1 : Nat := Int.toNat ((s.natAbs : Int) + s)
  let d2 : Nat := Int.toNat ((s.natAbs : Int) - s)
  have hd1 : (d1 : Int) = (s.natAbs : Int) + s := by omega
  have hd2 : (d2 : Int) = (s.natAbs : Int) - s := by omega
  have hlen : 2 * (B + s.natAbs) + 1 = d1 + ((2 * B + 1) + d2) := by omega
  rw [hlen, pSum_split, pSum_split]
  have hleft : sumFin3 d1 (fun k => f (-((B + s.natAbs : Nat) : Int) + (k : Int) - s)) = ⟨0, by decide⟩ :=
    pSum_zero d1 _ (fun k hk => hf _ (Or.inl (by omega)))
  have hright : sumFin3 d2 (fun k => f (-((B + s.natAbs : Nat) : Int) + ((d1 + ((2 * B + 1) + k) : Nat) : Int) - s)) =
      ⟨0, by decide⟩ :=
    pSum_zero d2 _ (fun k _ => hf _ (Or.inr (by omega)))
  have hmid : sumFin3 (2 * B + 1) (fun k => f (-((B + s.natAbs : Nat) : Int) + ((d1 + k : Nat) : Int) - s)) =
      sumFin3 (2 * B + 1) (fun k => f (-(B : Int) + (k : Int))) :=
    pSum_congr (2 * B + 1) _ _ (fun k _ => by
      have hz : -((B + s.natAbs : Nat) : Int) + ((d1 + k : Nat) : Int) - s = -(B : Int) + (k : Int) := by omega
      rw [hz])
  rw [hleft, hright, hmid]
  apply Fin.ext; dsimp only
  have hlt := (sumFin3 (2 * B + 1) (fun k => f (-(B : Int) + (k : Int)))).isLt
  omega

private theorem pSumInt_neg (B : Nat) (f : Int → Fin 3) :
    sumInt3 (-(B : Int)) (2 * B + 1) (fun z => f (-z)) =
    sumInt3 (-(B : Int)) (2 * B + 1) f := by
  unfold sumInt3
  rw [← pSum_rev (2 * B + 1) (fun k => f (-(B : Int) + (k : Int)))]
  exact pSum_congr (2 * B + 1) _ _ (fun k hk => by dsimp only; congr 1; omega)

private theorem pSumInt_single (B : Nat) (j : Int) (f : Int → Fin 3)
    (hj : -(B : Int) ≤ j ∧ j ≤ (B : Int))
    (h0 : ∀ z, -(B : Int) ≤ z → z ≤ (B : Int) → z ≠ j → f z = ⟨0, by decide⟩) :
    sumInt3 (-(B : Int)) (2 * B + 1) f = f j := by
  unfold sumInt3
  let idx : Nat := Int.toNat (j + (B : Int))
  have hidx : (idx : Int) = j + (B : Int) := by omega
  have hlt : idx < 2 * B + 1 := by omega
  rw [pSum_single (2 * B + 1) idx (fun k => f (-(B : Int) + (k : Int))) hlt
        (fun k hk hne => h0 (-(B : Int) + (k : Int)) (by omega) (by omega) (by omega))]
  have heq : -(B : Int) + (idx : Int) = j := by omega
  rw [heq]

private theorem poly2_ext (x y : Poly2) (h : ∀ m n, poly2Coeff x m n = poly2Coeff y m n) :
    x = y := by
  induction x using Quot.ind with | _ p =>
  induction y using Quot.ind with | _ q =>
  apply Quot.sound; funext m n; exact h m n

private theorem poly2Nonneg_ext (x y : Poly2Nonneg)
    (h : ∀ m n, poly2Coeff x.1 m n = poly2Coeff y.1 m n) : x = y := by
  rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
  have hxy : x = y := poly2_ext x y h
  subst hxy; rfl

/-! ### Section 5: Concrete Blowup Double Cover `Bl_0(𝔸²) → (𝔸²)^[2]_0` over `𝔽₃` -/

/-- Monomial `t^m0 u^n0` in `Poly2`. -/
private def rawMono (m0 : Nat) (n0 : Int) : RawPoly2 where
  coeff m n := if m = m0 ∧ n = n0 then ⟨1, by decide⟩ else ⟨0, by decide⟩
  bound := max m0 n0.natAbs
  zero_outside m n h := by
    have hne : ¬ (m = m0 ∧ n = n0) := by omega
    rw [if_neg hne]

private def monoPoly2 (m0 : Nat) (n0 : Int) : poly2Ring.El :=
  Quot.mk RawPoly2Rel (rawMono m0 n0)

private def monoNonneg (m0 : Nat) (n0 : Nat) : poly2NonnegRing.El :=
  ⟨monoPoly2 m0 (n0 : Int), fun m n hn => by
    change (if m = m0 ∧ n = (n0 : Int) then (⟨1, by decide⟩ : Fin 3) else ⟨0, by decide⟩) = ⟨0, by decide⟩
    have hne : ¬ (m = m0 ∧ n = (n0 : Int)) := by omega
    rw [if_neg hne]⟩

private theorem poly2_add_coeff (x y : poly2Ring.El) (m : Nat) (n : Int) :
    poly2Coeff (poly2Ring.add x y) m n =
    ⟨((poly2Coeff x m n).val + (poly2Coeff y m n).val) % 3, Nat.mod_lt _ (by decide)⟩ := by
  induction x using Quot.ind with | _ p =>
  induction y using Quot.ind with | _ q =>
  rfl

private theorem monoPoly2_mul_coeff (m0 : Nat) (n0 : Int) (x : poly2Ring.El) (m : Nat) (n : Int) :
    poly2Coeff (poly2Ring.mul (monoPoly2 m0 n0) x) m n =
    if m0 ≤ m then poly2Coeff x (m - m0) (n - n0) else ⟨0, by decide⟩ := by
  induction x using Quot.ind with | _ p =>
  change (rawPoly2Mul (rawMono m0 n0) p).coeff m n = _
  dsimp only [rawPoly2Mul]
  by_cases hle : m0 ≤ m
  · rw [if_pos hle]
    have hsingle := pSum_single (m + 1) m0 (fun a =>
      sumInt3 (-((rawMono m0 n0).bound : Int)) (2 * (rawMono m0 n0).bound + 1) (fun b =>
        ⟨(((rawMono m0 n0).coeff a b).val * (p.coeff (m - a) (n - b)).val) % 3, Nat.mod_lt _ (by decide)⟩))
      (by omega)
      (fun a _ hne => pSum_zero _ _ (fun k _ => by
        apply Fin.ext; dsimp only [rawMono]
        have hnot : ¬ (a = m0 ∧ -((max m0 n0.natAbs : Nat) : Int) + (k : Int) = n0) := by omega
        rw [if_neg hnot]; simp))
    rw [hsingle]
    have hint := pSumInt_single (rawMono m0 n0).bound n0 (fun b =>
        ⟨(((rawMono m0 n0).coeff m0 b).val * (p.coeff (m - m0) (n - b)).val) % 3, Nat.mod_lt _ (by decide)⟩)
      (by dsimp only [rawMono]; omega)
      (fun b _ _ hne => by
        apply Fin.ext; dsimp only [rawMono]
        have hnot : ¬ (m0 = m0 ∧ b = n0) := by omega
        rw [if_neg hnot]; simp)
    rw [hint]
    apply Fin.ext; dsimp only [rawMono]
    rw [if_pos ⟨rfl, rfl⟩]; dsimp only [poly2Coeff]
    have hlt := (p.coeff (m - m0) (n - n0)).isLt; omega
  · rw [if_neg hle]
    exact pSum_zero (m + 1) _ (fun a ha => pSum_zero _ _ (fun k _ => by
      apply Fin.ext; dsimp only [rawMono]
      have hnot : ¬ (a = m0 ∧ -((max m0 n0.natAbs : Nat) : Int) + (k : Int) = n0) := by omega
      rw [if_neg hnot]; simp))

/-- Blowup transition map `𝔽₃[t_1, v] → 𝔽₃[t_0, u, u⁻¹]`, sending `t_1^m v^n ↦ t_0^m u^{m - n}`. -/
private def blowupGlue : RingHomData poly2NonnegRing poly2Ring where
  toFun x :=
    Quot.lift
      (fun p => Quot.mk RawPoly2Rel
        { coeff := fun m k => p.coeff m ((m : Int) - k)
          bound := 2 * p.bound
          zero_outside := fun m k h => by
            by_cases hm : m > p.bound
            · exact p.zero_outside m ((m : Int) - k) (Or.inl hm)
            · exact p.zero_outside m ((m : Int) - k) (Or.inr (by omega)) })
      (fun p q h => by apply Quot.sound; funext m k; exact congrFun (congrFun h m) ((m : Int) - k))
      x.1
  map_zero := by
    apply Quot.sound; funext m k; rfl
  map_one := by
    apply Quot.sound; funext m k
    change (if m = 0 ∧ (m : Int) - k = 0 then (⟨1, by decide⟩ : Fin 3) else ⟨0, by decide⟩) =
           (if m = 0 ∧ k = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩)
    by_cases h : m = 0 ∧ k = 0
    · rw [if_pos h, if_pos ⟨h.1, by omega⟩]
    · rw [if_neg h, if_neg (by intro h'; exact h ⟨h'.1, by omega⟩)]
  map_add x y := by
    rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
    induction x using Quot.ind with | _ p =>
    induction y using Quot.ind with | _ q =>
    apply Quot.sound; funext m k; rfl
  map_mul x y := by
    rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
    induction x using Quot.ind with | _ p =>
    induction y using Quot.ind with | _ q =>
    apply Quot.sound; funext m k; dsimp only [rawPoly2Mul]
    apply pSum_congr; intro a ha
    let B := p.bound
    let B2 := 2 * B
    let B4 := B + a
    have hL : sumInt3 (-(B : Int)) (2 * B + 1) (fun b =>
        (⟨((p.coeff a b).val * (q.coeff (m - a) ((m : Int) - k - b)).val) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3)) =
        sumInt3 (-(B4 : Int)) (2 * B4 + 1) (fun c =>
        (⟨((p.coeff a ((a : Int) - c)).val * (q.coeff (m - a) (((m - a : Nat) : Int) - (k - c))).val) % 3,
          Nat.mod_lt _ (by decide)⟩ : Fin 3)) := by
      let fn : Int → Fin 3 := fun b =>
        ⟨((p.coeff a b).val * (q.coeff (m - a) ((m : Int) - k - b)).val) % 3, Nat.mod_lt _ (by decide)⟩
      have hfn0 : ∀ b, b < -(B : Int) ∨ b > (B : Int) → fn b = ⟨0, by decide⟩ := by
        intro b hb; apply Fin.ext; dsimp only [fn]
        rw [p.zero_outside a b (Or.inr hb)]; simp
      have hsh := pSumInt_shift B (-(a : Int)) fn hfn0
      have hna : (-(a : Int)).natAbs = a := by omega
      rw [hna] at hsh
      have hneg := pSumInt_neg B4 (fun c => fn (c - -(a : Int)))
      rw [← hsh, ← hneg]
      unfold sumInt3
      apply pSum_congr; intro l _
      apply Fin.ext; dsimp only [fn]
      have hz1 : -(-(B4 : Int) + (l : Int)) - -(a : Int) = (a : Int) - (-(B4 : Int) + (l : Int)) := by omega
      have hz2 : (m : Int) - k - ((a : Int) - (-(B4 : Int) + (l : Int))) =
          ((m - a : Nat) : Int) - (k - (-(B4 : Int) + (l : Int))) := by omega
      rw [hz1, hz2]
    rw [hL]
    let Bmax := max B2 B4
    have hw1 := pSumInt_widen B4 Bmax
      (fun c => (⟨((p.coeff a ((a : Int) - c)).val * (q.coeff (m - a) (((m - a : Nat) : Int) - (k - c))).val) % 3,
                  Nat.mod_lt _ (by decide)⟩ : Fin 3))
      (fun c hc => by
        by_cases ha0 : a > B
        · apply Fin.ext; dsimp only; rw [p.zero_outside a _ (Or.inl ha0)]; simp
        · apply Fin.ext; dsimp only; rw [p.zero_outside a _ (Or.inr (by omega))]; simp)
      (Nat.le_max_right _ _)
    have hw2 := pSumInt_widen B2 Bmax
      (fun c => (⟨((p.coeff a ((a : Int) - c)).val * (q.coeff (m - a) (((m - a : Nat) : Int) - (k - c))).val) % 3,
                  Nat.mod_lt _ (by decide)⟩ : Fin 3))
      (fun c hc => by
        by_cases ha0 : a > B
        · apply Fin.ext; dsimp only; rw [p.zero_outside a _ (Or.inl ha0)]; simp
        · apply Fin.ext; dsimp only; rw [p.zero_outside a _ (Or.inr (by omega))]; simp)
      (Nat.le_max_left _ _)
    rw [← hw1, hw2]

/-- Double cover homomorphism `π* : 𝔽₃[e, u, u⁻¹] → 𝔽₃[t, u, u⁻¹]`, sending `e^m u^n ↦ t^{2m} u^n`. -/
private def rawPi (p : RawPoly2) : RawPoly2 where
  coeff m n := if m % 2 = 0 then p.coeff (m / 2) n else ⟨0, by decide⟩
  bound := 2 * p.bound
  zero_outside m n h := by
    by_cases hm : m % 2 = 0
    · rw [if_pos hm]
      by_cases h1 : m > 2 * p.bound
      · exact p.zero_outside (m / 2) n (Or.inl (by omega))
      · exact p.zero_outside (m / 2) n (Or.inr (by omega))
    · rw [if_neg hm]

private def piPoly2 : RingHomData poly2Ring poly2Ring where
  toFun := Quot.lift (fun p => Quot.mk RawPoly2Rel (rawPi p))
    (fun p q h => by
      apply Quot.sound; funext m n; dsimp only [rawPi]
      by_cases hm : m % 2 = 0
      · rw [if_pos hm, if_pos hm]; exact congrFun (congrFun h (m / 2)) n
      · rw [if_neg hm, if_neg hm])
  map_zero := by
    apply Quot.sound; funext m n; dsimp only [rawPi]
    by_cases hm : m % 2 = 0
    · rw [if_pos hm]
    · rw [if_neg hm]
  map_one := by
    apply Quot.sound; funext m n; dsimp only [rawPi]
    by_cases hm : m % 2 = 0
    · rw [if_pos hm]
      by_cases h0 : m = 0 ∧ n = 0
      · rw [if_pos h0, if_pos ⟨by omega, h0.2⟩]
      · rw [if_neg h0, if_neg (by intro h'; exact h0 ⟨by omega, h'.2⟩)]
    · rw [if_neg hm, if_neg (by intro h'; omega)]
  map_add x y := by
    induction x using Quot.ind with | _ p =>
    induction y using Quot.ind with | _ q =>
    apply Quot.sound; funext m n; apply Fin.ext; dsimp only [rawPi]
    by_cases hm : m % 2 = 0
    · rw [if_pos hm, if_pos hm, if_pos hm]
    · rw [if_neg hm, if_neg hm, if_neg hm]; rfl
  map_mul x y := by
    induction x using Quot.ind with | _ p =>
    induction y using Quot.ind with | _ q =>
    apply Quot.sound; funext m n; dsimp only [rawPi, rawPoly2Mul]
    by_cases hm : m % 2 = 0
    · rw [if_pos hm]
      have hm2 : m = 2 * (m / 2) := by omega
      have hsp := pSum_even (m / 2) (fun a =>
        sumInt3 (-((2 * p.bound : Nat) : Int)) (2 * (2 * p.bound) + 1) (fun b =>
          ⟨((if a % 2 = 0 then p.coeff (a / 2) b else ⟨0, by decide⟩).val *
            (if (m - a) % 2 = 0 then q.coeff ((m - a) / 2) (n - b) else ⟨0, by decide⟩).val) % 3,
           Nat.mod_lt _ (by decide)⟩))
        (fun a ha => pSum_zero _ _ (fun k _ => by
          apply Fin.ext; dsimp only; rw [if_neg (by omega)]; simp))
      rw [← hm2] at hsp
      rw [hsp]
      apply pSum_congr; intro j hj
      let fn : Int → Fin 3 := fun b =>
        ⟨((p.coeff j b).val * (q.coeff (m / 2 - j) (n - b)).val) % 3, Nat.mod_lt _ (by decide)⟩
      have hwid := pSumInt_widen p.bound (2 * p.bound) fn
        (fun b hb => by apply Fin.ext; dsimp only [fn]; rw [p.zero_outside j b (Or.inr hb)]; simp)
        (by omega)
      rw [← hwid]
      unfold sumInt3
      apply pSum_congr; intro k _
      apply Fin.ext; dsimp only [fn]
      have h1 : 2 * j % 2 = 0 := by omega
      have h2 : (m - 2 * j) % 2 = 0 := by omega
      have h3 : 2 * j / 2 = j := by omega
      have h4 : (m - 2 * j) / 2 = m / 2 - j := by omega
      rw [if_pos h1, if_pos h2, h3, h4]
    · rw [if_neg hm]
      symm
      apply pSum_zero; intro a ha
      apply pSum_zero; intro k _
      apply Fin.ext; dsimp only
      by_cases ha2 : a % 2 = 0
      · rw [if_pos ha2, if_neg (by omega)]; simp
      · rw [if_neg ha2]; simp

private theorem piPoly2_inj (x y : Poly2) (h : piPoly2.toFun x = piPoly2.toFun y) : x = y := by
  apply poly2_ext; intro m n
  have hc := congrFun (congrFun (congrArg poly2Coeff h) (2 * m)) n
  induction x using Quot.ind with | _ p =>
  induction y using Quot.ind with | _ q =>
  dsimp only [poly2Coeff, piPoly2, rawPi] at hc
  have h1 : 2 * m % 2 = 0 := by omega
  have h2 : 2 * m / 2 = m := by omega
  rw [if_pos h1, if_pos h1, h2] at hc
  exact hc

private def piNonneg : RingHomData poly2NonnegRing poly2NonnegRing where
  toFun x := ⟨piPoly2.toFun x.1, fun m n hn => by
    rcases x with ⟨x, hx⟩
    induction x using Quot.ind with | _ p =>
    dsimp only [poly2Coeff, piPoly2, rawPi]
    by_cases hm : m % 2 = 0
    · rw [if_pos hm]; exact hx (m / 2) n hn
    · rw [if_neg hm]⟩
  map_zero := poly2Nonneg_ext _ _ (fun m n => congrFun (congrFun (congrArg poly2Coeff piPoly2.map_zero) m) n)
  map_one := poly2Nonneg_ext _ _ (fun m n => congrFun (congrFun (congrArg poly2Coeff piPoly2.map_one) m) n)
  map_add x y := poly2Nonneg_ext _ _ (fun m n => congrFun (congrFun (congrArg poly2Coeff (piPoly2.map_add x.1 y.1)) m) n)
  map_mul x y := poly2Nonneg_ext _ _ (fun m n => congrFun (congrFun (congrArg poly2Coeff (piPoly2.map_mul x.1 y.1)) m) n)

private theorem piNonneg_inj (x y : Poly2Nonneg) (h : piNonneg.toFun x = piNonneg.toFun y) : x = y :=
  poly2Nonneg_ext x y (fun m n =>
    congrFun (congrFun (congrArg poly2Coeff (piPoly2_inj x.1 y.1 (congrArg Subtype.val h))) m) n)

/-- Involution `τ : 𝔽₃[t, u] → 𝔽₃[t, u]` sending `t ↦ -t, u ↦ u`. -/
private def rawTau (p : RawPoly2) : RawPoly2 where
  coeff m n := if m % 2 = 0 then p.coeff m n else ⟨(3 - (p.coeff m n).val) % 3, Nat.mod_lt _ (by decide)⟩
  bound := p.bound
  zero_outside m n h := by
    by_cases hm : m % 2 = 0
    · rw [if_pos hm]; exact p.zero_outside m n h
    · rw [if_neg hm, p.zero_outside m n h]; rfl

private def tauNonneg : RingHomData poly2NonnegRing poly2NonnegRing where
  toFun x :=
    ⟨Quot.lift (fun p => Quot.mk RawPoly2Rel (rawTau p))
      (fun p q h => by
        apply Quot.sound; funext m n; apply Fin.ext; dsimp only [rawTau]
        have hc := congrArg Fin.val (congrFun (congrFun h m) n)
        by_cases hm : m % 2 = 0
        · rw [if_pos hm, if_pos hm, hc]
        · rw [if_neg hm, if_neg hm]; dsimp only; rw [hc])
      x.1,
     fun m n hn => by
       rcases x with ⟨x, hx⟩
       induction x using Quot.ind with | _ p =>
       apply Fin.ext; dsimp only [poly2Coeff, rawTau]
       have h0 := congrArg Fin.val (hx m n hn); dsimp only [poly2Coeff] at h0
       by_cases hm : m % 2 = 0
       · rw [if_pos hm, h0]
       · rw [if_neg hm]; dsimp only; rw [h0]⟩
  map_zero := by
    apply poly2Nonneg_ext; intro m n; apply Fin.ext; dsimp only [poly2Coeff, poly2NonnegRing, poly2Ring, rawTau]
    by_cases hm : m % 2 = 0
    · rw [if_pos hm]
    · rw [if_neg hm]
  map_one := by
    apply poly2Nonneg_ext; intro m n; apply Fin.ext
    dsimp only [poly2Coeff, poly2NonnegRing, poly2Ring, rawTau]
    by_cases hm : m % 2 = 0
    · rw [if_pos hm]
    · rw [if_neg hm]; dsimp only; rw [if_neg (by intro h; omega)]; rfl
  map_add x y := by
    rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
    induction x using Quot.ind with | _ p =>
    induction y using Quot.ind with | _ q =>
    apply poly2Nonneg_ext; intro m n; apply Fin.ext
    dsimp only [poly2Coeff, poly2NonnegRing, poly2Ring, rawTau]
    by_cases hm : m % 2 = 0
    · rw [if_pos hm, if_pos hm, if_pos hm]
    · rw [if_neg hm, if_neg hm, if_neg hm]; dsimp only
      have h1 := (p.coeff m n).isLt; have h2 := (q.coeff m n).isLt; omega
  map_mul x y := by
    rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
    induction x using Quot.ind with | _ p =>
    induction y using Quot.ind with | _ q =>
    apply poly2Nonneg_ext; intro m n
    dsimp only [poly2Coeff, poly2NonnegRing, poly2Ring, rawTau, rawPoly2Mul]
    by_cases hm : m % 2 = 0
    · rw [if_pos hm]
      apply pSum_congr; intro a ha
      unfold sumInt3; apply pSum_congr; intro k _
      apply Fin.ext; dsimp only
      by_cases ha2 : a % 2 = 0
      · rw [if_pos ha2, if_pos (by omega)]
      · rw [if_neg ha2, if_neg (by omega)]; dsimp only
        have h1 := (p.coeff a (-(p.bound : Int) + (k : Int))).isLt
        have h2 := (q.coeff (m - a) (n - (-(p.bound : Int) + (k : Int)))).isLt
        generalize (p.coeff a (-(p.bound : Int) + (k : Int))).val = u at h1 ⊢
        generalize (q.coeff (m - a) (n - (-(p.bound : Int) + (k : Int)))).val = v at h2 ⊢
        rcases (show u = 0 ∨ u = 1 ∨ u = 2 by omega) with rfl | rfl | rfl <;> omega
    · rw [if_neg hm]
      rw [← pSum_neg]
      apply pSum_congr; intro a ha
      unfold sumInt3; rw [← pSum_neg]
      apply pSum_congr; intro k _
      apply Fin.ext; dsimp only
      by_cases ha2 : a % 2 = 0
      · rw [if_pos ha2, if_neg (by omega)]; dsimp only
        have h1 := (p.coeff a (-(p.bound : Int) + (k : Int))).isLt
        have h2 := (q.coeff (m - a) (n - (-(p.bound : Int) + (k : Int)))).isLt
        generalize (p.coeff a (-(p.bound : Int) + (k : Int))).val = u at h1 ⊢
        generalize (q.coeff (m - a) (n - (-(p.bound : Int) + (k : Int)))).val = v at h2 ⊢
        rcases (show u = 0 ∨ u = 1 ∨ u = 2 by omega) with rfl | rfl | rfl <;> omega
      · rw [if_neg ha2, if_pos (by omega)]; dsimp only
        have h1 := (p.coeff a (-(p.bound : Int) + (k : Int))).isLt
        have h2 := (q.coeff (m - a) (n - (-(p.bound : Int) + (k : Int)))).isLt
        generalize (p.coeff a (-(p.bound : Int) + (k : Int))).val = u at h1 ⊢
        generalize (q.coeff (m - a) (n - (-(p.bound : Int) + (k : Int)))).val = v at h2 ⊢
        rcases (show u = 0 ∨ u = 1 ∨ u = 2 by omega) with rfl | rfl | rfl <;> omega

/-- Even-degree extraction `s = Σ c_{2m, n} t^{2m} u^n + ... ↦ Σ c_{2m, n} e^m u^n`. -/
private def extractEven (s : Poly2Nonneg) : Poly2Nonneg :=
  ⟨Quot.lift
    (fun p => Quot.mk RawPoly2Rel
      { coeff := fun m n => p.coeff (2 * m) n
        bound := p.bound
        zero_outside := fun m n h => by
          by_cases hm : m > p.bound
          · exact p.zero_outside (2 * m) n (Or.inl (by omega))
          · exact p.zero_outside (2 * m) n (Or.inr (by omega)) })
    (fun p q h => by apply Quot.sound; funext m n; exact congrFun (congrFun h (2 * m)) n)
    s.1,
   fun m n hn => by
     rcases s with ⟨x, hx⟩
     induction x using Quot.ind with | _ p =>
     exact hx (2 * m) n hn⟩

/-- Odd-degree extraction `s = ... + Σ c_{2m+1, n} t^{2m+1} u^n ↦ Σ c_{2m+1, n} e^m u^n`. -/
private def extractOdd (s : Poly2Nonneg) : Poly2Nonneg :=
  ⟨Quot.lift
    (fun p => Quot.mk RawPoly2Rel
      { coeff := fun m n => p.coeff (2 * m + 1) n
        bound := p.bound
        zero_outside := fun m n h => by
          by_cases hm : m > p.bound
          · exact p.zero_outside (2 * m + 1) n (Or.inl (by omega))
          · exact p.zero_outside (2 * m + 1) n (Or.inr (by omega)) })
    (fun p q h => by apply Quot.sound; funext m n; exact congrFun (congrFun h (2 * m + 1)) n)
    s.1,
   fun m n hn => by
     rcases s with ⟨x, hx⟩
     induction x using Quot.ind with | _ p =>
     exact hx (2 * m + 1) n hn⟩

/-- Non-zerodivisor lemma for `t = monoPoly2 1 0` in `Poly2`. -/
private theorem mono10_nzd : IsNonZeroDivisor poly2Ring (monoPoly2 1 0) := by
  intro x y h
  apply poly2_ext; intro m n
  have hc := congrFun (congrFun (congrArg poly2Coeff h) (m + 1)) n
  rw [monoPoly2_mul_coeff, monoPoly2_mul_coeff, if_pos (by omega), if_pos (by omega)] at hc
  have hm : m + 1 - 1 = m := by omega
  have hn : n - 0 = n := by omega
  rw [hm, hn] at hc
  exact hc

/-- Unit `u^{k}` in `poly2Ring`. -/
private def uUnit (k : Int) : RingUnit poly2Ring where
  val := monoPoly2 0 k
  inv := monoPoly2 0 (-k)
  mul_inv := by
    apply poly2_ext; intro m n
    rw [monoPoly2_mul_coeff, if_pos (by omega)]
    dsimp only [poly2Coeff, poly2Ring, monoPoly2, rawMono]
    by_cases h : m = 0 ∧ n = 0
    · rw [if_pos h, if_pos ⟨by omega, by omega⟩]
    · rw [if_neg h, if_neg (by intro h'; exact h ⟨by omega, by omega⟩)]

private theorem blowupGlue_piNonneg (x : poly2NonnegRing.El) :
    blowupGlue.toFun (piNonneg.toFun x) = piPoly2.toFun (hilb2Glue.toFun x) := by
  rcases x with ⟨x, hx⟩
  induction x using Quot.ind with | _ p =>
  apply poly2_ext; intro m k
  dsimp only [poly2Coeff, blowupGlue, piNonneg, piPoly2, hilb2Glue, rawPi]
  by_cases hm : m % 2 = 0
  · rw [if_pos hm, if_pos hm]; congr 1; omega
  · rw [if_neg hm, if_neg hm]

/-- Concrete double cover `Bl_0(𝔸²) → (𝔸²)^[2]_0` over `hilb2Cover`. -/
private def blowupCover : DoubleCover hilb2Cover where
  S _ := poly2NonnegRing
  S2 (i j : Fin 2) := if i = j then poly2NonnegRing else poly2Ring
  S3 (i j k : Fin 2) := if i = j ∧ j = k then poly2NonnegRing else poly2Ring
  pi _ := piNonneg
  pi2 (i j : Fin 2) := by
    by_cases h : i = j
    · dsimp only [hilb2Cover]; rw [if_pos h]; exact piNonneg
    · dsimp only [hilb2Cover]; rw [if_neg h]; exact piPoly2
  pi3 (i j k : Fin 2) := by
    by_cases h : i = j ∧ j = k
    · dsimp only [hilb2Cover]; rw [if_pos h]; exact piNonneg
    · dsimp only [hilb2Cover]; rw [if_neg h]; exact piPoly2
  sResL (i j : Fin 2) := by
    by_cases h : i = j
    · rw [if_pos h]; exact ringHomId poly2NonnegRing
    · rw [if_neg h]; exact if i.val = 0 then poly2Incl else blowupGlue
  sResR (i j : Fin 2) := by
    by_cases h : i = j
    · rw [if_pos h]; exact ringHomId poly2NonnegRing
    · rw [if_neg h]; exact if j.val = 0 then poly2Incl else blowupGlue
  sRes12 (i j k : Fin 2) := by
    by_cases h3 : i = j ∧ j = k
    · rw [if_pos h3, if_pos h3.1]; exact ringHomId poly2NonnegRing
    · rw [if_neg h3]
      by_cases h12 : i = j
      · rw [if_pos h12]; exact if i.val = 0 then poly2Incl else blowupGlue
      · rw [if_neg h12]; exact ringHomId poly2Ring
  sRes23 (i j k : Fin 2) := by
    by_cases h3 : i = j ∧ j = k
    · rw [if_pos h3, if_pos h3.2]; exact ringHomId poly2NonnegRing
    · rw [if_neg h3]
      by_cases h23 : j = k
      · rw [if_pos h23]; exact if j.val = 0 then poly2Incl else blowupGlue
      · rw [if_neg h23]; exact ringHomId poly2Ring
  sRes13 (i j k : Fin 2) := by
    by_cases h3 : i = j ∧ j = k
    · rw [if_pos h3, if_pos (h3.1.trans h3.2)]; exact ringHomId poly2NonnegRing
    · rw [if_neg h3]
      by_cases h13 : i = k
      · rw [if_pos h13]; exact if i.val = 0 then poly2Incl else blowupGlue
      · rw [if_neg h13]; exact ringHomId poly2Ring
  pi_compatL i j x := by
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    have hi' : i = 0 ∨ i = 1 := by omega
    have hj' : j = 0 ∨ j = 1 := by omega
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
    · rfl
    · rfl
    · exact blowupGlue_piNonneg x
    · rfl
  pi_compatR i j x := by
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    have hi' : i = 0 ∨ i = 1 := by omega
    have hj' : j = 0 ∨ j = 1 := by omega
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
    · rfl
    · exact blowupGlue_piNonneg x
    · rfl
    · rfl
  s_compatL i j k x := by
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩; rcases k with ⟨k, hk⟩
    have hi' : i = 0 ∨ i = 1 := by omega
    have hj' : j = 0 ∨ j = 1 := by omega
    have hk' : k = 0 ∨ k = 1 := by omega
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;> rcases hk' with rfl | rfl <;> rfl
  s_compatM i j k x := by
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩; rcases k with ⟨k, hk⟩
    have hi' : i = 0 ∨ i = 1 := by omega
    have hj' : j = 0 ∨ j = 1 := by omega
    have hk' : k = 0 ∨ k = 1 := by omega
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;> rcases hk' with rfl | rfl <;> rfl
  s_compatR i j k x := by
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩; rcases k with ⟨k, hk⟩
    have hi' : i = 0 ∨ i = 1 := by omega
    have hj' : j = 0 ∨ j = 1 := by omega
    have hk' : k = 0 ∨ k = 1 := by omega
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;> rcases hk' with rfl | rfl <;> rfl
  inv2 _ := poly2NonnegRing.add poly2NonnegRing.one poly2NonnegRing.one
  two_inv2 _ := by
    apply poly2Nonneg_ext; intro m n
    dsimp only [poly2NonnegRing, poly2Ring, poly2Coeff, rawPoly2Mul]
    have h1 : sumFin3 (m + 1) (fun a =>
        sumInt3 (-(0 : Int)) 1 (fun b =>
          ⟨((((if a = 0 ∧ b = 0 then (⟨1, by decide⟩ : Fin 3) else ⟨0, by decide⟩).val +
              (if a = 0 ∧ b = 0 then (⟨1, by decide⟩ : Fin 3) else ⟨0, by decide⟩).val) % 3) *
            (((if m - a = 0 ∧ n - b = 0 then (⟨1, by decide⟩ : Fin 3) else ⟨0, by decide⟩).val +
              (if m - a = 0 ∧ n - b = 0 then (⟨1, by decide⟩ : Fin 3) else ⟨0, by decide⟩).val) % 3)) % 3,
           Nat.mod_lt _ (by decide)⟩)) =
        if m = 0 ∧ n = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩ := by
      by_cases h0 : m = 0 ∧ n = 0
      · rcases h0 with ⟨rfl, rfl⟩; decide
      · rw [if_neg h0]
        exact pSum_zero (m + 1) _ (fun a _ => pSum_zero 1 _ (fun k hk => by
          have hk0 : k = 0 := by omega
          subst hk0; apply Fin.ext; dsimp only
          by_cases ha : a = 0
          · subst ha; rw [if_pos ⟨rfl, rfl⟩, if_neg (by intro h'; exact h0 ⟨by omega, by omega⟩)]; simp
          · rw [if_neg (by intro h'; exact ha h'.1)]; simp))
    exact h1
  tau _ := tauNonneg
  tau_involution _ x := by
    rcases x with ⟨x, hx⟩
    induction x using Quot.ind with | _ p =>
    apply poly2Nonneg_ext; intro m n; apply Fin.ext
    dsimp only [tauNonneg, poly2Coeff, rawTau]
    by_cases hm : m % 2 = 0
    · rw [if_pos hm, if_pos hm]
    · rw [if_neg hm]; dsimp only; rw [if_neg hm]; dsimp only
      have hlt := (p.coeff m n).isLt; omega
  tau_pi _ a := by
    rcases a with ⟨x, hx⟩
    induction x using Quot.ind with | _ p =>
    apply poly2Nonneg_ext; intro m n; apply Fin.ext
    dsimp only [tauNonneg, piNonneg, piPoly2, poly2Coeff, rawTau, rawPi]
    by_cases hm : m % 2 = 0
    · rw [if_pos hm, if_pos hm]
    · rw [if_neg hm]; dsimp only; rw [if_neg hm]; rfl
  t _ := monoNonneg 1 0
  tau_t _ := by
    apply poly2Nonneg_ext; intro m n; apply Fin.ext
    dsimp only [tauNonneg, poly2NonnegRing, poly2Ring, monoNonneg, monoPoly2, poly2Coeff, rawTau, rawMono]
    have hz : ((0 : Nat) : Int) = 0 := rfl
    rw [hz]
    by_cases h : m = 1 ∧ n = 0
    · rw [if_neg (by omega)]
    · by_cases hm : m % 2 = 0
      · rw [if_pos hm, if_neg h]; rfl
      · rw [if_neg hm]
  e _ := monoNonneg 1 0
  t_sq _ := by
    apply poly2Nonneg_ext; intro m n
    change poly2Coeff (poly2Ring.mul (monoPoly2 1 0) (monoPoly2 1 0)) m n =
           poly2Coeff (piPoly2.toFun (monoPoly2 1 0)) m n
    rw [monoPoly2_mul_coeff]
    dsimp only [poly2Coeff, piPoly2, rawPi, monoPoly2, rawMono]
    by_cases h : m = 2 ∧ n = 0
    · rw [if_pos (by omega), if_pos ⟨by omega, by omega⟩, if_pos (by omega), if_pos ⟨by omega, by omega⟩]
    · by_cases h1 : 1 ≤ m
      · rw [if_pos h1, if_neg (by intro h'; exact h ⟨by omega, by omega⟩)]
        by_cases hm : m % 2 = 0
        · rw [if_pos hm, if_neg (by intro h'; exact h ⟨by omega, h'.2⟩)]
        · rw [if_neg hm]
      · rw [if_neg h1]
        by_cases hm : m % 2 = 0
        · rw [if_pos hm, if_neg (by intro h'; omega)]
        · rw [if_neg hm]
  e_nzd _ x y h :=
    poly2Nonneg_ext x y (fun m n =>
      congrFun (congrFun (congrArg poly2Coeff (mono10_nzd x.1 y.1 (congrArg Subtype.val h))) m) n)
  e_nzd3 i j k := by
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩; rcases k with ⟨k, hk⟩
    have hi' : i = 0 ∨ i = 1 := by omega
    have hj' : j = 0 ∨ j = 1 := by omega
    have hk' : k = 0 ∨ k = 1 := by omega
    have hmono12 : hilb2Glue.toFun (monoNonneg 1 0) = monoPoly2 1 2 := by
      apply poly2_ext; intro m n
      dsimp only [poly2Coeff, hilb2Glue, monoNonneg, monoPoly2, rawMono]
      by_cases h : m = 1 ∧ n = 2
      · rw [if_pos h, if_pos ⟨h.1, by omega⟩]
      · rw [if_neg h, if_neg (by intro h'; exact h ⟨h'.1, by omega⟩)]
    have h12_nzd : IsNonZeroDivisor poly2Ring (monoPoly2 1 2) := by
      intro x y h; apply poly2_ext; intro m n
      have hc := congrFun (congrFun (congrArg poly2Coeff h) (m + 1)) (n + 2)
      rw [monoPoly2_mul_coeff, monoPoly2_mul_coeff, if_pos (by omega), if_pos (by omega)] at hc
      have hm : m + 1 - 1 = m := by omega
      have hn : n + 2 - 2 = n := by omega
      rw [hm, hn] at hc; exact hc
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;> rcases hk' with rfl | rfl
    · intro x y h; exact poly2Nonneg_ext x y (fun m n =>
        congrFun (congrFun (congrArg poly2Coeff (mono10_nzd x.1 y.1 (congrArg Subtype.val h))) m) n)
    · change IsNonZeroDivisor poly2Ring (hilb2Glue.toFun (monoNonneg 1 0)); rw [hmono12]; exact h12_nzd
    · exact mono10_nzd
    · change IsNonZeroDivisor poly2Ring (hilb2Glue.toFun (monoNonneg 1 0)); rw [hmono12]; exact h12_nzd
    · exact mono10_nzd
    · change IsNonZeroDivisor poly2Ring (hilb2Glue.toFun (monoNonneg 1 0)); rw [hmono12]; exact h12_nzd
    · exact mono10_nzd
    · intro x y h; exact poly2Nonneg_ext x y (fun m n =>
        congrFun (congrFun (congrArg poly2Coeff (mono10_nzd x.1 y.1 (congrArg Subtype.val h))) m) n)
  t_nzd3 i j k := by
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩; rcases k with ⟨k, hk⟩
    have hi' : i = 0 ∨ i = 1 := by omega
    have hj' : j = 0 ∨ j = 1 := by omega
    have hk' : k = 0 ∨ k = 1 := by omega
    have hmono11 : blowupGlue.toFun (monoNonneg 1 0) = monoPoly2 1 1 := by
      apply poly2_ext; intro m n
      dsimp only [poly2Coeff, blowupGlue, monoNonneg, monoPoly2, rawMono]
      by_cases h : m = 1 ∧ n = 1
      · rw [if_pos h, if_pos ⟨h.1, by omega⟩]
      · rw [if_neg h, if_neg (by intro h'; exact h ⟨h'.1, by omega⟩)]
    have h11_nzd : IsNonZeroDivisor poly2Ring (monoPoly2 1 1) := by
      intro x y h; apply poly2_ext; intro m n
      have hc := congrFun (congrFun (congrArg poly2Coeff h) (m + 1)) (n + 1)
      rw [monoPoly2_mul_coeff, monoPoly2_mul_coeff, if_pos (by omega), if_pos (by omega)] at hc
      have hm : m + 1 - 1 = m := by omega
      have hn : n + 1 - 1 = n := by omega
      rw [hm, hn] at hc; exact hc
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;> rcases hk' with rfl | rfl
    · intro x y h; exact poly2Nonneg_ext x y (fun m n =>
        congrFun (congrFun (congrArg poly2Coeff (mono10_nzd x.1 y.1 (congrArg Subtype.val h))) m) n)
    · change IsNonZeroDivisor poly2Ring (blowupGlue.toFun (monoNonneg 1 0)); rw [hmono11]; exact h11_nzd
    · exact mono10_nzd
    · change IsNonZeroDivisor poly2Ring (blowupGlue.toFun (monoNonneg 1 0)); rw [hmono11]; exact h11_nzd
    · exact mono10_nzd
    · change IsNonZeroDivisor poly2Ring (blowupGlue.toFun (monoNonneg 1 0)); rw [hmono11]; exact h11_nzd
    · exact mono10_nzd
    · intro x y h; exact poly2Nonneg_ext x y (fun m n =>
        congrFun (congrFun (congrArg poly2Coeff (mono10_nzd x.1 y.1 (congrArg Subtype.val h))) m) n)
  pi3_inj i j k := by
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩; rcases k with ⟨k, hk⟩
    have hi' : i = 0 ∨ i = 1 := by omega
    have hj' : j = 0 ∨ j = 1 := by omega
    have hk' : k = 0 ∨ k = 1 := by omega
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;> rcases hk' with rfl | rfl
    · exact piNonneg_inj
    · exact piPoly2_inj
    · exact piPoly2_inj
    · exact piPoly2_inj
    · exact piPoly2_inj
    · exact piPoly2_inj
    · exact piPoly2_inj
    · exact piNonneg_inj
  pi3_compat12 i j k x := by
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩; rcases k with ⟨k, hk⟩
    have hi' : i = 0 ∨ i = 1 := by omega
    have hj' : j = 0 ∨ j = 1 := by omega
    have hk' : k = 0 ∨ k = 1 := by omega
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;> rcases hk' with rfl | rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact blowupGlue_piNonneg x
    · rfl
  pi3_compat23 i j k x := by
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩; rcases k with ⟨k, hk⟩
    have hi' : i = 0 ∨ i = 1 := by omega
    have hj' : j = 0 ∨ j = 1 := by omega
    have hk' : k = 0 ∨ k = 1 := by omega
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;> rcases hk' with rfl | rfl
    · rfl
    · rfl
    · rfl
    · exact blowupGlue_piNonneg x
    · rfl
    · rfl
    · rfl
    · rfl
  pi3_compat13 i j k x := by
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩; rcases k with ⟨k, hk⟩
    have hi' : i = 0 ∨ i = 1 := by omega
    have hj' : j = 0 ∨ j = 1 := by omega
    have hk' : k = 0 ∨ k = 1 := by omega
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;> rcases hk' with rfl | rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact blowupGlue_piNonneg x
    · rfl
    · rfl
  pi2_inj i j := by
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    have hi' : i = 0 ∨ i = 1 := by omega
    have hj' : j = 0 ∨ j = 1 := by omega
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
    · exact piNonneg_inj
    · exact piPoly2_inj
    · exact piPoly2_inj
    · exact piNonneg_inj
  evenPart _ := extractEven
  oddPart _ := extractOdd
  decomp _ s := by
    rcases s with ⟨x, hx⟩
    apply poly2Nonneg_ext; intro m n
    have hmul : poly2Coeff (poly2Ring.mul (piPoly2.toFun (extractOdd ⟨x, hx⟩).1) (monoPoly2 1 0)) m n =
        if 1 ≤ m then poly2Coeff (piPoly2.toFun (extractOdd ⟨x, hx⟩).1) (m - 1) n else ⟨0, by decide⟩ := by
      rw [poly2Ring.mul_comm, monoPoly2_mul_coeff]; simp only [Int.sub_zero]
    change poly2Coeff x m n =
      poly2Coeff (poly2Ring.add (piPoly2.toFun (extractEven ⟨x, hx⟩).1)
        (poly2Ring.mul (piPoly2.toFun (extractOdd ⟨x, hx⟩).1) (monoPoly2 1 0))) m n
    rw [poly2_add_coeff, hmul]
    induction x using Quot.ind with | _ p =>
    apply Fin.ext; dsimp only [poly2Coeff, piPoly2, extractEven, extractOdd, rawPi]
    by_cases hm : m % 2 = 0
    · rw [if_pos hm]
      have h2m : 2 * (m / 2) = m := by omega
      rw [h2m]
      have hodd0 : (if 1 ≤ m then (if (m - 1) % 2 = 0 then p.coeff (2 * ((m - 1) / 2) + 1) n else ⟨0, by decide⟩)
          else ⟨0, by decide⟩).val = 0 := by
        by_cases h1 : 1 ≤ m
        · rw [if_pos h1, if_neg (by omega)]
        · rw [if_neg h1]
      rw [hodd0]
      have hlt := (p.coeff m n).isLt; omega
    · rw [if_neg hm, if_pos (by omega), if_pos (by omega)]
      have h2m : 2 * ((m - 1) / 2) + 1 = m := by omega
      rw [h2m]; dsimp only
      have hlt := (p.coeff m n).isLt; omega
  decomp_unique _ a b a' b' h := by
    rcases a with ⟨xa, hxa⟩; rcases b with ⟨xb, hxb⟩; rcases a' with ⟨xa', hxa'⟩; rcases b' with ⟨xb', hxb'⟩
    have hcoeff : ∀ m n,
        poly2Coeff (poly2Ring.add (piPoly2.toFun xa) (poly2Ring.mul (piPoly2.toFun xb) (monoPoly2 1 0))) m n =
        poly2Coeff (poly2Ring.add (piPoly2.toFun xa') (poly2Ring.mul (piPoly2.toFun xb') (monoPoly2 1 0))) m n :=
      fun m n => congrFun (congrFun (congrArg poly2Coeff (congrArg Subtype.val h)) m) n
    have hmul : ∀ (u : poly2Ring.El) m n,
        poly2Coeff (poly2Ring.mul (piPoly2.toFun u) (monoPoly2 1 0)) m n =
        if 1 ≤ m then poly2Coeff (piPoly2.toFun u) (m - 1) n else ⟨0, by decide⟩ := by
      intro u m n; rw [poly2Ring.mul_comm, monoPoly2_mul_coeff]; simp only [Int.sub_zero]
    have hmul_raw : ∀ (p : RawPoly2) m n,
        poly2Coeff (poly2Ring.mul (piPoly2.toFun (Quot.mk RawPoly2Rel p)) (monoPoly2 1 0)) m n =
        if 1 ≤ m then poly2Coeff (piPoly2.toFun (Quot.mk RawPoly2Rel p)) (m - 1) n else ⟨0, by decide⟩ :=
      fun p m n => hmul (Quot.mk RawPoly2Rel p) m n
    induction xa using Quot.ind with | _ pa =>
    induction xb using Quot.ind with | _ pb =>
    induction xa' using Quot.ind with | _ pa' =>
    induction xb' using Quot.ind with | _ pb' =>
    constructor
    · apply poly2Nonneg_ext; intro m n
      have hc := hcoeff (2 * m) n
      rw [poly2_add_coeff, poly2_add_coeff, hmul_raw, hmul_raw] at hc
      have hv := congrArg Fin.val hc
      dsimp only [poly2Coeff, piPoly2, rawPi] at hv ⊢
      have hev : 2 * m % 2 = 0 := by omega
      have hdiv : 2 * m / 2 = m := by omega
      have hb0 : ∀ (q : RawPoly2),
          (if 1 ≤ 2 * m then (if (2 * m - 1) % 2 = 0 then q.coeff ((2 * m - 1) / 2) n else ⟨0, by decide⟩)
           else ⟨0, by decide⟩).val = 0 := fun q => by
        by_cases h1 : 1 ≤ 2 * m
        · rw [if_pos h1, if_neg (by omega)]
        · rw [if_neg h1]
      rw [if_pos hev, if_pos hev, hdiv, hb0 pb, hb0 pb'] at hv
      apply Fin.ext
      have h1 := (pa.coeff m n).isLt; have h2 := (pa'.coeff m n).isLt; omega
    · apply poly2Nonneg_ext; intro m n
      have hc := hcoeff (2 * m + 1) n
      rw [poly2_add_coeff, poly2_add_coeff, hmul_raw, hmul_raw] at hc
      have hv := congrArg Fin.val hc
      dsimp only [poly2Coeff, piPoly2, rawPi] at hv ⊢
      have hodd : ¬ (2 * m + 1) % 2 = 0 := by omega
      have h1 : 1 ≤ 2 * m + 1 := by omega
      have hev : (2 * m + 1 - 1) % 2 = 0 := by omega
      have hdiv : (2 * m + 1 - 1) / 2 = m := by omega
      rw [if_neg hodd, if_neg hodd, if_pos h1, if_pos h1, if_pos hev, if_pos hev, hdiv] at hv
      apply Fin.ext
      have hlt1 := (pb.coeff m n).isLt; have hlt2 := (pb'.coeff m n).isLt; omega
  tTrans (i j : Fin 2) := by
    by_cases h : i = j
    · dsimp only [hilb2Cover]; rw [if_pos h]; exact unitOne poly2NonnegRing
    · dsimp only [hilb2Cover]; rw [if_neg h]
      exact if i.val = 0 then uUnit (-1) else uUnit 1
  t_glue i j := by
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    have hi' : i = 0 ∨ i = 1 := by omega
    have hj' : j = 0 ∨ j = 1 := by omega
    have hmono11 : blowupGlue.toFun (monoNonneg 1 0) = monoPoly2 1 1 := by
      apply poly2_ext; intro m n
      dsimp only [poly2Coeff, blowupGlue, monoNonneg, monoPoly2, rawMono]
      by_cases h : m = 1 ∧ n = 1
      · rw [if_pos h, if_pos ⟨h.1, by omega⟩]
      · rw [if_neg h, if_neg (by intro h'; exact h ⟨h'.1, by omega⟩)]
    have hpi_u : ∀ k : Int, piPoly2.toFun (monoPoly2 0 k) = monoPoly2 0 k := fun k => by
      apply poly2_ext; intro m n
      dsimp only [poly2Coeff, piPoly2, rawPi, monoPoly2, rawMono]
      by_cases hm : m % 2 = 0
      · rw [if_pos hm]
        by_cases h : m = 0 ∧ n = k
        · rw [if_pos h, if_pos ⟨by omega, h.2⟩]
        · rw [if_neg h, if_neg (by intro h'; exact h ⟨by omega, h'.2⟩)]
      · rw [if_neg hm, if_neg (by intro h'; omega)]
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
    · change monoNonneg 1 0 = poly2NonnegRing.mul (piNonneg.toFun poly2NonnegRing.one) (monoNonneg 1 0)
      rw [piNonneg.map_one, poly2NonnegRing.one_mul]
    · change monoPoly2 1 0 = poly2Ring.mul (piPoly2.toFun (monoPoly2 0 (-1))) (blowupGlue.toFun (monoNonneg 1 0))
      rw [hpi_u (-1), hmono11]
      apply poly2_ext; intro m n
      rw [monoPoly2_mul_coeff, if_pos (by omega)]
      dsimp only [poly2Coeff, monoPoly2, rawMono]
      by_cases h : m = 1 ∧ n = 0
      · rw [if_pos h, if_pos ⟨by omega, by omega⟩]
      · rw [if_neg h, if_neg (by intro h'; exact h ⟨by omega, by omega⟩)]
    · change blowupGlue.toFun (monoNonneg 1 0) = poly2Ring.mul (piPoly2.toFun (monoPoly2 0 1)) (monoPoly2 1 0)
      rw [hpi_u 1, hmono11]
      apply poly2_ext; intro m n
      rw [monoPoly2_mul_coeff, if_pos (by omega)]
      dsimp only [poly2Coeff, monoPoly2, rawMono]
      by_cases h : m = 1 ∧ n = 1
      · rw [if_pos h, if_pos ⟨by omega, by omega⟩]
      · rw [if_neg h, if_neg (by intro h'; exact h ⟨by omega, by omega⟩)]
    · change monoNonneg 1 0 = poly2NonnegRing.mul (piNonneg.toFun poly2NonnegRing.one) (monoNonneg 1 0)
      rw [piNonneg.map_one, poly2NonnegRing.one_mul]

/-! ### Section 6: Non-Triviality of `F` and `[O(E)]` via Unit Classification in `𝔽₃[e, u]` -/

private theorem cechRel_refl (U : CechCover) (c : CechCocycle U) : CechRel U c c := by
  refine ⟨fun i => unitOne (U.R i), fun i j => ?_⟩
  dsimp only [unitOne]
  rw [(U.resL i j).map_one, (U.resR i j).map_one, (U.R2 i j).one_mul, ring_mul_one]

private theorem cechRel_symm {U : CechCover} {c1 c2 : CechCocycle U} (h : CechRel U c1 c2) :
    CechRel U c2 c1 := by
  rcases h with ⟨u, hu⟩
  refine ⟨fun i => ⟨(u i).inv, (u i).val, by rw [(U.R i).mul_comm, (u i).mul_inv]⟩, fun i j => ?_⟩
  let R := U.R2 i j
  have hL : R.mul ((U.resL i j).toFun (u i).inv) ((U.resL i j).toFun (u i).val) = R.one := by
    rw [← (U.resL i j).map_mul, (U.R i).mul_comm, (u i).mul_inv, (U.resL i j).map_one]
  have hR : R.mul ((U.resR i j).toFun (u j).inv) ((U.resR i j).toFun (u j).val) = R.one := by
    rw [← (U.resR i j).map_mul, (U.R j).mul_comm, (u j).mul_inv, (U.resR i j).map_one]
  dsimp only
  rw [hu i j]
  generalize (U.resL i j).toFun (u i).inv = li at hL ⊢
  generalize (U.resL i j).toFun (u i).val = lv at hL ⊢
  generalize (U.resR i j).toFun (u j).inv = ri at hR ⊢
  generalize (U.resR i j).toFun (u j).val = rv at hR ⊢
  generalize (c2.g i j).val = g
  symm
  calc R.mul (R.mul li (R.mul (R.mul lv g) ri)) rv
      = R.mul (R.mul (R.mul li (R.mul lv g)) ri) rv := by rw [← R.mul_assoc li]
    _ = R.mul (R.mul li (R.mul lv g)) (R.mul ri rv) := R.mul_assoc _ _ _
    _ = R.mul (R.mul li (R.mul lv g)) R.one := by rw [hR]
    _ = R.mul li (R.mul lv g) := ring_mul_one R _
    _ = R.mul (R.mul li lv) g := (R.mul_assoc _ _ _).symm
    _ = R.mul R.one g := by rw [hL]
    _ = g := R.one_mul g

private theorem cechRel_trans {U : CechCover} {c1 c2 c3 : CechCocycle U}
    (h12 : CechRel U c1 c2) (h23 : CechRel U c2 c3) : CechRel U c1 c3 := by
  rcases h12 with ⟨u, hu⟩
  rcases h23 with ⟨v, hv⟩
  refine ⟨fun i => unitMul (U.R i) (u i) (v i), fun i j => ?_⟩
  let R := U.R2 i j
  dsimp only [unitMul]
  rw [hu i j, hv i j, (U.resL i j).map_mul, (U.resR i j).map_mul]
  generalize (U.resL i j).toFun (u i).val = ul
  generalize (U.resL i j).toFun (v i).val = vl
  generalize (U.resR i j).toFun (u j).inv = ur
  generalize (U.resR i j).toFun (v j).inv = vr
  generalize (c3.g i j).val = g
  calc R.mul (R.mul ul (R.mul (R.mul vl g) vr)) ur
      = R.mul (R.mul (R.mul ul (R.mul vl g)) vr) ur := by rw [← R.mul_assoc ul]
    _ = R.mul (R.mul (R.mul (R.mul ul vl) g) vr) ur := by rw [← R.mul_assoc ul vl g]
    _ = R.mul (R.mul (R.mul ul vl) g) (R.mul vr ur) := R.mul_assoc _ _ _

private theorem cechPic_exact {U : CechCover} {c1 c2 : CechCocycle U}
    (h : Quot.mk (CechRel U) c1 = Quot.mk (CechRel U) c2) : CechRel U c1 c2 := by
  let P : CechPic U → Prop :=
    Quot.lift (fun c => CechRel U c1 c) (fun _ _ hab =>
      propext ⟨fun h1 => cechRel_trans h1 hab, fun h2 => cechRel_trans h2 (cechRel_symm hab)⟩)
  have hp : CechRel U c1 c1 = CechRel U c1 c2 := congrArg P h
  exact hp ▸ cechRel_refl U c1

/-- Largest `k ≤ B` with `f k ≠ 0`, or `0` if none. -/
private def maxNZ (f : Nat → Fin 3) : Nat → Nat
  | 0 => 0
  | n + 1 => if f (n + 1) ≠ ⟨0, by decide⟩ then n + 1 else maxNZ f n

private theorem maxNZ_le (f : Nat → Fin 3) (B : Nat) : maxNZ f B ≤ B := by
  induction B with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    dsimp only [maxNZ]
    by_cases h : f (n + 1) ≠ ⟨0, by decide⟩
    · rw [if_pos h]; exact Nat.le_refl _
    · rw [if_neg h]; omega

private theorem maxNZ_gt_zero (f : Nat → Fin 3) (B k : Nat) (hk : k ≤ B) (hgt : k > maxNZ f B) :
    f k = ⟨0, by decide⟩ := by
  induction B with
  | zero => omega
  | succ n ih =>
    dsimp only [maxNZ] at hgt
    by_cases h : f (n + 1) ≠ ⟨0, by decide⟩
    · rw [if_pos h] at hgt; omega
    · rw [if_neg h] at hgt
      by_cases hkn : k = n + 1
      · subst hkn
        have hlt := (f (n + 1)).isLt
        apply Fin.ext; dsimp only
        by_cases hz : (f (n + 1)).val = 0
        · exact hz
        · exfalso; exact h (fun heq => hz (congrArg Fin.val heq))
      · exact ih (by omega) hgt

private theorem maxNZ_spec (f : Nat → Fin 3) (B : Nat)
    (hex : ∃ k, k ≤ B ∧ f k ≠ ⟨0, by decide⟩) : f (maxNZ f B) ≠ ⟨0, by decide⟩ := by
  induction B with
  | zero =>
    rcases hex with ⟨k, hk, hne⟩
    have hk0 : k = 0 := by omega
    subst hk0; exact hne
  | succ n ih =>
    dsimp only [maxNZ]
    by_cases h : f (n + 1) ≠ ⟨0, by decide⟩
    · rw [if_pos h]; exact h
    · rw [if_neg h]
      apply ih
      rcases hex with ⟨k, hk, hne⟩
      refine ⟨k, ?_, hne⟩
      by_cases hkn : k = n + 1
      · subst hkn; exfalso; exact h hne
      · omega

/-- Largest `m ≤ p.bound` such that slice `p.coeff m ·` has a nonzero entry on `0..p.bound`. -/
private def sliceNZ (p : RawPoly2) (m : Nat) : Fin 3 :=
  if p.coeff m (maxNZ (fun k => p.coeff m (k : Int)) p.bound : Int) ≠ ⟨0, by decide⟩
  then ⟨1, by decide⟩ else ⟨0, by decide⟩

private theorem poly2Nonneg_unit_const (u : RingUnit poly2NonnegRing) :
    ∀ m n, (m > 0 ∨ n ≠ 0) → poly2Coeff u.val.1 m n = ⟨0, by decide⟩ := by
  rcases u with ⟨⟨xv, hxv⟩, ⟨xi, hxi⟩, hmul⟩
  induction xv using Quot.ind with | _ p =>
  induction xi using Quot.ind with | _ q =>
  have hprod : ∀ m n, (rawPoly2Mul p q).coeff m n =
      if m = 0 ∧ n = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩ :=
    fun m n => congrFun (congrFun (congrArg poly2Coeff (congrArg Subtype.val hmul)) m) n
  have hp_nonneg : ∀ m (n : Int), n < 0 → p.coeff m n = ⟨0, by decide⟩ := hxv
  have hq_nonneg : ∀ m (n : Int), n < 0 → q.coeff m n = ⟨0, by decide⟩ := hxi
  have hp_ex : ∃ m, m ≤ p.bound ∧ sliceNZ p m ≠ ⟨0, by decide⟩ := by
    have h00 := hprod 0 0
    rw [if_pos ⟨rfl, rfl⟩] at h00
    dsimp only [rawPoly2Mul] at h00
    by_cases hp0 : p.coeff 0 0 = ⟨0, by decide⟩
    · exfalso
      have hsum0 : (sumFin3 1 (fun a =>
          sumInt3 (-(p.bound : Int)) (2 * p.bound + 1) (fun b =>
            ⟨((p.coeff a b).val * (q.coeff (0 - a) (0 - b)).val) % 3, Nat.mod_lt _ (by decide)⟩))) = ⟨0, by decide⟩ := by
        apply pSum_zero; intro a ha
        have ha0 : a = 0 := by omega
        subst ha0
        apply pSum_zero; intro k _
        apply Fin.ext; dsimp only
        by_cases hb : -(p.bound : Int) + (k : Int) = 0
        · rw [hb, hp0]; simp
        · by_cases hblt : -(p.bound : Int) + (k : Int) < 0
          · rw [hp_nonneg 0 _ hblt]; simp
          · rw [hq_nonneg 0 _ (by omega)]; simp
      rw [hsum0] at h00; exact absurd (congrArg Fin.val h00) (by decide)
    · refine ⟨0, Nat.zero_le _, ?_⟩
      dsimp only [sliceNZ]
      have hnz := maxNZ_spec (fun k => p.coeff 0 (k : Int)) p.bound ⟨0, Nat.zero_le _, hp0⟩
      rw [if_pos hnz]; decide
  have hq_ex : ∃ m, m ≤ q.bound ∧ sliceNZ q m ≠ ⟨0, by decide⟩ := by
    have h00 := hprod 0 0
    rw [if_pos ⟨rfl, rfl⟩] at h00
    dsimp only [rawPoly2Mul] at h00
    by_cases hq0 : q.coeff 0 0 = ⟨0, by decide⟩
    · exfalso
      have hsum0 : (sumFin3 1 (fun a =>
          sumInt3 (-(p.bound : Int)) (2 * p.bound + 1) (fun b =>
            ⟨((p.coeff a b).val * (q.coeff (0 - a) (0 - b)).val) % 3, Nat.mod_lt _ (by decide)⟩))) = ⟨0, by decide⟩ := by
        apply pSum_zero; intro a ha
        have ha0 : a = 0 := by omega
        subst ha0
        apply pSum_zero; intro k _
        apply Fin.ext; dsimp only
        by_cases hb : -(p.bound : Int) + (k : Int) = 0
        · rw [hb]; simp only [Int.sub_zero]; rw [hq0]; simp
        · by_cases hblt : -(p.bound : Int) + (k : Int) < 0
          · rw [hp_nonneg 0 _ hblt]; simp
          · rw [hq_nonneg 0 _ (by omega)]; simp
      rw [hsum0] at h00; exact absurd (congrArg Fin.val h00) (by decide)
    · refine ⟨0, Nat.zero_le _, ?_⟩
      dsimp only [sliceNZ]
      have hnz := maxNZ_spec (fun k => q.coeff 0 (k : Int)) q.bound ⟨0, Nat.zero_le _, hq0⟩
      rw [if_pos hnz]; decide
  let dp := maxNZ (sliceNZ p) p.bound
  let dq := maxNZ (sliceNZ q) q.bound
  let np := maxNZ (fun k => p.coeff dp (k : Int)) p.bound
  let nq := maxNZ (fun k => q.coeff dq (k : Int)) q.bound
  have hdp_le : dp ≤ p.bound := maxNZ_le _ _
  have hdq_le : dq ≤ q.bound := maxNZ_le _ _
  have hnp_le : np ≤ p.bound := maxNZ_le _ _
  have hnq_le : nq ≤ q.bound := maxNZ_le _ _
  have hp_top : p.coeff dp (np : Int) ≠ ⟨0, by decide⟩ := by
    have hs := maxNZ_spec (sliceNZ p) p.bound hp_ex
    dsimp only [sliceNZ] at hs
    by_cases h : p.coeff dp (np : Int) ≠ ⟨0, by decide⟩
    · exact h
    · rw [if_neg h] at hs; exact absurd rfl hs
  have hq_top : q.coeff dq (nq : Int) ≠ ⟨0, by decide⟩ := by
    have hs := maxNZ_spec (sliceNZ q) q.bound hq_ex
    dsimp only [sliceNZ] at hs
    by_cases h : q.coeff dq (nq : Int) ≠ ⟨0, by decide⟩
    · exact h
    · rw [if_neg h] at hs; exact absurd rfl hs
  have hp_gt_m : ∀ m n, m > dp → p.coeff m n = ⟨0, by decide⟩ := by
    intro m n hm
    by_cases hmb : m > p.bound
    · exact p.zero_outside m n (Or.inl hmb)
    · by_cases hn0 : n < 0
      · exact hp_nonneg m n hn0
      · by_cases hnb : n > (p.bound : Int)
        · exact p.zero_outside m n (Or.inr (Or.inr hnb))
        · have hs0 : sliceNZ p m = ⟨0, by decide⟩ := maxNZ_gt_zero (sliceNZ p) p.bound m (by omega) hm
          dsimp only [sliceNZ] at hs0
          by_cases hnz : p.coeff m (maxNZ (fun k => p.coeff m (k : Int)) p.bound : Int) ≠ ⟨0, by decide⟩
          · rw [if_pos hnz] at hs0; exact absurd (congrArg Fin.val hs0) (by decide)
          · by_cases hc0 : p.coeff m n = ⟨0, by decide⟩
            · exact hc0
            · exfalso
              have hspec := maxNZ_spec (fun k => p.coeff m (k : Int)) p.bound
                ⟨Int.toNat n, by omega, by
                  have hcast : ((Int.toNat n : Nat) : Int) = n := by omega
                  rw [hcast]; exact hc0⟩
              exact hnz hspec
  have hq_gt_m : ∀ m n, m > dq → q.coeff m n = ⟨0, by decide⟩ := by
    intro m n hm
    by_cases hmb : m > q.bound
    · exact q.zero_outside m n (Or.inl hmb)
    · by_cases hn0 : n < 0
      · exact hq_nonneg m n hn0
      · by_cases hnb : n > (q.bound : Int)
        · exact q.zero_outside m n (Or.inr (Or.inr hnb))
        · have hs0 : sliceNZ q m = ⟨0, by decide⟩ := maxNZ_gt_zero (sliceNZ q) q.bound m (by omega) hm
          dsimp only [sliceNZ] at hs0
          by_cases hnz : q.coeff m (maxNZ (fun k => q.coeff m (k : Int)) q.bound : Int) ≠ ⟨0, by decide⟩
          · rw [if_pos hnz] at hs0; exact absurd (congrArg Fin.val hs0) (by decide)
          · by_cases hc0 : q.coeff m n = ⟨0, by decide⟩
            · exact hc0
            · exfalso
              have hspec := maxNZ_spec (fun k => q.coeff m (k : Int)) q.bound
                ⟨Int.toNat n, by omega, by
                  have hcast : ((Int.toNat n : Nat) : Int) = n := by omega
                  rw [hcast]; exact hc0⟩
              exact hnz hspec
  have hp_gt_n : ∀ n, n > (np : Int) → p.coeff dp n = ⟨0, by decide⟩ := by
    intro n hn
    by_cases hnb : n > (p.bound : Int)
    · exact p.zero_outside dp n (Or.inr (Or.inr hnb))
    · have hcast : ((Int.toNat n : Nat) : Int) = n := by omega
      rw [← hcast]
      exact maxNZ_gt_zero (fun k => p.coeff dp (k : Int)) p.bound (Int.toNat n) (by omega) (by omega)
  have hq_gt_n : ∀ n, n > (nq : Int) → q.coeff dq n = ⟨0, by decide⟩ := by
    intro n hn
    by_cases hnb : n > (q.bound : Int)
    · exact q.zero_outside dq n (Or.inr (Or.inr hnb))
    · have hcast : ((Int.toNat n : Nat) : Int) = n := by omega
      rw [← hcast]
      exact maxNZ_gt_zero (fun k => q.coeff dq (k : Int)) q.bound (Int.toNat n) (by omega) (by omega)
  have hlead : (rawPoly2Mul p q).coeff (dp + dq) ((np : Int) + (nq : Int)) =
      ⟨((p.coeff dp (np : Int)).val * (q.coeff dq (nq : Int)).val) % 3, Nat.mod_lt _ (by decide)⟩ := by
    dsimp only [rawPoly2Mul]
    rw [pSum_single (dp + dq + 1) dp
      (fun a => sumInt3 (-(p.bound : Int)) (2 * p.bound + 1) (fun b =>
        ⟨((p.coeff a b).val * (q.coeff (dp + dq - a) ((np : Int) + (nq : Int) - b)).val) % 3,
         Nat.mod_lt _ (by decide)⟩))
      (by omega) (fun a ha hne =>
      pSum_zero (2 * p.bound + 1) _ (fun k _ => by
        apply Fin.ext; dsimp only
        by_cases hgt : a > dp
        · rw [hp_gt_m a _ hgt]; simp
        · rw [hq_gt_m (dp + dq - a) _ (by omega)]; simp))]
    rw [pSumInt_single p.bound (np : Int) _ (by omega) (fun b _ _ hne => by
      apply Fin.ext; dsimp only
      by_cases hgt : b > (np : Int)
      · rw [hp_gt_n b hgt]; simp
      · have hqgt : (np : Int) + (nq : Int) - b > (nq : Int) := by omega
        have hdm : dp + dq - dp = dq := by omega
        rw [hdm, hq_gt_n _ hqgt]; simp)]
    have hdm : dp + dq - dp = dq := by omega
    have hdn : (np : Int) + (nq : Int) - (np : Int) = (nq : Int) := by omega
    rw [hdm, hdn]
  have hlead_nz : (rawPoly2Mul p q).coeff (dp + dq) ((np : Int) + (nq : Int)) ≠ ⟨0, by decide⟩ := by
    rw [hlead]
    intro heq
    have hv := congrArg Fin.val heq; dsimp only at hv
    have h1 := (p.coeff dp (np : Int)).isLt
    have h2 := (q.coeff dq (nq : Int)).isLt
    have h1z : (p.coeff dp (np : Int)).val ≠ 0 := fun h => hp_top (Fin.ext h)
    have h2z : (q.coeff dq (nq : Int)).val ≠ 0 := fun h => hq_top (Fin.ext h)
    rcases (show (p.coeff dp (np : Int)).val = 1 ∨ (p.coeff dp (np : Int)).val = 2 by omega) with h1' | h1' <;>
    rcases (show (q.coeff dq (nq : Int)).val = 1 ∨ (q.coeff dq (nq : Int)).val = 2 by omega) with h2' | h2' <;>
    rw [h1', h2'] at hv <;> omega
  have hdeg0 : dp + dq = 0 ∧ (np : Int) + (nq : Int) = 0 := by
    have hpr := hprod (dp + dq) ((np : Int) + (nq : Int))
    by_cases h0 : dp + dq = 0 ∧ (np : Int) + (nq : Int) = 0
    · exact h0
    · rw [if_neg h0] at hpr; exact absurd hpr hlead_nz
  have hdp0 : dp = 0 := by omega
  have hnp0 : np = 0 := by omega
  intro m n hmn
  dsimp only [poly2Coeff]
  rcases hmn with hm | hn
  · exact hp_gt_m m n (by omega)
  · by_cases hm0 : m > 0
    · exact hp_gt_m m n (by omega)
    · have hm' : m = 0 := by omega
      subst hm'
      by_cases hnlt : n < 0
      · exact hp_nonneg 0 n hnlt
      · have hngt : n > (np : Int) := by omega
        have h0 := hp_gt_n n hngt
        rw [hdp0] at h0; exact h0

private theorem coboundary_coeff_zero_neg (h0 h1 : RingUnit poly2NonnegRing) (k : Int) (hk : k < 0) :
    poly2Coeff (poly2Ring.mul (poly2Ring.mul (poly2Incl.toFun h0.val) poly2Ring.one)
      (hilb2Glue.toFun h1.inv)) 0 k = ⟨0, by decide⟩ := by
  rw [ring_mul_one]
  have hc0 := poly2Nonneg_unit_const h0
  let h1inv : RingUnit poly2NonnegRing :=
    ⟨h1.inv, h1.val, by rw [poly2NonnegRing.mul_comm, h1.mul_inv]⟩
  have hc1 := poly2Nonneg_unit_const h1inv
  rcases h0 with ⟨⟨x0, _⟩, _, _⟩; rcases h1 with ⟨_, ⟨x1, _⟩, _⟩
  induction x0 using Quot.ind with | _ p0 =>
  induction x1 using Quot.ind with | _ p1 =>
  dsimp only [poly2Coeff, poly2Ring, poly2Incl, hilb2Glue, rawPoly2Mul]
  apply pSum_zero; intro a ha
  have ha0 : a = 0 := by omega
  subst ha0
  apply pSum_zero; intro j _
  apply Fin.ext; dsimp only
  by_cases hb : -(p0.bound : Int) + (j : Int) = 0
  · rw [hb]
    have hne : (2 * ((0 - 0 : Nat) : Int) - (k - 0)) ≠ 0 := by omega
    have h1z := hc1 0 (2 * ((0 - 0 : Nat) : Int) - (k - 0)) (Or.inr hne)
    dsimp only [poly2Coeff, h1inv] at h1z
    rw [h1z]; simp
  · have h0z := hc0 0 _ (Or.inr hb)
    dsimp only [poly2Coeff] at h0z
    rw [h0z]; simp

private theorem blowup_F_nontrivial :
    Quot.mk (CechRel hilb2Cover) (tCocycle blowupCover) ≠ picOne hilb2Cover := by
  intro heq
  have hrel := cechPic_exact heq
  rcases hrel with ⟨h, hh⟩
  have h01 := hh ⟨0, by decide⟩ ⟨1, by decide⟩
  have h01_c := congrFun (congrFun (congrArg poly2Coeff h01) 0) (-1)
  have hR := coboundary_coeff_zero_neg (h ⟨0, by decide⟩) (h ⟨1, by decide⟩) (-1) (by omega)
  change poly2Coeff (monoPoly2 0 (-1)) 0 (-1) =
         poly2Coeff (poly2Ring.mul (poly2Ring.mul (poly2Incl.toFun (h ⟨0, by decide⟩).val) poly2Ring.one)
           (hilb2Glue.toFun (h ⟨1, by decide⟩).inv)) 0 (-1) at h01_c
  rw [hR] at h01_c
  dsimp only [poly2Coeff, monoPoly2, rawMono] at h01_c
  rw [if_pos ⟨rfl, rfl⟩] at h01_c
  exact absurd (congrArg Fin.val h01_c) (by decide)

private theorem blowup_E_nontrivial :
    divClass hilb2Cover (branchDiv blowupCover) ≠ picOne hilb2Cover := by
  intro heq
  have hrel := cechPic_exact heq
  rcases hrel with ⟨h, hh⟩
  have h01 := hh ⟨0, by decide⟩ ⟨1, by decide⟩
  have h01_c := congrFun (congrFun (congrArg poly2Coeff h01) 0) (-2)
  have hR := coboundary_coeff_zero_neg (h ⟨0, by decide⟩) (h ⟨1, by decide⟩) (-2) (by omega)
  change poly2Coeff (poly2Ring.mul (monoPoly2 0 (-1)) (monoPoly2 0 (-1))) 0 (-2) =
         poly2Coeff (poly2Ring.mul (poly2Ring.mul (poly2Incl.toFun (h ⟨0, by decide⟩).val) poly2Ring.one)
           (hilb2Glue.toFun (h ⟨1, by decide⟩).inv)) 0 (-2) at h01_c
  rw [hR, monoPoly2_mul_coeff, if_pos (by omega)] at h01_c
  dsimp only [poly2Coeff, monoPoly2, rawMono] at h01_c
  rw [if_pos ⟨by omega, by omega⟩] at h01_c
  exact absurd (congrArg Fin.val h01_c) (by decide)

/-! ### Section 7: Final Assembly -/

theorem OMA.solution : type_of% @OMA.S_mo_302384.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro U D
    exact ⟨fun i s => doubleCover_tau_mod_t D i s,
           fun i => doubleCover_norm_t D i,
           ⟨Quot.mk (CechRel U) (tCocycle D), doubleCover_pic_sq D⟩⟩
  · intro R inv2 b c h2
    exact universal_quad_disc R inv2 b c h2
  · exact ⟨blowupCover, Quot.mk (CechRel hilb2Cover) (tCocycle blowupCover),
           doubleCover_pic_sq blowupCover,
           blowup_F_nontrivial,
           blowup_E_nontrivial⟩
