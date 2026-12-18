import OMAStatements.S_mo_282862

open OMA.S_mo_282862

namespace OMA.P_mo_282862

/-! ### Section 1: Exact Arithmetic and Equality in `Z[1/p]` -/

private theorem p_pos {p : Nat} (hp : IsPrimeInt p) : (0 : Int) < (p : Int) := by
  have h2 := hp.1
  omega

private theorem p_pow_pos {p : Nat} (hp : IsPrimeInt p) (k : Nat) :
    (0 : Int) < (p : Int) ^ k := by
  induction k with
  | zero => rw [Int.pow_zero]; decide
  | succ j ih =>
    rw [Int.pow_succ]
    exact Int.mul_pos ih (p_pos hp)

private theorem p_pow_ne_zero {p : Nat} (hp : IsPrimeInt p) (k : Nat) :
    (p : Int) ^ k ≠ 0 := by
  have h := p_pow_pos hp k
  omega

private theorem mul_right_cancel_pos {a b c : Int} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  have h0 : (a - b) * c = 0 := by
    rw [Int.sub_mul, h, Int.sub_self]
  cases Int.mul_eq_zero.mp h0 with
  | inl hab => omega
  | inr hc0 => exact False.elim (hc hc0)

private theorem zlocEquiv_trans {p : Nat} (hp : IsPrimeInt p) {x y z : ZLocRaw}
    (h1 : zlocEquiv p x y) (h2 : zlocEquiv p y z) : zlocEquiv p x z := by
  unfold zlocEquiv at h1 h2 ⊢
  apply mul_right_cancel_pos (p_pow_ne_zero hp y.2)
  calc
    x.1 * (p : Int) ^ z.2 * (p : Int) ^ y.2
        = (x.1 * (p : Int) ^ y.2) * (p : Int) ^ z.2 := by
            rw [Int.mul_assoc, Int.mul_comm ((p : Int) ^ z.2) ((p : Int) ^ y.2), ← Int.mul_assoc]
    _ = (y.1 * (p : Int) ^ x.2) * (p : Int) ^ z.2 := by rw [h1]
    _ = (y.1 * (p : Int) ^ z.2) * (p : Int) ^ x.2 := by
            rw [Int.mul_assoc, Int.mul_comm ((p : Int) ^ x.2) ((p : Int) ^ z.2), ← Int.mul_assoc]
    _ = (z.1 * (p : Int) ^ y.2) * (p : Int) ^ x.2 := by rw [h2]
    _ = z.1 * (p : Int) ^ x.2 * (p : Int) ^ y.2 := by
            rw [Int.mul_assoc, Int.mul_comm ((p : Int) ^ y.2) ((p : Int) ^ x.2), ← Int.mul_assoc]

private theorem zlocEquiv_symm {p : Nat} {x y : ZLocRaw}
    (h : zlocEquiv p x y) : zlocEquiv p y x :=
  h.symm

private def zlocRel {p : Nat} (hp : IsPrimeInt p) (x : ZLocRaw) : ZLocP p → Prop :=
  Quot.lift (fun y => zlocEquiv p x y)
    (fun _ _ hy => propext ⟨fun h => zlocEquiv_trans hp h hy,
      fun h => zlocEquiv_trans hp h (zlocEquiv_symm hy)⟩)

private theorem mkZLoc_eq_iff {p : Nat} (hp : IsPrimeInt p) {a1 a2 : Int} {k1 k2 : Nat} :
    mkZLoc p a1 k1 = mkZLoc p a2 k2 ↔ a1 * (p : Int) ^ k2 = a2 * (p : Int) ^ k1 := by
  constructor
  · intro h
    have hrefl : zlocRel hp (a1, k1) (mkZLoc p a1 k1) := rfl
    rw [h] at hrefl
    exact hrefl
  · intro h
    exact Quot.sound h

private theorem zloc_mul_add_left {p : Nat} (c : Int) (x y : ZLocP p) :
    zlocMul p (intToZLoc p c) (zlocAdd p x y) =
      zlocAdd p (zlocMul p (intToZLoc p c) x) (zlocMul p (intToZLoc p c) y) := by
  induction x using Quot.ind with
  | _ x =>
    induction y using Quot.ind with
    | _ y =>
      apply Quot.sound
      change (c * (x.1 * (p : Int) ^ y.2 + y.1 * (p : Int) ^ x.2)) *
          (p : Int) ^ (0 + x.2 + (0 + y.2)) =
        (c * x.1 * (p : Int) ^ (0 + y.2) + c * y.1 * (p : Int) ^ (0 + x.2)) *
          (p : Int) ^ (0 + (x.2 + y.2))
      have h0x : 0 + x.2 = x.2 := Nat.zero_add x.2
      have h0y : 0 + y.2 = y.2 := Nat.zero_add y.2
      have h0xy : 0 + (x.2 + y.2) = x.2 + y.2 := Nat.zero_add (x.2 + y.2)
      rw [h0x, h0y, h0xy, Int.mul_add, Int.mul_assoc, Int.mul_assoc]

private theorem zloc_sub_smul {p : Nat} (a b : Int) (x : ZLocP p) :
    zlocSub p (zlocMul p (intToZLoc p a) x) (zlocMul p (intToZLoc p b) x) =
      zlocMul p (intToZLoc p (a - b)) x := by
  induction x using Quot.ind with
  | _ x =>
    apply Quot.sound
    change (a * x.1 * (p : Int) ^ (0 + x.2) + -(b * x.1) * (p : Int) ^ (0 + x.2)) *
        (p : Int) ^ (0 + x.2) =
      (a - b) * x.1 * (p : Int) ^ (0 + x.2 + (0 + x.2))
    have h0x : 0 + x.2 = x.2 := Nat.zero_add x.2
    rw [h0x, Int.pow_add, ← Int.add_mul, ← Int.sub_eq_add_neg,
      ← Int.sub_mul, Int.mul_assoc ((a - b) * x.1)]

private theorem zloc_smul_mul {p : Nat} (a b : Int) (x : ZLocP p) :
    zlocMul p (intToZLoc p a) (zlocMul p (intToZLoc p b) x) =
      zlocMul p (intToZLoc p (a * b)) x := by
  induction x using Quot.ind with
  | _ x =>
    apply Quot.sound
    change a * (b * x.1) * (p : Int) ^ (0 + x.2) = a * b * x.1 * (p : Int) ^ (0 + (0 + x.2))
    have h0 : 0 + (0 + x.2) = 0 + x.2 := by omega
    rw [h0, Int.mul_assoc a b x.1, Int.mul_assoc a (b * x.1)]

private theorem zloc_add_comm {p : Nat} (x y : ZLocP p) :
    zlocAdd p x y = zlocAdd p y x := by
  induction x using Quot.ind with
  | _ x =>
    induction y using Quot.ind with
    | _ y =>
      apply Quot.sound
      change (x.1 * (p : Int) ^ y.2 + y.1 * (p : Int) ^ x.2) * (p : Int) ^ (y.2 + x.2) =
        (y.1 * (p : Int) ^ x.2 + x.1 * (p : Int) ^ y.2) * (p : Int) ^ (x.2 + y.2)
      rw [Int.add_comm (x.1 * (p : Int) ^ y.2), Nat.add_comm y.2 x.2]

private theorem zloc_add_assoc {p : Nat} (x y z : ZLocP p) :
    zlocAdd p (zlocAdd p x y) z = zlocAdd p x (zlocAdd p y z) := by
  induction x using Quot.ind with
  | _ x =>
    induction y using Quot.ind with
    | _ y =>
      induction z using Quot.ind with
      | _ z =>
        apply Quot.sound
        change ((x.1 * (p : Int) ^ y.2 + y.1 * (p : Int) ^ x.2) * (p : Int) ^ z.2 +
            z.1 * (p : Int) ^ (x.2 + y.2)) * (p : Int) ^ (x.2 + (y.2 + z.2)) =
          (x.1 * (p : Int) ^ (y.2 + z.2) +
            (y.1 * (p : Int) ^ z.2 + z.1 * (p : Int) ^ y.2) * (p : Int) ^ x.2) *
            (p : Int) ^ (x.2 + y.2 + z.2)
        have hassoc : x.2 + (y.2 + z.2) = x.2 + y.2 + z.2 := (Nat.add_assoc x.2 y.2 z.2).symm
        rw [hassoc]
        congr 1
        rw [Int.add_mul, Int.add_mul, Int.pow_add, Int.pow_add, Int.mul_assoc x.1,
          Int.mul_assoc y.1, Int.mul_assoc z.1,
          Int.mul_assoc y.1 ((p : Int) ^ z.2) ((p : Int) ^ x.2),
          Int.mul_comm ((p : Int) ^ z.2) ((p : Int) ^ x.2),
          Int.mul_comm ((p : Int) ^ y.2) ((p : Int) ^ x.2),
          Int.add_assoc]

private theorem zloc_zero_add {p : Nat} (x : ZLocP p) :
    zlocAdd p (intToZLoc p 0) x = x := by
  induction x using Quot.ind with
  | _ x =>
    apply Quot.sound
    change (0 * (p : Int) ^ x.2 + x.1 * (p : Int) ^ 0) * (p : Int) ^ x.2 =
      x.1 * (p : Int) ^ (0 + x.2)
    have h0 : 0 + x.2 = x.2 := Nat.zero_add x.2
    rw [h0, Int.zero_mul, Int.zero_add, Int.pow_zero, Int.mul_one]

private theorem zloc_add_zero {p : Nat} (x : ZLocP p) :
    zlocAdd p x (intToZLoc p 0) = x := by
  rw [zloc_add_comm, zloc_zero_add]

private theorem zloc_smul_zero {p : Nat} (c : Int) :
    zlocMul p (intToZLoc p c) (intToZLoc p 0) = intToZLoc p 0 := by
  apply Quot.sound
  change c * 0 * (p : Int) ^ 0 = 0 * (p : Int) ^ (0 + 0)
  simp

/-! ### Section 2: Prime Divisibility Helpers and `p`-Order Laws -/

private theorem prime_dvd_pow_mul {p : Nat} (hp : IsPrimeInt p) (k : Nat) (a b : Int)
    (h : (p : Int) ^ k ∣ a * b) (hna : ¬ ((p : Int) ∣ a)) : (p : Int) ^ k ∣ b := by
  induction k generalizing b with
  | zero =>
    rw [Int.pow_zero]
    exact Int.one_dvd b
  | succ j ih =>
    have hp_dvd : (p : Int) ∣ a * b := by
      obtain ⟨t, ht⟩ := h
      refine ⟨(p : Int) ^ j * t, ?_⟩
      rw [Int.pow_succ] at ht
      rw [ht, Int.mul_assoc, Int.mul_left_comm ((p : Int) ^ j) (p : Int) t]
    cases hp.2 a b hp_dvd with
    | inl ha => exact False.elim (hna ha)
    | inr hb =>
      obtain ⟨b', hb'⟩ := hb
      have h' : (p : Int) ^ j ∣ a * b' := by
        obtain ⟨t, ht⟩ := h
        refine ⟨t, ?_⟩
        apply mul_right_cancel_pos (show (p : Int) ≠ 0 by have := p_pos hp; omega)
        rw [Int.mul_assoc a b' (p : Int), Int.mul_comm b' (p : Int), ← hb',
          Int.mul_right_comm ((p : Int) ^ j) t (p : Int), ← Int.pow_succ]
        exact ht
      obtain ⟨q, hq⟩ := ih b' h'
      refine ⟨q, ?_⟩
      rw [hb', hq, Int.pow_succ, Int.mul_left_comm (p : Int) ((p : Int) ^ j) q,
        Int.mul_assoc ((p : Int) ^ j) (p : Int) q]

private theorem prime_not_dvd_pow_forces_dvd {p : Nat} (hp : IsPrimeInt p) :
    ∀ (k : Nat) (d a : Int),
      1 ≤ k →
      ¬ ((p : Int) ^ k ∣ d) →
      ((p : Int) ^ k ∣ d * a) →
      (p : Int) ∣ a := by
  intro k
  induction k with
  | zero => intro _ _ hk; omega
  | succ j ih =>
    intro d a _ hnd hdvd
    have hp_da : (p : Int) ∣ d * a := by
      obtain ⟨t, ht⟩ := hdvd
      refine ⟨(p : Int) ^ j * t, ?_⟩
      rw [Int.pow_succ] at ht
      rw [ht, Int.mul_assoc, Int.mul_left_comm ((p : Int) ^ j) (p : Int) t]
    cases hp.2 d a hp_da with
    | inr ha => exact ha
    | inl hd =>
      cases j with
      | zero =>
        rw [Int.pow_one] at hnd
        exact False.elim (hnd hd)
      | succ m =>
        obtain ⟨d', hd'⟩ := hd
        have hnd' : ¬ ((p : Int) ^ (m + 1) ∣ d') := by
          intro hdm
          apply hnd
          obtain ⟨q, hq⟩ := hdm
          refine ⟨q, ?_⟩
          rw [hd', hq, Int.pow_succ (p : Int) (m + 1),
            Int.mul_left_comm (p : Int) ((p : Int) ^ (m + 1)) q, Int.mul_assoc]
        have hdvd' : (p : Int) ^ (m + 1) ∣ d' * a := by
          obtain ⟨t, ht⟩ := hdvd
          refine ⟨t, ?_⟩
          apply mul_right_cancel_pos (show (p : Int) ≠ 0 by have := p_pos hp; omega)
          rw [Int.mul_right_comm d' a (p : Int), Int.mul_comm d' (p : Int), ← hd']
          rw [Int.pow_succ] at ht
          rw [Int.mul_assoc ((p : Int) ^ (m + 1)) t (p : Int),
            Int.mul_comm t (p : Int), ← Int.mul_assoc]
          exact ht
        exact ih d' a (by omega) hnd' hdvd'

private theorem hasPOrderGe_zero_iff {p : Nat} (x : ZLocP p) :
    HasPOrderGe p 0 x ↔ ∃ a : Int, x = intToZLoc p a := by
  constructor
  · intro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    rw [Int.pow_zero, Int.mul_one] at ha
    exact ha
  · intro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    change x = mkZLoc p (a * (p : Int) ^ 0) 0
    rw [Int.pow_zero, Int.mul_one]
    exact ha

private theorem hasPOrderGe_zero_add {p : Nat} {x y : ZLocP p}
    (hx : HasPOrderGe p 0 x) (hy : HasPOrderGe p 0 y) :
    HasPOrderGe p 0 (zlocAdd p x y) := by
  obtain ⟨a, ha⟩ := (hasPOrderGe_zero_iff x).mp hx
  obtain ⟨b, hb⟩ := (hasPOrderGe_zero_iff y).mp hy
  apply (hasPOrderGe_zero_iff _).mpr
  refine ⟨a + b, ?_⟩
  rw [ha, hb]
  apply Quot.sound
  change (a * (p : Int) ^ 0 + b * (p : Int) ^ 0) * (p : Int) ^ 0 = (a + b) * (p : Int) ^ (0 + 0)
  simp

private theorem hasPOrderGe_zero_sub {p : Nat} {x y : ZLocP p}
    (hx : HasPOrderGe p 0 x) (hy : HasPOrderGe p 0 y) :
    HasPOrderGe p 0 (zlocSub p x y) := by
  obtain ⟨a, ha⟩ := (hasPOrderGe_zero_iff x).mp hx
  obtain ⟨b, hb⟩ := (hasPOrderGe_zero_iff y).mp hy
  apply (hasPOrderGe_zero_iff _).mpr
  refine ⟨a - b, ?_⟩
  rw [ha, hb]
  apply Quot.sound
  change (a * (p : Int) ^ 0 + -b * (p : Int) ^ 0) * (p : Int) ^ 0 = (a - b) * (p : Int) ^ (0 + 0)
  simp [Int.sub_eq_add_neg]

private theorem hasPOrderGe_zero_smul {p : Nat} (c : Int) {x : ZLocP p}
    (hx : HasPOrderGe p 0 x) :
    HasPOrderGe p 0 (zlocMul p (intToZLoc p c) x) := by
  obtain ⟨a, ha⟩ := (hasPOrderGe_zero_iff x).mp hx
  apply (hasPOrderGe_zero_iff _).mpr
  refine ⟨c * a, ?_⟩
  rw [ha]
  apply Quot.sound
  change c * a * (p : Int) ^ 0 = c * a * (p : Int) ^ (0 + 0)
  rfl

private theorem hasPOrderGe_smul_omega_p_zero {p : Nat} (hp : IsPrimeInt p)
    {omega : Int} (hnd : ¬ ((p : Int) ∣ omega)) {x : ZLocP p}
    (h : HasPOrderGe p 0 (zlocMul p (intToZLoc p (omega * (p : Int))) x)) :
    HasPOrderGe p (-1) x := by
  induction x using Quot.ind with
  | _ x =>
    obtain ⟨b, hb⟩ := (hasPOrderGe_zero_iff _).mp h
    have heq := (mkZLoc_eq_iff hp).mp hb
    change omega * (p : Int) * x.1 * (p : Int) ^ 0 = b * (p : Int) ^ (0 + x.2) at heq
    have h0x : 0 + x.2 = x.2 := Nat.zero_add x.2
    rw [h0x, Int.pow_zero, Int.mul_one] at heq
    cases x with
    | mk x1 x2 =>
      cases x2 with
      | zero =>
        refine ⟨x1 * (p : Int), ?_⟩
        apply Quot.sound
        change x1 * (p : Int) ^ 1 = x1 * (p : Int) * (p : Int) ^ 0
        rw [Int.pow_one, Int.pow_zero, Int.mul_one]
      | succ k =>
        have hdvd : (p : Int) ^ k ∣ omega * x1 := by
          refine ⟨b, ?_⟩
          apply mul_right_cancel_pos (show (p : Int) ≠ 0 by have := p_pos hp; omega)
          rw [Int.mul_right_comm omega x1 (p : Int), Int.mul_right_comm ((p : Int) ^ k) b (p : Int),
            ← Int.pow_succ, Int.mul_comm ((p : Int) ^ (k + 1)) b]
          exact heq
        have hx_dvd : (p : Int) ^ k ∣ x1 := prime_dvd_pow_mul hp k omega x1 hdvd hnd
        obtain ⟨a, ha⟩ := hx_dvd
        refine ⟨a, ?_⟩
        apply Quot.sound
        change x1 * (p : Int) ^ 1 = a * (p : Int) ^ (k + 1)
        rw [ha, Int.pow_one, Int.pow_succ, Int.mul_right_comm ((p : Int) ^ k) a (p : Int),
          Int.mul_comm ((p : Int) ^ k * (p : Int)) a]

private theorem hasPOrderGe_smul_omega_p_one_iff {p : Nat} (hp : IsPrimeInt p)
    {omega : Int} (hnd : ¬ ((p : Int) ∣ omega)) (x : ZLocP p) :
    HasPOrderGe p 1 (zlocMul p (intToZLoc p (omega * (p : Int))) x) ↔ HasPOrderGe p 0 x := by
  constructor
  · intro h
    induction x using Quot.ind with
    | _ x =>
      obtain ⟨b, hb⟩ := h
      have heq := (mkZLoc_eq_iff hp).mp hb
      change omega * (p : Int) * x.1 * (p : Int) ^ 0 =
        b * (p : Int) ^ 1 * (p : Int) ^ (0 + x.2) at heq
      have h0x : 0 + x.2 = x.2 := Nat.zero_add x.2
      rw [h0x, Int.pow_zero, Int.mul_one, Int.pow_one] at heq
      have hdvd : (p : Int) ^ x.2 ∣ omega * x.1 := by
        refine ⟨b, ?_⟩
        apply mul_right_cancel_pos (show (p : Int) ≠ 0 by have := p_pos hp; omega)
        rw [Int.mul_right_comm omega x.1 (p : Int), heq, Int.mul_assoc,
          Int.mul_comm (p : Int) ((p : Int) ^ x.2), ← Int.mul_assoc,
          Int.mul_comm b ((p : Int) ^ x.2)]
      obtain ⟨a, ha⟩ := prime_dvd_pow_mul hp x.2 omega x.1 hdvd hnd
      apply (hasPOrderGe_zero_iff _).mpr
      refine ⟨a, ?_⟩
      apply Quot.sound
      change x.1 * (p : Int) ^ 0 = a * (p : Int) ^ x.2
      rw [ha, Int.pow_zero, Int.mul_one, Int.mul_comm]
  · intro h
    obtain ⟨a, ha⟩ := (hasPOrderGe_zero_iff x).mp h
    refine ⟨omega * a, ?_⟩
    rw [ha]
    apply Quot.sound
    change omega * (p : Int) * a * (p : Int) ^ 0 =
      omega * a * (p : Int) ^ 1 * (p : Int) ^ (0 + 0)
    rw [Int.pow_zero, Int.pow_one, Int.mul_one, Int.mul_one, Int.mul_right_comm]

/-! ### Section 3: Parts (1) and (2) — Soundness, Sharp Bound, and Higher-Order Congruence -/

private theorem deltaOp_eigen {Idx : Type} {p : Nat}
    {T : (Idx → ZLocP p) → (Idx → ZLocP p)}
    {F G : Idx → ZLocP p} {lamF lamG : Int}
    (hT : IsPIntegralOp p T)
    (hF : T F = smulSeries p lamF F)
    (hG : T G = smulSeries p lamG G) :
    deltaOp p T lamG (addSeries p F G) = smulSeries p (lamF - lamG) F := by
  funext n
  unfold deltaOp subSeries
  rw [hT.1 F G, hF, hG]
  unfold addSeries smulSeries
  rw [zloc_mul_add_left]
  rw [zloc_add_comm (zlocMul p (intToZLoc p lamF) (F n)),
    zloc_add_comm (zlocMul p (intToZLoc p lamG) (F n))]
  have hre :
      zlocSub p
        (zlocAdd p (zlocMul p (intToZLoc p lamG) (G n)) (zlocMul p (intToZLoc p lamF) (F n)))
        (zlocAdd p (zlocMul p (intToZLoc p lamG) (G n)) (zlocMul p (intToZLoc p lamG) (F n))) =
      zlocSub p (zlocMul p (intToZLoc p lamF) (F n)) (zlocMul p (intToZLoc p lamG) (F n)) := by
    have hstep : ∀ u v w : ZLocP p,
        zlocSub p (zlocAdd p u v) (zlocAdd p u w) = zlocSub p v w := by
      intro u v w
      induction u using Quot.ind with
      | _ u =>
        induction v using Quot.ind with
        | _ v =>
          induction w using Quot.ind with
          | _ w =>
            apply Quot.sound
            change ((u.1 * (p : Int) ^ v.2 + v.1 * (p : Int) ^ u.2) * (p : Int) ^ (u.2 + w.2) +
                -(u.1 * (p : Int) ^ w.2 + w.1 * (p : Int) ^ u.2) * (p : Int) ^ (u.2 + v.2)) *
                (p : Int) ^ (v.2 + w.2) =
              (v.1 * (p : Int) ^ w.2 + -w.1 * (p : Int) ^ v.2) *
                (p : Int) ^ (u.2 + v.2 + (u.2 + w.2))
            rw [Int.add_mul, Int.add_mul, Int.neg_add, Int.add_mul, Int.add_mul,
              Int.add_mul]
            simp only [Int.neg_mul, Int.pow_add]
            have hsum' :
                u.1 * (p : Int) ^ v.2 * ((p : Int) ^ u.2 * (p : Int) ^ w.2) *
                    ((p : Int) ^ v.2 * (p : Int) ^ w.2) +
                  v.1 * (p : Int) ^ u.2 * ((p : Int) ^ u.2 * (p : Int) ^ w.2) *
                    ((p : Int) ^ v.2 * (p : Int) ^ w.2) +
                (-(u.1 * (p : Int) ^ w.2 * ((p : Int) ^ u.2 * (p : Int) ^ v.2) *
                    ((p : Int) ^ v.2 * (p : Int) ^ w.2)) +
                  -(w.1 * (p : Int) ^ u.2 * ((p : Int) ^ u.2 * (p : Int) ^ v.2) *
                    ((p : Int) ^ v.2 * (p : Int) ^ w.2))) =
                v.1 * (p : Int) ^ u.2 * ((p : Int) ^ u.2 * (p : Int) ^ w.2) *
                    ((p : Int) ^ v.2 * (p : Int) ^ w.2) +
                  -(w.1 * (p : Int) ^ u.2 * ((p : Int) ^ u.2 * (p : Int) ^ v.2) *
                    ((p : Int) ^ v.2 * (p : Int) ^ w.2)) := by
              have hcancel' :
                  u.1 * (p : Int) ^ v.2 * ((p : Int) ^ u.2 * (p : Int) ^ w.2) *
                      ((p : Int) ^ v.2 * (p : Int) ^ w.2) =
                  u.1 * (p : Int) ^ w.2 * ((p : Int) ^ u.2 * (p : Int) ^ v.2) *
                      ((p : Int) ^ v.2 * (p : Int) ^ w.2) := by
                congr 1
                rw [Int.mul_assoc, Int.mul_assoc,
                  Int.mul_left_comm ((p : Int) ^ v.2) ((p : Int) ^ u.2),
                  Int.mul_left_comm ((p : Int) ^ w.2) ((p : Int) ^ u.2),
                  Int.mul_comm ((p : Int) ^ v.2) ((p : Int) ^ w.2)]
              rw [hcancel']
              omega
            rw [hsum', Int.add_mul, Int.neg_mul]
            congr 1
            · simp only [Int.mul_assoc, ← Int.pow_add]
              congr 1; congr 1; omega
            · congr 1
              simp only [Int.mul_assoc, ← Int.pow_add]
              congr 1; congr 1; omega
    exact hstep _ _ _
  rw [hre, zloc_sub_smul]

private theorem part1_soundness {p : Nat} (hp : IsPrimeInt p)
    (Idx : Type) (T : (Idx → ZLocP p) → (Idx → ZLocP p))
    (F G : Idx → ZLocP p) (lamF lamG omega : Int)
    (hT : IsPIntegralOp p T)
    (hF : T F = smulSeries p lamF F)
    (hG : T G = smulSeries p lamG G)
    (hcong : lamF - lamG = omega * (p : Int))
    (hXi : SeriesPOrderGe p 0 (addSeries p F G)) :
    deltaOp p T lamG (addSeries p F G) = smulSeries p (omega * (p : Int)) F ∧
    SeriesPOrderGe p 0 (deltaOp p T lamG (addSeries p F G)) ∧
    (¬ ((p : Int) ∣ omega) →
      SeriesPOrderGe p (-1) F ∧
      (SeriesPOrderGe p 1 (deltaOp p T lamG (addSeries p F G)) ↔
       SeriesPOrderGe p 0 F)) := by
  have hdel : deltaOp p T lamG (addSeries p F G) = smulSeries p (omega * (p : Int)) F := by
    rw [deltaOp_eigen hT hF hG, hcong]
  have hdel0 : SeriesPOrderGe p 0 (deltaOp p T lamG (addSeries p F G)) := by
    intro n
    unfold deltaOp subSeries smulSeries
    exact hasPOrderGe_zero_sub (hT.2.2 _ hXi n) (hasPOrderGe_zero_smul lamG (hXi n))
  refine ⟨hdel, hdel0, ?_⟩
  intro hnd
  constructor
  · intro n
    have h0 := hdel0 n
    rw [hdel] at h0
    exact hasPOrderGe_smul_omega_p_zero hp hnd h0
  · constructor
    · intro h1 n
      have h1n := h1 n
      rw [hdel] at h1n
      exact (hasPOrderGe_smul_omega_p_one_iff hp hnd (F n)).mp h1n
    · intro h0 n
      rw [hdel]
      exact (hasPOrderGe_smul_omega_p_one_iff hp hnd (F n)).mpr (h0 n)

private theorem part2_higher_congruence {p : Nat} (hp : IsPrimeInt p)
    (Idx : Type) (T : (Idx → ZLocP p) → (Idx → ZLocP p))
    (F G : Idx → ZLocP p) (lamF lamG : Int) (k : Nat)
    (hk : 1 ≤ k)
    (hT : IsPIntegralOp p T)
    (hF : T F = smulSeries p lamF F)
    (hG : T G = smulSeries p lamG G)
    (hXi : SeriesPOrderGe p 0 (addSeries p F G))
    (hFexact : SeriesPOrderEq p (-(k : Int)) F) :
    ((p : Int) ^ k ∣ (lamF - lamG)) := by
  if hdvd : (p : Int) ^ k ∣ (lamF - lamG) then
    exact hdvd
  else
    exfalso
    apply hFexact.2
    intro n
    have hdel : deltaOp p T lamG (addSeries p F G) = smulSeries p (lamF - lamG) F :=
      deltaOp_eigen hT hF hG
    have hdel0 : HasPOrderGe p 0 (smulSeries p (lamF - lamG) F n) := by
      rw [← hdel]
      unfold deltaOp subSeries smulSeries
      exact hasPOrderGe_zero_sub (hT.2.2 _ hXi n) (hasPOrderGe_zero_smul lamG (hXi n))
    have hFn := hFexact.1 n
    cases k with
    | zero => omega
    | succ m =>
      have hneg : -((m + 1 : Nat) : Int) = Int.negSucc m := rfl
      rw [hneg] at hFn
      obtain ⟨a, ha⟩ := hFn
      obtain ⟨b, hb⟩ := (hasPOrderGe_zero_iff _).mp hdel0
      unfold smulSeries at hb
      rw [ha] at hb
      have heq := (mkZLoc_eq_iff hp).mp hb
      change (lamF - lamG) * a * (p : Int) ^ 0 = b * (p : Int) ^ (0 + (m + 1)) at heq
      have h0m : 0 + (m + 1) = m + 1 := Nat.zero_add (m + 1)
      rw [h0m, Int.pow_zero, Int.mul_one] at heq
      have hpk_da : (p : Int) ^ (m + 1) ∣ (lamF - lamG) * a := ⟨b, by rw [heq, Int.mul_comm]⟩
      have hpa : (p : Int) ∣ a := prime_not_dvd_pow_forces_dvd hp (m + 1) (lamF - lamG) a (by omega) hdvd hpk_da
      obtain ⟨a', ha'⟩ := hpa
      cases m with
      | zero =>
        have hm0 : -((0 + 1 : Nat) : Int) + 1 = 0 := by omega
        rw [hm0]
        apply (hasPOrderGe_zero_iff _).mpr
        refine ⟨a', ?_⟩
        rw [ha]
        apply Quot.sound
        change a * (p : Int) ^ 0 = a' * (p : Int) ^ 1
        rw [ha', Int.pow_zero, Int.pow_one, Int.mul_one, Int.mul_comm]
      | succ j =>
        have hmj : -((j + 1 + 1 : Nat) : Int) + 1 = Int.negSucc j := by
          change -((j + 1 + 1 : Nat) : Int) + 1 = -((j + 1 : Nat) : Int)
          omega
        rw [hmj]
        refine ⟨a', ?_⟩
        rw [ha]
        apply Quot.sound
        change a * (p : Int) ^ (j + 1) = a' * (p : Int) ^ (j + 1 + 1)
        rw [ha', Int.pow_succ (p : Int) (j + 1), Int.mul_comm (p : Int) a',
          Int.mul_assoc a' (p : Int) ((p : Int) ^ (j + 1)),
          Int.mul_comm (p : Int) ((p : Int) ^ (j + 1))]

/-! ### Section 4: Part (3) — General Counterexample Family on Genus-2 Siegel Indices -/

private def idxA : SiegelIdx := (1, 0, 1)
private def idxB : SiegelIdx := (2, 0, 2)

private theorem idxA_ne_idxB : idxA ≠ idxB := by decide

private def ceOp (p : Nat) (lamF lamG : Int)
    (H : SiegelIdx → ZLocP p) : SiegelIdx → ZLocP p :=
  let omega := (lamF - lamG) / (p : Int)
  fun idx =>
    if idx = idxA then
      zlocAdd p (zlocMul p (intToZLoc p lamF) (H idxA))
                (zlocMul p (intToZLoc p omega) (H idxB))
    else
      zlocMul p (intToZLoc p lamG) (H idx)

private def ceF (p : Nat) : SiegelIdx → ZLocP p :=
  fun idx => if idx = idxA then mkZLoc p 1 1 else intToZLoc p 0

private def ceG (p : Nat) : SiegelIdx → ZLocP p :=
  fun idx =>
    if idx = idxA then mkZLoc p (-1) 1
    else if idx = idxB then intToZLoc p 1
    else intToZLoc p 0

private theorem div_mul_of_dvd {p : Nat} (hp : IsPrimeInt p) {x : Int}
    (hd : (p : Int) ∣ x) : (x / (p : Int)) * (p : Int) = x := by
  obtain ⟨w, hw⟩ := hd
  have hp0 : (p : Int) ≠ 0 := by have := p_pos hp; omega
  rw [hw, Int.mul_ediv_cancel_left w hp0, Int.mul_comm]

private theorem ceOp_isPIntegral {p : Nat} (lamF lamG : Int) :
    IsPIntegralOp p (ceOp p lamF lamG) := by
  refine ⟨?_, ?_, ?_⟩
  · intro F G
    funext idx
    unfold ceOp addSeries
    if h : idx = idxA then
      simp only [h, ite_true]
      rw [zloc_mul_add_left, zloc_mul_add_left]
      rw [zloc_add_assoc, ← zloc_add_assoc (zlocMul p (intToZLoc p lamF) (G idxA)),
        zloc_add_comm (zlocMul p (intToZLoc p lamF) (G idxA)),
        zloc_add_assoc, ← zloc_add_assoc]
    else
      simp only [h, ite_false]
      exact zloc_mul_add_left lamG (F idx) (G idx)
  · intro c F
    funext idx
    unfold ceOp smulSeries
    if h : idx = idxA then
      simp only [h, ite_true]
      rw [zloc_mul_add_left, zloc_smul_mul, zloc_smul_mul, zloc_smul_mul, zloc_smul_mul,
        Int.mul_comm lamF c, Int.mul_comm ((lamF - lamG) / (p : Int)) c]
    else
      simp only [h, ite_false]
      rw [zloc_smul_mul, zloc_smul_mul, Int.mul_comm lamG c]
  · intro F hF idx
    unfold ceOp
    if h : idx = idxA then
      simp only [h, ite_true]
      exact hasPOrderGe_zero_add
        (hasPOrderGe_zero_smul lamF (hF idxA))
        (hasPOrderGe_zero_smul ((lamF - lamG) / (p : Int)) (hF idxB))
    else
      simp only [h, ite_false]
      exact hasPOrderGe_zero_smul lamG (hF idx)

private theorem ceOp_comm {p : Nat} (hp : IsPrimeInt p)
    {lF1 lG1 lF2 lG2 : Int}
    (h1 : (p : Int) ∣ (lF1 - lG1)) (h2 : (p : Int) ∣ (lF2 - lG2))
    (H : SiegelIdx → ZLocP p) :
    ceOp p lF1 lG1 (ceOp p lF2 lG2 H) = ceOp p lF2 lG2 (ceOp p lF1 lG1 H) := by
  funext idx
  unfold ceOp
  if h : idx = idxA then
    simp only [h, ite_true, idxA_ne_idxB.symm, ite_false]
    rw [zloc_mul_add_left, zloc_mul_add_left,
      zloc_smul_mul, zloc_smul_mul, zloc_smul_mul,
      zloc_smul_mul, zloc_smul_mul, zloc_smul_mul,
      zloc_add_assoc, zloc_add_assoc]
    have hcoeff :
        lF1 * ((lF2 - lG2) / (p : Int)) + ((lF1 - lG1) / (p : Int)) * lG2 =
        lF2 * ((lF1 - lG1) / (p : Int)) + ((lF2 - lG2) / (p : Int)) * lG1 := by
      apply mul_right_cancel_pos (show (p : Int) ≠ 0 by have := p_pos hp; omega)
      rw [Int.add_mul, Int.add_mul,
        Int.mul_assoc lF1, div_mul_of_dvd hp h2,
        Int.mul_right_comm ((lF1 - lG1) / (p : Int)) lG2 (p : Int), div_mul_of_dvd hp h1,
        Int.mul_assoc lF2, div_mul_of_dvd hp h1,
        Int.mul_right_comm ((lF2 - lG2) / (p : Int)) lG1 (p : Int), div_mul_of_dvd hp h2]
      rw [Int.mul_sub, Int.sub_mul, Int.mul_sub, Int.sub_mul,
        Int.mul_comm lF1 lF2, Int.mul_comm lG1 lG2, Int.mul_comm lF1 lG2, Int.mul_comm lF2 lG1]
      omega
    have hcombine : ∀ a b : Int, ∀ x : ZLocP p,
        zlocAdd p (zlocMul p (intToZLoc p a) x) (zlocMul p (intToZLoc p b) x) =
          zlocMul p (intToZLoc p (a + b)) x := by
      intro a b x
      induction x using Quot.ind with
      | _ x =>
        apply Quot.sound
        change (a * x.1 * (p : Int) ^ (0 + x.2) + b * x.1 * (p : Int) ^ (0 + x.2)) *
            (p : Int) ^ (0 + x.2) =
          (a + b) * x.1 * (p : Int) ^ (0 + x.2 + (0 + x.2))
        have h0x : 0 + x.2 = x.2 := Nat.zero_add x.2
        rw [h0x, Int.pow_add, ← Int.add_mul, ← Int.add_mul, Int.mul_assoc ((a + b) * x.1)]
    rw [Int.mul_comm lF1 lF2, hcombine, hcombine, hcoeff]
  else
    simp only [h, ite_false]
    rw [zloc_smul_mul, zloc_smul_mul, Int.mul_comm lG1 lG2]

private theorem ceOp_eigen_F {p : Nat} (lamF lamG : Int) :
    ceOp p lamF lamG (ceF p) = smulSeries p lamF (ceF p) := by
  funext idx
  unfold ceOp ceF smulSeries
  if h : idx = idxA then
    simp only [h, ite_true, idxA_ne_idxB.symm, ite_false]
    rw [zloc_smul_zero, zloc_add_zero]
  else
    simp only [h, ite_false]
    rw [zloc_smul_zero, zloc_smul_zero]

private theorem ceOp_eigen_G {p : Nat} (hp : IsPrimeInt p) {lamF lamG : Int}
    (hd : (p : Int) ∣ (lamF - lamG)) :
    ceOp p lamF lamG (ceG p) = smulSeries p lamG (ceG p) := by
  funext idx
  unfold ceOp ceG smulSeries
  if hA : idx = idxA then
    simp only [hA, ite_true, idxA_ne_idxB.symm, ite_false]
    apply Quot.sound
    change ((lamF * -1) * (p : Int) ^ (0 + 0) + ((lamF - lamG) / (p : Int) * 1) * (p : Int) ^ (0 + 1)) *
        (p : Int) ^ (0 + 1) =
      (lamG * -1) * (p : Int) ^ (0 + 1 + (0 + 0))
    simp only [Nat.zero_add, Int.pow_zero, Int.pow_one, Int.mul_one]
    rw [div_mul_of_dvd hp hd]
    rw [Int.mul_neg, Int.mul_one, Int.mul_neg, Int.mul_one]
    have heq : -lamF + (lamF - lamG) = -lamG := by omega
    rw [heq, Nat.add_zero, Int.pow_one]
  else if hB : idx = idxB then
    simp only [hA, ite_false]
  else
    simp only [hA, ite_false]

private theorem ceXi_pIntegral (p : Nat) :
    SeriesPOrderGe p 0 (addSeries p (ceF p) (ceG p)) := by
  intro idx
  unfold addSeries ceF ceG
  apply (hasPOrderGe_zero_iff _).mpr
  if hA : idx = idxA then
    simp only [hA, ite_true]
    refine ⟨0, ?_⟩
    apply Quot.sound
    change (1 * (p : Int) ^ 1 + -1 * (p : Int) ^ 1) * (p : Int) ^ 0 = 0 * (p : Int) ^ (1 + 1)
    rw [Int.one_mul, Int.neg_mul, Int.one_mul, Int.zero_mul]
    omega
  else if hB : idx = idxB then
    simp only [hB, idxA_ne_idxB.symm, ite_false, ite_true]
    refine ⟨1, ?_⟩
    exact zloc_zero_add (intToZLoc p 1)
  else
    simp only [hA, hB, ite_false]
    refine ⟨0, ?_⟩
    exact zloc_zero_add (intToZLoc p 0)

private theorem ceF_exact_neg_one {p : Nat} (hp : IsPrimeInt p) :
    SeriesPOrderEq p (-1) (ceF p) := by
  constructor
  · intro idx
    unfold ceF
    if hA : idx = idxA then
      simp only [hA, ite_true]
      exact ⟨1, rfl⟩
    else
      simp only [hA, ite_false]
      refine ⟨0, ?_⟩
      apply Quot.sound
      change 0 * (p : Int) ^ 1 = 0 * (p : Int) ^ 0
      simp
  · intro h0
    obtain ⟨a, ha⟩ := (hasPOrderGe_zero_iff _).mp (h0 idxA)
    unfold ceF at ha
    simp only [ite_true] at ha
    have heq := (mkZLoc_eq_iff hp).mp ha
    change 1 * (p : Int) ^ 0 = a * (p : Int) ^ 1 at heq
    rw [Int.pow_zero, Int.pow_one, Int.mul_one] at heq
    have h2 := hp.1
    have h1 : (p : Int) ∣ 1 := ⟨a, by rw [Int.mul_comm, ← heq]⟩
    have hle : (p : Int) ≤ 1 := Int.le_of_dvd (by decide) h1
    omega

private theorem ceDelta_exact_zero {p : Nat} (hp : IsPrimeInt p) {lamF lamG : Int}
    (hd : (p : Int) ∣ (lamF - lamG)) (hnd2 : ¬ ((p : Int) ^ 2 ∣ (lamF - lamG))) :
    SeriesPOrderEq p 0 (deltaOp p (ceOp p lamF lamG) lamG (addSeries p (ceF p) (ceG p))) := by
  have hdel := deltaOp_eigen (ceOp_isPIntegral lamF lamG)
    (ceOp_eigen_F lamF lamG) (ceOp_eigen_G hp hd)
  constructor
  · intro idx
    unfold deltaOp subSeries smulSeries
    exact hasPOrderGe_zero_sub
      ((ceOp_isPIntegral lamF lamG).2.2 _ (ceXi_pIntegral p) idx)
      (hasPOrderGe_zero_smul lamG (ceXi_pIntegral p idx))
  · intro h1
    have h1A := h1 idxA
    rw [hdel] at h1A
    unfold smulSeries ceF at h1A
    simp only [ite_true] at h1A
    obtain ⟨b, hb⟩ := h1A
    have heq := (mkZLoc_eq_iff hp).mp hb
    change (lamF - lamG) * 1 * (p : Int) ^ 0 = b * (p : Int) ^ 1 * (p : Int) ^ (0 + 1) at heq
    simp only [Nat.zero_add, Int.pow_zero, Int.pow_one, Int.mul_one] at heq
    apply hnd2
    refine ⟨b, ?_⟩
    rw [heq, Int.pow_succ, Int.pow_one, Int.mul_assoc, Int.mul_comm b ((p : Int) * (p : Int))]

private theorem part3_counterexample {p : Nat} (hp : IsPrimeInt p)
    (OpIdx : Type) (lamF lamG : OpIdx → Int)
    (hcong : ∀ i : OpIdx, (p : Int) ∣ (lamF i - lamG i))
    (_hneq2 : ∃ q : OpIdx, ¬ ((p : Int) ^ 2 ∣ (lamF q - lamG q))) :
    ∃ (T : OpIdx → (SiegelIdx → ZLocP p) → (SiegelIdx → ZLocP p))
      (F G : SiegelIdx → ZLocP p),
      (∀ i : OpIdx, IsPIntegralOp p (T i)) ∧
      (∀ i j : OpIdx, ∀ H : SiegelIdx → ZLocP p, T i (T j H) = T j (T i H)) ∧
      (∀ i : OpIdx, T i F = smulSeries p (lamF i) F ∧ T i G = smulSeries p (lamG i) G) ∧
      SeriesPOrderGe p 0 (addSeries p F G) ∧
      SeriesPOrderEq p (-1) F ∧
      (∀ i : OpIdx, ¬ ((p : Int) ^ 2 ∣ (lamF i - lamG i)) →
        SeriesPOrderEq p 0 (deltaOp p (T i) (lamG i) (addSeries p F G))) := by
  refine ⟨fun i => ceOp p (lamF i) (lamG i), ceF p, ceG p, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact ceOp_isPIntegral (lamF i) (lamG i)
  · intro i j H
    exact ceOp_comm hp (hcong i) (hcong j) H
  · intro i
    exact ⟨ceOp_eigen_F (lamF i) (lamG i), ceOp_eigen_G hp (hcong i)⟩
  · exact ceXi_pIntegral p
  · exact ceF_exact_neg_one hp
  · intro i hnd2
    exact ceDelta_exact_zero hp (hcong i) hnd2

/-! ### Section 5: Part (4) — Concrete Non-Vacuous Witness (`p = 3`) -/

private theorem isPrimeInt_three : IsPrimeInt 3 := by
  refine ⟨by decide, ?_⟩
  intro a b h
  obtain ⟨k, hk⟩ := h
  have hmod : (a * b) % 3 = 0 := by omega
  rw [Int.mul_emod] at hmod
  have ha_cases : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hb_cases : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  cases ha_cases with
  | inl ha0 =>
    left
    exact ⟨a / 3, by omega⟩
  | inr ha12 =>
    cases hb_cases with
    | inl hb0 =>
      right
      exact ⟨b / 3, by omega⟩
    | inr hb12 =>
      exfalso
      cases ha12 with
      | inl ha1 =>
        cases hb12 with
        | inl hb1 => rw [ha1, hb1] at hmod; omega
        | inr hb2 => rw [ha1, hb2] at hmod; omega
      | inr ha2 =>
        cases hb12 with
        | inl hb1 => rw [ha2, hb1] at hmod; omega
        | inr hb2 => rw [ha2, hb2] at hmod; omega

private theorem part4_witness :
    IsPrimeInt 3 ∧
    ∃ (OpIdx : Type) (lamF lamG : OpIdx → Int),
      (∀ i : OpIdx, (3 : Int) ∣ (lamF i - lamG i)) ∧
      (∃ q : OpIdx, ¬ ((3 : Int) ^ 2 ∣ (lamF q - lamG q))) := by
  refine ⟨isPrimeInt_three, Unit, fun _ => 4, fun _ => 1, ?_, ?_⟩
  · intro _
    exact ⟨1, rfl⟩
  · refine ⟨(), ?_⟩
    intro ⟨k, hk⟩
    change (4 : Int) - 1 = 9 * k at hk
    omega

end OMA.P_mo_282862

theorem OMA.solution : type_of% @OMA.S_mo_282862.main := by
  refine ⟨?_, OMA.P_mo_282862.part4_witness⟩
  intro p hp
  exact ⟨OMA.P_mo_282862.part1_soundness hp,
         OMA.P_mo_282862.part2_higher_congruence hp,
         OMA.P_mo_282862.part3_counterexample hp⟩
