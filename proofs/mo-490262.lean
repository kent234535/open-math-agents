import OMAStatements.S_mo_490262

/-!
# Proof of MO-490262: Quasi-coherent sheaves on the derived zero locus of an LG model

Purely algebraic, constructive proof (zero Classical.choice, zero extra Mathlib
imports, zero sorry).
-/

open OMA.S_mo_490262

private lemma eq_neg_of_add_eq_zero_right_g {A : Type} [AddCommGroup A] {x y : A}
    (h : x + y = 0) : y = -x := by
  have h1 : -x + (x + y) = -x + 0 := congrArg (-x + ·) h
  rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h1
  exact h1

private lemma neg_zero_g {A : Type} [AddCommGroup A] : -(0 : A) = 0 :=
  (eq_neg_of_add_eq_zero_right_g (add_zero (0 : A))).symm

private lemma mul_zero_r {R : Type} [CommRing R] (a : R) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 := by rw [← mul_add, add_zero]
  have h1 : -(a * 0) + (a * 0 + a * 0) = -(a * 0) + a * 0 := congrArg (-(a * 0) + ·) h
  rw [← add_assoc, neg_add_cancel, zero_add] at h1
  exact h1

private lemma zero_mul_r {R : Type} [CommRing R] (a : R) : 0 * a = 0 := by
  rw [mul_comm, mul_zero_r]

private lemma neg_mul_r {R : Type} [CommRing R] (a b : R) : (-a) * b = -(a * b) := by
  apply eq_neg_of_add_eq_zero_right_g
  rw [← add_mul, add_neg_cancel, zero_mul_r]

private lemma mul_neg_r {R : Type} [CommRing R] (a b : R) : a * (-b) = -(a * b) := by
  rw [mul_comm, neg_mul_r, mul_comm]

private lemma part1 (B : Type) [CommRing B] (f : B) (x y z : KoszulElem B) :
    koszulDiff f (koszulDiff f x) = ⟨0, 0⟩ ∧
    koszulDiff f (koszulMul x y) =
      koszulAdd (koszulMul (koszulDiff f x) y) (koszulMul (koszulSign x) (koszulDiff f y)) ∧
    koszulMul x y = koszulMul y x ∧
    koszulMul (koszulMul x y) z = koszulMul x (koszulMul y z) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [koszulDiff, mul_zero_r]
  · simp only [koszulDiff, koszulMul, koszulAdd, koszulSign]
    congr 1
    · rw [mul_add, ← mul_assoc, mul_comm f x.deg0, mul_assoc x.deg0 f y.degNeg1,
          add_comm (x.deg0 * (f * y.degNeg1)), mul_assoc f x.degNeg1 y.deg0]
    · rw [zero_mul_r, add_zero, mul_zero_r, zero_add, neg_mul_r,
          mul_comm f x.degNeg1, mul_assoc x.degNeg1 f y.degNeg1, add_neg_cancel]
  · simp only [koszulMul]
    congr 1
    · exact mul_comm x.deg0 y.deg0
    · rw [mul_comm x.deg0 y.degNeg1, mul_comm x.degNeg1 y.deg0, add_comm]
  · simp only [koszulMul]
    congr 1
    · exact mul_assoc x.deg0 y.deg0 z.deg0
    · rw [add_mul, mul_add, mul_assoc, mul_assoc, mul_assoc, add_assoc]

private lemma part2 (A : Type) [CommRing A] :
    (∀ p : Poly A, (∀ n, (mulT p).coeff n = 0) → ∀ n, p.coeff n = 0) ∧
    (∀ a : A, ∃ p : Poly A, ev0 p = a) ∧
    (∀ p : Poly A, ev0 p = 0 ↔ ∃ q : Poly A, ∀ n, (mulT q).coeff n = p.coeff n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p h n
    exact h (n + 1)
  · intro a
    refine ⟨⟨fun n => match n with | 0 => a | _ + 1 => 0, ⟨1, fun n hn => by
      cases n with
      | zero => exact False.elim (Nat.not_succ_le_zero 0 hn)
      | succ _ => rfl⟩⟩, rfl⟩
  · intro p
    constructor
    · intro hp
      refine ⟨⟨fun n => p.coeff (n + 1), match p.bound with
        | ⟨N, hN⟩ => ⟨N, fun n hn => hN (n + 1) (Nat.le_succ_of_le hn)⟩⟩, ?_⟩
      intro n
      cases n with
      | zero => exact hp.symm
      | succ k => rfl
    · intro ⟨q, hq⟩
      exact (hq 0).symm

private def pairToMor {B : Type} [CommRing B] {f : B} {D : TargetCDGA}
    (P : PushoutPair B f D) : KoszulCDGAMor B f D := by
  let _ := D.inst
  have hsign_add : ∀ u v : D.carrier, D.sign (u + v) = D.sign u + D.sign v := D.sign_add
  have hsign_mul : ∀ u v : D.carrier, D.sign (u * v) = D.sign u * D.sign v := D.sign_mul
  have hdiff_add : ∀ u v : D.carrier, D.diff (u + v) = D.diff u + D.diff v := D.diff_add
  have hleibniz : ∀ u v : D.carrier, D.diff (u * v) = D.diff u * v + D.sign u * D.diff v := D.leibniz
  have heps_odd : D.sign P.eps = -P.eps := P.eps_odd
  have heps_sq : P.eps * P.eps = 0 := P.eps_sq
  have hphi_closed : ∀ b : B, D.diff (P.phi b) = 0 := P.phi_closed
  refine
    { toFun := fun x => P.phi x.deg0 + P.phi x.degNeg1 * P.eps
      map_one := ?_
      map_add := ?_
      map_mul := ?_
      map_sign := ?_
      map_diff := ?_ }
  · change P.phi 1 + P.phi 0 * P.eps = 1
    rw [P.phi.map_one, P.phi.map_zero, zero_mul_r, add_zero]
  · intro x y
    change P.phi (x.deg0 + y.deg0) + P.phi (x.degNeg1 + y.degNeg1) * P.eps =
      (P.phi x.deg0 + P.phi x.degNeg1 * P.eps) + (P.phi y.deg0 + P.phi y.degNeg1 * P.eps)
    rw [P.phi.map_add, P.phi.map_add, add_mul]
    rw [add_assoc (P.phi x.deg0), add_assoc (P.phi x.deg0)]
    congr 1
    rw [← add_assoc (P.phi y.deg0), add_comm (P.phi y.deg0) (P.phi x.degNeg1 * P.eps), add_assoc]
  · intro x y
    change P.phi (x.deg0 * y.deg0) + P.phi (x.deg0 * y.degNeg1 + x.degNeg1 * y.deg0) * P.eps =
      (P.phi x.deg0 + P.phi x.degNeg1 * P.eps) * (P.phi y.deg0 + P.phi y.degNeg1 * P.eps)
    rw [P.phi.map_mul, P.phi.map_add, P.phi.map_mul, P.phi.map_mul, add_mul]
    rw [add_mul, mul_add, mul_add]
    have hsq : P.phi x.degNeg1 * P.eps * (P.phi y.degNeg1 * P.eps) = 0 := by
      have h1 : P.phi x.degNeg1 * P.eps * (P.phi y.degNeg1 * P.eps) =
          P.phi x.degNeg1 * P.phi y.degNeg1 * (P.eps * P.eps) := by
        rw [mul_assoc, ← mul_assoc P.eps (P.phi y.degNeg1) P.eps,
            mul_comm P.eps (P.phi y.degNeg1), mul_assoc (P.phi y.degNeg1) P.eps P.eps,
            ← mul_assoc (P.phi x.degNeg1)]
      rw [h1, heps_sq, mul_zero_r]
    rw [hsq, add_zero, add_assoc]
    congr 1
    rw [mul_assoc (P.phi x.deg0) (P.phi y.degNeg1) P.eps]
    congr 1
    rw [mul_assoc (P.phi x.degNeg1) P.eps (P.phi y.deg0), mul_comm P.eps (P.phi y.deg0),
        ← mul_assoc (P.phi x.degNeg1) (P.phi y.deg0) P.eps]
  · intro x
    change P.phi x.deg0 + P.phi (-x.degNeg1) * P.eps =
      D.sign (P.phi x.deg0 + P.phi x.degNeg1 * P.eps)
    rw [hsign_add, hsign_mul, P.phi_even, P.phi_even, heps_odd, mul_neg_r]
    have hneg : P.phi (-x.degNeg1) = -(P.phi x.degNeg1) := by
      apply eq_neg_of_add_eq_zero_right_g
      rw [← P.phi.map_add, add_neg_cancel, P.phi.map_zero]
    rw [hneg, neg_mul_r]
  · intro x
    change P.phi (f * x.degNeg1) + P.phi 0 * P.eps =
      D.diff (P.phi x.deg0 + P.phi x.degNeg1 * P.eps)
    rw [P.phi.map_mul, P.phi.map_zero, zero_mul_r, add_zero]
    rw [hdiff_add, hphi_closed, zero_add, hleibniz, hphi_closed, zero_mul_r, zero_add,
        P.phi_even, P.eps_diff, mul_comm]

private lemma mor_map_zero {B : Type} [CommRing B] {f : B} {D : TargetCDGA}
    (Φ : KoszulCDGAMor B f D) : Φ.toFun ⟨0, 0⟩ = D.inst.zero := by
  let _ := D.inst
  have hadd : ∀ x y, Φ.toFun (koszulAdd x y) = Φ.toFun x + Φ.toFun y := Φ.map_add
  have h : Φ.toFun ⟨0, 0⟩ + Φ.toFun ⟨0, 0⟩ = Φ.toFun ⟨0, 0⟩ := by
    rw [← hadd]
    have hz : koszulAdd (⟨0, 0⟩ : KoszulElem B) ⟨0, 0⟩ = ⟨0, 0⟩ := by
      simp only [koszulAdd, add_zero]
    rw [hz]
  have h1 : -(Φ.toFun ⟨0, 0⟩) + (Φ.toFun ⟨0, 0⟩ + Φ.toFun ⟨0, 0⟩) =
      -(Φ.toFun ⟨0, 0⟩) + Φ.toFun ⟨0, 0⟩ := congrArg (-(Φ.toFun ⟨0, 0⟩) + ·) h
  rw [← add_assoc, neg_add_cancel, zero_add] at h1
  exact h1

private def morToPair {B : Type} [CommRing B] {f : B} {D : TargetCDGA}
    (Φ : KoszulCDGAMor B f D) : PushoutPair B f D := by
  let _ := D.inst
  have hadd : ∀ x y, Φ.toFun (koszulAdd x y) = Φ.toFun x + Φ.toFun y := Φ.map_add
  have hmul : ∀ x y, Φ.toFun (koszulMul x y) = Φ.toFun x * Φ.toFun y := Φ.map_mul
  refine
    { phi :=
        { toFun := fun b => Φ.toFun ⟨b, 0⟩
          map_one' := Φ.map_one
          map_mul' := fun x y => by
            have hm : koszulMul (⟨x, 0⟩ : KoszulElem B) ⟨y, 0⟩ = ⟨x * y, 0⟩ := by
              simp only [koszulMul, mul_zero_r, zero_mul_r, add_zero]
            rw [← hm, hmul]
          map_zero' := mor_map_zero Φ
          map_add' := fun x y => by
            have ha : koszulAdd (⟨x, 0⟩ : KoszulElem B) ⟨y, 0⟩ = ⟨x + y, 0⟩ := by
              simp only [koszulAdd, add_zero]
            rw [← ha, hadd] }
      phi_even := fun b => by
        change D.sign (Φ.toFun ⟨b, 0⟩) = Φ.toFun ⟨b, 0⟩
        rw [← Φ.map_sign]
        simp only [koszulSign, neg_zero_g]
      phi_closed := fun b => by
        change D.diff (Φ.toFun ⟨b, 0⟩) = 0
        rw [← Φ.map_diff]
        simp only [koszulDiff, mul_zero_r]
        exact mor_map_zero Φ
      eps := Φ.toFun ⟨0, 1⟩
      eps_odd := by
        change D.sign (Φ.toFun ⟨0, 1⟩) = -(Φ.toFun ⟨0, 1⟩)
        rw [← Φ.map_sign]
        apply eq_neg_of_add_eq_zero_right_g
        rw [← hadd]
        have ha : koszulAdd (⟨0, 1⟩ : KoszulElem B) (koszulSign ⟨0, 1⟩) = ⟨0, 0⟩ := by
          simp only [koszulAdd, koszulSign, add_zero, add_neg_cancel]
        rw [ha]
        exact mor_map_zero Φ
      eps_sq := by
        change Φ.toFun ⟨0, 1⟩ * Φ.toFun ⟨0, 1⟩ = 0
        rw [← hmul]
        have hm : koszulMul (⟨0, 1⟩ : KoszulElem B) ⟨0, 1⟩ = ⟨0, 0⟩ := by
          simp only [koszulMul, mul_zero_r, zero_mul_r, add_zero]
        rw [hm]
        exact mor_map_zero Φ
      eps_diff := by
        change D.diff (Φ.toFun ⟨0, 1⟩) = Φ.toFun ⟨f, 0⟩
        rw [← Φ.map_diff]
        simp only [koszulDiff, mul_one] }

private lemma part3 (B : Type) [CommRing B] (f : B) (D : TargetCDGA) :
    ∃ (toMor : PushoutPair B f D → KoszulCDGAMor B f D)
      (toPair : KoszulCDGAMor B f D → PushoutPair B f D),
      (∀ P x, (toMor P).toFun x =
        D.inst.add (P.phi x.deg0) (D.inst.mul (P.phi x.degNeg1) P.eps)) ∧
      (∀ Φ x, (toMor (toPair Φ)).toFun x = Φ.toFun x) ∧
      (∀ P, (∀ b, (toPair (toMor P)).phi b = P.phi b) ∧
            (toPair (toMor P)).eps = P.eps) := by
  let _ := D.inst
  refine ⟨pairToMor, morToPair, fun _ _ => rfl, ?_, ?_⟩
  · intro Φ x
    have hadd : ∀ u v, Φ.toFun (koszulAdd u v) = Φ.toFun u + Φ.toFun v := Φ.map_add
    have hmul : ∀ u v, Φ.toFun (koszulMul u v) = Φ.toFun u * Φ.toFun v := Φ.map_mul
    change Φ.toFun ⟨x.deg0, 0⟩ + Φ.toFun ⟨x.degNeg1, 0⟩ * Φ.toFun ⟨0, 1⟩ = Φ.toFun x
    rw [← hmul, ← hadd]
    congr 1
    cases x with
    | mk x0 x1 =>
      simp only [koszulMul, koszulAdd, mul_zero_r, mul_one, add_zero, zero_add]
  · intro P
    refine ⟨fun b => ?_, ?_⟩
    · change P.phi b + P.phi 0 * P.eps = P.phi b
      rw [P.phi.map_zero, zero_mul_r, add_zero]
    · change P.phi 0 + P.phi 1 * P.eps = P.eps
      rw [P.phi.map_zero, P.phi.map_one, zero_add, one_mul]

private lemma cast_smul {B : Type} [CommRing B] (M : BDGMod B) {m k : Int}
    (h : m = k) (b : B) (x : M.obj m) :
    cast (congrArg M.obj h) (M.smul m b x) = M.smul k b (cast (congrArg M.obj h) x) := by
  cases h
  rfl

private def homToAct {B : Type} [CommRing B] {f : B} (M : BDGMod B)
    (H : NullHomotopy B f M) : KoszulDGAction B f M :=
  { act0 := M.smul
    act1 := fun n b x => M.smul (n - 1) b (H.h n x)
    act0_eq := fun _ _ _ => rfl
    act1_add := fun n b x y => by rw [H.h_add, M.smul_add]
    act1_smul := fun n b₁ b₂ x => by rw [M.mul_smul]
    act1_comm := fun n b₁ b₂ x => by
      rw [H.h_smul, ← M.mul_smul, mul_comm b₁ b₂, M.mul_smul]
    act1_sq := fun n b₁ b₂ x => by
      rw [H.h_smul, H.h_sq, M.smul_zero, M.smul_zero]
    leibniz := fun n b x => by
      let _ := M.inst (n - 1 + 1)
      have h0 := congrArg (M.smul (n - 1 + 1) b) (H.homotopy n x)
      rw [M.smul_add] at h0
      rw [← M.d_smul (n - 1) b (H.h n x)] at h0
      rw [← cast_smul M (by omega : n + 1 - 1 = n - 1 + 1) b (H.h (n + 1) (M.d n x))] at h0
      rw [← cast_smul M (Int.sub_add_cancel n 1).symm b (M.smul n f x)] at h0
      rw [← M.mul_smul n b f x, mul_comm b f] at h0
      change M.d (n - 1) (M.smul (n - 1) b (H.h n x)) +
        cast (congrArg M.obj (by omega : n + 1 - 1 = n - 1 + 1))
          (M.smul (n + 1 - 1) b (H.h (n + 1) (M.d n x))) =
        cast (congrArg M.obj (Int.sub_add_cancel n 1).symm) (M.smul n (f * b) x) at h0
      have h1 := congrArg (· + -(cast (congrArg M.obj (by omega : n + 1 - 1 = n - 1 + 1))
          (M.smul (n + 1 - 1) b (H.h (n + 1) (M.d n x))))) h0
      rw [add_assoc, add_neg_cancel, add_zero] at h1
      exact h1 }

private def actToHom {B : Type} [CommRing B] {f : B} (M : BDGMod B)
    (K : KoszulDGAction B f M) : NullHomotopy B f M :=
  { h := fun n x => K.act1 n 1 x
    h_add := fun n x y => K.act1_add n 1 x y
    h_smul := fun n b x => K.act1_comm n 1 b x
    h_sq := fun n x => K.act1_sq n 1 1 x
    homotopy := fun n x => by
      let _ := M.inst (n - 1 + 1)
      have h0 := K.leibniz n 1 x
      rw [mul_one] at h0
      change M.d (n - 1) (K.act1 n 1 x) =
        cast (congrArg M.obj (Int.sub_add_cancel n 1).symm) (M.smul n f x) +
        -(cast (congrArg M.obj (by omega : n + 1 - 1 = n - 1 + 1))
          (K.act1 (n + 1) 1 (M.d n x))) at h0
      have h1 := congrArg (· + cast (congrArg M.obj (by omega : n + 1 - 1 = n - 1 + 1))
          (K.act1 (n + 1) 1 (M.d n x))) h0
      rw [add_assoc, neg_add_cancel, add_zero] at h1
      exact h1 }

private lemma part4 (B : Type) [CommRing B] (f : B) :
    ∃ (toAct : ∀ M : BDGMod B, NullHomotopy B f M → KoszulDGAction B f M)
      (toHom : ∀ M : BDGMod B, KoszulDGAction B f M → NullHomotopy B f M),
      (∀ M H n b x, (toAct M H).act1 n b x = M.smul (n - 1) b (H.h n x)) ∧
      (∀ M H n x, (toHom M (toAct M H)).h n x = H.h n x) ∧
      (∀ M K n b x, (toAct M (toHom M K)).act1 n b x = K.act1 n b x) ∧
      (∀ (M N : BDGMod B) (H₁ : NullHomotopy B f M) (H₂ : NullHomotopy B f N)
         (φ : ∀ n, M.obj n → N.obj n),
        (∀ n b x, φ n (M.smul n b x) = N.smul n b (φ n x)) →
        ((∀ n b x, φ (n - 1) ((toAct M H₁).act1 n b x) = (toAct N H₂).act1 n b (φ n x)) ↔
         (∀ n x, φ (n - 1) (H₁.h n x) = H₂.h n (φ n x)))) := by
  refine ⟨homToAct, actToHom, fun _ _ _ _ _ => rfl, ?_, ?_, ?_⟩
  · intro M H n x
    exact M.one_smul (n - 1) (H.h n x)
  · intro M K n b x
    change M.smul (n - 1) b (K.act1 n 1 x) = K.act1 n b x
    rw [← K.act1_smul n b 1 x, mul_one]
  · intro M N H₁ H₂ φ hφ
    constructor
    · intro h n x
      have h1 := h n 1 x
      change φ (n - 1) (M.smul (n - 1) 1 (H₁.h n x)) = N.smul (n - 1) 1 (H₂.h n (φ n x)) at h1
      rw [M.one_smul, N.one_smul] at h1
      exact h1
    · intro h n b x
      change φ (n - 1) (M.smul (n - 1) b (H₁.h n x)) = N.smul (n - 1) b (H₂.h n (φ n x))
      rw [hφ, h]

theorem OMA.solution : type_of% @OMA.S_mo_490262.main :=
  ⟨part1, part2, part3, part4⟩
