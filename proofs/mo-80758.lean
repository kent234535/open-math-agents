import OMAStatements.S_mo_80758
import Mathlib.Init

/-!
# Proof of MathOverflow 80758: Embeddings Without Nonvanishing Normal Vector Fields

All helper definitions and lemmas are `private` and 100% reachable from `OMA.solution`.
Constructive proof with zero `Classical.choice`.
-/

namespace OMA.S_mo_80758_Proof

open OMA.S_mo_80758

/-! ### Part 1: Constructive Whitney Duality in `ℤ[x]/(x^{d+1})` and `ℤ/2[x]/(x^{d+1})` -/

private theorem sumInt_congr {n : Nat} {f g : Fin n → Int}
    (h : ∀ i, f i = g i) : sumInt n f = sumInt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [sumInt]
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨n, Nat.lt_succ_self n⟩]

private theorem sumInt_succ_front : ∀ (n : Nat) (f : Fin (n + 1) → Int),
    sumInt (n + 1) f =
      f ⟨0, Nat.zero_lt_succ n⟩ + sumInt n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
  | 0, f => by
    dsimp only [sumInt]
    rw [Int.zero_add, Int.add_zero]
  | n + 1, f => by
    change sumInt (n + 1) (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
        f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ =
      f ⟨0, Nat.zero_lt_succ (n + 1)⟩ +
        (sumInt n (fun i => f ⟨i.val + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ i.isLt)⟩) +
          f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩)
    rw [sumInt_succ_front n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), Int.add_assoc]

private def invIntAux (d : Nat) (p : TruncPolyInt d) (k : Nat) (hk : k < d + 1) : Int :=
  match k with
  | 0 => 1
  | k' + 1 =>
    -(sumInt (k' + 1) (fun i =>
      p ⟨i.val + 1, by omega⟩ * invIntAux d p (k' - i.val) (by omega)))
termination_by k

private def invInt (d : Nat) (p : TruncPolyInt d) : TruncPolyInt d :=
  fun k => invIntAux d p k.val k.isLt

private theorem invIntAux_zero (d : Nat) (p : TruncPolyInt d) (h : 0 < d + 1) :
    invIntAux d p 0 h = 1 := by
  rw [invIntAux]

private theorem invIntAux_succ (d : Nat) (p : TruncPolyInt d) (k : Nat) (h : k + 1 < d + 1) :
    invIntAux d p (k + 1) h =
      -(sumInt (k + 1) (fun i =>
        p ⟨i.val + 1, by omega⟩ * invIntAux d p (k - i.val) (by omega))) := by
  rw [invIntAux]

private theorem truncPolyIntMul_invInt (d : Nat) (p : TruncPolyInt d)
    (hp0 : p ⟨0, Nat.zero_lt_succ d⟩ = 1) :
    truncPolyIntMul p (invInt d p) = truncPolyIntOne d := by
  funext ⟨k, hk⟩
  cases k with
  | zero =>
    dsimp only [truncPolyIntMul, truncPolyIntOne, sumInt, invInt]
    rw [hp0, invIntAux_zero]
    rfl
  | succ k =>
    dsimp only [truncPolyIntMul, truncPolyIntOne]
    have hne : ¬ (k + 1 = 0) := Nat.succ_ne_zero k
    rw [if_neg hne, sumInt_succ_front (k + 1)]
    have hfront : p ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ (k + 1))
        (Nat.succ_le_succ (Nat.le_of_lt_succ hk))⟩ *
        invInt d p ⟨k + 1 - 0, by omega⟩ = invIntAux d p (k + 1) hk := by
      rw [hp0, Int.one_mul]
      rfl
    have htail :
        sumInt (k + 1) (fun i =>
          p ⟨i.val + 1, by omega⟩ * invInt d p ⟨k + 1 - (i.val + 1), by omega⟩) =
        sumInt (k + 1) (fun i =>
          p ⟨i.val + 1, by omega⟩ * invIntAux d p (k - i.val) (by omega)) := by
      apply sumInt_congr
      intro i
      dsimp only [invInt]
      have hsub : k + 1 - (i.val + 1) = k - i.val := by omega
      simp only [hsub]
    rw [hfront, htail, invIntAux_succ]
    exact Int.add_left_neg _

private theorem truncPolyIntMul_inv_unique_at (d : Nat) (p q q' : TruncPolyInt d)
    (hp0 : p ⟨0, Nat.zero_lt_succ d⟩ = 1)
    (hq : truncPolyIntMul p q = truncPolyIntOne d)
    (hq' : truncPolyIntMul p q' = truncPolyIntOne d)
    (k : Nat) (hk : k < d + 1) : q' ⟨k, hk⟩ = q ⟨k, hk⟩ := by
  match k with
  | 0 =>
    have h1 := congrFun hq ⟨0, hk⟩
    have h2 := congrFun hq' ⟨0, hk⟩
    dsimp only [truncPolyIntMul, truncPolyIntOne, sumInt] at h1 h2
    rw [hp0, Int.zero_add, Int.one_mul] at h1 h2
    rw [h2, h1]
  | k' + 1 =>
    have h1 := congrFun hq ⟨k' + 1, hk⟩
    have h2 := congrFun hq' ⟨k' + 1, hk⟩
    dsimp only [truncPolyIntMul, truncPolyIntOne] at h1 h2
    rw [sumInt_succ_front (k' + 1)] at h1 h2
    have htail :
        sumInt (k' + 1) (fun i =>
          p ⟨i.val + 1, by omega⟩ * q' ⟨k' + 1 - (i.val + 1), by omega⟩) =
        sumInt (k' + 1) (fun i =>
          p ⟨i.val + 1, by omega⟩ * q ⟨k' + 1 - (i.val + 1), by omega⟩) := by
      apply sumInt_congr
      intro i
      have ih := truncPolyIntMul_inv_unique_at d p q q' hp0 hq hq'
        (k' + 1 - (i.val + 1)) (by omega)
      rw [ih]
    rw [htail] at h2
    have hp0' : ∀ h : 0 < d + 1, p ⟨0, h⟩ = 1 := fun _ => hp0
    rw [hp0', Int.one_mul] at h1 h2
    have hsub : k' + 1 - 0 = k' + 1 := rfl
    simp only [hsub] at h1 h2
    omega
termination_by k

private theorem sumBool_congr {n : Nat} {f g : Fin n → Bool}
    (h : ∀ i, f i = g i) : sumBool n f = sumBool n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [sumBool]
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨n, Nat.lt_succ_self n⟩]

private theorem sumBool_succ_front : ∀ (n : Nat) (f : Fin (n + 1) → Bool),
    sumBool (n + 1) f =
      xor (f ⟨0, Nat.zero_lt_succ n⟩)
          (sumBool n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))
  | 0, f => by
    dsimp only [sumBool]
    cases f ⟨0, Nat.zero_lt_one⟩ <;> rfl
  | n + 1, f => by
    change xor (sumBool (n + 1) (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
        (f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩) =
      xor (f ⟨0, Nat.zero_lt_succ (n + 1)⟩)
        (xor (sumBool n (fun i => f ⟨i.val + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ i.isLt)⟩))
          (f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩))
    rw [sumBool_succ_front n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    cases f ⟨0, Nat.zero_lt_succ (n + 1)⟩ <;>
    cases sumBool n (fun i => f ⟨i.val + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ i.isLt)⟩) <;>
    cases f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ <;> rfl

private def invBoolAux (d : Nat) (p : TruncPolyZ2 d) (k : Nat) (hk : k < d + 1) : Bool :=
  match k with
  | 0 => true
  | k' + 1 =>
    sumBool (k' + 1) (fun i =>
      p ⟨i.val + 1, by omega⟩ && invBoolAux d p (k' - i.val) (by omega))
termination_by k

private def invBool (d : Nat) (p : TruncPolyZ2 d) : TruncPolyZ2 d :=
  fun k => invBoolAux d p k.val k.isLt

private theorem invBoolAux_zero (d : Nat) (p : TruncPolyZ2 d) (h : 0 < d + 1) :
    invBoolAux d p 0 h = true := by
  rw [invBoolAux]

private theorem invBoolAux_succ (d : Nat) (p : TruncPolyZ2 d) (k : Nat) (h : k + 1 < d + 1) :
    invBoolAux d p (k + 1) h =
      sumBool (k + 1) (fun i =>
        p ⟨i.val + 1, by omega⟩ && invBoolAux d p (k - i.val) (by omega)) := by
  rw [invBoolAux]

private theorem bool_xor_self (b : Bool) : xor b b = false := by
  cases b <;> rfl

private theorem bool_xor_cancel_right {a b s : Bool} (h : xor a s = xor b s) : a = b := by
  cases a <;> cases b <;> cases s <;> first | rfl | contradiction

private theorem truncPolyZ2Mul_invBool (d : Nat) (p : TruncPolyZ2 d)
    (hp0 : p ⟨0, Nat.zero_lt_succ d⟩ = true) :
    truncPolyZ2Mul p (invBool d p) = truncPolyZ2One d := by
  funext ⟨k, hk⟩
  cases k with
  | zero =>
    dsimp only [truncPolyZ2Mul, truncPolyZ2One, sumBool, invBool]
    rw [hp0, invBoolAux_zero]
    rfl
  | succ k =>
    dsimp only [truncPolyZ2Mul, truncPolyZ2One]
    have hdec : decide (k + 1 = 0) = false := rfl
    rw [hdec, sumBool_succ_front (k + 1)]
    have hfront : (p ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ (k + 1))
        (Nat.succ_le_succ (Nat.le_of_lt_succ hk))⟩ &&
        invBool d p ⟨k + 1 - 0, by omega⟩) = invBoolAux d p (k + 1) hk := by
      rw [hp0, Bool.true_and]
      rfl
    have htail :
        sumBool (k + 1) (fun i =>
          p ⟨i.val + 1, by omega⟩ && invBool d p ⟨k + 1 - (i.val + 1), by omega⟩) =
        sumBool (k + 1) (fun i =>
          p ⟨i.val + 1, by omega⟩ && invBoolAux d p (k - i.val) (by omega)) := by
      apply sumBool_congr
      intro i
      dsimp only [invBool]
      have hsub : k + 1 - (i.val + 1) = k - i.val := by omega
      simp only [hsub]
    rw [hfront, htail, invBoolAux_succ]
    exact bool_xor_self _

private theorem truncPolyZ2Mul_inv_unique_at (d : Nat) (p q q' : TruncPolyZ2 d)
    (hp0 : p ⟨0, Nat.zero_lt_succ d⟩ = true)
    (hq : truncPolyZ2Mul p q = truncPolyZ2One d)
    (hq' : truncPolyZ2Mul p q' = truncPolyZ2One d)
    (k : Nat) (hk : k < d + 1) : q' ⟨k, hk⟩ = q ⟨k, hk⟩ := by
  match k with
  | 0 =>
    have h1 := congrFun hq ⟨0, hk⟩
    have h2 := congrFun hq' ⟨0, hk⟩
    dsimp only [truncPolyZ2Mul, truncPolyZ2One, sumBool] at h1 h2
    rw [hp0, Bool.true_and, Bool.false_xor] at h1 h2
    rw [h2, h1]
  | k' + 1 =>
    have h1 := congrFun hq ⟨k' + 1, hk⟩
    have h2 := congrFun hq' ⟨k' + 1, hk⟩
    dsimp only [truncPolyZ2Mul, truncPolyZ2One] at h1 h2
    rw [sumBool_succ_front (k' + 1)] at h1 h2
    have htail :
        sumBool (k' + 1) (fun i =>
          p ⟨i.val + 1, by omega⟩ && q' ⟨k' + 1 - (i.val + 1), by omega⟩) =
        sumBool (k' + 1) (fun i =>
          p ⟨i.val + 1, by omega⟩ && q ⟨k' + 1 - (i.val + 1), by omega⟩) := by
      apply sumBool_congr
      intro i
      have ih := truncPolyZ2Mul_inv_unique_at d p q q' hp0 hq hq'
        (k' + 1 - (i.val + 1)) (by omega)
      rw [ih]
    rw [htail] at h2
    have hp0' : ∀ h : 0 < d + 1, p ⟨0, h⟩ = true := fun _ => hp0
    rw [hp0', Bool.true_and] at h1 h2
    have hsub : k' + 1 - 0 = k' + 1 := rfl
    simp only [hsub] at h1 h2
    exact bool_xor_cancel_right (h2.trans h1.symm)
termination_by k

private theorem part1_whitney_duality :
    (∀ (d : Nat) (p : TruncPolyInt d), p ⟨0, Nat.zero_lt_succ d⟩ = 1 →
        ∃ q : TruncPolyInt d,
          truncPolyIntMul p q = truncPolyIntOne d ∧
          ∀ q' : TruncPolyInt d, truncPolyIntMul p q' = truncPolyIntOne d → q' = q) ∧
    (∀ (d : Nat) (p : TruncPolyZ2 d), p ⟨0, Nat.zero_lt_succ d⟩ = true →
        ∃ q : TruncPolyZ2 d,
          truncPolyZ2Mul p q = truncPolyZ2One d ∧
          ∀ q' : TruncPolyZ2 d, truncPolyZ2Mul p q' = truncPolyZ2One d → q' = q) := by
  constructor
  · intro d p hp0
    refine ⟨invInt d p, truncPolyIntMul_invInt d p hp0, ?_⟩
    intro q' hq'
    funext ⟨k, hk⟩
    exact truncPolyIntMul_inv_unique_at d p (invInt d p) q' hp0
      (truncPolyIntMul_invInt d p hp0) hq' k hk
  · intro d p hp0
    refine ⟨invBool d p, truncPolyZ2Mul_invBool d p hp0, ?_⟩
    intro q' hq'
    funext ⟨k, hk⟩
    exact truncPolyZ2Mul_inv_unique_at d p (invBool d p) q' hp0
      (truncPolyZ2Mul_invBool d p hp0) hq' k hk

/-! ### Part 2: Orientable Pontryagin-Square Obstruction (`ℂP² ↪ ℝ⁷` and `ℂP² × S^{n-7} ↪ ℝ^n`) -/

private theorem int_mul_self_nonneg (a : Int) : 0 ≤ a * a := by
  cases a with
  | ofNat n =>
    exact Int.natCast_nonneg (n * n)
  | negSucc n =>
    have h : Int.negSucc n * Int.negSucc n = Int.ofNat ((n + 1) * (n + 1)) := rfl
    rw [h]
    exact Int.natCast_nonneg ((n + 1) * (n + 1))

private theorem cp2_normal_p1_eq_neg3 (ν : PontryaginBundle cp2CohomRing)
    (hdual : WhitneyPontryaginDual cp2TangentBundle ν) :
    ν.p 1 = (-3 : Int) := by
  have h1 := hdual 1 (Nat.le_refl 1)
  have hp0 : (ν.p 0 : Int) = (1 : Int) := ν.p_zero
  let p1 : Int := ν.p 1
  let p0 : Int := ν.p 0
  have h1' : ((0 : Int) + (1 : Int) * p1) + (3 : Int) * p0 = (0 : Int) := h1
  have hp0' : p0 = 1 := hp0
  rw [hp0'] at h1'
  show p1 = -3
  omega

private theorem cp2_no_oriented_splitting (ν : PontryaginBundle cp2CohomRing)
    (hdual : WhitneyPontryaginDual cp2TangentBundle ν) :
    ¬ AdmitsOrientedSplitting 1 ν := by
  intro ⟨_, η, e, _, hp_eq, hps⟩
  have hp1 : (ν.p 1 : Int) = (-3 : Int) := cp2_normal_p1_eq_neg3 ν hdual
  have hη1 : (η.p 1 : Int) = (-3 : Int) := (hp_eq 1).symm.trans hp1
  let eInt : Int := e
  have hps' : (η.p 1 : Int) = eInt * eInt := hps
  have heq : eInt * eInt = (-3 : Int) := hps'.symm.trans hη1
  have hnn : (0 : Int) ≤ eInt * eInt := int_mul_self_nonneg eInt
  omega

private theorem pullback_preserves_splitting {H K : GradedRing} (f : GradedRingHom H K)
    (s : Nat) (ν : PontryaginBundle H)
    (hsplit : AdmitsOrientedSplitting s ν) :
    AdmitsOrientedSplitting s (pullbackPontryagin f ν) := by
  rcases hsplit with ⟨hrank, η, e, hηrank, hp_eq, hps⟩
  refine ⟨hrank, pullbackPontryagin f η, f.toFun (2 * s) e, hηrank, ?_, ?_⟩
  · intro j
    dsimp only [pullbackPontryagin]
    rw [hp_eq j]
  · dsimp only [pullbackPontryagin]
    rw [hps]
    have hcast : ∀ {a b : Nat} (h : a = b) (x : H.obj a),
        f.toFun b (h ▸ x) = h ▸ f.toFun a x := by
      intro a b h x
      cases h
      rfl
    rw [hcast (by omega : 2 * s + 2 * s = 4 * s) (H.cup e e), f.map_cup]

private theorem part2_pontryagin_obstruction :
    (∀ (ν : PontryaginBundle cp2CohomRing),
        WhitneyPontryaginDual cp2TangentBundle ν →
        ν.p 1 = (-3 : Int) ∧ ¬ AdmitsOrientedSplitting 1 ν) ∧
    (∀ (H : GradedRing) (f : GradedRingHom H cp2CohomRing) (ν : PontryaginBundle H),
        WhitneyPontryaginDual cp2TangentBundle (pullbackPontryagin f ν) →
        ¬ AdmitsOrientedSplitting 1 ν) := by
  constructor
  · intro ν hdual
    exact ⟨cp2_normal_p1_eq_neg3 ν hdual, cp2_no_oriented_splitting ν hdual⟩
  · intro H f ν hdual hsplit
    exact cp2_no_oriented_splitting (pullbackPontryagin f ν) hdual
      (pullback_preserves_splitting f 1 ν hsplit)

/-! ### Part 3: Mod-2 Stiefel-Whitney Duality on `ℂP²` (`w̄(ℂP²) = 1 + x`, `w̄₄ = 0`) -/

private def cp2DualSW : TruncPolyZ2 2 :=
  fun k => match k.val with
    | 0 => true
    | 1 => true
    | _ => false

private theorem part3_stiefel_whitney_cp2 :
    ∃ wbar : TruncPolyZ2 2,
      truncPolyZ2Mul cp2StiefelWhitney wbar = truncPolyZ2One 2 ∧
      wbar ⟨0, by omega⟩ = true ∧ wbar ⟨1, by omega⟩ = true ∧ wbar ⟨2, by omega⟩ = false ∧
      ∀ wbar' : TruncPolyZ2 2,
        truncPolyZ2Mul cp2StiefelWhitney wbar' = truncPolyZ2One 2 → wbar' = wbar := by
  have hmul : truncPolyZ2Mul cp2StiefelWhitney cp2DualSW = truncPolyZ2One 2 := by
    funext ⟨k, hk⟩
    match k with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
  refine ⟨cp2DualSW, hmul, rfl, rfl, rfl, ?_⟩
  intro wbar' hw'
  funext ⟨k, hk⟩
  exact truncPolyZ2Mul_inv_unique_at 2 cp2StiefelWhitney cp2DualSW wbar' rfl hmul hw' k hk

/-! ### Part 4: Non-Orientable `ℝP² ↪ ℝ⁴` Obstruction (`χ(ℝP²) = 1` & Whitney Congruence) -/

private theorem part4_rp2_obstruction :
    cwEulerChar 2 rp2Cells = 1 ∧
    ∀ (dat : SurfaceNormalData (cwEulerChar 2 rp2Cells)),
      dat.eulerNum ≠ 0 ∧ dat.eulerNum % 2 = 0 := by
  have hchi : cwEulerChar 2 rp2Cells = 1 := rfl
  refine ⟨hchi, ?_⟩
  intro dat
  have hcong : (dat.eulerNum - 2 * 1) % 4 = 0 := dat.whitney_cong
  omega

/-! ### Part 5: Sharp Necessary & Sufficient Dimension / Codimension Classification -/

private theorem part5_dimension_classification :
    ∀ (T : EmbeddingObstructionTheory),
      (∀ m n, T.CanLackNormalSection false m n →
        2 ≤ m ∧ m + 2 ≤ n ∧ 2 ≤ n - m ∧ n - m ≤ m ∧ 4 ≤ n) ∧
      (∀ m n, T.CanLackNormalSection true m n →
        4 ≤ m ∧ m + 3 ≤ n ∧ 3 ≤ n - m ∧ n - m + 1 ≤ m ∧ 7 ≤ n) ∧
      (∀ n, 4 ≤ n → ∃ m, 2 ≤ m ∧ m + 2 ≤ n ∧ n - m = 2) ∧
      (∀ n, 7 ≤ n → ∃ m, 4 ≤ m ∧ m + 3 ≤ n ∧ n - m = 3) := by
  intro T
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m n h
    have ⟨hm, hmn⟩ := T.valid_dims false m n h
    have hc1 : n - m ≠ 1 := fun heq => T.no_codim1 false m n heq h
    have hhi : ¬ (m < n - m) := fun hlt => T.no_high_codim false m n hlt h
    omega
  · intro m n h
    have ⟨hm, hmn⟩ := T.valid_dims true m n h
    have hc1 : n - m ≠ 1 := fun heq => T.no_codim1 true m n heq h
    have hc2 : n - m ≠ 2 := fun heq => T.no_orientable_codim2 m n heq h
    have hhi : ¬ (m < n - m) := fun hlt => T.no_high_codim true m n hlt h
    have hmid : n - m ≠ m := fun heq => T.no_orientable_middle m n heq h
    omega
  · intro n hn
    exact ⟨n - 2, by omega, by omega, by omega⟩
  · intro n hn
    exact ⟨n - 3, by omega, by omega, by omega⟩

end OMA.S_mo_80758_Proof

theorem OMA.solution : type_of% @OMA.S_mo_80758.main :=
  ⟨OMA.S_mo_80758_Proof.part1_whitney_duality,
   OMA.S_mo_80758_Proof.part2_pontryagin_obstruction,
   OMA.S_mo_80758_Proof.part3_stiefel_whitney_cp2,
   OMA.S_mo_80758_Proof.part4_rp2_obstruction,
   OMA.S_mo_80758_Proof.part5_dimension_classification⟩
