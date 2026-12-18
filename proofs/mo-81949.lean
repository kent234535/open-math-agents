import OMAStatements.S_mo_81949
import Mathlib.Init

namespace OMA.P_mo_81949

open OMA.S_mo_81949

/-! ## Section 1: Basic Commutative Ring & Quotient Lemmas -/

private theorem ring_add_zero (R : CommRing) (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem ring_add_right_neg (R : CommRing) (a : R.Carrier) :
    R.add a (R.neg a) = R.zero := by
  rw [R.add_comm, R.add_left_neg]

private theorem ring_neg_zero (R : CommRing) : R.neg R.zero = R.zero := by
  have h := ring_add_right_neg R R.zero
  rw [R.zero_add] at h
  exact h

private theorem ring_neg_neg (R : CommRing) (a : R.Carrier) : R.neg (R.neg a) = a := by
  have h1 := congrArg (R.add (R.neg (R.neg a))) (R.add_left_neg a)
  rw [← R.add_assoc, R.add_left_neg, R.zero_add, ring_add_zero] at h1
  exact h1.symm

private theorem ring_neg_add (R : CommRing) (x y : R.Carrier) :
    R.neg (R.add x y) = R.add (R.neg x) (R.neg y) := by
  have h1 : R.add (R.add x y) (R.add (R.neg x) (R.neg y)) = R.zero := by
    rw [R.add_assoc, ← R.add_assoc y (R.neg x) (R.neg y),
      R.add_comm y (R.neg x), R.add_assoc (R.neg x) y (R.neg y),
      ring_add_right_neg, ring_add_zero, ring_add_right_neg]
  have h2 := congrArg (R.add (R.neg (R.add x y))) h1
  rw [← R.add_assoc, R.add_left_neg, R.zero_add, ring_add_zero] at h2
  exact h2.symm

private theorem quotRel_refl {R : CommRing} (I : Ideal R) (x : R.Carrier) : QuotRel I x x := by
  change I.mem (R.add x (R.neg x))
  rw [ring_add_right_neg]
  exact I.zero_mem

private theorem quotRel_symm {R : CommRing} (I : Ideal R) {x y : R.Carrier}
    (h : QuotRel I x y) : QuotRel I y x := by
  change I.mem (R.add y (R.neg x))
  have hrew : R.add y (R.neg x) = R.neg (R.add x (R.neg y)) := by
    rw [ring_neg_add, ring_neg_neg, R.add_comm]
  rw [hrew]
  exact I.neg_mem h

private theorem quotRel_trans {R : CommRing} (I : Ideal R) {x y z : R.Carrier}
    (h1 : QuotRel I x y) (h2 : QuotRel I y z) : QuotRel I x z := by
  change I.mem (R.add x (R.neg z))
  have hrew : R.add x (R.neg z) = R.add (R.add x (R.neg y)) (R.add y (R.neg z)) := by
    rw [R.add_assoc, ← R.add_assoc (R.neg y) y (R.neg z), R.add_left_neg, R.zero_add]
  rw [hrew]
  exact I.add_mem h1 h2

private theorem quotMk_eq_iff {R : CommRing} (I : Ideal R) {x y : R.Carrier}
    (h : quotMk I x = quotMk I y) : QuotRel I x y := by
  let P : QuotCarrier I → Prop :=
    Quot.lift (fun z => QuotRel I x z)
      (fun a b hab => propext ⟨fun hxa => quotRel_trans I hxa hab,
                             fun hxb => quotRel_trans I hxb (quotRel_symm I hab)⟩)
  have hx : P (quotMk I x) := quotRel_refl I x
  rw [h] at hx
  exact hx

private theorem quotMk_eq_zero_iff {R : CommRing} (I : Ideal R) (x : R.Carrier) :
    quotMk I x = quotMk I R.zero ↔ I.mem x := by
  constructor
  · intro h
    have hrel : I.mem (R.add x (R.neg R.zero)) := quotMk_eq_iff I h
    rw [ring_neg_zero, ring_add_zero] at hrel
    exact hrel
  · intro hx
    apply Quot.sound
    change I.mem (R.add x (R.neg R.zero))
    rw [ring_neg_zero, ring_add_zero]
    exact hx

/-! ## Section 2: Valuation Power Lemmas & Finite Support Bound -/

private theorem valGe_pow_ge_one {R : CommRing} (sys : DivisorSystem R) (i : sys.Index)
    (x : R.Carrier) : ∀ k : Nat, 0 < k → sys.valGe i (R.pow x k) 1 → sys.valGe i x 1
  | 0, hk, _ => absurd hk (Nat.lt_irrefl 0)
  | 1, _, h => by
    change sys.valGe i (R.mul R.one x) 1 at h
    rw [R.one_mul] at h
    exact h
  | k + 2, _, h => by
    change sys.valGe i (R.mul (R.pow x (k + 1)) x) 1 at h
    cases sys.valGe_prime i (R.pow x (k + 1)) x h with
    | inl hprev => exact valGe_pow_ge_one sys i x (k + 1) (Nat.succ_pos k) hprev
    | inr hx => exact hx

private theorem valGe_pow_ge {R : CommRing} (sys : DivisorSystem R) (i : sys.Index)
    (x : R.Carrier) (hx : sys.valGe i x 1) : ∀ k : Nat, sys.valGe i (R.pow x k) k
  | 0 => sys.valGe_zero_exp i (R.pow x 0)
  | k + 1 => by
    change sys.valGe i (R.mul (R.pow x k) x) (k + 1)
    exact sys.valGe_mul_ge i (R.pow x k) x k 1 (valGe_pow_ge sys i x hx k) hx

private def maxCoeffList {I : Type} (l : List I) (f : I → Nat) : Nat :=
  match l with
  | [] => 0
  | i :: rest => Nat.max (f i) (maxCoeffList rest f)

private theorem le_maxCoeffList {I : Type} (l : List I) (f : I → Nat) :
    ∀ i ∈ l, f i ≤ maxCoeffList l f := by
  intro i hi
  induction l with
  | nil => cases hi
  | cons a rest ih =>
    cases hi with
    | head => exact Nat.le_max_left (f i) (maxCoeffList rest f)
    | tail _ hmem => exact Nat.le_trans (ih hmem) (Nat.le_max_right (f a) (maxCoeffList rest f))

private theorem divisorialIdeal_radical_iff {R : CommRing} (sys : DivisorSystem R)
    (D : EffDivisor sys.Index) (x : R.Carrier) :
    radical (divisorialIdeal sys D) x ↔ (divisorialIdeal sys (EffDivisor.red D)).mem x := by
  constructor
  · rintro ⟨k, hk, hpow⟩ i
    change sys.valGe i x (Nat.min (D.coeff i) 1)
    cases Nat.eq_zero_or_pos (D.coeff i) with
    | inl h0 =>
      rw [h0]
      exact sys.valGe_zero_exp i x
    | inr hpos =>
      have h1 : 1 ≤ D.coeff i := hpos
      have hmin : Nat.min (D.coeff i) 1 = 1 := Nat.min_eq_right h1
      rw [hmin]
      have hpow1 : sys.valGe i (R.pow x k) 1 := sys.valGe_mono i (R.pow x k) h1 (hpow i)
      exact valGe_pow_ge_one sys i x k hk hpow1
  · intro hx
    let M : Nat := maxCoeffList D.support D.coeff + 1
    refine ⟨M, Nat.succ_pos _, fun i => ?_⟩
    cases Nat.eq_zero_or_pos (D.coeff i) with
    | inl h0 =>
      rw [h0]
      exact sys.valGe_zero_exp i (R.pow x M)
    | inr hpos =>
      have hmem : i ∈ D.support := D.mem_support i hpos
      have hleM : D.coeff i ≤ M :=
        Nat.le_trans (le_maxCoeffList D.support D.coeff i hmem) (Nat.le_succ _)
      have hmin : Nat.min (D.coeff i) 1 = 1 := Nat.min_eq_right hpos
      have hx1 : sys.valGe i x 1 := by
        have hxi := hx i
        change sys.valGe i x (Nat.min (D.coeff i) 1) at hxi
        rw [hmin] at hxi
        exact hxi
      have hpowM : sys.valGe i (R.pow x M) M := valGe_pow_ge sys i x hx1 M
      exact sys.valGe_mono i (R.pow x M) hleM hpowM

private theorem isNilpotentMod_iff_radical {R : CommRing} (I : Ideal R) (x : R.Carrier) :
    IsNilpotentMod I x ↔ radical I x := by
  constructor
  · rintro ⟨k, hk, hq⟩
    exact ⟨k, hk, (quotMk_eq_zero_iff I (R.pow x k)).mp hq⟩
  · rintro ⟨k, hk, hmem⟩
    exact ⟨k, hk, (quotMk_eq_zero_iff I (R.pow x k)).mpr hmem⟩

private theorem red_red_coeff (n : Nat) : Nat.min (Nat.min n 1) 1 = Nat.min n 1 :=
  Nat.min_eq_left (Nat.min_le_right n 1)

/-! ## Section 3: Main Proof -/

private theorem main_proof :
    (∀ (R : CommRing) (sys : DivisorSystem R) (D₁ D₂ : EffDivisor sys.Index),
      EffDivisor.le D₁ D₂ → Ideal.le (divisorialIdeal sys D₂) (divisorialIdeal sys D₁)) ∧
    (∀ (R : CommRing) (sys : DivisorSystem R) (D₁ D₂ : EffDivisor sys.Index) (x y : R.Carrier),
      (divisorialIdeal sys D₁).mem x → (divisorialIdeal sys D₂).mem y →
        (divisorialIdeal sys (EffDivisor.add D₁ D₂)).mem (R.mul x y)) ∧
    (∀ (R : CommRing) (sys : DivisorSystem R) (f : R.Carrier) (D : EffDivisor sys.Index),
      CartierWitness sys f D →
        ∀ x : R.Carrier, (divisorialIdeal sys D).mem x ↔ ∃ q : R.Carrier, x = R.mul q f) ∧
    (∀ (R : CommRing) (sys : DivisorSystem R) (i : sys.Index),
      IsPrimeIdeal (primeDivisorIdeal sys i)) ∧
    (∀ (R : CommRing) (sys : DivisorSystem R) (D : EffDivisor sys.Index) (x : R.Carrier),
      radical (divisorialIdeal sys D) x ↔ (divisorialIdeal sys (EffDivisor.red D)).mem x) ∧
    (∀ (R : CommRing) (sys : DivisorSystem R) (D : EffDivisor sys.Index),
      IsReducedQuot R (divisorialIdeal sys (EffDivisor.red D))) ∧
    (∀ (R : CommRing) (sys : DivisorSystem R) (D : EffDivisor sys.Index) (x : R.Carrier),
      IsNilpotentMod (divisorialIdeal sys D) x ↔ (divisorialIdeal sys (EffDivisor.red D)).mem x) ∧
    (∀ (R : CommRing) (sys : DivisorSystem R) (D : EffDivisor sys.Index),
      EffDivisor.le (EffDivisor.red D) D ∧
      (∀ x : R.Carrier,
        (divisorialIdeal sys (EffDivisor.red (EffDivisor.red D))).mem x ↔
        (divisorialIdeal sys (EffDivisor.red D)).mem x)) ∧
    (¬ IsReducedQuot intRing (divisorialIdeal intTwoSystem doublePointDivisor) ∧
      IsReducedQuot intRing (divisorialIdeal intTwoSystem (EffDivisor.red doublePointDivisor))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1a) Order-reversing
    intro R sys D₁ D₂ hle x hx i
    exact sys.valGe_mono i x (hle i) (hx i)
  · -- (1b) Multiplicativity
    intro R sys D₁ D₂ x y hx hy i
    exact sys.valGe_mul_ge i x y (D₁.coeff i) (D₂.coeff i) (hx i) (hy i)
  · -- (1c) Cartier witness
    intro R sys f D hcart x
    constructor
    · intro hx
      exact hcart.2 x hx
    · rintro ⟨q, rfl⟩
      exact (divisorialIdeal sys D).mul_mem_left q hcart.1
  · -- (2a) Primality of primeDivisorIdeal
    intro R sys i
    refine ⟨?_, ?_⟩
    · intro h1
      have hzero : (1 : Nat) = 0 := sys.valGe_one i 1 h1
      cases hzero
    · intro x y hxy
      exact sys.valGe_prime i x y hxy
  · -- (2b) Radical Ideal Theorem
    intro R sys D x
    exact divisorialIdeal_radical_iff sys D x
  · -- (3a) R / I_{D_red} is reduced
    intro R sys D x hnil
    have hrad : radical (divisorialIdeal sys (EffDivisor.red D)) x :=
      (isNilpotentMod_iff_radical (divisorialIdeal sys (EffDivisor.red D)) x).mp hnil
    have hred2 : (divisorialIdeal sys (EffDivisor.red (EffDivisor.red D))).mem x :=
      (divisorialIdeal_radical_iff sys (EffDivisor.red D) x).mp hrad
    have hmem : (divisorialIdeal sys (EffDivisor.red D)).mem x := by
      intro i
      have hi := hred2 i
      change sys.valGe i x (Nat.min (Nat.min (D.coeff i) 1) 1) at hi
      rw [red_red_coeff] at hi
      exact hi
    exact (quotMk_eq_zero_iff (divisorialIdeal sys (EffDivisor.red D)) x).mpr hmem
  · -- (3b) Nilradical of R / I_D equals I_{D_red} / I_D
    intro R sys D x
    rw [isNilpotentMod_iff_radical, divisorialIdeal_radical_iff]
  · -- (4) Idempotence and monotonicity of D_red
    intro R sys D
    refine ⟨fun i => Nat.min_le_left (D.coeff i) 1, fun x => ?_⟩
    constructor
    · intro hx i
      have hi := hx i
      change sys.valGe i x (Nat.min (Nat.min (D.coeff i) 1) 1) at hi
      rw [red_red_coeff] at hi
      exact hi
    · intro hx i
      change sys.valGe i x (Nat.min (Nat.min (D.coeff i) 1) 1)
      rw [red_red_coeff]
      exact hx i
  · -- (5) Concrete witness on Spec(ℤ)
    refine ⟨?_, ?_⟩
    · intro hred
      have hnil : IsNilpotentMod (divisorialIdeal intTwoSystem doublePointDivisor) (2 : Int) := by
        refine ⟨2, Nat.succ_pos 1, ?_⟩
        rw [quotMk_eq_zero_iff]
        intro u
        refine ⟨1, ?_⟩
        change ((1 * 2) * 2 : Int) = (2 ^ 2 : Int) * 1
        decide
      have hq0 := (quotMk_eq_zero_iff (divisorialIdeal intTwoSystem doublePointDivisor) (2 : Int)).mp
        (hred (2 : Int) hnil)
      have hmem := hq0 ()
      rcases hmem with ⟨q, hq⟩
      change (2 : Int) = (2 ^ 2 : Int) * q at hq
      have hq4 : (2 : Int) = 4 * q := by simpa using hq
      omega
    · intro x hnil
      have hrad : radical (divisorialIdeal intTwoSystem (EffDivisor.red doublePointDivisor)) x :=
        (isNilpotentMod_iff_radical _ x).mp hnil
      have hred2 := (divisorialIdeal_radical_iff intTwoSystem (EffDivisor.red doublePointDivisor) x).mp hrad
      have hmem : (divisorialIdeal intTwoSystem (EffDivisor.red doublePointDivisor)).mem x := by
        intro i
        have hi := hred2 i
        change intTwoSystem.valGe i x (Nat.min (Nat.min (doublePointDivisor.coeff i) 1) 1) at hi
        rw [red_red_coeff] at hi
        exact hi
      exact (quotMk_eq_zero_iff _ x).mpr hmem

end OMA.P_mo_81949

theorem OMA.solution : type_of% @OMA.S_mo_81949.main := OMA.P_mo_81949.main_proof
