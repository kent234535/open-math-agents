import OMAStatements.S_mo_260930
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Int.Cast.Lemmas

/-!
# Proof of MathOverflow 260930: Existence of a Universal `0`-Cycle on a Smooth Projective Surface

All auxiliary definitions and lemmas are `private`; only `OMA.solution` is exported.
-/

open OMA.S_mo_260930

namespace OMA.P_mo_260930

private lemma poincare_curve_pullpush
    {CH2_C CH2_S EndJC EndA : Type}
    [AddCommGroup CH2_C] [AddCommGroup CH2_S] [Ring EndJC] [Ring EndA]
    (P : CurvePullPush CH2_C CH2_S EndJC EndA)
    (hC : HasIntegralUniversalZeroCycle P.uC) :
    HasMultipleUniversalZeroCycle P.uS P.indexN ∧
    (P.indexN = 1 → HasIntegralUniversalZeroCycle P.uS) := by
  rcases hC with ⟨Zc, hZc⟩
  have hact : P.uS.albaneseAction (P.pullPush Zc) = (P.indexN : EndA) := by
    rw [P.compat Zc, hZc, P.endMap_one]
  refine ⟨⟨P.indexN_pos, P.pullPush Zc, hact⟩, ?_⟩
  intro h1
  refine ⟨P.pullPush Zc, ?_⟩
  unfold IsUniversalZeroCycle
  rw [hact, h1, Nat.cast_one]

private lemma bezout_pair
    {CH2 EndA : Type} [AddCommGroup CH2] [Ring EndA]
    (U : UniversalCycleSystem CH2 EndA)
    {N1 N2 : ℕ}
    (h1 : HasMultipleUniversalZeroCycle U N1)
    (h2 : HasMultipleUniversalZeroCycle U N2) :
    HasMultipleUniversalZeroCycle U (Nat.gcd N1 N2) ∧
    (Nat.Coprime N1 N2 → HasIntegralUniversalZeroCycle U) := by
  rcases h1 with ⟨hN1_pos, Z1, hZ1⟩
  rcases h2 with ⟨_, Z2, hZ2⟩
  have hgcd_pos : 0 < Nat.gcd N1 N2 := Nat.gcd_pos_of_pos_left N2 hN1_pos
  let a : ℤ := Nat.gcdA N1 N2
  let b : ℤ := Nat.gcdB N1 N2
  let Z : CH2 := a • Z1 + b • Z2
  have hbez : ((Nat.gcd N1 N2 : ℕ) : ℤ) = (N1 : ℤ) * a + (N2 : ℤ) * b :=
    Nat.gcd_eq_gcd_ab N1 N2
  have hact : U.albaneseAction Z = ((Nat.gcd N1 N2 : ℕ) : EndA) := by
    simp only [Z, map_add, map_zsmul, hZ1, hZ2]
    have hcast : ((Nat.gcd N1 N2 : ℕ) : EndA) =
        ((a * (N1 : ℤ) + b * (N2 : ℤ) : ℤ) : EndA) := by
      rw [mul_comm a (N1 : ℤ), mul_comm b (N2 : ℤ), ← hbez, Int.cast_natCast]
    rw [hcast, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
    rw [zsmul_eq_mul, zsmul_eq_mul]
  refine ⟨⟨hgcd_pos, Z, hact⟩, ?_⟩
  intro hcop
  refine ⟨Z, ?_⟩
  unfold IsUniversalZeroCycle
  rw [hact, hcop.gcd_eq_one, Nat.cast_one]

private lemma bezout_list_aux
    {CH2 EndA : Type} [AddCommGroup CH2] [Ring EndA]
    (U : UniversalCycleSystem CH2 EndA) :
    ∀ Ns : List ℕ,
      (∀ n ∈ Ns, HasMultipleUniversalZeroCycle U n) →
      Ns ≠ [] →
      HasMultipleUniversalZeroCycle U (listGcd Ns)
  | [], _, hne => absurd rfl hne
  | [n], hall, _ => by
    have hn : HasMultipleUniversalZeroCycle U n := hall n (by simp)
    simpa [listGcd] using hn
  | n :: m :: rest, hall, _ => by
    have hn : HasMultipleUniversalZeroCycle U n := hall n (by simp)
    have htail : HasMultipleUniversalZeroCycle U (listGcd (m :: rest)) :=
      bezout_list_aux U (m :: rest) (fun x hx => hall x (List.mem_cons_of_mem n hx))
        (List.cons_ne_nil m rest)
    exact (bezout_pair U hn htail).1

private lemma bezout_list
    {CH2 EndA : Type} [AddCommGroup CH2] [Ring EndA]
    (U : UniversalCycleSystem CH2 EndA)
    (Ns : List ℕ)
    (hall : ∀ n ∈ Ns, HasMultipleUniversalZeroCycle U n)
    (hgcd : listGcd Ns = 1) :
    HasIntegralUniversalZeroCycle U := by
  have hne : Ns ≠ [] := by
    intro h
    rw [h] at hgcd
    exact Nat.zero_ne_one hgcd
  have hmul : HasMultipleUniversalZeroCycle U (listGcd Ns) :=
    bezout_list_aux U Ns hall hne
  rw [hgcd] at hmul
  rcases hmul with ⟨_, Z, hZ⟩
  refine ⟨Z, ?_⟩
  unfold IsUniversalZeroCycle
  rw [hZ, Nat.cast_one]

private lemma birational_transfer
    {CH2_1 CH2_2 EndA_1 EndA_2 : Type}
    [AddCommGroup CH2_1] [AddCommGroup CH2_2] [Ring EndA_1] [Ring EndA_2]
    (U1 : UniversalCycleSystem CH2_1 EndA_1)
    (U2 : UniversalCycleSystem CH2_2 EndA_2)
    (f : CH2_1 →+ CH2_2) (φ : EndA_1 →+* EndA_2)
    (hcompat : ∀ Z : CH2_1, U2.albaneseAction (f Z) = φ (U1.albaneseAction Z)) :
    (HasIntegralUniversalZeroCycle U1 → HasIntegralUniversalZeroCycle U2) ∧
    (∀ N : ℕ, HasMultipleUniversalZeroCycle U1 N → HasMultipleUniversalZeroCycle U2 N) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨Z, hZ⟩
    refine ⟨f Z, ?_⟩
    unfold IsUniversalZeroCycle
    rw [hcompat Z, hZ, map_one]
  · intro N hN
    rcases hN with ⟨hN_pos, Z, hZ⟩
    refine ⟨hN_pos, f Z, ?_⟩
    rw [hcompat Z, hZ, map_natCast]

private lemma deg_natCast
    {EndA : Type} [Ring EndA]
    (deg : EndA →+ ℤ) (hdeg1 : deg 1 = 1) :
    ∀ N : ℕ, deg (N : EndA) = (N : ℤ)
  | 0 => by simp
  | n + 1 => by
    rw [Nat.cast_succ, map_add, deg_natCast deg hdeg1 n, hdeg1, Nat.cast_succ]

private lemma divisibility_obstruction
    {CH2 EndA : Type} [AddCommGroup CH2] [Ring EndA]
    (U : UniversalCycleSystem CH2 EndA)
    (deg : EndA →+ ℤ) (hdeg1 : deg 1 = 1)
    (d : ℕ) (hd : 1 < d)
    (hdiv : ∀ Z : CH2, (d : ℤ) ∣ deg (U.albaneseAction Z)) :
    ¬ HasIntegralUniversalZeroCycle U ∧
    (∀ N : ℕ, HasMultipleUniversalZeroCycle U N → d ∣ N) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨Z, hZ⟩
    have hd1 : (d : ℤ) ∣ 1 := by
      have h := hdiv Z
      rw [hZ, hdeg1] at h
      exact h
    have hnat : d ∣ 1 := Int.ofNat_dvd.mp hd1
    have hle : d ≤ 1 := Nat.le_of_dvd Nat.zero_lt_one hnat
    exact Nat.not_lt.mpr hle hd
  · intro N hN
    rcases hN with ⟨_, Z, hZ⟩
    have hdN : (d : ℤ) ∣ (N : ℤ) := by
      have h := hdiv Z
      rw [hZ, deg_natCast deg hdeg1 N] at h
      exact h
    exact Int.ofNat_dvd.mp hdN

private def coprimeAction : (ℤ × ℤ) →+ ℤ where
  toFun p := 2 * p.1 + 3 * p.2
  map_zero' := by decide
  map_add' p q := by
    change 2 * (p.1 + q.1) + 3 * (p.2 + q.2) = (2 * p.1 + 3 * p.2) + (2 * q.1 + 3 * q.2)
    rw [mul_add, mul_add, add_add_add_comm]

private def coprimeWitnessSystem : UniversalCycleSystem (ℤ × ℤ) ℤ where
  albaneseAction := coprimeAction
  nonTrivial := by decide

private lemma positive_coprime_witness :
    ∃ U : UniversalCycleSystem (ℤ × ℤ) ℤ,
      HasMultipleUniversalZeroCycle U 2 ∧
      HasMultipleUniversalZeroCycle U 3 ∧
      HasIntegralUniversalZeroCycle U := by
  refine ⟨coprimeWitnessSystem, ?_, ?_, ?_⟩
  · exact ⟨by decide, (1, 0), by decide⟩
  · exact ⟨by decide, (0, 1), by decide⟩
  · refine ⟨(-1, 1), ?_⟩
    unfold IsUniversalZeroCycle
    decide

private def evenAction : ℤ →+ ℤ where
  toFun k := 2 * k
  map_zero' := by decide
  map_add' a b := mul_add 2 a b

private def obstructionWitnessSystem : UniversalCycleSystem ℤ ℤ where
  albaneseAction := evenAction
  nonTrivial := by decide

private lemma obstruction_witness :
    ∃ U : UniversalCycleSystem ℤ ℤ,
      HasMultipleUniversalZeroCycle U 2 ∧
      ¬ HasIntegralUniversalZeroCycle U ∧
      ∀ N : ℕ, HasMultipleUniversalZeroCycle U N → 2 ∣ N := by
  refine ⟨obstructionWitnessSystem, ⟨by decide, 1, by decide⟩, ?_⟩
  have hobs := divisibility_obstruction obstructionWitnessSystem
    (AddMonoidHom.id ℤ) rfl 2 (by decide) (fun k => ⟨k, rfl⟩)
  exact hobs

end OMA.P_mo_260930

theorem OMA.solution : type_of% @OMA.S_mo_260930.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro CH2_C CH2_S EndJC EndA _ _ _ _ P hC
    exact OMA.P_mo_260930.poincare_curve_pullpush P hC
  · intro CH2 EndA _ _ U
    exact ⟨fun _ _ h1 h2 => OMA.P_mo_260930.bezout_pair U h1 h2,
      fun Ns hall hgcd => OMA.P_mo_260930.bezout_list U Ns hall hgcd⟩
  · intro CH2_1 CH2_2 EndA_1 EndA_2 _ _ _ _ U1 U2 f φ hcompat
    exact OMA.P_mo_260930.birational_transfer U1 U2 f φ hcompat
  · intro CH2 EndA _ _ U deg hdeg1 d hd hdiv
    exact OMA.P_mo_260930.divisibility_obstruction U deg hdeg1 d hd hdiv
  · exact ⟨OMA.P_mo_260930.positive_coprime_witness, OMA.P_mo_260930.obstruction_witness⟩
