import OMAStatements.S_mo_282761
import Mathlib.FieldTheory.Finite.Basic

/-!
# Proof for `mo-282761`: Lifting the Cartier Operator to the $p$-adics and Relation with Hecke Operators
-/

namespace OMA.P_mo_282761

open OMA.S_mo_282761

/-! ## Section 1: Universal algebraic identities for `UpOp`, `VpOp`, and `θ = X * d/dX` -/

private lemma coeff_UpOp {R : Type*} [CommRing R] (p : ℕ) (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (UpOp p f) = PowerSeries.coeff (p * n) f :=
  PowerSeries.coeff_mk n _

private lemma coeff_VpOp {R : Type*} [CommRing R] (p : ℕ) (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (VpOp p f) = if p ∣ n then PowerSeries.coeff (n / p) f else 0 :=
  PowerSeries.coeff_mk n _

private lemma UpOp_sub {R : Type*} [CommRing R] (p : ℕ) (f g : PowerSeries R) :
    UpOp p (f - g) = UpOp p f - UpOp p g := by
  ext n
  simp [coeff_UpOp]

private lemma UpOp_C_mul {R : Type*} [CommRing R] (p : ℕ) (c : R) (f : PowerSeries R) :
    UpOp p (PowerSeries.C c * f) = PowerSeries.C c * UpOp p f := by
  ext n
  simp [coeff_UpOp, PowerSeries.coeff_C_mul]

private lemma UpOp_one {R : Type*} [CommRing R] (p : ℕ) (hp : 0 < p) :
    UpOp p (1 : PowerSeries R) = 1 := by
  ext n
  rw [coeff_UpOp, PowerSeries.coeff_one, PowerSeries.coeff_one]
  have hiff : p * n = 0 ↔ n = 0 := by
    constructor
    · intro h
      exact (Nat.mul_eq_zero.mp h).resolve_left (Nat.ne_of_gt hp)
    · rintro rfl
      simp
  simp [hiff]

private lemma UpOp_VpOp_mul {R : Type*} [CommRing R] (p : ℕ) (hp : 0 < p)
    (f g : PowerSeries R) :
    UpOp p (VpOp p g * f) = g * UpOp p f := by
  ext n
  rw [coeff_UpOp, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  have hfilt :
      ∑ x ∈ Finset.antidiagonal (p * n),
        PowerSeries.coeff x.1 (VpOp p g) * PowerSeries.coeff x.2 f =
      ∑ x ∈ (Finset.antidiagonal (p * n)).filter (fun x => p ∣ x.1),
        PowerSeries.coeff (x.1 / p) g * PowerSeries.coeff x.2 f := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [coeff_VpOp]
    split_ifs <;> simp
  rw [hfilt]
  symm
  refine Finset.sum_bij (fun y _ => (p * y.1, p * y.2)) ?_ ?_ ?_ ?_
  · intro y hy
    rw [Finset.mem_filter, Finset.mem_antidiagonal]
    have hy' : y.1 + y.2 = n := Finset.mem_antidiagonal.mp hy
    refine ⟨?_, dvd_mul_right p y.1⟩
    calc p * y.1 + p * y.2 = p * (y.1 + y.2) := by ring
      _ = p * n := by rw [hy']
  · intro y₁ _ y₂ _ heq
    have h1 : p * y₁.1 = p * y₂.1 := congrArg Prod.fst heq
    have h2 : p * y₁.2 = p * y₂.2 := congrArg Prod.snd heq
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hp h1) (Nat.eq_of_mul_eq_mul_left hp h2)
  · intro x hx
    rw [Finset.mem_filter, Finset.mem_antidiagonal] at hx
    rcases hx with ⟨hsum, ⟨q₁, hq₁⟩⟩
    have hq₁_le : q₁ ≤ n := by
      have : p * q₁ ≤ p * n := by omega
      exact Nat.le_of_mul_le_mul_left this hp
    refine ⟨(q₁, n - q₁), ?_, ?_⟩
    · rw [Finset.mem_antidiagonal]
      omega
    · refine Prod.ext hq₁.symm ?_
      change p * (n - q₁) = x.2
      rw [Nat.mul_sub_left_distrib]
      omega
  · intro y _
    simp [Nat.mul_div_cancel_left y.1 hp, coeff_UpOp]

private lemma UpOp_VpOp {R : Type*} [CommRing R] (p : ℕ) (hp : 0 < p) (g : PowerSeries R) :
    UpOp p (VpOp p g) = g := by
  have h := UpOp_VpOp_mul p hp (1 : PowerSeries R) g
  rw [mul_one, UpOp_one p hp, mul_one] at h
  exact h

private lemma coeff_X_mul_derivative {R : Type*} [CommRing R] (h : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X * PowerSeries.derivative R h) =
      (n : R) * PowerSeries.coeff n h := by
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X, zero_mul,
      Nat.cast_zero, zero_mul]
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, Nat.cast_succ, mul_comm]

private lemma UpOp_theta {R : Type*} [CommRing R] (p : ℕ) (h : PowerSeries R) :
    UpOp p (PowerSeries.X * PowerSeries.derivative R h) =
      PowerSeries.C (p : R) * (PowerSeries.X * PowerSeries.derivative R (UpOp p h)) := by
  ext n
  rw [coeff_UpOp, coeff_X_mul_derivative, PowerSeries.coeff_C_mul, coeff_X_mul_derivative,
    coeff_UpOp, Nat.cast_mul, mul_assoc]

/-! ## Section 2: Part 1 — Characteristic-$p$ Cartier operator & exact decomposition -/

private lemma coeff_X_pow_mul_zero_of_lt {R : Type*} [CommRing R] {k n : ℕ} (h : n < k)
    (f : PowerSeries R) :
    PowerSeries.coeff n (PowerSeries.X ^ k * f) = 0 := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hx' : x.1 + x.2 = n := Finset.mem_antidiagonal.mp hx
  rw [PowerSeries.coeff_X_pow, if_neg (by omega), zero_mul]

private lemma coeff_pow_prime_zmod (p : ℕ) [Fact p.Prime] :
    ∀ (n : ℕ) (g : PowerSeries (ZMod p)),
      PowerSeries.coeff n (g ^ p) = if p ∣ n then PowerSeries.coeff (n / p) g else 0 := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : 0 < p := hp_prime.pos
  have : CharP (PowerSeries (ZMod p)) p :=
    charP_of_injective_ringHom PowerSeries.C_injective p
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro g
    let g₀ : ZMod p := PowerSeries.constantCoeff g
    let g₁ : PowerSeries (ZMod p) := PowerSeries.mk fun k => PowerSeries.coeff (k + 1) g
    have hg : g = PowerSeries.C g₀ + PowerSeries.X * g₁ := by
      ext k
      cases k with
      | zero =>
        simp [g₀, PowerSeries.coeff_zero_eq_constantCoeff]
      | succ m =>
        rw [map_add, PowerSeries.coeff_C, if_neg (Nat.succ_ne_zero m), zero_add,
          PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
    have hgp : g ^ p = PowerSeries.C g₀ + PowerSeries.X ^ p * g₁ ^ p := by
      conv_lhs => rw [hg]
      rw [add_pow_char, mul_pow, ← map_pow, ZMod.pow_card]
    rw [hgp, map_add]
    by_cases hn0 : n = 0
    · subst hn0
      simp [g₀, PowerSeries.coeff_zero_eq_constantCoeff, zero_pow (Nat.ne_of_gt hp_pos)]
    · rw [PowerSeries.coeff_C, if_neg hn0, zero_add]
      by_cases hlt : n < p
      · rw [coeff_X_pow_mul_zero_of_lt hlt,
          if_neg (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hn0) hlt)]
      · have hle : p ≤ n := Nat.le_of_not_lt hlt
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
        rw [add_comm p m, PowerSeries.coeff_X_pow_mul, ih m (by omega) g₁]
        have hdvd : p ∣ m ↔ p ∣ (m + p) := (Nat.dvd_add_self_right).symm
        by_cases hm : p ∣ m
        · rw [if_pos hm, if_pos (hdvd.mp hm), PowerSeries.coeff_mk, Nat.add_div_right m hp_pos]
        · rw [if_neg hm, if_neg (fun h => hm (hdvd.mpr h))]

private lemma VpOp_eq_pow_prime (p : ℕ) [Fact p.Prime] (g : PowerSeries (ZMod p)) :
    VpOp p g = g ^ p := by
  ext n
  rw [coeff_VpOp, coeff_pow_prime_zmod]

private lemma part1_char_p_cartier (p : ℕ) [Fact p.Prime] :
    (∀ g : PowerSeries (ZMod p), VpOp p g = g ^ p) ∧
    (∀ f g : PowerSeries (ZMod p), UpOp p (g ^ p * f) = g * UpOp p f) ∧
    (∀ h : PowerSeries (ZMod p),
      UpOp p (PowerSeries.X * PowerSeries.derivative (ZMod p) h) = 0) ∧
    (∀ f : PowerSeries (ZMod p), ∃ h : PowerSeries (ZMod p),
      f = (UpOp p f) ^ p + PowerSeries.X * PowerSeries.derivative (ZMod p) h) ∧
    (∀ Ψ : PowerSeries (ZMod p) → PowerSeries (ZMod p),
      (∀ f g, Ψ (f + g) = Ψ f + Ψ g) →
      (∀ g, Ψ (g ^ p) = g) →
      (∀ h, Ψ (PowerSeries.X * PowerSeries.derivative (ZMod p) h) = 0) →
      ∀ f, Ψ f = UpOp p f) := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : 0 < p := hp_prime.pos
  have hVp : ∀ g : PowerSeries (ZMod p), VpOp p g = g ^ p := VpOp_eq_pow_prime p
  have hProj : ∀ f g : PowerSeries (ZMod p), UpOp p (g ^ p * f) = g * UpOp p f := by
    intro f g
    rw [← hVp g]
    exact UpOp_VpOp_mul p hp_pos f g
  have hExact : ∀ h : PowerSeries (ZMod p),
      UpOp p (PowerSeries.X * PowerSeries.derivative (ZMod p) h) = 0 := by
    intro h
    rw [UpOp_theta, ZMod.natCast_self, map_zero, zero_mul]
  have hDecomp : ∀ f : PowerSeries (ZMod p), ∃ h : PowerSeries (ZMod p),
      f = (UpOp p f) ^ p + PowerSeries.X * PowerSeries.derivative (ZMod p) h := by
    intro f
    refine ⟨PowerSeries.mk fun n => if p ∣ n then 0 else ((n : ZMod p)⁻¹) * PowerSeries.coeff n f, ?_⟩
    ext n
    rw [map_add, ← hVp (UpOp p f), coeff_VpOp, coeff_UpOp, coeff_X_mul_derivative,
      PowerSeries.coeff_mk]
    by_cases hpn : p ∣ n
    · rw [if_pos hpn, if_pos hpn, Nat.mul_div_cancel' hpn, mul_zero, add_zero]
    · rw [if_neg hpn, if_neg hpn, zero_add]
      have hne : (n : ZMod p) ≠ 0 := by
        intro h0
        exact hpn ((ZMod.natCast_eq_zero_iff n p).mp h0)
      rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  refine ⟨hVp, hProj, hExact, hDecomp, ?_⟩
  intro Ψ hAdd hPow hDer f
  rcases hDecomp f with ⟨h, hf⟩
  conv_lhs => rw [hf]
  rw [hAdd, hPow, hDer, add_zero]

/-! ## Section 3: Part 2 & Part 3 — $p$-adic lift, non-uniqueness, and Hecke operator relation -/

private lemma map_UpOp (p : ℕ) (f : PowerSeries ℤ) :
    PowerSeries.map (Int.castRingHom (ZMod p)) (UpOp p f) =
      UpOp p (PowerSeries.map (Int.castRingHom (ZMod p)) f) := by
  ext n
  simp [coeff_UpOp, PowerSeries.coeff_map]

private lemma map_HeckeTp (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 2 ≤ k) (f : PowerSeries ℤ) :
    PowerSeries.map (Int.castRingHom (ZMod p)) (HeckeTp p k f) =
      UpOp p (PowerSeries.map (Int.castRingHom (ZMod p)) f) := by
  unfold HeckeTp
  rw [map_add, map_mul, map_UpOp]
  have hC : PowerSeries.map (Int.castRingHom (ZMod p)) (PowerSeries.C ((p : ℤ) ^ (k - 1))) = 0 := by
    ext n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_C, map_zero]
    split_ifs
    · have hk1 : k - 1 ≠ 0 := by omega
      simp [hk1]
    · simp
  rw [hC, zero_mul, add_zero]

private lemma part2_padic_lift (p : ℕ) [Fact p.Prime] :
    (∀ f : PowerSeries ℤ,
      PowerSeries.map (Int.castRingHom (ZMod p)) (UpOp p f) =
        UpOp p (PowerSeries.map (Int.castRingHom (ZMod p)) f)) ∧
    (∀ (R : Type) [CommRing R] (f g : PowerSeries R),
      UpOp p (VpOp p g * f) = g * UpOp p f ∧ UpOp p (VpOp p g) = g) ∧
    (∀ (R : Type) [CommRing R] (h : PowerSeries R),
      UpOp p (PowerSeries.X * PowerSeries.derivative R h) =
        PowerSeries.C (p : R) * (PowerSeries.X * PowerSeries.derivative R (UpOp p h))) ∧
    ((∀ f : PowerSeries ℤ,
        PowerSeries.map (Int.castRingHom (ZMod p)) (HeckeTp p 2 f) =
          UpOp p (PowerSeries.map (Int.castRingHom (ZMod p)) f)) ∧
      HeckeTp p 2 (PowerSeries.X : PowerSeries ℤ) ≠ UpOp p (PowerSeries.X : PowerSeries ℤ)) := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : 0 < p := hp_prime.pos
  refine ⟨map_UpOp p, ?_, fun R _ h => UpOp_theta p h, map_HeckeTp p 2 (le_refl 2), ?_⟩
  · intro R _ f g
    exact ⟨UpOp_VpOp_mul p hp_pos f g, UpOp_VpOp p hp_pos g⟩
  · intro heq
    have hcoeff := congrArg (PowerSeries.coeff p) heq
    unfold HeckeTp at hcoeff
    rw [map_add, PowerSeries.coeff_C_mul, coeff_VpOp, if_pos (dvd_refl p),
      Nat.div_self hp_pos, PowerSeries.coeff_X, if_pos rfl, mul_one,
      show (2 : ℕ) - 1 = 1 by decide, pow_one] at hcoeff
    have hp0 : (p : ℤ) = 0 := by omega
    have : p = 0 := Int.natCast_eq_zero.mp hp0
    exact (Nat.ne_of_gt hp_pos) this

private lemma part3_hecke_relation (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 2 ≤ k) :
    (∀ f : PowerSeries ℤ,
      PowerSeries.map (Int.castRingHom (ZMod p)) (HeckeTp p k f) =
        UpOp p (PowerSeries.map (Int.castRingHom (ZMod p)) f)) ∧
    (∀ (R : Type) [CommRing R] (a_p : R) (f : PowerSeries R),
      HeckeTp p k f = PowerSeries.C a_p * f →
      (UpOp p (UpOp p f) - PowerSeries.C a_p * UpOp p f +
          PowerSeries.C ((p : R) ^ (k - 1)) * f = 0) ∧
      (UpOp p (UpOp p (VpOp p f)) - PowerSeries.C a_p * UpOp p (VpOp p f) +
          PowerSeries.C ((p : R) ^ (k - 1)) * VpOp p f = 0) ∧
      (∀ α β : R, α + β = a_p → α * β = (p : R) ^ (k - 1) →
        UpOp p (f - PowerSeries.C β * VpOp p f) =
          PowerSeries.C α * (f - PowerSeries.C β * VpOp p f))) ∧
    (∀ (a_p : ℤ) (f : PowerSeries ℤ),
      HeckeTp p k f = PowerSeries.C a_p * f →
      UpOp p (PowerSeries.map (Int.castRingHom (ZMod p)) f) =
        PowerSeries.C (a_p : ZMod p) * PowerSeries.map (Int.castRingHom (ZMod p)) f) := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : 0 < p := hp_prime.pos
  refine ⟨map_HeckeTp p k hk, ?_, ?_⟩
  · intro R _ a_p f hT
    have hUpf : UpOp p f = PowerSeries.C a_p * f - PowerSeries.C ((p : R) ^ (k - 1)) * VpOp p f := by
      unfold HeckeTp at hT
      exact eq_sub_of_add_eq hT
    have hUV : UpOp p (VpOp p f) = f := UpOp_VpOp p hp_pos f
    have hQ1 : UpOp p (UpOp p f) - PowerSeries.C a_p * UpOp p f +
        PowerSeries.C ((p : R) ^ (k - 1)) * f = 0 := by
      have hUp2 : UpOp p (UpOp p f) =
          PowerSeries.C a_p * UpOp p f - PowerSeries.C ((p : R) ^ (k - 1)) * f := by
        conv_lhs => rw [hUpf]
        rw [UpOp_sub, UpOp_C_mul, UpOp_C_mul, hUV]
      rw [hUp2]
      ring
    have hQ2 : UpOp p (UpOp p (VpOp p f)) - PowerSeries.C a_p * UpOp p (VpOp p f) +
        PowerSeries.C ((p : R) ^ (k - 1)) * VpOp p f = 0 := by
      rw [hUV, hUpf]
      ring
    refine ⟨hQ1, hQ2, ?_⟩
    intro α β hsum hprod
    rw [UpOp_sub, UpOp_C_mul, hUV, hUpf, ← hsum, ← hprod, map_add, map_mul]
    ring
  · intro a_p f hT
    have h := congrArg (PowerSeries.map (Int.castRingHom (ZMod p))) hT
    rw [map_HeckeTp p k hk, map_mul] at h
    have hC : PowerSeries.map (Int.castRingHom (ZMod p)) (PowerSeries.C a_p) =
        PowerSeries.C (a_p : ZMod p) := by
      ext n
      rw [PowerSeries.coeff_map, PowerSeries.coeff_C, PowerSeries.coeff_C]
      split_ifs <;> simp
    rw [hC] at h
    exact h

end OMA.P_mo_282761

theorem OMA.solution : type_of% @OMA.S_mo_282761.main :=
  ⟨OMA.P_mo_282761.part1_char_p_cartier,
   OMA.P_mo_282761.part2_padic_lift,
   OMA.P_mo_282761.part3_hecke_relation⟩
