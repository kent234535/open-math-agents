import OMAStatements.S_mo_453777
import Mathlib

/-!
# Proof for MathOverflow 453777: Prespeckerian but non-Speckerian ring `ℤ^ℕ`

Proves `OMA.S_mo_453777.main` by exhibiting `R = ℕ → ℤ`:
1. `Prespeckerian R`: any `R`-linear form on `R^ℕ` vanishing on all basis vectors `e_i`
   induces, at each coordinate `n : ℕ`, a `ℤ`-additive map `(ℕ → ℤ) →+ ℤ` vanishing on all `e_i`.
   By Specker's 2-adic and 3-adic divisibility argument (using `2^i * u_i + 3^i * v_i = 1`),
   any such map vanishes identically.
2. `¬ Speckerian R`: the diagonal `R`-linear form `v ↦ (n ↦ v n n)` evaluates to `1` at
   coordinate `m` on `e_m`, so it cannot equal `x.sum (fun i a => v i * a)` for any
   finitely supported `x : ℕ →₀ R`.
-/

open OMA.S_mo_453777

private lemma addHom_vanish_of_single (φ : (ℕ → ℤ) →+ ℤ)
    (hsingle : ∀ i : ℕ, φ (Pi.single i 1) = 0) (w : ℕ → ℤ) : φ w = 0 := by
  have hp_dvd : ∀ (p : ℕ) (_ : 2 ≤ p) (y : ℕ → ℤ),
      (∀ i : ℕ, (p : ℤ) ^ i ∣ y i) → φ y = 0 := by
    intro p hp y hy
    have hdvd_k : ∀ k : ℕ, (p : ℤ) ^ k ∣ φ y := by
      intro k
      let y₁ : ℕ → ℤ := fun i => if i < k then y i else 0
      let y₂ : ℕ → ℤ := fun i => if i < k then 0 else y i / (p : ℤ) ^ k
      have hy_split : y = y₁ + ((p : ℤ) ^ k) • y₂ := by
        ext i
        by_cases hi : i < k
        · simp [y₁, y₂, hi]
        · have hki : k ≤ i := Nat.le_of_not_lt hi
          have hd : (p : ℤ) ^ k ∣ y i := dvd_trans (pow_dvd_pow (p : ℤ) hki) (hy i)
          simp [y₁, y₂, hi, Int.mul_ediv_cancel' hd]
      have hy₁_eq : y₁ = ∑ i ∈ Finset.range k, (y i) • Pi.single i (1 : ℤ) := by
        ext j
        simp only [y₁, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        by_cases hj : j < k
        · simp [hj, Finset.mem_range]
        · simp only [hj, ↓reduceIte]
          symm
          apply Finset.sum_eq_zero
          intro i hi
          have hij : j ≠ i := ne_of_gt (lt_of_lt_of_le (Finset.mem_range.mp hi) (Nat.le_of_not_lt hj))
          simp [hij]
      have hφ_y₁ : φ y₁ = 0 := by
        rw [hy₁_eq, map_sum]
        apply Finset.sum_eq_zero
        intro i _
        rw [map_zsmul, hsingle i, smul_zero]
      rw [hy_split, map_add, hφ_y₁, zero_add, map_zsmul, smul_eq_mul]
      exact dvd_mul_right _ _
    by_contra hne
    let k : ℕ := (φ y).natAbs + 1
    have hdiv : ((p : ℤ) ^ k) ∣ φ y := hdvd_k k
    have hdiv_nat : p ^ k ∣ (φ y).natAbs := by
      have hnat := Int.natCast_dvd.mp hdiv
      simpa [Int.natAbs_pow] using hnat
    have hpos : 0 < (φ y).natAbs := Int.natAbs_pos.mpr hne
    have hle : p ^ k ≤ (φ y).natAbs := Nat.le_of_dvd hpos hdiv_nat
    have hlt : (φ y).natAbs < p ^ k := by
      have hk_lt : k < 2 ^ k := Nat.lt_two_pow_self
      have h2p : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp k
      have habs_lt : (φ y).natAbs < k := Nat.lt_succ_self _
      exact lt_of_lt_of_le (lt_trans habs_lt hk_lt) h2p
    exact not_le_of_gt hlt hle
  have hcop : ∀ i : ℕ, ∃ u v : ℤ, (2 : ℤ) ^ i * u + (3 : ℤ) ^ i * v = 1 := by
    intro i
    have h23 : Nat.Coprime (2 ^ i) (3 ^ i) := (by decide : Nat.Coprime 2 3).pow i i
    have h23' : IsCoprime ((2 : ℤ) ^ i) ((3 : ℤ) ^ i) :=
      Int.isCoprime_iff_nat_coprime.mpr (by simpa using h23)
    rcases h23' with ⟨u, v, huv⟩
    exact ⟨u, v, by linear_combination huv⟩
  choose u v huv using hcop
  let w₂ : ℕ → ℤ := fun i => (2 : ℤ) ^ i * u i * w i
  let w₃ : ℕ → ℤ := fun i => (3 : ℤ) ^ i * v i * w i
  have hw_split : w = w₂ + w₃ := by
    ext i
    simp only [w₂, w₃, Pi.add_apply]
    calc
      w i = ((2 : ℤ) ^ i * u i + (3 : ℤ) ^ i * v i) * w i := by rw [huv i, one_mul]
      _ = (2 : ℤ) ^ i * u i * w i + (3 : ℤ) ^ i * v i * w i := by ring
  have hw₂ : φ w₂ = 0 := hp_dvd 2 (by decide) w₂ (fun i => ⟨u i * w i, by simp [w₂, mul_assoc]⟩)
  have hw₃ : φ w₃ = 0 := hp_dvd 3 (by decide) w₃ (fun i => ⟨v i * w i, by simp [w₃, mul_assoc]⟩)
  rw [hw_split, map_add, hw₂, hw₃, add_zero]

private lemma helper (R : Type) [CommRing R] (iso : R ≃+* (ℕ → ℤ)) :
    Prespeckerian R ∧ ¬ Speckerian R := by
  constructor
  · intro μ hμ
    apply LinearMap.ext
    intro v
    apply iso.injective
    ext n
    simp only [LinearMap.zero_apply, map_zero, Pi.zero_apply]
    let sect : ℤ → R := fun z => iso.symm (Pi.single n z)
    let en : R := sect 1
    have hsect_add : ∀ a b : ℤ, sect (a + b) = sect a + sect b := fun a b => by
      simp [sect, Pi.single_add]
    let φ : (ℕ → ℤ) →+ ℤ :=
      { toFun := fun w => iso (μ (fun i => sect (w i))) n
        map_zero' := by
          rw [show (fun i : ℕ => sect ((0 : ℕ → ℤ) i)) = 0 from funext fun _ => by simp [sect]]
          simp
        map_add' := fun w₁ w₂ => by
          have hfun : (fun i => sect ((w₁ + w₂) i)) =
              (fun i => sect (w₁ i)) + (fun i => sect (w₂ i)) := by
            ext1 i
            exact hsect_add (w₁ i) (w₂ i)
          rw [hfun, map_add, map_add, Pi.add_apply] }
    have hφ_single : ∀ i : ℕ, φ (Pi.single i 1) = 0 := by
      intro i
      dsimp [φ]
      have hsmul : (fun j : ℕ => sect ((Pi.single i (1 : ℤ) : ℕ → ℤ) j)) =
          en • Pi.single i (1 : R) := by
        ext1 j
        by_cases hj : j = i
        · subst hj
          simp [en, sect]
        · simp [hj, sect]
      rw [hsmul, μ.map_smul, smul_eq_mul, hμ i, mul_zero, map_zero, Pi.zero_apply]
    have hφ_w : φ (fun i => iso (v i) n) = 0 :=
      addHom_vanish_of_single φ hφ_single (fun i => iso (v i) n)
    dsimp [φ] at hφ_w
    have hv_smul : (fun i : ℕ => sect (iso (v i) n)) = en • v := by
      ext1 i
      apply iso.injective
      ext k
      simp only [sect, en, Pi.smul_apply, smul_eq_mul, map_mul, RingEquiv.apply_symm_apply,
        Pi.mul_apply, Pi.single_apply]
      by_cases hk : k = n <;> simp [hk]
    rw [hv_smul, μ.map_smul, smul_eq_mul, map_mul] at hφ_w
    simpa [en, sect] using hφ_w
  · intro hsp
    let diag : (ℕ → R) →ₗ[R] R :=
      { toFun := fun v => iso.symm (fun n => iso (v n) n)
        map_add' := fun u v => by
          apply iso.injective
          ext n
          simp
        map_smul' := fun r v => by
          apply iso.injective
          ext n
          simp }
    rcases hsp diag with ⟨x, hx⟩
    obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset x.support
    let em : ℕ → R := Pi.single m 1
    have h1 := congrArg (fun r => iso r m) (hx em)
    have hsum : x.sum (fun i a => em i * a) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have him : i ≠ m := fun h => hm (h ▸ hi)
      simp [em, Pi.single_eq_of_ne him]
    have hdiag : iso (diag em) m = 1 := by
      simp [diag, em]
    rw [hsum, map_zero, Pi.zero_apply, hdiag] at h1
    exact one_ne_zero h1

theorem OMA.solution : type_of% @OMA.S_mo_453777.main :=
  ⟨ℕ → ℤ, inferInstance, helper (ℕ → ℤ) (RingEquiv.refl (ℕ → ℤ))⟩
