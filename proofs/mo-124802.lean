import OMAStatements.S_mo_124802
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Proof of the Decomposition Theorem for Principally Polarized Abelian Varieties in Positive Characteristic (MO 124802)

We prove `OMA.S_mo_124802.main` in six self-contained steps:
1. Multivariate Gauss's Lemma for square roots (`mvPoly_sq_int_imp_int`): if `P ∈ ℚ[t_0, ..., t_r]`
   has `P^2 ∈ ℤ[t_0, ..., t_r]`, then `P ∈ ℤ[t_0, ..., t_r]`.
2. Monomial collapse (`mvPoly_monomial_of_nonneg_int_eval_one`): a non-negative integer
   multivariate polynomial with `P(1, ..., 1) = 1` is a single monomial `∏ t_i^(d i)`.
3. Characteristic polynomial extraction (`charpoly_eq_from_riemann_roch`): evaluating Mumford's
   Riemann-Roch identity gives `charpoly(E_i) = X^(2g - 2 d i) * (X - 1)^(2 d i)`.
4. Cayley-Hamilton and Rosati-self-adjoint nilpotency vanishing (`idempotent_of_rosati_charpoly`):
   every `E_i` satisfies `E_i * E_i = E_i`.
5. Positive-definite Rosati norm identity (`orthogonal_of_rosati_idempotents`): `E_j * E_i = 0`
   for `i ≠ j`.
6. Lifting via faithfulness of `ρ` to orthogonal idempotents in `End(X)` and constructing the
   polarized product isomorphism `(X, L) ≃ (∏ X_i, ⊠ L_i)`.
-/

open Matrix MvPolynomial

namespace OMA.S_mo_124802

/-! ### Step 1: Multivariate Gauss's Lemma for Square Roots -/

private def vp (q n : ℕ) : ℕ :=
  if h : 1 < q ∧ 0 < n ∧ q ∣ n then 1 + vp q (n / q) else 0
termination_by n
decreasing_by
  exact Nat.div_lt_self h.2.1 h.1

private lemma vp_pow_dvd {q : ℕ} (hq : Nat.Prime q) :
    ∀ n : ℕ, 0 < n → q ^ vp q n ∣ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rw [vp]
    split_ifs with h
    · have hlt : n / q < n := Nat.div_lt_self hn hq.one_lt
      have hpos : 0 < n / q := Nat.div_pos (Nat.le_of_dvd hn h.2.2) hq.pos
      have hd := ih (n / q) hlt hpos
      rw [pow_add, pow_one]
      calc
        q * q ^ vp q (n / q) ∣ q * (n / q) := Nat.mul_dvd_mul_left q hd
        _ = n := Nat.mul_div_cancel' h.2.2
    · simp

private lemma not_dvd_div_vp {q : ℕ} (hq : Nat.Prime q) :
    ∀ n : ℕ, 0 < n → ¬ q ∣ (n / q ^ vp q n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rw [vp]
    split_ifs with h
    · have hlt : n / q < n := Nat.div_lt_self hn hq.one_lt
      have hpos : 0 < n / q := Nat.div_pos (Nat.le_of_dvd hn h.2.2) hq.pos
      have hih := ih (n / q) hlt hpos
      rw [pow_add, pow_one, ← Nat.div_div_eq_div_mul]
      exact hih
    · simp only [pow_zero, Nat.div_one]
      intro hd
      exact h ⟨hq.one_lt, hn, hd⟩

private lemma vp_pos_of_dvd {q n : ℕ} (hq : Nat.Prime q) (hn : 0 < n) (hd : q ∣ n) :
    0 < vp q n := by
  rw [vp, dif_pos ⟨hq.one_lt, hn, hd⟩]
  omega

private lemma rat_mul_nat_is_int {a : ℚ} {m : ℕ} (h : a.den ∣ m) :
    ∃ z : ℤ, (m : ℚ) * a = (z : ℚ) := by
  rcases h with ⟨k, hk⟩
  refine ⟨(k : ℤ) * a.num, ?_⟩
  have hden : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
  calc
    (m : ℚ) * a = ((a.den * k : ℕ) : ℚ) * ((a.num : ℚ) / (a.den : ℚ)) := by
      rw [hk, Rat.num_div_den]
    _ = (k : ℚ) * (a.num : ℚ) := by
      rw [Nat.cast_mul]
      field_simp [hden]
    _ = (((k : ℤ) * a.num : ℤ) : ℚ) := by push_cast; ring

private def lexLt {r : ℕ} (a b : Fin (r + 1) →₀ ℕ) : Prop :=
  ∃ i : Fin (r + 1), (∀ j : Fin (r + 1), j < i → a j = b j) ∧ a i < b i

private lemma lexLt_irrefl {r : ℕ} (a : Fin (r + 1) →₀ ℕ) : ¬ lexLt a a := by
  rintro ⟨i, _, hi⟩
  exact Nat.lt_irrefl _ hi

private lemma lexLt_trans {r : ℕ} {a b c : Fin (r + 1) →₀ ℕ}
    (hab : lexLt a b) (hbc : lexLt b c) : lexLt a c := by
  rcases hab with ⟨i, hi_eq, hi_lt⟩
  rcases hbc with ⟨j, hj_eq, hj_lt⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · refine ⟨i, ?_, ?_⟩
    · intro k hki
      rw [hi_eq k hki, hj_eq k (lt_trans hki hij)]
    · rw [← hj_eq i hij]; exact hi_lt
  · refine ⟨i, ?_, lt_trans hi_lt hj_lt⟩
    intro k hki
    rw [hi_eq k hki, hj_eq k hki]
  · refine ⟨j, ?_, ?_⟩
    · intro k hkj
      rw [hi_eq k (lt_trans hkj hji), hj_eq k hkj]
    · rw [hi_eq j hji]; exact hj_lt

private lemma lexLt_trichotomy {r : ℕ} (a b : Fin (r + 1) →₀ ℕ) :
    lexLt a b ∨ a = b ∨ lexLt b a := by
  by_cases hab : a = b
  · exact Or.inr (Or.inl hab)
  · have hex : ∃ i : Fin (r + 1), a i ≠ b i := by
      by_contra hall
      apply hab
      ext i
      by_contra hne
      exact hall ⟨i, hne⟩
    let S : Finset (Fin (r + 1)) := Finset.univ.filter (fun i => a i ≠ b i)
    have hSne : S.Nonempty := by
      rcases hex with ⟨i, hi⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let i₀ : Fin (r + 1) := S.min' hSne
    have hi₀_mem : i₀ ∈ S := Finset.min'_mem S hSne
    have hi₀_ne : a i₀ ≠ b i₀ := (Finset.mem_filter.mp hi₀_mem).2
    have hlt_eq : ∀ j : Fin (r + 1), j < i₀ → a j = b j := by
      intro j hj
      by_contra hne
      have hj_mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
      have hle : i₀ ≤ j := Finset.min'_le S j hj_mem
      exact not_lt_of_ge hle hj
    rcases lt_or_gt_of_ne hi₀_ne with hlt | hgt
    · exact Or.inl ⟨i₀, hlt_eq, hlt⟩
    · exact Or.inr (Or.inr ⟨i₀, fun j hj => (hlt_eq j hj).symm, hgt⟩)

private lemma lexLt_add_right {r : ℕ} {a b : Fin (r + 1) →₀ ℕ} (c : Fin (r + 1) →₀ ℕ)
    (h : lexLt a b) : lexLt (a + c) (b + c) := by
  rcases h with ⟨i, hi_eq, hi_lt⟩
  refine ⟨i, ?_, ?_⟩
  · intro j hj
    simp [Finsupp.add_apply, hi_eq j hj]
  · simp only [Finsupp.add_apply]
    omega

private lemma exists_lex_max {r : ℕ} (S : Finset (Fin (r + 1) →₀ ℕ)) (hne : S.Nonempty) :
    ∃ m ∈ S, ∀ d ∈ S, d = m ∨ lexLt d m := by
  induction S using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hne).elim
  | @insert a s has ih =>
    by_cases hs : s.Nonempty
    · rcases ih hs with ⟨m, hm_mem, hm_max⟩
      rcases lexLt_trichotomy a m with hlt | rfl | hgt
      · refine ⟨m, Finset.mem_insert_of_mem hm_mem, ?_⟩
        intro d hd
        rcases Finset.mem_insert.mp hd with rfl | hds
        · exact Or.inr hlt
        · exact hm_max d hds
      · refine ⟨a, Finset.mem_insert_self a s, ?_⟩
        intro d hd
        rcases Finset.mem_insert.mp hd with rfl | hds
        · exact Or.inl rfl
        · exact hm_max d hds
      · refine ⟨a, Finset.mem_insert_self a s, ?_⟩
        intro d hd
        rcases Finset.mem_insert.mp hd with rfl | hds
        · exact Or.inl rfl
        · rcases hm_max d hds with rfl | hdm
          · exact Or.inr hgt
          · exact Or.inr (lexLt_trans hdm hgt)
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      refine ⟨a, Finset.mem_singleton_self a, ?_⟩
      intro d hd
      exact Or.inl (Finset.mem_singleton.mp hd)

private lemma mvPoly_sq_eq_zero_of_prime {r q : ℕ} (hq : Nat.Prime q)
    (f : MvPolynomial (Fin (r + 1)) (ZMod q)) (h : f ^ 2 = 0) : f = 0 := by
  by_contra hne
  have hsupp_ne : f.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    apply hne
    ext d
    have hd : d ∉ f.support := by rw [hemp]; simp
    exact MvPolynomial.notMem_support_iff.mp hd
  rcases exists_lex_max f.support hsupp_ne with ⟨m, hm_supp, hm_max⟩
  have hcoeff0 : (f * f).coeff (m + m) = 0 := by
    have hmul : f * f = 0 := by simpa [sq] using h
    rw [hmul, MvPolynomial.coeff_zero]
  rw [MvPolynomial.coeff_mul] at hcoeff0
  have hsingle :
      ∑ x ∈ Finset.antidiagonal (m + m), f.coeff x.1 * f.coeff x.2 =
      f.coeff m * f.coeff m := by
    have hmem : (m, m) ∈ Finset.antidiagonal (m + m) := Finset.mem_antidiagonal.mpr rfl
    rw [← Finset.add_sum_erase _ _ hmem]
    have hrest : ∑ x ∈ (Finset.antidiagonal (m + m)).erase (m, m), f.coeff x.1 * f.coeff x.2 = 0 := by
      refine Finset.sum_eq_zero ?_
      intro x hx
      rcases Finset.mem_erase.mp hx with ⟨hne_pair, hanti⟩
      have hsum : x.1 + x.2 = m + m := Finset.mem_antidiagonal.mp hanti
      by_cases hx1 : x.1 ∈ f.support
      · by_cases hx2 : x.2 ∈ f.support
        · rcases hm_max x.1 hx1 with h1 | h1
          · rcases hm_max x.2 hx2 with h2 | h2
            · exfalso
              exact hne_pair (Prod.ext h1 h2)
            · exfalso
              have hlt : lexLt (x.1 + x.2) (m + m) := by
                rw [h1, add_comm m x.2, add_comm m m]
                exact lexLt_add_right m h2
              rw [hsum] at hlt
              exact lexLt_irrefl (m + m) hlt
          · rcases hm_max x.2 hx2 with h2 | h2
            · exfalso
              have hlt : lexLt (x.1 + x.2) (m + m) := by
                rw [h2]
                exact lexLt_add_right m h1
              rw [hsum] at hlt
              exact lexLt_irrefl (m + m) hlt
            · exfalso
              have hlt1 : lexLt (x.1 + x.2) (m + x.2) := lexLt_add_right x.2 h1
              have hlt2 : lexLt (m + x.2) (m + m) := by
                rw [add_comm m x.2, add_comm m m]
                exact lexLt_add_right m h2
              have hlt := lexLt_trans hlt1 hlt2
              rw [hsum] at hlt
              exact lexLt_irrefl (m + m) hlt
        · rw [MvPolynomial.notMem_support_iff.mp hx2, mul_zero]
      · rw [MvPolynomial.notMem_support_iff.mp hx1, zero_mul]
    rw [hrest, add_zero]
  rw [hsingle] at hcoeff0
  have hm_ne : f.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm_supp
  have : NeZero q := ⟨hq.ne_zero⟩
  have hcast_mul : (((f.coeff m).val * (f.coeff m).val : ℕ) : ZMod q) = 0 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
    exact hcoeff0
  have hdvd : q ∣ (f.coeff m).val * (f.coeff m).val :=
    (ZMod.natCast_eq_zero_iff _ q).mp hcast_mul
  have hdvd_val : q ∣ (f.coeff m).val := by
    rcases hq.dvd_mul.mp hdvd with h1 | h1 <;> exact h1
  have hm_zero : f.coeff m = 0 := by
    rw [← ZMod.natCast_zmod_val (f.coeff m)]
    exact (ZMod.natCast_eq_zero_iff _ q).mpr hdvd_val
  exact hm_ne hm_zero

private lemma mvPoly_sq_int_imp_int {r : ℕ}
    (P : MvPolynomial (Fin (r + 1)) ℚ) (Q : MvPolynomial (Fin (r + 1)) ℤ)
    (hsq : P ^ 2 = MvPolynomial.map (Int.castRingHom ℚ) Q) :
    ∀ d : Fin (r + 1) →₀ ℕ, ∃ z : ℤ, P.coeff d = (z : ℚ) := by
  intro d₀
  by_contra hnot
  have hden_ne_one : (P.coeff d₀).den ≠ 1 := by
    intro h1
    apply hnot
    refine ⟨(P.coeff d₀).num, ?_⟩
    have := (Rat.num_div_den (P.coeff d₀)).symm
    rw [h1, Nat.cast_one, div_one] at this
    exact this
  rcases Nat.exists_prime_and_dvd hden_ne_one with ⟨q, hq, hqdvd⟩
  have hd₀_supp : d₀ ∈ P.support := by
    rw [MvPolynomial.mem_support_iff]
    intro h0
    rw [h0] at hden_ne_one
    exact hden_ne_one rfl
  let k : ℕ := P.support.sup (fun d => vp q (P.coeff d).den)
  have hk_pos : 0 < k := by
    have h1 : 0 < vp q (P.coeff d₀).den :=
      vp_pos_of_dvd hq (Nat.pos_of_ne_zero (P.coeff d₀).den_nz) hqdvd
    have h2 : vp q (P.coeff d₀).den ≤ k := Finset.le_sup (f := fun d => vp q (P.coeff d).den) hd₀_supp
    omega
  have hex_max : ∃ d₁ ∈ P.support, vp q (P.coeff d₁).den = k := by
    have hne : P.support.Nonempty := ⟨d₀, hd₀_supp⟩
    rcases Finset.exists_mem_eq_sup P.support hne (fun d => vp q (P.coeff d).den) with ⟨d₁, hd₁, heq⟩
    exact ⟨d₁, hd₁, heq.symm⟩
  rcases hex_max with ⟨d₁, hd₁_supp, hd₁_vp⟩
  let M₀ : ℕ := ∏ d ∈ P.support, ((P.coeff d).den / q ^ vp q (P.coeff d).den)
  have hq_not_dvd_M₀ : ¬ q ∣ M₀ := by
    intro hd
    have hprime : Prime q := hq.prime
    rcases (hprime.dvd_finsetProd_iff _).mp hd with ⟨d, _, hdd⟩
    exact not_dvd_div_vp hq (P.coeff d).den (Nat.pos_of_ne_zero (P.coeff d).den_nz) hdd
  let M : ℕ := q ^ k * M₀
  have hM_dvd : ∀ d : Fin (r + 1) →₀ ℕ, (P.coeff d).den ∣ M := by
    intro d
    by_cases hd : d ∈ P.support
    · have hle : vp q (P.coeff d).den ≤ k :=
        Finset.le_sup (f := fun d => vp q (P.coeff d).den) hd
      have h1 : q ^ vp q (P.coeff d).den ∣ q ^ k := Nat.pow_dvd_pow q hle
      have h2 : (P.coeff d).den / q ^ vp q (P.coeff d).den ∣ M₀ :=
        Finset.dvd_prod_of_mem (fun d => (P.coeff d).den / q ^ vp q (P.coeff d).den) hd
      have h3 : q ^ vp q (P.coeff d).den * ((P.coeff d).den / q ^ vp q (P.coeff d).den) =
          (P.coeff d).den :=
        Nat.mul_div_cancel' (vp_pow_dvd hq (P.coeff d).den (Nat.pos_of_ne_zero (P.coeff d).den_nz))
      rw [← h3]
      exact mul_dvd_mul h1 h2
    · have h0 : P.coeff d = 0 := MvPolynomial.notMem_support_iff.mp hd
      rw [h0]
      exact one_dvd M
  have hex_int : ∀ d : Fin (r + 1) →₀ ℕ, ∃ z : ℤ, (M : ℚ) * P.coeff d = (z : ℚ) :=
    fun d => rat_mul_nat_is_int (hM_dvd d)
  let R : MvPolynomial (Fin (r + 1)) ℤ :=
    ∑ d ∈ P.support, MvPolynomial.monomial d (Classical.choose (hex_int d))
  have hR_coeff : ∀ d : Fin (r + 1) →₀ ℕ, ((R.coeff d : ℤ) : ℚ) = (M : ℚ) * P.coeff d := by
    intro d
    have hcoeff : R.coeff d =
        if d ∈ P.support then Classical.choose (hex_int d) else 0 := by
      simp [R, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [hcoeff]
    split_ifs with hd
    · exact (Classical.choose_spec (hex_int d)).symm
    · have h0 : P.coeff d = 0 := MvPolynomial.notMem_support_iff.mp hd
      simp [h0]
  have hmapR : MvPolynomial.map (Int.castRingHom ℚ) R = MvPolynomial.C (M : ℚ) * P := by
    ext d
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul]
    exact hR_coeff d
  have hR_sq : R ^ 2 = MvPolynomial.C ((M : ℤ) ^ 2) * Q := by
    apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [map_pow, hmapR, mul_pow, ← map_pow, hsq, map_mul, MvPolynomial.map_C]
    simp [map_pow]
  have hq_dvd_R_sq : ∀ d : Fin (r + 1) →₀ ℕ, (q : ℤ) ∣ (R ^ 2).coeff d := by
    intro d
    rw [hR_sq, MvPolynomial.coeff_C_mul]
    have hq_dvd_M : (q : ℤ) ∣ (M : ℤ) := by
      have : q ∣ M := by
        refine dvd_mul_of_dvd_left ?_ M₀
        exact dvd_pow_self q (Nat.ne_of_gt hk_pos)
      exact Int.natCast_dvd_natCast.mpr this
    exact dvd_mul_of_dvd_left (dvd_pow hq_dvd_M (by decide)) (Q.coeff d)
  let Rbar : MvPolynomial (Fin (r + 1)) (ZMod q) :=
    MvPolynomial.map (Int.castRingHom (ZMod q)) R
  have hRbar_sq : Rbar ^ 2 = 0 := by
    ext d
    rw [← map_pow, MvPolynomial.coeff_map, MvPolynomial.coeff_zero]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr (hq_dvd_R_sq d)
  have hRbar_zero : Rbar = 0 := mvPoly_sq_eq_zero_of_prime hq Rbar hRbar_sq
  have hq_dvd_Rd₁ : (q : ℤ) ∣ R.coeff d₁ := by
    have h0 : Rbar.coeff d₁ = 0 := by rw [hRbar_zero, MvPolynomial.coeff_zero]
    rw [MvPolynomial.coeff_map] at h0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp h0
  have hrel : R.coeff d₁ * ((P.coeff d₁).den : ℤ) = (M : ℤ) * (P.coeff d₁).num := by
    have h1 := hR_coeff d₁
    have h2 : ((R.coeff d₁ : ℤ) : ℚ) * ((P.coeff d₁).den : ℚ) =
        (M : ℚ) * ((P.coeff d₁).num : ℚ) := by
      rw [h1, mul_assoc, Rat.mul_den_eq_num]
    exact_mod_cast h2
  have hqk_dvd_den : q ^ k ∣ (P.coeff d₁).den := by
    rw [← hd₁_vp]
    exact vp_pow_dvd hq (P.coeff d₁).den (Nat.pos_of_ne_zero (P.coeff d₁).den_nz)
  let den_rem : ℕ := (P.coeff d₁).den / q ^ k
  have hden_eq : (P.coeff d₁).den = q ^ k * den_rem :=
    (Nat.mul_div_cancel' hqk_dvd_den).symm
  have hrel2 : R.coeff d₁ * (den_rem : ℤ) = (M₀ : ℤ) * (P.coeff d₁).num := by
    have hqk_ne : ((q ^ k : ℕ) : ℤ) ≠ 0 :=
      Int.natCast_ne_zero.mpr (pow_ne_zero k hq.ne_zero)
    apply mul_left_cancel₀ hqk_ne
    calc
      ((q ^ k : ℕ) : ℤ) * (R.coeff d₁ * (den_rem : ℤ))
          = R.coeff d₁ * ((q ^ k * den_rem : ℕ) : ℤ) := by push_cast; ring
      _ = R.coeff d₁ * ((P.coeff d₁).den : ℤ) := by rw [← hden_eq]
      _ = (M : ℤ) * (P.coeff d₁).num := hrel
      _ = ((q ^ k : ℕ) : ℤ) * ((M₀ : ℤ) * (P.coeff d₁).num) := by
          simp only [M]; push_cast; ring
  have hq_dvd_rhs : (q : ℤ) ∣ (M₀ : ℤ) * (P.coeff d₁).num := by
    rw [← hrel2]
    exact dvd_mul_of_dvd_left hq_dvd_Rd₁ (den_rem : ℤ)
  have hq_dvd_nat : q ∣ M₀ * (P.coeff d₁).num.natAbs := by
    have h1 : q ∣ ((M₀ : ℤ) * (P.coeff d₁).num).natAbs :=
      Int.natCast_dvd.mp hq_dvd_rhs
    simpa [Int.natAbs_mul] using h1
  rcases hq.dvd_mul.mp hq_dvd_nat with hqM₀ | hqnum
  · exact hq_not_dvd_M₀ hqM₀
  · have hq_dvd_den₁ : q ∣ (P.coeff d₁).den := by
      have : q ∣ q ^ k := dvd_pow_self q (Nat.ne_of_gt hk_pos)
      exact dvd_trans this hqk_dvd_den
    have hcop : Nat.Coprime (P.coeff d₁).num.natAbs (P.coeff d₁).den := (P.coeff d₁).reduced
    have hq_dvd_one : q ∣ 1 := by
      rw [← hcop.gcd_eq_one]
      exact Nat.dvd_gcd hqnum hq_dvd_den₁
    exact hq.not_dvd_one hq_dvd_one

/-! ### Step 2: Monomial Collapse for Non-Negative Integer Polynomials -/

private lemma mvPoly_monomial_of_nonneg_int_eval_one {r : ℕ}
    (P : MvPolynomial (Fin (r + 1)) ℚ)
    (h_int : ∀ d : Fin (r + 1) →₀ ℕ, ∃ z : ℤ, P.coeff d = (z : ℚ))
    (h_nonneg : ∀ d : Fin (r + 1) →₀ ℕ, 0 ≤ P.coeff d)
    (h_eval : MvPolynomial.eval (fun _ => (1 : ℚ)) P = 1) :
    ∃ d : Fin (r + 1) →₀ ℕ, d ∈ P.support ∧ P = MvPolynomial.monomial d 1 := by
  have hex_nat : ∀ d : Fin (r + 1) →₀ ℕ, ∃ n : ℕ, P.coeff d = (n : ℚ) := by
    intro d
    rcases h_int d with ⟨z, hz⟩
    have hz_nn : 0 ≤ z := by
      have h0 : (0 : ℚ) ≤ (z : ℚ) := hz ▸ h_nonneg d
      exact_mod_cast h0
    refine ⟨z.toNat, ?_⟩
    rw [hz]
    have : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg hz_nn
    exact_mod_cast this.symm
  let n : (Fin (r + 1) →₀ ℕ) → ℕ := fun d => Classical.choose (hex_nat d)
  have hn_eq : ∀ d, P.coeff d = (n d : ℚ) := fun d => Classical.choose_spec (hex_nat d)
  have hsum_q : (∑ d ∈ P.support, (n d : ℚ)) = 1 := by
    rw [← h_eval, MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl ?_
    intro d _
    simp [hn_eq d]
  have hsum_nat : ∑ d ∈ P.support, n d = 1 := by
    have : ((∑ d ∈ P.support, n d : ℕ) : ℚ) = (1 : ℚ) := by
      push_cast
      exact hsum_q
    exact_mod_cast this
  have hn_pos : ∀ d ∈ P.support, 1 ≤ n d := by
    intro d hd
    have hne : P.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    rw [hn_eq d] at hne
    have : n d ≠ 0 := by
      intro h0
      apply hne
      simp [h0]
    omega
  have hcard_le : P.support.card ≤ 1 := by
    calc
      P.support.card = ∑ _d ∈ P.support, 1 := by simp
      _ ≤ ∑ d ∈ P.support, n d := Finset.sum_le_sum (fun d hd => hn_pos d hd)
      _ = 1 := hsum_nat
  have hne : P.support.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp] at hsum_nat
    simp at hsum_nat
  have hcard_eq : P.support.card = 1 := le_antisymm hcard_le (Finset.one_le_card.mpr hne)
  rcases Finset.card_eq_one.mp hcard_eq with ⟨d, hd_eq⟩
  have hd_mem : d ∈ P.support := by rw [hd_eq]; exact Finset.mem_singleton_self d
  have hnd : n d = 1 := by
    rw [hd_eq, Finset.sum_singleton] at hsum_nat
    exact hsum_nat
  refine ⟨d, hd_mem, ?_⟩
  ext e
  rw [MvPolynomial.coeff_monomial]
  by_cases he : d = e
  · subst he
    rw [if_pos rfl, hn_eq d, hnd, Nat.cast_one]
  · rw [if_neg he]
    have he_not : e ∉ P.support := by
      rw [hd_eq, Finset.mem_singleton]
      exact Ne.symm he
    exact MvPolynomial.notMem_support_iff.mp he_not

/-! ### Step 3: Characteristic Polynomial Extraction -/

private lemma sum_endElem_eq_one {p g r : ℕ} {X XDual : Type}
    [AddCommGroup X] [AddCommGroup XDual] (D : PPAVDecomposition p g r X XDual) :
    ∑ i : Fin (r + 1), D.endElem i = 1 := by
  apply Subtype.ext
  ext x
  rw [AddSubmonoidClass.coe_finsetSum, Subring.coe_one]
  have hsum_apply : ∀ (s : Finset (Fin (r + 1))),
      (∑ i ∈ s, (D.endElem i : AddMonoid.End X)) x =
      ∑ i ∈ s, (D.endElem i : AddMonoid.End X) x := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.sum_insert has, Finset.sum_insert has]
      change ((D.endElem a : AddMonoid.End X) x) +
        (∑ i ∈ s, (D.endElem i : AddMonoid.End X)) x = _
      rw [ih]
  rw [hsum_apply]
  change (∑ i : Fin (r + 1), D.phiL.symm (D.phiN i x)) = x
  rw [← map_sum, D.phi_sum, D.phiL.symm_apply_apply]

private lemma sum_matQ_eq_one {p g r : ℕ} {X XDual : Type}
    [AddCommGroup X] [AddCommGroup XDual] (D : PPAVDecomposition p g r X XDual) :
    ∑ i : Fin (r + 1), (D.rho (D.endElem i)).map (Int.cast : ℤ → ℚ) = 1 := by
  have h1 : ∑ i : Fin (r + 1), D.rho (D.endElem i) = 1 := by
    rw [← map_sum, sum_endElem_eq_one D, map_one]
  calc
    ∑ i : Fin (r + 1), (D.rho (D.endElem i)).map (Int.cast : ℤ → ℚ)
        = (∑ i : Fin (r + 1), D.rho (D.endElem i)).map (Int.cast : ℤ → ℚ) := by
            ext a b
            simp [Matrix.sum_apply]
    _ = (1 : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ).map (Int.cast : ℤ → ℚ) := by rw [h1]
    _ = 1 := by
            ext a b
            by_cases hab : a = b <;> simp [Matrix.one_apply, hab]

private lemma det_one_add_sub_one_smul {p g r : ℕ} {X XDual : Type}
    [AddCommGroup X] [AddCommGroup XDual] (D : PPAVDecomposition p g r X XDual)
    (d : Fin (r + 1) →₀ ℕ) (hP : D.P = MvPolynomial.monomial d 1)
    (i : Fin (r + 1)) (t : ℚ) :
    (1 + (t - 1) • ((D.rho (D.endElem i)).map (Int.cast : ℤ → ℚ))).det = t ^ (2 * d i) := by
  let f : Fin (r + 1) → ℚ := fun j => if j = i then t else 1
  have heval_rr := congrArg (MvPolynomial.eval f) D.riemann_roch
  have hlhs : MvPolynomial.eval f (D.P ^ 2) = t ^ (2 * d i) := by
    rw [map_pow, hP, MvPolynomial.eval_monomial, one_mul]
    have hprod : (d.prod fun j k => f j ^ k) = t ^ d i := by
      rw [Finsupp.prod]
      by_cases hi : i ∈ d.support
      · rw [← Finset.mul_prod_erase d.support (fun j => f j ^ d j) hi]
        have hrest : ∏ j ∈ d.support.erase i, f j ^ d j = 1 := by
          refine Finset.prod_eq_one ?_
          intro j hj
          have hne : j ≠ i := (Finset.mem_erase.mp hj).1
          simp [f, hne]
        rw [hrest, mul_one]
        simp [f]
      · have hdi : d i = 0 := Finsupp.notMem_support_iff.mp hi
        rw [hdi, pow_zero]
        refine Finset.prod_eq_one ?_
        intro j hj
        have hne : j ≠ i := by
          intro hji
          exact hi (hji ▸ hj)
        simp [f, hne]
    rw [hprod, ← pow_mul, mul_comm (d i) 2]
  have hrhs :
      MvPolynomial.eval f
        (∑ j : Fin (r + 1),
          (MvPolynomial.X j : MvPolynomial (Fin (r + 1)) ℚ) •
            (D.rho (D.endElem j)).map (Int.cast : ℤ → MvPolynomial (Fin (r + 1)) ℚ)).det =
      (1 + (t - 1) • ((D.rho (D.endElem i)).map (Int.cast : ℤ → ℚ))).det := by
    rw [RingHom.map_det]
    congr 1
    ext a b
    have hsum := sum_matQ_eq_one D
    have hsum_ab : ∑ j : Fin (r + 1), ((D.rho (D.endElem j)).map (Int.cast : ℤ → ℚ)) a b =
        (1 : Matrix (Fin (2 * g)) (Fin (2 * g)) ℚ) a b := by
      have := congrArg (fun M => M a b) hsum
      simpa [Matrix.sum_apply] using this
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, map_sum, map_mul, MvPolynomial.eval_X, map_intCast, Matrix.add_apply]
    have hsplit :
        ∑ j : Fin (r + 1), f j * ((D.rho (D.endElem j)) a b : ℚ) =
        (∑ j : Fin (r + 1), ((D.rho (D.endElem j)) a b : ℚ)) +
          (t - 1) * ((D.rho (D.endElem i)) a b : ℚ) := by
      have hterm : ∀ j : Fin (r + 1),
          f j * ((D.rho (D.endElem j)) a b : ℚ) =
          ((D.rho (D.endElem j)) a b : ℚ) +
            (if j = i then (t - 1) * ((D.rho (D.endElem i)) a b : ℚ) else 0) := by
        intro j
        by_cases hji : j = i
        · subst hji; simp [f]; ring
        · simp [f, hji]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ i)]
    rw [hsplit]
    simpa [Matrix.map_apply] using congrArg (· + (t - 1) * ((D.rho (D.endElem i)) a b : ℚ)) hsum_ab
  rw [hlhs] at heval_rr
  exact hrhs.symm.trans heval_rr.symm

private lemma eval_charpoly_eq_det {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (q : ℚ) :
    A.charpoly.eval q = (q • (1 : Matrix (Fin n) (Fin n) ℚ) - A).det := by
  change (Polynomial.evalRingHom q) A.charmatrix.det = _
  rw [RingHom.map_det]
  congr 1
  ext a b
  by_cases hab : a = b <;> simp [Matrix.charmatrix, Matrix.scalar_apply, hab]

private lemma charpoly_eq_from_riemann_roch {p g r : ℕ} {X XDual : Type}
    [AddCommGroup X] [AddCommGroup XDual] (D : PPAVDecomposition p g r X XDual)
    (d : Fin (r + 1) →₀ ℕ) (hP : D.P = MvPolynomial.monomial d 1)
    (hsum_d : ∑ i : Fin (r + 1), d i = g) (i : Fin (r + 1)) :
    ((D.rho (D.endElem i)).map (Int.cast : ℤ → ℚ)).charpoly =
      Polynomial.X ^ (2 * g - 2 * d i) * (Polynomial.X - 1 : Polynomial ℚ) ^ (2 * d i) := by
  let A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℚ :=
    (D.rho (D.endElem i)).map (Int.cast : ℤ → ℚ)
  let rhs : Polynomial ℚ :=
    Polynomial.X ^ (2 * g - 2 * d i) * (Polynomial.X - 1 : Polynomial ℚ) ^ (2 * d i)
  have hdi_le : d i ≤ g := by
    rw [← hsum_d]
    exact Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) (Finset.mem_univ i)
  have heval_eq : ∀ q : ℚ, q ≠ 0 → A.charpoly.eval q = rhs.eval q := by
    intro q hq
    rw [eval_charpoly_eq_det]
    have hdet := det_one_add_sub_one_smul D d hP i (1 - q⁻¹)
    have hmat : 1 + ((1 - q⁻¹) - 1) • A = q⁻¹ • (q • (1 : Matrix (Fin (2 * g)) (Fin (2 * g)) ℚ) - A) := by
      ext a b
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      field_simp [hq]
      ring
    rw [hmat, Matrix.det_smul, Fintype.card_fin] at hdet
    have hmul : q ^ (2 * g) * ((q⁻¹) ^ (2 * g) * (q • (1 : Matrix (Fin (2 * g)) (Fin (2 * g)) ℚ) - A).det) =
        q ^ (2 * g) * (1 - q⁻¹) ^ (2 * d i) := congrArg (q ^ (2 * g) * ·) hdet
    have hlhs : q ^ (2 * g) * ((q⁻¹) ^ (2 * g) * (q • (1 : Matrix (Fin (2 * g)) (Fin (2 * g)) ℚ) - A).det) =
        (q • (1 : Matrix (Fin (2 * g)) (Fin (2 * g)) ℚ) - A).det := by
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hq, one_pow, one_mul]
    have hrhs_eq : q ^ (2 * g) * (1 - q⁻¹) ^ (2 * d i) = rhs.eval q := by
      have hsplit : 2 * g = (2 * g - 2 * d i) + 2 * d i := by omega
      rw [hsplit, pow_add, mul_assoc, ← mul_pow]
      have hq1 : q * (1 - q⁻¹) = q - 1 := by field_simp [hq]
      rw [hq1]
      simp [rhs]
    rw [hlhs, hrhs_eq] at hmul
    exact hmul
  have hdiff : A.charpoly - rhs = 0 := by
    by_contra hne
    let N : ℕ := (A.charpoly - rhs).roots.card + 1
    let S : Finset ℚ := (Finset.range N).image (fun n : ℕ => ((n + 1 : ℕ) : ℚ))
    have hS_card : S.card = N := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_range N
      · intro a b hab
        dsimp only at hab
        have hnat : a + 1 = b + 1 := by exact_mod_cast hab
        omega
    have hS_sub : S.val ⊆ (A.charpoly - rhs).roots := by
      intro q hq
      have hq' : q ∈ S := hq
      rcases Finset.mem_image.mp hq' with ⟨n, _, rfl⟩
      have hq_ne : (((n + 1 : ℕ) : ℚ)) ≠ 0 := by positivity
      rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def, Polynomial.eval_sub,
        heval_eq _ hq_ne, sub_self]
    have hle : S.card ≤ (A.charpoly - rhs).roots.card := by
      have hsub : S ⊆ (A.charpoly - rhs).roots.toFinset := by
        intro q hq
        exact Multiset.mem_toFinset.mpr (hS_sub hq)
      exact le_trans (Finset.card_le_card hsub) (Multiset.toFinset_card_le _)
    omega
  exact sub_eq_zero.mp hdiff

/-! ### Step 4: Cayley-Hamilton and Rosati-Self-Adjoint Nilpotency Vanishing -/

private def qform {n : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (v : Fin n → ℚ) : ℚ :=
  ∑ a : Fin n, ∑ b : Fin n, v a * G a b * v b

private lemma qform_nonneg {n : ℕ} (G : Matrix (Fin n) (Fin n) ℚ)
    (hpos : ∀ v : Fin n → ℚ, v ≠ 0 → 0 < qform G v) (v : Fin n → ℚ) :
    0 ≤ qform G v := by
  by_cases hv : v = 0
  · subst hv; simp [qform]
  · exact le_of_lt (hpos v hv)

private lemma eq_zero_of_qform_eq_zero {n : ℕ} (G : Matrix (Fin n) (Fin n) ℚ)
    (hpos : ∀ v : Fin n → ℚ, v ≠ 0 → 0 < qform G v) {v : Fin n → ℚ}
    (h0 : qform G v = 0) : v = 0 := by
  by_contra hv
  exact ne_of_gt (hpos v hv) h0

private lemma qform_eq_dotProduct {n : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (v : Fin n → ℚ) :
    qform G v = dotProduct v (G *ᵥ v) := by
  simp only [qform, dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl ?_
  intro a _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro b _
  ring

private lemma qform_mulVec {n : ℕ} (G B : Matrix (Fin n) (Fin n) ℚ)
    (hsym : G * B = Bᵀ * G) (v : Fin n → ℚ) :
    qform G (B *ᵥ v) = ∑ a : Fin n, ∑ b : Fin n, v a * (G * (B * B)) a b * v b := by
  calc
    qform G (B *ᵥ v) = dotProduct (B *ᵥ v) (G *ᵥ (B *ᵥ v)) := qform_eq_dotProduct G (B *ᵥ v)
    _ = dotProduct (v ᵥ* Bᵀ) (G *ᵥ (B *ᵥ v)) := by rw [Matrix.vecMul_transpose]
    _ = dotProduct v (Bᵀ *ᵥ (G *ᵥ (B *ᵥ v))) := (Matrix.dotProduct_mulVec v Bᵀ (G *ᵥ (B *ᵥ v))).symm
    _ = dotProduct v ((Bᵀ * G * B) *ᵥ v) := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = dotProduct v ((G * (B * B)) *ᵥ v) := by rw [← hsym, Matrix.mul_assoc]
    _ = qform (G * (B * B)) v := (qform_eq_dotProduct (G * (B * B)) v).symm
    _ = ∑ a : Fin n, ∑ b : Fin n, v a * (G * (B * B)) a b * v b := rfl

private lemma rosati_symm_pow {n : ℕ} (G B : Matrix (Fin n) (Fin n) ℚ)
    (hsym : G * B = Bᵀ * G) : ∀ k : ℕ, G * B ^ k = (B ^ k)ᵀ * G := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      G * B ^ (k + 1) = G * (B ^ k * B) := by rw [pow_succ]
      _ = (G * B ^ k) * B := by rw [Matrix.mul_assoc]
      _ = (B ^ k)ᵀ * G * B := by rw [ih]
      _ = (B ^ k)ᵀ * (G * B) := by rw [Matrix.mul_assoc]
      _ = (B ^ k)ᵀ * (Bᵀ * G) := by rw [hsym]
      _ = ((B ^ k)ᵀ * Bᵀ) * G := by rw [Matrix.mul_assoc]
      _ = (B * B ^ k)ᵀ * G := by rw [Matrix.transpose_mul]
      _ = (B ^ (k + 1))ᵀ * G := by rw [← pow_succ']

private lemma eq_zero_of_rosati_nilpotent {n : ℕ} (G B : Matrix (Fin n) (Fin n) ℚ)
    (hpos : ∀ v : Fin n → ℚ, v ≠ 0 → 0 < qform G v)
    (hsym : G * B = Bᵀ * G) :
    ∀ k : ℕ, 0 < k → B ^ k = 0 → B = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk hBk
    by_cases hk1 : k = 1
    · subst hk1; simpa using hBk
    · let m : ℕ := (k + 1) / 2
      have hm_pos : 0 < m := by omega
      have hm_lt : m < k := by omega
      have hBm_sq : B ^ m * B ^ m = 0 := by
        rw [← pow_add]
        have hsplit : m + m = k + (m + m - k) := by omega
        rw [hsplit, pow_add, hBk, zero_mul]
      have hBm_zero : B ^ m = 0 := by
        ext a b
        have hcol : B ^ m *ᵥ Pi.single b (1 : ℚ) = 0 := by
          apply eq_zero_of_qform_eq_zero G hpos
          rw [qform_mulVec G (B ^ m) (rosati_symm_pow G B hsym m), hBm_sq]
          simp
        have hval := congrFun hcol a
        simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hval
      exact ih m hm_lt hm_pos hBm_zero

private lemma idempotent_of_rosati_charpoly {g : ℕ}
    (G A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℚ)
    (hpos : ∀ v : Fin (2 * g) → ℚ, v ≠ 0 → 0 < qform G v)
    (hsym : G * A = Aᵀ * G)
    (d : ℕ) (hd : d ≤ g)
    (hcp : A.charpoly = Polynomial.X ^ (2 * g - 2 * d) * (Polynomial.X - 1 : Polynomial ℚ) ^ (2 * d)) :
    A * A = A := by
  by_cases hg : g = 0
  · subst hg
    ext a b
    exact Fin.elim0 a
  · have hch : A ^ (2 * g - 2 * d) * (A - 1) ^ (2 * d) = 0 := by
      have h := Matrix.aeval_self_charpoly A
      rw [hcp, map_mul, map_pow, map_pow, map_sub, Polynomial.aeval_X, map_one] at h
      exact h
    let B : Matrix (Fin (2 * g)) (Fin (2 * g)) ℚ := A * (A - 1)
    have hcomm : Commute A (A - 1) := by
      simp [Commute, SemiconjBy, mul_sub, sub_mul]
    have hB_pow : B ^ (2 * g) = 0 := by
      have h1 : B ^ (2 * g) = A ^ (2 * g) * (A - 1) ^ (2 * g) := hcomm.mul_pow (2 * g)
      have hA : A ^ (2 * g) = A ^ (2 * d) * A ^ (2 * g - 2 * d) := by
        rw [← pow_add]
        congr 1
        omega
      have hA1 : (A - 1) ^ (2 * g) = (A - 1) ^ (2 * g - 2 * d) * (A - 1) ^ (2 * d) := by
        rw [← pow_add]
        congr 1
        omega
      have hcomm2 : Commute (A ^ (2 * g - 2 * d)) ((A - 1) ^ (2 * g - 2 * d)) :=
        (hcomm.pow_left _).pow_right _
      rw [h1, hA, hA1]
      calc
        A ^ (2 * d) * A ^ (2 * g - 2 * d) * ((A - 1) ^ (2 * g - 2 * d) * (A - 1) ^ (2 * d))
            = A ^ (2 * d) * (A ^ (2 * g - 2 * d) * (A - 1) ^ (2 * g - 2 * d)) * (A - 1) ^ (2 * d) := by
                simp only [Matrix.mul_assoc]
        _ = A ^ (2 * d) * ((A - 1) ^ (2 * g - 2 * d) * A ^ (2 * g - 2 * d)) * (A - 1) ^ (2 * d) := by
                rw [hcomm2.eq]
        _ = A ^ (2 * d) * (A - 1) ^ (2 * g - 2 * d) * (A ^ (2 * g - 2 * d) * (A - 1) ^ (2 * d)) := by
                simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hch, mul_zero]
    have hB_sym : G * B = Bᵀ * G := by
      have hA2 : G * (A * A) = (A * A)ᵀ * G := by
        rw [← Matrix.mul_assoc, hsym, Matrix.mul_assoc, hsym, ← Matrix.mul_assoc,
          Matrix.transpose_mul]
      have hBeq : B = A * A - A := by simp [B, mul_sub]
      rw [hBeq, mul_sub, Matrix.transpose_sub, sub_mul, hA2, hsym]
    have hB_zero : B = 0 := eq_zero_of_rosati_nilpotent G B hpos hB_sym (2 * g) (by omega) hB_pow
    have hBeq : A * A - A = 0 := by simpa [B, mul_sub] using hB_zero
    exact sub_eq_zero.mp hBeq

/-! ### Step 5: Pairwise Orthogonality from Rosati Norm Identity -/

private lemma orthogonal_of_rosati_idempotents {n r : ℕ}
    (G : Matrix (Fin n) (Fin n) ℚ)
    (hpos : ∀ v : Fin n → ℚ, v ≠ 0 → 0 < qform G v)
    (E : Fin (r + 1) → Matrix (Fin n) (Fin n) ℚ)
    (hsum : ∑ i : Fin (r + 1), E i = 1)
    (hsym : ∀ i, G * E i = (E i)ᵀ * G)
    (hidem : ∀ i, E i * E i = E i) :
    ∀ i j : Fin (r + 1), i ≠ j → E j * E i = 0 := by
  intro i j hij
  ext a b
  let w : Fin n → ℚ := Pi.single b (1 : ℚ)
  let v : Fin n → ℚ := E i *ᵥ w
  have hsum_q : ∑ k : Fin (r + 1), qform G (E k *ᵥ v) = qform G v := by
    have hterm : ∀ k : Fin (r + 1),
        qform G (E k *ᵥ v) = ∑ x : Fin n, ∑ y : Fin n, v x * (G * E k) x y * v y := by
      intro k
      rw [qform_mulVec G (E k) (hsym k) v, hidem k]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    trans ∑ x : Fin n, ∑ y : Fin n, v x * (G * (∑ k : Fin (r + 1), E k)) x y * v y
    · refine Finset.sum_congr rfl ?_
      intro x _
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro y _
      rw [Matrix.mul_sum, Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
    · rw [hsum, Matrix.mul_one]
      rfl
  have hi_term : qform G (E i *ᵥ v) = qform G v := by
    have hEi : E i *ᵥ v = v := by
      simp [v, Matrix.mulVec_mulVec, hidem i]
    rw [hEi]
  have hrest_zero : ∑ k ∈ Finset.univ.erase i, qform G (E k *ᵥ v) = 0 := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun k => qform G (E k *ᵥ v)) (Finset.mem_univ i)
    linarith
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
  have hj_zero : qform G (E j *ᵥ v) = 0 := by
    have hle : qform G (E j *ᵥ v) ≤ ∑ k ∈ Finset.univ.erase i, qform G (E k *ᵥ v) :=
      Finset.single_le_sum (fun k _ => qform_nonneg G hpos (E k *ᵥ v)) hj_mem
    have hge : 0 ≤ qform G (E j *ᵥ v) := qform_nonneg G hpos (E j *ᵥ v)
    linarith
  have hv_zero : E j *ᵥ v = 0 := eq_zero_of_qform_eq_zero G hpos hj_zero
  have hval := congrFun hv_zero a
  simpa [v, w, Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Pi.single_apply] using hval

/-! ### Step 6: Lifting to `End(X)` and Polarized Product Isomorphism -/

private lemma matrix_int_cast_injective {n : ℕ} :
    Function.Injective (fun M : Matrix (Fin n) (Fin n) ℤ => M.map (Int.cast : ℤ → ℚ)) := by
  intro M N h
  ext a b
  have hab := congrArg (fun K => K a b) h
  simpa [Matrix.map_apply] using hab

private lemma endElem_apply {p g r : ℕ} {X XDual : Type}
    [AddCommGroup X] [AddCommGroup XDual] (D : PPAVDecomposition p g r X XDual)
    (i : Fin (r + 1)) (x : X) :
    ((D.endElem i : AddMonoid.End X) x) = D.phiL.symm (D.phiN i x) := rfl

private lemma prodMap_bijective_of_orth_idem {p g r : ℕ} {X XDual : Type}
    [AddCommGroup X] [AddCommGroup XDual] (D : PPAVDecomposition p g r X XDual)
    (hidem : ∀ i, D.endElem i * D.endElem i = D.endElem i)
    (horth : ∀ i j, i ≠ j → D.endElem j * D.endElem i = 0) :
    Function.Bijective D.prodMap := by
  constructor
  · intro x₁ x₂ h
    have hsub : D.prodMap (x₁ - x₂) = 0 := by rw [map_sub, h, sub_self]
    have hker : ∀ i : Fin (r + 1), D.phiN i (x₁ - x₂) = 0 := by
      intro i
      have hi : D.proj i (x₁ - x₂) = 0 := congrFun hsub i
      exact (QuotientAddGroup.eq_zero_iff (x₁ - x₂)).mp hi
    have hL : D.phiL (x₁ - x₂) = 0 := by
      rw [← D.phi_sum]
      simp [hker]
    exact sub_eq_zero.mp (D.phiL.injective (by simpa using hL))
  · intro y
    have hrep : ∀ i : Fin (r + 1), ∃ x : X, D.proj i x = y i :=
      fun i => QuotientAddGroup.mk'_surjective (D.phiN i).ker (y i)
    let x_rep : Fin (r + 1) → X := fun i => Classical.choose (hrep i)
    let x : X := ∑ j : Fin (r + 1), (D.endElem j : AddMonoid.End X) (x_rep j)
    refine ⟨x, ?_⟩
    funext i
    have hx_rep : D.proj i (x_rep i) = y i := Classical.choose_spec (hrep i)
    rw [← hx_rep]
    change D.proj i x = D.proj i (x_rep i)
    rw [← sub_eq_zero, ← map_sub]
    change ((x - x_rep i : X) : X ⧸ (D.phiN i).ker) = 0
    rw [QuotientAddGroup.eq_zero_iff]
    change D.phiN i (x - x_rep i) = 0
    have he_eq : (D.endElem i : AddMonoid.End X) x = (D.endElem i : AddMonoid.End X) (x_rep i) := by
      simp only [x, map_sum]
      have hterm : ∀ j : Fin (r + 1),
          (D.endElem i : AddMonoid.End X) ((D.endElem j : AddMonoid.End X) (x_rep j)) =
          if j = i then (D.endElem i : AddMonoid.End X) (x_rep i) else 0 := by
        intro j
        by_cases hji : j = i
        · subst hji
          rw [if_pos rfl]
          exact congrArg (fun f : D.EndSub => (f : AddMonoid.End X) (x_rep j)) (hidem j)
        · rw [if_neg hji]
          exact congrArg (fun f : D.EndSub => (f : AddMonoid.End X) (x_rep j)) (horth j i hji)
      simp_rw [hterm]
      rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ i)]
    have hphi : D.phiN i x = D.phiN i (x_rep i) := by
      have h1 := congrArg D.phiL he_eq
      simpa [endElem_apply] using h1
    rw [map_sub, hphi, sub_self]

private lemma dualProdMap_bijective_of_orth_idem {p g r : ℕ} {X XDual : Type}
    [AddCommGroup X] [AddCommGroup XDual] (D : PPAVDecomposition p g r X XDual)
    (hidem : ∀ i, D.endElem i * D.endElem i = D.endElem i)
    (horth : ∀ i j, i ≠ j → D.endElem j * D.endElem i = 0) :
    Function.Bijective D.dualProdMap := by
  constructor
  · intro y₁ y₂ h
    have hsub : D.dualProdMap (y₁ - y₂) = 0 := by rw [map_sub, h, sub_self]
    funext i
    apply Subtype.ext
    have hmem : ∀ j : Fin (r + 1), ∃ x : X, D.phiN j x = ((y₁ - y₂) j : XDual) :=
      fun j => ((y₁ - y₂) j).2
    let x_rep : Fin (r + 1) → X := fun j => Classical.choose (hmem j)
    have hx_rep : ∀ j, D.phiN j (x_rep j) = ((y₁ - y₂) j : XDual) :=
      fun j => Classical.choose_spec (hmem j)
    have hsum0 : ∑ j : Fin (r + 1), D.phiN j (x_rep j) = 0 := by
      simpa [PPAVDecomposition.dualProdMap, hx_rep] using hsub
    have hsum_e : ∑ j : Fin (r + 1), (D.endElem j : AddMonoid.End X) (x_rep j) = 0 := by
      have h1 := congrArg D.phiL.symm hsum0
      simpa [map_sum, endElem_apply] using h1
    have hi0 : (D.endElem i : AddMonoid.End X) (x_rep i) = 0 := by
      have h2 := congrArg (fun x => (D.endElem i : AddMonoid.End X) x) hsum_e
      rw [map_sum, map_zero] at h2
      have hterm : ∀ j : Fin (r + 1),
          (D.endElem i : AddMonoid.End X) ((D.endElem j : AddMonoid.End X) (x_rep j)) =
          if j = i then (D.endElem i : AddMonoid.End X) (x_rep i) else 0 := by
        intro j
        by_cases hji : j = i
        · subst hji
          rw [if_pos rfl]
          exact congrArg (fun f : D.EndSub => (f : AddMonoid.End X) (x_rep j)) (hidem j)
        · rw [if_neg hji]
          exact congrArg (fun f : D.EndSub => (f : AddMonoid.End X) (x_rep j)) (horth j i hji)
      simp_rw [hterm] at h2
      rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ i)] at h2
      exact h2
    have hphi0 : D.phiN i (x_rep i) = 0 := by
      have h3 := congrArg D.phiL hi0
      simpa [endElem_apply] using h3
    have hdiff0 : ((y₁ - y₂) i : XDual) = 0 := by rw [← hx_rep i, hphi0]
    exact sub_eq_zero.mp hdiff0
  · intro z
    let x : X := D.phiL.symm z
    refine ⟨fun i => ⟨D.phiN i x, ⟨x, rfl⟩⟩, ?_⟩
    change ∑ i : Fin (r + 1), D.phiN i x = z
    rw [D.phi_sum x]
    exact D.phiL.apply_symm_apply z

end OMA.S_mo_124802

/-- Complete proof of `OMA.S_mo_124802.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_124802.main := by
  intro p g r X XDual _ _ D
  let Q : MvPolynomial (Fin (r + 1)) ℤ :=
    (∑ i : Fin (r + 1),
      (MvPolynomial.X i : MvPolynomial (Fin (r + 1)) ℤ) •
        (D.rho (D.endElem i)).map (Int.cast : ℤ → MvPolynomial (Fin (r + 1)) ℤ)).det
  have hQ_map : D.P ^ 2 = MvPolynomial.map (Int.castRingHom ℚ) Q := by
    rw [D.riemann_roch]
    dsimp only [Q]
    rw [RingHom.map_det]
    congr 1
    ext a b
    simp [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, map_sum, map_mul,
      MvPolynomial.map_X, map_intCast, OMA.S_mo_124802.PPAVDecomposition.endElem]
  have hP_int := OMA.S_mo_124802.mvPoly_sq_int_imp_int D.P Q hQ_map
  rcases OMA.S_mo_124802.mvPoly_monomial_of_nonneg_int_eval_one D.P hP_int D.P_nonneg D.P_eval_one
    with ⟨d, hd_supp, hP_eq⟩
  have hsum_d : ∑ i : Fin (r + 1), d i = g := D.P_homog d hd_supp
  have hcharpoly : ∀ i : Fin (r + 1),
      ((D.rho (D.endElem i)).map (Int.cast : ℤ → ℚ)).charpoly =
        Polynomial.X ^ (2 * g - 2 * d i) * (Polynomial.X - 1 : Polynomial ℚ) ^ (2 * d i) :=
    fun i => OMA.S_mo_124802.charpoly_eq_from_riemann_roch D d hP_eq hsum_d i
  have hidem_mat : ∀ i : Fin (r + 1),
      ((D.rho (D.endElem i)).map (Int.cast : ℤ → ℚ)) *
        ((D.rho (D.endElem i)).map (Int.cast : ℤ → ℚ)) =
      (D.rho (D.endElem i)).map (Int.cast : ℤ → ℚ) := by
    intro i
    have hdi_le : d i ≤ g := by
      rw [← hsum_d]
      exact Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) (Finset.mem_univ i)
    exact OMA.S_mo_124802.idempotent_of_rosati_charpoly D.G
      ((D.rho (D.endElem i)).map (Int.cast : ℤ → ℚ)) D.G_posdef (D.E_rosati_symm i)
      (d i) hdi_le (hcharpoly i)
  have horth_mat : ∀ i j : Fin (r + 1), i ≠ j →
      ((D.rho (D.endElem j)).map (Int.cast : ℤ → ℚ)) *
        ((D.rho (D.endElem i)).map (Int.cast : ℤ → ℚ)) = 0 :=
    OMA.S_mo_124802.orthogonal_of_rosati_idempotents D.G D.G_posdef
      (fun i => (D.rho (D.endElem i)).map (Int.cast : ℤ → ℚ))
      (OMA.S_mo_124802.sum_matQ_eq_one D) D.E_rosati_symm hidem_mat
  have hidem : ∀ i : Fin (r + 1), D.endElem i * D.endElem i = D.endElem i := by
    intro i
    apply D.rho_injective
    apply OMA.S_mo_124802.matrix_int_cast_injective
    rw [map_mul]
    change (D.rho (D.endElem i) * D.rho (D.endElem i)).map (Int.castRingHom ℚ) =
      (D.rho (D.endElem i)).map (Int.castRingHom ℚ)
    rw [Matrix.map_mul]
    exact hidem_mat i
  have horth : ∀ i j : Fin (r + 1), i ≠ j → D.endElem j * D.endElem i = 0 := by
    intro i j hij
    apply D.rho_injective
    apply OMA.S_mo_124802.matrix_int_cast_injective
    rw [map_mul, map_zero]
    change (D.rho (D.endElem j) * D.rho (D.endElem i)).map (Int.castRingHom ℚ) =
      (0 : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ).map (Int.castRingHom ℚ)
    have h0 : (0 : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ).map (Int.castRingHom ℚ) = 0 := by
      ext a b; simp
    rw [Matrix.map_mul, h0]
    exact horth_mat i j hij
  refine ⟨OMA.S_mo_124802.prodMap_bijective_of_orth_idem D hidem horth,
    OMA.S_mo_124802.dualProdMap_bijective_of_orth_idem D hidem horth,
    ?_, hidem, horth, ⟨fun i => d i, hsum_d, hcharpoly⟩⟩
  refine ⟨fun i => QuotientAddGroup.quotientKerEquivRange (D.phiN i), ?_, ?_⟩
  · intro i x
    rfl
  · intro x
    change ∑ i : Fin (r + 1), D.phiN i x = D.phiL x
    exact D.phi_sum x
