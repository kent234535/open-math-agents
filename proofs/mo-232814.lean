import OMAStatements.S_mo_232814

/-!
# Proof for mo-232814: Reduction Mod `p` of Weyl Modules and `U^+(𝔽_p)`-Invariants

Self-contained proof of `OMA.S_mo_232814.main`:
1. Additive-group action laws and degree preservation for `unipShift`, plus equivalence of
   `U^+(𝔽_p)`-invariance with single-generator invariance `f(T + 1) = f(T)`.
2. Artin–Schreier Invariant Theorem via Euclidean division by the monic polynomial `X^p - X`
   and strong induction on `natDegree`, using `CharP K p` root counting (`< p` degree with `p`
   distinct roots in `𝔽_p ⊆ K` forces zero).
3. Exact `K`-basis `{(X^p - X)^j : 0 ≤ j ≤ k / p}` of `V_p(k)^{N_0}`, yielding
   Große-Klönne one-dimensionality (`k < p`) and Breuil two-dimensionality (`p ≤ k < 2p`).
4. Elementary inductive proof of `SL_2(ℤ)`-stability of `Sym^k(ℤ²)` and exact dehomogenization
   intertwining for `(x, y) ↦ (x, mx + y)`.
5. Mod-`p²` lift obstruction via the degree-`1` binomial coefficient `C(p, 1) = p ≠ 0` in `ZMod (p²)`.
-/

open Polynomial OMA.S_mo_232814

-- ============================================================================
-- Section 1: Basic Properties of `unipShift` and `artinSchreier` (Part 1)
-- ============================================================================

private theorem unipShift_zero {R : Type*} [CommRing R] (f : Polynomial R) :
    unipShift (0 : R) f = f := by
  simp only [unipShift, map_zero, add_zero, comp_X]

private theorem unipShift_comp {R : Type*} [CommRing R] (a b : R) (f : Polynomial R) :
    unipShift a (unipShift b f) = unipShift (a + b) f := by
  simp only [unipShift, comp_assoc, add_comp, X_comp, C_comp, map_add]
  congr 1
  ring

private theorem unipShift_natDegree_le {R : Type*} [CommRing R] (a : R) (k : ℕ)
    (f : Polynomial R) (hf : f.natDegree ≤ k) :
    (unipShift a f).natDegree ≤ k := by
  unfold unipShift
  have h1 : (f.comp (X + C a)).natDegree ≤ f.natDegree * (X + C a).natDegree :=
    natDegree_comp_le
  have h2 : (X + C a : Polynomial R).natDegree ≤ 1 :=
    le_trans (natDegree_add_le X (C a)) (max_le natDegree_X_le (by simp))
  exact le_trans h1 (le_trans (Nat.mul_le_mul_left _ h2) (by simpa using hf))

private theorem unipShift_natCast {R : Type*} [CommRing R] (f : Polynomial R)
    (h1 : unipShift (1 : R) f = f) : ∀ n : ℕ, unipShift (n : R) f = f := by
  intro n
  induction n with
  | zero => simpa using unipShift_zero f
  | succ n ih =>
    rw [Nat.cast_succ, add_comm, ← unipShift_comp, ih, h1]

private theorem isUnipInvariant_iff_one (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    (f : Polynomial K) :
    IsUnipInvariant p f ↔ unipShift (1 : K) f = f := by
  constructor
  · intro h
    have hp : 1 < p := (Fact.out : p.Prime).one_lt
    have hval : (1 : ZMod p).val = 1 := ZMod.val_one p
    have h1 := h 1
    rw [hval, Nat.cast_one] at h1
    exact h1
  · intro h1 a
    exact unipShift_natCast f h1 a.val

private theorem artinSchreier_monic_field {K : Type*} [Field K] (p : ℕ) (hp : 2 ≤ p) :
    (artinSchreier K p).Monic := by
  unfold artinSchreier
  have hlt : (X : Polynomial K).degree < (X ^ p : Polynomial K).degree := by
    rw [degree_X, degree_X_pow]
    exact_mod_cast (by omega : 1 < p)
  exact (monic_X_pow p).sub_of_left hlt

private theorem artinSchreier_natDegree {K : Type*} [Field K] (p : ℕ) (hp : 2 ≤ p) :
    (artinSchreier K p).natDegree = p := by
  unfold artinSchreier
  have hlt : (X : Polynomial K).natDegree < (X ^ p : Polynomial K).natDegree := by
    rw [natDegree_X, natDegree_X_pow]
    omega
  rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]

private theorem unipShift_artinSchreier (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] :
    unipShift (1 : K) (artinSchreier K p) = artinSchreier K p := by
  unfold unipShift artinSchreier
  rw [sub_comp, pow_comp, X_comp, map_one]
  rw [add_pow_char (X : Polynomial K) 1 p, one_pow]
  ring

private theorem unipShift_comp_artinSchreier (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    (g : Polynomial K) :
    unipShift (1 : K) (g.comp (artinSchreier K p)) = g.comp (artinSchreier K p) := by
  unfold unipShift
  rw [comp_assoc]
  have h := unipShift_artinSchreier p K
  unfold unipShift at h
  rw [h]

-- ============================================================================
-- Section 2: Artin–Schreier Invariant Theorem (Part 2)
-- ============================================================================

private theorem natDegree_comp_artinSchreier {K : Type*} [Field K] (p : ℕ) (hp : 2 ≤ p)
    (g : Polynomial K) :
    (g.comp (artinSchreier K p)).natDegree = g.natDegree * p := by
  rw [natDegree_comp, artinSchreier_natDegree p hp]

private theorem comp_artinSchreier_injective {K : Type*} [Field K] (p : ℕ) (hp : 2 ≤ p)
    {g1 g2 : Polynomial K} (h : g1.comp (artinSchreier K p) = g2.comp (artinSchreier K p)) :
    g1 = g2 := by
  by_contra hne
  have hsub : (g1 - g2).comp (artinSchreier K p) = 0 := by
    rw [sub_comp, h, sub_self]
  have hne' : g1 - g2 ≠ 0 := sub_ne_zero.mpr hne
  have hdeg : ((g1 - g2).comp (artinSchreier K p)).natDegree = (g1 - g2).natDegree * p :=
    natDegree_comp_artinSchreier p hp (g1 - g2)
  rw [hsub, natDegree_zero] at hdeg
  have hdeg0 : (g1 - g2).natDegree = 0 := by
    rcases mul_eq_zero.mp hdeg.symm with h0 | hp0
    · exact h0
    · omega
  rw [eq_C_of_natDegree_eq_zero hdeg0] at hsub hne'
  rw [C_comp] at hsub
  exact hne' hsub

private theorem invariant_lt_p_eq_C (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    (r : Polynomial K) (hr : r.degree < (p : WithBot ℕ)) (hinv : unipShift (1 : K) r = r) :
    r = C (r.eval 0) := by
  classical
  set r' : Polynomial K := r - C (r.eval 0)
  suffices h0 : r' = 0 by
    exact sub_eq_zero.mp h0
  by_contra hne
  have hinv' : unipShift (1 : K) r' = r' := by
    simp only [r', unipShift, sub_comp, C_comp]
    have h := hinv
    unfold unipShift at h
    rw [h]
  have heval : ∀ n : ℕ, r'.eval (n : K) = 0 := by
    intro n
    have hshift := unipShift_natCast r' hinv' n
    have hev := congrArg (fun q => q.eval 0) hshift
    simp only [unipShift, eval_comp, eval_add, eval_X, eval_C, zero_add] at hev
    rw [hev]
    simp [r']
  have hdeg' : r'.natDegree < p := by
    have hle : r'.degree ≤ max r.degree (C (r.eval 0)).degree := degree_sub_le r (C (r.eval 0))
    have hlt : r'.degree < (p : WithBot ℕ) := by
      refine lt_of_le_of_lt hle (max_lt hr ?_)
      refine lt_of_le_of_lt degree_C_le ?_
      exact WithBot.coe_lt_coe.mpr (Fact.out : p.Prime).pos
    exact natDegree_lt_iff_degree_lt hne |>.mpr hlt
  let S : Finset K := (Finset.range p).image (fun n : ℕ => (n : K))
  have hcardS : S.card = p := by
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range p
    · intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_range] at ha hb
      dsimp only at hab
      rcases le_total a b with hle | hle
      · have h0 : ((b - a : ℕ) : K) = 0 := by
          rw [Nat.cast_sub hle, hab, sub_self]
        have hdvd : p ∣ b - a := (CharP.cast_eq_zero_iff K p (b - a)).mp h0
        have hba : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
        omega
      · have h0 : ((a - b : ℕ) : K) = 0 := by
          rw [Nat.cast_sub hle, hab, sub_self]
        have hdvd : p ∣ a - b := (CharP.cast_eq_zero_iff K p (a - b)).mp h0
        have hab' : a - b = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
        omega
  have hsub : S.val ⊆ r'.roots := by
    intro x hx
    rw [Finset.mem_val, Finset.mem_image] at hx
    rcases hx with ⟨n, _, rfl⟩
    rw [mem_roots hne, IsRoot.def]
    exact heval n
  have hle_card : p ≤ r'.roots.card := by
    rw [← hcardS]
    exact Multiset.card_le_card ((Multiset.le_iff_subset S.nodup).mpr hsub)
  have hle_deg : r'.roots.card ≤ r'.natDegree := card_roots' r'
  omega

private theorem exists_comp_artinSchreier (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] :
    ∀ (d : ℕ) (f : Polynomial K), f.natDegree ≤ d → unipShift (1 : K) f = f →
      ∃ g : Polynomial K, f = g.comp (artinSchreier K p) := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro f hfd hinv
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    set θ : Polynomial K := artinSchreier K p
    have hθm : θ.Monic := artinSchreier_monic_field p hp2
    have hθdeg : θ.natDegree = p := artinSchreier_natDegree p hp2
    have hθdeg' : θ.degree = (p : WithBot ℕ) := by
      rw [degree_eq_natDegree hθm.ne_zero, hθdeg]
    set q : Polynomial K := f /ₘ θ
    set r : Polynomial K := f %ₘ θ
    have hdiv : r + θ * q = f := modByMonic_add_div f θ
    have hrdeg : r.degree < (p : WithBot ℕ) := by
      rw [← hθdeg']
      exact degree_modByMonic_lt f hθm
    have hshift_div : unipShift (1 : K) r + θ * unipShift (1 : K) q = f := by
      have hs := congrArg (unipShift (1 : K)) hdiv
      rw [hinv] at hs
      unfold unipShift at hs ⊢
      rw [add_comp, mul_comp] at hs
      have hθinv : θ.comp (X + C (1 : K)) = θ := unipShift_artinSchreier p K
      rw [hθinv] at hs
      exact hs
    have hdiff : θ * (unipShift (1 : K) q - q) = r - unipShift (1 : K) r := by
      have h1 : r + θ * q = unipShift (1 : K) r + θ * unipShift (1 : K) q := by
        rw [hdiv, hshift_div]
      linear_combination -h1
    have hq_inv : unipShift (1 : K) q = q := by
      by_contra hqne
      have hne : unipShift (1 : K) q - q ≠ 0 := sub_ne_zero.mpr hqne
      have hdeg_lhs : (θ * (unipShift (1 : K) q - q)).natDegree ≥ p := by
        rw [natDegree_mul hθm.ne_zero hne, hθdeg]
        omega
      have hrshift_deg : (unipShift (1 : K) r).degree < (p : WithBot ℕ) := by
        by_cases hr0 : r = 0
        · rw [hr0]; simp [unipShift]
        · have hrn : r.natDegree < p := (natDegree_lt_iff_degree_lt hr0).mpr hrdeg
          have h1 : (unipShift (1 : K) r).natDegree < p :=
            lt_of_le_of_lt (unipShift_natDegree_le 1 r.natDegree r le_rfl) hrn
          by_cases hsr0 : unipShift (1 : K) r = 0
          · rw [hsr0, degree_zero]; exact WithBot.bot_lt_coe p
          · rw [degree_eq_natDegree hsr0]; exact WithBot.coe_lt_coe.mpr h1
      have hrsub_deg : (r - unipShift (1 : K) r).degree < (p : WithBot ℕ) :=
        lt_of_le_of_lt (degree_sub_le r _) (max_lt hrdeg hrshift_deg)
      have hlhs_ne : θ * (unipShift (1 : K) q - q) ≠ 0 := mul_ne_zero hθm.ne_zero hne
      rw [hdiff] at hdeg_lhs hlhs_ne
      have hrsub_nat : (r - unipShift (1 : K) r).natDegree < p :=
        (natDegree_lt_iff_degree_lt hlhs_ne).mpr hrsub_deg
      omega
    have hr_inv : unipShift (1 : K) r = r := by
      rw [hq_inv, sub_self, mul_zero] at hdiff
      exact (sub_eq_zero.mp hdiff.symm).symm
    have hrC : r = C (r.eval 0) := invariant_lt_p_eq_C p K r hrdeg hr_inv
    by_cases hq0 : q = 0
    · refine ⟨C (r.eval 0), ?_⟩
      rw [← hdiv, hq0, mul_zero, add_zero, C_comp, hrC]; simp
    · have hmul_deg : (θ * q).natDegree = p + q.natDegree := by
        rw [natDegree_mul hθm.ne_zero hq0, hθdeg]
      have hr_lt_mul : r.natDegree < (θ * q).natDegree := by
        rw [hrC, natDegree_C, hmul_deg]
        omega
      have hf_deg : f.natDegree = p + q.natDegree := by
        rw [← hdiv, add_comm, natDegree_add_eq_left_of_natDegree_lt hr_lt_mul, hmul_deg]
      have hq_lt : q.natDegree < d := by omega
      rcases ih q.natDegree hq_lt q le_rfl hq_inv with ⟨g0, hg0⟩
      refine ⟨C (r.eval 0) + X * g0, ?_⟩
      rw [add_comp, mul_comp, C_comp, X_comp, ← hg0, ← hrC, hdiv]

private theorem artinSchreier_iff (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    (k : ℕ) (f : Polynomial K) :
    (f.natDegree ≤ k ∧ IsUnipInvariant p f) ↔
    ∃! g : Polynomial K, g.natDegree ≤ k / p ∧ f = g.comp (artinSchreier K p) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  constructor
  · rintro ⟨hfk, hinv⟩
    have hinv1 : unipShift (1 : K) f = f := (isUnipInvariant_iff_one p K f).mp hinv
    rcases exists_comp_artinSchreier p K f.natDegree f le_rfl hinv1 with ⟨g, hg⟩
    have hgdeg : g.natDegree ≤ k / p := by
      rw [Nat.le_div_iff_mul_le hp_pos]
      rw [← natDegree_comp_artinSchreier p hp2 g, ← hg]
      exact hfk
    refine ⟨g, ⟨hgdeg, hg⟩, ?_⟩
    rintro g' ⟨_, hg'⟩
    exact comp_artinSchreier_injective p hp2 (hg'.symm.trans hg)
  · rintro ⟨g, ⟨hgdeg, rfl⟩, _⟩
    refine ⟨?_, ?_⟩
    · rw [natDegree_comp_artinSchreier p hp2 g]
      exact (Nat.le_div_iff_mul_le hp_pos).mp hgdeg
    · exact (isUnipInvariant_iff_one p K _).mpr (unipShift_comp_artinSchreier p K g)

-- ============================================================================
-- Section 3: Exact Basis, Dimension, Große-Klönne & Breuil Regimes (Part 3)
-- ============================================================================

private theorem sum_artinSchreier_eq_comp {K : Type*} [Field K] (p m : ℕ) (c : Fin (m + 1) → K) :
    (∑ j : Fin (m + 1), C (c j) * (artinSchreier K p) ^ j.val) =
      (∑ j : Fin (m + 1), C (c j) * X ^ j.val).comp (artinSchreier K p) := by
  rw [sum_comp]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [mul_comp, C_comp, pow_comp, X_comp]

private theorem coeff_fin_poly {K : Type*} [Field K] {m : ℕ} (c : Fin (m + 1) → K)
    (j : Fin (m + 1)) :
    (∑ i : Fin (m + 1), C (c i) * X ^ i.val).coeff j.val = c j := by
  rw [finsetSum_coeff]
  rw [Finset.sum_eq_single j]
  · simp [coeff_C_mul, coeff_X_pow]
  · intro i _ hij
    have hne : j.val ≠ i.val := fun h => hij (Fin.ext h.symm)
    simp [coeff_C_mul, coeff_X_pow, hne]
  · intro h; exact absurd (Finset.mem_univ j) h

private theorem poly_eq_fin_sum {K : Type*} [Field K] {m : ℕ} (g : Polynomial K)
    (hg : g.natDegree ≤ m) :
    g = ∑ j : Fin (m + 1), C (g.coeff j.val) * X ^ j.val := by
  ext n
  by_cases hn : n < m + 1
  · exact (coeff_fin_poly (fun j : Fin (m + 1) => g.coeff j.val) ⟨n, hn⟩).symm
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), finsetSum_coeff]
    refine (Finset.sum_eq_zero fun j _ => ?_).symm
    rw [coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero]

private theorem part3_basis_and_regimes (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    (k : ℕ) :
    (∀ c : Fin (k / p + 1) → K,
      (∑ j : Fin (k / p + 1), C (c j) * (artinSchreier K p) ^ j.val) = 0 →
      ∀ j, c j = 0) ∧
    (∀ f : Polynomial K, f.natDegree ≤ k → IsUnipInvariant p f →
      ∃! c : Fin (k / p + 1) → K,
        f = ∑ j : Fin (k / p + 1), C (c j) * (artinSchreier K p) ^ j.val) ∧
    (k < p → ∀ f : Polynomial K, f.natDegree ≤ k → IsUnipInvariant p f →
      ∃ c : K, f = C c) ∧
    (p ≤ k → k < 2 * p →
      ((artinSchreier K p).natDegree ≤ k ∧ IsUnipInvariant p (artinSchreier K p) ∧
        ∀ c : K, artinSchreier K p ≠ C c) ∧
      (∀ f : Polynomial K, f.natDegree ≤ k → IsUnipInvariant p f →
        ∃! ab : K × K, f = C ab.1 + C ab.2 * artinSchreier K p)) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hli : ∀ c : Fin (k / p + 1) → K,
      (∑ j : Fin (k / p + 1), C (c j) * (artinSchreier K p) ^ j.val) = 0 →
      ∀ j, c j = 0 := by
    intro c hc j
    rw [sum_artinSchreier_eq_comp] at hc
    have h0 : (∑ i : Fin (k / p + 1), C (c i) * X ^ i.val) = 0 :=
      comp_artinSchreier_injective p hp2 (by simpa using hc)
    have hcoeff := congrArg (fun q : Polynomial K => q.coeff j.val) h0
    rw [coeff_fin_poly, coeff_zero] at hcoeff
    exact hcoeff
  have hspan : ∀ f : Polynomial K, f.natDegree ≤ k → IsUnipInvariant p f →
      ∃! c : Fin (k / p + 1) → K,
        f = ∑ j : Fin (k / p + 1), C (c j) * (artinSchreier K p) ^ j.val := by
    intro f hfk hinv
    rcases (artinSchreier_iff p K k f).mp ⟨hfk, hinv⟩ with ⟨g, ⟨hgdeg, hgf⟩, _⟩
    refine ⟨fun j => g.coeff j.val, ?_, ?_⟩
    · dsimp only
      rw [sum_artinSchreier_eq_comp, ← poly_eq_fin_sum g hgdeg, hgf]
    · intro c' hc'
      have hdiff : (∑ j : Fin (k / p + 1), C (c' j - g.coeff j.val) * (artinSchreier K p) ^ j.val) = 0 := by
        have h1 : ∑ j : Fin (k / p + 1), C (c' j - g.coeff j.val) * (artinSchreier K p) ^ j.val =
            (∑ j : Fin (k / p + 1), C (c' j) * (artinSchreier K p) ^ j.val) -
            (∑ j : Fin (k / p + 1), C (g.coeff j.val) * (artinSchreier K p) ^ j.val) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [map_sub, sub_mul]
        rw [h1, ← hc', sum_artinSchreier_eq_comp, ← poly_eq_fin_sum g hgdeg, ← hgf, sub_self]
      funext j
      exact sub_eq_zero.mp (hli (fun j => c' j - g.coeff j.val) hdiff j)
  refine ⟨hli, hspan, ?_, ?_⟩
  · -- Große-Klönne regime: k < p
    intro hkp f hfk hinv
    rcases (artinSchreier_iff p K k f).mp ⟨hfk, hinv⟩ with ⟨g, ⟨hgdeg, hgf⟩, _⟩
    have hdiv0 : k / p = 0 := Nat.div_eq_of_lt hkp
    rw [hdiv0, Nat.le_zero] at hgdeg
    refine ⟨g.coeff 0, ?_⟩
    rw [hgf, eq_C_of_natDegree_eq_zero hgdeg, C_comp]; simp
  · -- Breuil regime: p ≤ k < 2 * p
    intro hpk hk2p
    have hdiv1 : k / p = 1 := by
      have hp_pos : 0 < p := (Fact.out : p.Prime).pos
      have hge1 : 1 ≤ k / p := (Nat.le_div_iff_mul_le hp_pos).mpr (by omega)
      have hlt2 : k / p < 2 := (Nat.div_lt_iff_lt_mul hp_pos).mpr (by omega)
      omega
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rw [artinSchreier_natDegree p hp2]; exact hpk
    · exact (isUnipInvariant_iff_one p K _).mpr (unipShift_artinSchreier p K)
    · intro c hc
      have hdeg := congrArg Polynomial.natDegree hc
      rw [artinSchreier_natDegree p hp2, natDegree_C] at hdeg
      omega
    · intro f hfk hinv
      rcases (artinSchreier_iff p K k f).mp ⟨hfk, hinv⟩ with ⟨g, ⟨hgdeg, hgf⟩, _⟩
      rw [hdiv1] at hgdeg
      refine ⟨(g.coeff 0, g.coeff 1), ?_, ?_⟩
      · have hgsum : g = C (g.coeff 0) + C (g.coeff 1) * X := by
          have hs := poly_eq_fin_sum g hgdeg
          rw [Fin.sum_univ_two] at hs
          simpa [pow_zero, pow_one, mul_one] using hs
        dsimp only
        conv_lhs => rw [hgf, hgsum]
        rw [add_comp, mul_comp, C_comp, C_comp, X_comp]
      · rintro ⟨a, b⟩ hab
        have hcomp : (C a + C b * X).comp (artinSchreier K p) = g.comp (artinSchreier K p) := by
          rw [add_comp, mul_comp, C_comp, C_comp, X_comp, ← hab, hgf]
        have heq : C a + C b * X = g := comp_artinSchreier_injective p hp2 hcomp
        have h0 := congrArg (fun q : Polynomial K => q.coeff 0) heq
        have h1 := congrArg (fun q : Polynomial K => q.coeff 1) heq
        simp only [coeff_add, coeff_C_zero, coeff_C_mul, coeff_X_zero, mul_zero, add_zero,
          coeff_C_succ, coeff_X_one, mul_one, zero_add] at h0 h1
        exact Prod.ext h0 h1

-- ============================================================================
-- Section 4: Integral SL_2(ℤ)-Stability & Dehomogenization (Part 4)
-- ============================================================================

private theorem evalHomog_mul_linear (k : ℕ) (c : Fin (k + 1) → ℤ) (u v : ℤ) :
    ∃ c' : Fin (k + 2) → ℤ,
      ∀ x y : ℤ, evalHomog c' x y = (u * x + v * y) * evalHomog c x y := by
  let c' : Fin (k + 2) → ℤ := fun j =>
    (if hj : j.val ≤ k then u * c ⟨j.val, by omega⟩ else 0) +
    (if hj : 1 ≤ j.val then v * c ⟨j.val - 1, by omega⟩ else 0)
  refine ⟨c', fun x y => ?_⟩
  unfold evalHomog
  have hsplit : (∑ j : Fin (k + 2), c' j * x ^ (k + 1 - j.val) * y ^ j.val) =
      (∑ j : Fin (k + 2), (if hj : j.val ≤ k then u * c ⟨j.val, by omega⟩ else 0) *
        x ^ (k + 1 - j.val) * y ^ j.val) +
      (∑ j : Fin (k + 2), (if hj : 1 ≤ j.val then v * c ⟨j.val - 1, by omega⟩ else 0) *
        x ^ (k + 1 - j.val) * y ^ j.val) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [c']
    ring
  rw [hsplit]
  have h1 : (∑ j : Fin (k + 2), (if hj : j.val ≤ k then u * c ⟨j.val, by omega⟩ else 0) *
        x ^ (k + 1 - j.val) * y ^ j.val) =
      u * x * ∑ i : Fin (k + 1), c i * x ^ (k - i.val) * y ^ i.val := by
    rw [Fin.sum_univ_castSucc]
    have hlast : (if hj : (Fin.last (k + 1)).val ≤ k then u * c ⟨(Fin.last (k + 1)).val, by omega⟩ else 0) *
        x ^ (k + 1 - (Fin.last (k + 1)).val) * y ^ (Fin.last (k + 1)).val = 0 := by
      simp
    rw [hlast, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [Fin.val_castSucc]
    rw [dif_pos (Nat.le_of_lt_succ i.isLt)]
    have hexp : k + 1 - i.val = (k - i.val) + 1 := by omega
    rw [hexp, pow_succ]
    ring
  have h2 : (∑ j : Fin (k + 2), (if hj : 1 ≤ j.val then v * c ⟨j.val - 1, by omega⟩ else 0) *
        x ^ (k + 1 - j.val) * y ^ j.val) =
      v * y * ∑ i : Fin (k + 1), c i * x ^ (k - i.val) * y ^ i.val := by
    rw [Fin.sum_univ_succ]
    have hfirst : (if hj : 1 ≤ (0 : Fin (k + 2)).val then v * c ⟨(0 : Fin (k + 2)).val - 1, by omega⟩ else 0) *
        x ^ (k + 1 - (0 : Fin (k + 2)).val) * y ^ (0 : Fin (k + 2)).val = 0 := by
      simp
    rw [hfirst, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [Fin.val_succ]
    rw [dif_pos (by omega : 1 ≤ i.val + 1)]
    have hsub : i.val + 1 - 1 = i.val := Nat.add_sub_cancel i.val 1
    have hfin : (⟨i.val + 1 - 1, by omega⟩ : Fin (k + 1)) = i := Fin.ext hsub
    rw [hfin, Nat.succ_sub_succ_eq_sub, pow_succ]
    ring
  rw [h1, h2]
  ring

private theorem evalHomog_cast {k1 k2 : ℕ} (h : k1 = k2) (c : Fin (k1 + 1) → ℤ) (x y : ℤ) :
    evalHomog (fun j : Fin (k2 + 1) => c (j.cast (by omega))) x y = evalHomog c x y := by
  subst h
  rfl

private theorem evalHomog_monomial_subst (m n : ℕ) (a b d e : ℤ) :
    ∃ c' : Fin (m + n + 1) → ℤ,
      ∀ x y : ℤ, evalHomog c' x y = (a * x + d * y) ^ m * (b * x + e * y) ^ n := by
  induction m with
  | zero =>
    rw [zero_add]
    induction n with
    | zero =>
      refine ⟨fun _ => 1, fun x y => ?_⟩
      simp [evalHomog]
    | succ n ihn =>
      rcases ihn with ⟨c0, hc0⟩
      rcases evalHomog_mul_linear n c0 b e with ⟨c1, hc1⟩
      refine ⟨c1, fun x y => ?_⟩
      rw [hc1 x y, hc0 x y, pow_zero, one_mul, pow_succ']; ring
  | succ m ihm =>
    rcases ihm with ⟨c0, hc0⟩
    rcases evalHomog_mul_linear (m + n) c0 a d with ⟨c1, hc1⟩
    have hidx : m + n + 1 = m + 1 + n := by omega
    refine ⟨fun j => c1 (j.cast (by omega)), fun x y => ?_⟩
    rw [evalHomog_cast hidx c1 x y, hc1 x y, hc0 x y, pow_succ']
    ring

private theorem sl2_integral_stability (k : ℕ) (c : Fin (k + 1) → ℤ) (a b d e : ℤ) :
    ∃ c' : Fin (k + 1) → ℤ,
      ∀ x y : ℤ, evalHomog c' x y = evalHomog c (a * x + d * y) (b * x + e * y) := by
  have hterm : ∀ i : Fin (k + 1), ∃ ci : Fin (k + 1) → ℤ,
      ∀ x y : ℤ, evalHomog ci x y = (a * x + d * y) ^ (k - i.val) * (b * x + e * y) ^ i.val := by
    intro i
    rcases evalHomog_monomial_subst (k - i.val) i.val a b d e with ⟨ci, hci⟩
    have hki : k - i.val + i.val = k := Nat.sub_add_cancel (Nat.le_of_lt_succ i.isLt)
    refine ⟨fun j => ci (j.cast (by omega)), fun x y => ?_⟩
    rw [evalHomog_cast hki ci x y, hci x y]
  choose ci hci using hterm
  refine ⟨fun j => ∑ i : Fin (k + 1), c i * ci i j, fun x y => ?_⟩
  unfold evalHomog
  calc ∑ j : Fin (k + 1), (∑ i : Fin (k + 1), c i * ci i j) * x ^ (k - j.val) * y ^ j.val
      = ∑ j : Fin (k + 1), ∑ i : Fin (k + 1), c i * (ci i j * x ^ (k - j.val) * y ^ j.val) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun i _ => by ring)
    _ = ∑ i : Fin (k + 1), c i * (∑ j : Fin (k + 1), ci i j * x ^ (k - j.val) * y ^ j.val) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i _ => (Finset.mul_sum _ _ _).symm)
    _ = ∑ i : Fin (k + 1), c i * (a * x + d * y) ^ (k - i.val) * (b * x + e * y) ^ i.val := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have h := hci i x y
        unfold evalHomog at h
        rw [h]
        ring

private theorem dehomog_intertwine (R : Type) [CommRing R] (k : ℕ) (c : Fin (k + 1) → R)
    (m t : R) :
    evalHomog c 1 (m + t) = (unipShift m (dehomog c)).eval t := by
  unfold evalHomog unipShift dehomog
  rw [eval_comp, eval_add, eval_X, eval_C, eval_finsetSum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one, add_comm m t]

-- ============================================================================
-- Section 5: Mod-p² Lift Obstruction (Part 5)
-- ============================================================================

private theorem mod_p_sq_obstruction (p : ℕ) [Fact p.Prime] :
    (unipShift (1 : ZMod (p ^ 2)) (artinSchreier (ZMod (p ^ 2)) p) -
      artinSchreier (ZMod (p ^ 2)) p).coeff 1 = (p : ZMod (p ^ 2)) ∧
    unipShift (1 : ZMod (p ^ 2)) (artinSchreier (ZMod (p ^ 2)) p) ≠
      artinSchreier (ZMod (p ^ 2)) p := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hcoeff : (unipShift (1 : ZMod (p ^ 2)) (artinSchreier (ZMod (p ^ 2)) p) -
      artinSchreier (ZMod (p ^ 2)) p).coeff 1 = (p : ZMod (p ^ 2)) := by
    have hpoly : unipShift (1 : ZMod (p ^ 2)) (artinSchreier (ZMod (p ^ 2)) p) -
        artinSchreier (ZMod (p ^ 2)) p =
        (X + 1 : Polynomial (ZMod (p ^ 2))) ^ p - X ^ p - 1 := by
      unfold unipShift artinSchreier
      rw [sub_comp, pow_comp, X_comp, map_one]
      ring
    rw [hpoly, coeff_sub, coeff_sub, coeff_X_pow, if_neg (by omega), coeff_one,
      if_neg (by omega), sub_zero, sub_zero]
    rw [add_pow]
    rw [finsetSum_coeff]
    rw [Finset.sum_eq_single 1]
    · simp
    · intro b _ hb1
      simp [coeff_X_pow, Ne.symm hb1]
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
  refine ⟨hcoeff, fun heq => ?_⟩
  rw [heq, sub_self, coeff_zero] at hcoeff
  have hp_ne : (p : ZMod (p ^ 2)) ≠ 0 := by
    intro h0
    have hdvd : p ^ 2 ∣ p := (ZMod.natCast_eq_zero_iff p (p ^ 2)).mp h0
    have hle : p ^ 2 ≤ p := Nat.le_of_dvd (by omega) hdvd
    nlinarith
  exact hp_ne hcoeff.symm

-- ============================================================================
-- Section 6: Main Theorem
-- ============================================================================

theorem OMA.solution : type_of% @OMA.S_mo_232814.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p _ K _ _
    exact ⟨unipShift_zero, unipShift_comp, unipShift_natDegree_le, isUnipInvariant_iff_one p K⟩
  · intro p _ K _ _ k f
    exact artinSchreier_iff p K k f
  · intro p _ K _ _ k
    exact part3_basis_and_regimes p K k
  · exact sl2_integral_stability
  · exact dehomog_intertwine
  · intro p _
    exact mod_p_sq_obstruction p
