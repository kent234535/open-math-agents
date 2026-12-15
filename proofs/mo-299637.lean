import OMAStatements.S_mo_299637

/-!
# Proof of `mo-299637`: Lines and Conics on Genus-2 K3 Double Planes `w² = f(x, y, z)`

We prove both the geometric criterion over `ℂ` and the arithmetic criterion over `ℚ` for
lifts of parameterized plane curves `γ : ℙ¹_K → ℙ²_K` of degree `d` (`d = 1` lines,
`d = 2` conics) to the genus-2 K3 double plane `X_f : w² = f(x, y, z)`:
1. Homogeneity of degree `6` bounds `deg(f ∘ γ) ≤ 6d`, so any square root `g` of `f ∘ γ`
   automatically satisfies `deg(g) ≤ 3d`.
2. Over `ℂ` (algebraically closed), a nonzero polynomial `P` is a square iff every root
   has even multiplicity; and in any characteristic-zero field, a nonzero square has
   precisely two square roots `±g`.
3. Over `ℚ`, the monic square root of a monic polynomial `P₀ ∈ ℚ[t]` that is a square in
   `ℂ[t]` automatically lies in `ℚ[t]` by coefficient-by-coefficient induction, so
   `P = f ∘ γ` is a square in `ℚ[t]` iff it is a square in `ℂ[t]` and its leading
   coefficient is a square in `ℚ`.
-/

namespace OMA.S_mo_299637

private lemma pullbackSextic_natDegree_le (K : Type*) [CommRing K]
    (f : MvPolynomial (Fin 3) ℤ) (hf : f.IsHomogeneous 6) {d : ℕ} (γ : ParamCurve K d) :
    (pullbackSextic K f γ).natDegree ≤ 6 * d := by
  unfold pullbackSextic
  rw [MvPolynomial.eval₂_eq']
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun e he ↦ ?_
  have hdeg : ∑ i : Fin 3, e i = 6 := by
    have h1 := hf (MvPolynomial.mem_support_iff.mp he)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h1
  calc
    (Polynomial.C ((f.coeff e : ℤ) : K) * ∏ i : Fin 3, (γ.coords i) ^ e i).natDegree
        ≤ (Polynomial.C ((f.coeff e : ℤ) : K)).natDegree +
          (∏ i : Fin 3, (γ.coords i) ^ e i).natDegree := Polynomial.natDegree_mul_le
    _ = (∏ i : Fin 3, (γ.coords i) ^ e i).natDegree := by simp
    _ ≤ ∑ i : Fin 3, ((γ.coords i) ^ e i).natDegree := Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ i : Fin 3, e i * (γ.coords i).natDegree :=
        Finset.sum_le_sum fun i _ ↦ Polynomial.natDegree_pow_le
    _ ≤ ∑ i : Fin 3, e i * d :=
        Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left (e i) (γ.deg_le i)
    _ = (∑ i : Fin 3, e i) * d := (Finset.sum_mul _ _ _).symm
    _ = 6 * d := by rw [hdeg]

private lemma lift_mem_of_sq (K : Type*) [Field K]
    (f : MvPolynomial (Fin 3) ℤ) (hf : f.IsHomogeneous 6) {d : ℕ} (γ : ParamCurve K d)
    (hne : pullbackSextic K f γ ≠ 0) {g : Polynomial K} (hg : g ^ 2 = pullbackSextic K f γ) :
    g ∈ liftsOnK3 K f γ := by
  refine ⟨?_, hg⟩
  have hg0 : g ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hg
    exact hne hg.symm
  have h2deg : 2 * g.natDegree ≤ 6 * d := by
    have hsq : (g ^ 2).natDegree = 2 * g.natDegree := by
      rw [sq, Polynomial.natDegree_mul hg0 hg0, two_mul]
    rw [← hsq, hg]
    exact pullbackSextic_natDegree_le K f hf γ
  omega

private lemma lifts_eq_pair_of_mem (K : Type*) [Field K] [CharZero K]
    (f : MvPolynomial (Fin 3) ℤ) {d : ℕ} (γ : ParamCurve K d)
    (hne : pullbackSextic K f γ ≠ 0) {g : Polynomial K} (hg : g ∈ liftsOnK3 K f γ) :
    g ≠ -g ∧ liftsOnK3 K f γ = {g, -g} := by
  have hg0 : g ≠ 0 := by
    intro h0
    have hsq := hg.2
    rw [h0, zero_pow two_ne_zero] at hsq
    exact hne hsq.symm
  have hne_neg : g ≠ -g := by
    intro h
    have h2 : (2 : Polynomial K) * g = 0 := by
      have hadd : g + g = 0 := by
        calc g + g = g + -g := by nth_rw 2 [h]
        _ = 0 := add_neg_cancel g
      simpa [two_mul] using hadd
    have h2ne : (2 : Polynomial K) ≠ 0 := by
      intro hz
      have := congrArg (fun p ↦ p.coeff 0) hz
      simp at this
    exact (mul_ne_zero h2ne hg0) h2
  refine ⟨hne_neg, ?_⟩
  ext h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hh
    have hsub : (h - g) * (h + g) = 0 := by
      have hsq : h ^ 2 = g ^ 2 := hh.2.trans hg.2.symm
      calc (h - g) * (h + g) = h ^ 2 - g ^ 2 := by ring
      _ = 0 := sub_eq_zero.mpr hsq
    rcases mul_eq_zero.mp hsub with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  · rintro (rfl | rfl)
    · exact hg
    · refine ⟨?_, ?_⟩
      · simpa only [Polynomial.natDegree_neg] using hg.1
      · simpa only [neg_sq] using hg.2

private lemma pullbackSextic_baseChangeC (f : MvPolynomial (Fin 3) ℤ)
    {d : ℕ} (γ : ParamCurve ℚ d) :
    pullbackSextic ℂ f γ.baseChangeC = (pullbackSextic ℚ f γ).map (algebraMap ℚ ℂ) := by
  unfold pullbackSextic
  change MvPolynomial.eval₂ (Polynomial.C.comp (Int.castRingHom ℂ)) γ.baseChangeC.coords f =
    Polynomial.mapRingHom (algebraMap ℚ ℂ)
      (MvPolynomial.eval₂ (Polynomial.C.comp (Int.castRingHom ℚ)) γ.coords f)
  rw [MvPolynomial.hom_eval₂]
  congr 1
  ext n
  simp

private lemma complex_isSquare_iff_even_rootMultiplicity (P : Polynomial ℂ) (hP : P ≠ 0) :
    (∃ g : Polynomial ℂ, g ^ 2 = P) ↔ ∀ α : ℂ, Even (P.rootMultiplicity α) := by
  constructor
  · rintro ⟨g, rfl⟩ α
    have hg0 : g ≠ 0 := by
      intro h0
      rw [h0, zero_pow two_ne_zero] at hP
      exact hP rfl
    rw [sq, Polynomial.rootMultiplicity_mul (mul_ne_zero hg0 hg0)]
    exact ⟨g.rootMultiplicity α, rfl⟩
  · intro heven
    have hsplit : P.Splits := IsAlgClosed.splits P
    have hprod := hsplit.eq_prod_roots
    let m : Multiset ℂ :=
      P.roots.toFinset.sum fun a ↦ Multiset.replicate (P.rootMultiplicity a / 2) a
    have hroots : P.roots = m + m := by
      ext a
      rw [Multiset.count_add, Polynomial.count_roots]
      have hmcount : m.count a = P.rootMultiplicity a / 2 := by
        simp only [m, Multiset.count_sum', Multiset.count_replicate]
        by_cases ha : a ∈ P.roots.toFinset
        · rw [Finset.sum_eq_single a]
          · simp
          · intro b _ hba
            simp [hba]
          · intro hna
            exact absurd ha hna
        · rw [Finset.sum_eq_zero]
          · have h0 : P.rootMultiplicity a = 0 := by
              rw [← Polynomial.count_roots]
              exact Multiset.count_eq_zero.mpr (by simpa using ha)
            simp [h0]
          · intro b hb
            have hba : b ≠ a := fun h ↦ ha (h ▸ hb)
            simp [hba]
      rw [hmcount]
      rcases heven a with ⟨k, hk⟩
      omega
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq P.leadingCoeff Nat.zero_lt_two
    refine ⟨Polynomial.C c * (m.map fun a ↦ Polynomial.X - Polynomial.C a).prod, ?_⟩
    rw [mul_pow, ← Polynomial.C_pow, hc, sq, ← Multiset.prod_add, ← Multiset.map_add, ← hroots]
    exact hprod.symm

private lemma rat_monic_sq_of_complex_sq (P₀ : Polynomial ℚ)
    (h₀ : Polynomial ℂ) (hh₀ : h₀.Monic)
    (hsq : h₀ ^ 2 = P₀.map (algebraMap ℚ ℂ)) :
    ∃ g₀ : Polynomial ℚ, g₀ ^ 2 = P₀ := by
  set m := h₀.natDegree
  have hcoeff_rev : ∀ k : ℕ, k ≤ m → ∃ q : ℚ, algebraMap ℚ ℂ q = h₀.coeff (m - k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hkm
      by_cases hk0 : k = 0
      · subst hk0
        refine ⟨1, ?_⟩
        simp [m, hh₀.leadingCoeff]
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have hmul : (h₀ * h₀).coeff (2 * m - k) = algebraMap ℚ ℂ (P₀.coeff (2 * m - k)) := by
          rw [← sq, hsq, Polynomial.coeff_map]
        rw [Polynomial.coeff_mul] at hmul
        let S : Finset (ℕ × ℕ) := Finset.antidiagonal (2 * m - k)
        have hmem1 : (m, m - k) ∈ S := by
          rw [Finset.mem_antidiagonal]
          omega
        have hmem2 : (m - k, m) ∈ S := by
          rw [Finset.mem_antidiagonal]
          omega
        have hne12 : (m, m - k) ≠ (m - k, m) := by
          intro h
          have := congrArg Prod.fst h
          omega
        let S' : Finset (ℕ × ℕ) := (S.erase (m, m - k)).erase (m - k, m)
        have hsplit : ∑ p ∈ S, h₀.coeff p.1 * h₀.coeff p.2 =
            h₀.coeff m * h₀.coeff (m - k) + h₀.coeff (m - k) * h₀.coeff m +
              ∑ p ∈ S', h₀.coeff p.1 * h₀.coeff p.2 := by
          have h1 := Finset.add_sum_erase S (fun p ↦ h₀.coeff p.1 * h₀.coeff p.2) hmem1
          have hmem2' : (m - k, m) ∈ S.erase (m, m - k) := Finset.mem_erase.mpr ⟨hne12.symm, hmem2⟩
          have h2 := Finset.add_sum_erase (S.erase (m, m - k))
            (fun p ↦ h₀.coeff p.1 * h₀.coeff p.2) hmem2'
          rw [← h1, ← h2, add_assoc]
        have hterm_rat : ∀ p ∈ S', ∃ q : ℚ, algebraMap ℚ ℂ q = h₀.coeff p.1 * h₀.coeff p.2 := by
          intro p hp
          have hp_ne2 : p ≠ (m - k, m) := (Finset.mem_erase.mp hp).1
          have hp1 := Finset.mem_erase.mp (Finset.mem_erase.mp hp).2
          have hp_ne1 : p ≠ (m, m - k) := hp1.1
          have hsum : p.1 + p.2 = 2 * m - k := Finset.mem_antidiagonal.mp hp1.2
          by_cases hgt : m < p.1 ∨ m < p.2
          · refine ⟨0, ?_⟩
            rcases hgt with hgt1 | hgt2
            · simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt1]
            · simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt2]
          · rw [not_or, not_lt, not_lt] at hgt
            have hp1_lt : p.1 < m := by
              rcases lt_or_eq_of_le hgt.1 with hlt | heq
              · exact hlt
              · exfalso
                apply hp_ne1
                ext
                · exact heq
                · omega
            have hp2_lt : p.2 < m := by
              rcases lt_or_eq_of_le hgt.2 with hlt | heq
              · exact hlt
              · exfalso
                apply hp_ne2
                ext
                · omega
                · exact heq
            have h1_lt : m - p.1 < k := by omega
            have h2_lt : m - p.2 < k := by omega
            obtain ⟨q1, hq1⟩ := ih (m - p.1) h1_lt (Nat.sub_le m p.1)
            obtain ⟨q2, hq2⟩ := ih (m - p.2) h2_lt (Nat.sub_le m p.2)
            have hp1_eq : m - (m - p.1) = p.1 := by omega
            have hp2_eq : m - (m - p.2) = p.2 := by omega
            rw [hp1_eq] at hq1
            rw [hp2_eq] at hq2
            exact ⟨q1 * q2, by rw [map_mul, hq1, hq2]⟩
        have hsum_rat : ∃ s : ℚ, algebraMap ℚ ℂ s = ∑ p ∈ S', h₀.coeff p.1 * h₀.coeff p.2 := by
          classical
          refine ⟨∑ p ∈ S', if hp : p ∈ S' then Classical.choose (hterm_rat p hp) else 0, ?_⟩
          rw [map_sum]
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          simp only [dif_pos hp]
          exact Classical.choose_spec (hterm_rat p hp)
        obtain ⟨s, hs⟩ := hsum_rat
        have hlead : h₀.coeff m = 1 := hh₀.leadingCoeff
        rw [hsplit, hlead, one_mul, mul_one, ← hs] at hmul
        refine ⟨(P₀.coeff (2 * m - k) - s) / 2, ?_⟩
        rw [map_div₀, map_sub, map_ofNat]
        have h2c : (2 : ℂ) ≠ 0 := two_ne_zero
        apply (div_eq_iff h2c).mpr
        linear_combination -hmul
  have hcoeff : ∀ j : ℕ, ∃ q : ℚ, algebraMap ℚ ℂ q = h₀.coeff j := by
    intro j
    by_cases hjm : j ≤ m
    · obtain ⟨q, hq⟩ := hcoeff_rev (m - j) (Nat.sub_le m j)
      have hj : m - (m - j) = j := by omega
      rw [hj] at hq
      exact ⟨q, hq⟩
    · refine ⟨0, ?_⟩
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hjm)]
  let g₀ : Polynomial ℚ :=
    ∑ j ∈ Finset.range (m + 1), Polynomial.monomial j (Classical.choose (hcoeff j))
  have hg₀_map : g₀.map (algebraMap ℚ ℂ) = h₀ := by
    ext j
    rw [Polynomial.coeff_map]
    simp only [g₀, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hjm : j ≤ m
    · have hjmem : j ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hjm)
      rw [Finset.sum_eq_single j]
      · simp only [ite_true]
        exact Classical.choose_spec (hcoeff j)
      · intro b _ hbj
        simp [hbj]
      · intro hna
        exact absurd hjmem hna
    · rw [Finset.sum_eq_zero]
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hjm)]
      · intro b hb
        have hbj : b ≠ j := by
          have := Finset.mem_range.mp hb
          omega
        simp [hbj]
  refine ⟨g₀, ?_⟩
  apply Polynomial.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
  rw [Polynomial.map_pow, hg₀_map, hsq]

private lemma rat_isSquare_iff (P : Polynomial ℚ) (hP : P ≠ 0) :
    (∃ g : Polynomial ℚ, g ^ 2 = P) ↔
      (∀ α : ℂ, Even ((P.map (algebraMap ℚ ℂ)).rootMultiplicity α)) ∧
        ∃ r : ℚ, P.leadingCoeff = r ^ 2 := by
  have hPC : P.map (algebraMap ℚ ℂ) ≠ 0 := by
    intro h0
    apply hP
    apply Polynomial.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
    simpa using h0
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨?_, ⟨g.leadingCoeff, by rw [Polynomial.leadingCoeff_pow]⟩⟩
    exact (complex_isSquare_iff_even_rootMultiplicity _ hPC).mp
      ⟨g.map (algebraMap ℚ ℂ), by rw [← Polynomial.map_pow]⟩
  · rintro ⟨heven, ⟨r, hr⟩⟩
    obtain ⟨h, hh⟩ := (complex_isSquare_iff_even_rootMultiplicity _ hPC).mpr heven
    have hleadP : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
    have hh0 : h ≠ 0 := by
      intro h0
      rw [h0, zero_pow two_ne_zero] at hh
      exact hPC hh.symm
    have hleadh : h.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hh0
    let P₀ : Polynomial ℚ := Polynomial.C P.leadingCoeff⁻¹ * P
    let h₀ : Polynomial ℂ := Polynomial.C h.leadingCoeff⁻¹ * h
    have hh₀_monic : h₀.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        inv_mul_cancel₀ hleadh]
    have hlead_sq : h.leadingCoeff ^ 2 = algebraMap ℚ ℂ P.leadingCoeff := by
      have h1 := congrArg Polynomial.leadingCoeff hh
      rw [Polynomial.leadingCoeff_pow] at h1
      have h2 : (P.map (algebraMap ℚ ℂ)).leadingCoeff = algebraMap ℚ ℂ P.leadingCoeff :=
        Polynomial.leadingCoeff_map_of_injective (algebraMap ℚ ℂ).injective P
      exact h1.trans h2
    have hsq₀ : h₀ ^ 2 = P₀.map (algebraMap ℚ ℂ) := by
      simp only [h₀, P₀, mul_pow, ← Polynomial.C_pow, Polynomial.map_mul, Polynomial.map_C]
      rw [inv_pow, hlead_sq, ← map_inv₀, hh]
    obtain ⟨g₀, hg₀⟩ := rat_monic_sq_of_complex_sq P₀ h₀ hh₀_monic hsq₀
    refine ⟨Polynomial.C r * g₀, ?_⟩
    rw [mul_pow, ← Polynomial.C_pow, ← hr, hg₀]
    simp only [P₀, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hleadP, map_one, one_mul]

end OMA.S_mo_299637

theorem OMA.solution : type_of% @OMA.S_mo_299637.main := by
  intro f hf d
  refine ⟨?_, ?_⟩
  · intro γ hne
    have hiff : (OMA.S_mo_299637.liftsOnK3 ℂ f γ).Nonempty ↔
        OMA.S_mo_299637.IsTotallyTangent f γ := by
      constructor
      · rintro ⟨g, hg⟩
        exact (OMA.S_mo_299637.complex_isSquare_iff_even_rootMultiplicity _ hne).mp ⟨g, hg.2⟩
      · intro htan
        obtain ⟨g, hg⟩ :=
          (OMA.S_mo_299637.complex_isSquare_iff_even_rootMultiplicity _ hne).mpr htan
        exact ⟨g, OMA.S_mo_299637.lift_mem_of_sq ℂ f hf γ hne hg⟩
    refine ⟨hiff, ?_, ?_⟩
    · intro htan
      obtain ⟨g, hg⟩ := hiff.mpr htan
      exact ⟨g, -g, OMA.S_mo_299637.lifts_eq_pair_of_mem ℂ f γ hne hg⟩
    · intro hntan
      exact Set.not_nonempty_iff_eq_empty.mp fun hneL ↦ hntan (hiff.mp hneL)
  · intro γ hne
    have hiff : (OMA.S_mo_299637.liftsOnK3 ℚ f γ).Nonempty ↔
        OMA.S_mo_299637.IsTotallyTangent f γ.baseChangeC ∧
          ∃ r : ℚ, (OMA.S_mo_299637.pullbackSextic ℚ f γ).leadingCoeff = r ^ 2 := by
      constructor
      · rintro ⟨g, hg⟩
        have h := (OMA.S_mo_299637.rat_isSquare_iff _ hne).mp ⟨g, hg.2⟩
        refine ⟨?_, h.2⟩
        intro α
        rw [OMA.S_mo_299637.pullbackSextic_baseChangeC]
        exact h.1 α
      · rintro ⟨htan, hr⟩
        have htan' : ∀ α : ℂ,
            Even (((OMA.S_mo_299637.pullbackSextic ℚ f γ).map (algebraMap ℚ ℂ)).rootMultiplicity α) := by
          intro α
          rw [← OMA.S_mo_299637.pullbackSextic_baseChangeC]
          exact htan α
        obtain ⟨g, hg⟩ := (OMA.S_mo_299637.rat_isSquare_iff _ hne).mpr ⟨htan', hr⟩
        exact ⟨g, OMA.S_mo_299637.lift_mem_of_sq ℚ f hf γ hne hg⟩
    refine ⟨hiff, ?_⟩
    rintro ⟨g, hg⟩
    exact ⟨g, -g, OMA.S_mo_299637.lifts_eq_pair_of_mem ℚ f γ hne hg⟩
