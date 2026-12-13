import OMAStatements.S_mo_365060

namespace OMA.S_mo_365060

/-! ### Section 1: Univariate Polynomial Factoring & Root Bounds (over `ℤ` and `ℤ/pℤ`) -/

private def evalPolyZ (c : ℕ → ℤ) (m : ℕ) (t : ℤ) : ℤ :=
  ∑ s ∈ Finset.range (m + 1), c s * t ^ s

private lemma sub_pow_eq_mul_sum (t r : ℤ) (s : ℕ) :
    t ^ s - r ^ s = (t - r) * ∑ i ∈ Finset.range s, t ^ i * r ^ (s - 1 - i) := by
  induction s with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    have hshift :
        ∑ i ∈ Finset.range k, t ^ i * r ^ (k - i) =
          r * ∑ i ∈ Finset.range k, t ^ i * r ^ (k - 1 - i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hik : i < k := Finset.mem_range.mp hi
      have hsub : k - i = (k - 1 - i) + 1 := by omega
      rw [hsub, pow_succ']
      ring
    rw [mul_add, hshift]
    calc t ^ (k + 1) - r ^ (k + 1)
        = r * (t ^ k - r ^ k) + (t - r) * t ^ k := by rw [pow_succ', pow_succ']; ring
      _ = r * ((t - r) * ∑ i ∈ Finset.range k, t ^ i * r ^ (k - 1 - i)) + (t - r) * t ^ k := by
          rw [ih]
      _ = (t - r) * (r * ∑ i ∈ Finset.range k, t ^ i * r ^ (k - 1 - i)) + (t - r) * t ^ k := by
          ring

private lemma evalPolyZ_sub_eq_mul (c : ℕ → ℤ) (m : ℕ) (r : ℤ) :
    ∃ b : ℕ → ℤ, b m = c (m + 1) ∧
      ∀ t : ℤ, evalPolyZ c (m + 1) t - evalPolyZ c (m + 1) r = (t - r) * evalPolyZ b m t := by
  let b : ℕ → ℤ := fun i =>
    ∑ s ∈ Finset.Ico (i + 1) (m + 2), c s * r ^ (s - 1 - i)
  refine ⟨b, ?_, ?_⟩
  · simp [b]
  · intro t
    simp only [evalPolyZ, ← Finset.sum_sub_distrib]
    have h1 :
        ∑ s ∈ Finset.range (m + 2), (c s * t ^ s - c s * r ^ s) =
          (t - r) * ∑ s ∈ Finset.range (m + 2),
            ∑ i ∈ Finset.range s, c s * r ^ (s - 1 - i) * t ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hs : c s * t ^ s - c s * r ^ s = c s * (t ^ s - r ^ s) := by ring
      rw [hs, sub_pow_eq_mul_sum, ← mul_assoc, mul_comm (c s), mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1]
    congr 1
    have hswap :
        ∑ s ∈ Finset.range (m + 2), ∑ i ∈ Finset.range s, c s * r ^ (s - 1 - i) * t ^ i =
          ∑ i ∈ Finset.range (m + 1),
            (∑ s ∈ Finset.Ico (i + 1) (m + 2), c s * r ^ (s - 1 - i)) * t ^ i := by
      calc ∑ s ∈ Finset.range (m + 2), ∑ i ∈ Finset.range s, c s * r ^ (s - 1 - i) * t ^ i
          = ∑ s ∈ Finset.range (m + 2), ∑ i ∈ Finset.range (m + 1),
              if i < s then c s * r ^ (s - 1 - i) * t ^ i else 0 := by
            refine Finset.sum_congr rfl fun s hs => ?_
            have hs' : s ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext i
            simp only [Finset.mem_filter, Finset.mem_range]
            omega
        _ = ∑ i ∈ Finset.range (m + 1), ∑ s ∈ Finset.range (m + 2),
              if i < s then c s * r ^ (s - 1 - i) * t ^ i else 0 := Finset.sum_comm
        _ = ∑ i ∈ Finset.range (m + 1),
              (∑ s ∈ Finset.Ico (i + 1) (m + 2), c s * r ^ (s - 1 - i)) * t ^ i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul, ← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext s
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
            omega
    exact hswap

private lemma card_roots_int_le :
    ∀ (m : ℕ) (c : ℕ → ℤ) (S : Finset ℤ),
      c m ≠ 0 → (∀ t ∈ S, evalPolyZ c m t = 0) → S.card ≤ m := by
  intro m
  induction m with
  | zero =>
    intro c S hc hS
    have hE : S = ∅ := by
      ext t
      simp only [Finset.notMem_empty, iff_false]
      intro ht
      have h0 := hS t ht
      simp [evalPolyZ] at h0
      exact hc h0
    simp [hE]
  | succ k ih =>
    intro c S hc hS
    by_cases hne : S.Nonempty
    · rcases hne with ⟨r, hr⟩
      rcases evalPolyZ_sub_eq_mul c k r with ⟨b, hb_lead, hfac⟩
      have hsub : ∀ t ∈ S.erase r, evalPolyZ b k t = 0 := by
        intro t ht
        have htr : t ≠ r := (Finset.mem_erase.mp ht).1
        have htS : t ∈ S := (Finset.mem_erase.mp ht).2
        have h0 : (t - r) * evalPolyZ b k t = 0 := by
          rw [← hfac t, hS t htS, hS r hr, sub_self]
        exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr htr)
      have hcard := ih b (S.erase r) (by rwa [hb_lead]) hsub
      have hS_eq : S.card = (S.erase r).card + 1 := (Finset.card_erase_add_one hr).symm
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp

private lemma card_roots_prime_le :
    ∀ (m : ℕ) (p : ℕ) (c : ℕ → ℤ) (S : Finset (Fin p)),
      p.Prime → ¬ ((p : ℤ) ∣ c m) →
      (∀ t ∈ S, (p : ℤ) ∣ evalPolyZ c m (t.val : ℤ)) → S.card ≤ m := by
  intro m
  induction m with
  | zero =>
    intro p c S _ hc hS
    have hE : S = ∅ := by
      ext t
      simp only [Finset.notMem_empty, iff_false]
      intro ht
      have h0 := hS t ht
      simp [evalPolyZ] at h0
      exact hc h0
    simp [hE]
  | succ k ih =>
    intro p c S hp hc hS
    by_cases hne : S.Nonempty
    · rcases hne with ⟨r, hr⟩
      rcases evalPolyZ_sub_eq_mul c k (r.val : ℤ) with ⟨b, hb_lead, hfac⟩
      have hsub : ∀ t ∈ S.erase r, (p : ℤ) ∣ evalPolyZ b k (t.val : ℤ) := by
        intro t ht
        have htr : t ≠ r := (Finset.mem_erase.mp ht).1
        have htS : t ∈ S := (Finset.mem_erase.mp ht).2
        have hdvd : (p : ℤ) ∣ ((t.val : ℤ) - (r.val : ℤ)) * evalPolyZ b k (t.val : ℤ) := by
          rw [← hfac (t.val : ℤ)]
          exact dvd_sub (hS t htS) (hS r hr)
        have hndvd : ¬ ((p : ℤ) ∣ (t.val : ℤ) - (r.val : ℤ)) := by
          intro hdiv
          rcases hdiv with ⟨q, hq⟩
          have ht_lt : (t.val : ℤ) < (p : ℤ) := Int.ofNat_lt.mpr t.isLt
          have hr_lt : (r.val : ℤ) < (p : ℤ) := Int.ofNat_lt.mpr r.isLt
          have hq0 : q = 0 := by nlinarith
          rw [hq0, mul_zero] at hq
          have hval : t.val = r.val := by omega
          exact htr (Fin.ext hval)
        have hdvd_nat : p ∣ ((t.val : ℤ) - (r.val : ℤ)).natAbs * (evalPolyZ b k (t.val : ℤ)).natAbs := by
          rw [← Int.natAbs_mul]; exact Int.natCast_dvd.mp hdvd
        rcases hp.dvd_mul.mp hdvd_nat with h1 | h2
        · exact absurd (Int.natCast_dvd.mpr h1) hndvd
        · exact Int.natCast_dvd.mpr h2
      have hcard := ih p b (S.erase r) hp (by rwa [hb_lead]) hsub
      have hS_eq : S.card = (S.erase r).card + 1 := (Finset.card_erase_add_one hr).symm
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp

private def uniCoeffs (C : ℤ) (m : ℕ) (a : Fin m → ℤ) : ℕ → ℤ :=
  fun s => if h : s < m then a ⟨s, h⟩ else if s = m then C else 0

private lemma evalUniPoly_eq_evalPolyZ (C : ℤ) (m : ℕ) (a : Fin m → ℤ) (t : ℤ) :
    evalUniPoly C m a t = evalPolyZ (uniCoeffs C m a) m t := by
  unfold evalUniPoly evalPolyZ
  rw [Finset.sum_range_succ]
  have htop : uniCoeffs C m a m = C := by simp [uniCoeffs]
  rw [htop, add_comm]
  congr 1
  have h1 : ∀ s : Fin m, a s * t ^ s.val = uniCoeffs C m a s.val * t ^ s.val :=
    fun s => by simp [uniCoeffs, s.isLt]
  simp_rw [h1]
  exact Fin.sum_univ_eq_sum_range (fun s => uniCoeffs C m a s * t ^ s) m

private lemma card_uniRoots_int_le (C : ℤ) (m : ℕ) (a : Fin m → ℤ) (S : Finset ℤ)
    (hC : C ≠ 0) (hS : ∀ t ∈ S, evalUniPoly C m a t = 0) : S.card ≤ m := by
  apply card_roots_int_le m (uniCoeffs C m a) S
  · simp [uniCoeffs, hC]
  · intro t ht
    rw [← evalUniPoly_eq_evalPolyZ]
    exact hS t ht

/-! ### Section 2: Square-Free Divisibility & Part 1 (Square-Free Root Bound) -/

private lemma evalUniPoly_mod_dvd (C : ℤ) (m : ℕ) (a : Fin m → ℤ) (p : ℕ) (t₁ t₂ : ℤ)
    (h : (p : ℤ) ∣ t₁ - t₂) :
    (p : ℤ) ∣ evalUniPoly C m a t₁ - evalUniPoly C m a t₂ := by
  have hpow : ∀ s : ℕ, (p : ℤ) ∣ t₁ ^ s - t₂ ^ s := fun s => by
    rw [sub_pow_eq_mul_sum]
    exact dvd_mul_of_dvd_left h _
  unfold evalUniPoly
  have heq :
      (C * t₁ ^ m + ∑ s : Fin m, a s * t₁ ^ s.val) -
        (C * t₂ ^ m + ∑ s : Fin m, a s * t₂ ^ s.val) =
        C * (t₁ ^ m - t₂ ^ m) + ∑ s : Fin m, a s * (t₁ ^ s.val - t₂ ^ s.val) := by
    calc (C * t₁ ^ m + ∑ s : Fin m, a s * t₁ ^ s.val) -
          (C * t₂ ^ m + ∑ s : Fin m, a s * t₂ ^ s.val)
        = C * (t₁ ^ m - t₂ ^ m) +
            ((∑ s : Fin m, a s * t₁ ^ s.val) - ∑ s : Fin m, a s * t₂ ^ s.val) := by ring
      _ = C * (t₁ ^ m - t₂ ^ m) + ∑ s : Fin m, a s * (t₁ ^ s.val - t₂ ^ s.val) := by
          rw [← Finset.sum_sub_distrib]
          congr 1
          refine Finset.sum_congr rfl fun s _ => by ring
  rw [heq]
  apply dvd_add
  · exact dvd_mul_of_dvd_right (hpow m) C
  · exact Finset.dvd_sum fun s _ => dvd_mul_of_dvd_right (hpow s.val) (a s)

private lemma dvd_iff_forall_prime_dvd_of_squarefree :
    ∀ (q : ℕ), IsSquarefreeNat q →
      ∀ x : ℤ, (q : ℤ) ∣ x ↔ ∀ p : ℕ, p.Prime → p ∣ q → (p : ℤ) ∣ x := by
  intro q
  induction q using Nat.strongRecOn with
  | ind q ih =>
    intro hsq x
    constructor
    · intro hqx p _ hpq
      exact dvd_trans (Int.ofNat_dvd.mpr hpq) hqx
    · intro hall
      by_cases hq1 : q = 1
      · subst hq1; simp
      · have hq_gt : 1 < q := by have := hsq.1; omega
        let p := q.minFac
        have hp : p.Prime := Nat.minFac_prime (by omega)
        have hpq : p ∣ q := Nat.minFac_dvd q
        rcases hpq with ⟨q', hqq'⟩
        have hq'_pos : 0 < q' := by
          rcases Nat.eq_zero_or_pos q' with h0 | hpos
          · rw [h0, mul_zero] at hqq'; have := hsq.1; omega
          · exact hpos
        have hp_ndvd : ¬ p ∣ q' := by
          intro hdiv
          rcases hdiv with ⟨r, hr⟩
          apply hsq.2 p hp
          refine ⟨r, ?_⟩
          rw [hqq', hr]; ring
        have hcop : Nat.Coprime p q' := (hp.coprime_iff_not_dvd).mpr hp_ndvd
        have hsq' : IsSquarefreeNat q' := by
          refine ⟨hq'_pos, fun r hr hdiv => hsq.2 r hr ?_⟩
          rw [hqq']
          exact dvd_mul_of_dvd_right hdiv p
        have hq'_lt : q' < q := by
          have hp2 : 2 ≤ p := hp.two_le
          nlinarith
        have hpx : (p : ℤ) ∣ x := hall p hp ⟨q', hqq'⟩
        have hq'x : (q' : ℤ) ∣ x := (ih q' hq'_lt hsq' x).mpr fun r hr hrq' =>
          hall r hr (by rw [hqq']; exact dvd_mul_of_dvd_right hrq' p)
        have hcopZ : IsCoprime (p : ℤ) (q' : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
        rw [hqq', Nat.cast_mul]
        exact hcopZ.mul_dvd hpx hq'x

private lemma mem_uniModRoots {C : ℤ} {m : ℕ} {a : Fin m → ℤ} {q : ℕ} {t : Fin q} :
    t ∈ uniModRoots C m a q ↔
      ∀ p : ℕ, p.Prime → p ∣ q → (p : ℤ) ∣ evalUniPoly C m a (t.val : ℤ) := by
  classical
  simp [uniModRoots]

private lemma uniModRoots_card_prime (C : ℤ) (m : ℕ) (a : Fin m → ℤ) (p : ℕ)
    (hm : 1 ≤ m) (hp : p.Prime) :
    (uniModRoots C m a p).card ≤ Nat.gcd C.natAbs p * m := by
  by_cases hdiv : p ∣ C.natAbs
  · have hgcd : Nat.gcd C.natAbs p = p := Nat.gcd_eq_right hdiv
    rw [hgcd]
    calc (uniModRoots C m a p).card ≤ (Finset.univ : Finset (Fin p)).card :=
          Finset.card_le_univ _
      _ = p := by simp
      _ = p * 1 := (mul_one p).symm
      _ ≤ p * m := Nat.mul_le_mul_left p hm
  · have hcop : Nat.Coprime C.natAbs p := (hp.coprime_iff_not_dvd.mpr hdiv).symm
    rw [hcop.gcd_eq_one, one_mul]
    have hndvdZ : ¬ ((p : ℤ) ∣ C) := by
      intro h
      exact hdiv (Int.ofNat_dvd_left.mp h)
    apply card_roots_prime_le m p (uniCoeffs C m a) (uniModRoots C m a p) hp
    · simp [uniCoeffs, hndvdZ]
    · intro t ht
      rw [← evalUniPoly_eq_evalPolyZ]
      exact (mem_uniModRoots.mp ht) p hp dvd_rfl

private lemma uniModRoots_card_mul (C : ℤ) (m : ℕ) (a : Fin m → ℤ) (q₁ q₂ : ℕ)
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hcop : Nat.Coprime q₁ q₂) :
    (uniModRoots C m a (q₁ * q₂)).card ≤
      (uniModRoots C m a q₁).card * (uniModRoots C m a q₂).card := by
  classical
  let f : Fin (q₁ * q₂) → Fin q₁ × Fin q₂ :=
    fun t => (⟨t.val % q₁, Nat.mod_lt t.val hq₁⟩, ⟨t.val % q₂, Nat.mod_lt t.val hq₂⟩)
  have hmaps : ∀ t ∈ uniModRoots C m a (q₁ * q₂),
      f t ∈ uniModRoots C m a q₁ ×ˢ uniModRoots C m a q₂ := by
    intro t ht
    have ht' := mem_uniModRoots.mp ht
    rw [Finset.mem_product]
    constructor
    · rw [mem_uniModRoots]
      intro p hp hpq₁
      have h1 : (p : ℤ) ∣ evalUniPoly C m a (t.val : ℤ) :=
        ht' p hp (dvd_mul_of_dvd_left hpq₁ q₂)
      have hmod : (p : ℤ) ∣ (t.val : ℤ) - ((t.val % q₁ : ℕ) : ℤ) := by
        have hq : (q₁ : ℤ) ∣ (t.val : ℤ) - ((t.val % q₁ : ℕ) : ℤ) := by
          refine ⟨(t.val / q₁ : ℕ), ?_⟩
          have hdiv : (q₁ : ℤ) * ((t.val / q₁ : ℕ) : ℤ) + ((t.val % q₁ : ℕ) : ℤ) = (t.val : ℤ) := by
            exact_mod_cast Nat.div_add_mod t.val q₁
          linarith
        exact dvd_trans (Int.ofNat_dvd.mpr hpq₁) hq
      have hdiff := evalUniPoly_mod_dvd C m a p (t.val : ℤ) ((t.val % q₁ : ℕ) : ℤ) hmod
      have hsub := dvd_sub h1 hdiff
      have hsub' : (p : ℤ) ∣ evalUniPoly C m a ((t.val % q₁ : ℕ) : ℤ) := by
        simpa only [sub_sub_cancel] using hsub
      exact hsub'
    · rw [mem_uniModRoots]
      intro p hp hpq₂
      have h1 : (p : ℤ) ∣ evalUniPoly C m a (t.val : ℤ) :=
        ht' p hp (dvd_mul_of_dvd_right hpq₂ q₁)
      have hmod : (p : ℤ) ∣ (t.val : ℤ) - ((t.val % q₂ : ℕ) : ℤ) := by
        have hq : (q₂ : ℤ) ∣ (t.val : ℤ) - ((t.val % q₂ : ℕ) : ℤ) := by
          refine ⟨(t.val / q₂ : ℕ), ?_⟩
          have hdiv : (q₂ : ℤ) * ((t.val / q₂ : ℕ) : ℤ) + ((t.val % q₂ : ℕ) : ℤ) = (t.val : ℤ) := by
            exact_mod_cast Nat.div_add_mod t.val q₂
          linarith
        exact dvd_trans (Int.ofNat_dvd.mpr hpq₂) hq
      have hdiff := evalUniPoly_mod_dvd C m a p (t.val : ℤ) ((t.val % q₂ : ℕ) : ℤ) hmod
      have hsub := dvd_sub h1 hdiff
      have hsub' : (p : ℤ) ∣ evalUniPoly C m a ((t.val % q₂ : ℕ) : ℤ) := by
        simpa only [sub_sub_cancel] using hsub
      exact hsub'
  have hinj : Set.InjOn f (uniModRoots C m a (q₁ * q₂) : Set (Fin (q₁ * q₂))) := by
    intro t₁ _ t₂ _ hfeq
    have hm1 : t₁.val % q₁ = t₂.val % q₁ := congr_arg (fun z => z.1.val) hfeq
    have hm2 : t₁.val % q₂ = t₂.val % q₂ := congr_arg (fun z => z.2.val) hfeq
    have hd1 : (q₁ : ℤ) ∣ (t₁.val : ℤ) - (t₂.val : ℤ) := by
      refine ⟨((t₁.val / q₁ : ℕ) : ℤ) - ((t₂.val / q₁ : ℕ) : ℤ), ?_⟩
      have h1 : (q₁ : ℤ) * ((t₁.val / q₁ : ℕ) : ℤ) + ((t₁.val % q₁ : ℕ) : ℤ) = (t₁.val : ℤ) := by
        exact_mod_cast Nat.div_add_mod t₁.val q₁
      have h2 : (q₁ : ℤ) * ((t₂.val / q₁ : ℕ) : ℤ) + ((t₂.val % q₁ : ℕ) : ℤ) = (t₂.val : ℤ) := by
        exact_mod_cast Nat.div_add_mod t₂.val q₁
      have hm1Z : ((t₁.val % q₁ : ℕ) : ℤ) = ((t₂.val % q₁ : ℕ) : ℤ) := by exact_mod_cast hm1
      linarith
    have hd2 : (q₂ : ℤ) ∣ (t₁.val : ℤ) - (t₂.val : ℤ) := by
      refine ⟨((t₁.val / q₂ : ℕ) : ℤ) - ((t₂.val / q₂ : ℕ) : ℤ), ?_⟩
      have h1 : (q₂ : ℤ) * ((t₁.val / q₂ : ℕ) : ℤ) + ((t₁.val % q₂ : ℕ) : ℤ) = (t₁.val : ℤ) := by
        exact_mod_cast Nat.div_add_mod t₁.val q₂
      have h2 : (q₂ : ℤ) * ((t₂.val / q₂ : ℕ) : ℤ) + ((t₂.val % q₂ : ℕ) : ℤ) = (t₂.val : ℤ) := by
        exact_mod_cast Nat.div_add_mod t₂.val q₂
      have hm2Z : ((t₁.val % q₂ : ℕ) : ℤ) = ((t₂.val % q₂ : ℕ) : ℤ) := by exact_mod_cast hm2
      linarith
    have hcopZ : IsCoprime (q₁ : ℤ) (q₂ : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
    rcases hcopZ.mul_dvd hd1 hd2 with ⟨k, hk⟩
    have ht1 : (t₁.val : ℤ) < (q₁ * q₂ : ℕ) := Int.ofNat_lt.mpr t₁.isLt
    have ht2 : (t₂.val : ℤ) < (q₁ * q₂ : ℕ) := Int.ofNat_lt.mpr t₂.isLt
    have hk0 : k = 0 := by
      push_cast at ht1 ht2
      nlinarith
    rw [hk0, mul_zero] at hk
    exact Fin.ext (by omega)
  calc (uniModRoots C m a (q₁ * q₂)).card
      ≤ (uniModRoots C m a q₁ ×ˢ uniModRoots C m a q₂).card :=
        Finset.card_le_card_of_injOn f hmaps hinj
    _ = (uniModRoots C m a q₁).card * (uniModRoots C m a q₂).card := Finset.card_product _ _

private lemma part1 :
    ∀ (C : ℤ) (m : ℕ) (a : Fin m → ℤ) (q : ℕ),
      C ≠ 0 → 1 ≤ m → IsSquarefreeNat q →
      (uniModRoots C m a q).card ≤ Nat.gcd C.natAbs q * m ^ q.primeFactors.card := by
  intro C m a q _ hm
  induction q using Nat.strongRecOn with
  | ind q ih =>
    intro hsq
    by_cases hq1 : q = 1
    · subst hq1
      simp only [Nat.gcd_one_right, Nat.primeFactors_one, Finset.card_empty, pow_zero, mul_one]
      calc (uniModRoots C m a 1).card ≤ (Finset.univ : Finset (Fin 1)).card :=
            Finset.card_le_univ _
        _ = 1 := by simp
    · have hq_gt : 1 < q := by have := hsq.1; omega
      let p := q.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      rcases Nat.minFac_dvd q with ⟨q', hqq'⟩
      have hq'_pos : 0 < q' := by
        rcases Nat.eq_zero_or_pos q' with h0 | hpos
        · rw [h0, mul_zero] at hqq'; have := hsq.1; omega
        · exact hpos
      have hp_ndvd : ¬ p ∣ q' := by
        intro hdiv
        rcases hdiv with ⟨r, hr⟩
        apply hsq.2 p hp
        refine ⟨r, ?_⟩
        rw [hqq', hr]; ring
      have hcop : Nat.Coprime p q' := (hp.coprime_iff_not_dvd).mpr hp_ndvd
      have hsq' : IsSquarefreeNat q' := by
        refine ⟨hq'_pos, fun r hr hdiv => hsq.2 r hr ?_⟩
        rw [hqq']; exact dvd_mul_of_dvd_right hdiv p
      have hq'_lt : q' < q := by have := hp.two_le; nlinarith
      have hpf : (p * q').primeFactors.card = 1 + q'.primeFactors.card := by
        rw [Nat.primeFactors_mul hp.ne_zero (Nat.pos_iff_ne_zero.mp hq'_pos), hp.primeFactors,
          Finset.card_union_of_disjoint]
        · simp
        · rw [Finset.disjoint_singleton_left, Nat.mem_primeFactors]
          intro hmem
          exact hp_ndvd hmem.2.1
      have hgcd : Nat.gcd C.natAbs (p * q') = Nat.gcd C.natAbs p * Nat.gcd C.natAbs q' :=
        hcop.gcd_mul C.natAbs
      rw [hqq', hpf, pow_add, pow_one, hgcd]
      calc (uniModRoots C m a (p * q')).card
          ≤ (uniModRoots C m a p).card * (uniModRoots C m a q').card :=
            uniModRoots_card_mul C m a p q' hp.pos hq'_pos hcop
        _ ≤ (Nat.gcd C.natAbs p * m) * (Nat.gcd C.natAbs q' * m ^ q'.primeFactors.card) :=
            Nat.mul_le_mul (uniModRoots_card_prime C m a p hm hp) (ih q' hq'_lt hsq')
        _ = Nat.gcd C.natAbs p * Nat.gcd C.natAbs q' * (m * m ^ q'.primeFactors.card) := by ring

/-! ### Section 3: Elementary Divisor, `D^{ω(q)}`, and Reciprocal-Power Sum Bounds -/

private lemma squarefree_eq_prod_primeFactors :
    ∀ (q : ℕ), IsSquarefreeNat q → q = ∏ p ∈ q.primeFactors, p := by
  intro q
  induction q using Nat.strongRecOn with
  | ind q ih =>
    intro hsq
    by_cases hq1 : q = 1
    · subst hq1; simp
    · have hq_gt : 1 < q := by have := hsq.1; omega
      let p := q.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      rcases Nat.minFac_dvd q with ⟨q', hqq'⟩
      have hq'_pos : 0 < q' := by
        rcases Nat.eq_zero_or_pos q' with h0 | hpos
        · rw [h0, mul_zero] at hqq'; have := hsq.1; omega
        · exact hpos
      have hp_ndvd : ¬ p ∣ q' := by
        intro hdiv; rcases hdiv with ⟨r, hr⟩
        exact hsq.2 p hp ⟨r, by rw [hqq', hr]; ring⟩
      have hsq' : IsSquarefreeNat q' :=
        ⟨hq'_pos, fun r hr hdiv => hsq.2 r hr (by rw [hqq']; exact dvd_mul_of_dvd_right hdiv p)⟩
      have hq'_lt : q' < q := by have := hp.two_le; nlinarith
      rw [hqq', Nat.primeFactors_mul hp.ne_zero (Nat.pos_iff_ne_zero.mp hq'_pos), hp.primeFactors,
        Finset.prod_union]
      · simp only [Finset.prod_singleton]
        exact congr_arg (p * ·) (ih q' hq'_lt hsq')
      · rw [Finset.disjoint_singleton_left, Nat.mem_primeFactors]
        exact fun h => hp_ndvd h.2.1

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (y : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ y = ∏ i ∈ s, (f i) ^ y := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s' ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons,
      Real.mul_rpow (hf a (Finset.mem_cons_self a s'))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_cons_of_mem hi)),
      ih (fun i hi => hf i (Finset.mem_cons_of_mem hi))]

private lemma pow_omega_le_rpow (D : ℕ) (hD : 1 ≤ D) (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ q : ℕ, IsSquarefreeNat q →
      (D : ℝ) ^ q.primeFactors.card ≤ K * (q : ℝ) ^ δ := by
  let P₀ : ℕ := Nat.ceil ((D : ℝ) ^ (1 / δ)) + 1
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  refine ⟨(D : ℝ) ^ P₀, pow_pos hD_pos P₀, fun q hsq => ?_⟩
  classical
  have hq_prod : (q : ℝ) = ∏ p ∈ q.primeFactors, (p : ℝ) := by
    conv_lhs => rw [squarefree_eq_prod_primeFactors q hsq]
    rw [Nat.cast_prod]
  have hq_rpow : (q : ℝ) ^ δ = ∏ p ∈ q.primeFactors, (p : ℝ) ^ δ := by
    rw [hq_prod, finset_prod_rpow _ _ _ (fun p _ => Nat.cast_nonneg p)]
  let S₁ := q.primeFactors.filter (fun p => p < P₀)
  let S₂ := q.primeFactors.filter (fun p => ¬ p < P₀)
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hunion : S₁ ∪ S₂ = q.primeFactors := Finset.filter_union_filter_not_eq _ _
  have hcard : q.primeFactors.card = S₁.card + S₂.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hS₁_card : S₁.card ≤ P₀ := by
    calc S₁.card ≤ (Finset.range P₀).card := Finset.card_le_card fun p hp =>
          Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
      _ = P₀ := Finset.card_range P₀
  have hS₁_pow : (D : ℝ) ^ S₁.card ≤ (D : ℝ) ^ P₀ :=
    pow_le_pow_right₀ hD_ge1 hS₁_card
  have hS₁_prod : (1 : ℝ) ≤ ∏ p ∈ S₁, (p : ℝ) ^ δ := by
    refine Finset.one_le_prod fun p hp => ?_
    have hp_prime : p.Prime := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.one_le
    exact Real.one_le_rpow hp1 hδ.le
  have hS₂_prod : (D : ℝ) ^ S₂.card ≤ ∏ p ∈ S₂, (p : ℝ) ^ δ := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod (fun _ _ => hD_pos.le) fun p hp => ?_
    have hp_ge : P₀ ≤ p := Nat.le_of_not_lt (Finset.mem_filter.mp hp).2
    have hceil : (D : ℝ) ^ (1 / δ) ≤ (p : ℝ) := by
      have h1 : (D : ℝ) ^ (1 / δ) ≤ (Nat.ceil ((D : ℝ) ^ (1 / δ)) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil ((D : ℝ) ^ (1 / δ)) : ℝ) ≤ (P₀ : ℝ) := by
        simp only [P₀, Nat.cast_add, Nat.cast_one]; linarith
      have h3 : (P₀ : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge
      linarith
    calc (D : ℝ) = ((D : ℝ) ^ (1 / δ)) ^ δ := by
          rw [← Real.rpow_mul hD_pos.le, one_div_mul_cancel hδ.ne', Real.rpow_one]
      _ ≤ (p : ℝ) ^ δ := Real.rpow_le_rpow (Real.rpow_nonneg hD_pos.le _) hceil hδ.le
  rw [hcard, pow_add, hq_rpow, ← hunion, Finset.prod_union hdisj]
  have hmul : (D : ℝ) ^ S₁.card * (D : ℝ) ^ S₂.card ≤
      ((D : ℝ) ^ P₀ * ∏ p ∈ S₁, (p : ℝ) ^ δ) * ∏ p ∈ S₂, (p : ℝ) ^ δ := by
    apply mul_le_mul
    · calc (D : ℝ) ^ S₁.card = (D : ℝ) ^ S₁.card * 1 := (mul_one _).symm
        _ ≤ (D : ℝ) ^ P₀ * ∏ p ∈ S₁, (p : ℝ) ^ δ :=
          mul_le_mul hS₁_pow hS₁_prod zero_le_one (pow_nonneg hD_pos.le _)
    · exact hS₂_prod
    · exact pow_nonneg hD_pos.le _
    · exact mul_nonneg (pow_nonneg hD_pos.le _) (le_trans zero_le_one hS₁_prod)
  linarith [show ((D : ℝ) ^ P₀ * ∏ p ∈ S₁, (p : ℝ) ^ δ) * ∏ p ∈ S₂, (p : ℝ) ^ δ =
      (D : ℝ) ^ P₀ * ((∏ p ∈ S₁, (p : ℝ) ^ δ) * ∏ p ∈ S₂, (p : ℝ) ^ δ) by ring]

private lemma nat_eq_prod_primeFactors_pow (E : ℕ) (hE : 0 < E) :
    E = ∏ p ∈ E.primeFactors, p ^ (E.factorization p) := by
  have h := Nat.prod_factorization_pow_eq_self (Nat.pos_iff_ne_zero.mp hE)
  simpa [Finsupp.prod, Nat.support_factorization] using h.symm

private lemma card_divisors_le_prod_factorization (E : ℕ) (hE : 0 < E) :
    E.divisors.card ≤ ∏ p ∈ E.primeFactors, (E.factorization p + 1) := by
  classical
  have hE0 : E ≠ 0 := Nat.pos_iff_ne_zero.mp hE
  let f : ℕ → (p : E.primeFactors) → Fin (E.factorization p.val + 1) :=
    fun d p =>
      if h : d.factorization p.val ≤ E.factorization p.val then
        ⟨d.factorization p.val, Nat.lt_succ_of_le h⟩
      else ⟨0, Nat.succ_pos _⟩
  have hinj : Set.InjOn f (E.divisors : Set ℕ) := by
    intro d₁ hd₁ d₂ hd₂ hfeq
    have h1 : d₁ ∣ E := (Nat.mem_divisors.mp hd₁).1
    have h2 : d₂ ∣ E := (Nat.mem_divisors.mp hd₂).1
    have hd₁0 : d₁ ≠ 0 := ne_zero_of_dvd_ne_zero hE0 h1
    have hd₂0 : d₂ ≠ 0 := ne_zero_of_dvd_ne_zero hE0 h2
    have hle1 : d₁.factorization ≤ E.factorization :=
      (Nat.factorization_le_iff_dvd hd₁0 hE0).mpr h1
    have hle2 : d₂.factorization ≤ E.factorization :=
      (Nat.factorization_le_iff_dvd hd₂0 hE0).mpr h2
    have hfac_eq : d₁.factorization = d₂.factorization := by
      ext p
      by_cases hp : p ∈ E.primeFactors
      · have hval := congr_arg (fun g => (g ⟨p, hp⟩).val) hfeq
        simp only [f, hle1 p, hle2 p, ↓reduceDIte] at hval
        exact hval
      · have hEp0 : E.factorization p = 0 := by
          rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact hp
        have h10 : d₁.factorization p = 0 := Nat.eq_zero_of_le_zero (by rw [← hEp0]; exact hle1 p)
        have h20 : d₂.factorization p = 0 := Nat.eq_zero_of_le_zero (by rw [← hEp0]; exact hle2 p)
        rw [h10, h20]
    have h1eq := Nat.prod_factorization_pow_eq_self hd₁0
    have h2eq := Nat.prod_factorization_pow_eq_self hd₂0
    rw [← h1eq, ← h2eq, hfac_eq]
  have hle : E.divisors.card ≤ Fintype.card ((p : E.primeFactors) → Fin (E.factorization p.val + 1)) :=
    Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
  rw [Fintype.card_pi] at hle
  simpa [Finset.prod_attach E.primeFactors (fun p => E.factorization p + 1)] using hle

private lemma card_divisors_le_rpow (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ E : ℕ, 0 < E → (E.divisors.card : ℝ) ≤ K * (E : ℝ) ^ δ := by
  let P₀ : ℕ := Nat.ceil ((2 : ℝ) ^ (1 / δ)) + 1
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  let Cδ : ℝ := 1 + 1 / (δ * Real.log 2)
  have hCδ_pos : 0 < Cδ := by positivity
  have hCδ_ge1 : 1 ≤ Cδ := by
    have : 0 < 1 / (δ * Real.log 2) := by positivity
    linarith
  have hsmall : ∀ (p e : ℕ), 2 ≤ p → ((e + 1 : ℕ) : ℝ) ≤ Cδ * (p : ℝ) ^ ((e : ℝ) * δ) := by
    intro p e hp2
    have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    have hpow : (2 : ℝ) ^ ((e : ℝ) * δ) ≤ (p : ℝ) ^ ((e : ℝ) * δ) :=
      Real.rpow_le_rpow (by norm_num) hp_ge2 (mul_nonneg (Nat.cast_nonneg e) hδ.le)
    have hexp : 1 + (e : ℝ) * δ * Real.log 2 ≤ (2 : ℝ) ^ ((e : ℝ) * δ) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 := Real.add_one_le_exp (Real.log 2 * ((e : ℝ) * δ))
      linarith
    have hmul : ((e + 1 : ℕ) : ℝ) ≤ Cδ * (1 + (e : ℝ) * δ * Real.log 2) := by
      push_cast
      have hd_ne : δ * Real.log 2 ≠ 0 := (mul_pos hδ hlog2).ne'
      have hcalc : Cδ * (1 + (e : ℝ) * δ * Real.log 2) =
          1 + (e : ℝ) + (e : ℝ) * (δ * Real.log 2) + 1 / (δ * Real.log 2) := by
        simp only [Cδ]
        have h1 : (1 / (δ * Real.log 2)) * ((e : ℝ) * δ * Real.log 2) = (e : ℝ) := by
          calc (1 / (δ * Real.log 2)) * ((e : ℝ) * δ * Real.log 2)
              = (e : ℝ) * ((δ * Real.log 2) / (δ * Real.log 2)) := by ring
            _ = (e : ℝ) * 1 := by rw [div_self hd_ne]
            _ = (e : ℝ) := mul_one _
        calc (1 + 1 / (δ * Real.log 2)) * (1 + (e : ℝ) * δ * Real.log 2)
            = 1 + (e : ℝ) * δ * Real.log 2 + 1 / (δ * Real.log 2) +
                (1 / (δ * Real.log 2)) * ((e : ℝ) * δ * Real.log 2) := by ring
          _ = 1 + (e : ℝ) + (e : ℝ) * (δ * Real.log 2) + 1 / (δ * Real.log 2) := by
              rw [h1]; ring
      rw [hcalc]
      have hnonneg1 : 0 ≤ (e : ℝ) * (δ * Real.log 2) := by positivity
      have hnonneg2 : 0 ≤ 1 / (δ * Real.log 2) := by positivity
      linarith
    calc ((e + 1 : ℕ) : ℝ) ≤ Cδ * (1 + (e : ℝ) * δ * Real.log 2) := hmul
      _ ≤ Cδ * (2 : ℝ) ^ ((e : ℝ) * δ) := mul_le_mul_of_nonneg_left hexp hCδ_pos.le
      _ ≤ Cδ * (p : ℝ) ^ ((e : ℝ) * δ) := mul_le_mul_of_nonneg_left hpow hCδ_pos.le
  have hlarge : ∀ (p e : ℕ), P₀ ≤ p → ((e + 1 : ℕ) : ℝ) ≤ (p : ℝ) ^ ((e : ℝ) * δ) := by
    intro p e hp
    have h2e : ((e + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ e := by
      have : e + 1 ≤ 2 ^ e := by
        induction e with
        | zero => simp
        | succ n ihn =>
          have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
          rw [pow_succ]; omega
      exact_mod_cast this
    have hp_ge : (2 : ℝ) ≤ (p : ℝ) ^ δ := by
      have h1 : (2 : ℝ) ^ (1 / δ) ≤ (p : ℝ) := by
        have ha : (2 : ℝ) ^ (1 / δ) ≤ (Nat.ceil ((2 : ℝ) ^ (1 / δ)) : ℝ) := Nat.le_ceil _
        have hb : (Nat.ceil ((2 : ℝ) ^ (1 / δ)) : ℝ) ≤ (P₀ : ℝ) := by
          simp only [P₀, Nat.cast_add, Nat.cast_one]; linarith
        have hc : (P₀ : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
        linarith
      calc (2 : ℝ) = ((2 : ℝ) ^ (1 / δ)) ^ δ := by
            rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hδ.ne', Real.rpow_one]
        _ ≤ (p : ℝ) ^ δ := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) h1 hδ.le
    calc ((e + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ e := h2e
      _ ≤ ((p : ℝ) ^ δ) ^ e := pow_le_pow_left₀ (by norm_num) hp_ge e
      _ = (p : ℝ) ^ ((e : ℝ) * δ) := by
          rw [← Real.rpow_natCast ((p : ℝ) ^ δ) e, ← Real.rpow_mul (Nat.cast_nonneg p), mul_comm]
  refine ⟨Cδ ^ P₀, pow_pos hCδ_pos P₀, fun E hE => ?_⟩
  classical
  have hcard : (E.divisors.card : ℝ) ≤ ∏ p ∈ E.primeFactors, ((E.factorization p + 1 : ℕ) : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast card_divisors_le_prod_factorization E hE
  have hErpow : (E : ℝ) ^ δ = ∏ p ∈ E.primeFactors, (p : ℝ) ^ ((E.factorization p : ℝ) * δ) := by
    have hEprod : (E : ℝ) = ∏ p ∈ E.primeFactors, ((p : ℝ) ^ (E.factorization p)) := by
      conv_lhs => rw [nat_eq_prod_primeFactors_pow E hE]
      simp only [Nat.cast_prod, Nat.cast_pow]
    rw [hEprod, finset_prod_rpow _ _ _ (fun p _ => pow_nonneg (Nat.cast_nonneg p) _)]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← Real.rpow_natCast (p : ℝ) (E.factorization p), ← Real.rpow_mul (Nat.cast_nonneg p)]
  let S₁ := E.primeFactors.filter (fun p => p < P₀)
  let S₂ := E.primeFactors.filter (fun p => ¬ p < P₀)
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hunion : S₁ ∪ S₂ = E.primeFactors := Finset.filter_union_filter_not_eq _ _
  have hS₁_card : S₁.card ≤ P₀ := by
    calc S₁.card ≤ (Finset.range P₀).card := Finset.card_le_card fun p hp =>
          Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
      _ = P₀ := Finset.card_range P₀
  have h1 : ∏ p ∈ S₁, ((E.factorization p + 1 : ℕ) : ℝ) ≤
      Cδ ^ P₀ * ∏ p ∈ S₁, (p : ℝ) ^ ((E.factorization p : ℝ) * δ) := by
    calc ∏ p ∈ S₁, ((E.factorization p + 1 : ℕ) : ℝ)
        ≤ ∏ p ∈ S₁, (Cδ * (p : ℝ) ^ ((E.factorization p : ℝ) * δ)) := by
          refine Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun p hp => ?_
          have hp_prime : p.Prime := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1
          exact hsmall p (E.factorization p) hp_prime.two_le
      _ = Cδ ^ S₁.card * ∏ p ∈ S₁, (p : ℝ) ^ ((E.factorization p : ℝ) * δ) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const]
      _ ≤ Cδ ^ P₀ * ∏ p ∈ S₁, (p : ℝ) ^ ((E.factorization p : ℝ) * δ) := by
          apply mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hCδ_ge1 hS₁_card)
          exact Finset.prod_nonneg fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _
  have h2 : ∏ p ∈ S₂, ((E.factorization p + 1 : ℕ) : ℝ) ≤
      ∏ p ∈ S₂, (p : ℝ) ^ ((E.factorization p : ℝ) * δ) := by
    refine Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun p hp => ?_
    exact hlarge p (E.factorization p) (Nat.le_of_not_lt (Finset.mem_filter.mp hp).2)
  rw [hErpow, ← hunion, Finset.prod_union hdisj]
  have hcard' : (E.divisors.card : ℝ) ≤
      (∏ p ∈ S₁, ((E.factorization p + 1 : ℕ) : ℝ)) *
        (∏ p ∈ S₂, ((E.factorization p + 1 : ℕ) : ℝ)) := by
    rw [← Finset.prod_union hdisj, hunion]; exact hcard
  calc (E.divisors.card : ℝ)
      ≤ (∏ p ∈ S₁, ((E.factorization p + 1 : ℕ) : ℝ)) *
          (∏ p ∈ S₂, ((E.factorization p + 1 : ℕ) : ℝ)) := hcard'
    _ ≤ (Cδ ^ P₀ * ∏ p ∈ S₁, (p : ℝ) ^ ((E.factorization p : ℝ) * δ)) *
          (∏ p ∈ S₂, (p : ℝ) ^ ((E.factorization p : ℝ) * δ)) :=
        mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
          (mul_nonneg (pow_nonneg hCδ_pos.le _)
            (Finset.prod_nonneg fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _))
    _ = Cδ ^ P₀ * ((∏ p ∈ S₁, (p : ℝ) ^ ((E.factorization p : ℝ) * δ)) *
          (∏ p ∈ S₂, (p : ℝ) ^ ((E.factorization p : ℝ) * δ))) := by ring

private lemma harmonic_le_one_add_log (Z : ℕ) (hZ : 1 ≤ Z) :
    ∑ q ∈ Finset.Icc 1 Z, (1 : ℝ) / (q : ℝ) ≤ 1 + Real.log (Z : ℝ) := by
  induction Z with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      have hm1 : 1 ≤ m + 1 := by omega
      have hsplit : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hih := ih hm1
      have hstep : (1 : ℝ) / ((m + 2 : ℕ) : ℝ) ≤
          Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) := by
        have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hm2_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
        have hexp := Real.add_one_le_exp (-(1 / ((m + 2 : ℕ) : ℝ)))
        have hfrac : -(1 / ((m + 2 : ℕ) : ℝ)) + 1 = ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) := by
          rw [eq_div_iff hm2_pos.ne', add_mul, neg_mul, div_mul_cancel₀ _ hm2_pos.ne', one_mul]
          push_cast; ring
        rw [hfrac] at hexp
        have hlog := Real.log_le_log (div_pos hm_pos hm2_pos) hexp
        rw [Real.log_exp, Real.log_div hm_pos.ne' hm2_pos.ne'] at hlog
        linarith
      linarith

private lemma sum_inv_pow_le (k M₀ Z : ℕ) (hk : 1 ≤ k) (hM₀ : 1 ≤ M₀) (hZ : 1 ≤ Z)
    (δ : ℝ) (hδ : 0 < δ) :
    ∑ q ∈ Finset.Ioc M₀ Z, (1 : ℝ) / ((q : ℝ) ^ k) ≤
      (2 + 1 / δ) * (Z : ℝ) ^ δ / ((M₀ : ℝ) ^ (k - 1)) := by
  have hZ1 : (1 : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hZ
  have hZ_rpow : (1 : ℝ) ≤ (Z : ℝ) ^ δ := Real.one_le_rpow hZ1 hδ.le
  by_cases hk1 : k = 1
  · subst hk1
    simp only [pow_one, Nat.sub_self, pow_zero, div_one]
    have hsub : Finset.Ioc M₀ Z ⊆ Finset.Icc 1 Z := fun q hq => by
      simp only [Finset.mem_Ioc, Finset.mem_Icc] at hq ⊢; omega
    have hlog : Real.log (Z : ℝ) ≤ (1 / δ) * (Z : ℝ) ^ δ := by
      have h1 : Real.log ((Z : ℝ) ^ δ) ≤ (Z : ℝ) ^ δ - 1 :=
        Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one hZ_rpow)
      rw [Real.log_rpow (lt_of_lt_of_le zero_lt_one hZ1)] at h1
      have h2 : δ * Real.log (Z : ℝ) ≤ (Z : ℝ) ^ δ := by linarith
      calc Real.log (Z : ℝ) = (1 / δ) * (δ * Real.log (Z : ℝ)) := by
            rw [← mul_assoc, one_div_mul_cancel hδ.ne', one_mul]
        _ ≤ (1 / δ) * (Z : ℝ) ^ δ := mul_le_mul_of_nonneg_left h2 (by positivity)
    calc ∑ q ∈ Finset.Ioc M₀ Z, (1 : ℝ) / (q : ℝ)
        ≤ ∑ q ∈ Finset.Icc 1 Z, (1 : ℝ) / (q : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ 1 + Real.log (Z : ℝ) := harmonic_le_one_add_log Z hZ
      _ ≤ 1 + (1 / δ) * (Z : ℝ) ^ δ := by linarith
      _ ≤ (2 + 1 / δ) * (Z : ℝ) ^ δ := by nlinarith
  · have hk2 : 2 ≤ k := by omega
    have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast (show 0 < M₀ by omega)
    have htele : ∑ q ∈ Finset.Ioc M₀ Z, (1 : ℝ) / ((q : ℝ) ^ 2) ≤ 1 / (M₀ : ℝ) := by
      have hterm : ∀ q ∈ Finset.Ioc M₀ Z,
          (1 : ℝ) / ((q : ℝ) ^ 2) ≤ 1 / ((q - 1 : ℕ) : ℝ) - 1 / (q : ℝ) := by
        intro q hq
        have hq2 : 2 ≤ q := by have := (Finset.mem_Ioc.mp hq).1; omega
        have hq1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by
          exact_mod_cast (show 0 < q - 1 by omega)
        have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
        have hcast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [hcast]
        have hdiff : 1 / ((q : ℝ) - 1) - 1 / (q : ℝ) = 1 / (((q : ℝ) - 1) * (q : ℝ)) := by
          rw [div_sub_div _ _ (show (q : ℝ) - 1 ≠ 0 by linarith) hq_pos.ne']
          congr 1; ring
        rw [hdiff]
        apply one_div_le_one_div_of_le (mul_pos (by linarith) hq_pos)
        nlinarith
      calc ∑ q ∈ Finset.Ioc M₀ Z, (1 : ℝ) / ((q : ℝ) ^ 2)
          ≤ ∑ q ∈ Finset.Ioc M₀ Z, (1 / ((q - 1 : ℕ) : ℝ) - 1 / (q : ℝ)) :=
            Finset.sum_le_sum hterm
        _ ≤ 1 / (M₀ : ℝ) := by
            by_cases hMZ : M₀ ≤ Z
            · have hsum : ∀ n : ℕ,
                  ∑ q ∈ Finset.Ioc M₀ (M₀ + n), (1 / ((q - 1 : ℕ) : ℝ) - 1 / (q : ℝ)) =
                    1 / (M₀ : ℝ) - 1 / ((M₀ + n : ℕ) : ℝ) := by
                intro n
                induction n with
                | zero => simp
                | succ t iht =>
                  have hsplit : Finset.Ioc M₀ (M₀ + (t + 1)) =
                      insert (M₀ + t + 1) (Finset.Ioc M₀ (M₀ + t)) := by
                    ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
                  rw [hsplit, Finset.sum_insert (by simp), iht]
                  have hsub : M₀ + t + 1 - 1 = M₀ + t := by omega
                  rw [hsub]
                  push_cast; ring
              have hZeq : Z = M₀ + (Z - M₀) := by omega
              rw [hZeq, hsum (Z - M₀)]
              have : (0 : ℝ) ≤ 1 / ((M₀ + (Z - M₀) : ℕ) : ℝ) := by positivity
              linarith
            · have hempty : Finset.Ioc M₀ Z = ∅ := by
                ext x; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
              rw [hempty, Finset.sum_empty]
              positivity
    have hstep : ∑ q ∈ Finset.Ioc M₀ Z, (1 : ℝ) / ((q : ℝ) ^ k) ≤
        (1 / ((M₀ : ℝ) ^ (k - 2))) * ∑ q ∈ Finset.Ioc M₀ Z, (1 : ℝ) / ((q : ℝ) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q hq => ?_
      have hq_ge : (M₀ : ℝ) ≤ (q : ℝ) := by
        exact_mod_cast (le_of_lt (Finset.mem_Ioc.mp hq).1)
      have hq_pos : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le hM₀_pos hq_ge
      have hpow : (q : ℝ) ^ k = (q : ℝ) ^ (k - 2) * (q : ℝ) ^ 2 := by
        rw [← pow_add, Nat.sub_add_cancel hk2]
      rw [hpow, one_div_mul_one_div]
      apply one_div_le_one_div_of_le (mul_pos (pow_pos hM₀_pos _) (pow_pos hq_pos 2))
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hM₀_pos.le hq_ge _) (pow_nonneg hq_pos.le 2)
    have hpowM : (M₀ : ℝ) ^ (k - 1) = (M₀ : ℝ) ^ (k - 2) * (M₀ : ℝ) := by
      rw [← pow_succ, show k - 2 + 1 = k - 1 by omega]
    calc ∑ q ∈ Finset.Ioc M₀ Z, (1 : ℝ) / ((q : ℝ) ^ k)
        ≤ (1 / ((M₀ : ℝ) ^ (k - 2))) * (1 / (M₀ : ℝ)) :=
          le_trans hstep (mul_le_mul_of_nonneg_left htele (by positivity))
      _ = 1 / ((M₀ : ℝ) ^ (k - 1)) := by rw [one_div_mul_one_div, ← hpowM]
      _ ≤ (2 + 1 / δ) * (Z : ℝ) ^ δ / ((M₀ : ℝ) ^ (k - 1)) := by
          apply div_le_div_of_nonneg_right _ (pow_nonneg hM₀_pos.le _)
          have : 0 < 1 / δ := by positivity
          nlinarith

/-! ### Section 4: Lattice Box Counting & Polynomial Growth Bounds -/

private noncomputable def intBox (n Z : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(Z : ℤ)) (Z : ℤ)

private lemma card_intBox (n Z : ℕ) : (intBox n Z).card = (2 * Z + 1) ^ n := by
  simp only [intBox, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  congr 1
  omega

private lemma card_Icc_mod_le (Z q : ℕ) (hq : 0 < q) (r : Fin q) :
    ((Finset.Icc (-(Z : ℤ)) (Z : ℤ)).filter fun t => (q : ℤ) ∣ (t - (r.val : ℤ))).card ≤
      2 * Z / q + 1 := by
  let S := (Finset.Icc (-(Z : ℤ)) (Z : ℤ)).filter fun t => (q : ℤ) ∣ (t - (r.val : ℤ))
  let f : ℤ → ℕ := fun t => (t + (Z : ℤ)).toNat / q
  have hmaps : ∀ t ∈ S, f t ∈ Finset.range (2 * Z / q + 1) := by
    intro t ht
    have hmem := (Finset.mem_filter.mp ht).1
    have hlo := (Finset.mem_Icc.mp hmem).1
    have hhi := (Finset.mem_Icc.mp hmem).2
    rw [Finset.mem_range, Nat.lt_succ_iff]
    apply Nat.div_le_div_right
    omega
  have hinj : Set.InjOn f (S : Set ℤ) := by
    intro t₁ ht₁ t₂ ht₂ hfeq
    have h1 := Finset.mem_filter.mp ht₁
    have h2 := Finset.mem_filter.mp ht₂
    have hlo1 := (Finset.mem_Icc.mp h1.1).1
    have hlo2 := (Finset.mem_Icc.mp h2.1).1
    have hdvd : (q : ℤ) ∣ t₁ - t₂ := by
      have hsub := dvd_sub h1.2 h2.2
      simpa [sub_sub_sub_cancel_right] using hsub
    rcases hdvd with ⟨k, hk⟩
    have hn1 : (t₁ + (Z : ℤ)).toNat = q * f t₁ + (t₁ + (Z : ℤ)).toNat % q :=
      (Nat.div_add_mod _ q).symm
    have hn2 : (t₂ + (Z : ℤ)).toNat = q * f t₂ + (t₂ + (Z : ℤ)).toNat % q :=
      (Nat.div_add_mod _ q).symm
    have hmod1 : (t₁ + (Z : ℤ)).toNat % q < q := Nat.mod_lt _ hq
    have hmod2 : (t₂ + (Z : ℤ)).toNat % q < q := Nat.mod_lt _ hq
    have hdiff_lt : -(q : ℤ) < t₁ - t₂ ∧ t₁ - t₂ < (q : ℤ) := by
      have hqeq : q * f t₁ = q * f t₂ := congr_arg (q * ·) hfeq
      omega
    have hk0 : k = 0 := by nlinarith
    rw [hk0, mul_zero] at hk
    omega
  calc S.card ≤ (Finset.range (2 * Z / q + 1)).card :=
        Finset.card_le_card_of_injOn f hmaps hinj
    _ = 2 * Z / q + 1 := Finset.card_range _

private lemma card_Icc_uniMod_le (C : ℤ) (m : ℕ) (a : Fin m → ℤ) (Z q : ℕ)
    [DecidablePred fun t : ℤ => ∀ p : ℕ, p.Prime → p ∣ q → (p : ℤ) ∣ evalUniPoly C m a t]
    (hC : C ≠ 0) (hm : 1 ≤ m) (hsq : IsSquarefreeNat q) :
    ((Finset.Icc (-(Z : ℤ)) (Z : ℤ)).filter fun t =>
      ∀ p : ℕ, p.Prime → p ∣ q → (p : ℤ) ∣ evalUniPoly C m a t).card ≤
      Nat.gcd C.natAbs q * m ^ q.primeFactors.card * (2 * Z / q + 1) := by
  let S := (Finset.Icc (-(Z : ℤ)) (Z : ℤ)).filter fun t =>
    ∀ p : ℕ, p.Prime → p ∣ q → (p : ℤ) ∣ evalUniPoly C m a t
  have hsub : S ⊆ (uniModRoots C m a q).biUnion fun r =>
      (Finset.Icc (-(Z : ℤ)) (Z : ℤ)).filter fun t => (q : ℤ) ∣ (t - (r.val : ℤ)) := by
    intro t ht
    have ht' := Finset.mem_filter.mp ht
    rw [Finset.mem_biUnion]
    let rnat : ℕ := Int.toNat (t % (q : ℤ))
    have hq_posZ : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr hsq.1
    have hmod_nonneg : 0 ≤ t % (q : ℤ) := Int.emod_nonneg t hq_posZ.ne'
    have hmod_lt : t % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos t hq_posZ
    have hr_lt : rnat < q := by omega
    let r : Fin q := ⟨rnat, hr_lt⟩
    have hr_cast : (r.val : ℤ) = t % (q : ℤ) := by
      simp only [r, rnat]; omega
    have htr_dvd : (q : ℤ) ∣ t - (r.val : ℤ) := by
      rw [hr_cast]
      refine ⟨t / (q : ℤ), ?_⟩
      have := Int.mul_ediv_add_emod t (q : ℤ)
      omega
    refine ⟨r, ?_, Finset.mem_filter.mpr ⟨ht'.1, htr_dvd⟩⟩
    rw [mem_uniModRoots]
    intro p hp hpq
    have h1 := ht'.2 p hp hpq
    have hp_dvd : (p : ℤ) ∣ t - (r.val : ℤ) := dvd_trans (Int.ofNat_dvd.mpr hpq) htr_dvd
    have hdiff := evalUniPoly_mod_dvd C m a p t (r.val : ℤ) hp_dvd
    simpa using dvd_sub h1 hdiff
  calc S.card
      ≤ ((uniModRoots C m a q).biUnion fun r =>
          (Finset.Icc (-(Z : ℤ)) (Z : ℤ)).filter fun t => (q : ℤ) ∣ (t - (r.val : ℤ))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ r ∈ uniModRoots C m a q,
          ((Finset.Icc (-(Z : ℤ)) (Z : ℤ)).filter fun t => (q : ℤ) ∣ (t - (r.val : ℤ))).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _r ∈ uniModRoots C m a q, (2 * Z / q + 1) :=
        Finset.sum_le_sum fun r _ => card_Icc_mod_le Z q hsq.1 r
    _ = (uniModRoots C m a q).card * (2 * Z / q + 1) := by simp
    _ ≤ Nat.gcd C.natAbs q * m ^ q.primeFactors.card * (2 * Z / q + 1) :=
        Nat.mul_le_mul_right _ (part1 C m a q hC hm hsq)

private noncomputable def mvPolyNorm {d : ℕ} (p : MvPolynomial (Fin d) ℤ) : ℕ :=
  ∑ μ ∈ p.support, (p.coeff μ).natAbs

private noncomputable def mvPolyDeg {d : ℕ} (p : MvPolynomial (Fin d) ℤ) : ℕ :=
  p.support.sup fun μ => ∑ i : Fin d, μ i

private lemma mvPoly_eval_abs_le {d : ℕ} (p : MvPolynomial (Fin d) ℤ)
    (x : Fin d → ℤ) (Z : ℕ) (hZ : 1 ≤ Z) (hx : ∀ i : Fin d, |x i| ≤ (Z : ℤ)) :
    (MvPolynomial.eval x p).natAbs ≤ mvPolyNorm p * Z ^ mvPolyDeg p := by
  rw [MvPolynomial.eval_eq']
  calc (∑ μ ∈ p.support, p.coeff μ * ∏ i : Fin d, x i ^ μ i).natAbs
      ≤ ∑ μ ∈ p.support, (p.coeff μ * ∏ i : Fin d, x i ^ μ i).natAbs := by
        induction p.support using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.sum_cons, Finset.sum_cons]
          exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)
    _ ≤ ∑ μ ∈ p.support, (p.coeff μ).natAbs * Z ^ mvPolyDeg p := by
        refine Finset.sum_le_sum fun μ hμ => ?_
        rw [Int.natAbs_mul]
        apply Nat.mul_le_mul_left
        have hprod : (∏ i : Fin d, x i ^ μ i).natAbs = ∏ i : Fin d, (x i).natAbs ^ μ i := by
          have h1 : ∀ s : Finset (Fin d),
              (∏ i ∈ s, x i ^ μ i).natAbs = ∏ i ∈ s, (x i).natAbs ^ μ i := by
            intro s
            induction s using Finset.cons_induction with
            | empty => simp
            | cons a s' ha ih =>
              rw [Finset.prod_cons, Finset.prod_cons, Int.natAbs_mul, Int.natAbs_pow, ih]
          exact h1 Finset.univ
        rw [hprod]
        calc ∏ i : Fin d, (x i).natAbs ^ μ i
            ≤ ∏ i : Fin d, Z ^ μ i := by
              refine Finset.prod_le_prod' fun i _ => ?_
              apply Nat.pow_le_pow_left
              have hxi := abs_le.mp (hx i)
              omega
          _ = Z ^ (∑ i : Fin d, μ i) := Finset.prod_pow_eq_pow_sum _ _ _
          _ ≤ Z ^ mvPolyDeg p :=
              Nat.pow_le_pow_right (by omega) (Finset.le_sup (f := fun μ => ∑ i : Fin d, μ i) hμ)
    _ = mvPolyNorm p * Z ^ mvPolyDeg p := by
        rw [← Finset.sum_mul]; rfl

private lemma evalTriangular_bound {d : ℕ} (C : ℤ) (m : ℕ)
    (P : Fin m → MvPolynomial (Fin d) ℤ) :
    ∃ (B D : ℕ), 1 ≤ B ∧ 1 ≤ D ∧ ∀ (x : Fin d → ℤ) (t : ℤ) (Z : ℕ),
      1 ≤ Z → (∀ i, |x i| ≤ (Z : ℤ)) → |t| ≤ (Z : ℤ) →
      (evalTriangular C m P x t).natAbs ≤ B * Z ^ D := by
  let D : ℕ := max 1 (max m ((Finset.univ : Finset (Fin m)).sup fun s => mvPolyDeg (P s) + s.val))
  let B : ℕ := C.natAbs + (∑ s : Fin m, mvPolyNorm (P s)) + 1
  refine ⟨B, D, by omega, le_max_left _ _, fun x t Z hZ hx ht => ?_⟩
  have hZpos : 0 < Z := by omega
  have ht_abs : t.natAbs ≤ Z := by have := abs_le.mp ht; omega
  unfold evalTriangular
  have hsum_abs :
      (∑ s : Fin m, MvPolynomial.eval x (P s) * t ^ s.val).natAbs ≤
        ∑ s : Fin m, (MvPolynomial.eval x (P s) * t ^ s.val).natAbs := by
    have hgen : ∀ (S : Finset (Fin m)) (f : Fin m → ℤ),
        (∑ s ∈ S, f s).natAbs ≤ ∑ s ∈ S, (f s).natAbs := by
      intro S f
      induction S using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)
    exact hgen Finset.univ _
  have hlead : (C * t ^ m).natAbs ≤ C.natAbs * Z ^ D := by
    rw [Int.natAbs_mul, Int.natAbs_pow]
    apply Nat.mul_le_mul_left
    calc t.natAbs ^ m ≤ Z ^ m := Nat.pow_le_pow_left ht_abs m
      _ ≤ Z ^ D := Nat.pow_le_pow_right hZpos (le_trans (le_max_left _ _) (le_max_right _ _))
  have hrest : ∑ s : Fin m, (MvPolynomial.eval x (P s) * t ^ s.val).natAbs ≤
      (∑ s : Fin m, mvPolyNorm (P s)) * Z ^ D := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [Int.natAbs_mul, Int.natAbs_pow]
    have hdeg_le : mvPolyDeg (P s) + s.val ≤ D :=
      le_trans (Finset.le_sup (f := fun s : Fin m => mvPolyDeg (P s) + s.val) (Finset.mem_univ s))
        (le_trans (le_max_right _ _) (le_max_right _ _))
    calc (MvPolynomial.eval x (P s)).natAbs * t.natAbs ^ s.val
        ≤ (mvPolyNorm (P s) * Z ^ mvPolyDeg (P s)) * Z ^ s.val :=
          Nat.mul_le_mul (mvPoly_eval_abs_le (P s) x Z hZ hx) (Nat.pow_le_pow_left ht_abs s.val)
      _ = mvPolyNorm (P s) * Z ^ (mvPolyDeg (P s) + s.val) := by rw [mul_assoc, pow_add]
      _ ≤ mvPolyNorm (P s) * Z ^ D := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hZpos hdeg_le)
  calc (C * t ^ m + ∑ s : Fin m, MvPolynomial.eval x (P s) * t ^ s.val).natAbs
      ≤ (C * t ^ m).natAbs + (∑ s : Fin m, MvPolynomial.eval x (P s) * t ^ s.val).natAbs :=
        Int.natAbs_add_le _ _
    _ ≤ C.natAbs * Z ^ D + (∑ s : Fin m, mvPolyNorm (P s)) * Z ^ D :=
        Nat.add_le_add hlead (le_trans hsum_abs hrest)
    _ ≤ (C.natAbs + (∑ s : Fin m, mvPolyNorm (P s)) + 1) * Z ^ D := by
        have h1 : 0 ≤ Z ^ D := Nat.zero_le _
        nlinarith

/-! ### Section 5: Fiber Counting on `Fin (d + k) → ℤ` & Part 2 (Ekedahl Sieve) -/

private def splitVec {d k : ℕ} (a : Fin (d + k) → ℤ) : (Fin d → ℤ) × (Fin k → ℤ) :=
  (fun i => a (Fin.castAdd k i), fun j => a (Fin.natAdd d j))

private def joinVec {d k : ℕ} (x : Fin d → ℤ) (y : Fin k → ℤ) : Fin (d + k) → ℤ :=
  Fin.addCases x y

private lemma joinVec_splitVec {d k : ℕ} (a : Fin (d + k) → ℤ) :
    joinVec (splitVec a).1 (splitVec a).2 = a := by
  ext i
  refine Fin.addCases ?_ ?_ i
  · intro i₀; simp [joinVec, splitVec]
  · intro j₀; simp [joinVec, splitVec]

private lemma splitVec_joinVec {d k : ℕ} (x : Fin d → ℤ) (y : Fin k → ℤ) :
    splitVec (joinVec x y) = (x, y) := by
  ext i
  · simp [splitVec, joinVec]
  · simp [splitVec, joinVec]

private lemma card_fiber_box {d k : ℕ} (Z : ℕ) (P : (Fin d → ℤ) → (Fin k → ℤ) → Prop)
    [DecidablePred fun a : Fin (d + k) → ℤ => P (splitVec a).1 (splitVec a).2]
    (B : (Fin d → ℤ) → Fin k → Finset ℤ)
    (hB : ∀ x ∈ intBox d Z, ∀ y ∈ intBox k Z, P x y → ∀ j, y j ∈ B x j) :
    ((intBox (d + k) Z).filter fun a => P (splitVec a).1 (splitVec a).2).card ≤
      ∑ x ∈ intBox d Z, ∏ j : Fin k, (B x j).card := by
  classical
  let S := (intBox (d + k) Z).filter fun a => P (splitVec a).1 (splitVec a).2
  let T : Finset ((Fin d → ℤ) × (Fin k → ℤ)) :=
    (intBox d Z).biUnion fun x => (Fintype.piFinset (B x)).map
      ⟨fun y => (x, y), fun y₁ y₂ h => (Prod.mk.inj h).2⟩
  have hmaps : ∀ a ∈ S, splitVec a ∈ T := by
    intro a ha
    have ha' := Finset.mem_filter.mp ha
    have hbox := ha'.1
    have hx : (splitVec a).1 ∈ intBox d Z := by
      rw [intBox, Fintype.mem_piFinset]
      intro i
      exact (Fintype.mem_piFinset.mp hbox) (Fin.castAdd k i)
    have hy : (splitVec a).2 ∈ intBox k Z := by
      rw [intBox, Fintype.mem_piFinset]
      intro j
      exact (Fintype.mem_piFinset.mp hbox) (Fin.natAdd d j)
    rw [Finset.mem_biUnion]
    refine ⟨(splitVec a).1, hx, ?_⟩
    rw [Finset.mem_map]
    refine ⟨(splitVec a).2, ?_, rfl⟩
    rw [Fintype.mem_piFinset]
    exact hB _ hx _ hy ha'.2
  have hinj : Set.InjOn (splitVec (d := d) (k := k)) (S : Set (Fin (d + k) → ℤ)) := by
    intro a₁ _ a₂ _ h
    have h1 := congr_arg (fun p => joinVec p.1 p.2) h
    simpa [joinVec_splitVec] using h1
  calc S.card ≤ T.card := Finset.card_le_card_of_injOn splitVec hmaps hinj
    _ ≤ ∑ x ∈ intBox d Z,
          ((Fintype.piFinset (B x)).map ⟨fun y => (x, y), fun _ _ h => (Prod.mk.inj h).2⟩).card :=
        Finset.card_biUnion_le
    _ = ∑ x ∈ intBox d Z, ∏ j : Fin k, (B x j).card := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.card_map, Fintype.card_piFinset]

open scoped Classical in
private lemma part2_card_S_large_j
    {d k : ℕ} (C : ℤ) (m : Fin k → ℕ)
    (P : (j : Fin k) → Fin (m j) → MvPolynomial (Fin d) ℤ)
    (ε δ Kω Kτ : ℝ) (Bmax Dmax Mmax Z : ℕ)
    (hC : C ≠ 0) (hm : ∀ j : Fin k, 1 ≤ m j)
    (hBmax_pos : 1 ≤ Bmax) (hMmax_pos : 1 ≤ Mmax)
    (hm_le : ∀ j : Fin k, m j ≤ Mmax)
    (hPoly_bound : ∀ (j : Fin k) (x : Fin d → ℤ) (t : ℤ),
      (∀ i, |x i| ≤ (Z : ℤ)) → |t| ≤ (Z : ℤ) →
      (evalTriangular C (m j) (P j) x t).natAbs ≤ Bmax * Z ^ Dmax)
    (hδ_pos : 0 < δ) (hδ_small2 : ((k + 1 : ℕ) : ℝ) * (Dmax : ℝ) * δ ≤ ε)
    (hKω_pos : 0 < Kω) (hKω : ∀ q : ℕ, IsSquarefreeNat q → (Mmax : ℝ) ^ q.primeFactors.card ≤ Kω * (q : ℝ) ^ δ)
    (hKτ_pos : 0 < Kτ) (hKτ : ∀ E : ℕ, 0 < E → (E.divisors.card : ℝ) ≤ Kτ * (E : ℝ) ^ δ)
    (hZ_pos : 1 ≤ Z) (jstar : Fin k) :
    (((intBox (d + k) Z).filter fun a =>
      (∀ i : Fin k, i < jstar →
        evalTriangular C (m i) (P i) (splitVec a).1 ((splitVec a).2 i) = 0) ∧
      evalTriangular C (m jstar) (P jstar) (splitVec a).1 ((splitVec a).2 jstar) ≠ 0 ∧
      ∃ q : ℕ, IsSquarefreeNat q ∧ Z < q ∧
        (∀ j : Fin k, ∀ p : ℕ, p.Prime → p ∣ q →
          (p : ℤ) ∣ evalTriangular C (m j) (P j) (splitVec a).1 ((splitVec a).2 j))).card : ℝ) ≤
      (3 : ℝ) ^ (d + 1) * (Mmax : ℝ) ^ k * Kτ * (3 * (C.natAbs : ℝ) * Kω) ^ k *
        (Bmax : ℝ) ^ (((k + 1 : ℕ) : ℝ) * δ) * (Z : ℝ) ^ ((d + 1 : ℝ) + ε) := by
  classical
  have hZ_posR : (1 : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hZ_pos
  have h2Z1 : ((2 * Z + 1 : ℕ) : ℝ) ≤ 3 * (Z : ℝ) := by push_cast; linarith
  have hCabs_pos : (0 : ℝ) < (C.natAbs : ℝ) := by
    have : 0 < C.natAbs := Int.natAbs_pos.mpr hC
    exact_mod_cast this
  let condQ (a : Fin (d + k) → ℤ) (q : ℕ) : Prop :=
    ∀ j : Fin k, ∀ p : ℕ, p.Prime → p ∣ q →
      (p : ℤ) ∣ evalTriangular C (m j) (P j) (splitVec a).1 ((splitVec a).2 j)
  let S_large_j : Finset (Fin (d + k) → ℤ) :=
    (intBox (d + k) Z).filter fun a =>
      (∀ i : Fin k, i < jstar →
        evalTriangular C (m i) (P i) (splitVec a).1 ((splitVec a).2 i) = 0) ∧
      evalTriangular C (m jstar) (P jstar) (splitVec a).1 ((splitVec a).2 jstar) ≠ 0 ∧
      ∃ q : ℕ, IsSquarefreeNat q ∧ Z < q ∧ condQ a q
  change (S_large_j.card : ℝ) ≤ _
  let baseSet : Finset ((Fin d → ℤ) × ℤ) :=
    (intBox d Z ×ˢ Finset.Icc (-(Z : ℤ)) (Z : ℤ)).filter fun p =>
      evalTriangular C (m jstar) (P jstar) p.1 p.2 ≠ 0
  let fiberSet (p : (Fin d → ℤ) × ℤ) : Finset (Fin (d + k) → ℤ) :=
    S_large_j.filter fun a => (splitVec a).1 = p.1 ∧ (splitVec a).2 jstar = p.2
  have hpart : S_large_j ⊆ baseSet.biUnion fiberSet := by
    intro a ha
    have ha' := Finset.mem_filter.mp ha
    have hx : (splitVec a).1 ∈ intBox d Z := by
      rw [intBox, Fintype.mem_piFinset]
      intro i; exact (Fintype.mem_piFinset.mp ha'.1) (Fin.castAdd k i)
    have ht : (splitVec a).2 jstar ∈ Finset.Icc (-(Z : ℤ)) (Z : ℤ) :=
      (Fintype.mem_piFinset.mp ha'.1) (Fin.natAdd d jstar)
    rw [Finset.mem_biUnion]
    exact ⟨((splitVec a).1, (splitVec a).2 jstar),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, ht⟩, ha'.2.2.1⟩,
      Finset.mem_filter.mpr ⟨ha, rfl, rfl⟩⟩
  have hfiber_le : ∀ p ∈ baseSet,
      ((fiberSet p).card : ℝ) ≤
        (Mmax : ℝ) ^ k * Kτ * (3 * (C.natAbs : ℝ) * Kω) ^ k *
          (Bmax : ℝ) ^ (((k + 1 : ℕ) : ℝ) * δ) *
          (Z : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (Dmax : ℝ) * δ) := by
    intro p hp
    have hp_prod := (Finset.mem_filter.mp hp).1
    have hx_box : p.1 ∈ intBox d Z := (Finset.mem_product.mp hp_prod).1
    have ht_box : p.2 ∈ Finset.Icc (-(Z : ℤ)) (Z : ℤ) := (Finset.mem_product.mp hp_prod).2
    have hE_ne : evalTriangular C (m jstar) (P jstar) p.1 p.2 ≠ 0 :=
      (Finset.mem_filter.mp hp).2
    let E : ℕ := (evalTriangular C (m jstar) (P jstar) p.1 p.2).natAbs
    have hE_pos : 0 < E := Int.natAbs_pos.mpr hE_ne
    have hE_posR : (0 : ℝ) < (E : ℝ) := by exact_mod_cast hE_pos
    have hE_le : E ≤ Bmax * Z ^ Dmax := by
      have hx_abs : ∀ i, |p.1 i| ≤ (Z : ℤ) := fun i =>
        abs_le.mpr (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx_box i))
      have ht_abs : |p.2| ≤ (Z : ℤ) := abs_le.mpr (Finset.mem_Icc.mp ht_box)
      exact hPoly_bound jstar p.1 p.2 hx_abs ht_abs
    have hE_leR : (E : ℝ) ≤ (Bmax : ℝ) * (Z : ℝ) ^ Dmax := by exact_mod_cast hE_le
    let qSet : Finset ℕ := E.divisors.filter fun q => IsSquarefreeNat q ∧ Z < q
    let fiberQ (q : ℕ) : Finset (Fin (d + k) → ℤ) :=
      (fiberSet p).filter fun a => condQ a q
    have hfsub : fiberSet p ⊆ qSet.biUnion fiberQ := by
      intro a ha
      have ha1 := Finset.mem_filter.mp ha
      have ha2 := Finset.mem_filter.mp ha1.1
      rcases ha2.2.2.2 with ⟨q, hsq, hZq, hcond⟩
      have hqdvd : q ∣ E := by
        have h1 : (q : ℤ) ∣ evalTriangular C (m jstar) (P jstar) p.1 p.2 := by
          rw [← ha1.2.1, ← ha1.2.2]
          exact (dvd_iff_forall_prime_dvd_of_squarefree q hsq _).mpr (hcond jstar)
        exact Int.ofNat_dvd_left.mp h1
      rw [Finset.mem_biUnion]
      exact ⟨q, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hqdvd, Nat.pos_iff_ne_zero.mp hE_pos⟩,
        hsq, hZq⟩, Finset.mem_filter.mpr ⟨ha, hcond⟩⟩
    have hfq_le : ∀ q ∈ qSet,
        ((fiberQ q).card : ℝ) ≤
          (Mmax : ℝ) ^ k * (3 * (C.natAbs : ℝ) * Kω) ^ k * (E : ℝ) ^ ((k : ℝ) * δ) := by
      intro q hq
      have hq_div := (Finset.mem_filter.mp hq).1
      have hsq := (Finset.mem_filter.mp hq).2.1
      have hZq := (Finset.mem_filter.mp hq).2.2
      have hqE : q ≤ E := Nat.le_of_dvd hE_pos (Nat.mem_divisors.mp hq_div).1
      have hqE_R : (q : ℝ) ≤ (E : ℝ) := by exact_mod_cast hqE
      have hq_posR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hsq.1
      let Bj_q (j : Fin k) : Finset ℤ :=
        if j < jstar then
          (Finset.Icc (-(Z : ℤ)) (Z : ℤ)).filter fun t => evalTriangular C (m j) (P j) p.1 t = 0
        else if j = jstar then
          {p.2}
        else
          (Finset.Icc (-(Z : ℤ)) (Z : ℤ)).filter fun t =>
            ∀ r : ℕ, r.Prime → r ∣ q → (r : ℤ) ∣ evalTriangular C (m j) (P j) p.1 t
      have hmap_y : ∀ a ∈ fiberQ q, (splitVec a).2 ∈ Fintype.piFinset Bj_q := by
        intro a ha
        have ha_c := (Finset.mem_filter.mp ha).2
        have ha_f := Finset.mem_filter.mp (Finset.mem_filter.mp ha).1
        have ha_l := Finset.mem_filter.mp ha_f.1
        rw [Fintype.mem_piFinset]
        intro j
        simp only [Bj_q]
        split_ifs with hlt heq
        · rw [Finset.mem_filter]
          refine ⟨(Fintype.mem_piFinset.mp ha_l.1) (Fin.natAdd d j), ?_⟩
          rw [← ha_f.2.1]; exact ha_l.2.1 j hlt
        · subst heq; simp [ha_f.2.2]
        · rw [Finset.mem_filter]
          refine ⟨(Fintype.mem_piFinset.mp ha_l.1) (Fin.natAdd d j), ?_⟩
          rw [← ha_f.2.1]; exact ha_c j
      have hinj_y : Set.InjOn (fun a : Fin (d + k) → ℤ => (splitVec a).2)
          (fiberQ q : Set (Fin (d + k) → ℤ)) := by
        intro a₁ ha₁ a₂ ha₂ hy
        have hx1 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha₁).1).2.1
        have hx2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha₂).1).2.1
        have hsp : splitVec a₁ = splitVec a₂ := Prod.ext (hx1.trans hx2.symm) hy
        have h1 := congr_arg (fun z => joinVec z.1 z.2) hsp
        simpa [joinVec_splitVec] using h1
      have hcard_nat : (fiberQ q).card ≤ ∏ j : Fin k, (Bj_q j).card := by
        calc (fiberQ q).card ≤ (Fintype.piFinset Bj_q).card :=
              Finset.card_le_card_of_injOn _ hmap_y hinj_y
          _ = ∏ j : Fin k, (Bj_q j).card := Fintype.card_piFinset _
      have hBj_card : ∀ j : Fin k,
          ((Bj_q j).card : ℝ) ≤
            (Mmax : ℝ) * (3 * (C.natAbs : ℝ) * Kω) * (E : ℝ) ^ δ := by
        intro j
        have hM_ge1 : (1 : ℝ) ≤ (Mmax : ℝ) := by exact_mod_cast hMmax_pos
        have hC_ge1 : (1 : ℝ) ≤ (C.natAbs : ℝ) := by
          exact_mod_cast (Int.natAbs_pos.mpr hC)
        have hE_ge1 : (1 : ℝ) ≤ (E : ℝ) ^ δ :=
          Real.one_le_rpow (by exact_mod_cast hE_pos) hδ_pos.le
        have hKω_ge1 : (1 : ℝ) ≤ Kω := by
          have h1 := hKω 1 ⟨by norm_num, fun p hp h => by
            have := hp.two_le; have : 4 ≤ p ^ 2 := by nlinarith
            have := Nat.le_of_dvd (by norm_num) h; omega⟩
          simp at h1; exact h1
        simp only [Bj_q]
        split_ifs with hlt heq
        · have h1 : ((Finset.Icc (-(Z : ℤ)) (Z : ℤ)).filter fun t =>
              evalTriangular C (m j) (P j) p.1 t = 0).card ≤ Mmax := by
            have h2 := card_uniRoots_int_le C (m j) (fun s => MvPolynomial.eval p.1 (P j s))
              ((Finset.Icc (-(Z : ℤ)) (Z : ℤ)).filter fun t => evalTriangular C (m j) (P j) p.1 t = 0) hC
              (fun t ht => (Finset.mem_filter.mp ht).2)
            exact le_trans h2 (hm_le j)
          have h1R : (((Finset.Icc (-(Z : ℤ)) (Z : ℤ)).filter fun t =>
              evalTriangular C (m j) (P j) p.1 t = 0).card : ℝ) ≤ (Mmax : ℝ) := by
            exact_mod_cast h1
          have hCK : (1 : ℝ) ≤ (C.natAbs : ℝ) * Kω :=
            one_le_mul_of_one_le_of_one_le hC_ge1 hKω_ge1
          have h3 : (1 : ℝ) ≤ 3 * (C.natAbs : ℝ) * Kω * (E : ℝ) ^ δ := by nlinarith
          calc _ ≤ (Mmax : ℝ) * 1 := by linarith
            _ ≤ (Mmax : ℝ) * (3 * (C.natAbs : ℝ) * Kω * (E : ℝ) ^ δ) :=
              mul_le_mul_of_nonneg_left h3 (by positivity)
            _ = (Mmax : ℝ) * (3 * (C.natAbs : ℝ) * Kω) * (E : ℝ) ^ δ := by ring
        · simp only [Finset.card_singleton, Nat.cast_one]
          have hCK : (1 : ℝ) ≤ (C.natAbs : ℝ) * Kω :=
            one_le_mul_of_one_le_of_one_le hC_ge1 hKω_ge1
          have h3 : (1 : ℝ) ≤ 3 * (C.natAbs : ℝ) * Kω * (E : ℝ) ^ δ := by nlinarith
          nlinarith
        · have h1 := card_Icc_uniMod_le C (m j) (fun s => MvPolynomial.eval p.1 (P j s)) Z q hC (hm j) hsq
          have h2Zq : 2 * Z / q + 1 ≤ 3 := by
            have : 2 * Z / q ≤ 2 := Nat.div_le_of_le_mul (by omega)
            omega
          have hgcd : Nat.gcd C.natAbs q ≤ C.natAbs :=
            Nat.gcd_le_left q (Int.natAbs_pos.mpr hC)
          have hnat : ((Finset.Icc (-(Z : ℤ)) (Z : ℤ)).filter fun t =>
              ∀ r : ℕ, r.Prime → r ∣ q → (r : ℤ) ∣ evalTriangular C (m j) (P j) p.1 t).card ≤
              C.natAbs * Mmax ^ q.primeFactors.card * 3 :=
            le_trans h1 (Nat.mul_le_mul (Nat.mul_le_mul hgcd (Nat.pow_le_pow_left (hm_le j) _)) h2Zq)
          have hreal : (((Finset.Icc (-(Z : ℤ)) (Z : ℤ)).filter fun t =>
              ∀ r : ℕ, r.Prime → r ∣ q → (r : ℤ) ∣ evalTriangular C (m j) (P j) p.1 t).card : ℝ) ≤
              (C.natAbs : ℝ) * ((Mmax : ℝ) ^ q.primeFactors.card) * 3 := by
            exact_mod_cast hnat
          have hMω : (Mmax : ℝ) ^ q.primeFactors.card ≤ Kω * (E : ℝ) ^ δ :=
            le_trans (hKω q hsq)
              (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hq_posR.le hqE_R hδ_pos.le) hKω_pos.le)
          calc _ ≤ (C.natAbs : ℝ) * (Kω * (E : ℝ) ^ δ) * 3 :=
                le_trans hreal (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hMω hCabs_pos.le) (by norm_num))
            _ = 1 * (3 * (C.natAbs : ℝ) * Kω) * (E : ℝ) ^ δ := by ring
            _ ≤ (Mmax : ℝ) * (3 * (C.natAbs : ℝ) * Kω) * (E : ℝ) ^ δ := by
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                exact mul_le_mul_of_nonneg_right hM_ge1 (by positivity)
      calc ((fiberQ q).card : ℝ)
          ≤ ∏ j : Fin k, ((Bj_q j).card : ℝ) := by exact_mod_cast hcard_nat
        _ ≤ ∏ _j : Fin k, ((Mmax : ℝ) * (3 * (C.natAbs : ℝ) * Kω) * (E : ℝ) ^ δ) :=
            Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun j _ => hBj_card j)
        _ = (Mmax : ℝ) ^ k * (3 * (C.natAbs : ℝ) * Kω) ^ k * ((E : ℝ) ^ δ) ^ k := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, mul_pow]
        _ = (Mmax : ℝ) ^ k * (3 * (C.natAbs : ℝ) * Kω) ^ k * (E : ℝ) ^ ((k : ℝ) * δ) := by
            rw [← Real.rpow_natCast ((E : ℝ) ^ δ) k, ← Real.rpow_mul hE_posR.le, mul_comm δ (k : ℝ)]
    have hqSet_card : (qSet.card : ℝ) ≤ Kτ * (E : ℝ) ^ δ := by
      have h1 : (qSet.card : ℝ) ≤ (E.divisors.card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      exact le_trans h1 (hKτ E hE_pos)
    have hErpow : (E : ℝ) ^ (((k + 1 : ℕ) : ℝ) * δ) ≤
        (Bmax : ℝ) ^ (((k + 1 : ℕ) : ℝ) * δ) *
          (Z : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (Dmax : ℝ) * δ) := by
      have h1 := Real.rpow_le_rpow hE_posR.le hE_leR (by positivity : 0 ≤ ((k + 1 : ℕ) : ℝ) * δ)
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast (Z : ℝ) Dmax, ← Real.rpow_mul (by linarith)] at h1
      have hexp : (Dmax : ℝ) * (((k + 1 : ℕ) : ℝ) * δ) = ((k + 1 : ℕ) : ℝ) * (Dmax : ℝ) * δ := by
        ring
      rwa [hexp] at h1
    have hsum_f : ((fiberSet p).card : ℝ) ≤ ∑ q ∈ qSet, ((fiberQ q).card : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hfsub) Finset.card_biUnion_le
    calc ((fiberSet p).card : ℝ)
        ≤ ∑ _q ∈ qSet, ((Mmax : ℝ) ^ k * (3 * (C.natAbs : ℝ) * Kω) ^ k * (E : ℝ) ^ ((k : ℝ) * δ)) :=
          le_trans hsum_f (Finset.sum_le_sum hfq_le)
      _ = (qSet.card : ℝ) * ((Mmax : ℝ) ^ k * (3 * (C.natAbs : ℝ) * Kω) ^ k * (E : ℝ) ^ ((k : ℝ) * δ)) := by
          simp
      _ ≤ (Kτ * (E : ℝ) ^ δ) *
            ((Mmax : ℝ) ^ k * (3 * (C.natAbs : ℝ) * Kω) ^ k * (E : ℝ) ^ ((k : ℝ) * δ)) :=
          mul_le_mul_of_nonneg_right hqSet_card (by positivity)
      _ = (Mmax : ℝ) ^ k * Kτ * (3 * (C.natAbs : ℝ) * Kω) ^ k *
            ((E : ℝ) ^ δ * (E : ℝ) ^ ((k : ℝ) * δ)) := by ring
      _ = (Mmax : ℝ) ^ k * Kτ * (3 * (C.natAbs : ℝ) * Kω) ^ k *
            (E : ℝ) ^ (((k + 1 : ℕ) : ℝ) * δ) := by
          rw [← Real.rpow_add hE_posR]; congr 2; push_cast; ring
      _ ≤ (Mmax : ℝ) ^ k * Kτ * (3 * (C.natAbs : ℝ) * Kω) ^ k *
            ((Bmax : ℝ) ^ (((k + 1 : ℕ) : ℝ) * δ) *
              (Z : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (Dmax : ℝ) * δ)) :=
          mul_le_mul_of_nonneg_left hErpow (by positivity)
      _ = (Mmax : ℝ) ^ k * Kτ * (3 * (C.natAbs : ℝ) * Kω) ^ k *
            (Bmax : ℝ) ^ (((k + 1 : ℕ) : ℝ) * δ) *
            (Z : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (Dmax : ℝ) * δ) := by ring
  have hbase_card : (baseSet.card : ℝ) ≤ (3 : ℝ) ^ (d + 1) * (Z : ℝ) ^ (d + 1) := by
    have h1 : baseSet.card ≤ (2 * Z + 1) ^ (d + 1) := by
      calc baseSet.card ≤ (intBox d Z ×ˢ Finset.Icc (-(Z : ℤ)) (Z : ℤ)).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ = (2 * Z + 1) ^ d * (2 * Z + 1) := by
            rw [Finset.card_product, card_intBox, Int.card_Icc]
            congr 1; omega
        _ = (2 * Z + 1) ^ (d + 1) := (pow_succ _ _).symm
    have h1R : (baseSet.card : ℝ) ≤ ((2 * Z + 1 : ℕ) : ℝ) ^ (d + 1) := by exact_mod_cast h1
    calc (baseSet.card : ℝ) ≤ (3 * (Z : ℝ)) ^ (d + 1) :=
          le_trans h1R (pow_le_pow_left₀ (by positivity) h2Z1 (d + 1))
      _ = (3 : ℝ) ^ (d + 1) * (Z : ℝ) ^ (d + 1) := mul_pow _ _ _
  have hsum_j : (S_large_j.card : ℝ) ≤ ∑ p ∈ baseSet, ((fiberSet p).card : ℝ) := by
    exact_mod_cast le_trans (Finset.card_le_card hpart) Finset.card_biUnion_le
  calc (S_large_j.card : ℝ)
      ≤ (baseSet.card : ℝ) *
          ((Mmax : ℝ) ^ k * Kτ * (3 * (C.natAbs : ℝ) * Kω) ^ k *
            (Bmax : ℝ) ^ (((k + 1 : ℕ) : ℝ) * δ) *
            (Z : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (Dmax : ℝ) * δ)) := by
        have h := le_trans hsum_j (Finset.sum_le_sum hfiber_le)
        simpa using h
    _ ≤ ((3 : ℝ) ^ (d + 1) * (Z : ℝ) ^ (d + 1)) *
          ((Mmax : ℝ) ^ k * Kτ * (3 * (C.natAbs : ℝ) * Kω) ^ k *
            (Bmax : ℝ) ^ (((k + 1 : ℕ) : ℝ) * δ) *
            (Z : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (Dmax : ℝ) * δ)) :=
        mul_le_mul_of_nonneg_right hbase_card (by positivity)
    _ = (3 : ℝ) ^ (d + 1) * (Mmax : ℝ) ^ k * Kτ * (3 * (C.natAbs : ℝ) * Kω) ^ k *
          (Bmax : ℝ) ^ (((k + 1 : ℕ) : ℝ) * δ) *
          ((Z : ℝ) ^ (d + 1) * (Z : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (Dmax : ℝ) * δ)) := by ring
    _ = (3 : ℝ) ^ (d + 1) * (Mmax : ℝ) ^ k * Kτ * (3 * (C.natAbs : ℝ) * Kω) ^ k *
          (Bmax : ℝ) ^ (((k + 1 : ℕ) : ℝ) * δ) *
          (Z : ℝ) ^ ((d + 1 : ℝ) + ((k + 1 : ℕ) : ℝ) * (Dmax : ℝ) * δ) := by
        rw [← Real.rpow_natCast (Z : ℝ) (d + 1), ← Real.rpow_add (by linarith)]
        congr 2; push_cast; ring
    _ ≤ (3 : ℝ) ^ (d + 1) * (Mmax : ℝ) ^ k * Kτ * (3 * (C.natAbs : ℝ) * Kω) ^ k *
          (Bmax : ℝ) ^ (((k + 1 : ℕ) : ℝ) * δ) * (Z : ℝ) ^ ((d + 1 : ℝ) + ε) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Real.rpow_le_rpow_of_exponent_le hZ_posR (by linarith)

private lemma part2 :
    ∀ (d k : ℕ) (C : ℤ) (m : Fin k → ℕ)
      (P : ∀ j : Fin k, Fin (m j) → MvPolynomial (Fin d) ℤ)
      (B : Set (Fin (d + k) → ℝ)) (ε : ℝ),
      1 ≤ k → C ≠ 0 → (∀ j, 1 ≤ m j) →
      (∃ R : ℝ, 0 < R ∧ ∀ b ∈ B, ∀ i, |b i| ≤ R) →
      0 < ε →
      ∃ K : ℝ, 0 < K ∧ ∀ r M : ℝ, 1 ≤ r → 1 ≤ M →
        ∃ S : Finset (Fin (d + k) → ℤ),
          (∀ a, a ∈ ekedahlSieveSet d k C m P B r M → a ∈ S) ∧
          (S.card : ℝ) ≤
            K * (r ^ ((d + k : ℝ) + ε) / M ^ (k - 1 : ℕ) + r ^ ((d + 1 : ℝ) + ε)) := by
  classical
  intro d k C m P B ε hk hC hm hB hε
  rcases hB with ⟨R, hR_pos, hB_bound⟩
  -- Uniform polynomial degree/norm bounds across j : Fin k
  have hpoly_ex : ∀ j : Fin k, ∃ (Bj Dj : ℕ), 1 ≤ Bj ∧ 1 ≤ Dj ∧
      ∀ (x : Fin d → ℤ) (t : ℤ) (Z : ℕ),
        1 ≤ Z → (∀ i, |x i| ≤ (Z : ℤ)) → |t| ≤ (Z : ℤ) →
        (evalTriangular C (m j) (P j) x t).natAbs ≤ Bj * Z ^ Dj :=
    fun j => evalTriangular_bound C (m j) (P j)
  choose Bj Dj hBj_pos hDj_pos hBj_bound using hpoly_ex
  let Bmax : ℕ := max 1 ((Finset.univ : Finset (Fin k)).sup Bj)
  let Dmax : ℕ := max 1 ((Finset.univ : Finset (Fin k)).sup Dj)
  let Mmax : ℕ := max 1 ((Finset.univ : Finset (Fin k)).sup m)
  have hBmax_pos : 1 ≤ Bmax := le_max_left _ _
  have hDmax_pos : 1 ≤ Dmax := le_max_left _ _
  have hMmax_pos : 1 ≤ Mmax := le_max_left _ _
  -- Choose small exponent δ > 0 so all epsilon losses stay ≤ ε
  let δ : ℝ := ε / ((k + 2 : ℕ) * (Dmax + 1 : ℕ) : ℝ)
  have hδ_pos : 0 < δ := by
    have : (0 : ℝ) < ((k + 2 : ℕ) * (Dmax + 1 : ℕ) : ℝ) := by positivity
    exact div_pos hε this
  have hδ_small1 : ((k + 1 : ℕ) : ℝ) * δ ≤ ε := by
    have hden_pos : (0 : ℝ) < ((k + 2 : ℕ) * (Dmax + 1 : ℕ) : ℝ) := by positivity
    have hle : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) * (Dmax + 1 : ℕ) : ℝ) := by
      have : k + 1 ≤ (k + 2) * (Dmax + 1) := by nlinarith
      exact_mod_cast this
    calc ((k + 1 : ℕ) : ℝ) * δ
        = ε * (((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) * (Dmax + 1 : ℕ) : ℝ)) := by
          simp only [δ]; ring
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left ((div_le_one hden_pos).mpr hle) hε.le
      _ = ε := mul_one ε
  have hδ_small2 : ((k + 1 : ℕ) : ℝ) * (Dmax : ℝ) * δ ≤ ε := by
    have hden_pos : (0 : ℝ) < ((k + 2 : ℕ) * (Dmax + 1 : ℕ) : ℝ) := by positivity
    have hle : ((k + 1 : ℕ) : ℝ) * (Dmax : ℝ) ≤ ((k + 2 : ℕ) * (Dmax + 1 : ℕ) : ℝ) := by
      have : (k + 1) * Dmax ≤ (k + 2) * (Dmax + 1) := by nlinarith
      exact_mod_cast this
    calc ((k + 1 : ℕ) : ℝ) * (Dmax : ℝ) * δ
        = ε * ((((k + 1 : ℕ) : ℝ) * (Dmax : ℝ)) / ((k + 2 : ℕ) * (Dmax + 1 : ℕ) : ℝ)) := by
          simp only [δ]; ring
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left ((div_le_one hden_pos).mpr hle) hε.le
      _ = ε := mul_one ε
  -- Elementary divisor and Mmax^ω(q) bounds
  rcases pow_omega_le_rpow Mmax hMmax_pos δ hδ_pos with ⟨Kω, hKω_pos, hKω⟩
  rcases card_divisors_le_rpow δ hδ_pos with ⟨Kτ, hKτ_pos, hKτ⟩
  -- Constants for each regime
  let C_zero : ℝ := (3 : ℝ) ^ d * (Mmax : ℝ) ^ k
  let C_small : ℝ := (3 : ℝ) ^ d * (3 * (C.natAbs : ℝ) * Kω) ^ k * (2 + 1 / δ)
  let C_large : ℝ := (k : ℝ) * (3 : ℝ) ^ (d + 1) * (Mmax : ℝ) ^ k *
    Kτ * (3 * (C.natAbs : ℝ) * Kω) ^ k * ((Bmax : ℝ) ^ (((k + 1 : ℕ) : ℝ) * δ))
  have hCabs_pos : (0 : ℝ) < (C.natAbs : ℝ) := by
    have : 0 < C.natAbs := Int.natAbs_pos.mpr hC
    exact_mod_cast this
  have hC_zero_pos : 0 < C_zero := by positivity
  have hC_small_pos : 0 < C_small := by positivity
  have hC_large_pos : 0 < C_large := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hB_pos : (0 : ℝ) < (Bmax : ℝ) := by exact_mod_cast (show 0 < Bmax by omega)
    positivity
  let K_Z : ℝ := C_zero + C_small + C_large
  have hK_Z_pos : 0 < K_Z := by linarith
  let K : ℝ := K_Z * (R + 1) ^ ((d + k : ℝ) + ε) * (2 : ℝ) ^ (k - 1 : ℕ)
  have hR1_gt1 : (1 : ℝ) < R + 1 := by linarith
  have hK_pos : 0 < K := by
    have h1 : 0 < (R + 1) ^ ((d + k : ℝ) + ε) := Real.rpow_pos_of_pos (by linarith) _
    positivity
  refine ⟨K, hK_pos, fun r M hr hM => ?_⟩
  let Z : ℕ := max 1 (Nat.ceil (r * R))
  let M₀ : ℕ := Nat.floor M
  have hZ_pos : 1 ≤ Z := le_max_left _ _
  have hZ_posR : (1 : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hZ_pos
  have hM₀_pos : 1 ≤ M₀ := Nat.le_floor (by exact_mod_cast hM)
  have hM₀_posR : (1 : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hM₀_pos
  have hZ_le_r : (Z : ℝ) ≤ (R + 1) * r := by
    have h1 : (Nat.ceil (r * R) : ℝ) < r * R + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (1 : ℝ) ≤ (R + 1) * r := by nlinarith
    simp only [Z, Nat.cast_max, Nat.cast_one]
    exact max_le h2 (by nlinarith)
  have hM_le_2M₀ : M ≤ 2 * (M₀ : ℝ) := by
    have h1 : M < (M₀ : ℝ) + 1 := Nat.lt_floor_add_one M
    linarith
  -- Define the finite sieve set S inside intBox (d + k) Z
  let condQ (a : Fin (d + k) → ℤ) (q : ℕ) : Prop :=
    ∀ j : Fin k, ∀ p : ℕ, p.Prime → p ∣ q →
      (p : ℤ) ∣ evalTriangular C (m j) (P j) (splitVec a).1 ((splitVec a).2 j)
  let S : Finset (Fin (d + k) → ℤ) :=
    (intBox (d + k) Z).filter fun a => ∃ q : ℕ, IsSquarefreeNat q ∧ M₀ < q ∧ condQ a q
  refine ⟨S, ?_, ?_⟩
  · intro a ha
    rcases ha with ⟨⟨b, hbB, hab⟩, ⟨q, hsq, hMq, hdiv⟩⟩
    rw [Finset.mem_filter]
    refine ⟨?_, ⟨q, hsq, ?_, hdiv⟩⟩
    · rw [intBox, Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_Icc]
      have hbi : |b i| ≤ R := hB_bound b hbB i
      have hai : |(a i : ℝ)| ≤ r * R := by
        rw [hab i, abs_mul, abs_of_nonneg (by linarith)]
        exact mul_le_mul_of_nonneg_left hbi (by linarith)
      have hleZ : |(a i : ℝ)| ≤ (Z : ℝ) :=
        le_trans hai (le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 (Nat.ceil (r * R))))
      rw [abs_le] at hleZ
      constructor
      · exact_mod_cast hleZ.1
      · exact_mod_cast hleZ.2
    · have hM₀M : (M₀ : ℝ) ≤ M := Nat.floor_le (by linarith)
      have hlt : (M₀ : ℝ) < (q : ℝ) := lt_of_le_of_lt hM₀M hMq
      exact_mod_cast hlt
  · -- Split S into S_zero ∪ S_small ∪ S_large
    let S_zero : Finset (Fin (d + k) → ℤ) :=
      (intBox (d + k) Z).filter fun a =>
        ∀ j : Fin k, evalTriangular C (m j) (P j) (splitVec a).1 ((splitVec a).2 j) = 0
    let S_small_q (q : ℕ) : Finset (Fin (d + k) → ℤ) :=
      (intBox (d + k) Z).filter fun a => condQ a q
    let S_small : Finset (Fin (d + k) → ℤ) :=
      ((Finset.Ioc M₀ Z).filter IsSquarefreeNat).biUnion S_small_q
    let S_large_j (jstar : Fin k) : Finset (Fin (d + k) → ℤ) :=
      (intBox (d + k) Z).filter fun a =>
        (∀ i : Fin k, i < jstar →
          evalTriangular C (m i) (P i) (splitVec a).1 ((splitVec a).2 i) = 0) ∧
        evalTriangular C (m jstar) (P jstar) (splitVec a).1 ((splitVec a).2 jstar) ≠ 0 ∧
        ∃ q : ℕ, IsSquarefreeNat q ∧ Z < q ∧ condQ a q
    let S_large : Finset (Fin (d + k) → ℤ) :=
      (Finset.univ : Finset (Fin k)).biUnion S_large_j
    have hS_sub : S ⊆ S_zero ∪ S_small ∪ S_large := by
      intro a ha
      have ha' := Finset.mem_filter.mp ha
      rcases ha'.2 with ⟨q, hsq, hM₀q, hcond⟩
      by_cases hzero : ∀ j : Fin k,
          evalTriangular C (m j) (P j) (splitVec a).1 ((splitVec a).2 j) = 0
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha'.1, hzero⟩))
      · by_cases hqZ : q ≤ Z
        · apply Finset.mem_union_left
          apply Finset.mem_union_right
          rw [Finset.mem_biUnion]
          exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hM₀q, hqZ⟩, hsq⟩,
            Finset.mem_filter.mpr ⟨ha'.1, hcond⟩⟩
        · apply Finset.mem_union_right
          rw [Finset.mem_biUnion]
          have hex : ∃ j : Fin k,
              evalTriangular C (m j) (P j) (splitVec a).1 ((splitVec a).2 j) ≠ 0 := by
            push Not at hzero; exact hzero
          let nonz : Finset (Fin k) := Finset.univ.filter fun j =>
            evalTriangular C (m j) (P j) (splitVec a).1 ((splitVec a).2 j) ≠ 0
          have hne : nonz.Nonempty := by
            rcases hex with ⟨j, hj⟩
            exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
          let jstar := nonz.min' hne
          refine ⟨jstar, Finset.mem_univ _, Finset.mem_filter.mpr ⟨ha'.1, ?_, ?_, ⟨q, hsq, by omega, hcond⟩⟩⟩
          · intro i hi
            by_contra hni
            have hmem : i ∈ nonz := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hni⟩
            exact not_le_of_gt hi (Finset.min'_le nonz i hmem)
          · exact (Finset.mem_filter.mp (Finset.min'_mem nonz hne)).2
    -- Helper: (2Z + 1) ≤ 3Z
    have h2Z1 : ((2 * Z + 1 : ℕ) : ℝ) ≤ 3 * (Z : ℝ) := by
      push_cast; linarith
    -- Bound 1: S_zero.card ≤ C_zero * Z^d
    have hcard_zero : (S_zero.card : ℝ) ≤ C_zero * (Z : ℝ) ^ d := by
      let B0 (x : Fin d → ℤ) (j : Fin k) : Finset ℤ :=
        (Finset.Icc (-(Z : ℤ)) (Z : ℤ)).filter fun t =>
          evalTriangular C (m j) (P j) x t = 0
      have h0 : S_zero.card ≤ ∑ x ∈ intBox d Z, ∏ j : Fin k, (B0 x j).card := by
        apply card_fiber_box Z (fun x y => ∀ j : Fin k, evalTriangular C (m j) (P j) x (y j) = 0) B0
        intro x _ y hy hall j
        exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mp hy j, hall j⟩
      have hB0_le : ∀ x j, (B0 x j).card ≤ Mmax := fun x j => by
        have h1 : (B0 x j).card ≤ m j := by
          apply card_uniRoots_int_le C (m j) (fun s => MvPolynomial.eval x (P j s)) (B0 x j) hC
          intro t ht
          exact (Finset.mem_filter.mp ht).2
        exact le_trans h1 (le_trans (Finset.le_sup (f := m) (Finset.mem_univ j)) (le_max_right _ _))
      have hnat : S_zero.card ≤ (2 * Z + 1) ^ d * Mmax ^ k := by
        calc S_zero.card ≤ ∑ x ∈ intBox d Z, ∏ j : Fin k, (B0 x j).card := h0
          _ ≤ ∑ _x ∈ intBox d Z, ∏ _j : Fin k, Mmax :=
              Finset.sum_le_sum fun x _ => Finset.prod_le_prod' fun j _ => hB0_le x j
          _ = (2 * Z + 1) ^ d * Mmax ^ k := by simp [card_intBox]
      have hreal : (S_zero.card : ℝ) ≤ ((2 * Z + 1 : ℕ) : ℝ) ^ d * (Mmax : ℝ) ^ k := by
        exact_mod_cast hnat
      calc (S_zero.card : ℝ)
          ≤ (3 * (Z : ℝ)) ^ d * (Mmax : ℝ) ^ k :=
            le_trans hreal (mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (by positivity) h2Z1 d) (by positivity))
        _ = C_zero * (Z : ℝ) ^ d := by rw [mul_pow]; simp only [C_zero]; ring
    -- Bound 2: S_small.card ≤ C_small * Z^(d + k + ε) / M₀^(k - 1)
    have hcard_small : (S_small.card : ℝ) ≤
        C_small * (Z : ℝ) ^ ((d + k : ℝ) + ε) / ((M₀ : ℝ) ^ (k - 1)) := by
      have hq_bound : ∀ q ∈ (Finset.Ioc M₀ Z).filter IsSquarefreeNat,
          ((S_small_q q).card : ℝ) ≤
            (3 : ℝ) ^ d * (3 * (C.natAbs : ℝ) * Kω) ^ k *
              (Z : ℝ) ^ ((d + k : ℝ) + (k : ℝ) * δ) * (1 / ((q : ℝ) ^ k)) := by
        intro q hq
        have hqIoc := (Finset.mem_filter.mp hq).1
        have hsq := (Finset.mem_filter.mp hq).2
        have hqZ : q ≤ Z := (Finset.mem_Ioc.mp hqIoc).2
        have hq_posR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hsq.1
        have hqZ_R : (q : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hqZ
        let Bq (x : Fin d → ℤ) (j : Fin k) : Finset ℤ :=
          (Finset.Icc (-(Z : ℤ)) (Z : ℤ)).filter fun t =>
            ∀ p : ℕ, p.Prime → p ∣ q → (p : ℤ) ∣ evalTriangular C (m j) (P j) x t
        have hfib : (S_small_q q).card ≤ ∑ x ∈ intBox d Z, ∏ j : Fin k, (Bq x j).card := by
          apply card_fiber_box Z (fun x y => ∀ j p, p.Prime → p ∣ q →
            (p : ℤ) ∣ evalTriangular C (m j) (P j) x (y j)) Bq
          intro x _ y hy hall j
          exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mp hy j, hall j⟩
        have hBq_le : ∀ x j, (Bq x j).card ≤ C.natAbs * Mmax ^ q.primeFactors.card * (2 * Z / q + 1) := by
          intro x j
          have h1 := card_Icc_uniMod_le C (m j) (fun s => MvPolynomial.eval x (P j s)) Z q hC (hm j) hsq
          have hgcd : Nat.gcd C.natAbs q ≤ C.natAbs :=
            Nat.gcd_le_left q (Int.natAbs_pos.mpr hC)
          have hmj : m j ≤ Mmax :=
            le_trans (Finset.le_sup (f := m) (Finset.mem_univ j)) (le_max_right _ _)
          have h2 : Nat.gcd C.natAbs q * (m j) ^ q.primeFactors.card ≤
              C.natAbs * Mmax ^ q.primeFactors.card :=
            Nat.mul_le_mul hgcd (Nat.pow_le_pow_left hmj _)
          exact le_trans h1 (Nat.mul_le_mul_right _ h2)
        have hnat : (S_small_q q).card ≤
            (2 * Z + 1) ^ d * (C.natAbs * Mmax ^ q.primeFactors.card * (2 * Z / q + 1)) ^ k := by
          calc (S_small_q q).card ≤ ∑ x ∈ intBox d Z, ∏ j : Fin k, (Bq x j).card := hfib
            _ ≤ ∑ _x ∈ intBox d Z, ∏ _j : Fin k, (C.natAbs * Mmax ^ q.primeFactors.card * (2 * Z / q + 1)) :=
                Finset.sum_le_sum fun x _ => Finset.prod_le_prod' fun j _ => hBq_le x j
            _ = (2 * Z + 1) ^ d * (C.natAbs * Mmax ^ q.primeFactors.card * (2 * Z / q + 1)) ^ k := by
                simp [card_intBox]
        have hlift : ((2 * Z / q + 1 : ℕ) : ℝ) ≤ 3 * (Z : ℝ) / (q : ℝ) := by
          have hdiv : ((2 * Z / q : ℕ) : ℝ) ≤ 2 * (Z : ℝ) / (q : ℝ) := by
            rw [le_div_iff₀ hq_posR]
            exact_mod_cast Nat.div_mul_le_self (2 * Z) q
          have h1q : (1 : ℝ) ≤ (Z : ℝ) / (q : ℝ) := (one_le_div hq_posR).mpr hqZ_R
          have h3q : 2 * (Z : ℝ) / (q : ℝ) + (Z : ℝ) / (q : ℝ) = 3 * (Z : ℝ) / (q : ℝ) := by ring
          push_cast
          linarith
        have hMω : ((Mmax ^ q.primeFactors.card : ℕ) : ℝ) ≤ Kω * (Z : ℝ) ^ δ := by
          rw [Nat.cast_pow]
          exact le_trans (hKω q hsq)
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hq_posR.le hqZ_R hδ_pos.le) hKω_pos.le)
        have hfac : ((C.natAbs * Mmax ^ q.primeFactors.card * (2 * Z / q + 1) : ℕ) : ℝ) ≤
            (3 * (C.natAbs : ℝ) * Kω) * ((Z : ℝ) ^ (1 + δ) / (q : ℝ)) := by
          have hcast : ((C.natAbs * Mmax ^ q.primeFactors.card * (2 * Z / q + 1) : ℕ) : ℝ) =
              (C.natAbs : ℝ) * ((Mmax ^ q.primeFactors.card : ℕ) : ℝ) * ((2 * Z / q + 1 : ℕ) : ℝ) := by
            push_cast; ring
          rw [hcast]
          have hprod : (C.natAbs : ℝ) * ((Mmax ^ q.primeFactors.card : ℕ) : ℝ) * ((2 * Z / q + 1 : ℕ) : ℝ) ≤
              (C.natAbs : ℝ) * (Kω * (Z : ℝ) ^ δ) * (3 * (Z : ℝ) / (q : ℝ)) := by
            apply mul_le_mul
            · exact mul_le_mul_of_nonneg_left hMω hCabs_pos.le
            · exact hlift
            · positivity
            · positivity
          have hZ1δ : (Z : ℝ) ^ (1 + δ) = (Z : ℝ) * (Z : ℝ) ^ δ := by
            rw [Real.rpow_add (by linarith), Real.rpow_one]
          rw [hZ1δ]
          linarith [show (C.natAbs : ℝ) * (Kω * (Z : ℝ) ^ δ) * (3 * (Z : ℝ) / (q : ℝ)) =
              3 * (C.natAbs : ℝ) * Kω * ((Z : ℝ) * (Z : ℝ) ^ δ / (q : ℝ)) by ring]
        have hreal : ((S_small_q q).card : ℝ) ≤
            ((2 * Z + 1 : ℕ) : ℝ) ^ d *
              ((C.natAbs * Mmax ^ q.primeFactors.card * (2 * Z / q + 1) : ℕ) : ℝ) ^ k := by
          exact_mod_cast hnat
        have hpowZ : (Z : ℝ) ^ d * ((Z : ℝ) ^ (1 + δ)) ^ k = (Z : ℝ) ^ ((d + k : ℝ) + (k : ℝ) * δ) := by
          rw [← Real.rpow_natCast (Z : ℝ) d, ← Real.rpow_natCast ((Z : ℝ) ^ (1 + δ)) k,
            ← Real.rpow_mul (by linarith), ← Real.rpow_add (by linarith)]
          congr 1; ring
        calc ((S_small_q q).card : ℝ)
            ≤ (3 * (Z : ℝ)) ^ d * ((3 * (C.natAbs : ℝ) * Kω) * ((Z : ℝ) ^ (1 + δ) / (q : ℝ))) ^ k :=
              le_trans hreal (mul_le_mul (pow_le_pow_left₀ (by positivity) h2Z1 d)
                (pow_le_pow_left₀ (by positivity) hfac k) (by positivity) (by positivity))
          _ = (3 : ℝ) ^ d * (3 * (C.natAbs : ℝ) * Kω) ^ k *
                ((Z : ℝ) ^ d * ((Z : ℝ) ^ (1 + δ)) ^ k) * (1 / ((q : ℝ) ^ k)) := by
              rw [mul_pow, mul_pow, div_pow]; ring
          _ = (3 : ℝ) ^ d * (3 * (C.natAbs : ℝ) * Kω) ^ k *
                (Z : ℝ) ^ ((d + k : ℝ) + (k : ℝ) * δ) * (1 / ((q : ℝ) ^ k)) := by rw [hpowZ]
      have hsum_nat : (S_small.card : ℝ) ≤
          ∑ q ∈ (Finset.Ioc M₀ Z).filter IsSquarefreeNat, ((S_small_q q).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      calc (S_small.card : ℝ)
          ≤ ∑ q ∈ (Finset.Ioc M₀ Z).filter IsSquarefreeNat,
              ((3 : ℝ) ^ d * (3 * (C.natAbs : ℝ) * Kω) ^ k *
                (Z : ℝ) ^ ((d + k : ℝ) + (k : ℝ) * δ) * (1 / ((q : ℝ) ^ k))) :=
            le_trans hsum_nat (Finset.sum_le_sum hq_bound)
        _ = (3 : ℝ) ^ d * (3 * (C.natAbs : ℝ) * Kω) ^ k *
              (Z : ℝ) ^ ((d + k : ℝ) + (k : ℝ) * δ) *
              ∑ q ∈ (Finset.Ioc M₀ Z).filter IsSquarefreeNat, (1 / ((q : ℝ) ^ k)) := by
            rw [← Finset.mul_sum]
        _ ≤ (3 : ℝ) ^ d * (3 * (C.natAbs : ℝ) * Kω) ^ k *
              (Z : ℝ) ^ ((d + k : ℝ) + (k : ℝ) * δ) *
              ∑ q ∈ Finset.Ioc M₀ Z, (1 / ((q : ℝ) ^ k)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
        _ ≤ (3 : ℝ) ^ d * (3 * (C.natAbs : ℝ) * Kω) ^ k *
              (Z : ℝ) ^ ((d + k : ℝ) + (k : ℝ) * δ) *
              ((2 + 1 / δ) * (Z : ℝ) ^ δ / ((M₀ : ℝ) ^ (k - 1))) :=
            mul_le_mul_of_nonneg_left (sum_inv_pow_le k M₀ Z hk hM₀_pos hZ_pos δ hδ_pos) (by positivity)
        _ = C_small * ((Z : ℝ) ^ ((d + k : ℝ) + (k : ℝ) * δ) * (Z : ℝ) ^ δ) / ((M₀ : ℝ) ^ (k - 1)) := by
            simp only [C_small]; ring
        _ = C_small * (Z : ℝ) ^ ((d + k : ℝ) + ((k + 1 : ℕ) : ℝ) * δ) / ((M₀ : ℝ) ^ (k - 1)) := by
            have hexp : ((d + k : ℝ) + (k : ℝ) * δ) + δ = (d + k : ℝ) + ((k + 1 : ℕ) : ℝ) * δ := by
              push_cast; ring
            rw [← Real.rpow_add (by linarith), hexp]
        _ ≤ C_small * (Z : ℝ) ^ ((d + k : ℝ) + ε) / ((M₀ : ℝ) ^ (k - 1)) := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            apply mul_le_mul_of_nonneg_left _ hC_small_pos.le
            exact Real.rpow_le_rpow_of_exponent_le hZ_posR (by linarith)
    -- Bound 3: S_large.card ≤ C_large * Z^(d + 1 + ε)
    have hcard_large : (S_large.card : ℝ) ≤ C_large * (Z : ℝ) ^ ((d + 1 : ℝ) + ε) := by
      have hj_bound : ∀ jstar : Fin k,
          ((S_large_j jstar).card : ℝ) ≤
            (3 : ℝ) ^ (d + 1) * (Mmax : ℝ) ^ k * Kτ * (3 * (C.natAbs : ℝ) * Kω) ^ k *
              (Bmax : ℝ) ^ (((k + 1 : ℕ) : ℝ) * δ) * (Z : ℝ) ^ ((d + 1 : ℝ) + ε) := by
        intro jstar
        convert part2_card_S_large_j C m P ε δ Kω Kτ Bmax Dmax Mmax Z hC hm
          hBmax_pos hMmax_pos
          (fun j => le_trans (Finset.le_sup (f := m) (Finset.mem_univ j)) (le_max_right _ _))
          (fun j x t hx ht => by
            have h1 := hBj_bound j x t Z hZ_pos hx ht
            have hB1 : Bj j ≤ Bmax :=
              le_trans (Finset.le_sup (f := Bj) (Finset.mem_univ j)) (le_max_right _ _)
            have hD1 : Dj j ≤ Dmax :=
              le_trans (Finset.le_sup (f := Dj) (Finset.mem_univ j)) (le_max_right _ _)
            exact le_trans h1 (Nat.mul_le_mul hB1 (Nat.pow_le_pow_right (by omega) hD1)))
          hδ_pos hδ_small2 hKω_pos hKω hKτ_pos hKτ hZ_pos jstar
      have hsum_L : (S_large.card : ℝ) ≤ ∑ jstar : Fin k, ((S_large_j jstar).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      calc (S_large.card : ℝ)
          ≤ ∑ _jstar : Fin k,
              ((3 : ℝ) ^ (d + 1) * (Mmax : ℝ) ^ k * Kτ * (3 * (C.natAbs : ℝ) * Kω) ^ k *
                (Bmax : ℝ) ^ (((k + 1 : ℕ) : ℝ) * δ) * (Z : ℝ) ^ ((d + 1 : ℝ) + ε)) :=
            le_trans hsum_L (Finset.sum_le_sum fun j _ => hj_bound j)
        _ = C_large * (Z : ℝ) ^ ((d + 1 : ℝ) + ε) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, C_large]
            ring
    -- Combine all three bounds and convert Z -> r, M₀ -> M
    have hS_card : (S.card : ℝ) ≤ (S_zero.card : ℝ) + (S_small.card : ℝ) + (S_large.card : ℝ) := by
      have h1 : S.card ≤ S_zero.card + S_small.card + S_large.card :=
        le_trans (Finset.card_le_card hS_sub)
          (le_trans (Finset.card_union_le _ _)
            (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      exact_mod_cast h1
    have hZd_le : (Z : ℝ) ^ d ≤ (Z : ℝ) ^ ((d + 1 : ℝ) + ε) := by
      rw [← Real.rpow_natCast (Z : ℝ) d]
      exact Real.rpow_le_rpow_of_exponent_le hZ_posR (by linarith)
    have hcomb_Z : (S.card : ℝ) ≤
        K_Z * ((Z : ℝ) ^ ((d + k : ℝ) + ε) / ((M₀ : ℝ) ^ (k - 1)) +
          (Z : ℝ) ^ ((d + 1 : ℝ) + ε)) := by
      have h1 : (S_zero.card : ℝ) ≤ C_zero * (Z : ℝ) ^ ((d + 1 : ℝ) + ε) :=
        le_trans hcard_zero (mul_le_mul_of_nonneg_left hZd_le hC_zero_pos.le)
      have hnonneg1 : 0 ≤ (Z : ℝ) ^ ((d + k : ℝ) + ε) / ((M₀ : ℝ) ^ (k - 1)) := by positivity
      have hnonneg2 : 0 ≤ (Z : ℝ) ^ ((d + 1 : ℝ) + ε) := by positivity
      rw [mul_div_assoc] at hcard_small
      simp only [K_Z]
      nlinarith
    have hterm1 : (Z : ℝ) ^ ((d + k : ℝ) + ε) / ((M₀ : ℝ) ^ (k - 1)) ≤
        (R + 1) ^ ((d + k : ℝ) + ε) * (2 : ℝ) ^ (k - 1) *
          (r ^ ((d + k : ℝ) + ε) / M ^ (k - 1 : ℕ)) := by
      have hnum : (Z : ℝ) ^ ((d + k : ℝ) + ε) ≤
          (R + 1) ^ ((d + k : ℝ) + ε) * r ^ ((d + k : ℝ) + ε) := by
        rw [← Real.mul_rpow (by linarith) (by linarith)]
        exact Real.rpow_le_rpow (by linarith) hZ_le_r (by positivity)
      have hden : M ^ (k - 1 : ℕ) ≤ (2 : ℝ) ^ (k - 1) * (M₀ : ℝ) ^ (k - 1) := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by linarith) hM_le_2M₀ (k - 1)
      have hdiv : (1 : ℝ) / ((M₀ : ℝ) ^ (k - 1)) ≤ (2 : ℝ) ^ (k - 1) / M ^ (k - 1 : ℕ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      calc (Z : ℝ) ^ ((d + k : ℝ) + ε) / ((M₀ : ℝ) ^ (k - 1))
          = (Z : ℝ) ^ ((d + k : ℝ) + ε) * (1 / ((M₀ : ℝ) ^ (k - 1))) := by ring
        _ ≤ ((R + 1) ^ ((d + k : ℝ) + ε) * r ^ ((d + k : ℝ) + ε)) *
              ((2 : ℝ) ^ (k - 1) / M ^ (k - 1 : ℕ)) :=
            mul_le_mul hnum hdiv (by positivity) (by positivity)
        _ = (R + 1) ^ ((d + k : ℝ) + ε) * (2 : ℝ) ^ (k - 1) *
              (r ^ ((d + k : ℝ) + ε) / M ^ (k - 1 : ℕ)) := by ring
    have hterm2 : (Z : ℝ) ^ ((d + 1 : ℝ) + ε) ≤
        (R + 1) ^ ((d + k : ℝ) + ε) * (2 : ℝ) ^ (k - 1) * r ^ ((d + 1 : ℝ) + ε) := by
      have h1 : (Z : ℝ) ^ ((d + 1 : ℝ) + ε) ≤
          (R + 1) ^ ((d + 1 : ℝ) + ε) * r ^ ((d + 1 : ℝ) + ε) := by
        rw [← Real.mul_rpow (by linarith) (by linarith)]
        exact Real.rpow_le_rpow (by linarith) hZ_le_r (by positivity)
      have h2 : (R + 1) ^ ((d + 1 : ℝ) + ε) ≤ (R + 1) ^ ((d + k : ℝ) + ε) := by
        apply Real.rpow_le_rpow_of_exponent_le hR1_gt1.le
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ (k - 1) := one_le_pow₀ (by norm_num)
      calc (Z : ℝ) ^ ((d + 1 : ℝ) + ε)
          ≤ (R + 1) ^ ((d + k : ℝ) + ε) * 1 * r ^ ((d + 1 : ℝ) + ε) := by
            rw [mul_one]
            exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (by positivity))
        _ ≤ (R + 1) ^ ((d + k : ℝ) + ε) * (2 : ℝ) ^ (k - 1) * r ^ ((d + 1 : ℝ) + ε) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_left h3 (by positivity)
    calc (S.card : ℝ)
        ≤ K_Z * ((Z : ℝ) ^ ((d + k : ℝ) + ε) / ((M₀ : ℝ) ^ (k - 1)) +
            (Z : ℝ) ^ ((d + 1 : ℝ) + ε)) := hcomb_Z
      _ ≤ K_Z * ((R + 1) ^ ((d + k : ℝ) + ε) * (2 : ℝ) ^ (k - 1) *
              (r ^ ((d + k : ℝ) + ε) / M ^ (k - 1 : ℕ)) +
            (R + 1) ^ ((d + k : ℝ) + ε) * (2 : ℝ) ^ (k - 1) * r ^ ((d + 1 : ℝ) + ε)) :=
          mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) hK_Z_pos.le
      _ = K * (r ^ ((d + k : ℝ) + ε) / M ^ (k - 1 : ℕ) + r ^ ((d + 1 : ℝ) + ε)) := by
          simp only [K]; ring

/-! ### Section 6: Part 3 (Triangular Denominator Clearing) -/

private noncomputable def polyDen {d : ℕ} (q : MvPolynomial (Fin d) ℚ) : ℕ :=
  ∏ μ ∈ q.support, (q.coeff μ).den

private lemma polyDen_pos {d : ℕ} (q : MvPolynomial (Fin d) ℚ) : 0 < polyDen q :=
  Finset.prod_pos fun μ _ => (q.coeff μ).den_pos

private lemma part3 :
    ∀ (d k : ℕ) (m : Fin k → ℕ)
      (Q : ∀ j : Fin k, Fin (m j) → MvPolynomial (Fin d) ℚ),
      ∃ (C : ℤ) (P : ∀ j : Fin k, Fin (m j) → MvPolynomial (Fin d) ℤ),
        0 < C ∧
        ∀ (j : Fin k) (x : Fin d → ℤ) (t : ℤ),
          (evalTriangular C (m j) (P j) x t : ℚ) =
            (C : ℚ) * ((t : ℚ) ^ m j +
              ∑ s : Fin (m j),
                MvPolynomial.eval (fun i => (x i : ℚ)) (Q j s) * (t : ℚ) ^ s.val) := by
  classical
  intro d k m Q
  let C_nat : ℕ := ∏ j : Fin k, ∏ s : Fin (m j), polyDen (Q j s)
  have hC_pos : 0 < C_nat :=
    Finset.prod_pos fun j _ => Finset.prod_pos fun s _ => polyDen_pos (Q j s)
  let C : ℤ := (C_nat : ℤ)
  let P : ∀ j : Fin k, Fin (m j) → MvPolynomial (Fin d) ℤ := fun j s =>
    ∑ μ ∈ (Q j s).support,
      MvPolynomial.monomial μ (((C_nat / ((Q j s).coeff μ).den : ℕ) : ℤ) * ((Q j s).coeff μ).num)
  refine ⟨C, P, Int.natCast_pos.mpr hC_pos, fun j x t => ?_⟩
  have hP_eval : ∀ s : Fin (m j),
      (MvPolynomial.eval x (P j s) : ℚ) =
        (C : ℚ) * MvPolynomial.eval (fun i => (x i : ℚ)) (Q j s) := by
    intro s
    simp only [P, map_sum, MvPolynomial.eval_monomial, Int.cast_sum,
      Int.cast_mul, Int.cast_natCast]
    rw [MvPolynomial.eval_eq', Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    have hdvd : ((Q j s).coeff μ).den ∣ C_nat := by
      have h1 : ((Q j s).coeff μ).den ∣ polyDen (Q j s) := Finset.dvd_prod_of_mem _ hμ
      have h2 : polyDen (Q j s) ∣ ∏ s' : Fin (m j), polyDen (Q j s') :=
        Finset.dvd_prod_of_mem _ (Finset.mem_univ s)
      have h3 : (∏ s' : Fin (m j), polyDen (Q j s')) ∣ C_nat :=
        Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
      exact dvd_trans h1 (dvd_trans h2 h3)
    have hcoeff : ((C_nat / ((Q j s).coeff μ).den : ℕ) : ℚ) * (((Q j s).coeff μ).num : ℚ) =
        (C : ℚ) * (Q j s).coeff μ := by
      let qv : ℚ := (Q j s).coeff μ
      have hden_ne : (qv.den : ℚ) ≠ 0 := by exact_mod_cast qv.den_pos.ne'
      have hmul : ((C_nat / qv.den : ℕ) : ℚ) * (qv.den : ℚ) = (C : ℚ) := by
        simp only [C, Int.cast_natCast]
        exact_mod_cast Nat.div_mul_cancel hdvd
      calc ((C_nat / qv.den : ℕ) : ℚ) * (qv.num : ℚ)
          = (((C_nat / qv.den : ℕ) : ℚ) * (qv.den : ℚ)) * ((qv.num : ℚ) / (qv.den : ℚ)) := by
            rw [mul_div_assoc', mul_comm (((C_nat / qv.den : ℕ) : ℚ) * (qv.den : ℚ)), ← mul_assoc,
              mul_div_cancel_right₀ _ hden_ne, mul_comm]
        _ = (C : ℚ) * qv := by rw [hmul, Rat.num_div_den]
    have hprod : ((μ.prod fun n e => x n ^ e : ℤ) : ℚ) = ∏ i : Fin d, (x i : ℚ) ^ μ i := by
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Int.cast_prod]
      simp only [Int.cast_pow]
    rw [← mul_assoc, hcoeff, hprod]
  unfold evalTriangular
  simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_sum, hP_eval]
  rw [mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun s _ => by ring

end OMA.S_mo_365060

theorem OMA.solution : type_of% @OMA.S_mo_365060.main :=
  ⟨OMA.S_mo_365060.part1, OMA.S_mo_365060.part2, OMA.S_mo_365060.part3⟩
