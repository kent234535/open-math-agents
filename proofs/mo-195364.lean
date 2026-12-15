import OMAStatements.S_mo_195364

open OMA.S_mo_195364

/-- Part 1a: Ring homomorphisms preserve straight-line program complexity. -/
private lemma hasRingSLP_map {R S : Type*} [Ring R] [Ring S]
    (φ : R →+* S) (k : ℕ) (x : R) (hx : HasRingSLP k x) :
    HasRingSLP k (φ x) := by
  rcases hx with ⟨v, hv0, hvk, hstep⟩
  refine ⟨fun j => φ (v j), ?_, ?_, ?_⟩
  · dsimp only; rw [hv0, map_one]
  · dsimp only; rw [hvk]
  · intro i
    rcases hstep i with ⟨a, b, ha, hb, h | h | h⟩
    · exact ⟨a, b, ha, hb, Or.inl (by dsimp only; rw [h, map_add])⟩
    · exact ⟨a, b, ha, hb, Or.inr (Or.inl (by dsimp only; rw [h, map_sub]))⟩
    · exact ⟨a, b, ha, hb, Or.inr (Or.inr (by dsimp only; rw [h, map_mul]))⟩

/-- Part 1b: A small-SLP multiple of `m!` gives a small modular SLP and a nontrivial divisor. -/
private lemma factoring_of_factorial_slp (k m N p : ℕ) (M : ℤ)
    (hM : HasRingSLP k M) (hfac : (m.factorial : ℤ) ∣ M)
    (hN : 0 < N) (hp1 : 1 < p) (hpm : p ≤ m) (hpN : p ∣ N) (hNM : ¬ ((N : ℤ) ∣ M)) :
    HasRingSLP k (M : ZMod N) ∧
      1 < Nat.gcd M.natAbs N ∧ Nat.gcd M.natAbs N < N ∧ Nat.gcd M.natAbs N ∣ N := by
  have hmod : HasRingSLP k (M : ZMod N) := by
    simpa using hasRingSLP_map (Int.castRingHom (ZMod N)) k M hM
  have hp_fac : p ∣ m.factorial := Nat.dvd_factorial (by omega) hpm
  have hpM_int : (p : ℤ) ∣ M := dvd_trans (Int.ofNat_dvd.mpr hp_fac) hfac
  have hpM : p ∣ M.natAbs := Int.ofNat_dvd_left.mp hpM_int
  have hp_gcd : p ∣ Nat.gcd M.natAbs N := Nat.dvd_gcd hpM hpN
  have hgcd_pos : 0 < Nat.gcd M.natAbs N := Nat.gcd_pos_of_pos_right M.natAbs hN
  have hgcd_gt : 1 < Nat.gcd M.natAbs N := lt_of_lt_of_le hp1 (Nat.le_of_dvd hgcd_pos hp_gcd)
  have hgcd_dvd : Nat.gcd M.natAbs N ∣ N := Nat.gcd_dvd_right M.natAbs N
  have hgcd_lt : Nat.gcd M.natAbs N < N := by
    refine lt_of_le_of_ne (Nat.le_of_dvd hN hgcd_dvd) ?_
    intro heq
    apply hNM
    exact Int.ofNat_dvd_left.mpr (heq ▸ Nat.gcd_dvd_left M.natAbs N)
  exact ⟨hmod, hgcd_gt, hgcd_lt, hgcd_dvd⟩

/-- If `f : Polynomial ℤ` vanishes on `{1, ..., m}`, then `m! ∣ f.eval 0`. -/
private lemma factorial_dvd_eval_zero_of_roots (m : ℕ) :
    ∀ f : Polynomial ℤ, (∀ j : ℕ, 1 ≤ j → j ≤ m → f.IsRoot (j : ℤ)) →
      (m.factorial : ℤ) ∣ f.eval 0 := by
  induction m with
  | zero =>
    intro f _
    simp
  | succ m ih =>
    intro f hroots
    have hm1 : f.IsRoot ((m + 1 : ℕ) : ℤ) := hroots (m + 1) (by omega) (le_refl _)
    rcases Polynomial.dvd_iff_isRoot.mpr hm1 with ⟨q, hfq⟩
    have hq_roots : ∀ j : ℕ, 1 ≤ j → j ≤ m → q.IsRoot (j : ℤ) := by
      intro j hj1 hjm
      have hj := hroots j hj1 (by omega)
      rw [Polynomial.IsRoot, hfq, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C] at hj
      have hne : (j : ℤ) - ((m + 1 : ℕ) : ℤ) ≠ 0 := by omega
      exact (mul_eq_zero.mp hj).resolve_left hne
    rcases ih q hq_roots with ⟨c, hc⟩
    refine ⟨-c, ?_⟩
    rw [hfq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, hc]
    push_cast [Nat.factorial_succ]
    ring_nf

/-- Evaluating a `k`-step polynomial SLP at `0` yields a `(k + 1)`-step integer SLP. -/
private lemma hasRingSLP_eval_zero (k : ℕ) (f : Polynomial ℤ) (hf : HasPolySLP k f) :
    HasRingSLP (k + 1) (f.eval 0) := by
  rcases hf with ⟨v, hv0, hv1, hvk, hstep⟩
  refine ⟨fun j => (v j).eval 0, ?_, ?_, ?_⟩
  · dsimp only; rw [hv0, Polynomial.eval_one]
  · dsimp only; rw [hvk]
  · intro i
    by_cases hi0 : i.val = 0
    · refine ⟨0, 0, Nat.zero_le _, Nat.zero_le _, Or.inr (Or.inl ?_)⟩
      have h1 : (⟨i.val + 1, by omega⟩ : Fin (k + 2)) = 1 := Fin.ext (by simp [hi0])
      dsimp only
      rw [h1, hv1, hv0, Polynomial.eval_X, Polynomial.eval_one, sub_self]
    · let j : Fin k := ⟨i.val - 1, by omega⟩
      rcases hstep j with ⟨a, b, ha, hb, h | h | h⟩
      · have hij : (⟨i.val + 1, by omega⟩ : Fin (k + 2)) = ⟨j.val + 2, by omega⟩ :=
          Fin.ext (by dsimp [j]; omega)
        refine ⟨a, b, by dsimp [j] at ha; omega, by dsimp [j] at hb; omega, Or.inl ?_⟩
        dsimp only
        rw [hij, h, Polynomial.eval_add]
      · have hij : (⟨i.val + 1, by omega⟩ : Fin (k + 2)) = ⟨j.val + 2, by omega⟩ :=
          Fin.ext (by dsimp [j]; omega)
        refine ⟨a, b, by dsimp [j] at ha; omega, by dsimp [j] at hb; omega, Or.inr (Or.inl ?_)⟩
        dsimp only
        rw [hij, h, Polynomial.eval_sub]
      · have hij : (⟨i.val + 1, by omega⟩ : Fin (k + 2)) = ⟨j.val + 2, by omega⟩ :=
          Fin.ext (by dsimp [j]; omega)
        refine ⟨a, b, by dsimp [j] at ha; omega, by dsimp [j] at hb; omega, Or.inr (Or.inr ?_)⟩
        dsimp only
        rw [hij, h, Polynomial.eval_mul]

/-- Part 2: Polynomial-to-factorial $\tau$-conjecture bridge. -/
private lemma poly_slp_roots_factorial (k m : ℕ) (f : Polynomial ℤ)
    (hf : HasPolySLP k f) (hf0 : f.eval 0 ≠ 0)
    (hroots : ∀ j : ℕ, 1 ≤ j → j ≤ m → f.IsRoot (j : ℤ)) :
    ∃ a : ℤ, a ≠ 0 ∧ f.eval 0 = (m.factorial : ℤ) * a ∧
      HasRingSLP (k + 1) ((m.factorial : ℤ) * a) := by
  rcases factorial_dvd_eval_zero_of_roots m f hroots with ⟨a, ha⟩
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at ha
    exact hf0 ha
  have hslp := hasRingSLP_eval_zero k f hf
  rw [ha] at hslp
  exact ⟨a, ha0, ha, hslp⟩

/-- Part 3a: Double-exponential upper bound for `k`-step integer SLPs. -/
private lemma int_slp_growth (k : ℕ) (n : ℤ) (hn : HasRingSLP k n) :
    |n| ≤ (2 : ℤ) ^ (2 ^ k) := by
  rcases hn with ⟨v, hv0, hvk, hstep⟩
  have hbound : ∀ j : ℕ, (hj : j ≤ k) → |v ⟨j, by omega⟩| ≤ (2 : ℤ) ^ (2 ^ j) := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro hj
      cases j with
      | zero =>
        have h0 : (⟨0, by omega⟩ : Fin (k + 1)) = 0 := rfl
        rw [h0, hv0]
        norm_num
      | succ i =>
        rcases hstep ⟨i, by omega⟩ with ⟨a, b, ha, hb, h⟩
        dsimp only at ha hb
        have ha_le : |v a| ≤ (2 : ℤ) ^ (2 ^ i) := by
          have h1 := ih a.val (by omega) (by omega)
          have h2 : (2 : ℤ) ^ (2 ^ a.val) ≤ (2 : ℤ) ^ (2 ^ i) :=
            pow_le_pow_right₀ (by decide) (Nat.pow_le_pow_right (by decide) ha)
          exact le_trans h1 h2
        have hb_le : |v b| ≤ (2 : ℤ) ^ (2 ^ i) := by
          have h1 := ih b.val (by omega) (by omega)
          have h2 : (2 : ℤ) ^ (2 ^ b.val) ≤ (2 : ℤ) ^ (2 ^ i) :=
            pow_le_pow_right₀ (by decide) (Nat.pow_le_pow_right (by decide) hb)
          exact le_trans h1 h2
        have hpos : (0 : ℤ) ≤ (2 : ℤ) ^ (2 ^ i) := by positivity
        have h2le : (2 : ℤ) ≤ (2 : ℤ) ^ (2 ^ i) := by
          have h1 : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by decide)
          calc (2 : ℤ) = (2 : ℤ) ^ 1 := (pow_one 2).symm
            _ ≤ (2 : ℤ) ^ (2 ^ i) := pow_le_pow_right₀ (by decide) h1
        have hsq : (2 : ℤ) ^ (2 ^ i) + (2 : ℤ) ^ (2 ^ i) ≤ (2 : ℤ) ^ (2 ^ (i + 1)) := by
          calc (2 : ℤ) ^ (2 ^ i) + (2 : ℤ) ^ (2 ^ i)
              = 2 * (2 : ℤ) ^ (2 ^ i) := (two_mul _).symm
            _ ≤ (2 : ℤ) ^ (2 ^ i) * (2 : ℤ) ^ (2 ^ i) :=
                mul_le_mul_of_nonneg_right h2le hpos
            _ = (2 : ℤ) ^ (2 ^ i + 2 ^ i) := (pow_add 2 (2 ^ i) (2 ^ i)).symm
            _ = (2 : ℤ) ^ (2 ^ (i + 1)) := by rw [Nat.pow_succ, Nat.mul_two]
        rcases h with h | h | h
        · rw [h]
          exact le_trans (abs_add_le (v a) (v b)) (le_trans (add_le_add ha_le hb_le) hsq)
        · rw [h]
          exact le_trans (abs_sub (v a) (v b)) (le_trans (add_le_add ha_le hb_le) hsq)
        · rw [h, abs_mul]
          calc |v a| * |v b|
              ≤ (2 : ℤ) ^ (2 ^ i) * (2 : ℤ) ^ (2 ^ i) :=
                mul_le_mul ha_le hb_le (abs_nonneg _) hpos
            _ = (2 : ℤ) ^ (2 ^ i + 2 ^ i) := (pow_add 2 (2 ^ i) (2 ^ i)).symm
            _ = (2 : ℤ) ^ (2 ^ (i + 1)) := by rw [Nat.pow_succ, Nat.mul_two]
  rw [← hvk]
  exact hbound k (le_refl k)

/-- Part 3b: Sharpness of integer SLP growth via repeated squaring. -/
private lemma int_slp_sharp (k : ℕ) : HasRingSLP (k + 1) ((2 : ℤ) ^ (2 ^ k)) := by
  refine ⟨fun j => if j.val = 0 then 1 else (2 : ℤ) ^ (2 ^ (j.val - 1)), ?_, ?_, ?_⟩
  · simp
  · simp
  · intro i
    by_cases hi0 : i.val = 0
    · refine ⟨0, 0, Nat.zero_le _, Nat.zero_le _, Or.inl ?_⟩
      simp [hi0]
    · refine ⟨⟨i.val, by omega⟩, ⟨i.val, by omega⟩, le_refl _, le_refl _, Or.inr (Or.inr ?_)⟩
      have hne : i.val ≠ 0 := hi0
      have h1 : (i.val - 1).succ = i.val := by omega
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, hne]
      rw [← pow_add, ← Nat.mul_two, ← Nat.pow_succ, h1]

/-- Part 4a: Exponential degree upper bound for `k`-step polynomial SLPs. -/
private lemma poly_slp_degree (k : ℕ) (f : Polynomial ℤ) (hf : HasPolySLP k f) :
    f.natDegree ≤ 2 ^ k := by
  rcases hf with ⟨v, hv0, hv1, hvk, hstep⟩
  have hbound : ∀ j : ℕ, (hj : j ≤ k + 1) → (v ⟨j, by omega⟩).natDegree ≤ 2 ^ (j - 1) := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro hj
      match j with
      | 0 =>
        have h0 : (⟨0, by omega⟩ : Fin (k + 2)) = 0 := rfl
        rw [h0, hv0]
        simp
      | 1 =>
        have h1 : (⟨1, by omega⟩ : Fin (k + 2)) = 1 := rfl
        rw [h1, hv1]
        simp
      | i + 2 =>
        rcases hstep ⟨i, by omega⟩ with ⟨a, b, ha, hb, h⟩
        dsimp only at ha hb
        have ha_le : (v a).natDegree ≤ 2 ^ i :=
          le_trans (ih a.val (by omega) (by omega))
            (Nat.pow_le_pow_right (by decide) (by omega))
        have hb_le : (v b).natDegree ≤ 2 ^ i :=
          le_trans (ih b.val (by omega) (by omega))
            (Nat.pow_le_pow_right (by decide) (by omega))
        have hstep_le : 2 ^ i ≤ 2 ^ (i + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        rcases h with h | h | h
        · rw [h]
          exact le_trans (Polynomial.natDegree_add_le _ _)
            (le_trans (max_le ha_le hb_le) (by simpa using hstep_le))
        · rw [h]
          exact le_trans (Polynomial.natDegree_sub_le _ _)
            (le_trans (max_le ha_le hb_le) (by simpa using hstep_le))
        · rw [h]
          have hmul := Polynomial.natDegree_mul_le (p := v a) (q := v b)
          have hsum : 2 ^ i + 2 ^ i = 2 ^ (i + 1) := by rw [Nat.pow_succ, Nat.mul_two]
          exact le_trans hmul (by simpa [hsum] using Nat.add_le_add ha_le hb_le)
  rw [← hvk]
  simpa using hbound (k + 1) (le_refl _)

/-- Part 4b: Sharpness of polynomial SLP degree bound via repeated squaring. -/
private lemma poly_slp_sharp (k : ℕ) : HasPolySLP k (Polynomial.X ^ (2 ^ k)) := by
  refine ⟨fun j => if j.val = 0 then 1 else Polynomial.X ^ (2 ^ (j.val - 1)), ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp
  · intro i
    refine ⟨⟨i.val + 1, by omega⟩, ⟨i.val + 1, by omega⟩, le_refl _, le_refl _, Or.inr (Or.inr ?_)⟩
    simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel]
    have h1 : i.val + 2 - 1 = i.val + 1 := by omega
    rw [h1, ← pow_add, ← Nat.mul_two, ← Nat.pow_succ]

theorem OMA.solution : type_of% @OMA.S_mo_195364.main :=
  ⟨fun φ k x hx => hasRingSLP_map φ k x hx,
   fun k m N p M hM hfac hN hp1 hpm hpN hNM =>
     factoring_of_factorial_slp k m N p M hM hfac hN hp1 hpm hpN hNM,
   fun k m f hf hf0 hroots => poly_slp_roots_factorial k m f hf hf0 hroots,
   ⟨fun k n hn => int_slp_growth k n hn, fun k => int_slp_sharp k⟩,
   ⟨fun k f hf => poly_slp_degree k f hf, fun k => poly_slp_sharp k⟩⟩
