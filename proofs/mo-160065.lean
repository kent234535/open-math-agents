import OMAStatements.S_mo_160065

namespace OMA.S_mo_160065.Proof

open OMA.S_mo_160065

/-! ### Helper: Intermediate Value Theorem for Strict Sign Changes -/

private lemma exists_root_of_sign_change {f : ℝ → ℝ} (hf : Continuous f)
    {a b : ℝ} (hab : a < b) (hsign : (f a < 0 ∧ 0 < f b) ∨ (0 < f a ∧ f b < 0)) :
    ∃ c : ℝ, a < c ∧ c < b ∧ f c = 0 := by
  rcases hsign with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have hmem : (0 : ℝ) ∈ Set.Icc (f a) (f b) := ⟨le_of_lt ha, le_of_lt hb⟩
    obtain ⟨c, ⟨hac, hcb⟩, hfc⟩ := intermediate_value_Icc (le_of_lt hab) hf.continuousOn hmem
    refine ⟨c, lt_of_le_of_ne hac ?_, lt_of_le_of_ne hcb ?_, hfc⟩
    · intro h; subst h; linarith
    · intro h; subst h; linarith
  · have hmem : (0 : ℝ) ∈ Set.Icc (f b) (f a) := ⟨le_of_lt hb, le_of_lt ha⟩
    obtain ⟨c, ⟨hac, hcb⟩, hfc⟩ := intermediate_value_Icc' (le_of_lt hab) hf.continuousOn hmem
    refine ⟨c, lt_of_le_of_ne hac ?_, lt_of_le_of_ne hcb ?_, hfc⟩
    · intro h; subst h; linarith
    · intro h; subst h; linarith

/-! ### Part 1: Explicit Genus-3 Smooth Plane Quartic `x⁴ + y⁴ = 3 z⁴` -/

private lemma quartic_no_rat_points :
    ∀ x y z : ℤ, x ^ 4 + y ^ 4 = 3 * z ^ 4 → x = 0 ∧ y = 0 ∧ z = 0 := by
  have hmod5 : ∀ a : ℤ, (a ^ 4) % 5 = 0 ∨ (a ^ 4) % 5 = 1 := by
    intro a
    have hpow : a ^ 4 % 5 = ((a % 5) ^ 4) % 5 := by
      simp [pow_succ, Int.mul_emod]
    rw [hpow]
    have hlt : a % 5 < 5 := Int.emod_lt_of_pos a (by decide)
    have hge : 0 ≤ a % 5 := Int.emod_nonneg a (by decide)
    have hcas : a % 5 = 0 ∨ a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
    rcases hcas with h | h | h | h | h <;> rw [h] <;> decide
  have hdvd5 : ∀ a : ℤ, (a ^ 4) % 5 = 0 → 5 ∣ a := by
    intro a ha
    have hpow : a ^ 4 % 5 = ((a % 5) ^ 4) % 5 := by simp [pow_succ, Int.mul_emod]
    rw [hpow] at ha
    have hlt : a % 5 < 5 := Int.emod_lt_of_pos a (by decide)
    have hge : 0 ≤ a % 5 := Int.emod_nonneg a (by decide)
    have hcas : a % 5 = 0 ∨ a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
    rcases hcas with h | h | h | h | h
    · exact Int.dvd_of_emod_eq_zero h
    · rw [h] at ha; norm_num at ha
    · rw [h] at ha; norm_num at ha
    · rw [h] at ha; norm_num at ha
    · rw [h] at ha; norm_num at ha
  have hdescent : ∀ N : ℕ, ∀ x y z : ℤ,
      Int.natAbs x + Int.natAbs y + Int.natAbs z ≤ N →
      x ^ 4 + y ^ 4 = 3 * z ^ 4 → x = 0 ∧ y = 0 ∧ z = 0 := by
    intro N
    induction N with
    | zero =>
      intro x y z hN _
      have hx : Int.natAbs x = 0 := by omega
      have hy : Int.natAbs y = 0 := by omega
      have hz : Int.natAbs z = 0 := by omega
      exact ⟨Int.natAbs_eq_zero.mp hx, Int.natAbs_eq_zero.mp hy, Int.natAbs_eq_zero.mp hz⟩
    | succ m ih =>
      intro x y z hN heq
      by_cases h0 : x = 0 ∧ y = 0 ∧ z = 0
      · exact h0
      · have hpos : 0 < Int.natAbs x + Int.natAbs y + Int.natAbs z := by
          by_contra hle
          have hx : Int.natAbs x = 0 := by omega
          have hy : Int.natAbs y = 0 := by omega
          have hz : Int.natAbs z = 0 := by omega
          exact h0 ⟨Int.natAbs_eq_zero.mp hx, Int.natAbs_eq_zero.mp hy, Int.natAbs_eq_zero.mp hz⟩
        have hx5 := hmod5 x
        have hy5 := hmod5 y
        have hz5 := hmod5 z
        have heq5 : (x ^ 4 + y ^ 4) % 5 = (3 * z ^ 4) % 5 := congrArg (· % 5) heq
        rw [Int.add_emod, Int.mul_emod] at heq5
        have hall0 : x ^ 4 % 5 = 0 ∧ y ^ 4 % 5 = 0 ∧ z ^ 4 % 5 = 0 := by
          rcases hx5 with hx5 | hx5 <;> rcases hy5 with hy5 | hy5 <;> rcases hz5 with hz5 | hz5 <;>
            simp [hx5, hy5, hz5] at heq5 ⊢
        obtain ⟨x', rfl⟩ := hdvd5 x hall0.1
        obtain ⟨y', rfl⟩ := hdvd5 y hall0.2.1
        obtain ⟨z', rfl⟩ := hdvd5 z hall0.2.2
        have heq' : x' ^ 4 + y' ^ 4 = 3 * z' ^ 4 := by linarith
        have hlt : Int.natAbs x' + Int.natAbs y' + Int.natAbs z' ≤ m := by
          have ha1 : Int.natAbs (5 * x') = 5 * Int.natAbs x' := by simp [Int.natAbs_mul]
          have ha2 : Int.natAbs (5 * y') = 5 * Int.natAbs y' := by simp [Int.natAbs_mul]
          have ha3 : Int.natAbs (5 * z') = 5 * Int.natAbs z' := by simp [Int.natAbs_mul]
          omega
        obtain ⟨rx, ry, rz⟩ := ih x' y' z' hlt heq'
        simp [rx, ry, rz]
  intro x y z heq
  exact hdescent (Int.natAbs x + Int.natAbs y + Int.natAbs z) x y z le_rfl heq

private lemma quartic_totally_real_point :
    let P : Polynomial ℚ :=
      Polynomial.C 2 * Polynomial.X ^ 4 - Polynomial.C 4 * Polynomial.X ^ 2 + 1
    P.natDegree = 4 ∧ HasAllRealRoots P ∧
      ∀ α : ℝ, (P.map (algebraMap ℚ ℝ)).eval α = 0 →
        α ^ 4 + (2 * α ^ 3 - 3 * α) ^ 4 = 3 := by
  intro P
  have hP_eval : ∀ x : ℝ, (P.map (algebraMap ℚ ℝ)).eval x = 2 * x ^ 4 - 4 * x ^ 2 + 1 := by
    intro x
    simp [P, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
  have hdeg : P.natDegree = 4 := by
    apply le_antisymm
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
      · exact le_trans (Polynomial.natDegree_mul_le) (by simp)
      · exact le_trans (Polynomial.natDegree_mul_le) (by simp)
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      simp [P, Polynomial.coeff_X_pow, Polynomial.coeff_one]
  refine ⟨hdeg, ?_, ?_⟩
  · have hcont : Continuous (fun x : ℝ => (P.map (algebraMap ℚ ℝ)).eval x) :=
      (P.map (algebraMap ℚ ℝ)).continuous
    have hm2 : 0 < (P.map (algebraMap ℚ ℝ)).eval (-2) := by rw [hP_eval]; norm_num
    have hm1 : (P.map (algebraMap ℚ ℝ)).eval (-1) < 0 := by rw [hP_eval]; norm_num
    have h0 : 0 < (P.map (algebraMap ℚ ℝ)).eval 0 := by rw [hP_eval]; norm_num
    have hp1 : (P.map (algebraMap ℚ ℝ)).eval 1 < 0 := by rw [hP_eval]; norm_num
    have hp2 : 0 < (P.map (algebraMap ℚ ℝ)).eval 2 := by rw [hP_eval]; norm_num
    obtain ⟨r0, hr0a, hr0b, hfr0⟩ := exists_root_of_sign_change hcont (by norm_num : (-2 : ℝ) < -1)
      (Or.inr ⟨hm2, hm1⟩)
    obtain ⟨r1, hr1a, hr1b, hfr1⟩ := exists_root_of_sign_change hcont (by norm_num : (-1 : ℝ) < 0)
      (Or.inl ⟨hm1, h0⟩)
    obtain ⟨r2, hr2a, hr2b, hfr2⟩ := exists_root_of_sign_change hcont (by norm_num : (0 : ℝ) < 1)
      (Or.inr ⟨h0, hp1⟩)
    obtain ⟨r3, hr3a, hr3b, hfr3⟩ := exists_root_of_sign_change hcont (by norm_num : (1 : ℝ) < 2)
      (Or.inl ⟨hp1, hp2⟩)
    let rs : Fin P.natDegree → ℝ := fun i =>
      match i.val with
      | 0 => r0
      | 1 => r1
      | 2 => r2
      | _ => r3
    refine ⟨rs, ?_, ?_⟩
    · intro i j hij
      have hi : i.val < 4 := hdeg ▸ i.isLt
      have hj : j.val < 4 := hdeg ▸ j.isLt
      have hijv : i.val < j.val := hij
      have hcas : (i.val = 0 ∧ j.val = 1) ∨ (i.val = 0 ∧ j.val = 2) ∨ (i.val = 0 ∧ j.val = 3) ∨
          (i.val = 1 ∧ j.val = 2) ∨ (i.val = 1 ∧ j.val = 3) ∨ (i.val = 2 ∧ j.val = 3) := by omega
      rcases hcas with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp only [rs, h1, h2] <;> linarith
    · intro i
      have hi : i.val < 4 := hdeg ▸ i.isLt
      have hcas : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
      rcases hcas with h | h | h | h <;> simp only [rs, h]
      · exact hfr0
      · exact hfr1
      · exact hfr2
      · exact hfr3
  · intro α hα
    rw [hP_eval] at hα
    have hsq : (2 * α ^ 3 - 3 * α) ^ 2 = 2 - α ^ 2 := by
      nlinarith [sq_nonneg α]
    have h4 : (2 * α ^ 3 - 3 * α) ^ 4 = (2 - α ^ 2) ^ 2 := by
      have : (2 * α ^ 3 - 3 * α) ^ 4 = ((2 * α ^ 3 - 3 * α) ^ 2) ^ 2 := by ring
      rw [this, hsq]
    rw [h4]
    linarith

/-! ### Part 2: Hyperelliptic Curves `y² = f(x)` of Arbitrary Genus -/

private lemma hyperelliptic_totally_real :
    ∀ f : Polynomial ℚ, ∀ x₀ : ℝ, 0 < (f.map (algebraMap ℚ ℝ)).eval x₀ →
      ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℚ, |(r : ℝ) - x₀| < δ →
        HasAllRealRoots (Polynomial.X ^ 2 - Polynomial.C (f.eval r)) := by
  intro f x₀ hx₀
  let fR : Polynomial ℝ := f.map (algebraMap ℚ ℝ)
  have hcont : ContinuousAt (fun x : ℝ => fR.eval x) x₀ := fR.continuous.continuousAt
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont (fR.eval x₀) hx₀
  refine ⟨δ, hδ, fun r hr => ?_⟩
  have hpos : 0 < fR.eval (r : ℝ) := by
    have hdist : dist (fR.eval (r : ℝ)) (fR.eval x₀) < fR.eval x₀ := by
      apply hball
      simpa [Real.dist_eq] using hr
    rw [Real.dist_eq] at hdist
    have := abs_lt.mp hdist
    linarith
  have heval_r : ((f.eval r : ℚ) : ℝ) = fR.eval (r : ℝ) := by
    simpa [fR] using (Polynomial.eval_map_apply (f := algebraMap ℚ ℝ) (p := f) r).symm
  let c : ℝ := ((f.eval r : ℚ) : ℝ)
  have hc : 0 < c := by dsimp only [c]; rw [heval_r]; exact hpos
  let q : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.C (f.eval r)
  have hq_deg : q.natDegree = 2 := by
    have hm : q.Monic := by
      unfold q
      exact Polynomial.monic_X_pow_sub_C (f.eval r) (by decide : 2 ≠ 0)
    have hle : q.natDegree ≤ 2 := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_) <;> simp
    apply le_antisymm hle
    refine Polynomial.le_natDegree_of_ne_zero ?_
    simp [q, Polynomial.coeff_X_pow]
  have hq_eval : ∀ y : ℝ, (q.map (algebraMap ℚ ℝ)).eval y = y ^ 2 - c := by
    intro y
    simp [q, c, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  have hq_cont : Continuous (fun y : ℝ => (q.map (algebraMap ℚ ℝ)).eval y) :=
    (q.map (algebraMap ℚ ℝ)).continuous
  have hneg_end : 0 < (q.map (algebraMap ℚ ℝ)).eval (-(c + 1)) := by
    rw [hq_eval]; nlinarith
  have hzero : (q.map (algebraMap ℚ ℝ)).eval 0 < 0 := by
    rw [hq_eval]; linarith
  have hpos_end : 0 < (q.map (algebraMap ℚ ℝ)).eval (c + 1) := by
    rw [hq_eval]; nlinarith
  obtain ⟨y0, hy0a, hy0b, hfy0⟩ := exists_root_of_sign_change hq_cont (by linarith : -(c + 1) < 0)
    (Or.inr ⟨hneg_end, hzero⟩)
  obtain ⟨y1, hy1a, hy1b, hfy1⟩ := exists_root_of_sign_change hq_cont (by linarith : (0 : ℝ) < c + 1)
    (Or.inl ⟨hzero, hpos_end⟩)
  let rs : Fin q.natDegree → ℝ := fun i => if i.val = 0 then y0 else y1
  refine ⟨rs, ?_, ?_⟩
  · intro i j hij
    have hi : i.val < 2 := lt_of_lt_of_eq i.isLt hq_deg
    have hj : j.val < 2 := lt_of_lt_of_eq j.isLt hq_deg
    have hijv : i.val < j.val := hij
    have h1 : i.val = 0 := by omega
    have h2 : j.val = 1 := by omega
    simp only [rs, h1, h2, ↓reduceIte, one_ne_zero]
    linarith
  · intro i
    have hi : i.val < 2 := lt_of_lt_of_eq i.isLt hq_deg
    have hcas : i.val = 0 ∨ i.val = 1 := by omega
    rcases hcas with h | h
    · simp only [rs, h, ↓reduceIte]; exact hfy0
    · simp only [rs, h, one_ne_zero, ↓reduceIte]; exact hfy1

/-! ### Part 3: General Monic Plane Curves `F(x, y) = 0` with a Real-Splitting Slice -/

private lemma monic_eq_prod_of_distinct_roots {p : Polynomial ℝ} (hp : p.Monic)
    {roots : Fin p.natDegree → ℝ} (hmono : StrictMono roots)
    (hroots : ∀ i : Fin p.natDegree, p.eval (roots i) = 0) :
    p = ∏ i : Fin p.natDegree, (Polynomial.X - Polynomial.C (roots i)) := by
  let Q : Polynomial ℝ := ∏ i : Fin p.natDegree, (Polynomial.X - Polynomial.C (roots i))
  have hQ_monic : Q.Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (roots i))
  have hQ_deg : Q.natDegree = p.natDegree := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (roots i))]
    simp
  by_contra hne
  have hsub_ne : p - Q ≠ 0 := sub_ne_zero.mpr hne
  have hsub_deg : (p - Q).natDegree < p.natDegree := by
    have hle : (p - Q).natDegree ≤ p.natDegree := by
      refine le_trans (Polynomial.natDegree_sub_le p Q) (max_le le_rfl (le_of_eq hQ_deg))
    refine lt_of_le_of_ne hle ?_
    intro hdeq
    have hcoeff : (p - Q).coeff p.natDegree = 0 := by
      rw [Polynomial.coeff_sub, Polynomial.coeff_natDegree, hp.leadingCoeff,
        ← hQ_deg, Polynomial.coeff_natDegree, hQ_monic.leadingCoeff, sub_self]
    have hlead : (p - Q).coeff (p - Q).natDegree ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr hsub_ne
    rw [hdeq] at hlead
    exact hlead hcoeff
  have hQ_eval : ∀ i : Fin p.natDegree, Q.eval (roots i) = 0 := by
    intro i
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hsub_roots : ∀ i : Fin p.natDegree, (p - Q).eval (roots i) = 0 := by
    intro i
    rw [Polynomial.eval_sub, hroots i, hQ_eval i, sub_self]
  have hsub_mem : Finset.univ.image roots ⊆ (p - Q).roots.toFinset := by
    intro x hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
    obtain ⟨i, rfl⟩ := hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne]
    exact hsub_roots i
  have hcard1 : (Finset.univ.image roots).card = p.natDegree := by
    rw [Finset.card_image_of_injective _ hmono.injective, Finset.card_fin]
  have hcard2 : (Finset.univ.image roots).card ≤ (p - Q).roots.card :=
    le_trans (Finset.card_le_card hsub_mem) (Multiset.toFinset_card_le _)
  have hcard3 : (p - Q).roots.card ≤ (p - Q).natDegree := Polynomial.card_roots' (p - Q)
  omega

private lemma realSlice_eval_continuous (F : Polynomial (Polynomial ℚ)) (y : ℝ) :
    Continuous (fun x : ℝ => (realSlice F x).eval y) := by
  have heq : (fun x : ℝ => (realSlice F x).eval y) =
      fun x : ℝ => ∑ j ∈ Finset.range (F.natDegree + 1),
        ((F.coeff j).map (algebraMap ℚ ℝ)).eval x * y ^ j := by
    funext x
    unfold realSlice
    rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Polynomial.eval_map]
  rw [heq]
  refine continuous_finsetSum _ fun j _ => ?_
  exact ((F.coeff j).map (algebraMap ℚ ℝ)).continuous.mul continuous_const

private lemma realSlice_rat_eq (F : Polynomial (Polynomial ℚ)) (r : ℚ) :
    (ratSlice F r).map (algebraMap ℚ ℝ) = realSlice F (r : ℝ) := by
  unfold ratSlice realSlice
  rw [Polynomial.map_map]
  congr 1
  ext <;> simp

private lemma general_monic_slice_totally_real :
    ∀ F : Polynomial (Polynomial ℚ), F.Monic → 1 ≤ F.natDegree → ∀ x₀ : ℝ,
      (∃ roots : Fin F.natDegree → ℝ,
        StrictMono roots ∧ ∀ i : Fin F.natDegree, (realSlice F x₀).eval (roots i) = 0) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℚ, |(r : ℝ) - x₀| < δ →
        (ratSlice F r).natDegree = F.natDegree ∧ HasAllRealRoots (ratSlice F r) := by
  intro F hF hdeg1 x₀ ⟨roots, hmono, hroots⟩
  let d := F.natDegree
  have hp0_monic : (realSlice F x₀).Monic := hF.map _
  have hp0_deg : (realSlice F x₀).natDegree = d := hF.natDegree_map _
  let roots' : Fin (realSlice F x₀).natDegree → ℝ := fun i => roots (Fin.cast hp0_deg i)
  have hmono' : StrictMono roots' := fun i j hij => hmono hij
  have hroots' : ∀ i, (realSlice F x₀).eval (roots' i) = 0 := fun i => hroots _
  have hfact := monic_eq_prod_of_distinct_roots hp0_monic hmono' hroots'
  have hp0_eval : ∀ y : ℝ, (realSlice F x₀).eval y = ∏ i : Fin d, (y - roots i) := by
    intro y
    rw [hfact, Polynomial.eval_prod]
    refine Finset.prod_bij (fun i _ => Fin.cast hp0_deg i) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_univ _
    · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (fun x : Fin d => x.val) h)
    · intro j _; exact ⟨Fin.cast hp0_deg.symm j, Finset.mem_univ _, by ext; rfl⟩
    · intro i _; simp [roots']
  let u : Fin (d + 1) → ℝ := fun k =>
    if h0 : k.val = 0 then
      roots ⟨0, by omega⟩ - 1
    else if hd : k.val < d then
      (roots ⟨k.val - 1, by omega⟩ + roots ⟨k.val, hd⟩) / 2
    else
      roots ⟨d - 1, by omega⟩ + 1
  have hu_lt_root : ∀ (k : Fin (d + 1)) (i : Fin d), k.val ≤ i.val → u k < roots i := by
    intro k i hki
    unfold u
    split_ifs with h0 hd
    · have hle : roots ⟨0, by omega⟩ ≤ roots i := hmono.monotone (Nat.zero_le _)
      linarith
    · have h1 : roots ⟨k.val - 1, by omega⟩ < roots ⟨k.val, hd⟩ :=
        hmono (Fin.mk_lt_mk.mpr (by omega))
      have h2 : roots ⟨k.val, hd⟩ ≤ roots i := hmono.monotone hki
      linarith
    · omega
  have hroot_lt_u : ∀ (k : Fin (d + 1)) (i : Fin d), i.val < k.val → roots i < u k := by
    intro k i hik
    unfold u
    split_ifs with h0 hd
    · omega
    · have h1 : roots i ≤ roots ⟨k.val - 1, by omega⟩ := hmono.monotone (by
        show i.val ≤ k.val - 1; omega)
      have h2 : roots ⟨k.val - 1, by omega⟩ < roots ⟨k.val, hd⟩ :=
        hmono (Fin.mk_lt_mk.mpr (by omega))
      linarith
    · have hle : roots i ≤ roots ⟨d - 1, by omega⟩ := hmono.monotone (by
        show i.val ≤ d - 1; omega)
      linarith
  have hu_mono : StrictMono u := by
    intro k₁ k₂ hk
    have hlt : k₁.val < k₂.val := hk
    have hk1 : k₁.val < d := by omega
    exact lt_trans (hu_lt_root k₁ ⟨k₁.val, hk1⟩ le_rfl) (hroot_lt_u k₂ ⟨k₁.val, hk1⟩ hlt)
  have hsign0 : ∀ k : Fin (d + 1), 0 < (-1 : ℝ) ^ (d - k.val) * (realSlice F x₀).eval (u k) := by
    intro k
    rw [hp0_eval]
    have hpow : (-1 : ℝ) ^ (d - k.val) = ∏ i : Fin d, (if i.val < k.val then (1 : ℝ) else -1) := by
      rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
      congr 1
      have hcard : (Finset.univ.filter (fun i : Fin d => ¬ i.val < k.val)).card = d - k.val := by
        have hcomp : (Finset.univ.filter (fun i : Fin d => i.val < k.val)).card =
            min d k.val := by
          have hbij : (Finset.univ.filter (fun i : Fin d => i.val < k.val)).card =
              (Finset.range (min d k.val)).card := by
            refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
            · intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hi ⊢
              exact lt_min i.isLt hi
            · intro i₁ _ i₂ _ h; exact Fin.ext h
            · intro j hj
              simp only [Finset.mem_range, lt_min_iff] at hj
              refine ⟨⟨j, hj.1⟩, ?_, rfl⟩
              simp [hj.2]
          rw [hbij, Finset.card_range]
        have hsum := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin d))) (p := fun i : Fin d => i.val < k.val)
        rw [Finset.card_univ, Fintype.card_fin, hcomp] at hsum
        omega
      exact hcard.symm
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_pos fun i _ => ?_
    by_cases hik : i.val < k.val
    · rw [if_pos hik, one_mul]
      linarith [hroot_lt_u k i hik]
    · rw [if_neg hik, neg_one_mul, neg_sub]
      linarith [hu_lt_root k i (by omega)]
  have hex_delta : ∀ k : Fin (d + 1), ∃ δk : ℝ, 0 < δk ∧
      ∀ x : ℝ, |x - x₀| < δk → 0 < (-1 : ℝ) ^ (d - k.val) * (realSlice F x).eval (u k) := by
    intro k
    let g : ℝ → ℝ := fun x => (-1 : ℝ) ^ (d - k.val) * (realSlice F x).eval (u k)
    have hg_cont : ContinuousAt g x₀ :=
      (continuous_const.mul (realSlice_eval_continuous F (u k))).continuousAt
    obtain ⟨δk, hδk, hball⟩ := Metric.continuousAt_iff.mp hg_cont (g x₀) (hsign0 k)
    refine ⟨δk, hδk, fun x hx => ?_⟩
    have hdist : dist (g x) (g x₀) < g x₀ := by
      apply hball
      simpa [Real.dist_eq] using hx
    rw [Real.dist_eq] at hdist
    have := abs_lt.mp hdist
    linarith
  choose δk hδk_pos hδk_sign using hex_delta
  have hne_univ : (Finset.univ : Finset (Fin (d + 1))).Nonempty := ⟨0, Finset.mem_univ 0⟩
  let δ : ℝ := (Finset.univ.image δk).min' (hne_univ.image δk)
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_min'_iff]
    intro y hy
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hy
    obtain ⟨k, rfl⟩ := hy
    exact hδk_pos k
  have hδ_le : ∀ k : Fin (d + 1), δ ≤ δk k := fun k =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem δk (Finset.mem_univ k))
  refine ⟨δ, hδ_pos, fun r hr => ?_⟩
  have hr_deg : (ratSlice F r).natDegree = d := hF.natDegree_map _
  refine ⟨hr_deg, ?_⟩
  have hroot_ex : ∀ k : Fin d, ∃ y : ℝ, u k.castSucc < y ∧ y < u k.succ ∧
      ((ratSlice F r).map (algebraMap ℚ ℝ)).eval y = 0 := by
    intro k
    rw [realSlice_rat_eq]
    have hs1 := hδk_sign k.castSucc (r : ℝ) (lt_of_lt_of_le hr (hδ_le k.castSucc))
    have hs2 := hδk_sign k.succ (r : ℝ) (lt_of_lt_of_le hr (hδ_le k.succ))
    have hpow_rel : (-1 : ℝ) ^ (d - k.castSucc.val) = -((-1 : ℝ) ^ (d - k.succ.val)) := by
      have hk : d - k.castSucc.val = (d - k.succ.val) + 1 := by
        simp only [Fin.val_castSucc, Fin.val_succ]
        omega
      rw [hk, pow_succ]
      ring
    rw [hpow_rel, neg_mul] at hs1
    have hsign : ((realSlice F (r : ℝ)).eval (u k.castSucc) < 0 ∧
        0 < (realSlice F (r : ℝ)).eval (u k.succ)) ∨
        (0 < (realSlice F (r : ℝ)).eval (u k.castSucc) ∧
        (realSlice F (r : ℝ)).eval (u k.succ) < 0) := by
      rcases lt_or_gt_of_ne (pow_ne_zero (d - k.succ.val) (by norm_num : (-1 : ℝ) ≠ 0)) with hp | hp
      · right
        exact ⟨by nlinarith, by nlinarith⟩
      · left
        exact ⟨by nlinarith, by nlinarith⟩
    exact exists_root_of_sign_change (realSlice F (r : ℝ)).continuous
      (hu_mono (Fin.castSucc_lt_succ (i := k))) hsign
  choose y hy_lo hy_hi hy_root using hroot_ex
  refine ⟨fun i => y (Fin.cast hr_deg i), ?_, fun i => hy_root (Fin.cast hr_deg i)⟩
  intro i j hij
  have hijv : i.val < j.val := hij
  have hle : (Fin.cast hr_deg i).succ ≤ (Fin.cast hr_deg j).castSucc := by
    change i.val + 1 ≤ j.val
    omega
  exact lt_trans (hy_hi (Fin.cast hr_deg i))
    (lt_of_le_of_lt (hu_mono.monotone hle) (hy_lo (Fin.cast hr_deg j)))

end OMA.S_mo_160065.Proof

theorem OMA.solution : type_of% @OMA.S_mo_160065.main := by
  exact ⟨⟨OMA.S_mo_160065.Proof.quartic_no_rat_points,
      OMA.S_mo_160065.Proof.quartic_totally_real_point⟩,
    OMA.S_mo_160065.Proof.hyperelliptic_totally_real,
    OMA.S_mo_160065.Proof.general_monic_slice_totally_real⟩
