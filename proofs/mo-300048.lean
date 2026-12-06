import OMAStatements.S_mo_300048

theorem OMA.solution : type_of% @OMA.S_mo_300048.main := by
  intro V _ _ p _ F _ _ hsecond o ho hplane hcones i j
  constructor
  · rintro ⟨hij, s, hs, hi, hj⟩
    obtain ⟨u, hu, hsu⟩ := hsecond s hs i hi j hj hij
    obtain ⟨l₁, b₁, ho₁, hs_eq, hs_lt⟩ := hplane s hs
    obtain ⟨l₂, b₂, ho₂, hu_eq, hu_lt⟩ := hplane u hu
    refine ⟨hij, l₁ + l₂, b₁ + b₂, ?_, ?_, ?_, ?_⟩
    · intro hl0
      have hlo : (l₁ + l₂) o = 0 := by rw [hl0]; rfl
      have hli : (l₁ + l₂) (p i) = 0 := by rw [hl0]; rfl
      have heq : (l₁ + l₂) (p i) = b₁ + b₂ := by
        have hiu : i ∈ u := by
          have : i ∈ s ∩ u := by rw [hsu]; simp
          exact (Finset.mem_inter.mp this).2
        simp [hs_eq i hi, hu_eq i hiu]
      have hlt : (l₁ + l₂) o < b₁ + b₂ := by
        simp only [LinearMap.add_apply]
        linarith
      linarith
    · have hiu : i ∈ u := by
        have : i ∈ s ∩ u := by rw [hsu]; simp
        exact (Finset.mem_inter.mp this).2
      simp [hs_eq i hi, hu_eq i hiu]
    · have hju : j ∈ u := by
        have : j ∈ s ∩ u := by rw [hsu]; simp
        exact (Finset.mem_inter.mp this).2
      simp [hs_eq j hj, hu_eq j hju]
    · intro k hki hkj
      have hk_not_inter : k ∉ s ∩ u := by
        rw [hsu]
        simp [hki, hkj]
      have hle₁ : l₁ (p k) ≤ b₁ := by
        by_cases hks : k ∈ s
        · exact le_of_eq (hs_eq k hks)
        · exact le_of_lt (hs_lt k hks)
      have hle₂ : l₂ (p k) ≤ b₂ := by
        by_cases hku : k ∈ u
        · exact le_of_eq (hu_eq k hku)
        · exact le_of_lt (hu_lt k hku)
      simp only [LinearMap.add_apply]
      by_cases hks : k ∈ s
      · have hku : k ∉ u := fun hku => hk_not_inter (Finset.mem_inter.mpr ⟨hks, hku⟩)
        have := hu_lt k hku
        linarith
      · have := hs_lt k hks
        linarith
  · rintro ⟨hij, l, b, hl_ne, hli, hlj, hlk⟩
    have hl_le_all : ∀ k : V, l (p k) ≤ b := by
      intro k
      by_cases hki : k = i
      · rw [hki, hli]
      · by_cases hkj : k = j
        · rw [hkj, hlj]
        · exact le_of_lt (hlk k hki hkj)
    have hl_hull : ∀ x ∈ convexHull ℝ (Set.range p), l x ≤ b := by
      have hconv : Convex ℝ {x : OMA.S_mo_300048.Space | l x ≤ b} := by
        intro x hx y hy a c ha hc hac
        simp only [Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at hx hy ⊢
        calc
          a * l x + c * l y ≤ a * b + c * b :=
            add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hc)
          _ = b := by rw [← add_mul, hac, one_mul]
      have hsub : Set.range p ⊆ {x : OMA.S_mo_300048.Space | l x ≤ b} := by
        rintro _ ⟨k, rfl⟩
        exact hl_le_all k
      exact convexHull_min hsub hconv
    have hlo : l o < b := by
      obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior o ho
      have hv_ex : ∃ v : OMA.S_mo_300048.Space, 0 < l v := by
        have hne_ex : ∃ v, l v ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hl_ne
          ext v
          exact hall v
        obtain ⟨v, hv⟩ := hne_ex
        rcases lt_or_gt_of_ne hv with hlt | hgt
        · refine ⟨-v, ?_⟩
          rw [map_neg]
          linarith
        · exact ⟨v, hgt⟩
      obtain ⟨v, hv_pos⟩ := hv_ex
      have hv_ne : v ≠ 0 := by
        intro h0
        rw [h0, map_zero] at hv_pos
        linarith
      have hvn_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      let δ : ℝ := ε / (2 * ‖v‖)
      have hδ_pos : 0 < δ := div_pos hε_pos (by positivity)
      have hmem : o + δ • v ∈ convexHull ℝ (Set.range p) := by
        have hball_mem : o + δ • v ∈ Metric.ball o ε := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_eq_abs, abs_of_pos hδ_pos]
          dsimp only [δ]
          have hcalc : ε / (2 * ‖v‖) * ‖v‖ = ε / 2 := by
            field_simp [ne_of_gt hvn_pos]
          linarith
        exact interior_subset (hball hball_mem)
      have hle := hl_hull (o + δ • v) hmem
      rw [map_add, map_smul, smul_eq_mul] at hle
      nlinarith
    let m : OMA.S_mo_300048.Space := (1 / 2 : ℝ) • p i + (1 / 2 : ℝ) • p j
    have hlm : l m = b := by
      simp only [m, map_add, map_smul, smul_eq_mul, hli, hlj]
      ring
    have hd_ne : m - o ≠ 0 := by
      intro h0
      have hmo : m = o := sub_eq_zero.mp h0
      rw [hmo] at hlm
      linarith
    obtain ⟨s, hs, t, ht_pos, hq_mem⟩ := hcones (m - o) hd_ne
    obtain ⟨ls, bs, hls_o, hls_eq, hls_lt⟩ := hplane s hs
    have hls_le : ∀ k : V, ls (p k) ≤ bs := by
      intro k
      by_cases hks : k ∈ s
      · exact le_of_eq (hls_eq k hks)
      · exact le_of_lt (hls_lt k hks)
    have hls_q : ls (o + t • (m - o)) = bs := by
      have hconv : Convex ℝ {x : OMA.S_mo_300048.Space | ls x = bs} := by
        intro x hx y hy a c _ _ hac
        simp only [Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at hx hy ⊢
        rw [hx, hy, ← add_mul, hac, one_mul]
      have hsub : p '' (↑s : Set V) ⊆ {x : OMA.S_mo_300048.Space | ls x = bs} := by
        rintro _ ⟨k, hk, rfl⟩
        exact hls_eq k hk
      exact convexHull_min hsub hconv hq_mem
    have hq_hull : o + t • (m - o) ∈ convexHull ℝ (Set.range p) :=
      convexHull_mono (Set.image_subset_range p _) hq_mem
    have hl_q : l (o + t • (m - o)) ≤ b := hl_hull _ hq_hull
    have ht_le : t ≤ 1 := by
      rw [map_add, map_smul, map_sub, smul_eq_mul, hlm] at hl_q
      nlinarith
    have hls_m_le : ls m ≤ bs := by
      simp only [m, map_add, map_smul, smul_eq_mul]
      linarith [hls_le i, hls_le j]
    have hls_m_eq : ls m = bs := by
      rw [map_add, map_smul, map_sub, smul_eq_mul] at hls_q
      nlinarith
    have hls_i : ls (p i) = bs := by
      simp only [m, map_add, map_smul, smul_eq_mul] at hls_m_eq
      linarith [hls_le i, hls_le j]
    have hls_j : ls (p j) = bs := by
      simp only [m, map_add, map_smul, smul_eq_mul] at hls_m_eq
      linarith [hls_le i, hls_le j]
    have hi_s : i ∈ s := by
      by_contra hni
      linarith [hls_lt i hni]
    have hj_s : j ∈ s := by
      by_contra hnj
      linarith [hls_lt j hnj]
    exact ⟨hij, s, hs, hi_s, hj_s⟩
