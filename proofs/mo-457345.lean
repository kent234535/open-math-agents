import OMAStatements.S_mo_457345

open OMA.S_mo_457345 Set
open scoped NNReal

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_457345.main) := by
  rintro ⟨C, claim⟩
  let T : ℝ := (C : ℝ) + 2
  let s : ℝ := (C : ℝ) + 1
  have hc : 0 ≤ (C : ℝ) := C.coe_nonneg
  have hT : 0 < T := by dsimp [T]; linarith
  have hs : 0 ≤ s := by dsimp [s]; linarith
  have hsum : s + 1 = T := by dsimp [s, T]; ring
  let x : ℝ := Real.exp (-T)
  let F : ℝ × ℝ → ℝ := fun p => Real.exp p.1 * p.2
  let g : ℝ → ℝ := fun t => Real.exp (t - T)
  have flowOnOrbit (t : ℝ) : F (t, x) = g t := by
    simp only [F, x, g, ← Real.exp_add, sub_eq_add_neg]
  have flow : RegularFlow F := by
    refine ⟨?_, ?_, fun z : ℝ => z, contDiff_id, ?_⟩
    · intro z
      simp [F]
    · intro a b z
      simp only [F, Real.exp_add, mul_assoc]
    · intro t z
      exact (Real.hasDerivAt_exp t).mul_const z
  have mono : StrictMono g := fun _ _ h => Real.exp_lt_exp.mpr (sub_lt_sub_right h T)
  have oneSided (a b : ℝ) (hab : a ≤ b) (hb : b ≤ T) : g b - g a ≤ b - a := by
    have h₁ : (1 + (a - b)) * g b ≤ g a := by
      calc
        _ ≤ Real.exp (a - b) * g b :=
          mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp (a - b)])
            (Real.exp_nonneg _)
        _ = _ := by
          dsimp [g]
          rw [← Real.exp_add]
          congr 1
          ring
    have h₂ : (b - a) * g b ≤ b - a :=
      mul_le_of_le_one_right (sub_nonneg.mpr hab) (Real.exp_le_one_iff.mpr (sub_nonpos.mpr hb))
    nlinarith only [h₁, h₂]
  have inputLip : LipschitzOnWith 1 F (Icc 0 T ×ˢ ({x} : Set ℝ)) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro ⟨a, u⟩ ⟨ha, hu⟩ ⟨b, v⟩ ⟨hb, hv⟩
    have hu' : u = x := hu
    have hv' : v = x := hv
    subst u
    subst v
    rw [flowOnOrbit, flowOnOrbit]
    simp only [NNReal.coe_one, one_mul, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    rw [Real.dist_eq, Real.dist_eq]
    rcases le_total a b with hab | hba
    · rw [abs_of_nonpos (sub_nonpos.mpr (mono.monotone hab)), abs_of_nonpos (sub_nonpos.mpr hab)]
      linarith only [oneSided a b hab hb.2]
    · rw [abs_of_nonneg (sub_nonneg.mpr (mono.monotone hba)), abs_of_nonneg (sub_nonneg.mpr hba)]
      exact oneSided b a hba ha.2
  obtain ⟨G, agree, semi, outLip⟩ := claim ℝ T {x} 1 F hT flow inputLip
  have orbit (t : ℝ) (ht : t ∈ Icc 0 T) : G (t, x) = g t :=
    (agree ⟨ht, mem_singleton x⟩).trans (flowOnOrbit t)
  have h1 : (1 : ℝ) ∈ Icc 0 T := ⟨by norm_num, by rw [← hsum]; linarith⟩
  have hst : s ∈ Icc 0 T := ⟨hs, by rw [← hsum]; linarith⟩
  have hs1 : s + 1 ∈ Icc 0 T := ⟨by linarith, hsum.le⟩
  have g0 : g 0 = x := by simp [g, x]
  have shifted : G (s, g 1) = g (s + 1) := by
    rw [← orbit 1 h1, ← semi.2 s 1 hs (by norm_num) hsum.le x]
    exact orbit (s + 1) hs1
  have shifted0 : G (s, g 0) = g s := by rw [g0, orbit s hst]
  have hbound := outLip.dist_le_mul (s, g 1) ⟨hst, mem_univ _⟩ (s, g 0) ⟨hst, mem_univ _⟩
  rw [shifted, shifted0] at hbound
  have hd : 0 < g 1 - g 0 := sub_pos.mpr (mono (by norm_num : (0 : ℝ) < 1))
  have hd' : 0 ≤ g (s + 1) - g s := sub_nonneg.mpr (mono.monotone (by linarith))
  simp only [mul_one, Prod.dist_eq, dist_self, max_eq_right dist_nonneg] at hbound
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg hd.le, abs_of_nonneg hd'] at hbound
  have gshift (t : ℝ) : g (s + t) = Real.exp s * g t := by
    dsimp [g]
    rw [show s + t - T = s + (t - T) by ring, Real.exp_add]
  have stretch : g (s + 1) - g s = Real.exp s * (g 1 - g 0) := by
    have h := gshift 0
    rw [add_zero] at h
    rw [gshift 1, h, ← mul_sub]
  rw [stretch] at hbound
  have why : Real.exp s ≤ (C : ℝ) := by
    by_contra! hn
    exact (not_lt_of_ge hbound) (mul_lt_mul_of_pos_right hn hd)
  have hsC : (C : ℝ) < s + 1 := by dsimp [s]; linarith
  exact (not_lt_of_ge why) (hsC.trans_le (Real.add_one_le_exp s))
