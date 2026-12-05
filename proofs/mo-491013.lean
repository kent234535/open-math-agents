import OMAStatements.S_mo_491013

/-- Disproof of the `LinearIndependent ℚ (P n r) ↔ n ≤ r` claim at `n = 3, r = 2`:
evaluating the linear combination at column `g₀ = Fin.castSucc : Fin 2 → Fin 3` and row
`σ ∘ g₀` separates all permutations `σ ∈ S₃`, because a permutation of `Fin 3` is uniquely
determined by its values on `0` and `1`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_491013.main) := by
  intro hmain
  have hiff := hmain 3 2 (by norm_num)
  have hnot : ¬ (3 ≤ 2) := by norm_num
  apply hnot
  rw [← hiff]
  rw [Fintype.linearIndependent_iff]
  intro c hc σ
  let g₀ : Fin 2 → Fin 3 := Fin.castSucc
  have hcomp_inj : ∀ τ : Equiv.Perm (Fin 3), τ ∘ g₀ = σ ∘ g₀ → τ = σ := by
    intro τ heq
    have h0 : τ 0 = σ 0 := congrFun heq 0
    have h1 : τ 1 = σ 1 := congrFun heq 1
    ext i
    fin_cases i
    · exact congrArg Fin.val h0
    · exact congrArg Fin.val h1
    · have hτ0 : τ 2 ≠ τ 0 := τ.injective.ne (by decide)
      have hτ1 : τ 2 ≠ τ 1 := τ.injective.ne (by decide)
      have hσ0 : σ 2 ≠ σ 0 := σ.injective.ne (by decide)
      have hσ1 : σ 2 ≠ σ 1 := σ.injective.ne (by decide)
      rw [h0] at hτ0
      rw [h1] at hτ1
      have h_eq : τ 2 = σ 2 := by
        have hfin : ∀ a b c d : Fin 3, a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → a = b := by
          decide
        exact hfin (τ 2) (σ 2) (σ 0) (σ 1) hτ0 hτ1 hσ0 hσ1 (σ.injective.ne (by decide))
      exact congrArg Fin.val h_eq
  have hentry : (∑ τ : Equiv.Perm (Fin 3), c τ • OMA.S_mo_491013.P 3 2 τ) (σ ∘ g₀) g₀ = 0 := by
    rw [hc]
    rfl
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, OMA.S_mo_491013.P] at hentry
  have hterm : ∀ τ : Equiv.Perm (Fin 3),
      c τ * (if σ ∘ g₀ = τ ∘ g₀ then (1 : ℚ) else 0) = if τ = σ then c σ else 0 := by
    intro τ
    by_cases h : τ = σ
    · subst h
      simp
    · have hne : σ ∘ g₀ ≠ τ ∘ g₀ := fun heq => h (hcomp_inj τ heq.symm)
      simp [h, hne]
  simp_rw [hterm] at hentry
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hentry
  exact hentry
