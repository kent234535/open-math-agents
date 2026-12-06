import OMAStatements.S_mo_190974

/-!
# Disproof of MathOverflow 190974

Conjugation by the transposition `(0 1)` defines an automorphism `g = conj (Equiv.swap 0 1)`
of `S = alternatingGroup (Fin 5)` of order `2`. It is neither `1`, nor `conj (Equiv.swap 2 3)`
(they act differently on `(0 1)(0 2)`), nor `conj s.val` for any even permutation `s ∈ S`
(since the centralizer of `S` in `Equiv.Perm (Fin 5)` is trivial and `(0 1)` is odd).
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_190974.main) := by
  intro hmain
  let g : MulAut OMA.S_mo_190974.S := OMA.S_mo_190974.conj (Equiv.swap (0 : Fin 5) 1)
  let c₁ : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 0 2
  let c₂ : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 0 3
  let c₃ : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 0 4
  have hc₁ : c₁ ∈ alternatingGroup (Fin 5) := Equiv.Perm.mem_alternatingGroup.mpr (by decide)
  have hc₂ : c₂ ∈ alternatingGroup (Fin 5) := Equiv.Perm.mem_alternatingGroup.mpr (by decide)
  have hc₃ : c₃ ∈ alternatingGroup (Fin 5) := Equiv.Perm.mem_alternatingGroup.mpr (by decide)
  have hg_ne1 : g ≠ 1 := by
    intro h
    have h1 := congrArg (fun φ : MulAut OMA.S_mo_190974.S => (φ ⟨c₁, hc₁⟩).val) h
    change Equiv.swap (0 : Fin 5) 1 * c₁ * (Equiv.swap 0 1)⁻¹ = c₁ at h1
    exact absurd h1 (by decide)
  have hg_sq : g ^ 2 = 1 := by
    rw [sq]
    apply MulEquiv.ext
    intro x
    apply Subtype.ext
    change Equiv.swap (0 : Fin 5) 1 *
        (Equiv.swap (0 : Fin 5) 1 * x.val * (Equiv.swap (0 : Fin 5) 1)⁻¹) *
        (Equiv.swap (0 : Fin 5) 1)⁻¹ = x.val
    have hsw : Equiv.swap (0 : Fin 5) 1 * Equiv.swap (0 : Fin 5) 1 = 1 := by decide
    have hinv : (Equiv.swap (0 : Fin 5) 1)⁻¹ = Equiv.swap (0 : Fin 5) 1 := by decide
    rw [hinv]
    calc
      Equiv.swap (0 : Fin 5) 1 *
          (Equiv.swap (0 : Fin 5) 1 * x.val * Equiv.swap (0 : Fin 5) 1) *
          Equiv.swap (0 : Fin 5) 1
        = (Equiv.swap (0 : Fin 5) 1 * Equiv.swap (0 : Fin 5) 1) * x.val *
            (Equiv.swap (0 : Fin 5) 1 * Equiv.swap (0 : Fin 5) 1) := by simp [mul_assoc]
      _ = x.val := by rw [hsw, one_mul, mul_one]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hord : orderOf g = 2 := orderOf_eq_prime hg_sq hg_ne1
  rcases hmain g hord with ⟨s, hs⟩ | h23 | h1
  · let u : Equiv.Perm (Fin 5) := s.val⁻¹ * Equiv.swap (0 : Fin 5) 1
    have hcomm : ∀ (c : Equiv.Perm (Fin 5)) (hc : c ∈ alternatingGroup (Fin 5)),
        u * c = c * u := by
      intro c hc
      have heq := congrArg (fun φ : MulAut OMA.S_mo_190974.S => (φ ⟨c, hc⟩).val) hs
      change Equiv.swap (0 : Fin 5) 1 * c * (Equiv.swap 0 1)⁻¹ = s.val * c * s.val⁻¹ at heq
      dsimp only [u]
      calc
        s.val⁻¹ * Equiv.swap (0 : Fin 5) 1 * c
          = s.val⁻¹ * (Equiv.swap (0 : Fin 5) 1 * c * (Equiv.swap 0 1)⁻¹) *
              Equiv.swap (0 : Fin 5) 1 := by simp [mul_assoc]
        _ = s.val⁻¹ * (s.val * c * s.val⁻¹) * Equiv.swap (0 : Fin 5) 1 := by rw [heq]
        _ = c * (s.val⁻¹ * Equiv.swap (0 : Fin 5) 1) := by simp [mul_assoc]
    have hfix : ∀ (c : Equiv.Perm (Fin 5)) (x : Fin 5),
        u * c = c * u → c x = x → c (u x) = u x := by
      intro c x huc hx
      calc
        c (u x) = (c * u) x := rfl
        _ = (u * c) x := by rw [huc]
        _ = u (c x) := rfl
        _ = u x := by rw [hx]
    have hu2 : u 2 = 2 := by
      have h2 := hfix c₂ 2 (hcomm c₂ hc₂) (by decide)
      have h3 := hfix c₃ 2 (hcomm c₃ hc₃) (by decide)
      generalize u 2 = x at h2 h3
      revert x h2 h3
      decide
    have hu3 : u 3 = 3 := by
      have h1 := hfix c₁ 3 (hcomm c₁ hc₁) (by decide)
      have h3 := hfix c₃ 3 (hcomm c₃ hc₃) (by decide)
      generalize u 3 = x at h1 h3
      revert x h1 h3
      decide
    have hu4 : u 4 = 4 := by
      have h1 := hfix c₁ 4 (hcomm c₁ hc₁) (by decide)
      have h2 := hfix c₂ 4 (hcomm c₂ hc₂) (by decide)
      generalize u 4 = x at h1 h2
      revert x h1 h2
      decide
    have hu1_val : u 1 = 1 := by
      have hc12 : c₁ 2 = 1 := by decide
      calc
        u 1 = u (c₁ 2) := by rw [hc12]
        _ = (u * c₁) 2 := rfl
        _ = (c₁ * u) 2 := by rw [hcomm c₁ hc₁]
        _ = c₁ (u 2) := rfl
        _ = c₁ 2 := by rw [hu2]
        _ = 1 := hc12
    have hu0 : u 0 = 0 := by
      have hc11 : c₁ 1 = 0 := by decide
      calc
        u 0 = u (c₁ 1) := by rw [hc11]
        _ = (u * c₁) 1 := rfl
        _ = (c₁ * u) 1 := by rw [hcomm c₁ hc₁]
        _ = c₁ (u 1) := rfl
        _ = c₁ 1 := by rw [hu1_val]
        _ = 0 := hc11
    have hu1 : u = 1 := by
      apply Equiv.ext
      intro i
      fin_cases i
      · exact hu0
      · exact hu1_val
      · exact hu2
      · exact hu3
      · exact hu4
    have hs_eq : s.val = Equiv.swap (0 : Fin 5) 1 := by
      calc
        s.val = s.val * 1 := (mul_one _).symm
        _ = s.val * (s.val⁻¹ * Equiv.swap (0 : Fin 5) 1) := by rw [← hu1]
        _ = Equiv.swap (0 : Fin 5) 1 := by simp
    have hsign : Equiv.Perm.sign (Equiv.swap (0 : Fin 5) 1) = 1 := by
      rw [← hs_eq]
      exact Equiv.Perm.mem_alternatingGroup.mp s.property
    exact absurd hsign (by decide)
  · have heq := congrArg (fun φ : MulAut OMA.S_mo_190974.S => (φ ⟨c₁, hc₁⟩).val) h23
    change Equiv.swap (0 : Fin 5) 1 * c₁ * (Equiv.swap 0 1)⁻¹ =
      Equiv.swap (2 : Fin 5) 3 * c₁ * (Equiv.swap 2 3)⁻¹ at heq
    exact absurd heq (by decide)
  · exact hg_ne1 h1
