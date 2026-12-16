import OMAStatements.S_mo_212332

/-!
MathOverflow 212332, https://mathoverflow.net/questions/212332.
No such weight exists. The subgroup fixing the blocks individually is
invariant under conjugation by any permutation preserving the block system.
Its unique nonidentity element would therefore be central in S₃.
-/

open OMA.S_mo_212332
open scoped Pointwise

private theorem trivialCentre (σ : Equiv.Perm (Fin 3))
    (hc : ∀ τ : Equiv.Perm (Fin 3), τ * σ = σ * τ) : σ = 1 := by
  have fix (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
      σ a = a := by
    have h := DFunLike.congr_fun (hc (Equiv.swap b c)) a
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hab hac] at h
    have h₁ : σ a ≠ b := by
      intro e
      rw [e, Equiv.swap_apply_left] at h
      exact hbc h.symm
    have h₂ : σ a ≠ c := by
      intro e
      rw [e, Equiv.swap_apply_right] at h
      exact hbc h
    have exhaust : ∀ a b c d : Fin 3, a ≠ b → a ≠ c → b ≠ c → d ≠ b → d ≠ c → d = a := by
      intro a b c d; omega
    exact exhaust a b c _ hab hac hbc h₁ h₂
  apply Equiv.ext
  intro a
  fin_cases a
  · exact fix 0 1 2 (by decide) (by decide) (by decide)
  · exact fix 1 0 2 (by decide) (by decide) (by decide)
  · exact fix 2 0 1 (by decide) (by decide) (by decide)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_212332.main) := by
  rintro ⟨m, hm⟩
  obtain ⟨r, s, n, L, _, ⟨e⟩, ⟨f⟩, _⟩ := hm.1
  let a := e.symm (Multiplicative.ofAdd (1 : ZMod 2))
  have ha : a ≠ 1 := by
    intro h
    have eq := congrArg e h
    rw [show e a = _ from e.apply_symm_apply _, map_one e] at eq
    exact (show Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 by decide) eq
  have ab (i : Fin 3) : a.val • blk (r := r) (s := s) (n := n) i = blk i :=
    (Subgroup.mem_iInf.mp a.property.1 i)
  have ain : a.val ∈ autoparatopismGroup L := by
    refine ⟨?_, a.property.2⟩
    change a.val • blocks r s n = blocks r s n
    ext B
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, (ab i).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨blk i, ⟨i, rfl⟩, ab i⟩
  let x : autoparatopismGroup L := ⟨a.val, ain⟩
  have comm (g : autoparatopismGroup L) : g * x = x * g := by
    let y := g * x * g⁻¹
    have yin : y.val ∈ autotopismGroup L := by
      refine ⟨Subgroup.mem_iInf.mpr ?_, y.property.2⟩
      intro i
      have h : (g⁻¹).val • blk i ∈ blocks r s n := by
        have hg : (g⁻¹).val • blocks r s n = blocks r s n := (g⁻¹).property.1
        exact hg ▸ Set.smul_mem_smul_set (a := (g⁻¹).val) (s := blocks r s n) (show blk i ∈ blocks r s n from ⟨i, rfl⟩)
      obtain ⟨j, hj⟩ := h
      change blk j = g.val⁻¹ • blk i at hj
      change (g.val * a.val * g.val⁻¹) • blk i = blk i
      rw [mul_smul, mul_smul, ← hj, ab, hj, smul_inv_smul]
    have hy : y ≠ 1 := by
      intro h
      have hx : x = 1 := by
        apply mul_left_cancel (a := g)
        simpa using (mul_inv_eq_iff_eq_mul.mp (show g * x * g⁻¹ = 1 from h))
      exact ha (Subtype.ext (congrArg (fun u : autoparatopismGroup L => u.val) hx))
    let b : autotopismGroup L := ⟨y.val, yin⟩
    have hb : b ≠ 1 := fun h => hy (Subtype.ext (congrArg (fun u : autotopismGroup L => u.val) h))
    have eq : b = a := by
      apply e.injective
      have unique : ∀ u v : Multiplicative (ZMod 2), u ≠ 1 → v ≠ 1 → u = v := by
        change ∀ u v : Fin 2, u ≠ 0 → v ≠ 0 → u = v
        intro u v; omega
      exact unique _ _ (fun h => hb (e.injective (h.trans (map_one e).symm)))
        (fun h => ha (e.injective (h.trans (map_one e).symm)))
    have h : y = x := Subtype.ext (congrArg (fun u : autotopismGroup L => u.val) eq)
    exact mul_inv_eq_iff_eq_mul.mp h
  have hfx : f x = 1 := by
    apply trivialCentre
    intro τ
    obtain ⟨g, rfl⟩ := f.surjective τ
    simpa only [map_mul] using congrArg f (comm g)
  have hx : x = 1 := f.injective (hfx.trans (map_one f).symm)
  exact ha (Subtype.ext (congrArg (fun u : autoparatopismGroup L => u.val) hx))
