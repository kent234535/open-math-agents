import OMAStatements.S_mo_304215

open OMA.S_mo_304215

namespace OMA.P_mo_304215

-- Helpers for Multiplicative (ZMod 2) and inversionSpaceGroup

private lemma zmod2_mul_cases (c : Multiplicative (ZMod 2)) :
    c = 1 ∨ c = Multiplicative.ofAdd (1 : ZMod 2) := by
  have h : Multiplicative.toAdd c = 0 ∨ Multiplicative.toAdd c = 1 := by
    rcases Multiplicative.toAdd c with ⟨val, hlt⟩
    match val, hlt with
    | 0, _ => left; rfl
    | 1, _ => right; rfl
  rcases h with h0 | h1
  · left; exact Multiplicative.toAdd.injective (by simpa using h0)
  · right; exact Multiplicative.toAdd.injective (by simpa using h1)

private lemma zmod2_one_ne : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by
  intro h
  have h1 : (1 : ZMod 2) = 0 := congrArg Multiplicative.toAdd h
  exact one_ne_zero h1

private lemma zmod2_one_sq :
    Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
  apply Multiplicative.toAdd.injective
  change (1 : ZMod 2) + 1 = 0
  decide

private lemma zmod2_neg (z : ZMod 2) : -z = z := by
  revert z; decide

private lemma zmod2_ite (z : ZMod 2) :
    (if z = 0 then (0 : ℤ) else 1) • (1 : ZMod 2) = z := by
  rcases z with ⟨v, hv⟩
  match v with
  | 0 => rfl
  | 1 => rfl

private lemma inversionHom_one (d : ℕ) (v : Multiplicative (Fin d → ℤ)) :
    inversionHom d (Multiplicative.ofAdd (1 : ZMod 2)) v = v⁻¹ := by
  simp [inversionHom]

-- Part 2: H¹(ℤ^d ⋊_{-1} ℤ/2ℤ, ℤ) = 0 for all d

private theorem h1_inversionSpaceGroup_subsingleton (d : ℕ) :
    Subsingleton (groupCohomology (Rep.trivial ℤ (inversionSpaceGroup d) ℤ) 1) := by
  have e := (groupCohomology.H1IsoOfIsTrivial
    (Rep.trivial ℤ (inversionSpaceGroup d) ℤ)).toLinearEquiv
  suffices hsub : Subsingleton (Additive (inversionSpaceGroup d) →+ ℤ) by
    exact e.toEquiv.subsingleton
  refine ⟨fun f g => ?_⟩
  have hzero : ∀ φ : Additive (inversionSpaceGroup d) →+ ℤ, φ = 0 := by
    intro φ
    ext x
    change φ x = 0
    set g0 : inversionSpaceGroup d := Additive.toMul x
    have hx : x = Additive.ofMul g0 := rfl
    rw [hx]
    let s : inversionSpaceGroup d := SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 2))
    have hs2 : s * s = 1 := by
      dsimp only [s]
      rw [← map_mul, zmod2_one_sq, map_one]
    have hφs : φ (Additive.ofMul s) = 0 := by
      have h2 : φ (Additive.ofMul s) + φ (Additive.ofMul s) = 0 := by
        rw [← map_add]
        have : Additive.ofMul s + Additive.ofMul s = Additive.ofMul (s * s) := rfl
        rw [this, hs2]
        exact map_zero φ
      omega
    have hφinl : ∀ v : Multiplicative (Fin d → ℤ),
        φ (Additive.ofMul (SemidirectProduct.inl v : inversionSpaceGroup d)) = 0 := by
      intro v
      let t : inversionSpaceGroup d := SemidirectProduct.inl v
      have hconj : s * t * s = t⁻¹ := by
        ext
        · simp [s, t, inversionHom_one]
        · simp [s, t, zmod2_one_sq]
      have h1 : φ (Additive.ofMul (s * t * s)) =
          φ (Additive.ofMul s) + φ (Additive.ofMul t) + φ (Additive.ofMul s) := by
        change φ (Additive.ofMul s + Additive.ofMul t + Additive.ofMul s) = _
        rw [map_add, map_add]
      have h2 : φ (Additive.ofMul (t⁻¹)) = -φ (Additive.ofMul t) := by
        change φ (-Additive.ofMul t) = -φ (Additive.ofMul t)
        exact map_neg φ _
      rw [hconj, h2, hφs] at h1
      dsimp only [t] at h1
      omega
    have hdecomp : g0 = SemidirectProduct.inl g0.left * SemidirectProduct.inr g0.right := by
      ext <;> simp
    rw [hdecomp]
    have hadd : φ (Additive.ofMul (SemidirectProduct.inl g0.left * SemidirectProduct.inr g0.right)) =
        φ (Additive.ofMul (SemidirectProduct.inl g0.left)) +
          φ (Additive.ofMul (SemidirectProduct.inr g0.right)) := by
      change φ (Additive.ofMul (SemidirectProduct.inl g0.left) +
        Additive.ofMul (SemidirectProduct.inr g0.right)) = _
      exact map_add φ _ _
    rw [hadd, hφinl g0.left, zero_add]
    rcases zmod2_mul_cases g0.right with hr | hr
    · rw [hr, map_one]; exact map_zero φ
    · rw [hr]; exact hφs
  rw [hzero f, hzero g]

-- Part 3: H²(p2, ℤ) ≅ ℤ × (ℤ/2ℤ)³

private abbrev p2 : Type := inversionSpaceGroup 2
private abbrev trivP2 : Rep ℤ p2 := Rep.trivial ℤ p2 ℤ
private abbrev targetH2 : Type := ℤ × ZMod 2 × ZMod 2 × ZMod 2

private def mkP2 (x y : ℤ) (ε : Multiplicative (ZMod 2)) : p2 :=
  ⟨Multiplicative.ofAdd ![x, y], ε⟩

private def genA : p2 := mkP2 1 0 1
private def genB : p2 := mkP2 0 1 1
private def genS : p2 := mkP2 0 0 (Multiplicative.ofAdd (1 : ZMod 2))
private def genT1 : p2 := genS * genA
private def genT2 : p2 := genS * genB

private lemma p2_ext {g h : p2}
    (hx : Multiplicative.toAdd g.left 0 = Multiplicative.toAdd h.left 0)
    (hy : Multiplicative.toAdd g.left 1 = Multiplicative.toAdd h.left 1)
    (hε : g.right = h.right) : g = h := by
  ext i
  · fin_cases i
    · exact hx
    · exact hy
  · exact hε

private lemma p2_left_0_mul (g h : p2) :
    Multiplicative.toAdd (g * h).left 0 =
      Multiplicative.toAdd g.left 0 +
        if g.right = 1 then Multiplicative.toAdd h.left 0 else -Multiplicative.toAdd h.left 0 := by
  rcases zmod2_mul_cases g.right with hg | hg
  · simp [hg]
  · simp [hg, inversionHom_one]

private lemma p2_left_1_mul (g h : p2) :
    Multiplicative.toAdd (g * h).left 1 =
      Multiplicative.toAdd g.left 1 +
        if g.right = 1 then Multiplicative.toAdd h.left 1 else -Multiplicative.toAdd h.left 1 := by
  rcases zmod2_mul_cases g.right with hg | hg
  · simp [hg]
  · simp [hg, inversionHom_one]

private lemma genA_mul_genB : genA * genB = genB * genA := by
  apply p2_ext <;> simp [genA, genB, mkP2]

private lemma genS_sq : genS * genS = 1 := by
  apply p2_ext
  · simp [genS, mkP2, inversionHom_one]
  · simp [genS, mkP2, inversionHom_one]
  · simp [genS, mkP2, zmod2_one_sq]

private lemma genT1_sq : genT1 * genT1 = 1 := by
  apply p2_ext
  · simp [genT1, genS, genA, mkP2, inversionHom_one]
  · simp [genT1, genS, genA, mkP2, inversionHom_one]
  · simp [genT1, genS, genA, mkP2, zmod2_one_sq]

private lemma genT2_sq : genT2 * genT2 = 1 := by
  apply p2_ext
  · simp [genT2, genS, genB, mkP2, inversionHom_one]
  · simp [genT2, genS, genB, mkP2, inversionHom_one]
  · simp [genT2, genS, genB, mkP2, zmod2_one_sq]

private lemma genS_mul_genT1 : genS * genT1 = genA := by
  rw [genT1, ← mul_assoc, genS_sq, one_mul]

private lemma genS_mul_genT2 : genS * genT2 = genB := by
  rw [genT2, ← mul_assoc, genS_sq, one_mul]

private def phiCocycle : groupCohomology.cocycles₂ trivP2 →ₗ[ℤ] targetH2 where
  toFun c :=
    ((c (genA, genB) : ℤ) - (c (genB, genA) : ℤ),
     (((c (genS, genS) : ℤ) - (c (1, 1) : ℤ) : ℤ) : ZMod 2),
     (((c (genT1, genT1) : ℤ) - (c (1, 1) : ℤ) : ℤ) : ZMod 2),
     (((c (genT2, genT2) : ℤ) - (c (1, 1) : ℤ) : ℤ) : ZMod 2))
  map_add' c₁ c₂ := by
    apply Prod.ext
    · change ((c₁ (genA, genB) : ℤ) + (c₂ (genA, genB) : ℤ)) -
          ((c₁ (genB, genA) : ℤ) + (c₂ (genB, genA) : ℤ)) =
        ((c₁ (genA, genB) : ℤ) - (c₁ (genB, genA) : ℤ)) +
          ((c₂ (genA, genB) : ℤ) - (c₂ (genB, genA) : ℤ))
      ring
    · apply Prod.ext
      · change ((((c₁ (genS, genS) : ℤ) + (c₂ (genS, genS) : ℤ)) -
            ((c₁ (1, 1) : ℤ) + (c₂ (1, 1) : ℤ)) : ℤ) : ZMod 2) =
          (((c₁ (genS, genS) : ℤ) - (c₁ (1, 1) : ℤ) : ℤ) : ZMod 2) +
            (((c₂ (genS, genS) : ℤ) - (c₂ (1, 1) : ℤ) : ℤ) : ZMod 2)
        push_cast; ring
      · apply Prod.ext
        · change ((((c₁ (genT1, genT1) : ℤ) + (c₂ (genT1, genT1) : ℤ)) -
              ((c₁ (1, 1) : ℤ) + (c₂ (1, 1) : ℤ)) : ℤ) : ZMod 2) =
            (((c₁ (genT1, genT1) : ℤ) - (c₁ (1, 1) : ℤ) : ℤ) : ZMod 2) +
              (((c₂ (genT1, genT1) : ℤ) - (c₂ (1, 1) : ℤ) : ℤ) : ZMod 2)
          push_cast; ring
        · change ((((c₁ (genT2, genT2) : ℤ) + (c₂ (genT2, genT2) : ℤ)) -
              ((c₁ (1, 1) : ℤ) + (c₂ (1, 1) : ℤ)) : ℤ) : ZMod 2) =
            (((c₁ (genT2, genT2) : ℤ) - (c₁ (1, 1) : ℤ) : ℤ) : ZMod 2) +
              (((c₂ (genT2, genT2) : ℤ) - (c₂ (1, 1) : ℤ) : ℤ) : ZMod 2)
          push_cast; ring
  map_smul' r c := by
    apply Prod.ext
    · change (r * (c (genA, genB) : ℤ)) - (r * (c (genB, genA) : ℤ)) =
        r * ((c (genA, genB) : ℤ) - (c (genB, genA) : ℤ))
      ring
    · apply Prod.ext
      · change (((r * (c (genS, genS) : ℤ)) - (r * (c (1, 1) : ℤ)) : ℤ) : ZMod 2) =
          r • (((c (genS, genS) : ℤ) - (c (1, 1) : ℤ) : ℤ) : ZMod 2)
        rw [zsmul_eq_mul]; push_cast; ring
      · apply Prod.ext
        · change (((r * (c (genT1, genT1) : ℤ)) - (r * (c (1, 1) : ℤ)) : ℤ) : ZMod 2) =
            r • (((c (genT1, genT1) : ℤ) - (c (1, 1) : ℤ) : ℤ) : ZMod 2)
          rw [zsmul_eq_mul]; push_cast; ring
        · change (((r * (c (genT2, genT2) : ℤ)) - (r * (c (1, 1) : ℤ)) : ℤ) : ZMod 2) =
            r • (((c (genT2, genT2) : ℤ) - (c (1, 1) : ℤ) : ℤ) : ZMod 2)
          rw [zsmul_eq_mul]; push_cast; ring

private lemma phiCocycle_coboundary (c : groupCohomology.cocycles₂ trivP2)
    (hc : (c : p2 × p2 → ℤ) ∈ groupCohomology.coboundaries₂ trivP2) :
    phiCocycle c = 0 := by
  rcases hc with ⟨β, hβ⟩
  have hval : ∀ g h : p2, (c (g, h) : ℤ) = (β h : ℤ) - (β (g * h) : ℤ) + (β g : ℤ) := by
    intro g h
    have := congrFun hβ (g, h)
    simpa [groupCohomology.d₁₂_hom_apply, Rep.trivial] using this.symm
  have hinv : ∀ t : p2, t * t = 1 → (((c (t, t) : ℤ) - (c (1, 1) : ℤ) : ℤ) : ZMod 2) = 0 := by
    intro t ht
    rw [hval t t, hval 1 1, ht, one_mul]
    have h2 : ((β t : ℤ) - (β 1 : ℤ) + (β t : ℤ)) - ((β 1 : ℤ) - (β 1 : ℤ) + (β 1 : ℤ)) =
        2 * ((β t : ℤ) - (β 1 : ℤ)) := by ring
    rw [h2]
    push_cast
    have h20 : (2 : ZMod 2) = 0 := rfl
    rw [h20, zero_mul]
  apply Prod.ext
  · change (c (genA, genB) : ℤ) - (c (genB, genA) : ℤ) = 0
    rw [hval genA genB, hval genB genA, genA_mul_genB]
    ring
  · apply Prod.ext
    · exact hinv genS genS_sq
    · apply Prod.ext
      · exact hinv genT1 genT1_sq
      · exact hinv genT2 genT2_sq

-- Four explicit 2-cocycles spanning ℤ × (ℤ/2ℤ)³

private def cocycleFree : groupCohomology.cocycles₂ trivP2 :=
  ⟨fun gh =>
    (if gh.1.right = 1 then (1 : ℤ) else -1) *
      Multiplicative.toAdd gh.1.left 0 * Multiplicative.toAdd gh.2.left 1, by
    rw [groupCohomology.mem_cocycles₂_def]
    intro g h j
    change ((if h.right = 1 then (1 : ℤ) else -1) *
        Multiplicative.toAdd h.left 0 * Multiplicative.toAdd j.left 1) -
      ((if (g * h).right = 1 then (1 : ℤ) else -1) *
        Multiplicative.toAdd (g * h).left 0 * Multiplicative.toAdd j.left 1) +
      ((if g.right = 1 then (1 : ℤ) else -1) *
        Multiplicative.toAdd g.left 0 * Multiplicative.toAdd (h * j).left 1) -
      ((if g.right = 1 then (1 : ℤ) else -1) *
        Multiplicative.toAdd g.left 0 * Multiplicative.toAdd h.left 1) = 0
    rw [p2_left_0_mul g h, p2_left_1_mul h j]
    rcases zmod2_mul_cases g.right with hg | hg <;>
      rcases zmod2_mul_cases h.right with hh | hh
    · simp [hg, hh]; ring
    · simp [hg, hh]; ring
    · simp [hg, hh]; ring
    · simp [hg, hh, zmod2_one_sq]; ring⟩

private def cocycleBockstein (χ : p2 →* Multiplicative (ZMod 2)) :
    groupCohomology.cocycles₂ trivP2 :=
  ⟨fun gh => if χ gh.1 ≠ 1 ∧ χ gh.2 ≠ 1 then 1 else 0, by
    rw [groupCohomology.mem_cocycles₂_def]
    intro g h j
    change (if χ h ≠ 1 ∧ χ j ≠ 1 then (1 : ℤ) else 0) -
      (if χ (g * h) ≠ 1 ∧ χ j ≠ 1 then 1 else 0) +
      (if χ g ≠ 1 ∧ χ (h * j) ≠ 1 then 1 else 0) -
      (if χ g ≠ 1 ∧ χ h ≠ 1 then 1 else 0) = 0
    rw [map_mul, map_mul]
    rcases zmod2_mul_cases (χ g) with hg | hg <;>
      rcases zmod2_mul_cases (χ h) with hh | hh <;>
      rcases zmod2_mul_cases (χ j) with hj | hj <;>
      simp [hg, hh, hj, zmod2_one_sq]⟩

private def chiEps : p2 →* Multiplicative (ZMod 2) :=
  SemidirectProduct.rightHom

private def chiX : p2 →* Multiplicative (ZMod 2) where
  toFun g := Multiplicative.ofAdd ((Multiplicative.toAdd g.left 0 : ℤ) : ZMod 2)
  map_one' := by simp
  map_mul' g h := by
    apply Multiplicative.toAdd.injective
    change ((Multiplicative.toAdd (g * h).left 0 : ℤ) : ZMod 2) =
      ((Multiplicative.toAdd g.left 0 : ℤ) : ZMod 2) +
        ((Multiplicative.toAdd h.left 0 : ℤ) : ZMod 2)
    rw [p2_left_0_mul g h]
    split_ifs
    · push_cast; rfl
    · push_cast; rw [zmod2_neg]

private def chiY : p2 →* Multiplicative (ZMod 2) where
  toFun g := Multiplicative.ofAdd ((Multiplicative.toAdd g.left 1 : ℤ) : ZMod 2)
  map_one' := by simp
  map_mul' g h := by
    apply Multiplicative.toAdd.injective
    change ((Multiplicative.toAdd (g * h).left 1 : ℤ) : ZMod 2) =
      ((Multiplicative.toAdd g.left 1 : ℤ) : ZMod 2) +
        ((Multiplicative.toAdd h.left 1 : ℤ) : ZMod 2)
    rw [p2_left_1_mul g h]
    split_ifs
    · push_cast; rfl
    · push_cast; rw [zmod2_neg]

private lemma cocycleFree_apply (g h : p2) :
    (cocycleFree (g, h) : ℤ) =
      (if g.right = 1 then (1 : ℤ) else -1) *
        Multiplicative.toAdd g.left 0 * Multiplicative.toAdd h.left 1 := rfl

private lemma cocycleBockstein_apply (χ : p2 →* Multiplicative (ZMod 2)) (g h : p2) :
    (cocycleBockstein χ (g, h) : ℤ) = if χ g ≠ 1 ∧ χ h ≠ 1 then 1 else 0 := rfl

private lemma phiCocycle_free : phiCocycle cocycleFree = (1, 0, 0, 0) := by
  apply Prod.ext
  · change (cocycleFree (genA, genB) : ℤ) - (cocycleFree (genB, genA) : ℤ) = 1
    rw [cocycleFree_apply, cocycleFree_apply]
    simp [genA, genB, mkP2]
  · apply Prod.ext
    · change (((cocycleFree (genS, genS) : ℤ) - (cocycleFree (1, 1) : ℤ) : ℤ) : ZMod 2) = 0
      rw [cocycleFree_apply, cocycleFree_apply]
      simp [genS, mkP2]
    · apply Prod.ext
      · change (((cocycleFree (genT1, genT1) : ℤ) - (cocycleFree (1, 1) : ℤ) : ℤ) : ZMod 2) = 0
        rw [cocycleFree_apply, cocycleFree_apply]
        simp [genT1, genS, genA, mkP2, inversionHom_one]
      · change (((cocycleFree (genT2, genT2) : ℤ) - (cocycleFree (1, 1) : ℤ) : ℤ) : ZMod 2) = 0
        rw [cocycleFree_apply, cocycleFree_apply]
        simp [genT2, genS, genB, mkP2, inversionHom_one]

private lemma phiCocycle_bockstein (χ : p2 →* Multiplicative (ZMod 2)) :
    phiCocycle (cocycleBockstein χ) =
      (0,
       if χ genS = 1 then 0 else 1,
       if χ genT1 = 1 then 0 else 1,
       if χ genT2 = 1 then 0 else 1) := by
  apply Prod.ext
  · change (cocycleBockstein χ (genA, genB) : ℤ) - (cocycleBockstein χ (genB, genA) : ℤ) = 0
    rw [cocycleBockstein_apply, cocycleBockstein_apply]
    by_cases h1 : χ genA = 1 <;> by_cases h2 : χ genB = 1 <;> simp [h1, h2]
  · apply Prod.ext
    · change (((cocycleBockstein χ (genS, genS) : ℤ) -
          (cocycleBockstein χ (1, 1) : ℤ) : ℤ) : ZMod 2) = _
      rw [cocycleBockstein_apply, cocycleBockstein_apply, map_one]
      by_cases h : χ genS = 1 <;> simp [h]
    · apply Prod.ext
      · change (((cocycleBockstein χ (genT1, genT1) : ℤ) -
            (cocycleBockstein χ (1, 1) : ℤ) : ℤ) : ZMod 2) = _
        rw [cocycleBockstein_apply, cocycleBockstein_apply, map_one]
        by_cases h : χ genT1 = 1 <;> simp [h]
      · change (((cocycleBockstein χ (genT2, genT2) : ℤ) -
            (cocycleBockstein χ (1, 1) : ℤ) : ℤ) : ZMod 2) = _
        rw [cocycleBockstein_apply, cocycleBockstein_apply, map_one]
        by_cases h : χ genT2 = 1 <;> simp [h]

private lemma phiCocycle_surjective : Function.Surjective phiCocycle := by
  rintro ⟨a, b1, b2, b3⟩
  have hS_eps : chiEps genS ≠ 1 := by simp [chiEps, genS, mkP2]
  have hT1_eps : chiEps genT1 ≠ 1 := by simp [chiEps, genT1, genS, genA, mkP2]
  have hT2_eps : chiEps genT2 ≠ 1 := by simp [chiEps, genT2, genS, genB, mkP2]
  have hS_X : chiX genS = 1 := by simp [chiX, genS, mkP2]
  have hT1_X : chiX genT1 ≠ 1 := by
    have h0 : Multiplicative.toAdd genT1.left 0 = -1 := by
      simp [genT1, genS, genA, mkP2, inversionHom_one]
    simp only [chiX, MonoidHom.coe_mk, OneHom.coe_mk, h0]
    intro h
    have := congrArg Multiplicative.toAdd h
    simp at this
  have hT2_X : chiX genT2 = 1 := by
    have h0 : Multiplicative.toAdd genT2.left 0 = 0 := by
      simp [genT2, genS, genB, mkP2, inversionHom_one]
    simp [chiX, h0]
  have hS_Y : chiY genS = 1 := by simp [chiY, genS, mkP2]
  have hT1_Y : chiY genT1 = 1 := by
    have h1 : Multiplicative.toAdd genT1.left 1 = 0 := by
      simp [genT1, genS, genA, mkP2, inversionHom_one]
    simp [chiY, h1]
  have hT2_Y : chiY genT2 ≠ 1 := by
    have h1 : Multiplicative.toAdd genT2.left 1 = -1 := by
      simp [genT2, genS, genB, mkP2, inversionHom_one]
    simp only [chiY, MonoidHom.coe_mk, OneHom.coe_mk, h1]
    intro h
    have := congrArg Multiplicative.toAdd h
    simp at this
  let k1 : ℤ := if b1 = 0 then 0 else 1
  let k2 : ℤ := if b2 - b1 = 0 then 0 else 1
  let k3 : ℤ := if b3 - b1 = 0 then 0 else 1
  refine ⟨a • cocycleFree + k1 • cocycleBockstein chiEps +
    k2 • cocycleBockstein chiX + k3 • cocycleBockstein chiY, ?_⟩
  simp only [map_add, map_smul, phiCocycle_free, phiCocycle_bockstein,
    hS_eps, hT1_eps, hT2_eps, hS_X, hT1_X, hT2_X, hS_Y, hT1_Y, hT2_Y, ↓reduceIte,
    Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, zero_add]
  apply Prod.ext
  · simp
  · apply Prod.ext
    · exact zmod2_ite b1
    · apply Prod.ext
      · change k1 • (1 : ZMod 2) + k2 • (1 : ZMod 2) = b2
        rw [zmod2_ite b1, zmod2_ite (b2 - b1)]
        ring
      · change k1 • (1 : ZMod 2) + k3 • (1 : ZMod 2) = b3
        rw [zmod2_ite b1, zmod2_ite (b3 - b1)]
        ring

-- Central extension section construction for injectivity of phiCocycle modulo coboundaries

private def extMul (c : p2 × p2 → ℤ) (u v : ℤ × p2) : ℤ × p2 :=
  (u.1 + v.1 + c (u.2, v.2), u.2 * v.2)

private def extInv (c : p2 × p2 → ℤ) (u : ℤ × p2) : ℤ × p2 :=
  (-u.1 - c (u.2, u.2⁻¹), u.2⁻¹)

private def extNPow (c : p2 × p2 → ℤ) (u : ℤ × p2) : ℕ → ℤ × p2
  | 0 => (0, 1)
  | n + 1 => extMul c (extNPow c u n) u

private def extZPow (c : p2 × p2 → ℤ) (u : ℤ × p2) : ℤ → ℤ × p2
  | Int.ofNat n => extNPow c u n
  | Int.negSucc n => extNPow c (extInv c u) (n + 1)

private lemma extMul_assoc (c : groupCohomology.cocycles₂ trivP2) (u v w : ℤ × p2) :
    extMul c (extMul c u v) w = extMul c u (extMul c v w) := by
  have hc := (groupCohomology.mem_cocycles₂_def (A := trivP2) c).mp c.2 u.2 v.2 w.2
  have hc' : (c (v.2, w.2) : ℤ) - (c (u.2 * v.2, w.2) : ℤ) +
      (c (u.2, v.2 * w.2) : ℤ) - (c (u.2, v.2) : ℤ) = 0 := hc
  apply Prod.ext
  · change u.1 + v.1 + (c (u.2, v.2) : ℤ) + w.1 + (c (u.2 * v.2, w.2) : ℤ) =
      u.1 + (v.1 + w.1 + (c (v.2, w.2) : ℤ)) + (c (u.2, v.2 * w.2) : ℤ)
    linear_combination -hc'
  · exact mul_assoc u.2 v.2 w.2

private lemma extMul_one_left (c : groupCohomology.cocycles₂ trivP2)
    (h1 : (c (1, 1) : ℤ) = 0) (u : ℤ × p2) : extMul c (0, 1) u = u := by
  have hc : (c (1, u.2) : ℤ) = 0 := by
    rw [groupCohomology.cocycles₂_map_one_fst c u.2, h1]
  apply Prod.ext
  · change 0 + u.1 + (c (1, u.2) : ℤ) = u.1; rw [hc]; ring
  · exact one_mul u.2

private lemma extMul_one_right (c : groupCohomology.cocycles₂ trivP2)
    (h1 : (c (1, 1) : ℤ) = 0) (u : ℤ × p2) : extMul c u (0, 1) = u := by
  have hc : (c (u.2, 1) : ℤ) = 0 := by
    have h := groupCohomology.cocycles₂_map_one_snd c u.2
    simpa [Rep.trivial, h1] using h
  apply Prod.ext
  · change u.1 + 0 + (c (u.2, 1) : ℤ) = u.1; rw [hc]; ring
  · exact mul_one u.2

private lemma extMul_inv_right (c : groupCohomology.cocycles₂ trivP2) (u : ℤ × p2) :
    extMul c u (extInv c u) = (0, 1) := by
  apply Prod.ext
  · change u.1 + (-u.1 - (c (u.2, u.2⁻¹) : ℤ)) + (c (u.2, u.2⁻¹) : ℤ) = 0; ring
  · exact mul_inv_cancel u.2

private lemma extMul_inv_left (c : groupCohomology.cocycles₂ trivP2)
    (h1 : (c (1, 1) : ℤ) = 0) (u : ℤ × p2) :
    extMul c (extInv c u) u = (0, 1) := by
  have hcoc := (groupCohomology.mem_cocycles₂_def (A := trivP2) c).mp c.2 u.2 u.2⁻¹ u.2
  have hcoc' : (c (u.2⁻¹, u.2) : ℤ) - (c (u.2 * u.2⁻¹, u.2) : ℤ) +
      (c (u.2, u.2⁻¹ * u.2) : ℤ) - (c (u.2, u.2⁻¹) : ℤ) = 0 := hcoc
  rw [mul_inv_cancel, inv_mul_cancel] at hcoc'
  have hl : (c (1, u.2) : ℤ) = 0 := by rw [groupCohomology.cocycles₂_map_one_fst c u.2, h1]
  have hr : (c (u.2, 1) : ℤ) = 0 := by
    have h := groupCohomology.cocycles₂_map_one_snd c u.2
    simpa [Rep.trivial, h1] using h
  rw [hl, hr] at hcoc'
  apply Prod.ext
  · change (-u.1 - (c (u.2, u.2⁻¹) : ℤ)) + u.1 + (c (u.2⁻¹, u.2) : ℤ) = 0
    linear_combination hcoc'
  · exact inv_mul_cancel u.2

private lemma extNPow_add (c : groupCohomology.cocycles₂ trivP2)
    (h1 : (c (1, 1) : ℤ) = 0) (u : ℤ × p2) (m n : ℕ) :
    extMul c (extNPow c u m) (extNPow c u n) = extNPow c u (m + n) := by
  induction n with
  | zero => simp [extNPow, extMul_one_right c h1]
  | succ k ih =>
    change extMul c (extNPow c u m) (extMul c (extNPow c u k) u) =
      extMul c (extNPow c u (m + k)) u
    rw [← extMul_assoc c, ih]

private lemma extNPow_comm_self (c : groupCohomology.cocycles₂ trivP2)
    (h1 : (c (1, 1) : ℤ) = 0) (u : ℤ × p2) (n : ℕ) :
    extMul c u (extNPow c u n) = extMul c (extNPow c u n) u := by
  induction n with
  | zero => simp [extNPow, extMul_one_left c h1, extMul_one_right c h1]
  | succ k ih =>
    simp only [extNPow]
    rw [← extMul_assoc c, ih]

private lemma extNPow_mul_inv (c : groupCohomology.cocycles₂ trivP2)
    (h1 : (c (1, 1) : ℤ) = 0) (u : ℤ × p2) (m n : ℕ) :
    extMul c (extNPow c u m) (extNPow c (extInv c u) n) =
      if n ≤ m then extNPow c u (m - n) else extNPow c (extInv c u) (n - m) := by
  induction n generalizing m with
  | zero => simp [extNPow, extMul_one_right c h1]
  | succ k ih =>
    cases m with
    | zero =>
      simp only [extNPow, Nat.sub_zero, Nat.not_add_one_le_zero, ↓reduceIte]
      rw [extMul_one_left c h1]
    | succ j =>
      have hstep : extMul c (extNPow c u (j + 1)) (extNPow c (extInv c u) (k + 1)) =
          extMul c (extNPow c u j) (extNPow c (extInv c u) k) := by
        calc extMul c (extMul c (extNPow c u j) u)
                (extMul c (extNPow c (extInv c u) k) (extInv c u))
            = extMul c (extMul c (extNPow c u j) u)
                (extMul c (extInv c u) (extNPow c (extInv c u) k)) := by
              rw [extNPow_comm_self c h1 (extInv c u) k]
          _ = extMul c (extNPow c u j)
                (extMul c (extMul c u (extInv c u)) (extNPow c (extInv c u) k)) := by
              rw [extMul_assoc c, ← extMul_assoc c u]
          _ = extMul c (extNPow c u j) (extNPow c (extInv c u) k) := by
              rw [extMul_inv_right c u, extMul_one_left c h1]
      rw [hstep, ih j]
      by_cases hkj : k ≤ j
      · have h1' : k + 1 ≤ j + 1 := Nat.succ_le_succ hkj
        simp [hkj, h1', Nat.succ_sub_succ]
      · have h1' : ¬ (k + 1 ≤ j + 1) := fun h => hkj (Nat.le_of_succ_le_succ h)
        simp [hkj, h1', Nat.succ_sub_succ]

private lemma extNPow_inv_mul (c : groupCohomology.cocycles₂ trivP2)
    (h1 : (c (1, 1) : ℤ) = 0) (u : ℤ × p2) (m n : ℕ) :
    extMul c (extNPow c (extInv c u) m) (extNPow c u n) =
      if m ≤ n then extNPow c u (n - m) else extNPow c (extInv c u) (m - n) := by
  induction m generalizing n with
  | zero => simp [extNPow, extMul_one_left c h1]
  | succ j ih =>
    cases n with
    | zero =>
      simp only [extNPow, Nat.sub_zero, Nat.not_add_one_le_zero, ↓reduceIte]
      rw [extMul_one_right c h1]
    | succ k =>
      have hstep : extMul c (extNPow c (extInv c u) (j + 1)) (extNPow c u (k + 1)) =
          extMul c (extNPow c (extInv c u) j) (extNPow c u k) := by
        calc extMul c (extMul c (extNPow c (extInv c u) j) (extInv c u))
                (extMul c (extNPow c u k) u)
            = extMul c (extMul c (extNPow c (extInv c u) j) (extInv c u))
                (extMul c u (extNPow c u k)) := by
              rw [extNPow_comm_self c h1 u k]
          _ = extMul c (extNPow c (extInv c u) j)
                (extMul c (extMul c (extInv c u) u) (extNPow c u k)) := by
              rw [extMul_assoc c, ← extMul_assoc c (extInv c u)]
          _ = extMul c (extNPow c (extInv c u) j) (extNPow c u k) := by
              rw [extMul_inv_left c h1 u, extMul_one_left c h1]
      rw [hstep, ih k]
      by_cases hjk : j ≤ k
      · have h1' : j + 1 ≤ k + 1 := Nat.succ_le_succ hjk
        simp [hjk, h1', Nat.succ_sub_succ]
      · have h1' : ¬ (j + 1 ≤ k + 1) := fun h => hjk (Nat.le_of_succ_le_succ h)
        simp [hjk, h1', Nat.succ_sub_succ]

private lemma extZPow_add (c : groupCohomology.cocycles₂ trivP2)
    (h1 : (c (1, 1) : ℤ) = 0) (u : ℤ × p2) (m n : ℤ) :
    extMul c (extZPow c u m) (extZPow c u n) = extZPow c u (m + n) := by
  cases m with
  | ofNat a =>
    cases n with
    | ofNat b =>
      exact extNPow_add c h1 u a b
    | negSucc b =>
      change extMul c (extNPow c u a) (extNPow c (extInv c u) (b + 1)) = _
      rw [extNPow_mul_inv c h1 u a (b + 1)]
      by_cases h : b + 1 ≤ a
      · rw [if_pos h]
        have heq : (a : ℤ) + Int.negSucc b = ((a - (b + 1) : ℕ) : ℤ) := by omega
        change extNPow c u (a - (b + 1)) = extZPow c u ((a : ℤ) + Int.negSucc b)
        rw [heq]; rfl
      · rw [if_neg h]
        have heq : (a : ℤ) + Int.negSucc b = Int.negSucc (b - a) := by omega
        change extNPow c (extInv c u) (b + 1 - a) = extZPow c u ((a : ℤ) + Int.negSucc b)
        rw [heq]
        change extNPow c (extInv c u) (b + 1 - a) = extNPow c (extInv c u) (b - a + 1)
        congr 1; omega
  | negSucc a =>
    cases n with
    | ofNat b =>
      change extMul c (extNPow c (extInv c u) (a + 1)) (extNPow c u b) = _
      rw [extNPow_inv_mul c h1 u (a + 1) b]
      by_cases h : a + 1 ≤ b
      · rw [if_pos h]
        have heq : Int.negSucc a + (b : ℤ) = ((b - (a + 1) : ℕ) : ℤ) := by omega
        change extNPow c u (b - (a + 1)) = extZPow c u (Int.negSucc a + (b : ℤ))
        rw [heq]; rfl
      · rw [if_neg h]
        have heq : Int.negSucc a + (b : ℤ) = Int.negSucc (a - b) := by omega
        change extNPow c (extInv c u) (a + 1 - b) = extZPow c u (Int.negSucc a + (b : ℤ))
        rw [heq]
        change extNPow c (extInv c u) (a + 1 - b) = extNPow c (extInv c u) (a - b + 1)
        congr 1; omega
    | negSucc b =>
      change extMul c (extNPow c (extInv c u) (a + 1)) (extNPow c (extInv c u) (b + 1)) = _
      rw [extNPow_add c h1 (extInv c u) (a + 1) (b + 1)]
      have heq : Int.negSucc a + Int.negSucc b = Int.negSucc (a + b + 1) := by omega
      rw [heq]
      change extNPow c (extInv c u) (a + 1 + (b + 1)) = extNPow c (extInv c u) (a + b + 1 + 1)
      congr 1; omega

private lemma extZPow_comm (c : groupCohomology.cocycles₂ trivP2)
    (h1 : (c (1, 1) : ℤ) = 0) {u v : ℤ × p2} (huv : extMul c u v = extMul c v u) (m n : ℤ) :
    extMul c (extZPow c u m) (extZPow c v n) = extMul c (extZPow c v n) (extZPow c u m) := by
  have hinv_r : ∀ x y : ℤ × p2, extMul c x y = extMul c y x →
      extMul c x (extInv c y) = extMul c (extInv c y) x := by
    intro x y hxy
    have h : extMul c (extInv c y) (extMul c (extMul c x y) (extInv c y)) =
        extMul c (extInv c y) (extMul c (extMul c y x) (extInv c y)) := by rw [hxy]
    rw [extMul_assoc c x y, extMul_inv_right c y, extMul_one_right c h1] at h
    rw [← extMul_assoc c (extInv c y) (extMul c y x), ← extMul_assoc c (extInv c y) y,
      extMul_inv_left c h1 y, extMul_one_left c h1] at h
    exact h.symm
  have hnpow_l : ∀ x y : ℤ × p2, extMul c x y = extMul c y x → ∀ k : ℕ,
      extMul c (extNPow c x k) y = extMul c y (extNPow c x k) := by
    intro x y hxy k
    induction k with
    | zero => simp [extNPow, extMul_one_left c h1, extMul_one_right c h1]
    | succ j ih =>
      simp only [extNPow]
      rw [extMul_assoc c, hxy, ← extMul_assoc c, ih, extMul_assoc c]
  have hnpow_both : ∀ x y : ℤ × p2, extMul c x y = extMul c y x → ∀ j k : ℕ,
      extMul c (extNPow c x j) (extNPow c y k) = extMul c (extNPow c y k) (extNPow c x j) := by
    intro x y hxy j k
    exact (hnpow_l y (extNPow c x j) (hnpow_l x y hxy j).symm k).symm
  cases m with
  | ofNat a =>
    cases n with
    | ofNat b => exact hnpow_both u v huv a b
    | negSucc b => exact hnpow_both u (extInv c v) (hinv_r u v huv) a (b + 1)
  | negSucc a =>
    cases n with
    | ofNat b => exact hnpow_both (extInv c u) v (hinv_r v u huv.symm).symm (a + 1) b
    | negSucc b =>
      exact hnpow_both (extInv c u) (extInv c v)
        (hinv_r (extInv c u) v (hinv_r v u huv.symm).symm) (a + 1) (b + 1)

private lemma extZPow_conj_inv (c : groupCohomology.cocycles₂ trivP2)
    (h1 : (c (1, 1) : ℤ) = 0) {S u : ℤ × p2}
    (hS2 : extMul c S S = (0, 1))
    (hconj : extMul c S (extMul c u S) = extInv c u) (n : ℤ) :
    extMul c S (extZPow c u n) = extMul c (extZPow c u (-n)) S := by
  have hstep : extMul c S u = extMul c (extInv c u) S := by
    calc extMul c S u = extMul c (extMul c S u) (0, 1) := (extMul_one_right c h1 _).symm
      _ = extMul c (extMul c S u) (extMul c S S) := by rw [hS2]
      _ = extMul c (extMul c (extMul c S u) S) S := by rw [← extMul_assoc c]
      _ = extMul c (extMul c S (extMul c u S)) S := by rw [extMul_assoc c S u S]
      _ = extMul c (extInv c u) S := by rw [hconj]
  have hstep_inv : extMul c S (extInv c u) = extMul c u S := by
    calc extMul c S (extInv c u)
        = extMul c (extMul c u (extInv c u)) (extMul c S (extInv c u)) := by
          rw [extMul_inv_right c u, extMul_one_left c h1]
      _ = extMul c u (extMul c (extMul c (extInv c u) S) (extInv c u)) := by
          rw [extMul_assoc c, extMul_assoc c]
      _ = extMul c u (extMul c (extMul c S u) (extInv c u)) := by rw [← hstep]
      _ = extMul c u (extMul c S (extMul c u (extInv c u))) := by rw [extMul_assoc c S u]
      _ = extMul c u S := by rw [extMul_inv_right c u, extMul_one_right c h1]
  have hnpow : ∀ x y : ℤ × p2, extMul c S x = extMul c y S → ∀ k : ℕ,
      extMul c S (extNPow c x k) = extMul c (extNPow c y k) S := by
    intro x y hxy k
    induction k with
    | zero => simp [extNPow, extMul_one_left c h1, extMul_one_right c h1]
    | succ j ih =>
      simp only [extNPow]
      rw [← extMul_assoc c, ih, extMul_assoc c, hxy, ← extMul_assoc c]
  cases n with
  | ofNat a =>
    cases a with
    | zero => simp [extZPow, extNPow, extMul_one_left c h1, extMul_one_right c h1]
    | succ k =>
      have hneg : -(Int.ofNat (k + 1)) = Int.negSucc k := rfl
      rw [hneg]
      exact hnpow u (extInv c u) hstep (k + 1)
  | negSucc a =>
    have hneg : -(Int.negSucc a) = Int.ofNat (a + 1) := rfl
    rw [hneg]
    exact hnpow (extInv c u) u hstep_inv (a + 1)

private lemma extNPow_snd (c : p2 × p2 → ℤ) (u : ℤ × p2) (k : ℕ) :
    (extNPow c u k).2 = u.2 ^ k := by
  induction k with
  | zero => rfl
  | succ j ih =>
    change (extNPow c u j).2 * u.2 = u.2 ^ j * u.2
    rw [ih]

private lemma extZPow_snd (c : p2 × p2 → ℤ) (u : ℤ × p2) (n : ℤ) :
    (extZPow c u n).2 = u.2 ^ n := by
  cases n with
  | ofNat k => exact extNPow_snd c u k
  | negSucc k =>
    change (extNPow c (extInv c u) (k + 1)).2 = u.2 ^ Int.negSucc k
    rw [extNPow_snd, zpow_negSucc]
    change (u.2⁻¹) ^ (k + 1) = (u.2 ^ (k + 1))⁻¹
    rw [inv_pow]

private lemma genA_zpow (m : ℤ) : genA ^ m = mkP2 m 0 1 := by
  have h : ∀ k : ℕ, genA ^ k = mkP2 k 0 1 := by
    intro k
    induction k with
    | zero => apply p2_ext <;> simp [mkP2]
    | succ j ih =>
      rw [pow_succ, ih]
      apply p2_ext <;> simp [genA, mkP2]
  cases m with
  | ofNat k => exact h k
  | negSucc k =>
    rw [zpow_negSucc, h (k + 1)]
    symm
    apply eq_inv_of_mul_eq_one_left
    apply p2_ext
    · simp [mkP2]; omega
    · simp [mkP2]
    · simp [mkP2]

private lemma genB_zpow (n : ℤ) : genB ^ n = mkP2 0 n 1 := by
  have h : ∀ k : ℕ, genB ^ k = mkP2 0 k 1 := by
    intro k
    induction k with
    | zero => apply p2_ext <;> simp [mkP2]
    | succ j ih =>
      rw [pow_succ, ih]
      apply p2_ext <;> simp [genB, mkP2]
  cases n with
  | ofNat k => exact h k
  | negSucc k =>
    rw [zpow_negSucc, h (k + 1)]
    symm
    apply eq_inv_of_mul_eq_one_left
    apply p2_ext
    · simp [mkP2]
    · simp [mkP2]; omega
    · simp [mkP2]

private lemma coboundary_of_phiCocycle_eq_zero (c : groupCohomology.cocycles₂ trivP2)
    (h0 : phiCocycle c = 0) :
    (c : p2 × p2 → ℤ) ∈ groupCohomology.coboundaries₂ trivP2 := by
  let c0 : ℤ := c (1, 1)
  let c' : groupCohomology.cocycles₂ trivP2 :=
    ⟨fun p => (c p : ℤ) - c0, by
      rw [groupCohomology.mem_cocycles₂_def]
      intro g h j
      have hc : (c (h, j) : ℤ) - (c (g * h, j) : ℤ) + (c (g, h * j) : ℤ) - (c (g, h) : ℤ) = 0 :=
        (groupCohomology.mem_cocycles₂_def (A := trivP2) c).mp c.2 g h j
      change ((c (h, j) : ℤ) - c0) - ((c (g * h, j) : ℤ) - c0) +
        ((c (g, h * j) : ℤ) - c0) - ((c (g, h) : ℤ) - c0) = 0
      linear_combination hc⟩
  have hc'_1 : (c' (1, 1) : ℤ) = 0 := sub_self c0
  have hAB : (c' (genA, genB) : ℤ) = (c' (genB, genA) : ℤ) := by
    have h1 : (c (genA, genB) : ℤ) - (c (genB, genA) : ℤ) = 0 := congrArg Prod.fst h0
    change (c (genA, genB) : ℤ) - c0 = (c (genB, genA) : ℤ) - c0
    linear_combination h1
  have hS_even : ∃ k : ℤ, (c' (genS, genS) : ℤ) = 2 * k := by
    have h := congrArg (fun t => t.2.1) h0
    change (((c (genS, genS) : ℤ) - c0 : ℤ) : ZMod 2) = 0 at h
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd ((c (genS, genS) : ℤ) - c0) 2).mp h
  have hT1_even : ∃ k : ℤ, (c' (genT1, genT1) : ℤ) = 2 * k := by
    have h := congrArg (fun t => t.2.2.1) h0
    change (((c (genT1, genT1) : ℤ) - c0 : ℤ) : ZMod 2) = 0 at h
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd ((c (genT1, genT1) : ℤ) - c0) 2).mp h
  have hT2_even : ∃ k : ℤ, (c' (genT2, genT2) : ℤ) = 2 * k := by
    have h := congrArg (fun t => t.2.2.2) h0
    change (((c (genT2, genT2) : ℤ) - c0 : ℤ) : ZMod 2) = 0 at h
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd ((c (genT2, genT2) : ℤ) - c0) 2).mp h
  obtain ⟨k0, hk0⟩ := hS_even
  obtain ⟨k1, hk1⟩ := hT1_even
  obtain ⟨k2, hk2⟩ := hT2_even
  let S : ℤ × p2 := (-k0, genS)
  let T1 : ℤ × p2 := (-k1, genT1)
  let T2 : ℤ × p2 := (-k2, genT2)
  have hS2 : extMul c' S S = (0, 1) := by
    apply Prod.ext
    · change -k0 + -k0 + (c' (genS, genS) : ℤ) = 0; rw [hk0]; ring
    · exact genS_sq
  have hT12 : extMul c' T1 T1 = (0, 1) := by
    apply Prod.ext
    · change -k1 + -k1 + (c' (genT1, genT1) : ℤ) = 0; rw [hk1]; ring
    · exact genT1_sq
  have hT22 : extMul c' T2 T2 = (0, 1) := by
    apply Prod.ext
    · change -k2 + -k2 + (c' (genT2, genT2) : ℤ) = 0; rw [hk2]; ring
    · exact genT2_sq
  let A_ext : ℤ × p2 := extMul c' S T1
  let B_ext : ℤ × p2 := extMul c' S T2
  have hA_snd : A_ext.2 = genA := genS_mul_genT1
  have hB_snd : B_ext.2 = genB := genS_mul_genT2
  have hAB_comm : extMul c' A_ext B_ext = extMul c' B_ext A_ext := by
    apply Prod.ext
    · change A_ext.1 + B_ext.1 + (c' (A_ext.2, B_ext.2) : ℤ) =
        B_ext.1 + A_ext.1 + (c' (B_ext.2, A_ext.2) : ℤ)
      rw [hA_snd, hB_snd, hAB]; ring
    · change A_ext.2 * B_ext.2 = B_ext.2 * A_ext.2
      rw [hA_snd, hB_snd, genA_mul_genB]
  have hconj_gen : ∀ T : ℤ × p2, extMul c' T T = (0, 1) →
      extMul c' S (extMul c' (extMul c' S T) S) = extInv c' (extMul c' S T) := by
    intro T hT2
    let U := extMul c' S T
    have hmul : extMul c' (extMul c' S (extMul c' U S)) U = (0, 1) := by
      calc extMul c' (extMul c' S (extMul c' U S)) U
          = extMul c' (extMul c' (extMul c' S S) (extMul c' T S)) (extMul c' S T) := by
            dsimp only [U]
            rw [← extMul_assoc c' S, ← extMul_assoc c' S, extMul_assoc c' (extMul c' S S)]
        _ = extMul c' (extMul c' T S) (extMul c' S T) := by
            rw [hS2, extMul_one_left c' hc'_1]
        _ = extMul c' T (extMul c' (extMul c' S S) T) := by
            rw [extMul_assoc c' T, ← extMul_assoc c' S S]
        _ = (0, 1) := by rw [hS2, extMul_one_left c' hc'_1, hT2]
    calc extMul c' S (extMul c' U S)
        = extMul c' (extMul c' S (extMul c' U S)) (0, 1) := (extMul_one_right c' hc'_1 _).symm
      _ = extMul c' (extMul c' S (extMul c' U S)) (extMul c' U (extInv c' U)) := by
          rw [extMul_inv_right c' U]
      _ = extMul c' (extMul c' (extMul c' S (extMul c' U S)) U) (extInv c' U) := by
          rw [← extMul_assoc c']
      _ = extInv c' U := by rw [hmul, extMul_one_left c' hc'_1]
  have hconjA : extMul c' S (extMul c' A_ext S) = extInv c' A_ext := hconj_gen T1 hT12
  have hconjB : extMul c' S (extMul c' B_ext S) = extInv c' B_ext := hconj_gen T2 hT22
  let ψ : p2 → ℤ × p2 := fun g =>
    extMul c'
      (extMul c' (extZPow c' A_ext (Multiplicative.toAdd g.left 0))
        (extZPow c' B_ext (Multiplicative.toAdd g.left 1)))
      (if g.right = 1 then (0, 1) else S)
  have hψ_snd : ∀ g : p2, (ψ g).2 = g := by
    intro g
    dsimp only [ψ]
    change ((extZPow c' A_ext (Multiplicative.toAdd g.left 0)).2 *
      (extZPow c' B_ext (Multiplicative.toAdd g.left 1)).2) *
      (if g.right = 1 then (0, 1) else S).2 = g
    rw [extZPow_snd, extZPow_snd, hA_snd, hB_snd, genA_zpow, genB_zpow]
    rcases zmod2_mul_cases g.right with hg | hg
    · apply p2_ext
      · simp [hg, mkP2]
      · simp [hg, mkP2]
      · simp [hg, mkP2]
    · apply p2_ext
      · simp [hg, S, genS, mkP2]
      · simp [hg, S, genS, mkP2]
      · simp [hg, S, genS, mkP2]
  have hψ_mul : ∀ g h : p2, ψ (g * h) = extMul c' (ψ g) (ψ h) := by
    intro g h
    let x1 := Multiplicative.toAdd g.left 0
    let y1 := Multiplicative.toAdd g.left 1
    let x2 := Multiplicative.toAdd h.left 0
    let y2 := Multiplicative.toAdd h.left 1
    have hmul_ab : ∀ (a1 b1 a2 b2 : ℤ),
        extMul c' (extMul c' (extZPow c' A_ext a1) (extZPow c' B_ext b1))
          (extMul c' (extZPow c' A_ext a2) (extZPow c' B_ext b2)) =
        extMul c' (extZPow c' A_ext (a1 + a2)) (extZPow c' B_ext (b1 + b2)) := by
      intro a1 b1 a2 b2
      calc extMul c' (extMul c' (extZPow c' A_ext a1) (extZPow c' B_ext b1))
              (extMul c' (extZPow c' A_ext a2) (extZPow c' B_ext b2))
          = extMul c' (extZPow c' A_ext a1)
              (extMul c' (extMul c' (extZPow c' B_ext b1) (extZPow c' A_ext a2))
                (extZPow c' B_ext b2)) := by
            rw [extMul_assoc c', ← extMul_assoc c' (extZPow c' B_ext b1)]
        _ = extMul c' (extZPow c' A_ext a1)
              (extMul c' (extMul c' (extZPow c' A_ext a2) (extZPow c' B_ext b1))
                (extZPow c' B_ext b2)) := by
            rw [extZPow_comm c' hc'_1 hAB_comm.symm b1 a2]
        _ = extMul c' (extMul c' (extZPow c' A_ext a1) (extZPow c' A_ext a2))
              (extMul c' (extZPow c' B_ext b1) (extZPow c' B_ext b2)) := by
            rw [extMul_assoc c' (extZPow c' A_ext a2), ← extMul_assoc c']
        _ = extMul c' (extZPow c' A_ext (a1 + a2)) (extZPow c' B_ext (b1 + b2)) := by
            rw [extZPow_add c' hc'_1, extZPow_add c' hc'_1]
    have hS_ab : ∀ (a b : ℤ),
        extMul c' S (extMul c' (extZPow c' A_ext a) (extZPow c' B_ext b)) =
        extMul c' (extMul c' (extZPow c' A_ext (-a)) (extZPow c' B_ext (-b))) S := by
      intro a b
      rw [← extMul_assoc c', extZPow_conj_inv c' hc'_1 hS2 hconjA a,
        extMul_assoc c', extZPow_conj_inv c' hc'_1 hS2 hconjB b, ← extMul_assoc c']
    dsimp only [ψ]
    rw [p2_left_0_mul g h, p2_left_1_mul g h]
    rcases zmod2_mul_cases g.right with hg | hg <;>
      rcases zmod2_mul_cases h.right with hh | hh
    · simp only [hg, hh, SemidirectProduct.mul_right, one_mul, ↓reduceIte]
      rw [extMul_one_right c' hc'_1, extMul_one_right c' hc'_1, extMul_one_right c' hc'_1]
      exact (hmul_ab x1 y1 x2 y2).symm
    · simp only [hg, hh, SemidirectProduct.mul_right, one_mul, ↓reduceIte, zmod2_one_ne]
      rw [extMul_one_right c' hc'_1, ← extMul_assoc c', hmul_ab x1 y1 x2 y2]
    · simp only [hg, hh, SemidirectProduct.mul_right, mul_one, ↓reduceIte, zmod2_one_ne]
      rw [extMul_one_right c' hc'_1]
      calc extMul c' (extMul c' (extZPow c' A_ext (x1 + -x2)) (extZPow c' B_ext (y1 + -y2))) S
          = extMul c' (extMul c' (extMul c' (extZPow c' A_ext x1) (extZPow c' B_ext y1))
              (extMul c' (extZPow c' A_ext (-x2)) (extZPow c' B_ext (-y2)))) S := by
            rw [← hmul_ab x1 y1 (-x2) (-y2)]
        _ = extMul c' (extMul c' (extZPow c' A_ext x1) (extZPow c' B_ext y1))
              (extMul c' (extMul c' (extZPow c' A_ext (-x2)) (extZPow c' B_ext (-y2))) S) := by
            rw [extMul_assoc c']
        _ = extMul c' (extMul c' (extZPow c' A_ext x1) (extZPow c' B_ext y1))
              (extMul c' S (extMul c' (extZPow c' A_ext x2) (extZPow c' B_ext y2))) := by
            rw [← hS_ab x2 y2]
        _ = extMul c' (extMul c' (extMul c' (extZPow c' A_ext x1) (extZPow c' B_ext y1)) S)
              (extMul c' (extZPow c' A_ext x2) (extZPow c' B_ext y2)) := by
            rw [← extMul_assoc c']
    · simp only [hg, hh, SemidirectProduct.mul_right, zmod2_one_sq, ↓reduceIte, zmod2_one_ne]
      rw [extMul_one_right c' hc'_1]
      calc extMul c' (extZPow c' A_ext (x1 + -x2)) (extZPow c' B_ext (y1 + -y2))
          = extMul c' (extMul c' (extZPow c' A_ext x1) (extZPow c' B_ext y1))
              (extMul c' (extZPow c' A_ext (-x2)) (extZPow c' B_ext (-y2))) := by
            rw [← hmul_ab x1 y1 (-x2) (-y2)]
        _ = extMul c' (extMul c' (extZPow c' A_ext x1) (extZPow c' B_ext y1))
              (extMul c' (extMul c' (extZPow c' A_ext (-x2)) (extZPow c' B_ext (-y2)))
                (extMul c' S S)) := by
            rw [hS2, extMul_one_right c' hc'_1]
        _ = extMul c' (extMul c' (extZPow c' A_ext x1) (extZPow c' B_ext y1))
              (extMul c' (extMul c' (extMul c' (extZPow c' A_ext (-x2)) (extZPow c' B_ext (-y2))) S)
                S) := by
            rw [← extMul_assoc c' (extMul c' (extZPow c' A_ext (-x2)) (extZPow c' B_ext (-y2)))]
        _ = extMul c' (extMul c' (extZPow c' A_ext x1) (extZPow c' B_ext y1))
              (extMul c' (extMul c' S (extMul c' (extZPow c' A_ext x2) (extZPow c' B_ext y2)))
                S) := by
            rw [← hS_ab x2 y2]
        _ = extMul c' (extMul c' (extMul c' (extZPow c' A_ext x1) (extZPow c' B_ext y1)) S)
              (extMul c' (extMul c' (extZPow c' A_ext x2) (extZPow c' B_ext y2)) S) := by
            rw [extMul_assoc c' S, ← extMul_assoc c']
  refine ⟨fun g => -(ψ g).1 + c0, ?_⟩
  ext ⟨g, h⟩
  change (-(ψ h).1 + c0) - (-(ψ (g * h)).1 + c0) + (-(ψ g).1 + c0) = (c (g, h) : ℤ)
  have hm := congrArg Prod.fst (hψ_mul g h)
  change (ψ (g * h)).1 = (ψ g).1 + (ψ h).1 + (c' ((ψ g).2, (ψ h).2) : ℤ) at hm
  rw [hψ_snd g, hψ_snd h] at hm
  change (ψ (g * h)).1 = (ψ g).1 + (ψ h).1 + ((c (g, h) : ℤ) - c0) at hm
  linear_combination hm

private noncomputable def phiH2 : groupCohomology.H2 trivP2 →ₗ[ℤ] targetH2 := by
  let lift : groupCohomology.H2 trivP2 → targetH2 := fun x =>
    phiCocycle (Classical.choose ((ModuleCat.epi_iff_surjective
      (groupCohomology.H2π trivP2)).mp inferInstance x))
  have hlift_π : ∀ c : groupCohomology.cocycles₂ trivP2,
      lift (groupCohomology.H2π trivP2 c) = phiCocycle c := by
    intro c
    let c' := Classical.choose ((ModuleCat.epi_iff_surjective
      (groupCohomology.H2π trivP2)).mp inferInstance (groupCohomology.H2π trivP2 c))
    have hc' : groupCohomology.H2π trivP2 c' = groupCohomology.H2π trivP2 c :=
      Classical.choose_spec ((ModuleCat.epi_iff_surjective
        (groupCohomology.H2π trivP2)).mp inferInstance (groupCohomology.H2π trivP2 c))
    have hdiff : (c' : p2 × p2 → ℤ) - (c : p2 × p2 → ℤ) ∈
        groupCohomology.coboundaries₂ trivP2 :=
      (groupCohomology.H2π_eq_iff c' c).mp hc'
    have hzero : phiCocycle (c' - c) = 0 := phiCocycle_coboundary (c' - c) hdiff
    rw [map_sub, sub_eq_zero] at hzero
    exact hzero
  exact
    { toFun := lift
      map_add' := fun x y => by
        refine groupCohomology.H2_induction_on x fun cx => ?_
        refine groupCohomology.H2_induction_on y fun cy => ?_
        rw [← map_add, hlift_π, hlift_π, hlift_π, map_add]
      map_smul' := fun r x => by
        refine groupCohomology.H2_induction_on x fun cx => ?_
        exact (congrArg lift ((groupCohomology.H2π trivP2).hom.map_smul r cx).symm).trans
          ((hlift_π (r • cx)).trans
            ((phiCocycle.map_smul r cx).trans (congrArg (r • ·) (hlift_π cx).symm))) }

private lemma phiH2_H2π (c : groupCohomology.cocycles₂ trivP2) :
    phiH2 (groupCohomology.H2π trivP2 c) = phiCocycle c := by
  change phiCocycle (Classical.choose ((ModuleCat.epi_iff_surjective
    (groupCohomology.H2π trivP2)).mp inferInstance (groupCohomology.H2π trivP2 c))) = phiCocycle c
  let c' := Classical.choose ((ModuleCat.epi_iff_surjective
    (groupCohomology.H2π trivP2)).mp inferInstance (groupCohomology.H2π trivP2 c))
  have hc' : groupCohomology.H2π trivP2 c' = groupCohomology.H2π trivP2 c :=
    Classical.choose_spec ((ModuleCat.epi_iff_surjective
      (groupCohomology.H2π trivP2)).mp inferInstance (groupCohomology.H2π trivP2 c))
  have hdiff : (c' : p2 × p2 → ℤ) - (c : p2 × p2 → ℤ) ∈
      groupCohomology.coboundaries₂ trivP2 :=
    (groupCohomology.H2π_eq_iff c' c).mp hc'
  have hzero : phiCocycle (c' - c) = 0 := phiCocycle_coboundary (c' - c) hdiff
  rw [map_sub, sub_eq_zero] at hzero
  exact hzero

private theorem h2_p2_iso :
    Nonempty (groupCohomology (Rep.trivial ℤ (inversionSpaceGroup 2) ℤ) 2 ≅
      ModuleCat.of ℤ (ℤ × ZMod 2 × ZMod 2 × ZMod 2)) := by
  have hbij : Function.Bijective phiH2 := by
    constructor
    · intro x y
      refine groupCohomology.H2_induction_on x fun cx => ?_
      refine groupCohomology.H2_induction_on y fun cy => ?_
      intro hxy
      rw [phiH2_H2π, phiH2_H2π] at hxy
      rw [groupCohomology.H2π_eq_iff]
      apply coboundary_of_phiCocycle_eq_zero (cx - cy)
      rw [map_sub, hxy, sub_self]
    · intro t
      obtain ⟨c, rfl⟩ := phiCocycle_surjective t
      exact ⟨groupCohomology.H2π trivP2 c, phiH2_H2π c⟩
  exact ⟨(LinearEquiv.ofBijective phiH2 hbij).toModuleIso⟩

-- Part 4: Finite-group torsion in H² vs non-torsion class in H²(p2, ℤ)

private theorem h2_finite_torsion (F : Type) [Group F] [Fintype F]
    (x : groupCohomology (Rep.trivial ℤ F ℤ) 2) :
    (Fintype.card F : ℤ) • x = 0 := by
  refine groupCohomology.H2_induction_on x fun c => ?_
  rw [← map_zsmul, groupCohomology.H2π_eq_zero_iff]
  refine ⟨fun g => ∑ h : F, (c (g, h) : ℤ), ?_⟩
  ext ⟨g₁, g₂⟩
  change (∑ h : F, (c (g₂, h) : ℤ)) - (∑ h : F, (c (g₁ * g₂, h) : ℤ)) +
      (∑ h : F, (c (g₁, h) : ℤ)) =
    (Fintype.card F : ℤ) * (c (g₁, g₂) : ℤ)
  have hshift : (∑ h : F, (c (g₁, h) : ℤ)) = ∑ h : F, (c (g₁, g₂ * h) : ℤ) := by
    symm
    exact Fintype.sum_equiv (Equiv.mulLeft g₂) _ _ (fun _ => rfl)
  rw [hshift, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  have hterm : ∀ h : F,
      (c (g₂, h) : ℤ) - (c (g₁ * g₂, h) : ℤ) + (c (g₁, g₂ * h) : ℤ) = (c (g₁, g₂) : ℤ) := by
    intro h
    have hc : (c (g₂, h) : ℤ) - (c (g₁ * g₂, h) : ℤ) + (c (g₁, g₂ * h) : ℤ) - (c (g₁, g₂) : ℤ) =
        0 := (groupCohomology.mem_cocycles₂_def (A := Rep.trivial ℤ F ℤ) c).mp c.2 g₁ g₂ h
    linear_combination hc
  simp_rw [hterm]
  simp

private theorem h2_p2_non_torsion :
    ∃ x : groupCohomology (Rep.trivial ℤ (inversionSpaceGroup 2) ℤ) 2,
      ∀ m : ℤ, m ≠ 0 → m • x ≠ 0 := by
  refine ⟨groupCohomology.H2π trivP2 cocycleFree, fun m hm hzero => ?_⟩
  have h1 : phiH2 (m • groupCohomology.H2π trivP2 cocycleFree) = 0 := by
    rw [hzero, map_zero]
  rw [map_zsmul, phiH2_H2π, phiCocycle_free] at h1
  have h2 : m * 1 = 0 := congrArg Prod.fst h1
  exact hm (by simpa using h2)

end OMA.P_mo_304215

theorem OMA.solution : type_of% @OMA.S_mo_304215.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _ n
    refine ⟨⟨groupCohomologyIsoExt (Rep.trivial ℤ G ℤ) n⟩,
      fun P => ⟨groupCohomologyIso (Rep.trivial ℤ G ℤ) n P⟩,
      ⟨groupCohomology.H0IsoOfIsTrivial (Rep.trivial ℤ G ℤ)⟩,
      ⟨groupCohomology.H1IsoOfIsTrivial (Rep.trivial ℤ G ℤ)⟩⟩
  · exact OMA.P_mo_304215.h1_inversionSpaceGroup_subsingleton
  · exact OMA.P_mo_304215.h2_p2_iso
  · exact ⟨OMA.P_mo_304215.h2_finite_torsion, OMA.P_mo_304215.h2_p2_non_torsion⟩
