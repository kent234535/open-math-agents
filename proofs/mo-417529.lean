import OMAStatements.S_mo_417529

open OMA.S_mo_417529

private theorem qBracket_bilinear {K : Type} [Field K] (q : K) :
    IsBilinear (qBracket q) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ ⟨x, y, z⟩
    simp only [qBracket, vAdd]
    refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  · intro lam ⟨a, b, c⟩ ⟨x, y, z⟩
    simp only [qBracket, vSmul]
    refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  · intro ⟨a, b, c⟩ ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩
    simp only [qBracket, vAdd]
    refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  · intro lam ⟨a, b, c⟩ ⟨x, y, z⟩
    simp only [qBracket, vSmul]
    refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

private theorem qBracket_equivariant {K : Type} [Field K] (q : K) (hq : q ≠ 0) :
    IsUqEquivariant q (qBracket q) := by
  have hq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq
  have hinv1 : q * q⁻¹ = 1 := mul_inv_cancel₀ hq
  have hinv2 : q ^ 2 * (q ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hq2
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨a, b, c⟩ ⟨x, y, z⟩
    simp only [qBracket, actK]
    refine Prod.ext (by ring) (Prod.ext ?_ ?_)
    · calc q ^ 3 * ((q ^ 2)⁻¹ * c) * (q ^ 2 * x) + (1 - q ^ 4) * b * y -
              q ^ 3 * (q ^ 2 * a) * ((q ^ 2)⁻¹ * z)
          = q ^ 3 * (q ^ 2 * (q ^ 2)⁻¹) * c * x + (1 - q ^ 4) * b * y -
              q ^ 3 * (q ^ 2 * (q ^ 2)⁻¹) * a * z := by ring
        _ = q ^ 3 * c * x + (1 - q ^ 4) * b * y - q ^ 3 * a * z := by rw [hinv2]; ring
    · ring
  · intro ⟨a, b, c⟩ ⟨x, y, z⟩
    simp only [qBracket, actE, actK, vAdd]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · calc ((q ^ 2 + 1) * c * (q ^ 2 * x) - q ^ 2 * (q ^ 2 + 1) * ((q + q⁻¹) * b) * y) +
              ((q ^ 2 + 1) * b * ((q + q⁻¹) * y) - q ^ 2 * (q ^ 2 + 1) * a * z)
          = (q ^ 2 + 1) * q ^ 2 * c * x +
              (1 - q ^ 2) * (q ^ 2 + 1) * (q + q⁻¹) * b * y -
              q ^ 2 * (q ^ 2 + 1) * a * z := by ring
        _ = (q + q⁻¹) * (q ^ 3 * c * x + (1 - q ^ 4) * b * y - q ^ 3 * a * z) -
              q ^ 2 * (q * q⁻¹ - 1) * (c * x - a * z) := by ring
        _ = (q + q⁻¹) * (q ^ 3 * c * x + (1 - q ^ 4) * b * y - q ^ 3 * a * z) := by
              rw [hinv1]; ring
    · calc (q ^ 3 * 0 * (q ^ 2 * x) + (1 - q ^ 4) * c * y -
              q ^ 3 * ((q + q⁻¹) * b) * ((q ^ 2)⁻¹ * z)) +
              (q ^ 3 * c * ((q + q⁻¹) * y) + (1 - q ^ 4) * b * z - q ^ 3 * a * 0)
          = (q ^ 3 * (q + q⁻¹) + (1 - q ^ 4)) * c * y +
              ((1 - q ^ 4) - q * (q ^ 2 * (q ^ 2)⁻¹) * (q + q⁻¹)) * b * z := by ring
        _ = (q ^ 2 * (q * q⁻¹) + 1) * c * y -
              (q ^ 4 + q ^ 2 + q * q⁻¹ - 1) * b * z := by rw [hinv2]; ring
        _ = (q ^ 2 + 1) * c * y - q ^ 2 * (q ^ 2 + 1) * b * z := by rw [hinv1]; ring
    · calc ((q ^ 2 + 1) * 0 * y - q ^ 2 * (q ^ 2 + 1) * c * ((q ^ 2)⁻¹ * z)) +
              ((q ^ 2 + 1) * c * z - q ^ 2 * (q ^ 2 + 1) * b * 0)
          = (q ^ 2 + 1) * (1 - q ^ 2 * (q ^ 2)⁻¹) * c * z := by ring
        _ = 0 := by rw [hinv2]; ring
  · intro ⟨a, b, c⟩ ⟨x, y, z⟩
    simp only [qBracket, actF, actKInv, vAdd]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · calc ((q ^ 2 + 1) * a * x - q ^ 2 * (q ^ 2 + 1) * 0 * y) +
              ((q ^ 2 + 1) * b * 0 - q ^ 2 * (q ^ 2 + 1) * ((q ^ 2)⁻¹ * a) * x)
          = (q ^ 2 + 1) * (1 - q ^ 2 * (q ^ 2)⁻¹) * a * x := by ring
        _ = 0 := by rw [hinv2]; ring
    · calc (q ^ 3 * ((q + q⁻¹) * b) * x + (1 - q ^ 4) * a * y - q ^ 3 * 0 * z) +
              (q ^ 3 * (q ^ 2 * c) * 0 + (1 - q ^ 4) * b * x -
                q ^ 3 * ((q ^ 2)⁻¹ * a) * ((q + q⁻¹) * y))
          = (q ^ 2 * (q * q⁻¹) + 1) * b * x +
              ((1 - q ^ 4) - q * (q ^ 2 * (q ^ 2)⁻¹) * (q + q⁻¹)) * a * y := by ring
        _ = (q ^ 2 * (q * q⁻¹) + 1) * b * x - (q ^ 4 + q ^ 2 + q * q⁻¹ - 1) * a * y := by
              rw [hinv2]; ring
        _ = (q ^ 2 + 1) * b * x - q ^ 2 * (q ^ 2 + 1) * a * y := by rw [hinv1]; ring
    · calc ((q ^ 2 + 1) * ((q + q⁻¹) * b) * y - q ^ 2 * (q ^ 2 + 1) * a * z) +
              ((q ^ 2 + 1) * (q ^ 2 * c) * x - q ^ 2 * (q ^ 2 + 1) * b * ((q + q⁻¹) * y))
          = (q + q⁻¹) * (q ^ 3 * c * x + (1 - q ^ 4) * b * y - q ^ 3 * a * z) -
              q ^ 2 * (q * q⁻¹ - 1) * (c * x - a * z) := by ring
        _ = (q + q⁻¹) * (q ^ 3 * c * x + (1 - q ^ 4) * b * y - q ^ 3 * a * z) := by
              rw [hinv1]; ring

private theorem vec3_decomp {K : Type} [Field K] (v : Vec3 K) :
    v = vAdd (vAdd (vSmul v.1 ePlus) (vSmul v.2.1 eCartan)) (vSmul v.2.2 eMinus) := by
  rcases v with ⟨a, b, c⟩
  simp only [vAdd, vSmul, ePlus, eCartan, eMinus]
  refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

private theorem bilinear_expand {K : Type} [Field K] (B : Vec3 K → Vec3 K → Vec3 K)
    (hB : IsBilinear B) (x y : Vec3 K) :
    B x y =
      vAdd (vAdd
        (vAdd (vAdd (vSmul (x.1 * y.1) (B ePlus ePlus))
                    (vSmul (x.1 * y.2.1) (B ePlus eCartan)))
              (vSmul (x.1 * y.2.2) (B ePlus eMinus)))
        (vAdd (vAdd (vSmul (x.2.1 * y.1) (B eCartan ePlus))
                    (vSmul (x.2.1 * y.2.1) (B eCartan eCartan)))
              (vSmul (x.2.1 * y.2.2) (B eCartan eMinus))))
        (vAdd (vAdd (vSmul (x.2.2 * y.1) (B eMinus ePlus))
                    (vSmul (x.2.2 * y.2.1) (B eMinus eCartan)))
              (vSmul (x.2.2 * y.2.2) (B eMinus eMinus))) := by
  have hsmul : ∀ (r s : K) (u : Vec3 K), vSmul r (vSmul s u) = vSmul (r * s) u := by
    intro r s ⟨u₁, u₂, u₃⟩
    simp only [vSmul]
    refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  have hsmul_add : ∀ (r : K) (u v : Vec3 K), vSmul r (vAdd u v) = vAdd (vSmul r u) (vSmul r v) := by
    intro r ⟨u₁, u₂, u₃⟩ ⟨v₁, v₂, v₃⟩
    simp only [vSmul, vAdd]
    refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  conv_lhs => rw [vec3_decomp x, vec3_decomp y]
  simp only [hB.1, hB.2.1, hB.2.2.1, hB.2.2.2, hsmul_add, hsmul]

private theorem eq_zero_of_mul_eq_zero {K : Type} [Field K] {c x : K}
    (hc : c ≠ 0) (h : c * x = 0) : x = 0 := by
  rcases mul_eq_zero.mp h with h0 | hx
  · exact False.elim (hc h0)
  · exact hx

private theorem qBracket_unique {K : Type} [Field K] (q : K) (B : Vec3 K → Vec3 K → Vec3 K)
    (hq : q ≠ 0) (hq2p1 : q ^ 2 + 1 ≠ 0) (hq2ne1 : q ^ 2 ≠ 1) (hq4ne1 : q ^ 4 ≠ 1)
    (hq6 : q ^ 4 + q ^ 2 + 1 ≠ 0)
    (hB : IsBilinear B) (hEq : IsUqEquivariant q B) :
    ∃ lam : K, ∀ x y, B x y = vSmul lam (qBracket q x y) := by
  have hq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq
  have hinv1 : q * q⁻¹ = 1 := mul_inv_cancel₀ hq
  have hinv2 : q ^ 2 * (q ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hq2
  have hq2_sub : q ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hq2ne1
  have hq4_sub : q ^ 4 - 1 ≠ 0 := sub_ne_zero.mpr hq4ne1
  have hq6_sub : q ^ 6 - 1 ≠ 0 := by
    have hfac : q ^ 6 - 1 = (q ^ 2 - 1) * (q ^ 4 + q ^ 2 + 1) := by ring
    rw [hfac]
    exact mul_ne_zero hq2_sub hq6
  have hqp : q + q⁻¹ ≠ 0 := by
    intro h
    have h1 : q ^ 2 + 1 = q * (q + q⁻¹) := by
      calc q ^ 2 + 1 = q ^ 2 + q * q⁻¹ := by rw [hinv1]
        _ = q * (q + q⁻¹) := by ring
    rw [h, mul_zero] at h1
    exact hq2p1 h1
  have hKePlus : actK q (ePlus : Vec3 K) = vSmul (q ^ 2) ePlus := by
    simp [actK, vSmul, ePlus]
  have hKeCartan : actK q (eCartan : Vec3 K) = eCartan := by
    simp [actK, eCartan]
  have hKeMinus : actK q (eMinus : Vec3 K) = vSmul (q ^ 2)⁻¹ eMinus := by
    simp [actK, vSmul, eMinus]
  have hKIePlus : actKInv q (ePlus : Vec3 K) = vSmul (q ^ 2)⁻¹ ePlus := by
    simp [actKInv, vSmul, ePlus]
  have hKIeMinus : actKInv q (eMinus : Vec3 K) = vSmul (q ^ 2) eMinus := by
    simp [actKInv, vSmul, eMinus]
  have hEePlus : actE q (ePlus : Vec3 K) = vZero := by simp [actE, ePlus, vZero]
  have hEeCartan : actE q (eCartan : Vec3 K) = vSmul (q + q⁻¹) ePlus := by
    simp [actE, vSmul, eCartan, ePlus]
  have hEeMinus : actE q (eMinus : Vec3 K) = eCartan := by simp [actE, eMinus, eCartan]
  have hFePlus : actF q (ePlus : Vec3 K) = eCartan := by simp [actF, ePlus, eCartan]
  have hFeMinus : actF q (eMinus : Vec3 K) = vZero := by simp [actF, eMinus, vZero]
  have hBzeroL : ∀ v, B vZero v = vZero := by
    intro v
    have h0 : vZero = vSmul (0 : K) vZero := by simp [vZero, vSmul]
    rw [h0, hB.2.1]
    simp [vZero, vSmul]
  have hBzeroR : ∀ u, B u vZero = vZero := by
    intro u
    have h0 : vZero = vSmul (0 : K) vZero := by simp [vZero, vSmul]
    rw [h0, hB.2.2.2]
    simp [vZero, vSmul]
  -- Weight constraints from K-equivariance
  have h11 : B ePlus ePlus = vZero := by
    have h := hEq.1 ePlus ePlus
    rw [hKePlus, hB.2.1, hB.2.2.2] at h
    rcases hB11 : B ePlus ePlus with ⟨u₁, u₂, u₃⟩
    rw [hB11] at h
    simp only [vSmul, actK, Prod.mk.injEq] at h
    have hu1 : u₁ = 0 := eq_zero_of_mul_eq_zero (mul_ne_zero hq2 hq2_sub) (by
      calc q ^ 2 * (q ^ 2 - 1) * u₁ = q ^ 2 * (q ^ 2 * u₁) - q ^ 2 * u₁ := by ring
        _ = q ^ 2 * u₁ - q ^ 2 * u₁ := by rw [h.1]
        _ = 0 := by ring)
    have hu2 : u₂ = 0 := eq_zero_of_mul_eq_zero hq4_sub (by
      calc (q ^ 4 - 1) * u₂ = q ^ 2 * (q ^ 2 * u₂) - u₂ := by ring
        _ = u₂ - u₂ := by rw [h.2.1]
        _ = 0 := by ring)
    have hu3 : u₃ = 0 := eq_zero_of_mul_eq_zero hq6_sub (by
      calc (q ^ 6 - 1) * u₃ = q ^ 2 * (q ^ 2 * (q ^ 2 * u₃)) - u₃ := by ring
        _ = q ^ 2 * ((q ^ 2)⁻¹ * u₃) - u₃ := by rw [h.2.2]
        _ = (q ^ 2 * (q ^ 2)⁻¹) * u₃ - u₃ := by ring
        _ = 0 := by rw [hinv2]; ring)
    simp [vZero, hu1, hu2, hu3]
  have h33 : B eMinus eMinus = vZero := by
    have h := hEq.1 eMinus eMinus
    rw [hKeMinus, hB.2.1, hB.2.2.2] at h
    rcases hB33 : B eMinus eMinus with ⟨u₁, u₂, u₃⟩
    rw [hB33] at h
    simp only [vSmul, actK, Prod.mk.injEq] at h
    have hu1 : u₁ = 0 := eq_zero_of_mul_eq_zero hq6_sub (by
      calc (q ^ 6 - 1) * u₁ = q ^ 4 * (q ^ 2 * u₁) - u₁ := by ring
        _ = q ^ 4 * ((q ^ 2)⁻¹ * ((q ^ 2)⁻¹ * u₁)) - u₁ := by rw [← h.1]
        _ = (q ^ 2 * (q ^ 2)⁻¹) * (q ^ 2 * (q ^ 2)⁻¹) * u₁ - u₁ := by ring
        _ = 0 := by rw [hinv2]; ring)
    have hu2 : u₂ = 0 := eq_zero_of_mul_eq_zero hq4_sub (by
      have h2 := congrArg (fun t => q ^ 4 * t) h.2.1
      have hl : q ^ 4 * ((q ^ 2)⁻¹ * ((q ^ 2)⁻¹ * u₂)) = u₂ := by
        calc q ^ 4 * ((q ^ 2)⁻¹ * ((q ^ 2)⁻¹ * u₂))
            = (q ^ 2 * (q ^ 2)⁻¹) * (q ^ 2 * (q ^ 2)⁻¹) * u₂ := by ring
          _ = u₂ := by rw [hinv2]; ring
      rw [hl] at h2
      calc (q ^ 4 - 1) * u₂ = q ^ 4 * u₂ - u₂ := by ring
        _ = u₂ - u₂ := by rw [← h2]
        _ = 0 := by ring)
    have hu3 : u₃ = 0 := eq_zero_of_mul_eq_zero hq2_sub (by
      have h3 := congrArg (fun t => q ^ 4 * t) h.2.2
      have hl : q ^ 4 * ((q ^ 2)⁻¹ * ((q ^ 2)⁻¹ * u₃)) = u₃ := by
        calc q ^ 4 * ((q ^ 2)⁻¹ * ((q ^ 2)⁻¹ * u₃))
            = (q ^ 2 * (q ^ 2)⁻¹) * (q ^ 2 * (q ^ 2)⁻¹) * u₃ := by ring
          _ = u₃ := by rw [hinv2]; ring
      have hr : q ^ 4 * ((q ^ 2)⁻¹ * u₃) = q ^ 2 * u₃ := by
        calc q ^ 4 * ((q ^ 2)⁻¹ * u₃) = (q ^ 2 * (q ^ 2)⁻¹) * (q ^ 2 * u₃) := by ring
          _ = q ^ 2 * u₃ := by rw [hinv2]; ring
      rw [hl, hr] at h3
      calc (q ^ 2 - 1) * u₃ = q ^ 2 * u₃ - u₃ := by ring
        _ = u₃ - u₃ := by rw [← h3]
        _ = 0 := by ring)
    simp [vZero, hu1, hu2, hu3]
  have hwt_pos : ∀ u : Vec3 K, vSmul (q ^ 2) u = actK q u → u.2.1 = 0 ∧ u.2.2 = 0 := by
    intro ⟨u₁, u₂, u₃⟩ h
    simp only [vSmul, actK, Prod.mk.injEq] at h
    refine ⟨?_, ?_⟩
    · exact eq_zero_of_mul_eq_zero hq2_sub (by
        calc (q ^ 2 - 1) * u₂ = q ^ 2 * u₂ - u₂ := by ring
          _ = u₂ - u₂ := by rw [h.2.1]
          _ = 0 := by ring)
    · exact eq_zero_of_mul_eq_zero hq4_sub (by
        calc (q ^ 4 - 1) * u₃ = q ^ 2 * (q ^ 2 * u₃) - u₃ := by ring
          _ = q ^ 2 * ((q ^ 2)⁻¹ * u₃) - u₃ := by rw [h.2.2]
          _ = (q ^ 2 * (q ^ 2)⁻¹) * u₃ - u₃ := by ring
          _ = 0 := by rw [hinv2]; ring)
  have hwt_zero : ∀ u : Vec3 K, u = actK q u → u.1 = 0 ∧ u.2.2 = 0 := by
    intro ⟨u₁, u₂, u₃⟩ h
    simp only [actK, Prod.mk.injEq] at h
    refine ⟨?_, ?_⟩
    · exact eq_zero_of_mul_eq_zero hq2_sub (by
        calc (q ^ 2 - 1) * u₁ = q ^ 2 * u₁ - u₁ := by ring
          _ = u₁ - u₁ := by rw [← h.1]
          _ = 0 := by ring)
    · exact eq_zero_of_mul_eq_zero hq2_sub (by
        calc (q ^ 2 - 1) * u₃ = q ^ 2 * u₃ - u₃ := by ring
          _ = q ^ 2 * ((q ^ 2)⁻¹ * u₃) - u₃ := by rw [← h.2.2]
          _ = (q ^ 2 * (q ^ 2)⁻¹) * u₃ - u₃ := by ring
          _ = 0 := by rw [hinv2]; ring)
  have hwt_neg : ∀ u : Vec3 K, vSmul (q ^ 2)⁻¹ u = actK q u → u.1 = 0 ∧ u.2.1 = 0 := by
    intro ⟨u₁, u₂, u₃⟩ h
    simp only [vSmul, actK, Prod.mk.injEq] at h
    refine ⟨?_, ?_⟩
    · exact eq_zero_of_mul_eq_zero hq4_sub (by
        calc (q ^ 4 - 1) * u₁ = q ^ 2 * (q ^ 2 * u₁) - u₁ := by ring
          _ = q ^ 2 * ((q ^ 2)⁻¹ * u₁) - u₁ := by rw [← h.1]
          _ = (q ^ 2 * (q ^ 2)⁻¹) * u₁ - u₁ := by ring
          _ = 0 := by rw [hinv2]; ring)
    · exact eq_zero_of_mul_eq_zero hq2_sub (by
        have h2 := congrArg (fun t => q ^ 2 * t) h.2.1
        have hl : q ^ 2 * ((q ^ 2)⁻¹ * u₂) = u₂ := by
          calc q ^ 2 * ((q ^ 2)⁻¹ * u₂) = (q ^ 2 * (q ^ 2)⁻¹) * u₂ := by ring
            _ = u₂ := by rw [hinv2]; ring
        rw [hl] at h2
        calc (q ^ 2 - 1) * u₂ = q ^ 2 * u₂ - u₂ := by ring
          _ = u₂ - u₂ := by rw [← h2]
          _ = 0 := by ring)
  have hsmul_cancel : ∀ u : Vec3 K, vSmul (q ^ 2) (vSmul (q ^ 2)⁻¹ u) = u := by
    intro ⟨a, b, c⟩
    simp only [vSmul]
    refine Prod.ext (by calc q ^ 2 * ((q ^ 2)⁻¹ * a) = (q ^ 2 * (q ^ 2)⁻¹) * a := by ring
                        _ = a := by rw [hinv2]; ring)
      (Prod.ext (by calc q ^ 2 * ((q ^ 2)⁻¹ * b) = (q ^ 2 * (q ^ 2)⁻¹) * b := by ring
                    _ = b := by rw [hinv2]; ring)
                (by calc q ^ 2 * ((q ^ 2)⁻¹ * c) = (q ^ 2 * (q ^ 2)⁻¹) * c := by ring
                    _ = c := by rw [hinv2]; ring))
  have hsmul_cancel' : ∀ u : Vec3 K, vSmul (q ^ 2)⁻¹ (vSmul (q ^ 2) u) = u := by
    intro ⟨a, b, c⟩
    simp only [vSmul]
    refine Prod.ext (by calc (q ^ 2)⁻¹ * (q ^ 2 * a) = (q ^ 2 * (q ^ 2)⁻¹) * a := by ring
                        _ = a := by rw [hinv2]; ring)
      (Prod.ext (by calc (q ^ 2)⁻¹ * (q ^ 2 * b) = (q ^ 2 * (q ^ 2)⁻¹) * b := by ring
                    _ = b := by rw [hinv2]; ring)
                (by calc (q ^ 2)⁻¹ * (q ^ 2 * c) = (q ^ 2 * (q ^ 2)⁻¹) * c := by ring
                    _ = c := by rw [hinv2]; ring))
  have h12_wt : (B ePlus eCartan).2.1 = 0 ∧ (B ePlus eCartan).2.2 = 0 := by
    apply hwt_pos
    have h := hEq.1 ePlus eCartan
    rw [hKePlus, hKeCartan, hB.2.1] at h
    exact h
  have h21_wt : (B eCartan ePlus).2.1 = 0 ∧ (B eCartan ePlus).2.2 = 0 := by
    apply hwt_pos
    have h := hEq.1 eCartan ePlus
    rw [hKeCartan, hKePlus, hB.2.2.2] at h
    exact h
  have h13_wt : (B ePlus eMinus).1 = 0 ∧ (B ePlus eMinus).2.2 = 0 := by
    apply hwt_zero
    have h := hEq.1 ePlus eMinus
    rw [hKePlus, hKeMinus, hB.2.1, hB.2.2.2, hsmul_cancel] at h
    exact h
  have h22_wt : (B eCartan eCartan).1 = 0 ∧ (B eCartan eCartan).2.2 = 0 := by
    apply hwt_zero
    have h := hEq.1 eCartan eCartan
    rw [hKeCartan] at h
    exact h
  have h31_wt : (B eMinus ePlus).1 = 0 ∧ (B eMinus ePlus).2.2 = 0 := by
    apply hwt_zero
    have h := hEq.1 eMinus ePlus
    rw [hKeMinus, hKePlus, hB.2.1, hB.2.2.2, hsmul_cancel'] at h
    exact h
  have h23_wt : (B eCartan eMinus).1 = 0 ∧ (B eCartan eMinus).2.1 = 0 := by
    apply hwt_neg
    have h := hEq.1 eCartan eMinus
    rw [hKeCartan, hKeMinus, hB.2.2.2] at h
    exact h
  have h32_wt : (B eMinus eCartan).1 = 0 ∧ (B eMinus eCartan).2.1 = 0 := by
    apply hwt_neg
    have h := hEq.1 eMinus eCartan
    rw [hKeMinus, hKeCartan, hB.2.1] at h
    exact h
  -- Express all 7 scalar coefficients in terms of lam = (B eCartan ePlus).1 / (q^2 + 1)
  set c21 : K := (B eCartan ePlus).1
  set lam : K := c21 / (q ^ 2 + 1)
  have hc21 : c21 = lam * (q ^ 2 + 1) := (div_mul_cancel₀ c21 hq2p1).symm
  have hc12 : (B ePlus eCartan).1 = -(lam * q ^ 2 * (q ^ 2 + 1)) := by
    have h := hEq.2.2 ePlus ePlus
    rw [hFePlus, hKIePlus, hB.2.1, h11] at h
    simp only [vAdd, vSmul, actF, vZero, Prod.mk.injEq] at h
    have h1 : (B ePlus eCartan).1 + q ^ 2 * c21 = 0 := by
      calc (B ePlus eCartan).1 + q ^ 2 * c21
          = (q ^ 2 * (q ^ 2)⁻¹) * (B ePlus eCartan).1 + q ^ 2 * c21 := by rw [hinv2]; ring
        _ = q ^ 2 * (c21 + (q ^ 2)⁻¹ * (B ePlus eCartan).1) := by ring
        _ = q ^ 2 * 0 := by rw [h.1]
        _ = 0 := by ring
    calc (B ePlus eCartan).1 = ((B ePlus eCartan).1 + q ^ 2 * c21) - q ^ 2 * c21 := by ring
      _ = 0 - q ^ 2 * (lam * (q ^ 2 + 1)) := by rw [h1, hc21]
      _ = -(lam * q ^ 2 * (q ^ 2 + 1)) := by ring
  have hc22 : (B eCartan eCartan).2.1 = lam * (1 - q ^ 4) := by
    have h := hEq.2.1 eCartan eCartan
    rw [hEeCartan, hKeCartan, hB.2.1, hB.2.2.2] at h
    simp only [vAdd, vSmul, actE, Prod.mk.injEq] at h
    have hdiff : (B ePlus eCartan).1 + c21 - (B eCartan eCartan).2.1 = 0 :=
      eq_zero_of_mul_eq_zero hqp (by
        calc (q + q⁻¹) * ((B ePlus eCartan).1 + c21 - (B eCartan eCartan).2.1)
            = ((q + q⁻¹) * (B ePlus eCartan).1 + (q + q⁻¹) * c21) -
                (q + q⁻¹) * (B eCartan eCartan).2.1 := by ring
          _ = (q + q⁻¹) * (B eCartan eCartan).2.1 - (q + q⁻¹) * (B eCartan eCartan).2.1 := by
                rw [h.1]
          _ = 0 := by ring)
    calc (B eCartan eCartan).2.1
        = (B ePlus eCartan).1 + c21 -
            ((B ePlus eCartan).1 + c21 - (B eCartan eCartan).2.1) := by ring
      _ = -(lam * q ^ 2 * (q ^ 2 + 1)) + lam * (q ^ 2 + 1) - 0 := by rw [hdiff, hc12, hc21]
      _ = lam * (1 - q ^ 4) := by ring
  have hc13 : (B ePlus eMinus).2.1 = -(lam * q ^ 3) := by
    have h := hEq.2.1 ePlus eMinus
    rw [hEePlus, hEeMinus, hBzeroL] at h
    simp only [vAdd, vZero, actE, zero_add, Prod.mk.injEq] at h
    have hdiff : (B ePlus eMinus).2.1 + lam * q ^ 3 = 0 :=
      eq_zero_of_mul_eq_zero hq2p1 (by
        calc (q ^ 2 + 1) * ((B ePlus eMinus).2.1 + lam * q ^ 3)
            = (q ^ 2 + q * q⁻¹) * (B ePlus eMinus).2.1 + lam * q ^ 3 * (q ^ 2 + 1) := by
                rw [hinv1]; ring
          _ = q * ((q + q⁻¹) * (B ePlus eMinus).2.1) + lam * q ^ 3 * (q ^ 2 + 1) := by ring
          _ = q * (B ePlus eCartan).1 + lam * q ^ 3 * (q ^ 2 + 1) := by rw [← h.1]
          _ = q * (-(lam * q ^ 2 * (q ^ 2 + 1))) + lam * q ^ 3 * (q ^ 2 + 1) := by rw [hc12]
          _ = 0 := by ring)
    calc (B ePlus eMinus).2.1 = ((B ePlus eMinus).2.1 + lam * q ^ 3) - lam * q ^ 3 := by ring
      _ = -(lam * q ^ 3) := by rw [hdiff]; ring
  have hc31 : (B eMinus ePlus).2.1 = lam * q ^ 3 := by
    have h := hEq.2.1 eMinus ePlus
    rw [hEeMinus, hKePlus, hEePlus, hB.2.2.2, hBzeroR] at h
    simp only [vAdd, vZero, vSmul, actE, add_zero, Prod.mk.injEq] at h
    have hdiff : (B eMinus ePlus).2.1 - lam * q ^ 3 = 0 :=
      eq_zero_of_mul_eq_zero hq2p1 (by
        calc (q ^ 2 + 1) * ((B eMinus ePlus).2.1 - lam * q ^ 3)
            = (q ^ 2 + q * q⁻¹) * (B eMinus ePlus).2.1 - lam * q ^ 3 * (q ^ 2 + 1) := by
                rw [hinv1]; ring
          _ = q * ((q + q⁻¹) * (B eMinus ePlus).2.1) - lam * q ^ 3 * (q ^ 2 + 1) := by ring
          _ = q * (q ^ 2 * c21) - lam * q ^ 3 * (q ^ 2 + 1) := by rw [← h.1]
          _ = q * (q ^ 2 * (lam * (q ^ 2 + 1))) - lam * q ^ 3 * (q ^ 2 + 1) := by rw [hc21]
          _ = 0 := by ring)
    calc (B eMinus ePlus).2.1 = ((B eMinus ePlus).2.1 - lam * q ^ 3) + lam * q ^ 3 := by ring
      _ = lam * q ^ 3 := by rw [hdiff]; ring
  have hc23 : (B eCartan eMinus).2.2 = -(lam * q ^ 2 * (q ^ 2 + 1)) := by
    have h := hEq.2.2 ePlus eMinus
    rw [hFePlus, hFeMinus, hBzeroR] at h
    simp only [vAdd, vZero, actF, add_zero, Prod.mk.injEq] at h
    calc (B eCartan eMinus).2.2 = (q + q⁻¹) * (B ePlus eMinus).2.1 := h.2.2
      _ = (q + q⁻¹) * (-(lam * q ^ 3)) := by rw [hc13]
      _ = -(lam * q ^ 2 * (q ^ 2 + q * q⁻¹)) := by ring
      _ = -(lam * q ^ 2 * (q ^ 2 + 1)) := by rw [hinv1]
  have hc32 : (B eMinus eCartan).2.2 = lam * (q ^ 2 + 1) := by
    have h := hEq.2.2 eMinus ePlus
    rw [hFeMinus, hKIeMinus, hFePlus, hBzeroL, hB.2.1] at h
    simp only [vAdd, vZero, vSmul, actF, zero_add, Prod.mk.injEq] at h
    have hdiff : (B eMinus eCartan).2.2 - lam * (q ^ 2 + 1) = 0 :=
      eq_zero_of_mul_eq_zero hq2 (by
        calc q ^ 2 * ((B eMinus eCartan).2.2 - lam * (q ^ 2 + 1))
            = q ^ 2 * (B eMinus eCartan).2.2 - lam * q ^ 2 * (q ^ 2 + 1) := by ring
          _ = (q + q⁻¹) * (B eMinus ePlus).2.1 - lam * q ^ 2 * (q ^ 2 + 1) := by rw [h.2.2]
          _ = (q + q⁻¹) * (lam * q ^ 3) - lam * q ^ 2 * (q ^ 2 + 1) := by rw [hc31]
          _ = lam * q ^ 2 * (q ^ 2 + q * q⁻¹) - lam * q ^ 2 * (q ^ 2 + 1) := by ring
          _ = 0 := by rw [hinv1]; ring)
    calc (B eMinus eCartan).2.2
        = ((B eMinus eCartan).2.2 - lam * (q ^ 2 + 1)) + lam * (q ^ 2 + 1) := by ring
      _ = lam * (q ^ 2 + 1) := by rw [hdiff]; ring
  -- Assemble B x y = vSmul lam (qBracket q x y)
  refine ⟨lam, fun x y => ?_⟩
  rw [bilinear_expand B hB x y, h11, h33]
  have hB12 : B ePlus eCartan = (-(lam * q ^ 2 * (q ^ 2 + 1)), 0, 0) :=
    Prod.ext hc12 (Prod.ext h12_wt.1 h12_wt.2)
  have hB21 : B eCartan ePlus = (lam * (q ^ 2 + 1), 0, 0) :=
    Prod.ext hc21 (Prod.ext h21_wt.1 h21_wt.2)
  have hB13 : B ePlus eMinus = (0, -(lam * q ^ 3), 0) :=
    Prod.ext h13_wt.1 (Prod.ext hc13 h13_wt.2)
  have hB22 : B eCartan eCartan = (0, lam * (1 - q ^ 4), 0) :=
    Prod.ext h22_wt.1 (Prod.ext hc22 h22_wt.2)
  have hB31 : B eMinus ePlus = (0, lam * q ^ 3, 0) :=
    Prod.ext h31_wt.1 (Prod.ext hc31 h31_wt.2)
  have hB23 : B eCartan eMinus = (0, 0, -(lam * q ^ 2 * (q ^ 2 + 1))) :=
    Prod.ext h23_wt.1 (Prod.ext h23_wt.2 hc23)
  have hB32 : B eMinus eCartan = (0, 0, lam * (q ^ 2 + 1)) :=
    Prod.ext h32_wt.1 (Prod.ext h32_wt.2 hc32)
  rw [hB12, hB21, hB13, hB22, hB31, hB23, hB32]
  simp only [vAdd, vSmul, vZero, qBracket]
  refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

private theorem detAd_formula {K : Type} [CommRing K] (q : K) (x : Vec3 K) :
    detAd q x = -(q ^ 2 * (q ^ 2 - 1) * (q ^ 2 + 1) ^ 3 * x.2.1 *
      (x.1 * x.2.2 * q - x.2.1 ^ 2)) := by
  simp only [detAd]
  ring

private theorem ker_eqs {K : Type} [Field K] {q : K} (hq2p1 : q ^ 2 + 1 ≠ 0)
    {x u : Vec3 K} (hu : qBracket q x u = vZero) :
    x.2.1 * u.1 = q ^ 2 * x.1 * u.2.1 ∧
    q ^ 3 * x.2.2 * u.1 + (1 - q ^ 4) * x.2.1 * u.2.1 - q ^ 3 * x.1 * u.2.2 = 0 ∧
    x.2.2 * u.2.1 = q ^ 2 * x.2.1 * u.2.2 := by
  simp only [qBracket, vZero, Prod.mk.injEq] at hu
  refine ⟨?_, hu.2.1, ?_⟩
  · have hdiff : x.2.1 * u.1 - q ^ 2 * x.1 * u.2.1 = 0 :=
      eq_zero_of_mul_eq_zero hq2p1 (by
        calc (q ^ 2 + 1) * (x.2.1 * u.1 - q ^ 2 * x.1 * u.2.1)
            = (q ^ 2 + 1) * x.2.1 * u.1 - q ^ 2 * (q ^ 2 + 1) * x.1 * u.2.1 := by ring
          _ = 0 := hu.1)
    exact sub_eq_zero.mp hdiff
  · have hdiff : x.2.2 * u.2.1 - q ^ 2 * x.2.1 * u.2.2 = 0 :=
      eq_zero_of_mul_eq_zero hq2p1 (by
        calc (q ^ 2 + 1) * (x.2.2 * u.2.1 - q ^ 2 * x.2.1 * u.2.2)
            = (q ^ 2 + 1) * x.2.2 * u.2.1 - q ^ 2 * (q ^ 2 + 1) * x.2.1 * u.2.2 := by ring
          _ = 0 := hu.2.2)
    exact sub_eq_zero.mp hdiff

private theorem ker_wedge_zero {K : Type} [Field K] (q : K) (x u v : Vec3 K)
    (hq : q ≠ 0) (hq2p1 : q ^ 2 + 1 ≠ 0) (hx : x ≠ vZero)
    (hu : qBracket q x u = vZero) (hv : qBracket q x v = vZero) :
    WedgeZero u v := by
  have hq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq
  have hq3 : q ^ 3 ≠ 0 := pow_ne_zero 3 hq
  obtain ⟨hu1, hu2, hu3⟩ := ker_eqs hq2p1 hu
  obtain ⟨hv1, hv2, hv3⟩ := ker_eqs hq2p1 hv
  by_cases hb : x.2.1 = 0
  · rw [hb] at hu1 hu2 hu3 hv1 hv2 hv3
    by_cases ha : x.1 = 0
    · have hc : x.2.2 ≠ 0 := fun hc0 => hx (Prod.ext ha (Prod.ext hb hc0))
      have hu2z : u.2.1 = 0 := eq_zero_of_mul_eq_zero hc (by rw [hu3]; ring)
      have hv2z : v.2.1 = 0 := eq_zero_of_mul_eq_zero hc (by rw [hv3]; ring)
      rw [ha] at hu2 hv2
      have hu1z : u.1 = 0 := eq_zero_of_mul_eq_zero (mul_ne_zero hq3 hc) (by
        calc q ^ 3 * x.2.2 * u.1
            = q ^ 3 * x.2.2 * u.1 + (1 - q ^ 4) * 0 * u.2.1 - q ^ 3 * 0 * u.2.2 := by ring
          _ = 0 := hu2)
      have hv1z : v.1 = 0 := eq_zero_of_mul_eq_zero (mul_ne_zero hq3 hc) (by
        calc q ^ 3 * x.2.2 * v.1
            = q ^ 3 * x.2.2 * v.1 + (1 - q ^ 4) * 0 * v.2.1 - q ^ 3 * 0 * v.2.2 := by ring
          _ = 0 := hv2)
      refine ⟨by rw [hu1z, hv1z]; ring, by rw [hu1z, hv1z]; ring, by rw [hu2z, hv2z]; ring⟩
    · have hu2z : u.2.1 = 0 := eq_zero_of_mul_eq_zero (mul_ne_zero hq2 ha) (by
        calc q ^ 2 * x.1 * u.2.1 = 0 * u.1 := hu1.symm
          _ = 0 := by ring)
      have hv2z : v.2.1 = 0 := eq_zero_of_mul_eq_zero (mul_ne_zero hq2 ha) (by
        calc q ^ 2 * x.1 * v.2.1 = 0 * v.1 := hv1.symm
          _ = 0 := by ring)
      have hu13 : x.2.2 * u.1 = x.1 * u.2.2 := sub_eq_zero.mp (eq_zero_of_mul_eq_zero hq3 (by
        calc q ^ 3 * (x.2.2 * u.1 - x.1 * u.2.2)
            = q ^ 3 * x.2.2 * u.1 + (1 - q ^ 4) * 0 * u.2.1 - q ^ 3 * x.1 * u.2.2 := by ring
          _ = 0 := hu2))
      have hv13 : x.2.2 * v.1 = x.1 * v.2.2 := sub_eq_zero.mp (eq_zero_of_mul_eq_zero hq3 (by
        calc q ^ 3 * (x.2.2 * v.1 - x.1 * v.2.2)
            = q ^ 3 * x.2.2 * v.1 + (1 - q ^ 4) * 0 * v.2.1 - q ^ 3 * x.1 * v.2.2 := by ring
          _ = 0 := hv2))
      have hw13 : u.1 * v.2.2 - u.2.2 * v.1 = 0 := eq_zero_of_mul_eq_zero ha (by
        calc x.1 * (u.1 * v.2.2 - u.2.2 * v.1)
            = u.1 * (x.1 * v.2.2) - (x.1 * u.2.2) * v.1 := by ring
          _ = u.1 * (x.2.2 * v.1) - (x.2.2 * u.1) * v.1 := by rw [← hv13, ← hu13]
          _ = 0 := by ring)
      exact ⟨by rw [hu2z, hv2z]; ring, hw13, by rw [hu2z, hv2z]; ring⟩
  · have hw12 : u.1 * v.2.1 - u.2.1 * v.1 = 0 := eq_zero_of_mul_eq_zero hb (by
      calc x.2.1 * (u.1 * v.2.1 - u.2.1 * v.1)
          = (x.2.1 * u.1) * v.2.1 - u.2.1 * (x.2.1 * v.1) := by ring
        _ = (q ^ 2 * x.1 * u.2.1) * v.2.1 - u.2.1 * (q ^ 2 * x.1 * v.2.1) := by rw [hu1, hv1]
        _ = 0 := by ring)
    have hw23 : u.2.1 * v.2.2 - u.2.2 * v.2.1 = 0 :=
      eq_zero_of_mul_eq_zero (mul_ne_zero hq2 hb) (by
        calc q ^ 2 * x.2.1 * (u.2.1 * v.2.2 - u.2.2 * v.2.1)
            = u.2.1 * (q ^ 2 * x.2.1 * v.2.2) - (q ^ 2 * x.2.1 * u.2.2) * v.2.1 := by ring
          _ = u.2.1 * (x.2.2 * v.2.1) - (x.2.2 * u.2.1) * v.2.1 := by rw [← hv3, ← hu3]
          _ = 0 := by ring)
    have hw13 : u.1 * v.2.2 - u.2.2 * v.1 = 0 :=
      eq_zero_of_mul_eq_zero (mul_ne_zero hb (mul_ne_zero hq2 hb)) (by
        calc x.2.1 * (q ^ 2 * x.2.1) * (u.1 * v.2.2 - u.2.2 * v.1)
            = (x.2.1 * u.1) * (q ^ 2 * x.2.1 * v.2.2) -
                (q ^ 2 * x.2.1 * u.2.2) * (x.2.1 * v.1) := by ring
          _ = (q ^ 2 * x.1 * u.2.1) * (x.2.2 * v.2.1) -
                (x.2.2 * u.2.1) * (q ^ 2 * x.1 * v.2.1) := by rw [hu1, hv1, ← hu3, ← hv3]
          _ = 0 := by ring)
    exact ⟨hw12, hw13, hw23⟩

private theorem classical_ker {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (x : Vec3 K)
    (hx : x ≠ vZero) (v : Vec3 K) :
    qBracket (1 : K) x v = vZero ↔ ∃ t : K, v = vSmul t x := by
  have h1p1 : (1 : K) ^ 2 + 1 ≠ 0 := by
    have heq : (1 : K) ^ 2 + 1 = 2 := by ring
    rw [heq]; exact h2
  constructor
  · intro hv
    obtain ⟨hv1, hv2, hv3⟩ := ker_eqs h1p1 hv
    by_cases hb : x.2.1 = 0
    · rw [hb] at hv1 hv2 hv3
      by_cases ha : x.1 = 0
      · have hc : x.2.2 ≠ 0 := fun hc0 => hx (Prod.ext ha (Prod.ext hb hc0))
        have hv2z : v.2.1 = 0 := eq_zero_of_mul_eq_zero hc (by rw [hv3]; ring)
        rw [ha] at hv2
        have hv1z : v.1 = 0 := eq_zero_of_mul_eq_zero hc (by
          calc x.2.2 * v.1
              = 1 ^ 3 * x.2.2 * v.1 + (1 - 1 ^ 4) * 0 * v.2.1 - 1 ^ 3 * 0 * v.2.2 := by ring
            _ = 0 := hv2)
        refine ⟨v.2.2 / x.2.2, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
        · simp [vSmul, ha, hv1z]
        · simp [vSmul, hb, hv2z]
        · simp only [vSmul]; exact (div_mul_cancel₀ v.2.2 hc).symm
      · have hv2z : v.2.1 = 0 := eq_zero_of_mul_eq_zero ha (by
          calc x.1 * v.2.1 = 1 ^ 2 * x.1 * v.2.1 := by ring
            _ = 0 * v.1 := hv1.symm
            _ = 0 := by ring)
        have hv13 : x.2.2 * v.1 = x.1 * v.2.2 := sub_eq_zero.mp (by
          calc x.2.2 * v.1 - x.1 * v.2.2
              = 1 ^ 3 * x.2.2 * v.1 + (1 - 1 ^ 4) * 0 * v.2.1 - 1 ^ 3 * x.1 * v.2.2 := by ring
            _ = 0 := hv2)
        refine ⟨v.1 / x.1, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
        · simp only [vSmul]; exact (div_mul_cancel₀ v.1 ha).symm
        · simp [vSmul, hb, hv2z]
        · simp only [vSmul]
          exact eq_of_sub_eq_zero (eq_zero_of_mul_eq_zero ha (by
            calc x.1 * (v.2.2 - v.1 / x.1 * x.2.2)
                = x.1 * v.2.2 - (v.1 / x.1 * x.1) * x.2.2 := by ring
              _ = x.2.2 * v.1 - v.1 * x.2.2 := by rw [← hv13, div_mul_cancel₀ v.1 ha]
              _ = 0 := by ring))
    · refine ⟨v.2.1 / x.2.1, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
      · simp only [vSmul]
        exact eq_of_sub_eq_zero (eq_zero_of_mul_eq_zero hb (by
          calc x.2.1 * (v.1 - v.2.1 / x.2.1 * x.1)
              = x.2.1 * v.1 - (v.2.1 / x.2.1 * x.2.1) * x.1 := by ring
            _ = 1 ^ 2 * x.1 * v.2.1 - v.2.1 * x.1 := by rw [hv1, div_mul_cancel₀ v.2.1 hb]
            _ = 0 := by ring))
      · simp only [vSmul]; exact (div_mul_cancel₀ v.2.1 hb).symm
      · simp only [vSmul]
        exact eq_of_sub_eq_zero (eq_zero_of_mul_eq_zero hb (by
          calc x.2.1 * (v.2.2 - v.2.1 / x.2.1 * x.2.2)
              = 1 ^ 2 * x.2.1 * v.2.2 - (v.2.1 / x.2.1 * x.2.1) * x.2.2 := by ring
            _ = x.2.2 * v.2.1 - v.2.1 * x.2.2 := by rw [← hv3, div_mul_cancel₀ v.2.1 hb]
            _ = 0 := by ring))
  · rintro ⟨t, rfl⟩
    simp only [qBracket, vSmul, vZero]
    refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

private theorem quantum_hyperplane_ker {K : Type} [Field K] (q : K)
    (hq : q ≠ 0) (hq2p1 : q ^ 2 + 1 ≠ 0) (x : Vec3 K) (hx : x ≠ vZero) (hb : x.2.1 = 0)
    (v : Vec3 K) :
    qBracket q x v = vZero ↔ ∃ t : K, v = vSmul t x := by
  have hq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq
  have hq3 : q ^ 3 ≠ 0 := pow_ne_zero 3 hq
  constructor
  · intro hv
    obtain ⟨hv1, hv2, hv3⟩ := ker_eqs hq2p1 hv
    rw [hb] at hv1 hv2 hv3
    by_cases ha : x.1 = 0
    · have hc : x.2.2 ≠ 0 := fun hc0 => hx (Prod.ext ha (Prod.ext hb hc0))
      have hv2z : v.2.1 = 0 := eq_zero_of_mul_eq_zero hc (by rw [hv3]; ring)
      rw [ha] at hv2
      have hv1z : v.1 = 0 := eq_zero_of_mul_eq_zero (mul_ne_zero hq3 hc) (by
        calc q ^ 3 * x.2.2 * v.1
            = q ^ 3 * x.2.2 * v.1 + (1 - q ^ 4) * 0 * v.2.1 - q ^ 3 * 0 * v.2.2 := by ring
          _ = 0 := hv2)
      refine ⟨v.2.2 / x.2.2, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
      · simp [vSmul, ha, hv1z]
      · simp [vSmul, hb, hv2z]
      · simp only [vSmul]; exact (div_mul_cancel₀ v.2.2 hc).symm
    · have hv2z : v.2.1 = 0 := eq_zero_of_mul_eq_zero (mul_ne_zero hq2 ha) (by
        calc q ^ 2 * x.1 * v.2.1 = 0 * v.1 := hv1.symm
          _ = 0 := by ring)
      have hv13 : x.2.2 * v.1 = x.1 * v.2.2 := sub_eq_zero.mp (eq_zero_of_mul_eq_zero hq3 (by
        calc q ^ 3 * (x.2.2 * v.1 - x.1 * v.2.2)
            = q ^ 3 * x.2.2 * v.1 + (1 - q ^ 4) * 0 * v.2.1 - q ^ 3 * x.1 * v.2.2 := by ring
          _ = 0 := hv2))
      refine ⟨v.1 / x.1, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
      · simp only [vSmul]; exact (div_mul_cancel₀ v.1 ha).symm
      · simp [vSmul, hb, hv2z]
      · simp only [vSmul]
        exact eq_of_sub_eq_zero (eq_zero_of_mul_eq_zero ha (by
          calc x.1 * (v.2.2 - v.1 / x.1 * x.2.2)
              = x.1 * v.2.2 - (v.1 / x.1 * x.1) * x.2.2 := by ring
            _ = x.2.2 * v.1 - v.1 * x.2.2 := by rw [← hv13, div_mul_cancel₀ v.1 ha]
            _ = 0 := by ring))
  · rintro ⟨t, rfl⟩
    simp only [qBracket, vSmul, vZero, hb]
    refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

private theorem quantum_cone_ker {K : Type} [Field K] (q : K)
    (hq : q ≠ 0) (hq2p1 : q ^ 2 + 1 ≠ 0) (x : Vec3 K) (hb : x.2.1 ≠ 0)
    (hcone : x.1 * x.2.2 * q = x.2.1 ^ 2) (v : Vec3 K) :
    qBracket q x v = vZero ↔ ∃ t : K, v = vSmul t (twistedKerGen q x) := by
  have hq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq
  have hbq2 : x.2.1 * q ^ 2 ≠ 0 := mul_ne_zero hb hq2
  constructor
  · intro hv
    obtain ⟨hv1, _, hv3⟩ := ker_eqs hq2p1 hv
    refine ⟨v.2.1 / (x.2.1 * q ^ 2), Prod.ext ?_ (Prod.ext ?_ ?_)⟩
    · simp only [vSmul, twistedKerGen]
      exact eq_of_sub_eq_zero (eq_zero_of_mul_eq_zero hb (by
        calc x.2.1 * (v.1 - v.2.1 / (x.2.1 * q ^ 2) * (x.1 * q ^ 4))
            = x.2.1 * v.1 - (v.2.1 / (x.2.1 * q ^ 2) * (x.2.1 * q ^ 2)) * (q ^ 2 * x.1) := by ring
          _ = q ^ 2 * x.1 * v.2.1 - v.2.1 * (q ^ 2 * x.1) := by
                rw [hv1, div_mul_cancel₀ v.2.1 hbq2]
          _ = 0 := by ring))
    · simp only [vSmul, twistedKerGen]
      exact (div_mul_cancel₀ v.2.1 hbq2).symm
    · simp only [vSmul, twistedKerGen]
      exact eq_of_sub_eq_zero (eq_zero_of_mul_eq_zero hbq2 (by
        calc x.2.1 * q ^ 2 * (v.2.2 - v.2.1 / (x.2.1 * q ^ 2) * x.2.2)
            = q ^ 2 * x.2.1 * v.2.2 - (v.2.1 / (x.2.1 * q ^ 2) * (x.2.1 * q ^ 2)) * x.2.2 := by
                ring
          _ = x.2.2 * v.2.1 - v.2.1 * x.2.2 := by rw [← hv3, div_mul_cancel₀ v.2.1 hbq2]
          _ = 0 := by ring))
  · rintro ⟨t, rfl⟩
    simp only [qBracket, vSmul, twistedKerGen, vZero]
    refine Prod.ext (by ring) (Prod.ext ?_ (by ring))
    calc q ^ 3 * x.2.2 * (t * (x.1 * q ^ 4)) + (1 - q ^ 4) * x.2.1 * (t * (x.2.1 * q ^ 2)) -
            q ^ 3 * x.1 * (t * x.2.2)
        = t * q ^ 2 * (q ^ 4 - 1) * (x.1 * x.2.2 * q - x.2.1 ^ 2) := by ring
      _ = t * q ^ 2 * (q ^ 4 - 1) * (x.2.1 ^ 2 - x.2.1 ^ 2) := by rw [hcone]
      _ = 0 := by ring

private theorem quantum_invertible_iff {K : Type} [Field K] (q : K)
    (hq : q ≠ 0) (hq2ne1 : q ^ 2 ≠ 1) (hq2p1 : q ^ 2 + 1 ≠ 0) (x : Vec3 K) :
    (∀ v : Vec3 K, qBracket q x v = vZero → v = vZero) ↔
      (x.2.1 ≠ 0 ∧ x.1 * x.2.2 * q ≠ x.2.1 ^ 2) := by
  have hq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq
  have hq4ne1 : q ^ 4 - 1 ≠ 0 := by
    have hfac : q ^ 4 - 1 = (q ^ 2 - 1) * (q ^ 2 + 1) := by ring
    rw [hfac]
    exact mul_ne_zero (sub_ne_zero.mpr hq2ne1) hq2p1
  constructor
  · intro hinj
    constructor
    · intro hb
      by_cases hx : x = vZero
      · have h0 : qBracket q x ePlus = vZero := by rw [hx]; simp [qBracket, vZero]
        have he := hinj ePlus h0
        simp [ePlus, vZero] at he
      · have hself : qBracket q x x = vZero :=
          (quantum_hyperplane_ker q hq hq2p1 x hx hb x).mpr ⟨1, by simp [vSmul]⟩
        exact hx (hinj x hself)
    · intro hcone
      by_cases hb : x.2.1 = 0
      · by_cases hx : x = vZero
        · have h0 : qBracket q x ePlus = vZero := by rw [hx]; simp [qBracket, vZero]
          have he := hinj ePlus h0
          simp [ePlus, vZero] at he
        · have hself : qBracket q x x = vZero :=
            (quantum_hyperplane_ker q hq hq2p1 x hx hb x).mpr ⟨1, by simp [vSmul]⟩
          exact hx (hinj x hself)
      · have hker : qBracket q x (twistedKerGen q x) = vZero :=
          (quantum_cone_ker q hq hq2p1 x hb hcone (twistedKerGen q x)).mpr ⟨1, by simp [vSmul]⟩
        have hz := hinj (twistedKerGen q x) hker
        simp only [twistedKerGen, vZero, Prod.mk.injEq] at hz
        exact mul_ne_zero hb hq2 hz.2.1
  · rintro ⟨hb, hcone⟩ v hv
    obtain ⟨hv1, hv2, hv3⟩ := ker_eqs hq2p1 hv
    have hcomb : q ^ 2 * (q ^ 4 - 1) * (x.1 * x.2.2 * q - x.2.1 ^ 2) * v.2.1 = 0 := by
      calc q ^ 2 * (q ^ 4 - 1) * (x.1 * x.2.2 * q - x.2.1 ^ 2) * v.2.1
          = q ^ 2 * x.2.1 * (q ^ 3 * x.2.2 * v.1 + (1 - q ^ 4) * x.2.1 * v.2.1 -
              q ^ 3 * x.1 * v.2.2) -
            q ^ 5 * x.2.2 * (x.2.1 * v.1 - q ^ 2 * x.1 * v.2.1) -
            q ^ 3 * x.1 * (x.2.2 * v.2.1 - q ^ 2 * x.2.1 * v.2.2) := by ring
        _ = q ^ 2 * x.2.1 * 0 - q ^ 5 * x.2.2 * 0 - q ^ 3 * x.1 * 0 := by
              rw [hv2, sub_eq_zero.mpr hv1, sub_eq_zero.mpr hv3]
        _ = 0 := by ring
    have hcoeff : q ^ 2 * (q ^ 4 - 1) * (x.1 * x.2.2 * q - x.2.1 ^ 2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hq2 hq4ne1) (sub_ne_zero.mpr hcone)
    have hv2z : v.2.1 = 0 := eq_zero_of_mul_eq_zero hcoeff hcomb
    rw [hv2z, mul_zero] at hv1 hv3
    have hv1z : v.1 = 0 := eq_zero_of_mul_eq_zero hb hv1
    have hv3z : v.2.2 = 0 := eq_zero_of_mul_eq_zero (mul_ne_zero hq2 hb) hv3.symm
    exact Prod.ext hv1z (Prod.ext hv2z hv3z)

theorem OMA.solution : type_of% @OMA.S_mo_417529.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K _ q hq
    exact ⟨qBracket_bilinear q, qBracket_equivariant q hq⟩
  · intro K _ q B hq hq2p1 hq2ne1 hq4ne1 hq6 hB hEq
    exact qBracket_unique q B hq hq2p1 hq2ne1 hq4ne1 hq6 hB hEq
  · intro K _ q x
    exact detAd_formula q x
  · intro K _ q x u v hq hq2p1 hx hu hv
    exact ker_wedge_zero q x u v hq hq2p1 hx hu hv
  · intro K _ h2
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro ⟨a, b, c⟩ ⟨x, y, z⟩
      simp only [qBracket, vAdd, vZero]
      refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))
    · intro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ ⟨a₃, b₃, c₃⟩
      simp only [qBracket, vAdd, vZero]
      refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))
    · intro x
      rw [detAd_formula]; ring
    · intro x hx v
      exact classical_ker h2 x hx v
  · intro K _ q hq hq2ne1 hq2p1
    have hq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq
    have hq4ne1 : q ^ 4 - 1 ≠ 0 := by
      have hfac : q ^ 4 - 1 = (q ^ 2 - 1) * (q ^ 2 + 1) := by ring
      rw [hfac]
      exact mul_ne_zero (sub_ne_zero.mpr hq2ne1) hq2p1
    have hself : ∀ x : Vec3 K, qBracket q x x = vSmul (-(q ^ 4 - 1) * x.2.1) x := by
      intro ⟨a, b, c⟩
      simp only [qBracket, vSmul]
      refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))
    refine ⟨hself, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x
      constructor
      · intro hall
        have h1 := hall ePlus
        have h2 := hall eCartan
        simp only [qBracket, ePlus, eCartan, vZero, Prod.mk.injEq] at h1 h2
        have hb : x.2.1 = 0 := eq_zero_of_mul_eq_zero hq2p1 (by
          calc (q ^ 2 + 1) * x.2.1
              = (q ^ 2 + 1) * x.2.1 * 1 - q ^ 2 * (q ^ 2 + 1) * x.1 * 0 := by ring
            _ = 0 := h1.1)
        have ha : x.1 = 0 := eq_zero_of_mul_eq_zero (mul_ne_zero hq2 hq2p1) (by
          calc q ^ 2 * (q ^ 2 + 1) * x.1
              = -((q ^ 2 + 1) * x.2.1 * 0 - q ^ 2 * (q ^ 2 + 1) * x.1 * 1) := by ring
            _ = -0 := by rw [h2.1]
            _ = 0 := by ring)
        have hc : x.2.2 = 0 := eq_zero_of_mul_eq_zero hq2p1 (by
          calc (q ^ 2 + 1) * x.2.2
              = (q ^ 2 + 1) * x.2.2 * 1 - q ^ 2 * (q ^ 2 + 1) * x.2.1 * 0 := by ring
            _ = 0 := h2.2.2)
        exact Prod.ext ha (Prod.ext hb hc)
      · rintro rfl v
        simp only [qBracket, vZero]
        refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))
    · intro x
      exact quantum_invertible_iff q hq hq2ne1 hq2p1 x
    · intro x hx hb v
      exact quantum_hyperplane_ker q hq hq2p1 x hx hb v
    · intro x hb hcone
      refine ⟨?_, ?_, ?_⟩
      · intro hz
        simp only [twistedKerGen, vZero, Prod.mk.injEq] at hz
        exact mul_ne_zero hb hq2 hz.2.1
      · rw [hself x]
        intro hz
        simp only [vSmul, vZero, Prod.mk.injEq] at hz
        have hm : (q ^ 4 - 1) * (x.2.1 * x.2.1) = 0 := by
          calc (q ^ 4 - 1) * (x.2.1 * x.2.1) = -(-(q ^ 4 - 1) * x.2.1 * x.2.1) := by ring
            _ = -0 := by rw [hz.2.1]
            _ = 0 := by ring
        exact mul_ne_zero hq4ne1 (mul_ne_zero hb hb) hm
      · intro v
        exact quantum_cone_ker q hq hq2p1 x hb hcone v
    · intro v hv
      have hinv := (quantum_invertible_iff q hq hq2ne1 hq2p1 (eCartan : Vec3 K)).mpr
        ⟨one_ne_zero, by simp [eCartan]⟩
      exact hinv v hv
    · intro v
      exact quantum_hyperplane_ker q hq hq2p1 ePlus (by simp [ePlus, vZero]) rfl v
    · have hcone : (1 : K) * q * q = q ^ 2 := by ring
      have hself_cone : qBracket q ((1 : K), q, q) (1, q, q) ≠ vZero := by
        rw [hself (1, q, q)]
        intro hz
        simp only [vSmul, vZero, Prod.mk.injEq] at hz
        have hm : (q ^ 4 - 1) * (q * q) = 0 := by
          calc (q ^ 4 - 1) * (q * q) = -(-(q ^ 4 - 1) * q * q) := by ring
            _ = -0 := by rw [hz.2.1]
            _ = 0 := by ring
        exact mul_ne_zero hq4ne1 (mul_ne_zero hq hq) hm
      exact ⟨hself_cone, fun v => quantum_cone_ker q hq hq2p1 (1, q, q) hq hcone v⟩
    · intro v
      exact quantum_hyperplane_ker q hq hq2p1 eMinus (by simp [eMinus, vZero]) rfl v
