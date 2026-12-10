import OMAStatements.S_mo_229219

namespace OMA.P_mo_229219

open OMA.S_mo_229219

private lemma centralAut_normal (G : Type*) [Group G] : (centralAut G).Normal := by
  constructor
  intro α hα γ x
  have hconj : (γ * α * γ⁻¹) x * x⁻¹ = γ (α (γ⁻¹ x) * (γ⁻¹ x)⁻¹) := by
    simp [MulAut.mul_apply, map_mul, map_inv]
  rw [hconj, Subgroup.mem_center_iff]
  intro y
  have hpre := (Subgroup.mem_center_iff.mp (hα (γ⁻¹ x))) (γ⁻¹ y)
  have happ := congrArg γ hpre
  simpa [map_mul] using happ

private lemma centralAut_fix_commutator {G : Type*} [Group G]
    (α : MulAut G) (hα : α ∈ centralAut G) (x y : G) :
    α (x * y * x⁻¹ * y⁻¹) = x * y * x⁻¹ * y⁻¹ := by
  have hx : α x = (α x * x⁻¹) * x := by simp [mul_assoc]
  have hy : α y = (α y * y⁻¹) * y := by simp [mul_assoc]
  have hcx : α x * x⁻¹ ∈ Subgroup.center G := hα x
  have hcy : α y * y⁻¹ ∈ Subgroup.center G := hα y
  have hxinv : α x⁻¹ = (α x * x⁻¹)⁻¹ * x⁻¹ := by
    rw [map_inv]
    conv_lhs => rw [hx]
    rw [mul_inv_rev]
    exact Subgroup.mem_center_iff.mp (Subgroup.inv_mem _ hcx) x⁻¹
  have hyinv : α y⁻¹ = (α y * y⁻¹)⁻¹ * y⁻¹ := by
    rw [map_inv]
    conv_lhs => rw [hy]
    rw [mul_inv_rev]
    exact Subgroup.mem_center_iff.mp (Subgroup.inv_mem _ hcy) y⁻¹
  rw [map_mul, map_mul, map_mul, hx, hy, hxinv, hyinv]
  have hc1 : ∀ g : G, (α x * x⁻¹) * g = g * (α x * x⁻¹) :=
    fun g => (Subgroup.mem_center_iff.mp hcx g).symm
  have hc2 : ∀ g : G, (α y * y⁻¹) * g = g * (α y * y⁻¹) :=
    fun g => (Subgroup.mem_center_iff.mp hcy g).symm
  have hc1i : ∀ g : G, (α x * x⁻¹)⁻¹ * g = g * (α x * x⁻¹)⁻¹ :=
    fun g => (Subgroup.mem_center_iff.mp (Subgroup.inv_mem _ hcx) g).symm
  have hc2i : ∀ g : G, (α y * y⁻¹)⁻¹ * g = g * (α y * y⁻¹)⁻¹ :=
    fun g => (Subgroup.mem_center_iff.mp (Subgroup.inv_mem _ hcy) g).symm
  set cx := α x * x⁻¹
  set cy := α y * y⁻¹
  have hL : cx * x * (cy * y) = (x * y) * (cx * cy) := by
    calc
      cx * x * (cy * y) = (x * cx) * (y * cy) := by rw [hc1 x, hc2 y]
      _ = x * (cx * y) * cy := by simp only [mul_assoc]
      _ = x * (y * cx) * cy := by rw [hc1 y]
      _ = (x * y) * (cx * cy) := by simp only [mul_assoc]
  have hR : (cx⁻¹ * x⁻¹) * (cy⁻¹ * y⁻¹) = (cx⁻¹ * cy⁻¹) * (x⁻¹ * y⁻¹) := by
    calc
      (cx⁻¹ * x⁻¹) * (cy⁻¹ * y⁻¹) = cx⁻¹ * (x⁻¹ * cy⁻¹) * y⁻¹ := by simp only [mul_assoc]
      _ = cx⁻¹ * (cy⁻¹ * x⁻¹) * y⁻¹ := by rw [hc2i x⁻¹]
      _ = (cx⁻¹ * cy⁻¹) * (x⁻¹ * y⁻¹) := by simp only [mul_assoc]
  have hmid : (cx * cy) * (cx⁻¹ * cy⁻¹) = 1 := by
    calc
      (cx * cy) * (cx⁻¹ * cy⁻¹) = cx * (cy * cx⁻¹) * cy⁻¹ := by simp only [mul_assoc]
      _ = cx * (cx⁻¹ * cy) * cy⁻¹ := by rw [hc2 cx⁻¹]
      _ = (cx * cx⁻¹) * (cy * cy⁻¹) := by simp only [mul_assoc]
      _ = 1 := by rw [mul_inv_cancel, mul_inv_cancel, mul_one]
  calc
    cx * x * (cy * y) * (cx⁻¹ * x⁻¹) * (cy⁻¹ * y⁻¹)
      = (cx * x * (cy * y)) * ((cx⁻¹ * x⁻¹) * (cy⁻¹ * y⁻¹)) := by rw [mul_assoc]
    _ = ((x * y) * (cx * cy)) * ((cx⁻¹ * cy⁻¹) * (x⁻¹ * y⁻¹)) := by rw [hL, hR]
    _ = (x * y) * ((cx * cy) * (cx⁻¹ * cy⁻¹)) * (x⁻¹ * y⁻¹) := by simp only [mul_assoc]
    _ = (x * y) * (x⁻¹ * y⁻¹) := by rw [hmid, mul_one]
    _ = x * y * x⁻¹ * y⁻¹ := by simp only [mul_assoc]

private lemma centralAut_center_le_commutator (G : Type*) [Group G]
    (hzc : Subgroup.center G ≤ commutator G) :
    (∀ α ∈ centralAut G, ∀ z ∈ Subgroup.center G, α z = z) ∧
    (∀ α ∈ centralAut G, ∀ β ∈ centralAut G, α * β = β * α) ∧
    (centralAut G = ⊤ → ∀ α β : MulAut G, α * β = β * α) := by
  have hfix : ∀ α ∈ centralAut G, ∀ z ∈ Subgroup.center G, α z = z := by
    intro α hα z hz
    let fixSub : Subgroup G :=
      { carrier := { g | α g = g }
        mul_mem' := fun ha hb => by
          simp only [Set.mem_ofPred_eq] at ha hb ⊢
          rw [map_mul, ha, hb]
        one_mem' := by simp
        inv_mem' := fun ha => by
          simp only [Set.mem_ofPred_eq] at ha ⊢
          rw [map_inv, ha] }
    have hcomm : commutator G ≤ fixSub := by
      rw [commutator, Subgroup.commutator_le]
      intro x _ y _
      rw [commutatorElement_def]
      exact centralAut_fix_commutator α hα x y
    exact hcomm (hzc hz)
  have hcomm_aut : ∀ α ∈ centralAut G, ∀ β ∈ centralAut G, α * β = β * α := by
    intro α hα β hβ
    ext x
    have h1 : α (β x) = (β x * x⁻¹) * (α x * x⁻¹) * x := by
      have hbx : β x = (β x * x⁻¹) * x := by simp [mul_assoc]
      calc
        α (β x) = α ((β x * x⁻¹) * x) := by rw [← hbx]
        _ = α (β x * x⁻¹) * α x := map_mul α _ _
        _ = (β x * x⁻¹) * α x := by rw [hfix α hα _ (hβ x)]
        _ = (β x * x⁻¹) * ((α x * x⁻¹) * x) := by simp [mul_assoc]
        _ = (β x * x⁻¹) * (α x * x⁻¹) * x := by rw [← mul_assoc]
    have h2 : β (α x) = (α x * x⁻¹) * (β x * x⁻¹) * x := by
      have hax : α x = (α x * x⁻¹) * x := by simp [mul_assoc]
      calc
        β (α x) = β ((α x * x⁻¹) * x) := by rw [← hax]
        _ = β (α x * x⁻¹) * β x := map_mul β _ _
        _ = (α x * x⁻¹) * β x := by rw [hfix β hβ _ (hα x)]
        _ = (α x * x⁻¹) * ((β x * x⁻¹) * x) := by simp [mul_assoc]
        _ = (α x * x⁻¹) * (β x * x⁻¹) * x := by rw [← mul_assoc]
    have hcc : (β x * x⁻¹) * (α x * x⁻¹) = (α x * x⁻¹) * (β x * x⁻¹) :=
      (Subgroup.mem_center_iff.mp (hβ x) (α x * x⁻¹)).symm
    simp only [MulAut.mul_apply, h1, h2, hcc]
  refine ⟨hfix, hcomm_aut, ?_⟩
  intro htop α β
  exact hcomm_aut α (htop ▸ Subgroup.mem_top α) β (htop ▸ Subgroup.mem_top β)

private lemma abelian_aut_imp_class2 (G : Type*) [Group G]
    (hab : ∀ α β : MulAut G, α * β = β * α) :
    commutator G ≤ Subgroup.center G := by
  rw [commutator, Subgroup.commutator_le]
  intro x _ y _
  rw [Subgroup.mem_center_iff]
  intro g
  have hconj : MulAut.conj x * MulAut.conj y = MulAut.conj y * MulAut.conj x :=
    hab (MulAut.conj x) (MulAut.conj y)
  have h1 : (MulAut.conj x * MulAut.conj y * (MulAut.conj x)⁻¹ * (MulAut.conj y)⁻¹) g = g := by
    rw [hconj]
    simp
  have h2 : (MulAut.conj x * MulAut.conj y * (MulAut.conj x)⁻¹ * (MulAut.conj y)⁻¹) g =
      (x * y * x⁻¹ * y⁻¹) * g * (x * y * x⁻¹ * y⁻¹)⁻¹ := by
    simp [MulAut.mul_apply, mul_assoc]
  have h3 : (x * y * x⁻¹ * y⁻¹) * g * (x * y * x⁻¹ * y⁻¹)⁻¹ = g := by
    rw [← h2]
    exact h1
  rw [commutatorElement_def]
  exact Eq.symm (mul_inv_eq_iff_eq_mul.mp h3)

private def g0 : Witness64 := ⟨1, 0, 0, 0, 0⟩
private def g1 : Witness64 := ⟨0, 1, 0, 0, 0⟩
private def g2 : Witness64 := ⟨0, 0, 1, 0, 0⟩

private lemma center_of_x012_zero (z0 : Fin 4) (z1 : Fin 2) :
    (⟨0, 0, 0, z0, z1⟩ : Witness64) ∈ Subgroup.center Witness64 := by
  rw [Subgroup.mem_center_iff]
  intro g
  change witnessMul g ⟨0, 0, 0, z0, z1⟩ = witnessMul ⟨0, 0, 0, z0, z1⟩ g
  have h0l : ∀ y0 y1 y2 : Fin 2, cocycle0 0 0 y0 y1 y2 = 0 := by decide
  have h0r : ∀ x0 x1 : Fin 2, cocycle0 x0 x1 0 0 0 = 0 := by decide
  have h1l : ∀ y2 : Fin 2, cocycle1 0 0 0 y2 = 0 := by decide
  have h1r : ∀ x0 x1 x2 : Fin 2, cocycle1 x0 x1 x2 0 = 0 := by decide
  have hz2l : ∀ x : Fin 2, 0 + x = x := by decide
  have hz2r : ∀ x : Fin 2, x + 0 = x := by decide
  have hc4 : ∀ a b : Fin 4, a + b = b + a := by decide
  have hc2 : ∀ a b : Fin 2, a + b = b + a := by decide
  have h40 : ∀ a : Fin 4, a + 0 = a := by decide
  have h20 : ∀ a : Fin 2, a + 0 = a := by decide
  simp only [witnessMul, h0l, h0r, h1l, h1r, hz2l, hz2r, h40, Witness64.mk.injEq]
  exact ⟨trivial, trivial, trivial, hc4 _ _, hc2 _ _⟩

private lemma mem_center_iff_x012_zero (w : Witness64) :
    w ∈ Subgroup.center Witness64 ↔ w.x0 = 0 ∧ w.x1 = 0 ∧ w.x2 = 0 := by
  constructor
  · intro hw
    have hg0 : g0 * w = w * g0 := Subgroup.mem_center_iff.mp hw g0
    have hg1 : g1 * w = w * g1 := Subgroup.mem_center_iff.mp hw g1
    have hg2 : g2 * w = w * g2 := Subgroup.mem_center_iff.mp hw g2
    have hz0_0 : (g0 * w).z0 = (w * g0).z0 := congrArg Witness64.z0 hg0
    have hz0_1 : (g1 * w).z0 = (w * g1).z0 := congrArg Witness64.z0 hg1
    have hz1_2 : (g2 * w).z1 = (w * g2).z1 := congrArg Witness64.z1 hg2
    change (witnessMul g0 w).z0 = (witnessMul w g0).z0 at hz0_0
    change (witnessMul g1 w).z0 = (witnessMul w g1).z0 at hz0_1
    change (witnessMul g2 w).z1 = (witnessMul w g2).z1 at hz1_2
    simp only [witnessMul, g0, g1, g2] at hz0_0 hz0_1 hz1_2
    have h40 : ∀ a : Fin 4, 0 + a = a := by decide
    have h40r : ∀ a : Fin 4, a + 0 = a := by decide
    have h20 : ∀ a : Fin 2, 0 + a = a := by decide
    have h20r : ∀ a : Fin 2, a + 0 = a := by decide
    have hcancel4 : ∀ a b c : Fin 4, a + b = a + c → b = c := by decide
    have hcancel2 : ∀ a b c : Fin 2, a + b = a + c → b = c := by decide
    rw [h40, h40r] at hz0_0 hz0_1
    rw [h20, h20r] at hz1_2
    have e0 := hcancel4 w.z0 _ _ hz0_0
    have e1 := hcancel4 w.z0 _ _ hz0_1
    have e2 := hcancel2 w.z1 _ _ hz1_2
    have hsolve : ∀ x0 x1 x2 : Fin 2,
        cocycle0 1 0 x0 x1 x2 = cocycle0 x0 x1 1 0 0 →
        cocycle0 0 1 x0 x1 x2 = cocycle0 x0 x1 0 1 0 →
        cocycle1 0 0 1 x2 = cocycle1 x0 x1 x2 1 →
        x0 = 0 ∧ x1 = 0 ∧ x2 = 0 := by decide
    exact hsolve w.x0 w.x1 w.x2 e0 e1 e2
  · rintro ⟨h0, h1, h2⟩
    rcases w with ⟨x0, x1, x2, z0, z1⟩
    simp only at h0 h1 h2
    subst h0 h1 h2
    exact center_of_x012_zero z0 z1

private lemma witness_commutator_le_center :
    commutator Witness64 ≤ Subgroup.center Witness64 := by
  rw [commutator, Subgroup.commutator_le]
  intro x _ y _
  rw [mem_center_iff_x012_zero]
  have hx0 : (x * y * x⁻¹ * y⁻¹).x0 = 0 := by
    change (witnessMul (witnessMul (witnessMul x y) (witnessInv x)) (witnessInv y)).x0 = 0
    simp only [witnessMul, witnessInv]
    have h : ∀ a b : Fin 2, a + b + a + b = 0 := by decide
    exact h x.x0 y.x0
  have hx1 : (x * y * x⁻¹ * y⁻¹).x1 = 0 := by
    change (witnessMul (witnessMul (witnessMul x y) (witnessInv x)) (witnessInv y)).x1 = 0
    simp only [witnessMul, witnessInv]
    have h : ∀ a b : Fin 2, a + b + a + b = 0 := by decide
    exact h x.x1 y.x1
  have hx2 : (x * y * x⁻¹ * y⁻¹).x2 = 0 := by
    change (witnessMul (witnessMul (witnessMul x y) (witnessInv x)) (witnessInv y)).x2 = 0
    simp only [witnessMul, witnessInv]
    have h : ∀ a b : Fin 2, a + b + a + b = 0 := by decide
    exact h x.x2 y.x2
  rw [commutatorElement_def]
  exact ⟨hx0, hx1, hx2⟩

private lemma witness_exp_eight (x : Witness64) : x ^ 8 = 1 := by
  have hx2 : (x ^ 2).x0 = 0 ∧ (x ^ 2).x1 = 0 ∧ (x ^ 2).x2 = 0 := by
    rw [sq]
    change (witnessMul x x).x0 = 0 ∧ (witnessMul x x).x1 = 0 ∧ (witnessMul x x).x2 = 0
    simp only [witnessMul]
    have h : ∀ a : Fin 2, a + a = 0 := by decide
    exact ⟨h x.x0, h x.x1, h x.x2⟩
  rcases hsq : x ^ 2 with ⟨y0, y1, y2, z0, z1⟩
  rw [hsq] at hx2
  rcases hx2 with ⟨hy0, hy1, hy2⟩
  subst hy0 hy1 hy2
  have hpow : x ^ 8 = (x ^ 2) ^ 4 := by
    rw [← pow_mul]
  rw [hpow, hsq]
  have h4 : ∀ (a : Fin 4) (b : Fin 2),
      (⟨0, 0, 0, a, b⟩ : Witness64) ^ 4 = 1 := by decide
  exact h4 z0 z1

private lemma witness_aut_on_gens (α : MulAut Witness64) :
    ((α g0).x0 = 1 ∧ (α g0).x1 = 0 ∧ (α g0).x2 = 0) ∧
    ((α g1).x0 = 0 ∧ (α g1).x1 = 1 ∧ (α g1).x2 = 0) ∧
    ((α g2).x0 = 0 ∧ (α g2).x1 = 0 ∧ (α g2).x2 = 1) := by
  set a := α g0
  set b := α g1
  set c := α g2
  have ha4_ne : a ^ 4 ≠ 1 := by
    intro h
    have h0 : g0 ^ 4 = 1 := α.injective (by simp [a, map_pow, h])
    revert h0; decide
  have ha_x0 : a.x0 = 1 ∧ a ^ 4 = ⟨0, 0, 0, 2, 0⟩ := by
    have hpow4 : ∀ x0 x1 x2 : Fin 2, ∀ z0 : Fin 4, ∀ z1 : Fin 2,
        (⟨x0, x1, x2, z0, z1⟩ : Witness64) ^ 4 ≠ 1 →
        x0 = 1 ∧ (⟨x0, x1, x2, z0, z1⟩ : Witness64) ^ 4 = ⟨0, 0, 0, 2, 0⟩ := by
      decide
    exact hpow4 a.x0 a.x1 a.x2 a.z0 a.z1 ha4_ne
  have hb2 : b ^ 2 = ⟨0, 0, 0, 2, 0⟩ := by
    have hg12 : g1 ^ 2 = g0 ^ 4 := by decide
    have h := congrArg α hg12
    simpa [a, b, map_pow, ha_x0.2] using h
  have hb_not_center : b ∉ Subgroup.center Witness64 := by
    intro hb
    have hg1c : g1 ∈ Subgroup.center Witness64 := by
      rw [Subgroup.mem_center_iff]
      intro y
      have := Subgroup.mem_center_iff.mp hb (α y)
      exact α.injective (by simpa [b, map_mul] using this)
    have hg1_ne : g1 * g0 ≠ g0 * g1 := by decide
    exact hg1_ne (Subgroup.mem_center_iff.mp hg1c g0).symm
  have hab_eq : a * b * a⁻¹ * b⁻¹ = ⟨0, 0, 0, 2, 0⟩ := by
    have hg01 : g0 * g1 * g0⁻¹ * g1⁻¹ = g0 ^ 4 := by decide
    have h := congrArg α hg01
    simpa [a, b, map_mul, map_inv, map_pow, ha_x0.2] using h
  have hb_x : b.x0 = 0 ∧ b.x1 = 1 ∧ b.x2 = 0 := by
    have hb_ne_000 : ¬(b.x0 = 0 ∧ b.x1 = 0 ∧ b.x2 = 0) := by
      intro h
      exact hb_not_center ((mem_center_iff_x012_zero b).mpr h)
    have hsimp_ab : a * b * a⁻¹ * b⁻¹ =
        (⟨1, a.x1, a.x2, 0, 0⟩ : Witness64) * ⟨b.x0, b.x1, b.x2, 0, 0⟩ *
        (⟨1, a.x1, a.x2, 0, 0⟩ : Witness64)⁻¹ * (⟨b.x0, b.x1, b.x2, 0, 0⟩ : Witness64)⁻¹ := by
      -- simplify z-components of a and b in commutator
      have ha_eq : a = ⟨1, a.x1, a.x2, 0, 0⟩ * ⟨0, 0, 0, a.z0, a.z1⟩ := by
        change a = witnessMul ⟨1, a.x1, a.x2, 0, 0⟩ ⟨0, 0, 0, a.z0, a.z1⟩
        have h0 : ∀ x0 x1 : Fin 2, cocycle0 x0 x1 0 0 0 = 0 := by decide
        have h1 : ∀ x0 x1 x2 : Fin 2, cocycle1 x0 x1 x2 0 = 0 := by decide
        have hz2 : ∀ x : Fin 2, x + 0 = x := by decide
        have hz4l : ∀ x : Fin 4, 0 + x = x := by decide
        have hz4r : ∀ x : Fin 4, x + 0 = x := by decide
        have hz2l : ∀ x : Fin 2, 0 + x = x := by decide
        rcases ha_x0 with ⟨hax0, _⟩
        rcases a with ⟨ax0, ax1, ax2, az0, az1⟩
        simp only at hax0
        subst hax0
        simp only [witnessMul, h0, h1, hz2, hz4l, hz4r, hz2l]
      have hb_eq : b = ⟨b.x0, b.x1, b.x2, 0, 0⟩ * ⟨0, 0, 0, b.z0, b.z1⟩ := by
        change b = witnessMul ⟨b.x0, b.x1, b.x2, 0, 0⟩ ⟨0, 0, 0, b.z0, b.z1⟩
        have h0 : ∀ x0 x1 : Fin 2, cocycle0 x0 x1 0 0 0 = 0 := by decide
        have h1 : ∀ x0 x1 x2 : Fin 2, cocycle1 x0 x1 x2 0 = 0 := by decide
        have hz2 : ∀ x : Fin 2, x + 0 = x := by decide
        have hz4l : ∀ x : Fin 4, 0 + x = x := by decide
        have hz4r : ∀ x : Fin 4, x + 0 = x := by decide
        have hz2l : ∀ x : Fin 2, 0 + x = x := by decide
        cases b
        simp only [witnessMul, h0, h1, hz2, hz4l, hz4r, hz2l]
      have hza : (⟨0, 0, 0, a.z0, a.z1⟩ : Witness64) ∈ Subgroup.center Witness64 :=
        center_of_x012_zero a.z0 a.z1
      have hzb : (⟨0, 0, 0, b.z0, b.z1⟩ : Witness64) ∈ Subgroup.center Witness64 :=
        center_of_x012_zero b.z0 b.z1
      set p0 : Witness64 := ⟨1, a.x1, a.x2, 0, 0⟩
      set zp : Witness64 := ⟨0, 0, 0, a.z0, a.z1⟩
      set q0 : Witness64 := ⟨b.x0, b.x1, b.x2, 0, 0⟩
      set zq : Witness64 := ⟨0, 0, 0, b.z0, b.z1⟩
      have c1 : ∀ g, zp * g = g * zp := fun g => (Subgroup.mem_center_iff.mp hza g).symm
      have c2 : ∀ g, zq * g = g * zq := fun g => (Subgroup.mem_center_iff.mp hzb g).symm
      conv_lhs => rw [ha_eq, hb_eq]
      rw [mul_inv_rev, mul_inv_rev]
      have h1 : p0 * zp * (q0 * zq) = p0 * q0 * (zp * zq) := by
        rw [mul_assoc p0 zp (q0 * zq), ← mul_assoc zp q0 zq, c1 q0, mul_assoc q0 zp zq,
          ← mul_assoc p0 q0]
      have h2 : (zp * zq) * (zp⁻¹ * p0⁻¹) = zq * p0⁻¹ := by
        rw [mul_assoc zp zq, ← mul_assoc zq zp⁻¹, c2 zp⁻¹, mul_assoc zp⁻¹ zq,
          ← mul_assoc zp zp⁻¹, mul_inv_cancel, one_mul]
      have h3 : (p0 * q0) * (zq * p0⁻¹) * (zq⁻¹ * q0⁻¹) = p0 * q0 * p0⁻¹ * q0⁻¹ := by
        rw [c2 p0⁻¹, ← mul_assoc (p0 * q0) p0⁻¹ zq,
          mul_assoc (p0 * q0 * p0⁻¹) zq (zq⁻¹ * q0⁻¹), ← mul_assoc zq zq⁻¹ q0⁻¹,
          mul_inv_cancel, one_mul]
      rw [h1, mul_assoc (p0 * q0 * (zp * zq)) (zp⁻¹ * p0⁻¹) (zq⁻¹ * q0⁻¹)]
      rw [mul_assoc (p0 * q0) (zp * zq) ((zp⁻¹ * p0⁻¹) * (zq⁻¹ * q0⁻¹))]
      rw [← mul_assoc (zp * zq) (zp⁻¹ * p0⁻¹) (zq⁻¹ * q0⁻¹), h2]
      rw [← mul_assoc (p0 * q0) (zq * p0⁻¹) (zq⁻¹ * q0⁻¹)]
      exact h3
    have hab' := hsimp_ab ▸ hab_eq
    have hb2_z1 : b ^ 2 = (⟨b.x0, b.x1, b.x2, b.z0, 0⟩ : Witness64) ^ 2 := by
      rw [sq, sq]
      change witnessMul b b = witnessMul ⟨b.x0, b.x1, b.x2, b.z0, 0⟩ ⟨b.x0, b.x1, b.x2, b.z0, 0⟩
      have hz2 : ∀ d : Fin 2, d + d = 0 := by decide
      cases b
      simp only [witnessMul, hz2]
    rw [hb2_z1] at hb2
    have hsolve : ∀ ax1 ax2 x0 x1 x2 : Fin 2, ∀ z0 : Fin 4,
        (⟨x0, x1, x2, z0, 0⟩ : Witness64) ^ 2 = ⟨0, 0, 0, 2, 0⟩ →
        (⟨1, ax1, ax2, 0, 0⟩ : Witness64) * ⟨x0, x1, x2, 0, 0⟩ *
            (⟨1, ax1, ax2, 0, 0⟩ : Witness64)⁻¹ * (⟨x0, x1, x2, 0, 0⟩ : Witness64)⁻¹ =
            ⟨0, 0, 0, 2, 0⟩ →
        ¬(x0 = 0 ∧ x1 = 0 ∧ x2 = 0) →
        x0 = 0 ∧ x1 = 1 ∧ x2 = 0 := by decide
    exact hsolve a.x1 a.x2 b.x0 b.x1 b.x2 b.z0 hb2 hab' hb_ne_000
  have hac_eq : a * c * a⁻¹ * c⁻¹ = c ^ 2 := by
    have hg02 : g0 * g2 * g0⁻¹ * g2⁻¹ = g2 ^ 2 := by decide
    have h := congrArg α hg02
    simpa [a, c, map_mul, map_inv, map_pow] using h
  have hbc_eq : b * c * b⁻¹ * c⁻¹ = ⟨0, 0, 0, 2, 0⟩ * c ^ 2 := by
    have hg12 : g1 * g2 * g1⁻¹ * g2⁻¹ = g0 ^ 4 * g2 ^ 2 := by decide
    have h := congrArg α hg12
    simpa [a, b, c, map_mul, map_inv, map_pow, ha_x0.2] using h
  have hbc_ne : b * c * b⁻¹ * c⁻¹ ≠ 1 := by
    intro h
    have hg12 : g1 * g2 * g1⁻¹ * g2⁻¹ = 1 :=
      α.injective (by simpa [b, c, map_mul, map_inv] using h)
    revert hg12; decide
  have hsolve_ac : ∀ ax1 ax2 : Fin 2, ∀ az0 : Fin 4, ∀ az1 : Fin 2,
      ∀ bz0 : Fin 4, ∀ bz1 : Fin 2,
      ∀ cx0 cx1 cx2 : Fin 2, ∀ cz0 : Fin 4, ∀ cz1 : Fin 2,
      (⟨1, ax1, ax2, az0, az1⟩ : Witness64) * ⟨0, 1, 0, bz0, bz1⟩ *
          (⟨1, ax1, ax2, az0, az1⟩ : Witness64)⁻¹ * (⟨0, 1, 0, bz0, bz1⟩ : Witness64)⁻¹ =
          ⟨0, 0, 0, 2, 0⟩ →
      (⟨1, ax1, ax2, az0, az1⟩ : Witness64) * ⟨cx0, cx1, cx2, cz0, cz1⟩ *
          (⟨1, ax1, ax2, az0, az1⟩ : Witness64)⁻¹ * (⟨cx0, cx1, cx2, cz0, cz1⟩ : Witness64)⁻¹ =
          (⟨cx0, cx1, cx2, cz0, cz1⟩ : Witness64) ^ 2 →
      (⟨0, 1, 0, bz0, bz1⟩ : Witness64) * ⟨cx0, cx1, cx2, cz0, cz1⟩ *
          (⟨0, 1, 0, bz0, bz1⟩ : Witness64)⁻¹ * (⟨cx0, cx1, cx2, cz0, cz1⟩ : Witness64)⁻¹ =
          ⟨0, 0, 0, 2, 0⟩ * (⟨cx0, cx1, cx2, cz0, cz1⟩ : Witness64) ^ 2 →
      (⟨0, 1, 0, bz0, bz1⟩ : Witness64) * ⟨cx0, cx1, cx2, cz0, cz1⟩ *
          (⟨0, 1, 0, bz0, bz1⟩ : Witness64)⁻¹ * (⟨cx0, cx1, cx2, cz0, cz1⟩ : Witness64)⁻¹ ≠ 1 →
      ax1 = 0 ∧ ax2 = 0 ∧ cx0 = 0 ∧ cx1 = 0 ∧ cx2 = 1 := by
    intro ax1 ax2 az0 az1 bz0 bz1 cx0 cx1 cx2 cz0 cz1 hab hac hbc hbc1
    have hsimp_c : ∀ x0 x1 x2 : Fin 2, ∀ z0 : Fin 4, ∀ z1 : Fin 2,
        ∀ y0 y1 y2 : Fin 2, ∀ w0 : Fin 4, ∀ w1 : Fin 2,
        (⟨x0, x1, x2, z0, z1⟩ : Witness64) * ⟨y0, y1, y2, w0, w1⟩ *
          (⟨x0, x1, x2, z0, z1⟩ : Witness64)⁻¹ * (⟨y0, y1, y2, w0, w1⟩ : Witness64)⁻¹ =
        (⟨x0, x1, x2, 0, 0⟩ : Witness64) * ⟨y0, y1, y2, 0, 0⟩ *
          (⟨x0, x1, x2, 0, 0⟩ : Witness64)⁻¹ * (⟨y0, y1, y2, 0, 0⟩ : Witness64)⁻¹ := by
      intro x0 x1 x2 z0 z1 y0 y1 y2 w0 w1
      have hcomm : ∀ (p q : Witness64),
          (⟨p.x0, p.x1, p.x2, 0, 0⟩ : Witness64) * ⟨q.x0, q.x1, q.x2, 0, 0⟩ *
            (⟨p.x0, p.x1, p.x2, 0, 0⟩ : Witness64)⁻¹ * (⟨q.x0, q.x1, q.x2, 0, 0⟩ : Witness64)⁻¹ =
          p * q * p⁻¹ * q⁻¹ := by
        intro p q
        have hp : p = ⟨p.x0, p.x1, p.x2, 0, 0⟩ * ⟨0, 0, 0, p.z0, p.z1⟩ := by
          change p = witnessMul ⟨p.x0, p.x1, p.x2, 0, 0⟩ ⟨0, 0, 0, p.z0, p.z1⟩
          have h0 : ∀ a b : Fin 2, cocycle0 a b 0 0 0 = 0 := by decide
          have h1 : ∀ a b c : Fin 2, cocycle1 a b c 0 = 0 := by decide
          have hz2 : ∀ a : Fin 2, a + 0 = a := by decide
          have hz4 : ∀ a : Fin 4, 0 + a = a := by decide
          have hz4r : ∀ a : Fin 4, a + 0 = a := by decide
          have hz2l : ∀ a : Fin 2, 0 + a = a := by decide
          rcases p with ⟨px0, px1, px2, pz0, pz1⟩
          simp only [witnessMul, h0, h1, hz2, hz4, hz4r, hz2l]
        have hq : q = ⟨q.x0, q.x1, q.x2, 0, 0⟩ * ⟨0, 0, 0, q.z0, q.z1⟩ := by
          change q = witnessMul ⟨q.x0, q.x1, q.x2, 0, 0⟩ ⟨0, 0, 0, q.z0, q.z1⟩
          have h0 : ∀ a b : Fin 2, cocycle0 a b 0 0 0 = 0 := by decide
          have h1 : ∀ a b c : Fin 2, cocycle1 a b c 0 = 0 := by decide
          have hz2 : ∀ a : Fin 2, a + 0 = a := by decide
          have hz4 : ∀ a : Fin 4, 0 + a = a := by decide
          have hz4r : ∀ a : Fin 4, a + 0 = a := by decide
          have hz2l : ∀ a : Fin 2, 0 + a = a := by decide
          rcases q with ⟨qx0, qx1, qx2, qz0, qz1⟩
          simp only [witnessMul, h0, h1, hz2, hz4, hz4r, hz2l]
        have hzp : (⟨0, 0, 0, p.z0, p.z1⟩ : Witness64) ∈ Subgroup.center Witness64 :=
          center_of_x012_zero p.z0 p.z1
        have hzq : (⟨0, 0, 0, q.z0, q.z1⟩ : Witness64) ∈ Subgroup.center Witness64 :=
          center_of_x012_zero q.z0 q.z1
        conv_rhs => rw [hp, hq]
        set p0 : Witness64 := ⟨p.x0, p.x1, p.x2, 0, 0⟩
        set zp : Witness64 := ⟨0, 0, 0, p.z0, p.z1⟩
        set q0 : Witness64 := ⟨q.x0, q.x1, q.x2, 0, 0⟩
        set zq : Witness64 := ⟨0, 0, 0, q.z0, q.z1⟩
        have hzpi : zp⁻¹ ∈ Subgroup.center Witness64 := Subgroup.inv_mem _ hzp
        have hzqi : zq⁻¹ ∈ Subgroup.center Witness64 := Subgroup.inv_mem _ hzq
        have c1 : ∀ g, zp * g = g * zp := fun g => (Subgroup.mem_center_iff.mp hzp g).symm
        have c2 : ∀ g, zq * g = g * zq := fun g => (Subgroup.mem_center_iff.mp hzq g).symm
        rw [mul_inv_rev, mul_inv_rev]
        have h1 : p0 * zp * (q0 * zq) = p0 * q0 * (zp * zq) := by
          rw [mul_assoc p0 zp (q0 * zq), ← mul_assoc zp q0 zq, c1 q0, mul_assoc q0 zp zq,
            ← mul_assoc p0 q0]
        have h2 : (zp * zq) * (zp⁻¹ * p0⁻¹) = zq * p0⁻¹ := by
          rw [mul_assoc zp zq, ← mul_assoc zq zp⁻¹, c2 zp⁻¹, mul_assoc zp⁻¹ zq,
            ← mul_assoc zp zp⁻¹, mul_inv_cancel, one_mul]
        have h3 : (p0 * q0) * (zq * p0⁻¹) * (zq⁻¹ * q0⁻¹) = p0 * q0 * p0⁻¹ * q0⁻¹ := by
          rw [c2 p0⁻¹, ← mul_assoc (p0 * q0) p0⁻¹ zq,
            mul_assoc (p0 * q0 * p0⁻¹) zq (zq⁻¹ * q0⁻¹), ← mul_assoc zq zq⁻¹ q0⁻¹,
            mul_inv_cancel, one_mul]
        rw [h1, mul_assoc (p0 * q0 * (zp * zq)) (zp⁻¹ * p0⁻¹) (zq⁻¹ * q0⁻¹)]
        rw [mul_assoc (p0 * q0) (zp * zq) ((zp⁻¹ * p0⁻¹) * (zq⁻¹ * q0⁻¹))]
        rw [← mul_assoc (zp * zq) (zp⁻¹ * p0⁻¹) (zq⁻¹ * q0⁻¹), h2]
        rw [← mul_assoc (p0 * q0) (zq * p0⁻¹) (zq⁻¹ * q0⁻¹)]
        exact h3.symm
      exact (hcomm ⟨x0, x1, x2, z0, z1⟩ ⟨y0, y1, y2, w0, w1⟩).symm
    have hab' := hsimp_c 1 ax1 ax2 az0 az1 0 1 0 bz0 bz1 ▸ hab
    have hac' := hsimp_c 1 ax1 ax2 az0 az1 cx0 cx1 cx2 cz0 cz1 ▸ hac
    have hbc' := hsimp_c 0 1 0 bz0 bz1 cx0 cx1 cx2 cz0 cz1 ▸ hbc
    have hbc1' := hsimp_c 0 1 0 bz0 bz1 cx0 cx1 cx2 cz0 cz1 ▸ hbc1
    have hc2_z1 : (⟨cx0, cx1, cx2, cz0, cz1⟩ : Witness64) ^ 2 =
        (⟨cx0, cx1, cx2, cz0, 0⟩ : Witness64) ^ 2 := by
      rw [sq, sq]
      change witnessMul ⟨cx0, cx1, cx2, cz0, cz1⟩ ⟨cx0, cx1, cx2, cz0, cz1⟩ =
        witnessMul ⟨cx0, cx1, cx2, cz0, 0⟩ ⟨cx0, cx1, cx2, cz0, 0⟩
      have hz2 : ∀ d : Fin 2, d + d = 0 := by decide
      simp only [witnessMul, hz2]
    rw [hc2_z1] at hac' hbc'
    have hdec : ∀ ax1 ax2 cx0 cx1 cx2 : Fin 2, ∀ cz0 : Fin 4,
        (⟨1, ax1, ax2, 0, 0⟩ : Witness64) * ⟨0, 1, 0, 0, 0⟩ *
            (⟨1, ax1, ax2, 0, 0⟩ : Witness64)⁻¹ * (⟨0, 1, 0, 0, 0⟩ : Witness64)⁻¹ =
            ⟨0, 0, 0, 2, 0⟩ →
        (⟨1, ax1, ax2, 0, 0⟩ : Witness64) * ⟨cx0, cx1, cx2, 0, 0⟩ *
            (⟨1, ax1, ax2, 0, 0⟩ : Witness64)⁻¹ * (⟨cx0, cx1, cx2, 0, 0⟩ : Witness64)⁻¹ =
            (⟨cx0, cx1, cx2, cz0, 0⟩ : Witness64) ^ 2 →
        (⟨0, 1, 0, 0, 0⟩ : Witness64) * ⟨cx0, cx1, cx2, 0, 0⟩ *
            (⟨0, 1, 0, 0, 0⟩ : Witness64)⁻¹ * (⟨cx0, cx1, cx2, 0, 0⟩ : Witness64)⁻¹ =
            ⟨0, 0, 0, 2, 0⟩ * (⟨cx0, cx1, cx2, cz0, 0⟩ : Witness64) ^ 2 →
        (⟨0, 1, 0, 0, 0⟩ : Witness64) * ⟨cx0, cx1, cx2, 0, 0⟩ *
            (⟨0, 1, 0, 0, 0⟩ : Witness64)⁻¹ * (⟨cx0, cx1, cx2, 0, 0⟩ : Witness64)⁻¹ ≠ 1 →
        ax1 = 0 ∧ ax2 = 0 ∧ cx0 = 0 ∧ cx1 = 0 ∧ cx2 = 1 := by decide
    exact hdec ax1 ax2 cx0 cx1 cx2 cz0 hab' hac' hbc' hbc1'
  rcases ha_x0 with ⟨hax0, _⟩
  rcases hb_x with ⟨hbx0, hbx1, hbx2⟩
  rcases a with ⟨ax0, ax1, ax2, az0, az1⟩
  rcases b with ⟨bx0, bx1, bx2, bz0, bz1⟩
  rcases c with ⟨cx0, cx1, cx2, cz0, cz1⟩
  simp only at hax0 hbx0 hbx1 hbx2
  subst hax0 hbx0 hbx1 hbx2
  have hres := hsolve_ac ax1 ax2 az0 az1 bz0 bz1 cx0 cx1 cx2 cz0 cz1 hab_eq hac_eq hbc_eq hbc_ne
  exact ⟨⟨rfl, hres.1, hres.2.1⟩, ⟨rfl, rfl, rfl⟩, ⟨hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2⟩⟩

private lemma witness_decomp (x : Witness64) :
    ∃ (z0' : Fin 4) (z1' : Fin 2),
      x = g0 ^ x.x0.val * g1 ^ x.x1.val * g2 ^ x.x2.val * ⟨0, 0, 0, z0', z1'⟩ := by
  rcases x with ⟨x0, x1, x2, z0, z1⟩
  revert x0 x1 x2 z0 z1
  decide

private lemma witness_centralAut_top : centralAut Witness64 = ⊤ := by
  rw [eq_top_iff]
  intro α _ x
  rw [mem_center_iff_x012_zero]
  have hgens := witness_aut_on_gens α
  have hx : ∀ x0 x1 x2 : Fin 2, ∀ z0 : Fin 4, ∀ z1 : Fin 2,
      ((α ⟨x0, x1, x2, z0, z1⟩).x0 = x0 ∧
       (α ⟨x0, x1, x2, z0, z1⟩).x1 = x1 ∧
       (α ⟨x0, x1, x2, z0, z1⟩).x2 = x2) := by
    intro x0 x1 x2 z0 z1
    rcases witness_decomp ⟨x0, x1, x2, z0, z1⟩ with ⟨z0', z1', hd⟩
    have hαz : α ⟨0, 0, 0, z0', z1'⟩ ∈ Subgroup.center Witness64 := by
      rw [Subgroup.mem_center_iff]
      intro y
      have hpre := Subgroup.mem_center_iff.mp (center_of_x012_zero z0' z1') (α.symm y)
      have happ := congrArg α hpre
      simpa [map_mul] using happ
    rw [mem_center_iff_x012_zero] at hαz
    have hmul_x : ∀ p q : Witness64,
        (p * q).x0 = p.x0 + q.x0 ∧ (p * q).x1 = p.x1 + q.x1 ∧ (p * q).x2 = p.x2 + q.x2 :=
      fun _ _ => ⟨rfl, rfl, rfl⟩
    have hpow_fin2 : ∀ (p : Witness64) (k : Fin 2),
        (p ^ k.val).x0 = (if k = 0 then 0 else p.x0) ∧
        (p ^ k.val).x1 = (if k = 0 then 0 else p.x1) ∧
        (p ^ k.val).x2 = (if k = 0 then 0 else p.x2) := by
      intro p k
      have hk : k = 0 ∨ k = 1 := by revert k; decide
      rcases hk with rfl | rfl
      · exact ⟨rfl, rfl, rfl⟩
      · simp
    have happ := congrArg α hd
    rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow] at happ
    have h0 := congrArg Witness64.x0 happ
    have h1 := congrArg Witness64.x1 happ
    have h2 := congrArg Witness64.x2 happ
    change _ = ((α g0 ^ x0.val * α g1 ^ x1.val * α g2 ^ x2.val * α ⟨0, 0, 0, z0', z1'⟩).x0) at h0
    change _ = ((α g0 ^ x0.val * α g1 ^ x1.val * α g2 ^ x2.val * α ⟨0, 0, 0, z0', z1'⟩).x1) at h1
    change _ = ((α g0 ^ x0.val * α g1 ^ x1.val * α g2 ^ x2.val * α ⟨0, 0, 0, z0', z1'⟩).x2) at h2
    simp only [(hmul_x _ _).1, (hmul_x _ _).2.1, (hmul_x _ _).2.2,
      (hpow_fin2 _ _).1, (hpow_fin2 _ _).2.1, (hpow_fin2 _ _).2.2,
      hgens.1.1, hgens.1.2.1, hgens.1.2.2,
      hgens.2.1.1, hgens.2.1.2.1, hgens.2.1.2.2,
      hgens.2.2.1, hgens.2.2.2.1, hgens.2.2.2.2,
      hαz.1, hαz.2.1, hαz.2.2] at h0 h1 h2
    have fin1 : ∀ a b c : Fin 2,
        (if a = 0 then (0 : Fin 2) else 1) + (if b = 0 then 0 else 0) +
          (if c = 0 then 0 else 0) + 0 = a := by decide
    have fin2 : ∀ a b c : Fin 2,
        (if a = 0 then (0 : Fin 2) else 0) + (if b = 0 then 0 else 1) +
          (if c = 0 then 0 else 0) + 0 = b := by decide
    have fin3 : ∀ a b c : Fin 2,
        (if a = 0 then (0 : Fin 2) else 0) + (if b = 0 then 0 else 0) +
          (if c = 0 then 0 else 1) + 0 = c := by decide
    exact ⟨h0.trans (fin1 x0 x1 x2), h1.trans (fin2 x0 x1 x2), h2.trans (fin3 x0 x1 x2)⟩
  have hxi := hx x.x0 x.x1 x.x2 x.z0 x.z1
  have hmul_x : ∀ p q : Witness64,
      (p * q).x0 = p.x0 + q.x0 ∧ (p * q).x1 = p.x1 + q.x1 ∧ (p * q).x2 = p.x2 + q.x2 :=
    fun _ _ => ⟨rfl, rfl, rfl⟩
  have hinv_x : ∀ p : Witness64, p⁻¹.x0 = p.x0 ∧ p⁻¹.x1 = p.x1 ∧ p⁻¹.x2 = p.x2 :=
    fun _ => ⟨rfl, rfl, rfl⟩
  have h2 : ∀ a : Fin 2, a + a = 0 := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [(hmul_x _ _).1, (hinv_x _).1, hxi.1, h2]
  · rw [(hmul_x _ _).2.1, (hinv_x _).2.1, hxi.2.1, h2]
  · rw [(hmul_x _ _).2.2, (hinv_x _).2.2, hxi.2.2, h2]

private lemma witness_aut_params (α : MulAut Witness64) :
    ∃ (u0 : Fin 4) (u1 : Fin 2) (r0 : Fin 4) (r1 : Fin 2) (s0 : Fin 4) (s1 : Fin 2),
      2 * r0 = 0 ∧ 2 * s0 = 0 ∧
      α g0 = g0 * ⟨0, 0, 0, u0, u1⟩ ∧
      α g1 = g1 * ⟨0, 0, 0, r0, r1⟩ ∧
      α g2 = g2 * ⟨0, 0, 0, s0, s1⟩ := by
  have htop := witness_centralAut_top
  have hα : α ∈ centralAut Witness64 := htop ▸ Subgroup.mem_top α
  have h0 : α g0 * g0⁻¹ ∈ Subgroup.center Witness64 := hα g0
  have h1 : α g1 * g1⁻¹ ∈ Subgroup.center Witness64 := hα g1
  have h2 : α g2 * g2⁻¹ ∈ Subgroup.center Witness64 := hα g2
  rw [mem_center_iff_x012_zero] at h0 h1 h2
  have hcenter_eq : ∀ w : Witness64, w.x0 = 0 → w.x1 = 0 → w.x2 = 0 →
      w = ⟨0, 0, 0, w.z0, w.z1⟩ := by
    rintro ⟨x0, x1, x2, z0, z1⟩ e0 e1 e2
    simp only at e0 e1 e2
    subst e0 e1 e2
    rfl
  have e0 : α g0 * g0⁻¹ = ⟨0, 0, 0, (α g0 * g0⁻¹).z0, (α g0 * g0⁻¹).z1⟩ :=
    hcenter_eq _ h0.1 h0.2.1 h0.2.2
  have e1 : α g1 * g1⁻¹ = ⟨0, 0, 0, (α g1 * g1⁻¹).z0, (α g1 * g1⁻¹).z1⟩ :=
    hcenter_eq _ h1.1 h1.2.1 h1.2.2
  have e2 : α g2 * g2⁻¹ = ⟨0, 0, 0, (α g2 * g2⁻¹).z0, (α g2 * g2⁻¹).z1⟩ :=
    hcenter_eq _ h2.1 h2.2.1 h2.2.2
  have hg0 : α g0 = g0 * ⟨0, 0, 0, (α g0 * g0⁻¹).z0, (α g0 * g0⁻¹).z1⟩ := by
    have hmul := congrArg (· * g0) e0
    simp only [mul_assoc, inv_mul_cancel, mul_one] at hmul
    exact hmul.trans (Subgroup.mem_center_iff.mp (center_of_x012_zero _ _) g0).symm
  have hg1 : α g1 = g1 * ⟨0, 0, 0, (α g1 * g1⁻¹).z0, (α g1 * g1⁻¹).z1⟩ := by
    have hmul := congrArg (· * g1) e1
    simp only [mul_assoc, inv_mul_cancel, mul_one] at hmul
    exact hmul.trans (Subgroup.mem_center_iff.mp (center_of_x012_zero _ _) g1).symm
  have hg2 : α g2 = g2 * ⟨0, 0, 0, (α g2 * g2⁻¹).z0, (α g2 * g2⁻¹).z1⟩ := by
    have hmul := congrArg (· * g2) e2
    simp only [mul_assoc, inv_mul_cancel, mul_one] at hmul
    exact hmul.trans (Subgroup.mem_center_iff.mp (center_of_x012_zero _ _) g2).symm
  have hpow_g0 : ∀ u0 : Fin 4, ∀ u1 : Fin 2,
      (g0 * ⟨0, 0, 0, u0, u1⟩) ^ 4 = ⟨0, 0, 0, 2, 0⟩ := by decide
  have hpow_g1 : ∀ r0 : Fin 4, ∀ r1 : Fin 2,
      (g1 * ⟨0, 0, 0, r0, r1⟩) ^ 2 = ⟨0, 0, 0, 2 * r0 + 2, 0⟩ := by decide
  have hpow_g2 : ∀ s0 : Fin 4, ∀ s1 : Fin 2,
      (g2 * ⟨0, 0, 0, s0, s1⟩) ^ 2 = ⟨0, 0, 0, 2 * s0, 1⟩ := by decide
  have hr0_2 : 2 * (α g1 * g1⁻¹).z0 = 0 := by
    have hsq1 : (α g1) ^ 2 = (α g0) ^ 4 := by
      have : g1 ^ 2 = g0 ^ 4 := by decide
      have := congrArg α this
      simpa [map_pow] using this
    rw [hg0, hg1, hpow_g0, hpow_g1] at hsq1
    have hsolve : ∀ r0 : Fin 4,
        (⟨0, 0, 0, 2 * r0 + 2, 0⟩ : Witness64) = ⟨0, 0, 0, 2, 0⟩ → 2 * r0 = 0 := by decide
    exact hsolve _ hsq1
  have hs0_2 : 2 * (α g2 * g2⁻¹).z0 = 0 := by
    have hsq2 : (α g2) ^ 2 = α g0 * α g2 * (α g0)⁻¹ * (α g2)⁻¹ := by
      have : g2 ^ 2 = g0 * g2 * g0⁻¹ * g2⁻¹ := by decide
      have := congrArg α this
      simpa [map_mul, map_inv, map_pow] using this
    have hcomm_02 : α g0 * α g2 * (α g0)⁻¹ * (α g2)⁻¹ = ⟨0, 0, 0, 0, 1⟩ := by
      have : g0 * g2 * g0⁻¹ * g2⁻¹ = ⟨0, 0, 0, 0, 1⟩ := by decide
      have hαc := congrArg α this
      have hfix : α ⟨0, 0, 0, 0, 1⟩ = ⟨0, 0, 0, 0, 1⟩ := by
        rw [← this]
        exact centralAut_fix_commutator α hα g0 g2
      simpa [map_mul, map_inv, hfix] using hαc
    rw [hcomm_02] at hsq2
    rw [hg2, hpow_g2] at hsq2
    have hsolve : ∀ s0 : Fin 4,
        (⟨0, 0, 0, 2 * s0, 1⟩ : Witness64) = ⟨0, 0, 0, 0, 1⟩ → 2 * s0 = 0 := by decide
    exact hsolve _ hsq2
  exact ⟨_, _, _, _, _, _, hr0_2, hs0_2, hg0, hg1, hg2⟩

private lemma witness_center_pow_decomp (z0 : Fin 4) (z1 : Fin 2) :
    (⟨0, 0, 0, z0, z1⟩ : Witness64) = g0 ^ (2 * z0.val) * g2 ^ (2 * z1.val) := by
  revert z0 z1
  decide

private lemma witness_aut_abelian (α β : MulAut Witness64) : α * β = β * α := by
  rcases witness_aut_params α with ⟨u0, u1, r0, r1, s0, s1, hr0, hs0, hα0, hα1, hα2⟩
  rcases witness_aut_params β with ⟨v0, v1, p0, p1, q0, q1, hp0, hq0, hβ0, hβ1, hβ2⟩
  have hg0_pow : ∀ x0 : Fin 4, ∀ x1 : Fin 2, ∀ k : Fin 4,
      (g0 * ⟨0, 0, 0, x0, x1⟩) ^ (2 * k.val) = ⟨0, 0, 0, k + 2 * (x0 * k), 0⟩ := by
    decide
  have hg2_pow : ∀ x0 : Fin 4, ∀ x1 : Fin 2, ∀ k : Fin 2,
      2 * x0 = 0 → (g2 * ⟨0, 0, 0, x0, x1⟩) ^ (2 * k.val) = ⟨0, 0, 0, 0, k⟩ := by
    decide
  have hmul_c : ∀ a : Fin 4, ∀ b : Fin 2,
      (⟨0, 0, 0, a, 0⟩ : Witness64) * ⟨0, 0, 0, 0, b⟩ = ⟨0, 0, 0, a, b⟩ := by
    decide
  have hzero_2 : ∀ u0 p0 : Fin 4, 2 * p0 = 0 → p0 + 2 * (u0 * p0) = p0 := by
    decide
  have hcomm_g0 : ∀ u0 v0 : Fin 4, ∀ u1 v1 : Fin 2,
      (g0 * ⟨0, 0, 0, u0, u1⟩) * ⟨0, 0, 0, v0 + 2 * (u0 * v0), v1⟩ =
      (g0 * ⟨0, 0, 0, v0, v1⟩) * ⟨0, 0, 0, u0 + 2 * (v0 * u0), u1⟩ := by
    decide
  have hcomm_g1 : ∀ r0 p0 : Fin 4, ∀ r1 p1 : Fin 2,
      (g1 * ⟨0, 0, 0, r0, r1⟩) * ⟨0, 0, 0, p0, p1⟩ =
      (g1 * ⟨0, 0, 0, p0, p1⟩) * ⟨0, 0, 0, r0, r1⟩ := by
    decide
  have hcomm_g2 : ∀ s0 q0 : Fin 4, ∀ s1 q1 : Fin 2,
      (g2 * ⟨0, 0, 0, s0, s1⟩) * ⟨0, 0, 0, q0, q1⟩ =
      (g2 * ⟨0, 0, 0, q0, q1⟩) * ⟨0, 0, 0, s0, s1⟩ := by
    decide
  have hgen0 : α (β g0) = β (α g0) := by
    have hzα : α ⟨0, 0, 0, v0, v1⟩ = ⟨0, 0, 0, v0 + 2 * (u0 * v0), v1⟩ := by
      conv_lhs => rw [witness_center_pow_decomp v0 v1]
      rw [map_mul, map_pow, map_pow, hα0, hα2,
        hg0_pow u0 u1 v0, hg2_pow s0 s1 v1 hs0, hmul_c]
    have hzβ : β ⟨0, 0, 0, u0, u1⟩ = ⟨0, 0, 0, u0 + 2 * (v0 * u0), u1⟩ := by
      conv_lhs => rw [witness_center_pow_decomp u0 u1]
      rw [map_mul, map_pow, map_pow, hβ0, hβ2,
        hg0_pow v0 v1 u0, hg2_pow q0 q1 u1 hq0, hmul_c]
    rw [hβ0, map_mul, hα0, hzα]
    conv_rhs => rw [map_mul, hβ0, hzβ]
    exact hcomm_g0 u0 v0 u1 v1
  have hgen1 : α (β g1) = β (α g1) := by
    have hzα : α ⟨0, 0, 0, p0, p1⟩ = ⟨0, 0, 0, p0, p1⟩ := by
      conv_lhs => rw [witness_center_pow_decomp p0 p1]
      rw [map_mul, map_pow, map_pow, hα0, hα2,
        hg0_pow u0 u1 p0, hg2_pow s0 s1 p1 hs0, hmul_c, hzero_2 u0 p0 hp0]
    have hzβ : β ⟨0, 0, 0, r0, r1⟩ = ⟨0, 0, 0, r0, r1⟩ := by
      conv_lhs => rw [witness_center_pow_decomp r0 r1]
      rw [map_mul, map_pow, map_pow, hβ0, hβ2,
        hg0_pow v0 v1 r0, hg2_pow q0 q1 r1 hq0, hmul_c, hzero_2 v0 r0 hr0]
    rw [hβ1, map_mul, hα1, hzα]
    conv_rhs => rw [map_mul, hβ1, hzβ]
    exact hcomm_g1 r0 p0 r1 p1
  have hgen2 : α (β g2) = β (α g2) := by
    have hzα : α ⟨0, 0, 0, q0, q1⟩ = ⟨0, 0, 0, q0, q1⟩ := by
      conv_lhs => rw [witness_center_pow_decomp q0 q1]
      rw [map_mul, map_pow, map_pow, hα0, hα2,
        hg0_pow u0 u1 q0, hg2_pow s0 s1 q1 hs0, hmul_c, hzero_2 u0 q0 hq0]
    have hzβ : β ⟨0, 0, 0, s0, s1⟩ = ⟨0, 0, 0, s0, s1⟩ := by
      conv_lhs => rw [witness_center_pow_decomp s0 s1]
      rw [map_mul, map_pow, map_pow, hβ0, hβ2,
        hg0_pow v0 v1 s0, hg2_pow q0 q1 s1 hq0, hmul_c, hzero_2 v0 s0 hs0]
    rw [hβ2, map_mul, hα2, hzα]
    conv_rhs => rw [map_mul, hβ2, hzβ]
    exact hcomm_g2 s0 q0 s1 q1
  ext x
  rcases witness_decomp x with ⟨z0', z1', hd0⟩
  have hd : x = g0 ^ x.x0.val * g1 ^ x.x1.val * g2 ^ x.x2.val *
      (g0 ^ (2 * z0'.val) * g2 ^ (2 * z1'.val)) := by
    rw [← witness_center_pow_decomp z0' z1']
    exact hd0
  conv_lhs => rw [hd]
  conv_rhs => rw [hd]
  simp only [MulAut.mul_apply, map_mul, map_pow, hgen0, hgen1, hgen2]

end OMA.P_mo_229219

theorem OMA.solution : type_of% @OMA.S_mo_229219.main := by
  refine ⟨OMA.P_mo_229219.centralAut_normal,
    OMA.P_mo_229219.centralAut_center_le_commutator,
    OMA.P_mo_229219.abelian_aut_imp_class2, ?_⟩
  refine ⟨⟨OMA.P_mo_229219.g0, OMA.P_mo_229219.g1, by decide⟩,
    OMA.P_mo_229219.witness_commutator_le_center,
    OMA.P_mo_229219.witness_exp_eight,
    OMA.P_mo_229219.witness_centralAut_top,
    OMA.P_mo_229219.witness_aut_abelian,
    ⟨MulAut.conj OMA.P_mo_229219.g0, ?_⟩⟩
  intro h
  have h1 : MulAut.conj OMA.P_mo_229219.g0 OMA.P_mo_229219.g1 = OMA.P_mo_229219.g1 := by
    simp [h]
  have hne : OMA.P_mo_229219.g0 * OMA.P_mo_229219.g1 * OMA.P_mo_229219.g0⁻¹ ≠
      OMA.P_mo_229219.g1 := by decide
  exact hne h1
