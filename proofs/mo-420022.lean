import OMAStatements.S_mo_420022

open OMA.S_mo_420022

/-! ### Part 1: Exact cohomology rank-nullity identity -/

private lemma finrank_cohom {k A B C : Type} [Field k]
    [AddCommGroup A] [Module k A] [FiniteDimensional k A]
    [AddCommGroup B] [Module k B] [FiniteDimensional k B]
    [AddCommGroup C] [Module k C] [FiniteDimensional k C]
    (f : A →ₗ[k] B) (g : B →ₗ[k] C) (hgf : g.comp f = 0) :
    Module.finrank k (Cohom f g) + Module.finrank k (LinearMap.range f) +
      Module.finrank k (LinearMap.range g) = Module.finrank k B := by
  have hle : LinearMap.range f ≤ LinearMap.ker g := by
    rintro x ⟨a, rfl⟩
    rw [LinearMap.mem_ker]
    exact congrArg (fun φ : A →ₗ[k] C => φ a) hgf
  let e : (LinearMap.range f).comap (LinearMap.ker g).subtype ≃ₗ[k] LinearMap.range f :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun y => ⟨⟨y.1, hle y.2⟩, y.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hq : Module.finrank k (Cohom f g) +
      Module.finrank k ((LinearMap.range f).comap (LinearMap.ker g).subtype) =
      Module.finrank k (LinearMap.ker g) :=
    Submodule.finrank_quotient_add_finrank ((LinearMap.range f).comap (LinearMap.ker g).subtype)
  have he : Module.finrank k ((LinearMap.range f).comap (LinearMap.ker g).subtype) =
      Module.finrank k (LinearMap.range f) :=
    LinearEquiv.finrank_eq e
  have hrk : Module.finrank k (LinearMap.range g) + Module.finrank k (LinearMap.ker g) =
      Module.finrank k B :=
    LinearMap.finrank_range_add_finrank_ker g
  omega

private lemma linearMap_eq_zero_of_finrank_range_eq_zero {k A B : Type} [Field k]
    [AddCommGroup A] [Module k A] [FiniteDimensional k A]
    [AddCommGroup B] [Module k B] [FiniteDimensional k B]
    (f : A →ₗ[k] B) (hr : Module.finrank k (LinearMap.range f) = 0) : f = 0 :=
  LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hr)

private lemma finrank_range_eq_zero_of_eq_zero {k A B : Type} [Field k]
    [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    (f : A →ₗ[k] B) (hf : f = 0) : Module.finrank k (LinearMap.range f) = 0 := by
  rw [hf, LinearMap.range_zero]
  exact Submodule.finrank_eq_zero.mpr rfl

/-! ### Part 2: Pure arithmetic core of Noether–Signature + Frölicher inequalities -/

private lemma surface_arith_core
    (h10 h01 h20 h11 h02 r1 r2 b1 b2 b_pos b_neg : ℕ) (c1_sq c2 : ℤ)
    (hs02 : h02 = h20)
    (hb1_eq : b1 + r1 + r2 = h10 + h01)
    (hb2_eq : b2 + 2 * r1 + 2 * r2 = h20 + h11 + h02)
    (hpluri : 2 * h10 ≤ b1)
    (hb2_split : b2 = b_pos + b_neg)
    (hc2_eq : c2 = 2 - 2 * (b1 : ℤ) + (b2 : ℤ))
    (hnoether : 12 * (1 - (h01 : ℤ) + (h02 : ℤ)) = c1_sq + c2)
    (hsig : 3 * ((b_pos : ℤ) - (b_neg : ℤ)) = c1_sq - 2 * c2)
    (hbpos_ge : 2 * h20 ≤ b_pos) :
    r1 = 0 ∧ r2 = 0 ∧
    b1 = h10 + h01 ∧
    b2 = h20 + h11 + h02 ∧
    ((h01 = h10 ∧ b1 = 2 * h10 ∧ b_pos = 2 * h20 + 1) ∨
     (h01 = h10 + 1 ∧ b1 = 2 * h10 + 1 ∧ b_pos = 2 * h20)) := by
  have hbpos_eq : (b_pos : ℤ) = 2 * (h20 : ℤ) + (b1 : ℤ) - 2 * (h01 : ℤ) + 1 := by omega
  have hlow : 2 * h01 ≤ b1 + 1 := by omega
  have hr_zero : r1 = 0 ∧ r2 = 0 := by omega
  refine ⟨hr_zero.1, hr_zero.2, by omega, by omega, ?_⟩
  omega

/-! ### Part 3: E₁-degeneration of the Frölicher spectral sequence of a compact complex surface -/

private lemma surface_frolicher_degeneration {k : Type} [Field k]
    (E1 : Fin 3 → Fin 3 → Type)
    [∀ p q, AddCommGroup (E1 p q)]
    [∀ p q, Module k (E1 p q)]
    [∀ p q, FiniteDimensional k (E1 p q)]
    (d1_00 : E1 0 0 →ₗ[k] E1 1 0) (d1_10 : E1 1 0 →ₗ[k] E1 2 0)
    (d1_01 : E1 0 1 →ₗ[k] E1 1 1) (d1_11 : E1 1 1 →ₗ[k] E1 2 1)
    (d1_02 : E1 0 2 →ₗ[k] E1 1 2) (d1_12 : E1 1 2 →ₗ[k] E1 2 2)
    (d2_01 : LinearMap.ker d1_01 →ₗ[k] (E1 2 0 ⧸ LinearMap.range d1_10))
    (d2_02 : LinearMap.ker d1_02 →ₗ[k] (E1 2 1 ⧸ LinearMap.range d1_11))
    (b_pos b_neg : ℕ) (c1_sq c2 : ℤ)
    (hc0 : d1_10.comp d1_00 = 0)
    (hc1 : d1_11.comp d1_01 = 0)
    (hc2 : d1_12.comp d1_02 = 0)
    (hh00 : Module.finrank k (E1 0 0) = 1)
    (hd1_00 : d1_00 = 0) (hd1_10 : d1_10 = 0)
    (hserre : ∀ p q : Fin 3, Module.finrank k (E1 p q) = Module.finrank k (E1 (2 - p) (2 - q)))
    (hd1_02 : d1_02 = 0) (hd1_12 : d1_12 = 0)
    (hr_d1 : Module.finrank k (LinearMap.range d1_11) = Module.finrank k (LinearMap.range d1_01))
    (hr_d2 : Module.finrank k (LinearMap.range d2_02) = Module.finrank k (LinearMap.range d2_01))
    (hpluri : 2 * Module.finrank k (E1 1 0) ≤
      Module.finrank k (Cohom d1_00 d1_10) + Module.finrank k (LinearMap.ker d2_01))
    (hb2_split :
      Module.finrank k ((E1 2 0 ⧸ LinearMap.range d1_10) ⧸ LinearMap.range d2_01) +
        Module.finrank k (Cohom d1_01 d1_11) + Module.finrank k (LinearMap.ker d2_02) =
      b_pos + b_neg)
    (hc2_eq : c2 = 2 -
      2 * ((Module.finrank k (Cohom d1_00 d1_10) + Module.finrank k (LinearMap.ker d2_01) : ℕ) : ℤ) +
      ((Module.finrank k ((E1 2 0 ⧸ LinearMap.range d1_10) ⧸ LinearMap.range d2_01) +
        Module.finrank k (Cohom d1_01 d1_11) + Module.finrank k (LinearMap.ker d2_02) : ℕ) : ℤ))
    (hnoether : 12 * (1 - (Module.finrank k (E1 0 1) : ℤ) + (Module.finrank k (E1 0 2) : ℤ)) =
      c1_sq + c2)
    (hsig : 3 * ((b_pos : ℤ) - (b_neg : ℤ)) = c1_sq - 2 * c2)
    (hbpos_ge : 2 * Module.finrank k (E1 2 0) ≤ b_pos) :
    d1_01 = 0 ∧
    d1_11 = 0 ∧
    d2_01 = 0 ∧
    d2_02 = 0 ∧
    Module.finrank k (LinearMap.ker d1_00) = 1 ∧
    Module.finrank k (Cohom d1_00 d1_10) + Module.finrank k (LinearMap.ker d2_01) =
      Module.finrank k (E1 1 0) + Module.finrank k (E1 0 1) ∧
    Module.finrank k ((E1 2 0 ⧸ LinearMap.range d1_10) ⧸ LinearMap.range d2_01) +
        Module.finrank k (Cohom d1_01 d1_11) + Module.finrank k (LinearMap.ker d2_02) =
      Module.finrank k (E1 2 0) + Module.finrank k (E1 1 1) + Module.finrank k (E1 0 2) ∧
    Module.finrank k ((E1 2 1 ⧸ LinearMap.range d1_11) ⧸ LinearMap.range d2_02) +
        Module.finrank k (Cohom d1_02 d1_12) =
      Module.finrank k (Cohom d1_00 d1_10) + Module.finrank k (LinearMap.ker d2_01) ∧
    Module.finrank k (E1 2 2 ⧸ LinearMap.range d1_12) = 1 ∧
    ((Module.finrank k (E1 0 1) = Module.finrank k (E1 1 0) ∧
        Module.finrank k (Cohom d1_00 d1_10) + Module.finrank k (LinearMap.ker d2_01) =
          2 * Module.finrank k (E1 1 0) ∧
        b_pos = 2 * Module.finrank k (E1 2 0) + 1) ∨
     (Module.finrank k (E1 0 1) = Module.finrank k (E1 1 0) + 1 ∧
        Module.finrank k (Cohom d1_00 d1_10) + Module.finrank k (LinearMap.ker d2_01) =
          2 * Module.finrank k (E1 1 0) + 1 ∧
        b_pos = 2 * Module.finrank k (E1 2 0))) := by
  have hr00 : Module.finrank k (LinearMap.range d1_00) = 0 :=
    finrank_range_eq_zero_of_eq_zero d1_00 hd1_00
  have hr10 : Module.finrank k (LinearMap.range d1_10) = 0 :=
    finrank_range_eq_zero_of_eq_zero d1_10 hd1_10
  have hr02 : Module.finrank k (LinearMap.range d1_02) = 0 :=
    finrank_range_eq_zero_of_eq_zero d1_02 hd1_02
  have hr12 : Module.finrank k (LinearMap.range d1_12) = 0 :=
    finrank_range_eq_zero_of_eq_zero d1_12 hd1_12
  -- Spectral-sequence rank-nullity relations
  have hb0_eq : Module.finrank k (LinearMap.ker d1_00) = 1 := by
    have hk00 := LinearMap.finrank_range_add_finrank_ker d1_00
    omega
  have hb1_eq :
      (Module.finrank k (Cohom d1_00 d1_10) + Module.finrank k (LinearMap.ker d2_01)) +
        Module.finrank k (LinearMap.range d1_01) + Module.finrank k (LinearMap.range d2_01) =
      Module.finrank k (E1 1 0) + Module.finrank k (E1 0 1) := by
    have hc10 := finrank_cohom d1_00 d1_10 hc0
    have hk01 := LinearMap.finrank_range_add_finrank_ker d1_01
    have hk2_01 := LinearMap.finrank_range_add_finrank_ker d2_01
    omega
  have hb2_eq :
      (Module.finrank k ((E1 2 0 ⧸ LinearMap.range d1_10) ⧸ LinearMap.range d2_01) +
          Module.finrank k (Cohom d1_01 d1_11) + Module.finrank k (LinearMap.ker d2_02)) +
        2 * Module.finrank k (LinearMap.range d1_01) +
        2 * Module.finrank k (LinearMap.range d2_01) =
      Module.finrank k (E1 2 0) + Module.finrank k (E1 1 1) + Module.finrank k (E1 0 2) := by
    have hq20 := Submodule.finrank_quotient_add_finrank (LinearMap.range d1_10)
    have hq20' := Submodule.finrank_quotient_add_finrank (LinearMap.range d2_01)
    have hc11 := finrank_cohom d1_01 d1_11 hc1
    have hk02 := LinearMap.finrank_range_add_finrank_ker d1_02
    have hk2_02 := LinearMap.finrank_range_add_finrank_ker d2_02
    omega
  have hb3_eq :
      Module.finrank k ((E1 2 1 ⧸ LinearMap.range d1_11) ⧸ LinearMap.range d2_02) +
          Module.finrank k (Cohom d1_02 d1_12) =
        Module.finrank k (Cohom d1_00 d1_10) + Module.finrank k (LinearMap.ker d2_01) := by
    have hq21 := Submodule.finrank_quotient_add_finrank (LinearMap.range d1_11)
    have hq21' := Submodule.finrank_quotient_add_finrank (LinearMap.range d2_02)
    have hc12 := finrank_cohom d1_02 d1_12 hc2
    have hs01 : Module.finrank k (E1 0 1) = Module.finrank k (E1 2 1) := hserre 0 1
    have hs10 : Module.finrank k (E1 1 0) = Module.finrank k (E1 1 2) := hserre 1 0
    omega
  have hb4_eq : Module.finrank k (E1 2 2 ⧸ LinearMap.range d1_12) = 1 := by
    have hq22 := Submodule.finrank_quotient_add_finrank (LinearMap.range d1_12)
    have hs00 : Module.finrank k (E1 0 0) = Module.finrank k (E1 2 2) := hserre 0 0
    omega
  -- Apply pure arithmetic core
  have hcore := surface_arith_core
    (Module.finrank k (E1 1 0)) (Module.finrank k (E1 0 1))
    (Module.finrank k (E1 2 0)) (Module.finrank k (E1 1 1)) (Module.finrank k (E1 0 2))
    (Module.finrank k (LinearMap.range d1_01)) (Module.finrank k (LinearMap.range d2_01))
    (Module.finrank k (Cohom d1_00 d1_10) + Module.finrank k (LinearMap.ker d2_01))
    (Module.finrank k ((E1 2 0 ⧸ LinearMap.range d1_10) ⧸ LinearMap.range d2_01) +
      Module.finrank k (Cohom d1_01 d1_11) + Module.finrank k (LinearMap.ker d2_02))
    b_pos b_neg c1_sq c2
    (hserre 0 2) hb1_eq hb2_eq hpluri hb2_split hc2_eq hnoether hsig hbpos_ge
  rcases hcore with ⟨hr1_zero, hr2_zero, hb1_fin, hb2_fin, hdich⟩
  exact ⟨
    linearMap_eq_zero_of_finrank_range_eq_zero d1_01 hr1_zero,
    linearMap_eq_zero_of_finrank_range_eq_zero d1_11 (hr_d1.trans hr1_zero),
    linearMap_eq_zero_of_finrank_range_eq_zero d2_01 hr2_zero,
    linearMap_eq_zero_of_finrank_range_eq_zero d2_02 (hr_d2.trans hr2_zero),
    hb0_eq, hb1_fin, hb2_fin, hb3_eq, hb4_eq, hdich⟩

theorem OMA.solution : type_of% @OMA.S_mo_420022.main := by
  refine ⟨?_, ?_⟩
  · intro k A B C _ _ _ _ _ _ _ _ _ _ f g hgf
    exact finrank_cohom f g hgf
  · intro k _ E1 _ _ _ d1_00 d1_10 d1_01 d1_11 d1_02 d1_12 d2_01 d2_02
      b_pos b_neg c1_sq c2 hc0 hc1 hc2 hh00 hd1_00 hd1_10 hserre hd1_02 hd1_12
      hr_d1 hr_d2 b0 b1 b2 b3 b4 hpluri hb2_split hc2_eq hnoether hsig hbpos_ge
    exact surface_frolicher_degeneration E1 d1_00 d1_10 d1_01 d1_11 d1_02 d1_12
      d2_01 d2_02 b_pos b_neg c1_sq c2 hc0 hc1 hc2 hh00 hd1_00 hd1_10 hserre
      hd1_02 hd1_12 hr_d1 hr_d2 hpluri hb2_split hc2_eq hnoether hsig hbpos_ge
