import OMAStatements.S_mo_267456

open OMA.S_mo_267456

private lemma bilin_sub_left {R M₁ M₂ M₃ : Type} [CommRing R]
    [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃]
    [Module R M₁] [Module R M₂] [Module R M₃]
    {Φ : M₁ → M₂ → M₃} (hΦ : IsBiLinear (R := R) Φ)
    (u₁ u₂ : M₁) (v : M₂) :
    Φ (u₁ - u₂) v = Φ u₁ v - Φ u₂ v := by
  have hadd := hΦ.1
  have h0 : Φ 0 v = 0 := by
    have h : Φ 0 v + Φ 0 v = Φ 0 v + 0 := by
      rw [← hadd 0 0 v, add_zero, add_zero]
    exact add_left_cancel h
  have hneg : Φ (-u₂) v = -Φ u₂ v := by
    apply eq_neg_of_add_eq_zero_left
    rw [← hadd (-u₂) u₂ v, neg_add_cancel, h0]
  rw [sub_eq_add_neg, sub_eq_add_neg, hadd, hneg]

private lemma bilin_sub_right {R M₁ M₂ M₃ : Type} [CommRing R]
    [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃]
    [Module R M₁] [Module R M₂] [Module R M₃]
    {Φ : M₁ → M₂ → M₃} (hΦ : IsBiLinear (R := R) Φ)
    (u : M₁) (v₁ v₂ : M₂) :
    Φ u (v₁ - v₂) = Φ u v₁ - Φ u v₂ := by
  have hadd := hΦ.2.1
  have h0 : Φ u 0 = 0 := by
    have h : Φ u 0 + Φ u 0 = Φ u 0 + 0 := by
      rw [← hadd u 0 0, add_zero, add_zero]
    exact add_left_cancel h
  have hneg : Φ u (-v₂) = -Φ u v₂ := by
    apply eq_neg_of_add_eq_zero_left
    rw [← hadd u (-v₂) v₂, neg_add_cancel, h0]
  rw [sub_eq_add_neg, sub_eq_add_neg, hadd, hneg]

private lemma four_term_cancel {M : Type} [AddCommGroup M] (a b c d p q : M) :
    ((a + b) + (c + d)) - ((p + c) + (b + q)) = (a - p) + (d - q) := by
  have h1 : (a + b) + (c + d) = (a + d) + (b + c) := by
    rw [add_assoc, ← add_assoc b c d, add_comm (b + c) d, ← add_assoc, add_assoc]
  have h2 : (p + c) + (b + q) = (p + q) + (b + c) := by
    rw [add_assoc, ← add_assoc c b q, add_comm c b, add_comm (b + c) q, ← add_assoc, add_assoc]
  rw [h1, h2, sub_eq_add_neg, neg_add_rev, add_assoc, ← add_assoc (b + c),
    add_neg_cancel, zero_add, ← sub_eq_add_neg]
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add_rev,
    add_comm (-q) (-p), add_assoc, ← add_assoc d (-p) (-q), add_comm d (-p),
    add_assoc (-p) d (-q), ← add_assoc]

private lemma ward_commutator
    {R G O A₁ A₂ A₃ M₁ M₂ M₃ : Type} [CommRing R]
    [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃]
    [Module R M₁] [Module R M₂] [Module R M₃]
    {br : G → G → G} {κ : G → G → R}
    {omul : O → O → O}
    {amul₁ : A₁ → A₁ → A₁} {amul₂ : A₂ → A₂ → A₂}
    {ω₁ : A₁ → A₁ → R} {ω₂ : A₂ → A₂ → R}
    {e₁ : O → A₁} {e₂ : O → A₂} {e_inf : O → A₃}
    {k₁ k₂ : R}
    {ρ₁ : G → A₁ → M₁ → M₁} {ρ₂ : G → A₂ → M₂ → M₂} {ρ₃ : G → A₃ → M₃ → M₃}
    {Y : M₁ → M₂ → M₃}
    (he₁ : IsAlgMulHom omul amul₁ e₁)
    (he₂ : IsAlgMulHom omul amul₂ e₂)
    (hρ₁ : IsAffineAction br κ amul₁ ω₁ k₁ ρ₁)
    (hρ₂ : IsAffineAction br κ amul₂ ω₂ k₂ ρ₂)
    (hρ₃_add : ∀ x : G, ∀ a : A₃, ∀ u v : M₃, ρ₃ x a (u + v) = ρ₃ x a u + ρ₃ x a v)
    (hY : IsBiLinear (R := R) Y)
    (hWard : IsWardEquiv e₁ e₂ e_inf ρ₁ ρ₂ ρ₃ Y)
    (x y : G) (f g : O) (v₁ : M₁) (v₂ : M₂) :
    ρ₃ x (e_inf f) (ρ₃ y (e_inf g) (Y v₁ v₂)) -
      ρ₃ y (e_inf g) (ρ₃ x (e_inf f) (Y v₁ v₂)) =
      ρ₃ (br x y) (e_inf (omul f g)) (Y v₁ v₂) +
        (k₁ * κ x y * ω₁ (e₁ f) (e₁ g) + k₂ * κ x y * ω₂ (e₂ f) (e₂ g)) • Y v₁ v₂ := by
  have hxy : ρ₃ x (e_inf f) (ρ₃ y (e_inf g) (Y v₁ v₂)) =
      (Y (ρ₁ x (e₁ f) (ρ₁ y (e₁ g) v₁)) v₂ + Y (ρ₁ y (e₁ g) v₁) (ρ₂ x (e₂ f) v₂)) +
      (Y (ρ₁ x (e₁ f) v₁) (ρ₂ y (e₂ g) v₂) + Y v₁ (ρ₂ x (e₂ f) (ρ₂ y (e₂ g) v₂))) := by
    rw [hWard y g v₁ v₂, hρ₃_add, hWard x f, hWard x f]
  have hyx : ρ₃ y (e_inf g) (ρ₃ x (e_inf f) (Y v₁ v₂)) =
      (Y (ρ₁ y (e₁ g) (ρ₁ x (e₁ f) v₁)) v₂ + Y (ρ₁ x (e₁ f) v₁) (ρ₂ y (e₂ g) v₂)) +
      (Y (ρ₁ y (e₁ g) v₁) (ρ₂ x (e₂ f) v₂) + Y v₁ (ρ₂ y (e₂ g) (ρ₂ x (e₂ f) v₂))) := by
    rw [hWard x f v₁ v₂, hρ₃_add, hWard y g, hWard y g]
  rw [hxy, hyx, four_term_cancel]
  rw [← bilin_sub_left hY, ← bilin_sub_right hY]
  rw [hρ₁.2 x y (e₁ f) (e₁ g) v₁, hρ₂.2 x y (e₂ f) (e₂ g) v₂]
  rw [hY.1, hY.2.1, hY.2.2.1, hY.2.2.2]
  rw [← he₁ f g, ← he₂ f g]
  rw [hWard (br x y) (omul f g) v₁ v₂, add_smul]
  rw [add_assoc, ← add_assoc ((k₁ * κ x y * ω₁ (e₁ f) (e₁ g)) • Y v₁ v₂),
    add_comm ((k₁ * κ x y * ω₁ (e₁ f) (e₁ g)) • Y v₁ v₂) (Y v₁ (ρ₂ (br x y) (e₂ (omul f g)) v₂)),
    add_assoc (Y v₁ (ρ₂ (br x y) (e₂ (omul f g)) v₂)), ← add_assoc]

private lemma ward_obstruction
    {R G O A₁ A₂ A₃ M₁ M₂ M₃ : Type} [CommRing R]
    [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃]
    [Module R M₁] [Module R M₂] [Module R M₃]
    {br : G → G → G} {κ : G → G → R}
    {omul : O → O → O}
    {amul₁ : A₁ → A₁ → A₁} {amul₂ : A₂ → A₂ → A₂} {amul₃ : A₃ → A₃ → A₃}
    {ω₁ : A₁ → A₁ → R} {ω₂ : A₂ → A₂ → R} {ω_inf : A₃ → A₃ → R}
    {e₁ : O → A₁} {e₂ : O → A₂} {e_inf : O → A₃}
    {k₁ k₂ k₃ : R}
    {ρ₁ : G → A₁ → M₁ → M₁} {ρ₂ : G → A₂ → M₂ → M₂} {ρ₃ : G → A₃ → M₃ → M₃}
    {Y : M₁ → M₂ → M₃}
    (he₁ : IsAlgMulHom omul amul₁ e₁)
    (he₂ : IsAlgMulHom omul amul₂ e₂)
    (he_inf : IsAlgMulHom omul amul₃ e_inf)
    (hρ₁ : IsAffineAction br κ amul₁ ω₁ k₁ ρ₁)
    (hρ₂ : IsAffineAction br κ amul₂ ω₂ k₂ ρ₂)
    (hρ₃ : IsAffineAction br κ amul₃ ω_inf k₃ ρ₃)
    (hY : IsBiLinear (R := R) Y)
    (hWard : IsWardEquiv e₁ e₂ e_inf ρ₁ ρ₂ ρ₃ Y)
    (x y : G) (f g : O) (v₁ : M₁) (v₂ : M₂) :
    (κ x y * (k₃ * ω_inf (e_inf f) (e_inf g) -
      k₁ * ω₁ (e₁ f) (e₁ g) - k₂ * ω₂ (e₂ f) (e₂ g))) • Y v₁ v₂ = 0 := by
  have h1 := ward_commutator he₁ he₂ hρ₁ hρ₂ hρ₃.1 hY hWard x y f g v₁ v₂
  have h2 := hρ₃.2 x y (e_inf f) (e_inf g) (Y v₁ v₂)
  rw [← he_inf f g] at h2
  have h3 : (k₃ * κ x y * ω_inf (e_inf f) (e_inf g)) • Y v₁ v₂ =
      (k₁ * κ x y * ω₁ (e₁ f) (e₁ g) + k₂ * κ x y * ω₂ (e₂ f) (e₂ g)) • Y v₁ v₂ :=
    add_left_cancel (h2.symm.trans h1)
  have h4 : ((k₃ * κ x y * ω_inf (e_inf f) (e_inf g)) -
      (k₁ * κ x y * ω₁ (e₁ f) (e₁ g) + k₂ * κ x y * ω₂ (e₂ f) (e₂ g))) • Y v₁ v₂ = 0 := by
    rw [sub_smul, h3, sub_self]
  have hsc : κ x y * (k₃ * ω_inf (e_inf f) (e_inf g) -
      k₁ * ω₁ (e₁ f) (e₁ g) - k₂ * ω₂ (e₂ f) (e₂ g)) =
      (k₃ * κ x y * ω_inf (e_inf f) (e_inf g)) -
      (k₁ * κ x y * ω₁ (e₁ f) (e₁ g) + k₂ * κ x y * ω₂ (e₂ f) (e₂ g)) := by
    rw [mul_sub, mul_sub, sub_sub]
    have ha : κ x y * (k₃ * ω_inf (e_inf f) (e_inf g)) = k₃ * κ x y * ω_inf (e_inf f) (e_inf g) := by
      rw [← mul_assoc, mul_comm (κ x y) k₃]
    have hb : κ x y * (k₁ * ω₁ (e₁ f) (e₁ g)) = k₁ * κ x y * ω₁ (e₁ f) (e₁ g) := by
      rw [← mul_assoc, mul_comm (κ x y) k₁]
    have hc : κ x y * (k₂ * ω₂ (e₂ f) (e₂ g)) = k₂ * κ x y * ω₂ (e₂ f) (e₂ g) := by
      rw [← mul_assoc, mul_comm (κ x y) k₂]
    rw [ha, hb, hc]
  rw [hsc]
  exact h4

private lemma sub_eq_zero_imp_eq {R : Type} [CommRing R] {a b : R} (h : a - b = 0) : a = b := by
  have h1 : a - b + b = 0 + b := congrArg (· + b) h
  rw [sub_add_cancel, zero_add] at h1
  exact h1

theorem OMA.solution : type_of% @OMA.S_mo_267456.main := by
  intro R G _ br κ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  -- (1) Ordinary tensor product: central extension parameter is additive
  · intro A M₁ M₂ M₃ _ _ _ _ _ _ amul ω k₁ k₂ k₃ ρ₁ ρ₂ ρ₃ Φ hρ₁ hρ₂ hρ₃ hΦ hDiag
    have hobs : ∀ x y : G, ∀ a b : A, ∀ v₁ : M₁, ∀ v₂ : M₂,
        ((k₃ - (k₁ + k₂)) * κ x y * ω a b) • Φ v₁ v₂ = 0 := by
      intro x y a b v₁ v₂
      have hid : IsAlgMulHom amul amul (id : A → A) := fun _ _ => rfl
      have hw := ward_obstruction hid hid hid hρ₁ hρ₂ hρ₃ hΦ hDiag x y a b v₁ v₂
      have hsc : (k₃ - (k₁ + k₂)) * κ x y * ω a b =
          κ x y * (k₃ * ω a b - k₁ * ω a b - k₂ * ω a b) := by
        rw [sub_sub, ← add_mul, ← sub_mul, mul_comm (k₃ - (k₁ + k₂)) (κ x y), mul_assoc]
      rw [hsc]
      exact hw
    refine ⟨hobs, ?_⟩
    intro x y a b v₁ v₂ hunit hfaith
    have h0 := hobs x y a b v₁ v₂
    rw [mul_assoc, hunit, mul_one] at h0
    exact sub_eq_zero_imp_eq (hfaith (k₃ - (k₁ + k₂)) h0)
  -- (2) Ordinary tensor product: diagonal action realizes level `k₁ + k₂` on pure tensors
  · intro A M₁ M₂ M₃ _ _ _ _ _ _ amul ω k₁ k₂ ρ₁ ρ₂ ρ₃ Φ hρ₁ hρ₂ hρ₃_add hΦ hDiag x y a b v₁ v₂
    have hid : IsAlgMulHom amul amul (id : A → A) := fun _ _ => rfl
    have hw := ward_commutator hid hid hρ₁ hρ₂ hρ₃_add hΦ hDiag x y a b v₁ v₂
    have hsc : k₁ * κ x y * ω a b + k₂ * κ x y * ω a b = (k₁ + k₂) * κ x y * ω a b := by
      rw [add_mul, add_mul]
    dsimp only [id] at hw
    rw [hsc] at hw
    exact hw
  -- (3) Fusion product: exact 3-point central extension obstruction identity
  · intro O A₁ A₂ A₃ M₁ M₂ M₃ _ _ _ _ _ _ omul amul₁ amul₂ amul₃ ω₁ ω₂ ω_inf e₁ e₂ e_inf
      k₁ k₂ k₃ ρ₁ ρ₂ ρ₃ Y he₁ he₂ he_inf hρ₁ hρ₂ hρ₃ hY hWard x y f g v₁ v₂
    exact ward_obstruction he₁ he₂ he_inf hρ₁ hρ₂ hρ₃ hY hWard x y f g v₁ v₂
  -- (4) Fusion product: 3-point Ward equivariance forces equal levels `k₁ = k₂ = k₃`
  · intro O A₁ A₂ A₃ M₁ M₂ M₃ _ _ _ _ _ _ omul amul₁ amul₂ amul₃ ω₁ ω₂ ω_inf e₁ e₂ e_inf
      k₁ k₂ k₃ ρ₁ ρ₂ ρ₃ Y he₁ he₂ he_inf hρ₁ hρ₂ hρ₃ hY hWard hA hB hκ hv
    rcases hA with ⟨fA, gA, hA1, hA2, hA3⟩
    rcases hB with ⟨fB, gB, hB1, hB2, hB3⟩
    rcases hκ with ⟨x, y, hxy⟩
    rcases hv with ⟨v₁, v₂, hfaith⟩
    have h13 : k₃ = k₁ := by
      have h0 := ward_obstruction he₁ he₂ he_inf hρ₁ hρ₂ hρ₃ hY hWard x y fA gA v₁ v₂
      rw [hxy, hA1, hA2, hA3, mul_one, mul_one, mul_zero, sub_zero, one_mul] at h0
      exact sub_eq_zero_imp_eq (hfaith (k₃ - k₁) h0)
    have h23 : k₃ = k₂ := by
      have h0 := ward_obstruction he₁ he₂ he_inf hρ₁ hρ₂ hρ₃ hY hWard x y fB gB v₁ v₂
      rw [hxy, hB1, hB2, hB3, mul_one, mul_zero, mul_one, sub_zero, one_mul] at h0
      exact sub_eq_zero_imp_eq (hfaith (k₃ - k₂) h0)
    exact ⟨h13.symm, h23.symm, h13.symm.trans h23⟩
  -- (5) Fusion product: residue theorem guarantees vanishing obstruction at equal level `k`
  · intro O A₁ A₂ A₃ e₁ e₂ e_inf ω₁ ω₂ ω_inf k hres x y f g
    rw [hres f g, mul_add, add_sub_cancel_left, sub_self, mul_zero]
  -- (6) Direct level contrast for two level-`k` modules
  · intro A O A₁ A₂ A₃ M₁ M₂ M_ten M_fus _ _ _ _ _ _ _ _ amul ω omul amul₁ amul₂ amul₃
      ω₁ ω₂ ω_inf e₁ e₂ e_inf k k_ten k_fus ρ₁ ρ₂ ρ_ten σ₁ σ₂ σ_fus Φ Y
      hρ₁ hρ₂ hρ_ten hΦ hDiag hunit_ten hv_ten
      he₁ he₂ he_inf hσ₁ hσ₂ hσ_fus hY hWard hA hκ hv_fus
    rcases hunit_ten with ⟨x₁, y₁, a₁, b₁, hab⟩
    rcases hv_ten with ⟨v₁, v₂, hfaith_ten⟩
    rcases hA with ⟨fA, gA, hA1, hA2, hA3⟩
    rcases hκ with ⟨x₂, y₂, hxy⟩
    rcases hv_fus with ⟨w₁, w₂, hfaith_fus⟩
    have hten : k_ten = k + k := by
      have hid : IsAlgMulHom amul amul (id : A → A) := fun _ _ => rfl
      have hw := ward_obstruction hid hid hid hρ₁ hρ₂ hρ_ten hΦ hDiag x₁ y₁ a₁ b₁ v₁ v₂
      have hsc : (k_ten - (k + k)) * (κ x₁ y₁ * ω a₁ b₁) =
          κ x₁ y₁ * (k_ten * ω a₁ b₁ - k * ω a₁ b₁ - k * ω a₁ b₁) := by
        rw [sub_sub, ← add_mul, ← sub_mul, ← mul_assoc, mul_comm (k_ten - (k + k)) (κ x₁ y₁),
          mul_assoc]
      dsimp only [id] at hw
      rw [← hsc, hab, mul_one] at hw
      exact sub_eq_zero_imp_eq (hfaith_ten (k_ten - (k + k)) hw)
    have hfus : k_fus = k := by
      have hw := ward_obstruction he₁ he₂ he_inf hσ₁ hσ₂ hσ_fus hY hWard x₂ y₂ fA gA w₁ w₂
      rw [hxy, hA1, hA2, hA3, mul_one, mul_one, mul_zero, sub_zero, one_mul] at hw
      exact sub_eq_zero_imp_eq (hfaith_fus (k_fus - k) hw)
    have hdiff : k_ten - k_fus = k := by
      rw [hten, hfus, add_sub_cancel_right]
    refine ⟨hten, hfus, hdiff, ?_⟩
    constructor
    · intro heq
      rw [heq, sub_self] at hdiff
      exact hdiff.symm
    · intro hk0
      rw [hten, hfus, hk0, add_zero]
