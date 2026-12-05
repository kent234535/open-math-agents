import OMAStatements.S_mo_405534

/-!
# Proof of MathOverflow 405534

We prove both parts of `OMA.S_mo_405534.main`:

1. For any surjective continuous homomorphism `q : G →* H` from a connected topological group `G`
   whose kernel has the discrete topology, `g ∈ Subgroup.center G ↔ q g ∈ Subgroup.center H`
   (the commutator map `x ↦ x * g * x⁻¹ * g⁻¹` lands in the discrete kernel `q.ker` and is
   therefore constant at `1`), giving the induced isomorphism
   `(G ⧸ Subgroup.center G) ≃* (H ⧸ Subgroup.center H)`.
2. The quotient map `(↑) : ℝ → AddCircle (1 : ℝ)` is a covering map via `AddCircle.isCoveringMap_coe`,
   whereas `(ℝ ≃ₜ+ ℝ)` cannot admit a multiplicative bijection onto
   `(AddCircle (1 : ℝ) ≃ₜ+ AddCircle (1 : ℝ))`: every continuous additive automorphism of
   `AddCircle (1 : ℝ)` acts on dyadic rationals as `y ↦ m • y`, hence everywhere by continuity,
   with `m ∈ {1, -1}` by injectivity, so it squares to `id`, unlike `x ↦ 2 * x` on `ℝ`.
-/

namespace OMA.P_mo_405534

private lemma part1
    {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] [ConnectedSpace G] (q : G →* H)
    [DiscreteTopology (MonoidHom.ker q)] (hq_surj : Function.Surjective q)
    (_hq_cont : Continuous q) :
    ∃ e : (G ⧸ Subgroup.center G) ≃* (H ⧸ Subgroup.center H),
      ∀ g, e (QuotientGroup.mk g) = QuotientGroup.mk (q g) := by
  have hmem : ∀ g : G, g ∈ Subgroup.center G ↔ q g ∈ Subgroup.center H := by
    intro g
    constructor
    · intro hg
      rw [Subgroup.mem_center_iff] at hg ⊢
      intro h
      obtain ⟨x, rfl⟩ := hq_surj h
      rw [← map_mul, hg x, map_mul]
    · intro hqg
      rw [Subgroup.mem_center_iff] at hqg ⊢
      intro x
      let φ : G → q.ker := fun y =>
        ⟨y * g * y⁻¹ * g⁻¹, by
          rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv]
          have hc : q y * q g = q g * q y := hqg (q y)
          rw [hc]
          group⟩
      have hφ_cont : Continuous φ :=
        Continuous.subtype_mk
          (((continuous_id.mul continuous_const).mul continuous_inv).mul continuous_const) _
      let S : Set G := φ ⁻¹' {φ 1}
      have hS_open : IsOpen S := (isOpen_discrete {φ 1}).preimage hφ_cont
      have hS_closed : IsClosed S := (isClosed_discrete {φ 1}).preimage hφ_cont
      have hS_univ : S = Set.univ := by
        rcases isClopen_iff.mp ⟨hS_closed, hS_open⟩ with h0 | h1
        · exfalso
          have h1S : (1 : G) ∈ S := rfl
          rw [h0] at h1S
          exact h1S
        · exact h1
      have hxS : x ∈ S := by rw [hS_univ]; trivial
      have hval : x * g * x⁻¹ * g⁻¹ = 1 * g * 1⁻¹ * g⁻¹ := congrArg Subtype.val hxS
      have h1 : x * g * x⁻¹ * g⁻¹ = 1 := by
        rw [hval]
        group
      calc x * g = (x * g * x⁻¹ * g⁻¹) * (g * x) := by group
        _ = 1 * (g * x) := by rw [h1]
        _ = g * x := one_mul _
  let f : G →* (H ⧸ Subgroup.center H) := (QuotientGroup.mk' (Subgroup.center H)).comp q
  have hle : Subgroup.center G ≤ f.ker := by
    intro g hg
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff]
    exact (hmem g).mp hg
  let φ : (G ⧸ Subgroup.center G) →* (H ⧸ Subgroup.center H) :=
    QuotientGroup.lift (Subgroup.center G) f hle
  have hφ_mk : ∀ g, φ (QuotientGroup.mk g) = QuotientGroup.mk (q g) := fun g => rfl
  have hbij : Function.Bijective φ := by
    constructor
    · rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      intro x hx
      refine QuotientGroup.induction_on x (fun g hg => ?_) hx
      rw [MonoidHom.mem_ker, hφ_mk, QuotientGroup.eq_one_iff] at hg
      rw [Subgroup.mem_bot, QuotientGroup.eq_one_iff]
      exact (hmem g).mpr hg
    · intro y
      refine QuotientGroup.induction_on y (fun h => ?_)
      obtain ⟨g, rfl⟩ := hq_surj h
      exact ⟨QuotientGroup.mk g, hφ_mk g⟩
  exact ⟨MulEquiv.ofBijective φ hbij, hφ_mk⟩

private lemma addCircle_coe_eq_iff (x y : ℝ) :
    ((x : AddCircle (1 : ℝ)) = (y : AddCircle (1 : ℝ))) ↔ ∃ k : ℤ, (k : ℝ) = x - y := by
  rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, AddCircle.coe_eq_zero_iff]
  constructor <;> rintro ⟨k, hk⟩ <;> exact ⟨k, by simpa using hk⟩

private lemma addCircle_aut_involution (ψ : AddCircle (1 : ℝ) ≃ₜ+ AddCircle (1 : ℝ)) :
    ψ.trans ψ = ContinuousAddEquiv.refl (AddCircle (1 : ℝ)) := by
  let coeAC : ℝ → AddCircle (1 : ℝ) := (↑)
  let I : Set ℝ := Set.Ioo (-1 / 4 : ℝ) (1 / 4 : ℝ)
  let U : Set (AddCircle (1 : ℝ)) := coeAC '' I
  have hU_pre : coeAC ⁻¹' U = ⋃ k : ℤ, Set.Ioo ((k : ℝ) - 1 / 4) ((k : ℝ) + 1 / 4) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image, U, I, Set.mem_iUnion, Set.mem_Ioo]
    constructor
    · rintro ⟨y, ⟨hy1, hy2⟩, hyx⟩
      obtain ⟨k, hk⟩ := (addCircle_coe_eq_iff y x).mp hyx
      refine ⟨-k, ?_, ?_⟩ <;> (push_cast; linarith)
    · rintro ⟨k, hx1, hx2⟩
      refine ⟨x - k, ⟨by linarith, by linarith⟩, ?_⟩
      rw [addCircle_coe_eq_iff]
      exact ⟨-k, by push_cast; ring⟩
  have hU_open : IsOpen U := by
    change IsOpen (coeAC ⁻¹' U)
    rw [hU_pre]
    exact isOpen_iUnion fun k => isOpen_Ioo
  have h0_mem : (0 : AddCircle (1 : ℝ)) ∈ U :=
    ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hcont_comp : Continuous (fun x : ℝ => ψ (coeAC x)) :=
    ψ.continuous.comp continuous_quotient_mk'
  have hpre_open : IsOpen ((fun x : ℝ => ψ (coeAC x)) ⁻¹' U) := hU_open.preimage hcont_comp
  have h0_pre : (0 : ℝ) ∈ (fun x : ℝ => ψ (coeAC x)) ⁻¹' U := by
    change ψ (0 : AddCircle (1 : ℝ)) ∈ U
    rw [map_zero]
    exact h0_mem
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hpre_open 0 h0_pre
  obtain ⟨N, hN_lt⟩ := exists_pow_lt_of_lt_one hδ_pos (by norm_num : (1 / 2 : ℝ) < 1)
  let N0 : ℕ := max N 1
  have hmem_k : ∀ k : ℕ, N0 ≤ k → ψ (coeAC ((1 / 2 : ℝ) ^ k)) ∈ U := by
    intro k hk
    apply hδ_sub
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (by positivity)]
    have hpow : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_trans (le_max_left N 1) hk)
    exact lt_of_le_of_lt hpow hN_lt
  have hr_ex : ∀ k : ℕ, ∃ r : ℝ,
      (N0 ≤ k → r ∈ I ∧ ψ (coeAC ((1 / 2 : ℝ) ^ k)) = coeAC r) := by
    intro k
    by_cases hk : N0 ≤ k
    · rcases hmem_k k hk with ⟨r, hrI, hr_eq⟩
      exact ⟨r, fun _ => ⟨hrI, hr_eq.symm⟩⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose r hr_spec using hr_ex
  have hr_step : ∀ k : ℕ, N0 ≤ k → 2 * r (k + 1) = r k := by
    intro k hk
    have hk1 : N0 ≤ k + 1 := Nat.le_succ_of_le hk
    obtain ⟨hrkI, hrk_eq⟩ := hr_spec k hk
    obtain ⟨hrk1I, hrk1_eq⟩ := hr_spec (k + 1) hk1
    have h2 : coeAC (2 * r (k + 1)) = coeAC (r k) := by
      have h2eq : (2 : ℝ) * r (k + 1) = r (k + 1) + r (k + 1) := two_mul _
      rw [h2eq]
      change QuotientAddGroup.mk (r (k + 1) + r (k + 1)) = _
      rw [QuotientAddGroup.mk_add]
      change coeAC (r (k + 1)) + coeAC (r (k + 1)) = coeAC (r k)
      rw [← hrk1_eq, ← hrk_eq, ← map_add]
      congr 1
      change QuotientAddGroup.mk ((1 / 2 : ℝ) ^ (k + 1)) +
        QuotientAddGroup.mk ((1 / 2 : ℝ) ^ (k + 1)) = QuotientAddGroup.mk ((1 / 2 : ℝ) ^ k)
      rw [← QuotientAddGroup.mk_add]
      congr 1
      ring
    obtain ⟨z, hz⟩ := (addCircle_coe_eq_iff (2 * r (k + 1)) (r k)).mp h2
    have hlt1 : (z : ℝ) < 1 := by
      have h1 : r (k + 1) < 1 / 4 := hrk1I.2
      have h2' : -1 / 4 < r k := hrkI.1
      linarith
    have hgt1 : (-1 : ℝ) < (z : ℝ) := by
      have h1 : -1 / 4 < r (k + 1) := hrk1I.1
      have h2' : r k < 1 / 4 := hrkI.2
      linarith
    have hz0 : z = 0 := by
      have hlt : z < 1 := by exact_mod_cast hlt1
      have hgt : -1 < z := by exact_mod_cast hgt1
      omega
    subst hz0
    simp only [Int.cast_zero] at hz
    linarith
  have hr_pow : ∀ j : ℕ, r (N0 + j) = r N0 * (1 / 2 : ℝ) ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hs := hr_step (N0 + j) (Nat.le_add_right N0 j)
      calc r (N0 + (j + 1)) = r (N0 + j) / 2 := by
            have : N0 + (j + 1) = (N0 + j) + 1 := by ring
            rw [this]; linarith
        _ = (r N0 * (1 / 2 : ℝ) ^ j) / 2 := by rw [ih]
        _ = r N0 * (1 / 2 : ℝ) ^ (j + 1) := by ring
  have hm_ex : ∃ m : ℤ, (m : ℝ) = 2 ^ N0 * r N0 := by
    obtain ⟨_, hrN⟩ := hr_spec N0 le_rfl
    have hzero : coeAC ((2 : ℝ) ^ N0 * r N0) = 0 := by
      have hpow_z : (2 : ℝ) ^ N0 * r N0 = (2 ^ N0 : ℕ) • r N0 := by
        simp [nsmul_eq_mul]
      have hpow_1 : ((2 ^ N0 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ N0 = 1 := by
        push_cast
        rw [one_div, inv_pow, mul_inv_cancel₀ (by positivity)]
      rw [hpow_z]
      change ((2 ^ N0 : ℕ) • coeAC (r N0)) = 0
      rw [← hrN, ← map_nsmul]
      have hn : (2 ^ N0 : ℕ) • coeAC ((1 / 2 : ℝ) ^ N0) = 0 := by
        change QuotientAddGroup.mk ((2 ^ N0 : ℕ) • (1 / 2 : ℝ) ^ N0) = 0
        rw [nsmul_eq_mul, hpow_1, AddCircle.coe_eq_zero_iff]
        exact ⟨1, by simp⟩
      rw [hn, map_zero]
    obtain ⟨m, hm⟩ := (addCircle_coe_eq_iff ((2 : ℝ) ^ N0 * r N0) 0).mp hzero
    exact ⟨m, by simpa using hm⟩
  obtain ⟨m, hm⟩ := hm_ex
  have hr_eq_m : ∀ j : ℕ, ψ (coeAC ((1 / 2 : ℝ) ^ (N0 + j))) = m • coeAC ((1 / 2 : ℝ) ^ (N0 + j)) := by
    intro j
    obtain ⟨_, hr_j⟩ := hr_spec (N0 + j) (Nat.le_add_right N0 j)
    rw [hr_j]
    have hval : r (N0 + j) = (m : ℝ) * (1 / 2 : ℝ) ^ (N0 + j) := by
      rw [hr_pow j]
      calc r N0 * (1 / 2 : ℝ) ^ j
          = ((2 : ℝ) ^ N0 * r N0) * ((1 / 2 : ℝ) ^ N0 * (1 / 2 : ℝ) ^ j) := by
            rw [show ((2 : ℝ) ^ N0 * r N0) * ((1 / 2 : ℝ) ^ N0 * (1 / 2 : ℝ) ^ j) =
                r N0 * ((2 : ℝ) ^ N0 * (1 / 2 : ℝ) ^ N0) * (1 / 2 : ℝ) ^ j from by ring,
              show (2 : ℝ) ^ N0 * (1 / 2 : ℝ) ^ N0 = 1 from by rw [← mul_pow]; norm_num, mul_one]
        _ = (m : ℝ) * (1 / 2 : ℝ) ^ (N0 + j) := by
            rw [hm, pow_add]
    rw [hval, ← zsmul_eq_mul]
    rfl
  have hdyadic_all : ∀ (a : ℤ) (k : ℕ),
      ψ (coeAC ((a : ℝ) * (1 / 2 : ℝ) ^ k)) = m • coeAC ((a : ℝ) * (1 / 2 : ℝ) ^ k) := by
    intro a k
    have hk_eq : (a : ℝ) * (1 / 2 : ℝ) ^ k = (a * (2 ^ N0 : ℤ)) • (1 / 2 : ℝ) ^ (N0 + k) := by
      have h2inv : (2 : ℝ) ^ N0 * (1 / 2 : ℝ) ^ N0 = 1 := by rw [← mul_pow]; norm_num
      rw [zsmul_eq_mul, pow_add]
      push_cast
      calc (a : ℝ) * (1 / 2 : ℝ) ^ k
          = (a : ℝ) * ((2 : ℝ) ^ N0 * (1 / 2 : ℝ) ^ N0) * (1 / 2 : ℝ) ^ k := by rw [h2inv, mul_one]
        _ = ((a : ℝ) * (2 : ℝ) ^ N0) * ((1 / 2 : ℝ) ^ N0 * (1 / 2 : ℝ) ^ k) := by ring
    rw [hk_eq]
    change ψ ((a * (2 ^ N0 : ℤ)) • coeAC ((1 / 2 : ℝ) ^ (N0 + k))) =
      m • ((a * (2 ^ N0 : ℤ)) • coeAC ((1 / 2 : ℝ) ^ (N0 + k)))
    rw [map_zsmul, hr_eq_m k, zsmul_comm]
  have hdense : Dense (Set.range (fun p : ℤ × ℕ => (p.1 : ℝ) * (1 / 2 : ℝ) ^ p.2)) := by
    rw [dense_iff_inter_open]
    intro V hVo ⟨x, hxV⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hVo x hxV
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    let a : ℤ := ⌊x * 2 ^ k⌋
    refine ⟨(a : ℝ) * (1 / 2 : ℝ) ^ k, ?_, ⟨(a, k), rfl⟩⟩
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hfl1 : (a : ℝ) ≤ x * 2 ^ k := Int.floor_le (x * 2 ^ k)
    have hfl2 : x * 2 ^ k < (a : ℝ) + 1 := Int.lt_floor_add_one (x * 2 ^ k)
    have hmul : (x * 2 ^ k) * (1 / 2 : ℝ) ^ k = x := by
      rw [mul_assoc, ← mul_pow]; norm_num
    have hle1 : (a : ℝ) * (1 / 2 : ℝ) ^ k - x ≤ 0 := by
      have : (a : ℝ) * (1 / 2 : ℝ) ^ k ≤ (x * 2 ^ k) * (1 / 2 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right hfl1 (by positivity)
      linarith
    have hlt2 : -(1 / 2 : ℝ) ^ k < (a : ℝ) * (1 / 2 : ℝ) ^ k - x := by
      have : (x * 2 ^ k) * (1 / 2 : ℝ) ^ k < ((a : ℝ) + 1) * (1 / 2 : ℝ) ^ k :=
        mul_lt_mul_of_pos_right hfl2 (by positivity)
      linarith
    constructor <;> linarith
  have hfun_eq : (fun x : ℝ => ψ (coeAC x)) = (fun x : ℝ => m • coeAC x) := by
    apply Continuous.ext_on hdense hcont_comp
    · exact (continuous_zsmul m).comp continuous_quotient_mk'
    · rintro x ⟨⟨a, k⟩, rfl⟩
      exact hdyadic_all a k
  have hψ_m : ∀ y : AddCircle (1 : ℝ), ψ y = m • y := by
    intro y
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact congrFun hfun_eq x
  have hm_abs : m = 1 ∨ m = -1 := by
    have hm0 : m ≠ 0 := by
      intro h0
      have hhalf0 : coeAC (1 / 2 : ℝ) = coeAC 0 := ψ.injective (by
        rw [hψ_m, hψ_m, h0, zero_smul, zero_smul])
      obtain ⟨k, hk⟩ := (addCircle_coe_eq_iff (1 / 2) 0).mp hhalf0
      have hlt : k < 1 := by exact_mod_cast (by linarith : (k : ℝ) < 1)
      have hgt : 0 < k := by exact_mod_cast (by linarith : (0 : ℝ) < k)
      omega
    by_contra hnot
    let z : AddCircle (1 : ℝ) := coeAC ((m : ℝ)⁻¹)
    have hz_ne : z ≠ 0 := by
      intro hz0
      obtain ⟨k, hk⟩ := (addCircle_coe_eq_iff ((m : ℝ)⁻¹) 0).mp hz0
      have hm_r : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm0
      have h1 : (m : ℝ) * (k : ℝ) = 1 := by
        calc (m : ℝ) * (k : ℝ) = (m : ℝ) * ((m : ℝ)⁻¹ - 0) := by rw [hk]
          _ = 1 := by simp [hm_r]
      have h1z : m * k = 1 := by exact_mod_cast h1
      have hm_unit : IsUnit m := isUnit_of_dvd_one ⟨k, h1z.symm⟩
      exact hnot (Int.isUnit_iff.mp hm_unit)
    have hψz : ψ z = 0 := by
      rw [hψ_m]
      have hmul_z : m • coeAC ((m : ℝ)⁻¹) = coeAC ((m : ℝ) * (m : ℝ)⁻¹) := by
        rw [← zsmul_eq_mul]
        exact (map_zsmul (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)))
          m ((m : ℝ)⁻¹)).symm
      change m • coeAC ((m : ℝ)⁻¹) = 0
      rw [hmul_z, mul_inv_cancel₀ (Int.cast_ne_zero.mpr hm0), AddCircle.coe_eq_zero_iff]
      exact ⟨1, by simp⟩
    exact hz_ne (ψ.injective (hψz.trans (map_zero ψ).symm))
  ext y
  change ψ (ψ y) = y
  rw [hψ_m, hψ_m, ← mul_smul]
  rcases hm_abs with rfl | rfl <;> simp

end OMA.P_mo_405534

theorem OMA.solution : type_of% @OMA.S_mo_405534.main := by
  refine ⟨fun {G H} _ _ _ _ _ _ q _ hq_surj hq_cont =>
    OMA.P_mo_405534.part1 q hq_surj hq_cont, ?_, ?_⟩
  · exact AddCircle.isCoveringMap_coe (1 : ℝ)
  · intro ⟨e, he_mul⟩
    let dbl : ℝ ≃ₜ+ ℝ :=
      { toFun := fun x => 2 * x
        invFun := fun x => x / 2
        left_inv := fun x => by ring
        right_inv := fun x => by ring
        map_add' := fun x y => by ring
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    let dbl2 : ℝ ≃ₜ+ ℝ := dbl.trans dbl
    have hsq1 : e dbl2 = ContinuousAddEquiv.refl (AddCircle (1 : ℝ)) := by
      dsimp [dbl2]
      rw [he_mul]
      exact OMA.P_mo_405534.addCircle_aut_involution (e dbl)
    have hsq2 : e (dbl2.trans dbl2) = ContinuousAddEquiv.refl (AddCircle (1 : ℝ)) := by
      rw [he_mul]
      exact OMA.P_mo_405534.addCircle_aut_involution (e dbl2)
    have heq : dbl2 = dbl2.trans dbl2 := e.injective (hsq1.trans hsq2.symm)
    have h1 : dbl2 1 = (dbl2.trans dbl2) 1 := congrArg (fun f : ℝ ≃ₜ+ ℝ => f 1) heq
    norm_num [dbl2, dbl] at h1
