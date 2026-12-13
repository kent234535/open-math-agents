import OMAStatements.S_mo_151024

namespace OMA.P_mo_151024

open OMA.S_mo_151024

private lemma resolvent_equivariant {G : Type} [Group G] [Fintype G]
    (act : G → ℂ →+* ℂ) (u : ℂ) (ω : G →* ℂˣ) (h : G)
    (h_mul : ∀ g₁ g₂ z, act (g₁ * g₂) z = act g₁ (act g₂ z))
    (h_fix : ∀ g, act h (ω g : ℂ) = (ω g : ℂ)) :
    act h (lagrangeResolvent (fun g z => act g z) u ω) =
      (ω h : ℂ) * lagrangeResolvent (fun g z => act g z) u ω := by
  unfold lagrangeResolvent
  rw [map_sum, Finset.mul_sum]
  have hterm : ∀ g : G, act h (((ω g)⁻¹ : ℂ) * act g u) =
      ((ω g)⁻¹ : ℂ) * act (h * g) u := by
    intro g
    rw [map_mul, ← h_mul h g u]
    congr 1
    rw [map_inv₀, h_fix g]
  simp_rw [hterm]
  refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ ?_
  intro g
  change ((ω g : ℂ))⁻¹ * (act (h * g)) u = (ω h : ℂ) * (((ω (h * g) : ℂ))⁻¹ * (act (h * g)) u)
  rw [map_mul, Units.val_mul, mul_inv]
  have hwh : (ω h : ℂ) ≠ 0 := Units.ne_zero (ω h)
  field_simp [hwh]

private lemma char_sum_orthogonality {G : Type} [Group G] [Fintype G] (ω : G →* ℂˣ) :
    ∑ g : G, (ω g : ℂ) = if (∀ g : G, ω g = 1) then (Fintype.card G : ℂ) else 0 := by
  classical
  split_ifs with htriv
  · simp [htriv]
  · push Not at htriv
    rcases htriv with ⟨h, hh⟩
    have hshift : ∑ g : G, (ω g : ℂ) = (ω h : ℂ) * ∑ g : G, (ω g : ℂ) := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ ?_
      intro g
      change (ω g : ℂ) = (ω h : ℂ) * (ω (h⁻¹ * g) : ℂ)
      rw [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val]
      have hwh : (ω h : ℂ) ≠ 0 := Units.ne_zero (ω h)
      field_simp [hwh]
    have hzero : ((ω h : ℂ) - 1) * ∑ g : G, (ω g : ℂ) = 0 := by
      rw [sub_mul, one_mul, ← hshift, sub_self]
    have hne : (ω h : ℂ) - 1 ≠ 0 := by
      intro hsub
      apply hh
      apply Units.ext
      exact sub_eq_zero.mp hsub
    exact (mul_eq_zero.mp hzero).resolve_left hne

private lemma resolvent_vanish_and_gauss (p k r : ℕ) [NeZero p] {G : Type} [CommGroup G] [Fintype G]
    (χ_tame : G →* ℂˣ) (χ_cyc : G →* (ZMod (p ^ k))ˣ)
    (act : G → ℂ → ℂ) (α ζ : ℂ) (ω : G →* ℂˣ)
    (h_surj : Function.Surjective χ_cyc)
    (h_act : ∀ g : G, act g (α ^ r * ζ) =
      (χ_tame g : ℂ) ^ r * α ^ r * ζ ^ (χ_cyc g : ZMod (p ^ k)).val) :
    ((∃ h ∈ χ_cyc.ker, ω h ≠ χ_tame h ^ r) →
      lagrangeResolvent act (α ^ r * ζ) ω = 0) ∧
    ((∀ h ∈ χ_cyc.ker, ω h = χ_tame h ^ r) →
      ∃! ψ : (ZMod (p ^ k))ˣ →* ℂˣ,
        (∀ g : G, ψ (χ_cyc g) = ω g * (χ_tame g ^ r)⁻¹) ∧
        lagrangeResolvent act (α ^ r * ζ) ω =
          (Nat.card χ_cyc.ker : ℂ) * α ^ r * gaussSum (p ^ k) ψ⁻¹ ζ) := by
  classical
  let η : G →* ℂˣ :=
    { toFun := fun g => (ω g)⁻¹ * χ_tame g ^ r
      map_one' := by simp
      map_mul' := fun x y => by
        simp only [map_mul, mul_inv, mul_pow]
        rw [mul_mul_mul_comm] }
  let sec : (ZMod (p ^ k))ˣ → G := fun a => Classical.choose (h_surj a)
  have hsec : ∀ a : (ZMod (p ^ k))ˣ, χ_cyc (sec a) = a :=
    fun a => Classical.choose_spec (h_surj a)
  let e : ((ZMod (p ^ k))ˣ × χ_cyc.ker) ≃ G :=
    { toFun := fun p => sec p.1 * p.2.1
      invFun := fun g =>
        (χ_cyc g, ⟨(sec (χ_cyc g))⁻¹ * g, by
          simp [MonoidHom.mem_ker, hsec]⟩)
      left_inv := fun ⟨a, ⟨h, hh⟩⟩ => by
        ext
        · simp [MonoidHom.mem_ker.mp hh, hsec]
        · simp [MonoidHom.mem_ker.mp hh, hsec]
      right_inv := fun g => by
        simp }
  have h_res_eq : lagrangeResolvent act (α ^ r * ζ) ω =
      α ^ r * (∑ h : χ_cyc.ker, (η h.1 : ℂ)) *
        ∑ a : (ZMod (p ^ k))ˣ, (η (sec a) : ℂ) * ζ ^ (a : ZMod (p ^ k)).val := by
    unfold lagrangeResolvent
    have h1 : ∑ g : G, ((ω g)⁻¹ : ℂ) * act g (α ^ r * ζ) =
        α ^ r * ∑ g : G, (η g : ℂ) * ζ ^ (χ_cyc g : ZMod (p ^ k)).val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro g _
      rw [h_act g]
      simp only [η, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mul,
        Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
      ring
    rw [h1, mul_assoc]
    congr 1
    rw [← Fintype.sum_equiv e (fun x => (η (e x) : ℂ) * ζ ^ (χ_cyc (e x) : ZMod (p ^ k)).val)
      (fun g => (η g : ℂ) * ζ ^ (χ_cyc g : ZMod (p ^ k)).val) (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ a : (ZMod (p ^ k))ˣ,
        ∑ h : χ_cyc.ker, (η (e (a, h)) : ℂ) * ζ ^ (χ_cyc (e (a, h)) : ZMod (p ^ k)).val =
        (∑ h : χ_cyc.ker, (η h.1 : ℂ)) * ((η (sec a) : ℂ) * ζ ^ (a : ZMod (p ^ k)).val) := by
      intro a
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro h _
      have hcyc : χ_cyc (e (a, h)) = a := by
        simp [e, hsec, MonoidHom.mem_ker.mp h.2]
      rw [hcyc]
      simp only [e, Equiv.coe_fn_mk, map_mul, Units.val_mul]
      ring
    simp_rw [hinner]
    rw [← Finset.mul_sum]
  constructor
  · rintro ⟨h, hh, hne⟩
    rw [h_res_eq]
    have horth := char_sum_orthogonality (η.comp χ_cyc.ker.subtype)
    have hnot : ¬ ∀ x : χ_cyc.ker, (η.comp χ_cyc.ker.subtype) x = 1 := by
      intro hall
      have h1 := hall ⟨h, hh⟩
      simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, η, MonoidHom.coe_mk,
        OneHom.coe_mk] at h1
      apply hne
      calc ω h = ω h * ((ω h)⁻¹ * χ_tame h ^ r) := by rw [h1, mul_one]
        _ = χ_tame h ^ r := by group
    rw [if_neg hnot] at horth
    change ∑ g : χ_cyc.ker, (η g.1 : ℂ) = 0 at horth
    rw [horth, mul_zero, zero_mul]
  · intro hall
    have hη_ker : ∀ h ∈ χ_cyc.ker, η h = 1 := by
      intro h hh
      simp only [η, MonoidHom.coe_mk, OneHom.coe_mk, hall h hh, inv_mul_cancel]
    have hη_eq : ∀ g₁ g₂ : G, χ_cyc g₁ = χ_cyc g₂ → η g₁ = η g₂ := by
      intro g₁ g₂ hEq
      have hmem : g₁⁻¹ * g₂ ∈ χ_cyc.ker := by
        simp [MonoidHom.mem_ker, hEq]
      have h1 := hη_ker (g₁⁻¹ * g₂) hmem
      rw [map_mul, map_inv] at h1
      calc η g₁ = η g₁ * ((η g₁)⁻¹ * η g₂) := by rw [h1, mul_one]
        _ = η g₂ := by group
    let ψ : (ZMod (p ^ k))ˣ →* ℂˣ :=
      { toFun := fun a => (η (sec a))⁻¹
        map_one' := by
          have h1 : sec 1 ∈ χ_cyc.ker := by simp [MonoidHom.mem_ker, hsec]
          simp [hη_ker (sec 1) h1]
        map_mul' := fun a b => by
          have hEq : χ_cyc (sec (a * b)) = χ_cyc (sec a * sec b) := by
            simp [hsec]
          rw [hη_eq _ _ hEq, map_mul, mul_inv, mul_comm] }
    refine ⟨ψ, ⟨?_, ?_⟩, ?_⟩
    · intro g
      have hEq : χ_cyc (sec (χ_cyc g)) = χ_cyc g := hsec (χ_cyc g)
      change (η (sec (χ_cyc g)))⁻¹ = ω g * (χ_tame g ^ r)⁻¹
      rw [hη_eq _ _ hEq]
      simp only [η, MonoidHom.coe_mk, OneHom.coe_mk, mul_inv, inv_inv, mul_comm]
    · rw [h_res_eq]
      have hsum : ∑ h : χ_cyc.ker, (η h.1 : ℂ) = (Nat.card χ_cyc.ker : ℂ) := by
        have h1 : ∀ h : χ_cyc.ker, (η h.1 : ℂ) = 1 := fun h => by simp [hη_ker h.1 h.2]
        simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
          Fintype.card_eq_nat_card]
      rw [hsum]
      have hgs : ∑ a : (ZMod (p ^ k))ˣ, (η (sec a) : ℂ) * ζ ^ (a : ZMod (p ^ k)).val =
          gaussSum (p ^ k) ψ⁻¹ ζ := by
        unfold gaussSum
        refine Finset.sum_congr rfl ?_
        intro a _
        simp [ψ]
      rw [hgs]
      ring
    · rintro ψ' ⟨hψ', _⟩
      ext a
      rcases h_surj a with ⟨g, rfl⟩
      have hEq : χ_cyc (sec (χ_cyc g)) = χ_cyc g := hsec (χ_cyc g)
      rw [hψ' g]
      simp only [ψ, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [hη_eq _ _ hEq]
      simp only [η, MonoidHom.coe_mk, OneHom.coe_mk, mul_inv, inv_inv, mul_comm]

private lemma exists_twist_exponent (p k : ℕ) {G : Type} [CommGroup G] [Fintype G]
    (χ_tame : G →* ℂˣ) (χ_cyc : G →* (ZMod (p ^ k))ˣ) (ω : G →* ℂˣ)
    (h_inj : Function.Injective (fun h : χ_cyc.ker => χ_tame h.1)) :
    ∃ r < Nat.card χ_cyc.ker, ∀ h ∈ χ_cyc.ker, ω h = χ_tame h ^ r := by
  let H := χ_cyc.ker
  let f : H →* ℂ := (Units.coeHom ℂ).comp (χ_tame.comp H.subtype)
  have hf_inj : Function.Injective f := Units.val_injective.comp h_inj
  have : IsCyclic H := isCyclic_of_injective_ringHom f hf_inj
  rcases IsCyclic.exists_generator (α := H) with ⟨h₀, hh₀⟩
  let m : ℕ := Nat.card H
  have hm_pos : 0 < m := Nat.card_pos
  have : NeZero m := ⟨Nat.ne_of_gt hm_pos⟩
  have hord_h₀ : orderOf h₀ = m := orderOf_eq_card_of_forall_mem_zpowers hh₀
  have hord_f : orderOf (f h₀) = m := by
    rw [orderOf_injective f hf_inj h₀, hord_h₀]
  have hprim : IsPrimitiveRoot (f h₀) m := IsPrimitiveRoot.iff_orderOf.mpr hord_f
  have hpow_h₀ : h₀ ^ m = 1 := by
    rw [← hord_h₀]
    exact pow_orderOf_eq_one h₀
  have hpow_ω : ((ω h₀.1 : ℂˣ) : ℂ) ^ m = 1 := by
    have h1 : ω h₀.1 ^ m = 1 := by
      rw [← map_pow]
      have hsub : h₀.1 ^ m = 1 := congrArg Subtype.val hpow_h₀
      rw [hsub, map_one]
    rw [← Units.val_pow_eq_pow_val, h1, Units.val_one]
  rcases hprim.eq_pow_of_pow_eq_one hpow_ω with ⟨r, hr_lt, hr_eq⟩
  have hgen : ω h₀.1 = χ_tame h₀.1 ^ r := by
    apply Units.ext
    simpa [f] using hr_eq.symm
  refine ⟨r, hr_lt, ?_⟩
  intro h hh
  rcases hh₀ ⟨h, hh⟩ with ⟨z, hz⟩
  have hval : h = h₀.1 ^ z := by
    have := congrArg Subtype.val hz.symm
    simpa using this
  rw [hval, map_zpow, map_zpow, hgen, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]

private lemma pow_zmod_val_add {m : ℕ} [NeZero m] {ζ : ℂ} (hζ : ζ ^ m = 1) (x y : ZMod m) :
    ζ ^ x.val * ζ ^ y.val = ζ ^ (x + y).val := by
  rw [← pow_add, ZMod.val_add]
  have hmod : ∀ n : ℕ, ζ ^ (n % m) = ζ ^ n := by
    intro n
    have hdiv := Nat.div_add_mod n m
    conv_rhs => rw [← hdiv, pow_add, pow_mul, hζ, one_pow, one_mul]
  exact (hmod (x.val + y.val)).symm

private lemma pow_zmod_val_eq_pow {m : ℕ} [NeZero m] {ζ : ℂ} (hζ : ζ ^ m = 1) (n : ℕ) :
    ζ ^ ((n : ZMod m)).val = ζ ^ n := by
  rw [ZMod.val_natCast]
  have hdiv := Nat.div_add_mod n m
  conv_rhs => rw [← hdiv, pow_add, pow_mul, hζ, one_pow, one_mul]

private lemma gaussSum_mul_inv (p k : ℕ) [NeZero p] (ψ : (ZMod (p ^ k))ˣ →* ℂˣ) (ζ : ℂ)
    (hp : p.Prime) (hk : 1 ≤ k) (hζ : IsPrimitiveRoot ζ (p ^ k))
    (hprim : IsPrimitiveModPrimePow p k ψ) :
    gaussSum (p ^ k) ψ ζ * gaussSum (p ^ k) ψ⁻¹ ζ = (ψ (-1) : ℂ) * (p ^ k : ℂ) := by
  classical
  have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
  have : NeZero (p ^ k) := ⟨Nat.ne_of_gt hpk_pos⟩
  have hpk_split : p * p ^ (k - 1) = p ^ k := by
    conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ, mul_comm]
  have hζ_pow : ζ ^ (p ^ k) = 1 := hζ.pow_eq_one
  have hexpand : gaussSum (p ^ k) ψ ζ * gaussSum (p ^ k) ψ⁻¹ ζ =
      ∑ c : (ZMod (p ^ k))ˣ, (ψ c : ℂ) *
        ∑ b : (ZMod (p ^ k))ˣ,
          ζ ^ (((b : ZMod (p ^ k)) * ((c : ZMod (p ^ k)) + 1)).val) := by
    unfold gaussSum
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hreindex : ∀ b : (ZMod (p ^ k))ˣ,
        ∑ a : (ZMod (p ^ k))ˣ,
          ((ψ a : ℂ) * ζ ^ (a : ZMod (p ^ k)).val) *
            ((ψ⁻¹ b : ℂ) * ζ ^ (b : ZMod (p ^ k)).val) =
        ∑ c : (ZMod (p ^ k))ˣ,
          (ψ c : ℂ) * ζ ^ (((b : ZMod (p ^ k)) * ((c : ZMod (p ^ k)) + 1)).val) := by
      intro b
      refine Fintype.sum_equiv (Equiv.mulRight b⁻¹) _ _ ?_
      intro a
      change ((ψ a : ℂ) * ζ ^ (a : ZMod (p ^ k)).val) *
          ((ψ⁻¹ b : ℂ) * ζ ^ (b : ZMod (p ^ k)).val) =
        (ψ (a * b⁻¹) : ℂ) * ζ ^ (((b : ZMod (p ^ k)) * ((a * b⁻¹ : (ZMod (p ^ k))ˣ) + 1)).val)
      have hmul_val : ζ ^ (a : ZMod (p ^ k)).val * ζ ^ (b : ZMod (p ^ k)).val =
          ζ ^ (((b : ZMod (p ^ k)) * ((a * b⁻¹ : (ZMod (p ^ k))ˣ) + 1)).val) := by
        rw [pow_zmod_val_add hζ_pow]
        congr 2
        have hba : (b : ZMod (p ^ k)) * ((a * b⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) =
            (a : ZMod (p ^ k)) := by
          simp only [Units.val_mul]
          rw [mul_left_comm, Units.mul_inv, mul_one]
        rw [mul_add, mul_one, hba]
      simp only [MonoidHom.inv_apply, map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val]
      calc ((ψ a : ℂ) * ζ ^ (a : ZMod (p ^ k)).val) *
            ((ψ b : ℂ)⁻¹ * ζ ^ (b : ZMod (p ^ k)).val)
          = ((ψ a : ℂ) * (ψ b : ℂ)⁻¹) *
              (ζ ^ (a : ZMod (p ^ k)).val * ζ ^ (b : ZMod (p ^ k)).val) := by ring
        _ = ((ψ a : ℂ) * (ψ b : ℂ)⁻¹) *
              ζ ^ (((b : ZMod (p ^ k)) * ((a * b⁻¹ : (ZMod (p ^ k))ˣ) + 1)).val) := by
            rw [hmul_val]
    simp_rw [hreindex]
    rw [Finset.sum_comm]
  let red : ZMod (p ^ k) →+* ZMod (p ^ (k - 1)) :=
    ZMod.castHom (pow_dvd_pow p (Nat.sub_le k 1)) (ZMod (p ^ (k - 1)))
  have hinner : ∀ x : ZMod (p ^ k),
      ∑ b : (ZMod (p ^ k))ˣ, ζ ^ (((b : ZMod (p ^ k)) * x).val) =
      (if x = 0 then (p ^ k : ℂ) else 0) -
        (if red x = 0 then (p ^ (k - 1) : ℂ) else 0) := by
    intro x
    have htotal : ∑ y ∈ Finset.range (p ^ k), (ζ ^ x.val) ^ y =
        if x = 0 then (p ^ k : ℂ) else 0 := by
      split_ifs with hx
      · simp [hx]
      · have hne1 : ζ ^ x.val ≠ 1 := by
          intro h1
          have hdvd : p ^ k ∣ x.val := (hζ.pow_eq_one_iff_dvd x.val).mp h1
          have hlt : x.val < p ^ k := ZMod.val_lt x
          have h0 : x.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
          exact hx ((ZMod.val_eq_zero x).mp h0)
        have hgeom := geom_sum_mul (ζ ^ x.val) (p ^ k)
        have hpow1 : (ζ ^ x.val) ^ (p ^ k) = 1 := by
          rw [← pow_mul, mul_comm, pow_mul, hζ_pow, one_pow]
        rw [hpow1, sub_self] at hgeom
        exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hne1)
    have hmult : ∑ z ∈ Finset.range (p ^ (k - 1)), (ζ ^ (p * x.val)) ^ z =
        if red x = 0 then (p ^ (k - 1) : ℂ) else 0 := by
      have hred_iff : red x = 0 ↔ p ^ (k - 1) ∣ x.val := by
        have hcast : red x = (x.val : ZMod (p ^ (k - 1))) := by
          have hx : x = (x.val : ZMod (p ^ k)) := (ZMod.natCast_zmod_val x).symm
          conv_lhs => rw [hx]
          exact map_natCast red x.val
        rw [hcast, ZMod.natCast_eq_zero_iff]
      split_ifs with hrx
      · have hdvd : p ^ (k - 1) ∣ x.val := hred_iff.mp hrx
        have hpk_dvd : p ^ k ∣ p * x.val :=
          dvd_trans (dvd_of_eq hpk_split.symm) (Nat.mul_dvd_mul_left p hdvd)
        have h1 : ζ ^ (p * x.val) = 1 := (hζ.pow_eq_one_iff_dvd (p * x.val)).mpr hpk_dvd
        simp [h1]
      · have hndvd : ¬ p ^ (k - 1) ∣ x.val := fun h => hrx (hred_iff.mpr h)
        have hne1 : ζ ^ (p * x.val) ≠ 1 := by
          intro h1
          have hpk_dvd : p ^ k ∣ p * x.val := (hζ.pow_eq_one_iff_dvd (p * x.val)).mp h1
          have hmul_dvd : p * p ^ (k - 1) ∣ p * x.val := dvd_trans (dvd_of_eq hpk_split) hpk_dvd
          exact hndvd ((Nat.mul_dvd_mul_iff_left hp.pos).mp hmul_dvd)
        have hgeom := geom_sum_mul (ζ ^ (p * x.val)) (p ^ (k - 1))
        have hpow1 : (ζ ^ (p * x.val)) ^ (p ^ (k - 1)) = 1 := by
          have hexp : p * x.val * p ^ (k - 1) = p ^ k * x.val := by
            rw [mul_right_comm, hpk_split]
          rw [← pow_mul, hexp, pow_mul, hζ_pow, one_pow]
        rw [hpow1, sub_self] at hgeom
        exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hne1)
    have hsplit : ∑ y ∈ Finset.range (p ^ k), (ζ ^ x.val) ^ y =
        (∑ y ∈ (Finset.range (p ^ k)).filter (fun y => ¬ p ∣ y), (ζ ^ x.val) ^ y) +
        (∑ y ∈ (Finset.range (p ^ k)).filter (fun y => p ∣ y), (ζ ^ x.val) ^ y) := by
      rw [Finset.sum_filter_not_add_sum_filter]
    have hpart_div : ∑ y ∈ (Finset.range (p ^ k)).filter (fun y => p ∣ y), (ζ ^ x.val) ^ y =
        ∑ z ∈ Finset.range (p ^ (k - 1)), (ζ ^ (p * x.val)) ^ z := by
      refine (Finset.sum_bij (fun z _ => p * z) ?_ ?_ ?_ ?_).symm
      · intro z hz
        rw [Finset.mem_filter, Finset.mem_range]
        rw [Finset.mem_range] at hz
        exact ⟨by rw [← hpk_split]; exact Nat.mul_lt_mul_of_pos_left hz hp.pos, dvd_mul_right p z⟩
      · intro z₁ _ z₂ _ hEq
        exact Nat.eq_of_mul_eq_mul_left hp.pos hEq
      · intro y hy
        rw [Finset.mem_filter, Finset.mem_range] at hy
        rcases hy.2 with ⟨z, rfl⟩
        refine ⟨z, ?_, rfl⟩
        rw [Finset.mem_range]
        rw [← hpk_split] at hy
        exact Nat.lt_of_mul_lt_mul_left hy.1
      · intro z _
        rw [← pow_mul, ← pow_mul]
        congr 1
        ring
    have hpart_unit : ∑ y ∈ (Finset.range (p ^ k)).filter (fun y => ¬ p ∣ y), (ζ ^ x.val) ^ y =
        ∑ b : (ZMod (p ^ k))ˣ, ζ ^ (((b : ZMod (p ^ k)) * x).val) := by
      refine (Finset.sum_bij (fun (b : (ZMod (p ^ k))ˣ) _ => (b.1).val) ?_ ?_ ?_ ?_).symm
      · intro b _
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨ZMod.val_lt b.1, ?_⟩
        intro hdvd
        have hunit : IsUnit ((b.1).val : ZMod (p ^ k)) := by
          rw [ZMod.natCast_zmod_val]
          exact b.isUnit
        have hcop : (b.1).val.Coprime (p ^ k) :=
          (ZMod.isUnit_iff_coprime _ _).mp hunit
        have hcop_p : (b.1).val.Coprime p :=
          Nat.Coprime.coprime_dvd_right (dvd_pow_self p (by omega)) hcop
        exact hp.not_dvd_one (Nat.dvd_gcd hdvd dvd_rfl |>.trans (by rw [hcop_p.gcd_eq_one]))
      · intro b₁ _ b₂ _ hEq
        apply Units.ext
        exact ZMod.val_injective (p ^ k) hEq
      · intro y hy
        rw [Finset.mem_filter, Finset.mem_range] at hy
        have hcop_p : y.Coprime p := (hp.coprime_iff_not_dvd.mpr hy.2).symm
        have hcop : y.Coprime (p ^ k) := hcop_p.pow_right k
        have hunit : IsUnit (y : ZMod (p ^ k)) := (ZMod.isUnit_iff_coprime y (p ^ k)).mpr hcop
        rcases hunit with ⟨u, hu⟩
        refine ⟨u, Finset.mem_univ u, ?_⟩
        rw [hu, ZMod.val_natCast, Nat.mod_eq_of_lt hy.1]
      · intro b _
        rw [← pow_mul]
        have hcast : ((b : ZMod (p ^ k)) * x) = (((x.val * (b.1).val : ℕ) : ZMod (p ^ k))) := by
          push_cast
          rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, mul_comm]
        rw [hcast, pow_zmod_val_eq_pow hζ_pow]
    rw [hpart_unit, hpart_div, htotal, hmult] at hsplit
    exact eq_sub_of_add_eq hsplit.symm
  rw [hexpand]
  simp_rw [hinner, mul_sub]
  rw [Finset.sum_sub_distrib]
  have hfirst : ∑ c : (ZMod (p ^ k))ˣ, (ψ c : ℂ) *
      (if (c : ZMod (p ^ k)) + 1 = 0 then (p ^ k : ℂ) else 0) = (ψ (-1) : ℂ) * (p ^ k : ℂ) := by
    have hiff : ∀ c : (ZMod (p ^ k))ˣ, (c : ZMod (p ^ k)) + 1 = 0 ↔ c = -1 := by
      intro c
      constructor
      · intro h
        apply Units.ext
        simpa [eq_neg_iff_add_eq_zero] using h
      · rintro rfl
        simp
    simp_rw [hiff]
    simp
  have hsecond : ∑ c : (ZMod (p ^ k))ˣ, (ψ c : ℂ) *
      (if red ((c : ZMod (p ^ k)) + 1) = 0 then (p ^ (k - 1) : ℂ) else 0) = 0 := by
    let K : Subgroup (ZMod (p ^ k))ˣ :=
      { carrier := { u | red (u : ZMod (p ^ k)) = 1 }
        mul_mem' := fun ha hb => by
          change red _ = 1 at ha hb ⊢
          simp [Units.val_mul, map_mul, ha, hb]
        one_mem' := by
          change red 1 = 1
          simp
        inv_mem' := fun {u} hu => by
          change red _ = 1 at hu ⊢
          have h1 : red ((u : ZMod (p ^ k)) * ((u⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k))) = 1 := by
            rw [Units.mul_inv, map_one]
          rw [map_mul, hu, one_mul] at h1
          exact h1 }
    have hiff : ∀ c : (ZMod (p ^ k))ˣ, red ((c : ZMod (p ^ k)) + 1) = 0 ↔ -c ∈ K := by
      intro c
      change red ((c : ZMod (p ^ k)) + 1) = 0 ↔ red ((-c : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) = 1
      rw [Units.val_neg, map_add, map_one, map_neg]
      constructor
      · intro h
        have h1 : red (c : ZMod (p ^ k)) = -1 := eq_neg_of_add_eq_zero_left h
        rw [h1, neg_neg]
      · intro h
        have h1 : red (c : ZMod (p ^ k)) = -1 := by
          rw [← neg_neg (red (c : ZMod (p ^ k))), h]
        rw [h1, neg_add_cancel]
    have hsum_eq : ∑ c : (ZMod (p ^ k))ˣ, (ψ c : ℂ) *
        (if red ((c : ZMod (p ^ k)) + 1) = 0 then (p ^ (k - 1) : ℂ) else 0) =
        (p ^ (k - 1) : ℂ) * (ψ (-1) : ℂ) * ∑ u : K, (ψ u.1 : ℂ) := by
      have h1 : ∑ c : (ZMod (p ^ k))ˣ, (ψ c : ℂ) *
          (if red ((c : ZMod (p ^ k)) + 1) = 0 then (p ^ (k - 1) : ℂ) else 0) =
          (p ^ (k - 1) : ℂ) * ∑ c ∈ Finset.univ.filter (fun c : (ZMod (p ^ k))ˣ => -c ∈ K),
            (ψ c : ℂ) := by
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl ?_
        intro c _
        split_ifs with hc1 hc2 hc2
        · ring
        · exact absurd ((hiff c).mp hc1) hc2
        · exact absurd ((hiff c).mpr hc2) hc1
        · ring
      rw [h1, mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun c hc => (⟨-c, (Finset.mem_filter.mp hc).2⟩ : K)) ?_ ?_ ?_ ?_
      · intro c _
        exact Finset.mem_univ _
      · intro c₁ _ c₂ _ hEq
        have hval : -c₁ = -c₂ := congrArg Subtype.val hEq
        exact neg_inj.mp hval
      · intro u _
        refine ⟨-u.1, ?_, ?_⟩
        · rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, by simp [u.2]⟩
        · ext
          simp
      · intro c _
        have hneg : c = (-1) * (-c) := by simp
        conv_lhs => rw [hneg, map_mul, Units.val_mul]
    rw [hsum_eq]
    have horth := char_sum_orthogonality (ψ.comp K.subtype)
    rcases hprim with ⟨u, hu_red, hu_ne⟩
    have hnot : ¬ ∀ x : K, (ψ.comp K.subtype) x = 1 := by
      intro hall
      exact hu_ne (hall ⟨u, hu_red⟩)
    rw [if_neg hnot] at horth
    change ∑ g : K, (ψ g.1 : ℂ) = 0 at horth
    rw [horth, mul_zero]
  rw [hfirst, hsecond, sub_zero]

private lemma resolvent_epsilon_reflection (p n k r : ℕ) [NeZero p] {G : Type}
    [CommGroup G] [Fintype G]
    (χ_tame : G →* ℂˣ) (χ_cyc : G →* (ZMod (p ^ k))ˣ)
    (act : G → ℂ → ℂ) (α ζ : ℂ) (ω : G →* ℂˣ) (ψ : (ZMod (p ^ k))ˣ →* ℂˣ)
    (hp : p.Prime) (hk : 1 ≤ k) (hr : r ≤ p ^ n - 1)
    (h_surj : Function.Surjective χ_cyc)
    (hζ : IsPrimitiveRoot ζ (p ^ k))
    (hα : α ^ (p ^ n - 1) = -(p : ℂ))
    (hχ_pow : ∀ g : G, χ_tame g ^ (p ^ n - 1) = 1)
    (h_act : ∀ s : ℕ, ∀ g : G, act g (α ^ s * ζ) =
      (χ_tame g : ℂ) ^ s * α ^ s * ζ ^ (χ_cyc g : ZMod (p ^ k)).val)
    (hψ : ∀ g : G, ψ (χ_cyc g) = ω g * (χ_tame g ^ r)⁻¹)
    (hprim : IsPrimitiveModPrimePow p k ψ) :
    lagrangeResolvent act (α ^ r * ζ) ω *
      lagrangeResolvent act (α ^ (p ^ n - 1 - r) * ζ) ω⁻¹ =
      -((Nat.card χ_cyc.ker : ℂ) ^ 2) * (ψ (-1) : ℂ) * (p ^ (k + 1) : ℂ) := by
  have hker_r : ∀ h ∈ χ_cyc.ker, ω h = χ_tame h ^ r := by
    intro h hh
    have h1 := hψ h
    rw [MonoidHom.mem_ker.mp hh, map_one] at h1
    calc ω h = (ω h * (χ_tame h ^ r)⁻¹) * χ_tame h ^ r := by group
      _ = 1 * χ_tame h ^ r := by rw [← h1]
      _ = χ_tame h ^ r := one_mul _
  have h1_ex := (resolvent_vanish_and_gauss p k r χ_tame χ_cyc act α ζ ω h_surj (h_act r)).2 hker_r
  rcases h1_ex with ⟨ψ₁, ⟨hψ₁_eq, hres₁⟩, _⟩
  have hψ_eq_ψ₁ : ψ = ψ₁ := by
    ext a
    rcases h_surj a with ⟨g, rfl⟩
    rw [hψ g, hψ₁_eq g]
  rw [← hψ_eq_ψ₁] at hres₁
  have hψ_inv : ∀ g : G, ψ⁻¹ (χ_cyc g) = ω⁻¹ g * (χ_tame g ^ (p ^ n - 1 - r))⁻¹ := by
    intro g
    simp only [MonoidHom.inv_apply, hψ g, mul_inv, inv_inv]
    have hpow_split : χ_tame g ^ r * χ_tame g ^ (p ^ n - 1 - r) = 1 := by
      rw [← pow_add, Nat.add_sub_of_le hr, hχ_pow g]
    have hinv_eq : (χ_tame g ^ (p ^ n - 1 - r))⁻¹ = χ_tame g ^ r := by
      calc (χ_tame g ^ (p ^ n - 1 - r))⁻¹ =
            (χ_tame g ^ r * χ_tame g ^ (p ^ n - 1 - r)) * (χ_tame g ^ (p ^ n - 1 - r))⁻¹ := by
              rw [hpow_split, one_mul]
        _ = χ_tame g ^ r := by group
    rw [hinv_eq, mul_comm]
  have hker_r' : ∀ h ∈ χ_cyc.ker, ω⁻¹ h = χ_tame h ^ (p ^ n - 1 - r) := by
    intro h hh
    have h1 := hψ_inv h
    rw [MonoidHom.mem_ker.mp hh, map_one] at h1
    calc ω⁻¹ h = (ω⁻¹ h * (χ_tame h ^ (p ^ n - 1 - r))⁻¹) * χ_tame h ^ (p ^ n - 1 - r) := by group
      _ = 1 * χ_tame h ^ (p ^ n - 1 - r) := by rw [← h1]
      _ = χ_tame h ^ (p ^ n - 1 - r) := one_mul _
  have h2_ex := (resolvent_vanish_and_gauss p k (p ^ n - 1 - r) χ_tame χ_cyc act α ζ ω⁻¹
    h_surj (h_act (p ^ n - 1 - r))).2 hker_r'
  rcases h2_ex with ⟨ψ₂, ⟨hψ₂_eq, hres₂⟩, _⟩
  have hψ₂_eq_inv : ψ⁻¹ = ψ₂ := by
    ext a
    rcases h_surj a with ⟨g, rfl⟩
    rw [hψ_inv g, hψ₂_eq g]
  have hinv_inv : ψ⁻¹⁻¹ = ψ := by
    ext a
    simp
  rw [← hψ₂_eq_inv, hinv_inv] at hres₂
  have hgs := gaussSum_mul_inv p k ψ ζ hp hk hζ hprim
  have hα_prod : α ^ r * α ^ (p ^ n - 1 - r) = -(p : ℂ) := by
    rw [← pow_add, Nat.add_sub_of_le hr, hα]
  rw [hres₁, hres₂]
  calc ((Nat.card χ_cyc.ker : ℂ) * α ^ r * gaussSum (p ^ k) ψ⁻¹ ζ) *
        ((Nat.card χ_cyc.ker : ℂ) * α ^ (p ^ n - 1 - r) * gaussSum (p ^ k) ψ ζ)
      = (Nat.card χ_cyc.ker : ℂ) ^ 2 * (α ^ r * α ^ (p ^ n - 1 - r)) *
          (gaussSum (p ^ k) ψ ζ * gaussSum (p ^ k) ψ⁻¹ ζ) := by ring
    _ = (Nat.card χ_cyc.ker : ℂ) ^ 2 * (-(p : ℂ)) * ((ψ (-1) : ℂ) * (p ^ k : ℂ)) := by
          rw [hα_prod, hgs]
    _ = -((Nat.card χ_cyc.ker : ℂ) ^ 2) * (ψ (-1) : ℂ) * (p ^ (k + 1) : ℂ) := by
          rw [pow_succ]; ring

end OMA.P_mo_151024

theorem OMA.solution : type_of% @OMA.S_mo_151024.main :=
  ⟨OMA.P_mo_151024.resolvent_equivariant,
   OMA.P_mo_151024.char_sum_orthogonality,
   OMA.P_mo_151024.resolvent_vanish_and_gauss,
   OMA.P_mo_151024.exists_twist_exponent,
   OMA.P_mo_151024.gaussSum_mul_inv,
   OMA.P_mo_151024.resolvent_epsilon_reflection⟩
