import OMAStatements.S_mo_379917

/-!
# Proof for `mo-379917`: Minimal Faithful Permutation Degree of Finite Simple and Sporadic Groups
-/

namespace OMA.P_mo_379917

open OMA.S_mo_379917

/-! ## Section 1: Part 1 — Universal Johnson--Wright Orbit-Core Criterion -/

private lemma part1_orbit_core (G : Type) [Group G] [Finite G] (n : ℕ) :
    HasFaithfulPerm G n ↔
      ∃ (k : ℕ) (H : Fin k → Subgroup G),
        (∀ g : G, (∀ i : Fin k, ∀ x : G, x * g * x⁻¹ ∈ H i) → g = 1) ∧
        (∑ i : Fin k, (H i).index) ≤ n := by
  classical
  have : Fintype G := Fintype.ofFinite G
  constructor
  · rintro ⟨f, hf⟩
    let _ : MulAction G (Fin n) := MulAction.compHom (Fin n) f
    let Q := MulAction.orbitRel.Quotient G (Fin n)
    have : Fintype Q := Fintype.ofFinite Q
    let k := Fintype.card Q
    let eQ : Fin k ≃ Q := (Fintype.equivFin Q).symm
    let x : Fin k → Fin n := fun i => Quotient.out (eQ i)
    let H : Fin k → Subgroup G := fun i => MulAction.stabilizer G (x i)
    refine ⟨k, H, ?_, ?_⟩
    · intro g hg
      apply hf
      apply Equiv.ext
      intro y
      let qy : Q := Quotient.mk (MulAction.orbitRel G (Fin n)) y
      let i : Fin k := eQ.symm qy
      have hrel : MulAction.orbitRel G (Fin n) y (x i) := by
        apply Quotient.exact
        change qy = Quotient.mk (MulAction.orbitRel G (Fin n)) (Quotient.out (eQ i))
        rw [Quotient.out_eq, eQ.apply_symm_apply]
      rcases hrel with ⟨u, hu⟩
      have hmem : u⁻¹ * g * u ∈ H i := by
        simpa [inv_inv] using hg i u⁻¹
      change (u⁻¹ * g * u) • x i = x i at hmem
      have hact : g • y = y := by
        calc g • y = g • (u • x i) := by rw [← hu]
          _ = u • ((u⁻¹ * g * u) • x i) := by
                simp only [mul_smul, smul_inv_smul]
          _ = u • x i := by rw [hmem]
          _ = y := hu
      simpa [MulAction.compHom_smul_def] using hact
    · have hcard_orb : ∀ i : Fin k, Fintype.card (MulAction.orbit G (x i)) = (H i).index := by
        intro i
        have e : MulAction.orbit G (x i) ≃ G ⧸ H i :=
          MulAction.orbitEquivQuotientStabilizer G (x i)
        rw [Fintype.card_congr e, Subgroup.index_eq_card, Nat.card_eq_fintype_card]
      let φ : Fin n ≃ Σ i : Fin k, MulAction.orbit G (x i) :=
        { toFun := fun y =>
            let qy : Q := Quotient.mk (MulAction.orbitRel G (Fin n)) y
            let i : Fin k := eQ.symm qy
            have hrel : y ∈ MulAction.orbit G (x i) := by
              change MulAction.orbitRel G (Fin n) y (x i)
              apply Quotient.exact
              change qy = Quotient.mk (MulAction.orbitRel G (Fin n)) (Quotient.out (eQ i))
              rw [Quotient.out_eq, eQ.apply_symm_apply]
            ⟨i, ⟨y, hrel⟩⟩
          invFun := fun p => p.2.1
          left_inv := fun _ => rfl
          right_inv := fun ⟨i, ⟨y, hy⟩⟩ => by
            have hq : Quotient.mk (MulAction.orbitRel G (Fin n)) y = eQ i := by
              have h1 : Quotient.mk (MulAction.orbitRel G (Fin n)) y =
                  Quotient.mk (MulAction.orbitRel G (Fin n)) (x i) := Quotient.sound hy
              have h2 : Quotient.mk (MulAction.orbitRel G (Fin n)) (x i) = eQ i :=
                Quotient.out_eq (eQ i)
              exact h1.trans h2
            dsimp only
            have hsig : ∀ {j₁ j₂ : Fin k} {h₁ : y ∈ MulAction.orbit G (x j₁)}
                {h₂ : y ∈ MulAction.orbit G (x j₂)}, j₁ = j₂ →
                (⟨j₁, ⟨y, h₁⟩⟩ : Σ j : Fin k, MulAction.orbit G (x j)) = ⟨j₂, ⟨y, h₂⟩⟩ := by
              rintro j₁ _ h₁ h₂ rfl
              rfl
            exact hsig (by rw [hq, eQ.symm_apply_apply]) }
      have hsum : (∑ i : Fin k, (H i).index) = n := by
        calc (∑ i : Fin k, (H i).index)
            = ∑ i : Fin k, Fintype.card (MulAction.orbit G (x i)) := by
                simp_rw [hcard_orb]
          _ = Fintype.card (Σ i : Fin k, MulAction.orbit G (x i)) := (Fintype.card_sigma).symm
          _ = Fintype.card (Fin n) := (Fintype.card_congr φ).symm
          _ = n := Fintype.card_fin n
      exact le_of_eq hsum
  · rintro ⟨k, H, hcore, hsum⟩
    let S := ∑ i : Fin k, (H i).index
    let X := (Σ i : Fin k, G ⧸ H i) ⊕ Fin (n - S)
    have hcardX : Fintype.card X = n := by
      have hcard_sig : Fintype.card (Σ i : Fin k, G ⧸ H i) = S := by
        rw [Fintype.card_sigma]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
      rw [Fintype.card_sum, hcard_sig, Fintype.card_fin]
      exact Nat.add_sub_of_le hsum
    let eX : X ≃ Fin n := Fintype.equivFinOfCardEq hcardX
    let _ : MulAction G (Fin (n - S)) :=
      { smul := fun _ y => y
        one_smul := fun _ => rfl
        mul_smul := fun _ _ _ => rfl }
    let _ : MulAction G (Σ i : Fin k, G ⧸ H i) :=
      { smul := fun g p => ⟨p.1, g • p.2⟩
        one_smul := fun ⟨_, q⟩ => congrArg (Sigma.mk _) (one_smul G q)
        mul_smul := fun g₁ g₂ ⟨_, q⟩ => congrArg (Sigma.mk _) (mul_smul g₁ g₂ q) }
    let _ : MulAction G X :=
      { smul := fun g z => Sum.map (fun p => g • p) (fun y => g • y) z
        one_smul := fun z => by
          cases z with
          | inl p => exact congrArg Sum.inl (one_smul G p)
          | inr y => rfl
        mul_smul := fun g₁ g₂ z => by
          cases z with
          | inl p => exact congrArg Sum.inl (mul_smul g₁ g₂ p)
          | inr y => rfl }
    let conjHom : Equiv.Perm X →* Equiv.Perm (Fin n) :=
      { toFun := Equiv.permCongr eX
        map_one' := by apply Equiv.ext; intro y; simp [Equiv.permCongr]
        map_mul' := fun σ τ => by apply Equiv.ext; intro y; simp [Equiv.permCongr] }
    let f : G →* Equiv.Perm (Fin n) := conjHom.comp (MulAction.toPermHom G X)
    refine ⟨f, ?_⟩
    rw [injective_iff_map_eq_one]
    intro g hg
    apply hcore g
    intro i x
    have hperm : MulAction.toPermHom G X g = 1 := by
      have h1 : Equiv.permCongr eX (MulAction.toPermHom G X g) = Equiv.permCongr eX 1 :=
        hg.trans (map_one conjHom).symm
      exact (Equiv.permCongr eX).injective h1
    have hact := congrArg (fun σ : Equiv.Perm X => σ (Sum.inl ⟨i, (x⁻¹ : G)⟩)) hperm
    have hq : g • ((x⁻¹ : G) : G ⧸ H i) = ((x⁻¹ : G) : G ⧸ H i) := by
      have h2 : Sum.inl ⟨i, g • ((x⁻¹ : G) : G ⧸ H i)⟩ =
          (Sum.inl ⟨i, ((x⁻¹ : G) : G ⧸ H i)⟩ : X) := hact
      have h3 := Sum.inl.inj h2
      exact eq_of_heq (Sigma.mk.inj h3).2
    change (((g * x⁻¹ : G) : G ⧸ H i)) = ((x⁻¹ : G) : G ⧸ H i) at hq
    rw [QuotientGroup.eq] at hq
    have hinv := (H i).inv_mem hq
    simpa [mul_assoc] using hinv

/-! ## Section 2: Part 2 — Exact Minimal Degree Theorem for Finite Simple Groups -/

private lemma exists_coatom_ge {G : Type} [Group G] [Finite G] :
    ∀ (m : ℕ) (H : Subgroup G), H.index = m → H < ⊤ →
      ∃ M : Subgroup G, IsCoatom M ∧ H ≤ M ∧ M.index ≤ H.index := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro H hm hHlt
    by_cases hmax : IsCoatom H
    · exact ⟨H, hmax, le_rfl, le_rfl⟩
    · have hne : H ≠ ⊤ := ne_of_lt hHlt
      have hex : ∃ K : Subgroup G, H < K ∧ K < ⊤ := by
        unfold IsCoatom at hmax
        push Not at hmax
        obtain ⟨K, hHK, hKtop⟩ := hmax hne
        exact ⟨K, hHK, lt_top_iff_ne_top.mpr hKtop⟩
      rcases hex with ⟨K, hHK, hKlt⟩
      have hKle : H ≤ K := le_of_lt hHK
      have hdvd : K.index ∣ H.index := Subgroup.index_dvd_of_le hKle
      have hHpos : 0 < H.index := Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite (H := H))
      have hK_le : K.index ≤ H.index := Nat.le_of_dvd hHpos hdvd
      have hK_ne : K.index ≠ H.index := by
        intro heq
        have hrel : H.relIndex K = 1 := by
          have hmul : H.relIndex K * K.index = H.index := Subgroup.relIndex_mul_index hKle
          rw [heq] at hmul
          exact Nat.eq_of_mul_eq_mul_right hHpos (by simpa using hmul)
        have hEq : H = K := le_antisymm hKle (Subgroup.relIndex_eq_one.mp hrel)
        exact (ne_of_lt hHK) hEq
      have hKlt_idx : K.index < m := by omega
      obtain ⟨M, hMmax, hKM, hMidx⟩ := ih K.index hKlt_idx K rfl hKlt
      exact ⟨M, hMmax, le_trans hKle hKM, le_trans hMidx hK_le⟩

private lemma part2_simple_groups (G : Type) [Group G] [Finite G] [IsSimpleGroup G] (n : ℕ) :
    (HasFaithfulPerm G n ↔ ∃ H : Subgroup G, H < ⊤ ∧ H.index ≤ n) ∧
    (HasFaithfulPerm G n ↔ ∃ M : Subgroup G, IsCoatom M ∧ M.index ≤ n) := by
  have h1 : HasFaithfulPerm G n ↔ ∃ H : Subgroup G, H < ⊤ ∧ H.index ≤ n := by
    rw [part1_orbit_core G n]
    constructor
    · rintro ⟨k, H, hcore, hsum⟩
      obtain ⟨g, hg⟩ := exists_ne (1 : G)
      have hnot : ¬ (∀ i : Fin k, ∀ x : G, x * g * x⁻¹ ∈ H i) := fun h => hg (hcore g h)
      push Not at hnot
      rcases hnot with ⟨i, x, hnotmem⟩
      refine ⟨H i, ?_, ?_⟩
      · rw [lt_top_iff_ne_top]
        intro htop
        rw [htop] at hnotmem
        exact hnotmem trivial
      · exact le_trans
          (Finset.single_le_sum (f := fun j : Fin k => (H j).index)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) hsum
    · rintro ⟨H, hHlt, hHidx⟩
      refine ⟨1, fun _ => H, ?_, by simpa using hHidx⟩
      let K : Subgroup G :=
        { carrier := { g : G | ∀ x : G, x * g * x⁻¹ ∈ H }
          mul_mem' := fun {a b} ha hb x => by
            have h1 := ha x
            have h2 := hb x
            have h3 := H.mul_mem h1 h2
            simpa [mul_assoc] using h3
          one_mem' := fun x => by simp
          inv_mem' := fun {a} ha x => by
            have h1 := H.inv_mem (ha x)
            simpa [mul_assoc] using h1 }
      have hKnorm : K.Normal :=
        { conj_mem := fun a ha y x => by
            have h1 := ha (x * y)
            simpa [mul_assoc] using h1 }
      have hKle : K ≤ H := fun a ha => by simpa using ha 1
      have hKtop : K ≠ ⊤ := fun htop => (ne_of_lt hHlt) (top_unique (htop ▸ hKle))
      have hKbot : K = ⊥ := (IsSimpleGroup.eq_bot_or_eq_top_of_normal K hKnorm).resolve_right hKtop
      intro g hg
      have hgK : g ∈ K := fun x => hg 0 x
      rw [hKbot] at hgK
      exact hgK
  refine ⟨h1, ?_⟩
  rw [h1]
  constructor
  · rintro ⟨H, hHlt, hHidx⟩
    obtain ⟨M, hMmax, _, hMidx⟩ := exists_coatom_ge H.index H rfl hHlt
    exact ⟨M, hMmax, le_trans hMidx hHidx⟩
  · rintro ⟨M, hMmax, hMidx⟩
    exact ⟨M, lt_top_iff_ne_top.mpr hMmax.1, hMidx⟩

/-! ## Section 3: Part 3 — Alternating-Group Factorization & Prime/Lagrange Lower Bounds -/

private lemma part3_nonabelian_simple (G : Type) [Group G] [Finite G] [IsSimpleGroup G]
    (hnonab : ∃ a b : G, a * b ≠ b * a)
    (n : ℕ) (f : G →* Equiv.Perm (Fin n)) (hf : Function.Injective f) :
    (∀ g : G, f g ∈ alternatingGroup (Fin n)) ∧
    (2 * Nat.card G ∣ Nat.factorial n) ∧
    (∀ p : ℕ, p.Prime → p ∣ Nat.card G → p ≤ n) := by
  have : Fintype G := Fintype.ofFinite G
  have hAlt : ∀ g : G, f g ∈ alternatingGroup (Fin n) := by
    let ψ : G →* ℤˣ := Equiv.Perm.sign.comp f
    have hker := IsSimpleGroup.eq_bot_or_eq_top_of_normal ψ.ker ψ.normal_ker
    rcases hker with hbot | htop
    · exfalso
      have hψinj : Function.Injective ψ := (MonoidHom.ker_eq_bot_iff ψ).mp hbot
      rcases hnonab with ⟨a, b, hab⟩
      apply hab
      apply hψinj
      rw [map_mul, map_mul, mul_comm]
    · intro g
      rw [Equiv.Perm.mem_alternatingGroup]
      have hg : g ∈ ψ.ker := by rw [htop]; trivial
      exact hg
  have h2n : 2 ≤ n := by
    by_contra hlt
    have hn1 : n ≤ 1 := by omega
    rcases hnonab with ⟨a, b, hab⟩
    apply hab
    apply hf
    apply Equiv.ext
    intro i
    have hi : i.1 < n := i.2
    have hfa : (f (a * b) i).1 < n := (f (a * b) i).2
    have hfb : (f (b * a) i).1 < n := (f (b * a) i).2
    exact Fin.ext (by omega)
  have hcard_alt : 2 * Nat.card (alternatingGroup (Fin n)) = Nat.factorial n := by
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr h2n
    have h1 := two_mul_nat_card_alternatingGroup (α := Fin n)
    rw [Nat.card_perm, Nat.card_fin] at h1
    exact h1
  have hdvd_alt : Nat.card G ∣ Nat.card (alternatingGroup (Fin n)) := by
    let f' : G →* alternatingGroup (Fin n) := f.codRestrict (alternatingGroup (Fin n)) hAlt
    have hf' : Function.Injective f' := fun x y hxy => hf (congrArg Subtype.val hxy)
    have hcard_eq : Nat.card G = Nat.card f'.range :=
      Nat.card_congr (Equiv.ofBijective (f'.rangeRestrict)
        ⟨fun x y hxy => hf' (congrArg Subtype.val hxy), f'.rangeRestrict_surjective⟩)
    rw [hcard_eq]
    exact Subgroup.card_subgroup_dvd_card f'.range
  have hdvd_fact : 2 * Nat.card G ∣ Nat.factorial n := by
    rw [← hcard_alt]
    exact Nat.mul_dvd_mul_left 2 hdvd_alt
  refine ⟨hAlt, hdvd_fact, ?_⟩
  intro p hp hpdvd
  have hpfact : p ∣ Nat.factorial n := dvd_trans hpdvd (dvd_trans (dvd_mul_left _ 2) hdvd_fact)
  exact hp.dvd_factorial.mp hpfact

/-! ## Section 4: Part 4 — Sharpness of Simplicity ($G = C_4$) -/

private lemma part4_non_simple_sharpness :
    (∃ M : Subgroup (Multiplicative (ZMod 4)), IsCoatom M ∧ M.index = 2) ∧
    ¬ HasFaithfulPerm (Multiplicative (ZMod 4)) 2 ∧
    ¬ HasFaithfulPerm (Multiplicative (ZMod 4)) 3 ∧
    HasFaithfulPerm (Multiplicative (ZMod 4)) 4 := by
  let G := Multiplicative (ZMod 4)
  have hcardG : Nat.card G = 4 := by
    change Nat.card (Multiplicative (ZMod 4)) = 4
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  refine ⟨?_, ?_, ?_, ?_⟩
  · let M : Subgroup G := Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4))
    have hMmem : ∀ x : G, x ∈ M ↔ x = Multiplicative.ofAdd (0 : ZMod 4) ∨
        x = Multiplicative.ofAdd (2 : ZMod 4) := by
      intro x
      constructor
      · rintro ⟨k, rfl⟩
        have h2 : (Multiplicative.ofAdd (2 : ZMod 4)) ^ k =
            Multiplicative.ofAdd ((k : ZMod 4) * 2) := by
          change Multiplicative.ofAdd (k • (2 : ZMod 4)) = _
          rw [zsmul_eq_mul]
        dsimp only
        rw [h2]
        have hc : ∀ c : ZMod 4, c * 2 = 0 ∨ c * 2 = 2 := by decide
        rcases hc (k : ZMod 4) with h | h <;> simp [h]
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, by simp⟩
    have hcardM : Nat.card M = 2 := by
      rw [Nat.card_eq_fintype_card]
      let e : M ≃ Fin 2 :=
        { toFun := fun x => if x.1 = Multiplicative.ofAdd (0 : ZMod 4) then 0 else 1
          invFun := fun i => if i = 0 then ⟨Multiplicative.ofAdd (0 : ZMod 4), (hMmem _).mpr (Or.inl rfl)⟩
            else ⟨Multiplicative.ofAdd (2 : ZMod 4), (hMmem _).mpr (Or.inr rfl)⟩
          left_inv := fun ⟨x, hx⟩ => by
            rcases (hMmem x).mp hx with rfl | rfl
            · simp
            · have hne : Multiplicative.ofAdd (2 : ZMod 4) ≠ 1 := by decide
              simp [hne]
          right_inv := fun i => by
            fin_cases i
            · simp
            · have hne : Multiplicative.ofAdd (2 : ZMod 4) ≠ 1 := by decide
              simp [hne] }
      rw [Fintype.card_congr e, Fintype.card_fin]
    have hMidx : M.index = 2 := by
      have hmul : M.index * Nat.card M = Nat.card G := Subgroup.index_mul_card M
      rw [hcardM, hcardG] at hmul
      omega
    have hMmax : IsCoatom M := by
      refine ⟨?_, ?_⟩
      · intro htop
        rw [htop, Subgroup.index_top] at hMidx
        omega
      · intro K hMK
        have hdvd : K.index ∣ M.index := Subgroup.index_dvd_of_le (le_of_lt hMK)
        rw [hMidx] at hdvd
        have hKpos : 0 < K.index := Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite (H := K))
        have hKne2 : K.index ≠ 2 := by
          intro h2
          have hrel : M.relIndex K = 1 := by
            have hmul := Subgroup.relIndex_mul_index (le_of_lt hMK)
            rw [h2, hMidx] at hmul
            omega
          have hKM : K ≤ M := Subgroup.relIndex_eq_one.mp hrel
          exact (ne_of_lt hMK) (le_antisymm (le_of_lt hMK) hKM)
        have hKle2 : K.index ≤ 2 := Nat.le_of_dvd (by decide) hdvd
        have hK1 : K.index = 1 := by omega
        exact Subgroup.index_eq_one.mp hK1
    exact ⟨M, hMmax, hMidx⟩
  · rintro ⟨f, hf⟩
    have hdvd : Nat.card G ∣ Nat.card (Equiv.Perm (Fin 2)) := by
      have hcard_eq : Nat.card G = Nat.card f.range :=
        Nat.card_congr (Equiv.ofBijective f.rangeRestrict
          ⟨fun x y hxy => hf (congrArg Subtype.val hxy), f.rangeRestrict_surjective⟩)
      rw [hcard_eq]
      exact Subgroup.card_subgroup_dvd_card f.range
    rw [hcardG, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] at hdvd
    exact absurd hdvd (by decide)
  · rintro ⟨f, hf⟩
    have hdvd : Nat.card G ∣ Nat.card (Equiv.Perm (Fin 3)) := by
      have hcard_eq : Nat.card G = Nat.card f.range :=
        Nat.card_congr (Equiv.ofBijective f.rangeRestrict
          ⟨fun x y hxy => hf (congrArg Subtype.val hxy), f.rangeRestrict_surjective⟩)
      rw [hcard_eq]
      exact Subgroup.card_subgroup_dvd_card f.range
    rw [hcardG, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] at hdvd
    exact absurd hdvd (by decide)
  · rw [part1_orbit_core G 4]
    refine ⟨1, fun _ => ⊥, ?_, ?_⟩
    · intro g hg
      have h1 := hg 0 1
      simpa using h1
    · simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Subgroup.index_bot, hcardG, le_rfl]

end OMA.P_mo_379917

theorem OMA.solution : type_of% @OMA.S_mo_379917.main :=
  ⟨OMA.P_mo_379917.part1_orbit_core,
   OMA.P_mo_379917.part2_simple_groups,
   OMA.P_mo_379917.part3_nonabelian_simple,
   OMA.P_mo_379917.part4_non_simple_sharpness⟩
